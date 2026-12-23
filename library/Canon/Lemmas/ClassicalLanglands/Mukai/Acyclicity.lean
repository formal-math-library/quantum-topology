import Mathlib.RingTheory.Regular.RegularSequence

/-!
# Complexes whose cohomology is killed by powers of a regular sequence

Let `C` be a cochain complex of modules which is zero below degree `b`, and let `rs` be a sequence
that is weakly regular on every term. If every cohomology class is killed by a power of each
member of `rs`, then `C` is exact in degrees less than `b + rs.length`. This is the form of the
acyclicity lemma of Peskine and Szpiro which is used for the derived push-forward of the Poincaré
bundle.

The differentials are indexed by pairs of degrees, and only those between consecutive degrees
matter, so that reindexed complexes need no transport.

## Main results

* `CochainFamily.exact_of_isWeaklyRegular`: the acyclicity lemma.
-/

universe u v

namespace CochainFamily

open RingTheory.Sequence Pointwise

variable {R : Type u} [CommRing R]

/-- If all cohomology is killed by powers of the members of a sequence that is weakly regular on
every term, a complex which is zero below degree `b` is exact below degree `b + rs.length`. -/
theorem exact_of_isWeaklyRegular (rs : List R) :
    ∀ (C : ℤ → Type v) [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
      (d : ∀ i j, C i →ₗ[R] C j)
      (_ : ∀ i j k, i + 1 = j → j + 1 = k → ∀ x, d j k (d i j x) = 0)
      (_ : ∀ i, IsWeaklyRegular (C i) rs)
      (_ : ∀ r ∈ rs, ∀ i j k, i + 1 = j → j + 1 = k → ∀ z, d j k z = 0 →
        ∃ n : ℕ, r ^ n • z ∈ LinearMap.range (d i j))
      (b : ℤ) (_ : ∀ i < b, Subsingleton (C i)),
      ∀ i j k, i + 1 = j → j + 1 = k → j < b + rs.length →
        ∀ z, d j k z = 0 → z ∈ LinearMap.range (d i j) := by
  induction rs with
  | nil =>
    intro C _ _ d _ _ _ b hb i j k _ _ hlt z _
    have := hb j (by simpa using hlt)
    exact ⟨0, Subsingleton.elim _ _⟩
  | cons r rs ih =>
    intro C _ _ d hd hreg htors b hb i j k hij hjk hlt z hz
    have hr (m : ℤ) : IsSMulRegular (C m) r := ((isWeaklyRegular_cons_iff _ r rs).1 (hreg m)).1
    let C' : ℤ → Type v := fun m => QuotSMulTop r (C m)
    let d' : ∀ m n, C' m →ₗ[R] C' n := fun m n => QuotSMulTop.map r (d m n)
    have hd' : ∀ i j k, i + 1 = j → j + 1 = k → ∀ x, d' j k (d' i j x) = 0 := by
      intro i j k h₁ h₂ x
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      simp [C', d', QuotSMulTop.map_apply_mk, hd i j k h₁ h₂ x]
    have hsmul : ∀ (m : ℤ) (x : C m),
        (Submodule.Quotient.mk x : C' m) = 0 ↔ ∃ y, r • y = x := fun m x => by
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
      simp
    -- cohomology of `C / rC` is again killed by powers of the remaining elements
    have htors' : ∀ s ∈ rs, ∀ i j k, i + 1 = j → j + 1 = k → ∀ z, d' j k z = 0 →
        ∃ n : ℕ, s ^ n • z ∈ LinearMap.range (d' i j) := by
      intro s hs i j k h₁ h₂ z hz
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      obtain ⟨w, hw⟩ := (hsmul k (d j k z)).1 hz
      have hw0 : d k (k + 1) w = 0 := hr (k + 1) (by
        simp [← map_smul, hw, hd j k (k + 1) h₂ rfl])
      obtain ⟨n, v, hv⟩ := htors s (List.mem_cons_of_mem _ hs) j k (k + 1) h₂ rfl w hw0
      have hcyc : d j k (s ^ n • z - r • v) = 0 := by
        rw [map_sub, map_smul, map_smul, ← hw, hv, smul_comm, sub_self]
      obtain ⟨m, u, hu⟩ := htors s (List.mem_cons_of_mem _ hs) i j k h₁ h₂ _ hcyc
      refine ⟨m + n, Submodule.Quotient.mk u, ?_⟩
      have hv0 : (Submodule.Quotient.mk (r • v) : C' j) = 0 := (hsmul j _).2 ⟨v, rfl⟩
      change (Submodule.Quotient.mk (d i j u) : C' j) = _
      rw [hu, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_sub, hv0, sub_zero,
        ← Submodule.Quotient.mk_smul, smul_smul, ← pow_add, Submodule.Quotient.mk_smul]
    have hex := ih C' d' hd' (fun m => ((isWeaklyRegular_cons_iff _ r rs).1 (hreg m)).2) htors' b
      (fun m hm => have := hb m hm; Function.Surjective.subsingleton
        (Submodule.Quotient.mk_surjective (r • (⊤ : Submodule R (C m)))))
    -- multiplication by `r` is injective on the cohomology in degree `j`
    have hinj : ∀ y, d j k y = 0 → r • y ∈ LinearMap.range (d i j) →
        y ∈ LinearMap.range (d i j) := by
      rintro y hy ⟨u, hu⟩
      have hu0 : d' i j (Submodule.Quotient.mk u) = 0 := by
        rw [QuotSMulTop.map_apply_mk, hu]
        exact (hsmul j _).2 ⟨y, rfl⟩
      obtain ⟨t, ht⟩ := hex (i - 1) i j (by omega) hij
        (by push_cast [List.length_cons] at hlt; omega) _ hu0
      obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ t
      obtain ⟨u', hu'⟩ := (hsmul i (u - d (i - 1) i t)).1 (by
        rw [Submodule.Quotient.mk_sub, ← QuotSMulTop.map_apply_mk, sub_eq_zero]
        exact ht.symm)
      exact ⟨u', hr j (by dsimp only; rw [← map_smul, hu', map_sub, hd (i - 1) i j (by omega) hij, sub_zero,
        hu])⟩
    obtain ⟨n, hn⟩ := htors r (List.mem_cons_self ..) i j k hij hjk z hz
    clear hlt
    induction n with
    | zero => simpa using hn
    | succ n ihn =>
      refine ihn (hinj _ (by rw [map_smul, hz, smul_zero]) ?_)
      rwa [smul_smul, ← pow_succ']

end CochainFamily
