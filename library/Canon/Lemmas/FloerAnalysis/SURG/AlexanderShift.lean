/-
A normalised Alexander grading is fixed by the differences of its values.
-/
import Canon.Lemmas.FloerAnalysis.ALG.KnotComplexStaircase
import Canon.Lemmas.FloerAnalysis.Grid.BigradedSymmetry
import Canon.Lemmas.FloerAnalysis.Grid.MinusEntries
import Canon.Lemmas.FloerAnalysis.SURG.ColumnComplex
import Canon.Lemmas.FloerAnalysis.SURG.SymmetricParity

/-!
# The shift of a normalised Alexander grading

In a knot complex on the generators of a doubly pointed diagram the numbers of generators of the
Alexander gradings `s` and `-s` have the same parity, whatever the path.  A function with this
symmetry on an oddly large finite set is the only translate of itself with it: two of them would
make the parities periodic, so zero.  So one constant normalises a given level for all paths.

## Main results

* `FloerAnalysis.Surgery.natCast_ncard_alexander_neg`: the parities agree.
* `FloerAnalysis.Surgery.eq_of_symmetric_parities`: the constant is unique.
-/

open HeegaardFloer KnotFloer Module Set
open scoped Manifold

noncomputable section

namespace FloerAnalysis.Surgery

/-- A level on an oddly large finite set has at most one translate for which opposite levels are
equally frequent modulo two. -/
theorem eq_of_symmetric_parities {G : Type*} [Finite G] (hodd : Odd (Nat.card G)) (f : G → ℤ)
    {k k' : ℤ}
    (h : ∀ s, ({x | f x + k = -s}.ncard : ZMod 2) = {x | f x + k = s}.ncard)
    (h' : ∀ s, ({x | f x + k' = -s}.ncard : ZMod 2) = {x | f x + k' = s}.ncard) : k = k' := by
  classical
  have := Fintype.ofFinite G
  by_contra hne
  let g : ℤ → ZMod 2 := fun t => ({x | f x = t}.ncard : ZMod 2)
  have hg : ∀ c t, (∀ s, ({x | f x + c = -s}.ncard : ZMod 2) = {x | f x + c = s}.ncard) →
      g t = g (-t - 2 * c) := fun c t hc => by
    have e : ∀ s, {x | f x + c = s} = {x | f x = s - c} := fun s => by
      ext x
      simp only [mem_ofPred_eq]
      omega
    have := hc (t + c)
    rw [e, e, show t + c - c = t by ring, show -(t + c) - c = -t - 2 * c by ring] at this
    exact this.symm
  have hper : ∀ t, g t = g (t + 2 * (k - k')) := fun t => by
    rw [hg k t h, hg k' _ h']
    congr 1
    ring
  have hperN : ∀ (n : ℕ) t, g t = g (t + 2 * (k - k') * n) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro t
      rw [ih t, hper]
      congr 1
      push_cast
      ring
  -- far out no generator has the level
  have hzero : ∀ t, g t = 0 := fun t => by
    have hinj : Function.Injective fun n : ℕ => t + 2 * (k - k') * (n : ℤ) := fun m n hmn => by
      have h2 : 2 * (k - k') ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.2 hne)
      exact_mod_cast mul_left_cancel₀ h2 (add_left_cancel hmn)
    obtain ⟨u, ⟨n, hn⟩, hu⟩ :=
      (infinite_range_of_injective hinj).exists_notMem_finite (finite_range f)
    rw [hperN n t]
    simp only at hn
    simp only [g, hn]
    rw [eq_empty_of_forall_notMem (s := {x | f x = u}) fun x hx => hu ⟨x, hx⟩, ncard_empty,
      Nat.cast_zero]
  have hcard : (Nat.card G : ZMod 2) = ∑ t ∈ Finset.univ.image f, g t := by
    simp only [g]
    rw [← Nat.cast_sum, Nat.card_eq_fintype_card, ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ.image f)
        fun y _ => Finset.mem_image_of_mem f (Finset.mem_univ y)]
    refine congrArg _ (Finset.sum_congr rfl fun t _ => ?_)
    rw [ncard_eq_toFinset_card']
    congr 1
    ext y
    simp
  rw [hodd.natCast_zmod_two, Finset.sum_eq_zero fun t _ => hzero t] at hcard
  exact one_ne_zero hcard

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} [Finite ↥(torus a ∩ torus b)] {w z : S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- **Opposite Alexander gradings are equally frequent modulo two** in a knot complex with the
minus differential and normalised gradings. -/
theorem natCast_ncard_alexander_neg (hz : z ∈ offCurves a b)
    (C : KnotComplex ↥(torus a ∩ torus b))
    (hC : C.differential = minusDifferential a b (fun _ : Fin 1 => w) J)
    (hgr : IsGrading a b (fun _ : Fin 1 => w) (fun _ : Fin 1 => z) J id C.maslov
      fun x _ => (C.alexander x : ℚ)) (s : ℤ) :
    ({x | C.alexander x = -s}.ncard : ZMod 2) = {x | C.alexander x = s}.ncard := by
  classical
  obtain ⟨hM, hA, -, -, hsym⟩ := id hgr
  have : Finite ↥(torus.model SymmetricProductSpace.mk a ∩ torus.model SymmetricProductSpace.mk b) :=
    ‹Finite ↥(torus a ∩ torus b)›
  let δ : (↥(torus a ∩ torus b) →₀ ZMod 2) →ₗ[ZMod 2] (↥(torus a ∩ torus b) →₀ ZMod 2) :=
    hatFloerDifferential SymmetricProductSpace.mk a b (fun _ : Fin 1 => w)
      (fun _ : Fin 1 => z) J
  have happly : ∀ x y : ↥(torus a ∩ torus b), δ (Finsupp.single x 1) y =
      if C.alexander x = C.alexander y then
        columnDifferential (infinityDifferential C.differential) (Finsupp.single x 1) y
      else 0 := fun x y => by
    rw [columnDifferential_eq, hC, Grid.constantPart_minusDifferential_eq hM]
    exact (Grid.hatFloerDifferential_wz_apply hA hz x y).trans
      (if_congr Int.cast_inj rfl rfl)
  have hle : ∀ x y, columnDifferential (infinityDifferential C.differential)
      (Finsupp.single x 1) y ≠ 0 → C.alexander y ≤ C.alexander x := fun x y h => by
    rw [columnDifferential_single] at h
    simpa using (infinityDifferential_le C _ _ h).2
  have hsq : δ ∘ₗ δ = 0 :=
    comp_self_eq_zero_of_levels (lev := C.alexander)
      (columnDifferential_sq _ C.alexander C.infinityDifferential_sq (infinityDifferential_le C))
      happly hle
  have hdeg : ∀ x y, δ (Finsupp.single x 1) y ≠ 0 → C.maslov y = C.maslov x - 1 ∧
      (fun _ : Fin 1 => (C.alexander y : ℚ)) = fun _ => (C.alexander x : ℚ) := fun x y h => by
    rw [happly] at h
    split_ifs at h with hxy
    · rw [columnDifferential_single] at h
      exact ⟨by simpa using infinityDifferential_grading C _ _ h, by rw [hxy]⟩
    · exact absurd rfl h
  have heq : ∀ t : ℤ, {x | C.alexander x = t} =
      {x | (fun _ : Fin 1 => (C.alexander x : ℚ)) = fun _ => (t : ℚ)} := fun t => by
    ext x
    exact ⟨fun h => funext fun _ => congrArg _ h, fun h => Int.cast_inj.1 (congrFun h 0)⟩
  obtain ⟨n, hn⟩ := ncard_eq_finsum_finrank_bigradedHomology_add
    (A := fun x _ => (C.alexander x : ℚ)) hsq hdeg fun _ => ((-s : ℤ) : ℚ)
  obtain ⟨m, hm⟩ := ncard_eq_finsum_finrank_bigradedHomology_add
    (A := fun x _ => (C.alexander x : ℚ)) hsq hdeg fun _ => (s : ℚ)
  have hs : ∑ᶠ e : ℤ, finrank (ZMod 2) (bigradedHomology δ C.maslov
      (fun x _ => (C.alexander x : ℚ)) e fun _ : Fin 1 => (s : ℚ)) =
      ∑ᶠ e : ℤ, finrank (ZMod 2) (bigradedHomology δ C.maslov
      (fun x _ => (C.alexander x : ℚ)) e fun _ : Fin 1 => ((-s : ℤ) : ℚ)) := by
    have := hsym fun _ : Fin 1 => (s : ℚ)
    rw [Grid.alexanderReflection_id] at this
    rw [Int.cast_neg]
    exact this
  rw [heq, heq, hn, hm, hs, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
    show ((2 : ℕ) : ZMod 2) = 0 from by decide, zero_mul, zero_mul]

end FloerAnalysis.Surgery

end
