/-
The chains in two correspondences of one cap lie in the charts of two words.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CapPairIdeal
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.Cover

/-!
# The chains in two correspondences of one cap lie in the charts of two words

Where a longer chain is related by a cap to a shorter one in the chart of a word, it lies near
every point in the chart of one of the two words with a pair of letters inserted.  So on any chart
of the longer chains the functions cutting out these two charts generate the unit ideal, modulo the
functions vanishing where the longer chain is related to both shorter ones.

## Main results

* `CautisKamnitzer.IsPairInsertion.stackFrame_eq`: an insertion is determined by its first letter.
* `CautisKamnitzer.span_sup_capPairIdeal_eq_top`: the two charts cover the locus.
-/

noncomputable section

open scoped TensorProduct

namespace CautisKamnitzer

open Chain Algebra.TensorProduct

variable {N n i : ℕ} {u : ℕ → Fin 2}

/-- An insertion is determined by the first inserted letter. -/
theorem IsPairInsertion.stackFrame_eq {v v' : ℕ → Fin 2} (hv : IsPairInsertion i u v)
    (hv' : IsPairInsertion i u v') (h : v i = v' i) {m : ℕ} (hm : m ≤ N) :
    stackFrame v hm = stackFrame v' hm := by
  funext k
  refine stack_congr _ fun l _ => ?_
  rcases Nat.lt_trichotomy l i with hl | rfl | hl
  · rw [hv.1 l hl, hv'.1 l hl]
  · exact h
  · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hl) with rfl | hl'
    · have h1 : v i.succ ≠ v i := hv.2.1
      have h2 : v' i.succ ≠ v' i := hv'.2.1
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, l = k + 2 := ⟨l - 2, by omega⟩
      rw [hv.2.2 k (by omega), hv'.2.2 k (by omega)]

variable {R₀ R₁ R₂ : Type} [CommRing R₀] [Algebra ℂ R₀] [CommRing R₁] [Algebra ℂ R₁] [CommRing R₂]
  [Algebra ℂ R₂] {M₁ : Chain R₁ N n} {M₂ : Chain R₂ N n}

/-- **The two charts cover any closed set of chains related to a chain in the chart of a word.** -/
theorem span_sup_eq_top_of_capRel (hi : i ≤ n) (hN : n + 2 ≤ N) {s : Frame N (n + 2)}
    (χ : ChartRing s →ₐ[ℂ] R₀) {K : Chain R₀ N (n + 2)}
    (hχ : (universalChain s).map χ.toRingHom = K) {v : Fin 2 → ℕ → Fin 2}
    (hv : ∀ c, IsPairInsertion i u (v c) ∧ v c i = c) {S : Type} [CommRing S] [Algebra ℂ S]
    (ι₀ : R₀ →ₐ[ℂ] S) {J : Ideal S}
    (hJ : ∀ (F : Type) [Field F] [Algebra ℂ F] (φ : S →ₐ[ℂ] F), (∀ x ∈ J, φ x = 0) →
      ∃ M : Chain F N n, M.IsFramedBy (stackFrame u (show n ≤ N by omega)) ∧
        CapRel i M (K.map (φ.comp ι₀).toRingHom)) :
    Ideal.span (Set.range fun c : Fin 2 => ι₀ (χ (frameMinor s (stackFrame (v c) hN)))) ⊔ J =
      ⊤ := by
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨F, _, _, φ, hφ⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra ℂ F)
      (φ : S →ₐ[ℂ] F), ∀ x, φ x = 0 ↔ x ∈ m :=
    ⟨_, Ideal.Quotient.field m, inferInstance, Ideal.Quotient.mkₐ ℂ m,
      fun _ => Ideal.Quotient.eq_zero_iff_mem⟩
  obtain ⟨M, hu, hpt⟩ := hJ F φ fun x hx => (hφ x).2 (hle (Ideal.mem_sup_right hx))
  obtain ⟨w, hw, hframe⟩ := exists_insertion_of_field hi hN hpt hu
  rw [hw.stackFrame_eq (hv (w i)).1 (hv (w i)).2.symm hN, ← hχ, Chain.map_map] at hframe
  have hu' := (isFramedBy_map_universalChain_iff s _ ((φ.comp ι₀).comp χ)).1 hframe
  exact hu'.ne_zero ((hφ _).2 (hle (Ideal.mem_sup_left (Ideal.subset_span ⟨w i, rfl⟩))))

/-- **The two charts cover the locus.** -/
theorem span_sup_capPairIdeal_eq_top (hi : i ≤ n) (hN : n + 2 ≤ N) {s : Frame N (n + 2)}
    (χ : ChartRing s →ₐ[ℂ] R₀) {K : Chain R₀ N (n + 2)}
    (hχ : (universalChain s).map χ.toRingHom = K)
    (hu : M₁.IsFramedBy (stackFrame u (show n ≤ N by omega))) {t : Frame N n}
    (ht : M₂.IsFramedBy t) {v : Fin 2 → ℕ → Fin 2}
    (hv : ∀ c, IsPairInsertion i u (v c) ∧ v c i = c) :
    Ideal.span (Set.range fun c : Fin 2 => (includeLeft : R₀ →ₐ[ℂ] R₀ ⊗[ℂ] (R₁ ⊗[ℂ] R₂))
        (χ (frameMinor s (stackFrame (v c) hN)))) ⊔ capPairIdeal K M₁ M₂ i = ⊤ :=
  span_sup_eq_top_of_capRel hi hN χ hχ hv (S := R₀ ⊗[ℂ] (R₁ ⊗[ℂ] R₂)) includeLeft
    (J := capPairIdeal K M₁ M₂ i) fun F _ _ φ hφ => by
      have hK : K.IsFramedBy s := hχ ▸ (isFramedBy_universalChain s).map _
      exact ⟨_, hu.map _, ((forall_mem_capPairIdeal_iff (i := i) hN hK hu ht φ).1 hφ).1⟩

end CautisKamnitzer
