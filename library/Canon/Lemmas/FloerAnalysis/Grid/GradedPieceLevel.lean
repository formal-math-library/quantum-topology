/-
The associated graded homology at one level depends only on the generators of that level.
-/
import Canon.Lemmas.GridConcordance.Algebra.FilteredModel
import Canon.Lemmas.GridConcordance.Algebra.GradedPieceHomology

/-!
# One level of the associated graded complex

The homology of the piece of level `s` of a filtered complex is that of the complex on the
generators of level `s` with the entries of the differential between them.  So a bijection of
generators that carries the generators of level `s` of one complex to those of level `s'` of
another, shifts their Maslov gradings by a constant and keeps the entries between them gives an
isomorphism of the two homologies.  The bijection may disturb all the other levels.

## Main results

* `FloerAnalysis.Grid.nonempty_gradedPieceHomology_equiv_of_level`.
-/

namespace FloerAnalysis.Grid

open GridConcordance

variable {C C' : GridConcordance.FilteredComplex}

/-- The part at the level `s` of a chain, carried along a bijection of generators. -/
private noncomputable def levelMap (σ : C.Generator ≃ C'.Generator) (s : ℤ) :
    (C.Generator →₀ ZMod 2) →ₗ[ZMod 2] (C'.Generator →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun x => if C.level x = s then Finsupp.single (σ x) 1 else 0

/-- The coefficients of `levelMap`. -/
private theorem levelMap_apply (σ : C.Generator ≃ C'.Generator) (s : ℤ)
    (v : C.Generator →₀ ZMod 2) (x : C.Generator) :
    levelMap σ s v (σ x) = if C.level x = s then v x else 0 := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => rw [map_add, Finsupp.add_apply, hu, hw, Finsupp.add_apply]; split_ifs <;> simp
  | single z c =>
    rw [levelMap, Finsupp.linearCombination_single]
    rcases eq_or_ne z x with rfl | h
    · split_ifs <;> simp
    · split_ifs <;> simp [h]

section Map

variable {σ : C.Generator ≃ C'.Generator} {a s s' : ℤ}
  (hM : ∀ x, C.level x = s → C'.maslov (σ x) = C.maslov x + a)
  (hL : ∀ x, C'.level (σ x) = s' ↔ C.level x = s)
  (hd : ∀ x y, C.level x = s → C.level y = s →
    C'.d (Finsupp.single (σ x) 1) (σ y) = C.d (Finsupp.single x 1) y)

include hL in
/-- The image of `levelMap` has level `s'`. -/
private theorem levelMap_mem_filtration (v : C.Generator →₀ ZMod 2) :
    levelMap σ s v ∈ C'.filtration s' := by
  refine (Finsupp.mem_supported _ _).2 fun y hy => ?_
  obtain ⟨x, rfl⟩ := σ.surjective y
  rw [Finset.mem_coe, Finsupp.mem_support_iff, levelMap_apply] at hy
  split_ifs at hy with h
  · exact ((hL x).2 h).le
  · exact absurd rfl hy

include hM in
/-- The Maslov grading of the image of `levelMap`. -/
private theorem levelMap_mem_grading {e : ℤ} {v : C.Generator →₀ ZMod 2}
    (hv : v ∈ C.grading e) : levelMap σ s v ∈ C'.grading (e + a) := by
  refine (Finsupp.mem_supported _ _).2 fun y hy => ?_
  obtain ⟨x, rfl⟩ := σ.surjective y
  rw [Finset.mem_coe, Finsupp.mem_support_iff, levelMap_apply] at hy
  split_ifs at hy with h
  · have : C.maslov x = e := (Finsupp.mem_supported _ _).1 hv (Finsupp.mem_support_iff.2 hy)
    change C'.maslov (σ x) = e + a
    rw [hM x h, this]
  · exact absurd rfl hy

/-- `levelMap` kills the chains below the level `s`. -/
private theorem levelMap_eq_zero {v : C.Generator →₀ ZMod 2} (hv : v ∈ C.filtration (s - 1)) :
    levelMap σ s v = 0 := by
  refine Finsupp.ext fun y => ?_
  obtain ⟨x, rfl⟩ := σ.surjective y
  rw [levelMap_apply, Finsupp.zero_apply]
  split_ifs with h
  · by_contra hne
    have : C.level x ≤ s - 1 :=
      (Finsupp.mem_supported _ _).1 hv (Finsupp.mem_support_iff.2 hne)
    omega
  · rfl

include hL hd in
/-- Up to lower levels `levelMap` commutes with the differentials. -/
private theorem d_levelMap_sub_mem {v : C.Generator →₀ ZMod 2} (hv : v ∈ C.filtration s) :
    C'.d (levelMap σ s v) - levelMap σ s (C.d v) ∈ C'.filtration (s' - 1) := by
  classical
  rw [GridConcordance.FilteredComplex.filtration, Finsupp.supported_eq_span_single] at hv
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x, hx, rfl⟩ := hu
    have h1 := C'.gradedFiltered.d_level s' _ (levelMap_mem_filtration hL (Finsupp.single x 1))
    refine (Finsupp.mem_supported _ _).2 fun z hz => ?_
    obtain ⟨y, rfl⟩ := σ.surjective z
    have hle : C'.level (σ y) ≤ s' :=
      (Finsupp.mem_supported _ _).1 (sub_mem h1 (levelMap_mem_filtration hL _)) hz
    change C'.level (σ y) ≤ s' - 1
    by_contra hlt
    have hy : C.level y = s := (hL y).1 (by omega)
    refine Finsupp.mem_support_iff.1 hz ?_
    rw [Finsupp.sub_apply, sub_eq_zero, levelMap_apply, if_pos hy, levelMap,
      Finsupp.linearCombination_single, one_smul]
    split_ifs with hxs
    · exact hd x y hxs hy
    · rw [map_zero, Finsupp.zero_apply]
      by_contra hne
      have := C.level_le_of_mem_support x y (Finsupp.mem_support_iff.2 (Ne.symm hne))
      change C.level x ≤ s at hx
      omega
  | zero => simp
  | add u w _ _ hu hw =>
    simp only [map_add, add_sub_add_comm]
    exact add_mem hu hw
  | smul c u _ hu =>
    simp only [map_smul, ← smul_sub]
    exact Submodule.smul_mem _ c hu

include hM hL hd in
/-- `levelMap` carries cycles of the piece to cycles. -/
private theorem levelMap_mem_cycles {e : ℤ} {v : C.Generator →₀ ZMod 2}
    (hv : v ∈ gradedPieceCycles C.grading C.filtration C.d e s) :
    levelMap σ s v ∈ gradedPieceCycles C'.grading C'.filtration C'.d (e + a) s' := by
  rw [mem_gradedPieceCycles] at hv ⊢
  refine ⟨⟨levelMap_mem_grading hM hv.1.1, levelMap_mem_filtration hL v⟩, ?_⟩
  simpa [levelMap_eq_zero hv.2] using d_levelMap_sub_mem hL hd hv.1.2

include hM hL hd in
/-- `levelMap` carries boundaries of the piece to boundaries. -/
private theorem levelMap_mem_boundaries {e : ℤ} {v : C.Generator →₀ ZMod 2}
    (hv : v ∈ gradedPieceBoundaries C.grading C.filtration C.d e s) :
    levelMap σ s v ∈ gradedPieceBoundaries C'.grading C'.filtration C'.d (e + a) s' := by
  simp only [gradedPieceBoundaries, Submodule.mem_sup, Submodule.mem_map, Submodule.mem_inf] at hv
  obtain ⟨_, ⟨u, ⟨hu, hu'⟩, rfl⟩, w, ⟨-, hw⟩, rfl⟩ := hv
  rw [map_add, levelMap_eq_zero hw, add_zero,
    ← sub_sub_cancel (C'.d (levelMap σ s u)) (levelMap σ s (C.d u))]
  refine sub_mem (Submodule.mem_sup_left ⟨_, ⟨?_, levelMap_mem_filtration hL u⟩, rfl⟩)
    (Submodule.mem_sup_right ⟨?_, d_levelMap_sub_mem hL hd hu'⟩)
  · rw [add_right_comm]
    exact levelMap_mem_grading hM hu
  · have h1 := C'.gradedFiltered.d_grade _ _ (levelMap_mem_grading hM hu)
    have h2 := levelMap_mem_grading hM (C.gradedFiltered.d_grade _ _ hu)
    rw [show e + 1 + a - 1 = e + a by ring] at h1
    rw [add_sub_cancel_right] at h2
    exact sub_mem h1 h2

end Map

/-- The composite of `levelMap` with that of the inverse bijection differs from the identity by
lower levels. -/
private theorem levelMap_levelMap_sub_mem {σ : C.Generator ≃ C'.Generator} {s s' e : ℤ}
    (hL : ∀ x, C'.level (σ x) = s' ↔ C.level x = s) {v : C.Generator →₀ ZMod 2}
    (hG : v ∈ C.grading e) (hF : v ∈ C.filtration s) :
    levelMap σ.symm s' (levelMap σ s v) - v ∈ C.grading e ⊓ C.filtration (s - 1) := by
  have h : ∀ x, (levelMap σ.symm s' (levelMap σ s v) - v) x ≠ 0 → v x ≠ 0 ∧ C.level x ≠ s := by
    intro x hx
    rw [Finsupp.sub_apply] at hx
    have h1 := levelMap_apply σ.symm s' (levelMap σ s v) (σ x)
    rw [σ.symm_apply_apply, levelMap_apply] at h1
    rw [h1] at hx
    by_cases hxs : C.level x = s
    · rw [if_pos ((hL x).2 hxs), if_pos hxs, sub_self] at hx
      exact absurd rfl hx
    · rw [if_neg (mt (hL x).1 hxs), zero_sub, neg_ne_zero] at hx
      exact ⟨hx, hxs⟩
  refine ⟨(Finsupp.mem_supported _ _).2 fun x hx => ?_,
    (Finsupp.mem_supported _ _).2 fun x hx => ?_⟩
  · exact (Finsupp.mem_supported _ _).1 hG
      (Finsupp.mem_support_iff.2 (h x (Finsupp.mem_support_iff.1 hx)).1)
  · obtain ⟨h1, h2⟩ := h x (Finsupp.mem_support_iff.1 hx)
    have : C.level x ≤ s := (Finsupp.mem_supported _ _).1 hF (Finsupp.mem_support_iff.2 h1)
    change C.level x ≤ s - 1
    omega

/-- **One level of the associated graded complex.**  A bijection of generators that carries the
generators of level `s` onto those of level `s'`, adds `a` to their Maslov gradings and keeps the
entries of the differential between them gives an isomorphism of the homologies of the two
pieces. -/
theorem nonempty_gradedPieceHomology_equiv_of_level (σ : C.Generator ≃ C'.Generator)
    {a s s' : ℤ} (hM : ∀ x, C.level x = s → C'.maslov (σ x) = C.maslov x + a)
    (hL : ∀ x, C'.level (σ x) = s' ↔ C.level x = s)
    (hd : ∀ x y, C.level x = s → C.level y = s →
      C'.d (Finsupp.single (σ x) 1) (σ y) = C.d (Finsupp.single x 1) y) (e : ℤ) :
    Nonempty (GradedPieceHomology C.grading C.filtration C.d e s ≃ₗ[ZMod 2]
      GradedPieceHomology C'.grading C'.filtration C'.d (e + a) s') := by
  have hL' : ∀ y, C.level (σ.symm y) = s ↔ C'.level y = s' := fun y => by
    rw [← hL, σ.apply_symm_apply]
  have hM' : ∀ y, C'.level y = s' → C.maslov (σ.symm y) = C'.maslov y + -a := fun y hy => by
    have := hM _ ((hL' y).2 hy)
    rw [σ.apply_symm_apply] at this
    omega
  have hd' : ∀ y z, C'.level y = s' → C'.level z = s' →
      C.d (Finsupp.single (σ.symm y) 1) (σ.symm z) = C'.d (Finsupp.single y 1) z := fun y z hy hz =>
    by rw [← hd _ _ ((hL' y).2 hy) ((hL' z).2 hz), σ.apply_symm_apply, σ.apply_symm_apply]
  have hc : ∀ w ∈ gradedPieceCycles C'.grading C'.filtration C'.d (e + a) s',
      levelMap σ.symm s' w ∈ gradedPieceCycles C.grading C.filtration C.d e s := fun w hw => by
    simpa only [add_neg_cancel_right] using levelMap_mem_cycles hM' hL' hd' hw
  have hb : ∀ w ∈ gradedPieceBoundaries C'.grading C'.filtration C'.d (e + a) s',
      levelMap σ.symm s' w ∈ gradedPieceBoundaries C.grading C.filtration C.d e s := fun w hw => by
    simpa only [add_neg_cancel_right] using levelMap_mem_boundaries hM' hL' hd' hw
  let φ : GradedPieceHomology C.grading C.filtration C.d e s →ₗ[ZMod 2]
      GradedPieceHomology C'.grading C'.filtration C'.d (e + a) s' :=
    Submodule.mapQ _ _ ((levelMap σ s).restrict fun _ hv => levelMap_mem_cycles hM hL hd hv)
      fun _ hv => levelMap_mem_boundaries hM hL hd hv
  let ψ : GradedPieceHomology C'.grading C'.filtration C'.d (e + a) s' →ₗ[ZMod 2]
      GradedPieceHomology C.grading C.filtration C.d e s :=
    Submodule.mapQ _ _ ((levelMap σ.symm s').restrict hc) fun w hw => hb w hw
  refine ⟨LinearEquiv.ofLinearMap φ ψ (LinearMap.ext fun w => ?_) (LinearMap.ext fun v => ?_)⟩
  · obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    refine (Submodule.Quotient.eq _).2 ?_
    rw [mem_gradedPieceCycles] at hw
    have h := levelMap_levelMap_sub_mem hL' hw.1.1 hw.1.2
    rw [Equiv.symm_symm] at h
    exact Submodule.mem_sup_right h
  · obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    refine (Submodule.Quotient.eq _).2 ?_
    rw [mem_gradedPieceCycles] at hv
    exact Submodule.mem_sup_right (levelMap_levelMap_sub_mem hL hv.1.1 hv.1.2)

end FloerAnalysis.Grid
