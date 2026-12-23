/-
Homeomorphisms supported in one tetrahedron of a system.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.System
import Mathlib.Topology.Homotopy.Basic

/-!
# Homeomorphisms of one tetrahedron

A bijective map of the standard tetrahedron that fixes its boundary gives a homeomorphism of the
space of a system that moves one tetrahedron by it, homotopic to the identity relative to the
complement of that open tetrahedron.

## Main results

* `DefectTQFT.TetraSystem.exists_homeomorph_of_cell`: the homeomorphism.
* `DefectTQFT.TetraSystem.exists_homeomorph_of_cells`: one map in every tetrahedron.
-/

open Set Function Topology
open scoped unitInterval

noncomputable section

namespace DefectTQFT.TetraSystem

variable {W : Type} [TopologicalSpace W] {B : Set W}

/-- **A map of one tetrahedron fixed on its boundary, as a homeomorphism of the space.** -/
theorem exists_homeomorph_of_cell [T2Space W] [CompactSpace W] (T : TetraSystem W B)
    (t₀ : Fin T.card) (η : C(stdSimplex ℝ (Fin 4), stdSimplex ℝ (Fin 4)))
    (hη : Bijective η) (hfix : ∀ y : stdSimplex ℝ (Fin 4), (∃ j, y j = 0) → η y = y) :
    ∃ (e : W ≃ₜ W) (H : (ContinuousMap.id W).Homotopy (e : C(W, W))),
      (∀ y, e (T.cell t₀ y) = T.cell t₀ (η y)) ∧
      (∀ t, t ≠ t₀ → ∀ y, e (T.cell t y) = T.cell t y) ∧
      (∀ x ∈ B, e x = x) ∧ ∀ x ∈ B, ∀ s, H (s, x) = x := by
  classical
  have hK : CompactSpace (stdSimplex ℝ (Fin 4)) := isCompact_iff_compactSpace.1
    (isCompact_stdSimplex ℝ (Fin 4))
  let q : C(I × (Fin T.card × stdSimplex ℝ (Fin 4)), I × W) :=
    ⟨fun z => (z.1, T.cell z.2.1 z.2.2), continuous_fst.prodMk
      ((show Continuous fun z : Fin T.card × stdSimplex ℝ (Fin 4) => T.cell z.1 z.2 from
        continuous_prod_of_discrete_left.2 fun t => (T.cell t).continuous).comp continuous_snd)⟩
  have hq : IsQuotientMap q := IsQuotientMap.of_surjective_continuous (fun ⟨s, x⟩ => by
    obtain ⟨t, y, rfl⟩ := T.cell_surjective x
    exact ⟨(s, t, y), rfl⟩) q.continuous
  let mid : C(I × stdSimplex ℝ (Fin 4), stdSimplex ℝ (Fin 4)) :=
    ⟨fun z => ⟨(1 - (z.1 : ℝ)) • (z.2 : Fin 4 → ℝ) + (z.1 : ℝ) • (η z.2 : Fin 4 → ℝ),
      convex_stdSimplex ℝ (Fin 4) z.2.2 (η z.2).2 (by linarith [z.1.2.2]) z.1.2.1 (by ring)⟩,
      by fun_prop⟩
  let f : C(I × (Fin T.card × stdSimplex ℝ (Fin 4)), W) :=
    ⟨fun z => if z.2.1 = t₀ then T.cell z.2.1 (mid (z.1, z.2.2)) else T.cell z.2.1 z.2.2, by
      have hc : Continuous fun p : Fin T.card × (I × stdSimplex ℝ (Fin 4)) =>
          if p.1 = t₀ then T.cell p.1 (mid p.2) else T.cell p.1 p.2.2 :=
        continuous_prod_of_discrete_left.2 fun t => by
          by_cases h : t = t₀
          · simp only [if_pos h]
            exact (T.cell t).continuous.comp mid.continuous
          · simp only [if_neg h]
            exact (T.cell t).continuous.comp continuous_snd
      exact hc.comp (f := fun z : I × (Fin T.card × stdSimplex ℝ (Fin 4)) => (z.2.1, z.1, z.2.2))
        (by fun_prop)⟩
  -- open tetrahedra are identified with nothing
  have hopen : ∀ t' y y', (∀ j, (y : stdSimplex ℝ (Fin 4)) j ≠ 0) →
      T.cell t₀ y = T.cell t' y' → t₀ = t' ∧ y = y' := fun t' y y' hy e => by
    rcases T.cell_injective t₀ t' y y'
      (by simp [Finset.filter_eq_empty_iff.2 fun j _ => hy j]) e with h | ⟨j, -, -, hj, -⟩
    · exact h
    · exact absurd hj (hy j)
  have hmid : ∀ s y, (∃ j, (y : stdSimplex ℝ (Fin 4)) j = 0) → mid (s, y) = y := fun s y hy =>
    Subtype.ext <| by
      show (1 - (s : ℝ)) • (y : Fin 4 → ℝ) + (s : ℝ) • (η y : Fin 4 → ℝ) = y
      rw [hfix y hy, ← add_smul, sub_add_cancel, one_smul]
  have hf : FactorsThrough f q := by
    rintro ⟨s, t, y⟩ ⟨s', t', y'⟩ he
    obtain rfl : s = s' := congrArg Prod.fst he
    have e : T.cell t y = T.cell t' y' := congrArg Prod.snd he
    show (if t = t₀ then T.cell t (mid (s, y)) else T.cell t y) =
      if t' = t₀ then T.cell t' (mid (s, y')) else T.cell t' y'
    by_cases ho : t = t₀ ∧ ∀ j, y j ≠ 0
    · obtain ⟨rfl, hy⟩ := ho
      obtain ⟨rfl, rfl⟩ := hopen t' y y' hy e
      rfl
    by_cases ho' : t' = t₀ ∧ ∀ j, y' j ≠ 0
    · obtain ⟨rfl, hy⟩ := ho'
      obtain ⟨rfl, rfl⟩ := hopen t y' y hy e.symm
      rfl
    simp only [not_and, not_forall, not_not] at ho ho'
    have key : ∀ (t : Fin T.card) (y : stdSimplex ℝ (Fin 4)), (t = t₀ → ∃ j, y j = 0) →
        (if t = t₀ then T.cell t (mid (s, y)) else T.cell t y) = T.cell t y := fun t y h => by
      split_ifs with ht
      · rw [hmid s y (h ht)]
      · rfl
    rw [key t y ho, key t' y' ho']
    exact e
  obtain ⟨H, hH⟩ : ∃ H : C(I × W, W), ∀ s t y, H (s, T.cell t y) = f (s, t, y) :=
    ⟨hq.lift f hf, fun s t y => DFunLike.congr_fun (hq.lift_comp f hf) (s, t, y)⟩
  have h0 : ∀ x, H (0, x) = x := fun x => by
    obtain ⟨t, y, rfl⟩ := T.cell_surjective x
    rw [hH]
    show (if t = t₀ then T.cell t (mid (0, y)) else T.cell t y) = _
    split_ifs
    · exact congrArg (T.cell t) (Subtype.ext (by simp [mid]; rfl))
    · rfl
  let e₁ : C(W, W) := H.comp ⟨fun x => (1, x), continuous_const.prodMk continuous_id⟩
  have h1 : ∀ t y, e₁ (T.cell t y) = if t = t₀ then T.cell t (η y) else T.cell t y := fun t y => by
    refine (hH 1 t y).trans ?_
    show (if t = t₀ then T.cell t (mid (1, y)) else T.cell t y) = _
    split_ifs
    · exact congrArg (T.cell t) (Subtype.ext (by simp [mid]; rfl))
    · rfl
  have hηzero : ∀ y, (∃ j, (η y) j = 0) → η y = y := fun y h => hη.1 (hfix _ h)
  have hsurj : Surjective e₁ := fun x => by
    obtain ⟨t, y, rfl⟩ := T.cell_surjective x
    by_cases ht : t = t₀
    · obtain ⟨y₀, rfl⟩ := hη.2 y
      exact ⟨T.cell t y₀, by rw [h1, if_pos ht]⟩
    · exact ⟨T.cell t y, by rw [h1, if_neg ht]⟩
  have hinj : Injective e₁ := by
    intro x x' e
    obtain ⟨t, y, rfl⟩ := T.cell_surjective x
    obtain ⟨t', y', rfl⟩ := T.cell_surjective x'
    by_cases ho : t = t₀ ∧ ∀ j, η y j ≠ 0
    · obtain ⟨h₀, hy⟩ := ho
      rw [h1, h1, if_pos h₀, h₀] at e
      by_cases ht : t' = t₀
      · rw [if_pos ht, ht] at e
        rw [hη.1 (hopen _ _ _ hy e).2, h₀, ht]
      · rw [if_neg ht] at e
        exact absurd (hopen _ _ _ hy e).1.symm ht
    by_cases ho' : t' = t₀ ∧ ∀ j, η y' j ≠ 0
    · obtain ⟨h₀, hy⟩ := ho'
      rw [h1, h1, if_pos h₀, h₀] at e
      by_cases ht : t = t₀
      · rw [if_pos ht, ht] at e
        rw [hη.1 (hopen _ _ _ hy e.symm).2, h₀, ht]
      · rw [if_neg ht] at e
        exact absurd (hopen _ _ _ hy e.symm).1.symm ht
    simp only [not_and, not_forall, not_not] at ho ho'
    have key : ∀ (t : Fin T.card) y, (t = t₀ → ∃ j, η y j = 0) →
        e₁ (T.cell t y) = T.cell t y := fun t y h => by
      rw [h1]
      split_ifs with ht
      · rw [hηzero y (h ht)]
      · rfl
    rwa [key t y ho, key t' y' ho'] at e
  let e : W ≃ₜ W :=
    e₁.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e₁ ⟨hinj, hsurj⟩)
  have hB : ∀ x ∈ B, ∀ s, H (s, x) = x := fun x hx s => by
    obtain ⟨t, y, rfl⟩ := T.cell_surjective x
    rw [hH]
    show (if t = t₀ then T.cell t (mid (s, y)) else T.cell t y) = _
    split_ifs with ht
    · subst ht
      rw [hmid s y ?_]
      by_contra hy
      push Not at hy
      obtain ⟨j, hj, -⟩ := (T.mem_boundary t y
        (by simp [Finset.filter_eq_empty_iff.2 fun j _ => hy j])).1 hx
      exact hy j hj
    · rfl
  exact ⟨e, { toContinuousMap := H, map_zero_left := h0, map_one_left := fun _ => rfl },
    fun y => (h1 t₀ y).trans (if_pos rfl), fun t ht y => (h1 t y).trans (if_neg ht),
    fun x hx => hB x hx 1, hB⟩

/-- **Maps of all tetrahedra fixed on their boundaries, as one homeomorphism of the space.** -/
theorem exists_homeomorph_of_cells [T2Space W] [CompactSpace W] (T : TetraSystem W B)
    (η : Fin T.card → C(stdSimplex ℝ (Fin 4), stdSimplex ℝ (Fin 4))) (hη : ∀ t, Bijective (η t))
    (hfix : ∀ t (y : stdSimplex ℝ (Fin 4)), (∃ j, y j = 0) → η t y = y) :
    ∃ e : W ≃ₜ W, (∀ t y, e (T.cell t y) = T.cell t (η t y)) ∧ ∀ x ∈ B, e x = x := by
  classical
  suffices h : ∀ s : Finset (Fin T.card), ∃ e : W ≃ₜ W,
      (∀ t y, e (T.cell t y) = if t ∈ s then T.cell t (η t y) else T.cell t y) ∧
        ∀ x ∈ B, e x = x by
    obtain ⟨e, he, heB⟩ := h Finset.univ
    exact ⟨e, fun t y => (he t y).trans (if_pos (Finset.mem_univ t)), heB⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Homeomorph.refl W, fun t y => by simp, fun x _ => rfl⟩
  | insert t₀ s ht ih =>
    obtain ⟨e, he, heB⟩ := ih
    obtain ⟨e₀, -, h₀, hne, hB₀, -⟩ := T.exists_homeomorph_of_cell t₀ (η t₀) (hη t₀) (hfix t₀)
    refine ⟨e₀.trans e, fun t y => ?_, fun x hx => by simp [hB₀ x hx, heB x hx]⟩
    rw [Homeomorph.trans_apply]
    rcases eq_or_ne t t₀ with rfl | h
    · rw [h₀, he, if_neg ht, if_pos (Finset.mem_insert_self t s)]
    · simp [hne t h, he, h]

end DefectTQFT.TetraSystem

end
