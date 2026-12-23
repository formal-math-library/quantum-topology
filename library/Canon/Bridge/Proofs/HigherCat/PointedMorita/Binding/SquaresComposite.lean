import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.Interval
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.Pasting
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.SquaresShape
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.ThinRow
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsFoldInert
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.CompositeCollapse
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.BinaryComposite

/-!
# Folded sections of binding squares and pastings are composite

A map from the unit cell spans an interval. So a section over the maps into a shape with one
direction of length two and the other of length one is composite as soon as it is at the map onto
the corners and on the two rows of length two. The rows of a pasted binding square are collapses
of edges, and at the map onto the corners the bar construction splits.

## Main results

* `Canon.MultiSimplex.exists_interval`
* `Canon.FoldGrid.isCompositeAlgebra_foldedSection_of_le_one`
* `Canon.FoldGrid.isCompositeAlgebra_foldedSection_pasting`
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

open MultiSimplex

/-- A map from the unit cell is onto the corners of the interval it spans. -/
theorem MultiSimplex.exists_interval {n : ℕ} {k : MultiSimplex n} (φ : one n ⟶ k) :
    ∃ (k' : MultiSimplex n) (g : k' ⟶ k), IsInterval g ∧ endsMap k' ≫ g = φ ∧
      ∀ i, ((φ i).toOrderHom 0 : ℕ) + (k' i).len = (φ i).toOrderHom 1 := by
  have hle : ∀ i, ((φ i).toOrderHom 0 : ℕ) ≤ (φ i).toOrderHom 1 :=
    fun i ↦ Fin.le_def.1 ((φ i).toOrderHom.monotone (Fin.zero_le _))
  have hlt : ∀ i, ((φ i).toOrderHom 1 : ℕ) ≤ (k i).len := fun i ↦ Fin.is_le _
  let k' : MultiSimplex n :=
    fun i ↦ ⦋((φ i).toOrderHom 1 : ℕ) - ((φ i).toOrderHom 0 : ℕ)⦌
  let g : k' ⟶ k := ofValues (fun i x ↦ ((φ i).toOrderHom 0 : ℕ) + x)
    (fun i x hx ↦ by have := hle i; have := hlt i; simp [k'] at hx; omega)
    (fun i x y h _ ↦ by omega)
  refine ⟨k', g, fun i x ↦ ?_, hom_ext_values fun i x ↦ ?_, fun i ↦ ?_⟩
  · show ((φ i).toOrderHom 0 : ℕ) + x = ((φ i).toOrderHom 0 : ℕ) + 0 + x
    omega
  · match x with
    | 0 => rfl
    | 1 =>
      show ((φ i).toOrderHom 0 : ℕ) + ((φ i).toOrderHom 1 - (φ i).toOrderHom 0 : ℕ) = _
      have := hle i
      omega
  · have := hle i
    simp [k']
    omega

namespace FoldGrid

variable {S : SymmetricMonoidalQuasicategory.{u}} {k : MultiSimplex 2}
  (A : NerveSection (nerveMap count) S.diagram)

/-- Folded sections at indices at most `1` are composite. -/
theorem isCompositeAlgebra_foldedSection_of_le_one (hk : ∀ i, (k i).len ≤ 1)
    (U : LowerSet (∀ i, Fin ((k i).len + 1))) : IsCompositeAlgebra (foldedSection U A) := by
  have : SSet.Quasicategory (((S.gridDiagram 2).obj (SegalGamma.mk 1)).obj (op (one 2))) :=
    S.isQuasicategory _
  exact isCompositeAlgebra_of_le_one hk _

/-- A row of a pasting is composite. -/
theorem isCompositeAlgebra_foldedSection_row {k' : MultiSimplex 2} (g : k' ⟶ k) (d e : Fin 2)
    (hde : d ≠ e) (hd : (k' d).len = 2) (he : (k' e).len = 0)
    (hgd : ∀ x, ((g d).toOrderHom x : ℕ) = x) :
    IsCompositeAlgebra (foldedSection (pullLower (upTo k 1) g) A) := by
  have : SSet.Quasicategory (((S.gridDiagram 2).obj (SegalGamma.mk 1)).obj (op (one 2))) :=
    S.isQuasicategory _
  set a : ℕ := ((g e).toOrderHom 0 : ℕ) with ha
  have hge : ∀ x, ((g e).toOrderHom x : ℕ) = a := fun x ↦ by
    rw [show x = 0 from Fin.ext (by omega)]
  by_cases ha' : a ≤ 1
  · let k'' : MultiSimplex 2 := fun i ↦ if i = d then ⦋1⦌ else ⦋0⦌
    have hlen : ∀ i, (k'' i).len = if i = d then 1 else 0 := fun i ↦ by
      simp only [k'']; split_ifs <;> rfl
    let h : k' ⟶ k'' := ofValues (fun i x ↦ if i = d ∧ ¬x + a ≤ 1 then 1 else 0)
      (fun i x _ ↦ by rw [hlen]; split_ifs <;> simp_all)
      (fun i x y hxy _ ↦ by
        by_cases hy : i = d ∧ ¬y + a ≤ 1
        · rw [if_pos hy]; split_ifs <;> omega
        · rw [if_neg hy, if_neg fun hx ↦ hy ⟨hx.1, fun hh ↦ hx.2 (by omega)⟩])
    rw [pullLower_upTo_row g h d e hde he hgd a hge (fun x ↦ ?_) (by rw [hlen, if_neg hde.symm]),
      ← pullback_foldedSection]
    · refine (isCompositeAlgebra_foldedSection_of_le_one A (k := k'') (fun i ↦ ?_) _
        ).pullback_collapse (g := h) (fun i j ↦ ?_) fun i ↦ ?_
      · rw [hlen]; split_ifs <;> omega
      · simp only [h, ofValues_apply, Fin.val_succ, Fin.val_castSucc]
        split_ifs <;> omega
      · by_cases hi : i = d
        · subst hi
          refine Or.inr ⟨a, fun x ↦ ?_⟩
          have hx := x.isLt
          simp only [h, ofValues_apply, true_and]
          split_ifs <;> omega
        · refine Or.inl fun x y _ ↦ Fin.ext ?_
          have hx := x.isLt
          have hy := y.isLt
          obtain rfl : i = e := by omega
          omega
    · simp only [h, ofValues_apply, true_and]
      split_ifs <;> simp_all
  · have hbot : pullLower (upTo k 1) g =
        pullLower (⊥ : LowerSet (∀ i, Fin ((one 2 i).len + 1)))
          (ofValues (fun i x ↦ if (x : ℕ) ≤ 0 then 0 else 1) (fun i x _ ↦ by simp; split_ifs <;> simp)
            (fun i x y hxy _ ↦ by split_ifs <;> omega) : k' ⟶ one 2) := by
      rw [pullLower_bot]
      refine pullLower_upTo_eq_bot g ?_
      rw [Fin.sum_univ_two]
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : d = 0 ∧ e = 1 ∨ d = 1 ∧ e = 0 := by omega
      all_goals omega
    rw [hbot, ← pullback_foldedSection]
    refine (isCompositeAlgebra_foldedSection_of_le_one A (k := one 2) (fun i ↦ le_rfl) _
      ).pullback_collapse (fun i j ↦ ?_) fun i ↦ ?_
    · simp only [ofValues_apply, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> omega
    · by_cases hi : i = d
      · subst hi
        refine Or.inr ⟨1, fun x ↦ ?_⟩
        have hx := x.isLt
        simp only [ofValues_apply]
        split_ifs <;> omega
      · refine Or.inl fun x y _ ↦ Fin.ext ?_
        have hx := x.isLt
        have hy := y.isLt
        obtain rfl : i = e := by omega
        omega

/-- **A pasting of binding squares is composite.** -/
theorem isCompositeAlgebra_foldedSection_pasting (d e : Fin 2) (hde : d ≠ e)
    (hd : (k d).len = 2) (he : (k e).len = 1) :
    IsCompositeAlgebra (foldedSection (upTo k 1) A) := by
  have hfull : ∃ z,
      SSet.IsColimitCylinder (barMap (foldedSection (upTo k 1) A) (endsMap k)) z := by
    refine exists_isColimitCylinder_barMap_foldedSection A hde.symm ?_ ?_ ?_ ?_
    · show (Fin.last (k d).len : ℕ) = 0 + 2
      rw [Fin.val_last, hd]
    · show (Fin.last (k e).len : ℕ) ≤ 0 + 1
      rw [Fin.val_last, he]
    · intro v hv _ _
      have hv' : (v e : ℕ) = 0 := congrArg Fin.val hv
      show _ ↔ (v d : ℕ) ≤ 0 + 1
      rw [mem_upTo, Fin.sum_univ_two]
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : d = 0 ∧ e = 1 ∨ d = 1 ∧ e = 0 := by omega
      all_goals omega
    · intro v hv _ _
      have hv' : (v e : ℕ) = 1 := (congrArg Fin.val hv).trans ((Fin.val_last _).trans he)
      show _ ↔ (v d : ℕ) ≤ 0
      rw [mem_upTo, Fin.sum_univ_two]
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : d = 0 ∧ e = 1 ∨ d = 1 ∧ e = 0 := by omega
      all_goals omega
  have : SSet.Quasicategory (((S.gridDiagram 2).obj (SegalGamma.mk 1)).obj (op (one 2))) :=
    S.isQuasicategory _
  intro φ
  suffices h : ∃ z, SSet.IsColimitCylinder (barMap (foldedSection (upTo k 1) A) φ) z by
    obtain ⟨z, hz⟩ := h
    exact ⟨z, hz.exists_homotopy⟩
  obtain ⟨k', g, hg, hφ, hlen⟩ := exists_interval φ
  have hcover : ∀ i : Fin 2, i = d ∨ i = e := fun i ↦ by omega
  by_cases hend : ∀ i, ((φ i).toOrderHom 0 : ℕ) = 0 ∧ ((φ i).toOrderHom 1 : ℕ) = (k i).len
  · obtain rfl : φ = endsMap k := hom_ext_values fun i x ↦ by
      match x with
      | 0 => exact (hend i).1
      | 1 => exact (hend i).2
    exact hfull
  rw [← hφ, isColimitCylinder_barMap_interval_iff _ hg (endsMap k'), pullback_foldedSection]
  have hbound : ∀ i, (k' i).len ≤ (k i).len := fun i ↦ by
    have := hlen i
    have := Fin.is_le ((φ i).toOrderHom 1)
    omega
  suffices h : IsCompositeAlgebra (foldedSection (pullLower (upTo k 1) g) A) by
    obtain ⟨z, H, hH, hz⟩ := h (endsMap k')
    exact ⟨z, _, H, hH, hz⟩
  by_cases hle : ∀ i, (k' i).len ≤ 1
  · exact isCompositeAlgebra_foldedSection_of_le_one A hle _
  obtain ⟨i, hi⟩ := not_forall.1 hle
  obtain rfl | rfl := hcover i
  · have hid : (k' i).len = 2 := by have := hbound i; omega
    have h0 : ((φ i).toOrderHom 0 : ℕ) = 0 ∧ ((φ i).toOrderHom 1 : ℕ) = (k i).len := by
      have := hlen i
      have := Fin.is_le ((φ i).toOrderHom 1)
      omega
    have he0 : (k' e).len = 0 := by
      by_contra hne
      refine hend fun j ↦ ?_
      obtain rfl | rfl := hcover j
      · exact h0
      · have := hlen j
        have := Fin.is_le ((φ j).toOrderHom 1)
        omega
    refine isCompositeAlgebra_foldedSection_row A g i e hde hid he0 fun x ↦ ?_
    have hg0 := congrArg (fun f : one 2 ⟶ k ↦ ((f i).toOrderHom 0 : ℕ)) hφ
    change ((g i).toOrderHom ((endsMap k' i).toOrderHom 0) : ℕ) = _ at hg0
    rw [hg i] at hg0 ⊢
    omega
  · have := hbound i
    omega

end FoldGrid

end Canon
