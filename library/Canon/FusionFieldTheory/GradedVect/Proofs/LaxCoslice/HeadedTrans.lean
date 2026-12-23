/-
Composites of homotopies of shifted cells which keep the first column.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.HeadedTail
import Canon.FusionFieldTheory.Proofs.Boundary.PathTriangle
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Composites of headed homotopies

Over an injectively fibrant diagram two homotopies of shifted cells with one first column, the
first ending where the second begins, are a horn, and so have a composite with the same first
column.

## Main results

* `FusionFieldTheory.Codiagonal.exists_headed_trans`: **composites keeping the first column.**
* `FusionFieldTheory.Codiagonal.exists_headed_tail_trans`: **and the outer faces.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits HigherCat
open CobordismLow.Local (Index)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory.Codiagonal

open Headed

/-- The inner horn in dimension two is weakly equivalent to its simplex. -/
theorem isWeakEquivalence_horn₂₁ :
    Canon.IsWeakEquivalence (Λ[2, 1] : SSet.Subcomplex (Δ[2] : SSet.{0})).ι := by
  have hδ : ∀ i : Fin 2, Canon.IsWeakEquivalence (SSet.stdSimplex.δ i : (Δ[0] : SSet.{0}) ⟶ _) :=
    fun i ↦ (Bridge.isWeakEquivalence_iff _).2 (IsWeakEquivalence.of_comp_right
      isWeakEquivalence_stdSimplex_one_from
      ((congrArg IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)).mp
        (isWeakEquivalence_id _)))
  have h₀₁ := Canon.IsWeakEquivalence.of_isPushout SSet.horn₂₁.isPushout.flip (hδ 0)
  refine (Canon.IsWeakEquivalence.comp_iff_right h₀₁).1 ((Bridge.isWeakEquivalence_iff _).2 ?_)
  rw [SSet.horn.ι_ι]
  exact IsWeakEquivalence.of_comp_right isWeakEquivalence_stdSimplex_two_from
    ((congrArg IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)).mp
      isWeakEquivalence_stdSimplex_one_from)

variable {X Y : Index 2 ⥤ SSet.{0}}

/-- The inclusion of the cylinder on the inner horn into the one on the triangle. -/
abbrev hornCylinder (X : Index 2 ⥤ SSet.{0}) :
    X ⋙ tensorRight (Λ[2, 1] : SSet.{0}) ⟶ X ⋙ tensorRight (Δ[2] : SSet.{0}) :=
  Functor.whiskerLeft X ((tensoringRight SSet.{0}).map (Λ[2, 1] : SSet.Subcomplex _).ι)

instance mono_hornCylinder : Mono (hornCylinder X) :=
  have : ∀ d, Mono ((hornCylinder X).app d) := fun d ↦
    have : ∀ l, Mono (((hornCylinder X).app d).app l) := fun _ ↦ (mono_iff_injective _).2
      fun _ _ hxy ↦ Prod.ext (congrArg Prod.fst hxy :) (Subtype.ext (congrArg Prod.snd hxy))
    NatTrans.mono_of_mono_app _
  NatTrans.mono_of_mono_app _

/-- It is a levelwise weak equivalence. -/
theorem isLevelwiseWeakEquivalence_hornCylinder :
    Canon.IsLevelwiseWeakEquivalence (hornCylinder X) := fun d ↦
  (Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_whiskerLeft (X.obj d)
    ((Bridge.isWeakEquivalence_iff _).1 isWeakEquivalence_horn₂₁))

/-- Two homotopies, the first ending where the second begins, are a family on the horn. -/
theorem exists_hornFamily (H H' : X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ Y)
    (h : ∀ d, SSet.ι₁ ≫ H.app d = SSet.ι₀ ≫ H'.app d) :
    ∃ u : X ⋙ tensorRight (Λ[2, 1] : SSet.{0}) ⟶ Y, ∀ d,
      X.obj d ◁ (SSet.horn₂₁.ι₀₁ : (Δ[1] : SSet.{0}) ⟶ _) ≫ u.app d = H.app d ∧
        X.obj d ◁ (SSet.horn₂₁.ι₁₂ : (Δ[1] : SSet.{0}) ⟶ _) ≫ u.app d = H'.app d := by
  let i₀₁ := (SSet.horn₂₁.ι₀₁ : (Δ[1] : SSet.{0}) ⟶ _)
  let i₁₂ := (SSet.horn₂₁.ι₁₂ : (Δ[1] : SSet.{0}) ⟶ _)
  have hp := fun d ↦ (SSet.horn₂₁.isPushout.{0}).map (tensorLeft (X.obj d))
  have hend : ∀ (A : SSet.{0}) (i : Fin 2), A ◁ SSet.stdSimplex.δ i =
      fst A Δ[0] ≫ lift (𝟙 A) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i.rev)) := fun A i ↦ by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    rw [whiskerLeft_snd, Category.assoc, lift_snd, SSet.comp_const]
    refine (congrArg (snd _ _ ≫ ·) (SSet.yonedaEquiv.injective (?_ : _ = _) :
      SSet.stdSimplex.δ i = (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i.rev) :
        (Δ[0] : SSet.{0}) ⟶ Δ[1]))).trans (SSet.comp_const _ _)
    rw [SSet.yonedaEquiv_const]
    revert i
    exact Fin.forall_fin_two.2 ⟨by decide, by decide⟩
  have hw : ∀ d, (X.obj d ◁ SSet.stdSimplex.δ 0) ≫ H.app d =
      (X.obj d ◁ SSet.stdSimplex.δ 1) ≫ H'.app d := fun d ↦ by
    rw [hend, hend, Category.assoc, Category.assoc]
    exact congrArg (fst _ _ ≫ ·) (h d)
  let u : X ⋙ tensorRight (Λ[2, 1] : SSet.{0}) ⟶ Y :=
    { app := fun d ↦ (hp d).desc (H.app d) (H'.app d) (hw d)
      naturality := fun d d' f ↦ by
        apply (hp d).hom_ext
        · refine (whisker_exchange_assoc _ i₀₁ _).trans ?_
          refine (congrArg (_ ≫ ·) ((hp d').inl_desc _ _ _)).trans ?_
          refine Eq.trans ?_ ((hp d).inl_desc_assoc _ _ (hw d) _).symm
          exact H.naturality f
        · refine (whisker_exchange_assoc _ i₁₂ _).trans ?_
          refine (congrArg (_ ≫ ·) ((hp d').inr_desc _ _ _)).trans ?_
          refine Eq.trans ?_ ((hp d).inr_desc_assoc _ _ (hw d) _).symm
          exact H'.naturality f }
  exact ⟨u, fun d ↦ ⟨(hp d).inl_desc _ _ (hw d), (hp d).inr_desc _ _ (hw d)⟩⟩

/-- A filling of the family on the horn has on the third side the outer ends. -/
theorem hornFilling_ends {H H' : X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ Y}
    {u : X ⋙ tensorRight (Λ[2, 1] : SSet.{0}) ⟶ Y}
    (hu : ∀ d, X.obj d ◁ (SSet.horn₂₁.ι₀₁ : (Δ[1] : SSet.{0}) ⟶ _) ≫ u.app d = H.app d ∧
      X.obj d ◁ (SSet.horn₂₁.ι₁₂ : (Δ[1] : SSet.{0}) ⟶ _) ≫ u.app d = H'.app d)
    {w : X ⋙ tensorRight (Δ[2] : SSet.{0}) ⟶ Y} (hw : hornCylinder X ≫ w = u) (d : Index 2) :
    SSet.ι₀ ≫ X.obj d ◁ SSet.stdSimplex.δ (1 : Fin 3) ≫ w.app d = SSet.ι₀ ≫ H.app d ∧
      SSet.ι₁ ≫ X.obj d ◁ SSet.stdSimplex.δ (1 : Fin 3) ≫ w.app d = SSet.ι₁ ≫ H'.app d := by
  have hL : ∀ (e : (Δ[1] : SSet.{0}) ⟶ Λ[2, 1]) (j : Fin 2),
      (Λ[2, 1] : SSet.Subcomplex _).ι.app (op ⦋0⦌) (e.app (op ⦋0⦌)
          (SSet.stdSimplex.obj₀Equiv.symm j)) =
        (SSet.stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{0}) ⟶ Δ[2]).app (op ⦋0⦌)
          (SSet.stdSimplex.obj₀Equiv.symm j) →
      lift (𝟙 (X.obj d)) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) ≫
          X.obj d ◁ SSet.stdSimplex.δ (1 : Fin 3) ≫ w.app d =
        lift (𝟙 (X.obj d)) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) ≫
          X.obj d ◁ e ≫ u.app d := fun e j he ↦ by
    rw [← hw]
    change _ = _ ≫ _ ≫ (X.obj d ◁ (Λ[2, 1] : SSet.Subcomplex _).ι) ≫ w.app d
    rw [lift_whiskerLeft_assoc, lift_whiskerLeft_assoc, lift_whiskerLeft_assoc, SSet.const_comp,
      SSet.const_comp, SSet.const_comp, he]
  exact ⟨(hL SSet.horn₂₁.ι₀₁ 0 (by decide)).trans (congrArg (_ ≫ ·) (hu d).1),
    (hL SSet.horn₂₁.ι₁₂ 1 (by decide)).trans (congrArg (_ ≫ ·) (hu d).2)⟩

variable {M : Index 2 ⥤ SSet.{0}} {z : (Functor.const _).obj (𝟙_ SSet.{0}) ⟶ onLevels colLevels ⋙ M}

/-- The family on the horn of homotopies with one first column has that first column. -/
theorem hornFamily_head {H H' : X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ onLevels shiftLevels ⋙ M}
    {u : X ⋙ tensorRight (Λ[2, 1] : SSet.{0}) ⟶ onLevels shiftLevels ⋙ M}
    (hu : ∀ d, X.obj d ◁ (SSet.horn₂₁.ι₀₁ : (Δ[1] : SSet.{0}) ⟶ _) ≫ u.app d = H.app d ∧
      X.obj d ◁ (SSet.horn₂₁.ι₁₂ : (Δ[1] : SSet.{0}) ⟶ _) ≫ u.app d = H'.app d)
    (hH : ∀ d, H.app d ≫ M.map (headMap d) = toUnit _ ≫ z.app d)
    (hH' : ∀ d, H'.app d ≫ M.map (headMap d) = toUnit _ ≫ z.app d) (d : Index 2) :
    u.app d ≫ M.map (headMap d) = toUnit _ ≫ z.app d := by
  apply ((SSet.horn₂₁.isPushout.{0}).map (tensorLeft (X.obj d))).hom_ext
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hu d).1).trans ?_)
    exact (hH d).trans ((congrArg (· ≫ z.app d) (toUnit_unique _ _)).trans (Category.assoc _ _ _))
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hu d).2).trans ?_)
    exact (hH' d).trans ((congrArg (· ≫ z.app d) (toUnit_unique _ _)).trans (Category.assoc _ _ _))

/-- **Composites keeping the first column.** Two homotopies with one first column, the first
ending where the second begins, have a composite with that first column. -/
theorem exists_headed_trans {M : Index 2 ⥤ SSet.{0}} (hM : Canon.IsInjectivelyFibrant M)
    (z : (Functor.const _).obj (𝟙_ SSet.{0}) ⟶ onLevels colLevels ⋙ M) {X : Index 2 ⥤ SSet.{0}}
    (H H' : X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ onLevels shiftLevels ⋙ M)
    (hH : ∀ d, H.app d ≫ M.map (headMap d) = toUnit _ ≫ z.app d)
    (hH' : ∀ d, H'.app d ≫ M.map (headMap d) = toUnit _ ≫ z.app d)
    (h : ∀ d, SSet.ι₁ ≫ H.app d = SSet.ι₀ ≫ H'.app d) :
    ∃ L : X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ onLevels shiftLevels ⋙ M,
      (∀ d, SSet.ι₀ ≫ L.app d = SSet.ι₀ ≫ H.app d) ∧
      (∀ d, SSet.ι₁ ≫ L.app d = SSet.ι₁ ≫ H'.app d) ∧
      ∀ d, L.app d ≫ M.map (headMap d) = toUnit _ ≫ z.app d := by
  obtain ⟨u, hu⟩ := exists_hornFamily H H' h
  obtain ⟨w, hw, hwh⟩ := exists_headed_extension hM z (hornCylinder X)
    isLevelwiseWeakEquivalence_hornCylinder u (hornFamily_head hu hH hH')
  refine ⟨Functor.whiskerLeft X ((tensoringRight SSet.{0}).map
    (SSet.stdSimplex.δ (1 : Fin 3))) ≫ w, fun d ↦ (hornFilling_ends hu hw d).1,
    fun d ↦ (hornFilling_ends hu hw d).2, fun d ↦ ?_⟩
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hwh d)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ z.app d) (toUnit_unique _ _))))

/-- **Composites keeping the first column and the outer faces.** If the outer faces of the two
homotopies stand still at `t`, a composite with the same first column has the same. -/
theorem exists_headed_tail_trans (hM : Canon.IsInjectivelyFibrant M)
    (H H' : X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ onLevels shiftLevels ⋙ M)
    (hH : ∀ d, H.app d ≫ M.map (headMap d) = toUnit _ ≫ z.app d)
    (hH' : ∀ d, H'.app d ≫ M.map (headMap d) = toUnit _ ≫ z.app d)
    (h : ∀ d, SSet.ι₁ ≫ H.app d = SSet.ι₀ ≫ H'.app d) (t : X ⟶ M)
    (hHt : ∀ d, H.app d ≫ M.map (tailNat.app d) = fst _ _ ≫ t.app d)
    (hH't : ∀ d, H'.app d ≫ M.map (tailNat.app d) = fst _ _ ≫ t.app d) :
    ∃ L : X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ onLevels shiftLevels ⋙ M,
      (∀ d, SSet.ι₀ ≫ L.app d = SSet.ι₀ ≫ H.app d) ∧
      (∀ d, SSet.ι₁ ≫ L.app d = SSet.ι₁ ≫ H'.app d) ∧
      (∀ d, L.app d ≫ M.map (headMap d) = toUnit _ ≫ z.app d) ∧
      ∀ d, L.app d ≫ M.map (tailNat.app d) = fst _ _ ≫ t.app d := by
  obtain ⟨u, hu⟩ := exists_hornFamily H H' h
  let t₂ : X ⋙ tensorRight (Δ[2] : SSet.{0}) ⟶ M :=
    { app := fun d ↦ fst _ _ ≫ t.app d
      naturality := fun d d' f ↦ by
        change (X.map f ▷ _) ≫ fst _ _ ≫ t.app d' = (fst _ _ ≫ t.app d) ≫ M.map f
        rw [whiskerRight_fst_assoc, t.naturality, Category.assoc] }
  obtain ⟨w, hw, hwh, hwt⟩ := exists_headed_tail_extension hM z (hornCylinder X)
    isLevelwiseWeakEquivalence_hornCylinder u (hornFamily_head hu hH hH') t₂
    (NatTrans.ext (funext fun d ↦ by
      apply ((SSet.horn₂₁.isPushout.{0}).map (tensorLeft (X.obj d))).hom_ext
      · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hu d).1).trans ?_)
        exact (hHt d).trans (by simp [t₂])
      · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hu d).2).trans ?_)
        exact (hH't d).trans (by simp [t₂])))
  refine ⟨Functor.whiskerLeft X ((tensoringRight SSet.{0}).map
    (SSet.stdSimplex.δ (1 : Fin 3))) ≫ w, fun d ↦ (hornFilling_ends hu hw d).1,
    fun d ↦ (hornFilling_ends hu hw d).2, fun d ↦ ?_, fun d ↦ ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hwh d)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ z.app d) (toUnit_unique _ _))))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (NatTrans.congr_app hwt d)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ t.app d) (whiskerLeft_fst _ _))

end FusionFieldTheory.Codiagonal
