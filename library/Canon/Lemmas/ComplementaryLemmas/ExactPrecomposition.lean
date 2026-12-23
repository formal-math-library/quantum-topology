import Canon.AlgebraicTopology.KTheory.StableCategory.Spectral
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.Stable.ExactCriterion
import Canon.Lemmas.InfinityCat.SectionColimitFull
import Canon.Lemmas.InfinityCat.Stable.RightExactPrecomposition
import Canon.Lemmas.Quasicategory.EvalAtRestriction

/-!
# Precomposition with an exact functor is exact

Between stable ∞-categories a functor keeps zero objects and pushout squares exactly when it keeps
all finite colimits.  So finite colimits of exact functors are taken value by value, and
precomposition with an exact functor is an exact functor between categories of exact functors.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat

namespace ComplementaryLemmas

variable {A B C X Y : SSet.{u}}

/-- A right exact functor to a pointed ∞-category is exact. -/
theorem isExactFunctor_of_isRightExact [Quasicategory X] [Quasicategory Y] {F : X ⟶ Y}
    (hF : SSet.IsRightExact F) (hY : ∃ z, IsZeroVertex Y z) : IsExactFunctor F := by
  refine ⟨fun z hz => isZeroVertex_of_isStronglyInitial hY (isStronglyInitial_app_of_isRightExact hF
    (isStronglyInitial_of_isHomInitial hz.1)), fun _ _ _ _ _ _ _ _ _ τ₁ τ₂ h => ?_⟩
  obtain ⟨z, h₁, h₂⟩ := exists_square_map τ₁ τ₂
  have hz := (NerveSquare.isPushoutSquare_congr (τ₁ := (unitSquareTriangle 0 1).map z)
    (τ₂ := (unitSquareTriangle 1 0).map z) h₁ h₂).2.2.2 h
  exact (NerveSquare.isPushoutSquare_congr (τ₁ := (unitSquareTriangle 0 1).map (z ≫ F))
    (τ₂ := (unitSquareTriangle 1 0).map (z ≫ F)) (σ₁ := τ₁.map F) (σ₂ := τ₂.map F)
    (congrArg (F.app _) h₁) (congrArg (F.app _) h₂)).2.2.1
      (isPushoutSquare_comp_of_preserves ((isRightExact_iff_isColimitCocone F).1 hF _) hz)

/-- An exact functor of stable ∞-categories is right exact. -/
theorem isRightExact_of_isExactFunctor (hX : IsStableCategory X) (hY : IsStableCategory Y)
    {F : X ⟶ Y} (hF : IsExactFunctor F) : SSet.IsRightExact F := by
  have := hX.quasicategory
  have := hY.quasicategory
  obtain ⟨z, hz⟩ := hX.exists_zero
  exact isRightExact_of_map_pushoutSquares F (isStronglyInitial_of_isHomInitial hz.1)
    (isStronglyInitial_of_isHomInitial (hF.1 z hz).1)
    (hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable hX) _)
    fun w hw => (NerveSquare.isPushoutSquare_congr
      (τ₁ := ((unitSquareTriangle 0 1).map w).map F) (τ₂ := ((unitSquareTriangle 1 0).map w).map F)
      rfl rfl).2.2.1 (hF.2 _ _ hw)

/-- Exact functors compose. -/
theorem isExactFunctor_comp {F : A ⟶ B} {G : B ⟶ C} (hF : IsExactFunctor F)
    (hG : IsExactFunctor G) : IsExactFunctor (F ≫ G) :=
  ⟨fun z hz => hG.1 _ (hF.1 z hz), fun _ _ _ _ _ _ _ _ _ τ₁ τ₂ h =>
    (NerveSquare.isPushoutSquare_congr (τ₁ := (τ₁.map F).map G) (τ₂ := (τ₂.map F).map G)
      (σ₁ := τ₁.map (F ≫ G)) (σ₂ := τ₂.map (F ≫ G)) rfl rfl).2.2.1 (hG.2 _ _ (hF.2 _ _ h))⟩

/-- Precomposition with an exact functor, on exact functors. -/
noncomputable def exactPrecomp {F : A ⟶ B} (hF : IsExactFunctor F) (C : SSet.{u}) :
    (exactFunctors B C : SSet.{u}) ⟶ exactFunctors A C :=
  Subcomplex.lift ((exactFunctors B C).ι ≫ (MonoidalClosed.pre F).app C) <|
    range_le_fullSubcomplex (P := {G | IsExactFunctor (homOfVertex G)}) _ fun G => by
      change IsExactFunctor (homOfVertex _)
      rw [NatTrans.comp_app_apply, homOfVertex_pre_app_vertex]
      exact isExactFunctor_comp hF ((vertex_mem_fullSubcomplex_iff_pred _ G.1).1 G.2)

/-- Precomposition of exact functors is the restriction. -/
theorem exactPrecomp_ι {F : A ⟶ B} (hF : IsExactFunctor F) :
    exactPrecomp hF C ≫ (exactFunctors A C).ι =
      (exactFunctors B C).ι ≫ (MonoidalClosed.pre F).app C :=
  Subcomplex.lift_ι _ _

/-- Precomposition with the identity. -/
theorem exactPrecomp_id (h : IsExactFunctor (𝟙 A)) : exactPrecomp h C = 𝟙 _ := by
  rw [← cancel_mono (exactFunctors A C).ι, exactPrecomp_ι, MonoidalClosed.pre_id, NatTrans.id_app,
    Category.comp_id, Category.id_comp]

/-- Precomposition with a composite. -/
theorem exactPrecomp_comp {F : A ⟶ B} {G : B ⟶ X} (hF : IsExactFunctor F) (hG : IsExactFunctor G)
    (h : IsExactFunctor (F ≫ G)) : exactPrecomp h C = exactPrecomp hG C ≫ exactPrecomp hF C := by
  rw [← cancel_mono (exactFunctors A C).ι, exactPrecomp_ι, Category.assoc, exactPrecomp_ι,
    ← Category.assoc, exactPrecomp_ι, MonoidalClosed.pre_map, NatTrans.comp_app, Category.assoc]

/-- Exact functors between stable ∞-categories are the right exact ones. -/
theorem exactFunctors_eq (hA : IsStableCategory A) (hB : IsStableCategory B) :
    exactFunctors A B = rightExactFunctors A B := by
  have := hA.quasicategory
  have := hB.quasicategory
  have h (G : ((ihom A).obj B) _⦋0⦌) :
      IsExactFunctor (homOfVertex G) ↔ SSet.IsRightExact (homOfVertex G) :=
    ⟨isRightExact_of_isExactFunctor hA hB, fun h => isExactFunctor_of_isRightExact h hB.exists_zero⟩
  exact Subfunctor.ext (funext fun n => Set.ext fun x => forall_congr' fun f => h _)

/-- **Precomposition with an exact functor of stable ∞-categories is exact.** -/
theorem isExactFunctor_exactPrecomp (hA : IsStableCategory A) (hB : IsStableCategory B)
    (hC : IsStableCategory C) {F : A ⟶ B} (hF : IsExactFunctor F) :
    IsExactFunctor (exactPrecomp hF C) := by
  have := hA.quasicategory
  have := hB.quasicategory
  have := hC.quasicategory
  suffices h : ∀ (S : ((ihom B).obj C).Subcomplex) (T : ((ihom A).obj C).Subcomplex)
      (p : (S : SSet.{u}) ⟶ T), S = rightExactFunctors B C → T = rightExactFunctors A C →
        p ≫ T.ι = S.ι ≫ (MonoidalClosed.pre F).app C → IsExactFunctor p from
    h _ _ _ (exactFunctors_eq hB hC) (exactFunctors_eq hA hC) (exactPrecomp_ι hF)
  rintro _ _ p rfl rfl hp
  have hfin := hasFiniteColimits_of_stable hC
  have : Quasicategory (rightExactFunctors A C : SSet.{u}) := quasicategory_fullSubcomplex _
  have : Quasicategory (rightExactFunctors B C : SSet.{u}) := quasicategory_fullSubcomplex _
  refine isExactFunctor_of_isRightExact ((isRightExact_iff_isColimitCocone p).2 fun K _ h x hx =>
    preservesColimitsOfShape_of_exists p (fun q => ?_) _ _ hx)
    (exists_isZeroVertex_rightExactFunctors hfin hA.exists_zero)
  obtain ⟨h, x, h₀, hh, -, hd⟩ := exists_isColimitCocone_rightExactFunctors hfin K q
  refine ⟨h, x, h₀, hh, isColimitCocone_of_comp_fullSubcomplex_ι _ _
    (isColimitCocone_of_evalAt ?_ fun a => ?_)⟩
  · exact (congrArg (· ≫ p ≫ (rightExactFunctors A C).ι) hh.1).trans (SSet.const_comp x _)
  · have e : p ≫ (rightExactFunctors A C).ι ≫ SSet.evalAt C a =
        (rightExactFunctors B C).ι ≫ SSet.evalAt C (F.app _ a) := by
      rw [reassoc_of% hp, SSet.pre_app_comp_evalAt]
    have h' := hd (F.app _ a)
    rw [← e] at h'
    have e' : (SSet.evalAt C a).app _ (p.app _ x).1 = (SSet.evalAt C (F.app _ a)).app _ x.1 :=
      congrArg (fun φ => φ.app (op ⦋0⦌) x) e
    rwa [← e'] at h'

end ComplementaryLemmas
