/-
Frames of a torsor of a split torus on two charts times an affine scheme.
-/
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Presentation
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Chart
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Transition
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Points
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Two charts times an affine scheme

Two charts `Spec R₀`, `Spec R₁` of `C` meeting in `Spec R` give the open pair `Spec (R₀ ⊗ A)`,
`Spec (R₁ ⊗ A)` of `C × Spec A` meeting in `Spec (R ⊗ A)`, naturally in `A`. Sections of a torsor
of a split torus on the two charts, differing by a point `t` of the torus, pull back to a frame of
the torsor on this pair.

## Main definitions

* `BunUnipotent.chartIncl`: the chart of the product.
* `BunUnipotent.TwoCharts`: two charts with sections of a torsor and their transition point.
* `BunUnipotent.TwoCharts.frame`, `BunUnipotent.TwoCharts.frameMap`: the frames on the products.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open BeilinsonDrinfeldGrassmannian
open scoped MonObj TensorProduct

namespace BunUnipotent

open Cospan

variable {k : Type u} [Field k] {C : Over (Spec (CommRingCat.of k))} {R R' : CommAlgCat.{u} k}

/-- The inclusion of the functions on a chart in those on the chart times `Spec A`. -/
abbrev chartLeft (R A : CommAlgCat.{u} k) : R ⟶ (chartFunctor R).obj A :=
  CommAlgCat.ofHom Algebra.TensorProduct.includeLeft

/-- The inclusion of `A` in the functions on a chart times `Spec A`. -/
abbrev chartRight (R A : CommAlgCat.{u} k) : A ⟶ (chartFunctor R).obj A :=
  CommAlgCat.ofHom Algebra.TensorProduct.includeRight

/-- The map `Spec (R ⊗ A) ⟶ C × Spec A` of a chart `Spec R ⟶ C`. -/
def chartIncl (j : affineBase R ⟶ C) (A : CommAlgCat.{u} k) :
    affineBase ((chartFunctor R).obj A) ⟶ C ⊗ affineBase A :=
  lift (affineMap (chartLeft R A) ≫ j) (affineMap (chartRight R A))

/-- The chart over `C`. -/
@[reassoc (attr := simp)]
theorem chartIncl_fst (j : affineBase R ⟶ C) (A : CommAlgCat.{u} k) :
    chartIncl j A ≫ fst _ _ = affineMap (chartLeft R A) ≫ j :=
  lift_fst _ _

/-- The chart over the parameter. -/
@[reassoc (attr := simp)]
theorem chartIncl_snd (j : affineBase R ⟶ C) (A : CommAlgCat.{u} k) :
    chartIncl j A ≫ snd _ _ = affineMap (chartRight R A) :=
  lift_snd _ _

/-- The point of the split torus of a character with values in an algebra. -/
def charPoint {X : Type u} [AddCommGroup X] {A : CommAlgCat.{u} k} (t : Multiplicative X →* A) :
    affineBase A ⟶ (Spec (CommRingCat.of (AddMonoidAlgebra k X))).asOver (Spec (CommRingCat.of k)) :=
  algHomEquivSpec (AddMonoidAlgebra.lift k A X t)

/-- Maps of spectra compose. -/
@[reassoc]
theorem affineMap_comp {A B D : CommAlgCat.{u} k} (f : A ⟶ B) (g : B ⟶ D) :
    affineMap (f ≫ g) = affineMap g ≫ affineMap f := by
  rw [affineMap, op_comp, Functor.map_comp]

/-- The points of the torus are natural in the algebra. -/
theorem affineMap_charPoint {X : Type u} [AddCommGroup X] {A B : CommAlgCat.{u} k} (f : A ⟶ B)
    (t : Multiplicative X →* A) :
    affineMap f ≫ charPoint t = charPoint (f.hom.toRingHom.toMonoidHom.comp t) := by
  refine (algHomEquivSpec_comp f.hom (AddMonoidAlgebra.lift k A X t)).symm.trans
    (congrArg algHomEquivSpec (AddMonoidAlgebra.algHom_ext (fun x => ?_) (Subsingleton.elim _ _)))
  simp

/-- Changes of the parameter commute with the projection to the chart. -/
theorem chartLeft_map {A B : CommAlgCat.{u} k} (f : A ⟶ B) :
    chartLeft R A ≫ (chartFunctor R).map f = chartLeft R B :=
  CommAlgCat.hom_ext (AlgHom.ext fun r => by simp [chartFunctor])

/-- Changes of the parameter commute with the projection to the parameter. -/
theorem chartRight_map {A B : CommAlgCat.{u} k} (f : A ⟶ B) :
    chartRight R A ≫ (chartFunctor R).map f = f ≫ chartRight R B :=
  CommAlgCat.hom_ext (AlgHom.ext fun r => by simp [chartFunctor])

/-- Restrictions commute with the projection to the chart. -/
theorem chartLeft_chartMap (a : R ⟶ R') (A : CommAlgCat.{u} k) :
    chartLeft R A ≫ (chartMap a).app A = a ≫ chartLeft R' A :=
  CommAlgCat.hom_ext (AlgHom.ext fun r => by simp [chartMap])

/-- Restrictions commute with the projection to the parameter. -/
theorem chartRight_chartMap (a : R ⟶ R') (A : CommAlgCat.{u} k) :
    chartRight R A ≫ (chartMap a).app A = chartRight R' A :=
  CommAlgCat.hom_ext (AlgHom.ext fun r => by simp [chartMap])

/-- The charts are natural in the parameter. -/
theorem map_chartIncl (j : affineBase R ⟶ C) {A B : CommAlgCat.{u} k} (f : A ⟶ B) :
    affineMap ((chartFunctor R).map f) ≫ chartIncl j A = chartIncl j B ≫ (C ◁ affineMap f) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, chartIncl_fst, Category.assoc, whiskerLeft_fst, chartIncl_fst,
      ← affineMap_comp_assoc, chartLeft_map]
  · rw [Category.assoc, chartIncl_snd, Category.assoc, whiskerLeft_snd, chartIncl_snd_assoc,
      ← affineMap_comp, ← affineMap_comp, chartRight_map]

/-- The restriction of a chart of the product. -/
theorem chartMap_chartIncl (a : R ⟶ R') (j : affineBase R ⟶ C) (A : CommAlgCat.{u} k) :
    affineMap ((chartMap a).app A) ≫ chartIncl j A = chartIncl (affineMap a ≫ j) A := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, chartIncl_fst, chartIncl_fst, ← affineMap_comp_assoc, chartLeft_chartMap,
      affineMap_comp_assoc]
  · rw [Category.assoc, chartIncl_snd, chartIncl_snd, ← affineMap_comp, chartRight_chartMap]

/-- The chart of the product is the base change of the chart. -/
theorem isPullback_chartIncl (j : affineBase R ⟶ C) (A : CommAlgCat.{u} k) :
    IsPullback (chartIncl j A) (affineMap (chartLeft R A)) (fst C (affineBase A)) j :=
  (isPullback_map_fst j (affineBase A)).of_iso' (specTensorIso R A) (Iso.refl _) (Iso.refl _)
    (Iso.refl _)
    (by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, Iso.refl_hom, Category.comp_id, lift_fst, chartIncl_fst]
        exact (specTensorIso_hom_fst_assoc j).trans rfl
      · simp only [Category.assoc, Iso.refl_hom, Category.comp_id, lift_snd, chartIncl_snd]
        exact specTensorIso_hom_snd.trans rfl)
    (by simp only [Iso.refl_hom, Category.comp_id]; exact specTensorIso_hom_fst.trans rfl)
    (by simp) (by simp)

/-- Two charts of `C` meeting in a third, with sections of a torsor of the split torus of `X` on
them that differ by a point of the torus on the overlap. -/
structure TwoCharts (X : Type u) [AddCommGroup X] (C : Over (Spec (CommRingCat.of k)))
    (F : SchemeTorsor ((Spec (CommRingCat.of (AddMonoidAlgebra k X))).asOver
      (Spec (CommRingCat.of k))) C) (R₀ R₁ R : CommAlgCat.{u} k) (a₀ : R₀ ⟶ R) (a₁ : R₁ ⟶ R) where
  /-- The first chart. -/
  chart₀ : affineBase R₀ ⟶ C
  /-- The second chart. -/
  chart₁ : affineBase R₁ ⟶ C
  isPullback : IsPullback (affineMap a₀) (affineMap a₁) chart₀ chart₁
  isOpenPair : IsOpenPair chart₀ chart₁
  /-- The section on the first chart. -/
  sect₀ : affineBase R₀ ⟶ F.tot
  /-- The section on the second chart. -/
  sect₁ : affineBase R₁ ⟶ F.tot
  /-- The transition point. -/
  point : Multiplicative X →* R
  sect₀_proj : sect₀ ≫ F.proj = chart₀
  sect₁_proj : sect₁ ≫ F.proj = chart₁
  transition : affineMap a₁ ≫ sect₁ = lift (affineMap a₀ ≫ sect₀)
    (charPoint point) ≫ F.act

namespace TwoCharts

variable {X : Type u} [AddCommGroup X] {R₀ R₁ : CommAlgCat.{u} k} {a₀ : R₀ ⟶ R} {a₁ : R₁ ⟶ R}
  {F : SchemeTorsor ((Spec (CommRingCat.of (AddMonoidAlgebra k X))).asOver
    (Spec (CommRingCat.of k))) C}

/-- The frame of the torsor on the two charts times `Spec A`. -/
@[reducible] def frame (c : TwoCharts X C F R₀ R₁ R a₀ a₁) (A : CommAlgCat.{u} k) :
    SchemeTorsor.TwoPieceFrame F (fst C (affineBase A)) where
  piece₀ := affineBase ((chartFunctor R₀).obj A)
  piece₁ := affineBase ((chartFunctor R₁).obj A)
  overlap := affineBase ((chartFunctor R).obj A)
  incl₀ := chartIncl c.chart₀ A
  incl₁ := chartIncl c.chart₁ A
  res₀ := affineMap ((chartMap a₀).app A)
  res₁ := affineMap ((chartMap a₁).app A)
  isPullback := by
    refine IsPullback.of_bot ?_ (by rw [chartMap_chartIncl, chartMap_chartIncl, c.isPullback.w])
      (isPullback_chartIncl c.chart₁ A)
    have h : IsPullback (affineMap ((chartMap a₀).app A)) (affineMap (chartLeft R A))
        (affineMap (chartLeft R₀ A)) (affineMap a₀) :=
      IsPullback.of_right (by rw [chartMap_chartIncl]; exact isPullback_chartIncl _ A)
        (by rw [← affineMap_comp, ← affineMap_comp, chartLeft_chartMap])
        (isPullback_chartIncl c.chart₀ A)
    rw [chartIncl_fst, ← affineMap_comp, chartLeft_chartMap, affineMap_comp]
    exact h.paste_vert c.isPullback
  isOpenPair := c.isOpenPair.of_isPullback (isPullback_chartIncl c.chart₀ A)
    (isPullback_chartIncl c.chart₁ A)
  sect₀ := affineMap (chartLeft R₀ A) ≫ c.sect₀
  sect₁ := affineMap (chartLeft R₁ A) ≫ c.sect₁
  point := affineMap (chartLeft R A) ≫ charPoint c.point
  sect₀_proj := by rw [Category.assoc, c.sect₀_proj, chartIncl_fst]
  sect₁_proj := by rw [Category.assoc, c.sect₁_proj, chartIncl_fst]
  transition := by
    rw [← affineMap_comp_assoc, chartLeft_chartMap, affineMap_comp_assoc, c.transition,
      ← affineMap_comp_assoc, chartLeft_chartMap, affineMap_comp_assoc, comp_lift_assoc]

/-- The frames are natural in the parameter. -/
@[reducible] def frameMap (c : TwoCharts X C F R₀ R₁ R a₀ a₁) {A B : CommAlgCat.{u} k} (f : A ⟶ B) :
    (c.frame B).Map (c.frame A) (C ◁ affineMap f) where
  map₀ := affineMap ((chartFunctor R₀).map f)
  map₁ := affineMap ((chartFunctor R₁).map f)
  mapOverlap := affineMap ((chartFunctor R).map f)
  map₀_incl := map_chartIncl _ f
  map₁_incl := map_chartIncl _ f
  res₀_map := (affineMap_comp _ _).symm.trans
    ((congrArg affineMap ((chartMap a₀).naturality f)).trans (affineMap_comp _ _))
  res₁_map := (affineMap_comp _ _).symm.trans
    ((congrArg affineMap ((chartMap a₁).naturality f)).trans (affineMap_comp _ _))
  map₀_sect := (affineMap_comp_assoc _ _ c.sect₀).symm.trans
    (congrArg (affineMap · ≫ c.sect₀) (chartLeft_map f))
  map₁_sect := (affineMap_comp_assoc _ _ c.sect₁).symm.trans
    (congrArg (affineMap · ≫ c.sect₁) (chartLeft_map f))
  map_point := (affineMap_comp_assoc _ _ (charPoint c.point)).symm.trans
    (congrArg (affineMap · ≫ charPoint c.point) (chartLeft_map f))

end TwoCharts

end BunUnipotent
