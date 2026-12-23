import Canon.AlgebraicTopology.Quasicategory.ArrowCategory
import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial MonoidalClosed
  SimplicialCategory SimplicialObject.Truncated

namespace SSet

/-- The source projection `d¹ = ι₀ ≫ arrowEvalHomotopy X` is evaluation at the vertex `0`. -/
theorem arrowEvalHomotopy_source (X : SSet.{u}) :
    ι₀ ≫ arrowEvalHomotopy X =
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X :=
  rfl

/-- The target projection `d⁰ = ι₁ ≫ arrowEvalHomotopy X` is evaluation at the vertex `1`. -/
theorem arrowEvalHomotopy_target (X : SSet.{u}) :
    ι₁ ≫ arrowEvalHomotopy X =
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X :=
  rfl

/-- Restricted to the point of `X^{Δ¹}` given by an arrow `φ : Δ[1] ⟶ X`, the evaluation
homotopy is `φ` itself (as a homotopy `Δ[0] × Δ[1] ⟶ X`). -/
theorem whiskerRight_arrowEvalHomotopy {X : SSet.{u}} (φ : Δ[1] ⟶ X) :
    curry (fst Δ[1] Δ[0] ≫ φ) ▷ Δ[1] ≫ arrowEvalHomotopy X = snd Δ[0] Δ[1] ≫ φ := by
  rw [arrowEvalHomotopy, BraidedCategory.braiding_naturality_left_assoc, ← uncurry_eq,
    uncurry_curry, braiding_hom_fst_assoc]

/-- The component of the universal 2-cell at an arrow `φ : Δ[1] ⟶ X` (its whiskering by the
point `φ` of `X^{Δ¹}`) is the 2-cell of `h(X^{Δ⁰})` represented by `φ`. -/
theorem arrowTwoCellOf_point {X : SSet.{u}} (φ : Δ[1] ⟶ X) :
    Arrow.mk (arrowTwoCellOf (curry (fst Δ[1] Δ[0] ≫ φ))) =
      Arrow.mk (Truncated.HomotopyCategory.homMk
        (Edge.mk' (X := sHom Δ[0] X) (yonedaEquiv (curry (snd Δ[0] Δ[1] ≫ φ)))).toTruncated) := by
  apply Truncated.HomotopyCategory.congr_arrowMk_homMk
  change yonedaEquiv (curry _) = yonedaEquiv (curry _)
  rw [whiskerRight_arrowEvalHomotopy]

/-- The codomain 1-cell of the component of `ι` at an arrow `φ` is the constant map at the
target vertex of `φ`. -/
theorem arrowTwoCellOf_point_target {X : SSet.{u}} (φ : Δ[1] ⟶ X) :
    curry (fst Δ[1] Δ[0] ≫ φ) ≫ ι₁ ≫ arrowEvalHomotopy X =
      const (stdSimplex.obj₀Equiv.symm 1) ≫ φ := by
  change ι₁ ≫ curry (fst Δ[1] Δ[0] ≫ φ) ▷ Δ[1] ≫ arrowEvalHomotopy X = _
  rw [whiskerRight_arrowEvalHomotopy, ι₁_snd_assoc]

/-- Whiskering the universal 2-cell by the identity of `X^{Δ¹}` gives the universal 2-cell. -/
theorem arrowTwoCellOf_id (X : SSet.{u}) :
    Arrow.mk (arrowTwoCellOf (𝟙 ((ihom Δ[1]).obj X))) = Arrow.mk (arrowTwoCell X) := by
  apply Truncated.HomotopyCategory.congr_arrowMk_homMk
  change yonedaEquiv (curry _) = yonedaEquiv (curry _)
  rw [id_whiskerRight, Category.id_comp]

/-- For `X = Δ[1]` the universal 2-cell is not an endomorphism: its domain `d¹` and codomain
`d⁰` are distinct 1-cells `Δ[1]^{Δ¹} ⟶ Δ[1]` (evaluate at the identity arrow). -/
theorem arrowTwoCell_source_ne_target :
    homEquiv' _ _ (ι₀ ≫ arrowEvalHomotopy (Δ[1] : SSet.{u})) ≠
      homEquiv' _ _ (ι₁ ≫ arrowEvalHomotopy (Δ[1] : SSet.{u})) := by
  intro h
  have h₁ := congrArg (curry (fst Δ[1] Δ[0] ≫ 𝟙 (Δ[1] : SSet.{u})) ≫ ·)
    ((homEquiv' _ _).injective h)
  have h₀ : curry (fst Δ[1] Δ[0] ≫ 𝟙 (Δ[1] : SSet.{u})) ≫ ι₀ ≫ arrowEvalHomotopy Δ[1] =
      const (stdSimplex.obj₀Equiv.symm 0) ≫ 𝟙 _ := by
    change ι₀ ≫ curry (fst Δ[1] Δ[0] ≫ 𝟙 _) ▷ Δ[1] ≫ arrowEvalHomotopy _ = _
    rw [whiskerRight_arrowEvalHomotopy, ι₀_snd_assoc]
  rw [h₀, arrowTwoCellOf_point_target] at h₁
  have := congrArg (fun g : Δ[0] ⟶ (Δ[1] : SSet.{u}) ↦
    stdSimplex.obj₀Equiv (g.app _ (stdSimplex.obj₀Equiv.symm 0))) h₁
  revert this
  decide

/-- On objects, the comparison functor of the arrow quasi-category is the whiskered universal
2-cell: at a 1-cell `a : A ⟶ X^{Δ¹}` its value is `arrowTwoCellOf a` (the composite of the edge
of `ι` with the degenerate edge at `a` is the edge of `(a × Δ[1]) ≫ ev`). -/
theorem arrowComparison_obj {A X : SSet.{u}} (a : A ⟶ (ihom Δ[1]).obj X) :
    (arrowComparison A X).obj (Truncated.HomotopyCategory.mk (homEquiv' _ _ a)) =
      Arrow.mk (arrowTwoCellOf a) := by
  have key (x : ((truncation 2).obj (sHom A ((ihom Δ[1]).obj X))) _⦋0⦌₂)
      {y₀ y₁ : ((truncation 2).obj (sHom ((ihom Δ[1]).obj X) X)) _⦋0⦌₂}
      (e : Truncated.Edge y₀ y₁) :
      (Functor.LaxMonoidal.μ hoFunctor (sHom A _) (sHom _ X) ≫
        hoFunctor.map (eComp SSet A _ X)).toFunctor.map
          (Prod.mkHom (𝟙 (Truncated.HomotopyCategory.mk x)) (Truncated.HomotopyCategory.homMk e)) =
        Truncated.HomotopyCategory.homMk
          (((Truncated.Edge.id x).tensor e).map ((truncation 2).map (eComp SSet A _ X))) :=
    rfl
  refine (congrArg Arrow.mk (key _ _)).trans
    (Truncated.HomotopyCategory.congr_arrowMk_homMk _ _ ?_)
  apply Functor.HomObj.ext
  funext c g
  ext x
  rfl

/-- Whiskering the identity 2-cell of `p` gives identity arrows: every value of
`whiskerTwoCell A (𝟙 p)` is the identity of `p a`. -/
theorem whiskerTwoCell_id_obj (A : SSet.{u}) {Z X : SSet.{u}} (p : hoFunctor.obj (sHom Z X))
    (a : hoFunctor.obj (sHom A Z)) :
    (whiskerTwoCell A (𝟙 p)).obj a = Arrow.mk (𝟙 ((whiskerTwoCell A (𝟙 p)).obj a).left) := by
  simp only [whiskerTwoCell, CategoryTheory.Functor.map_id, NatTrans.id_app]
  rfl

/-- Whiskering is compatible with vertical composition of 2-cells: the whiskering of `κ ≫ λ` by
`a` is the whiskering of `κ` followed by that of `λ`. -/
theorem whiskerTwoCell_comp_obj_hom (A : SSet.{u}) {Z X : SSet.{u}}
    {p q r : hoFunctor.obj (sHom Z X)} (κ : p ⟶ q) (l : q ⟶ r) (a : hoFunctor.obj (sHom A Z)) :
    ((whiskerTwoCell A (κ ≫ l)).obj a).hom =
      ((whiskerTwoCell A κ).obj a).hom ≫ ((whiskerTwoCell A l).obj a).hom := by
  simp only [whiskerTwoCell, CategoryTheory.Functor.map_comp, NatTrans.comp_app, Arrow.mk_hom]

/-- For a quasi-category `X`, the universal 2-cell is a 2-cell `d¹ ⇒ d⁰` of Mathlib's strict
bicategory `SSet.QCat.bicategory` (the exponential `X^{Δ¹}` is a quasi-category by Mathlib's
instance): the 2-cell `CatEnrichedOrdinary.Hom.mk (arrowTwoCell X)` between the 1-cells
`d¹ = ι₀ ≫ arrowEvalHomotopy X` and `d⁰ = ι₁ ≫ arrowEvalHomotopy X` of `qCat₂` has base
`arrowTwoCell X`. (The 2-cell quiver is named explicitly: instance search does not find it
through `QCat`'s `⟶`.) -/
theorem exists_qCat_twoCell_base_eq_arrowTwoCell (X : SSet.{u}) [X.Quasicategory] :
    let E : QCat.{u} := ⟨(ihom Δ[1]).obj X, inferInstance⟩
    let Y : QCat.{u} := ⟨X, inferInstance⟩
    let d₁ : E ⟶ Y := ObjectProperty.homMk (ι₀ ≫ arrowEvalHomotopy X)
    let d₀ : E ⟶ Y := ObjectProperty.homMk (ι₁ ≫ arrowEvalHomotopy X)
    ∃ α : @Quiver.Hom (E ⟶ Y) (QCat.bicategory.homCategory E Y).toQuiver d₁ d₀,
      CatEnrichedOrdinary.Hom.base α = arrowTwoCell X :=
  ⟨CatEnrichedOrdinary.Hom.mk (arrowTwoCell X), rfl⟩

/-- Degenerate case of the comparison functor: on the constant homotopy
`f ≫ curry (snd Δ[1] X) : A ⟶ X^{Δ¹}` at a 1-cell `f : A ⟶ X` its value is the identity arrow
of `f` in `h(X^A)`. -/
theorem arrowComparison_obj_const {A X : SSet.{u}} (f : A ⟶ X) :
    (arrowComparison A X).obj
        (Truncated.HomotopyCategory.mk (homEquiv' _ _ (f ≫ curry (snd Δ[1] X)))) =
      Arrow.mk (𝟙 (Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sHom A X))
        (homEquiv' A X f))) := by
  rw [arrowComparison_obj]
  have key : (f ≫ curry (snd Δ[1] X)) ▷ Δ[1] ≫ arrowEvalHomotopy X = fst A Δ[1] ≫ f := by
    rw [comp_whiskerRight, Category.assoc, arrowEvalHomotopy,
      BraidedCategory.braiding_naturality_left_assoc, ← uncurry_eq, uncurry_curry,
      braiding_hom_snd, whiskerRight_fst]
  refine (Truncated.HomotopyCategory.congr_arrowMk_homMk _
    (Truncated.Edge.id (X := (truncation 2).obj (sHom A X)) (homEquiv' A X f)) ?_).trans
    (congrArg Arrow.mk (Truncated.HomotopyCategory.homMk_id _))
  change yonedaEquiv (curry _) = _
  rw [key]
  apply Functor.HomObj.ext
  funext c g
  ext x
  rfl

/-- Agreement with Mathlib's whiskering on 1-cells: for quasi-categories `A, Z, X`, a 2-cell
`κ : p ⇒ q` of `SSet.QCat.bicategory` and a 1-cell `a : A ⟶ Z`, the value of `whiskerTwoCell`
at `a` is the base of `Bicategory.whiskerLeft a κ` (up to the identification of its endpoints
`p a`, `q a` with the 1-cells `a ≫ p`, `a ≫ q`). -/
theorem whiskerTwoCell_obj_hom_heq_whiskerLeft {A Z X : QCat.{u}} {p q : Z ⟶ X}
    (κ : @Quiver.Hom (Z ⟶ X) (QCat.bicategory.homCategory Z X).toQuiver p q) (a : A ⟶ Z) :
    HEq ((whiskerTwoCell A.obj (CatEnrichedOrdinary.Hom.base κ)).obj
        (CatEnrichedOrdinary.homEquiv a)).hom
      (CatEnrichedOrdinary.Hom.base (Bicategory.whiskerLeft a κ)) := by
  refine HEq.trans ?_ (eqToHom_comp_heq _ _).symm
  refine HEq.trans ?_ (comp_eqToHom_heq _ _).symm
  rfl

/-- Agreement with Mathlib's whiskering on 2-cells: for quasi-categories `A, Z, X`, a 2-cell
`κ : p ⇒ q` and a 2-cell `θ : a ⇒ a'` between 1-cells `A ⟶ Z` of `SSet.QCat.bicategory`, the
source component of the naturality square `whiskerTwoCell A κ` assigns to `θ` is the base of
`Bicategory.whiskerRight θ p`. -/
theorem whiskerTwoCell_map_left_heq_whiskerRight {A Z X : QCat.{u}} {p q : Z ⟶ X}
    (κ : @Quiver.Hom (Z ⟶ X) (QCat.bicategory.homCategory Z X).toQuiver p q) {a a' : A ⟶ Z}
    (θ : @Quiver.Hom (A ⟶ Z) (QCat.bicategory.homCategory A Z).toQuiver a a') :
    HEq ((whiskerTwoCell A.obj (CatEnrichedOrdinary.Hom.base κ)).map
        (CatEnrichedOrdinary.Hom.base θ)).left
      (CatEnrichedOrdinary.Hom.base (Bicategory.whiskerRight θ p)) := by
  refine HEq.trans ?_ (eqToHom_comp_heq _ _).symm
  refine HEq.trans ?_ (comp_eqToHom_heq _ _).symm
  rfl

end SSet
