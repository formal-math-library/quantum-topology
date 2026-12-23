import Canon.AlgebraicTopology.Quasicategory.FibrationCategory.HomotopyComplete
import Canon.CategoryTheory.InfinityOne.Cat
import Mathlib.AlgebraicTopology.ModelCategory.Bifibrant
import Mathlib.AlgebraicTopology.ModelCategory.Instances
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

universe w u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  HomotopicalAlgebra

namespace SSet

variable {X : SSet.{u}}

/-- The *loop space* `Ω(y, f)` of `y` at a point `f : e ⟶ y`, `e` final: a pull-back of `f` along
`f` (a limit cone over the cospan `e ⟶ y ⟵ e`), with the induced point `e ⟶ Ω(y, f)`: an edge of
the cone ∞-category from the cone with apex `e`, legs `1_e`, `1_e` and both squares degenerate.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Proposition 7.10.1.
See more: Riehl and Verity, The 2-category theory of quasi-categories, arXiv:1306.5144.
Catalogue: ht-con-loop-space-in-an-category-with-finite-limits. -/
structure LoopSpace {e y : X _⦋0⦌} (f : Edge e y) where
  /-- `e` is a final object -/
  isHomTerminal : IsHomTerminal X e
  /-- the pull-back cone, with apex `Ω(y, f)` -/
  cone : (coneSpace (hornCospan f f)) _⦋0⦌
  isLimitCone : IsLimitCone cone
  /-- the cone of the square `(1_e, 1_e, f, f)` -/
  pointCone : (coneSpace (hornCospan f f)) _⦋0⦌
  coneApex_pointCone : coneApex pointCone = e
  squareTriangle_pointCone (i : Fin 2) :
    squareTriangle (coneSquare pointCone horn₂₂.ι₀₂) i = X.σ 0 f.edge ∧
      squareTriangle (coneSquare pointCone horn₂₂.ι₁₂) i = X.σ 0 f.edge
  /-- the induced map of cones -/
  pointEdge : Edge pointCone cone

namespace LoopSpace

variable {e y : X _⦋0⦌} {f : Edge e y}

/-- The object `Ω(y, f)`, the apex of the pull-back cone.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Proposition 7.10.1.
See more: Riehl and Verity, The 2-category theory of quasi-categories, arXiv:1306.5144.
Catalogue: ht-con-loop-space-in-an-category-with-finite-limits. -/
noncomputable def obj (L : LoopSpace f) : X _⦋0⦌ := coneApex L.cone

/-- The point `f : e ⟶ Ω(y, f)`, the apex component of the induced map of cones.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Proposition 7.10.1.
See more: Riehl and Verity, The 2-category theory of quasi-categories, arXiv:1306.5144.
Catalogue: ht-con-loop-space-in-an-category-with-finite-limits. -/
noncomputable def point (L : LoopSpace f) : Edge e L.obj :=
  (L.pointEdge.map (pullback.snd _ _)).ofEq L.coneApex_pointCone rfl

end LoopSpace

/-- The *iterated loop spaces* `Ωⁿ(y, f)`: `Ω⁰(y, f) = y` (no data), and `Ω^{n+1}(y, f)` is a loop
space `Ω(y, f)` followed by `n` iterated loop spaces at its point.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Proposition 7.10.1.
See more: Riehl and Verity, The 2-category theory of quasi-categories, arXiv:1306.5144.
Catalogue: ht-con-loop-space-in-an-category-with-finite-limits. -/
def IteratedLoopSpace {e : X _⦋0⦌} (n : ℕ) {y : X _⦋0⦌} (f : Edge e y) : Type u :=
  match n, y, f with
  | 0, _, _ => PUnit
  | n + 1, _, f => Σ L : LoopSpace f, IteratedLoopSpace n L.point

/-- The object `Ωⁿ(y, f)` of a chain of iterated loop spaces.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Proposition 7.10.1.
See more: Riehl and Verity, The 2-category theory of quasi-categories, arXiv:1306.5144.
Catalogue: ht-con-loop-space-in-an-category-with-finite-limits. -/
noncomputable def IteratedLoopSpace.obj {e : X _⦋0⦌} (n : ℕ) (y : X _⦋0⦌) (f : Edge e y)
    (L : IteratedLoopSpace n f) : X _⦋0⦌ :=
  match n, y, f, L with
  | 0, y, _, _ => y
  | n + 1, _, _, ⟨L, L'⟩ => IteratedLoopSpace.obj n L.obj L.point L'

/-- The point `f : e ⟶ Ωⁿ(y, f)` induced on a chain of iterated loop spaces: `f` itself for
`n = 0`, and for `n + 1` the point of the last loop space of the chain (the chain
`y, Ω(y, f), Ω(Ω(y, f), f), …` carries its point along), so that `Ω^{n+1}(y, f)` is a loop space
`Ω(Ωⁿ(y, f), f)` at this point and `πₙ` is read at it.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Proposition 7.10.1.
See more: Riehl and Verity, The 2-category theory of quasi-categories, arXiv:1306.5144.
Catalogue: ht-con-loop-space-in-an-category-with-finite-limits. -/
noncomputable def IteratedLoopSpace.point {e : X _⦋0⦌} (n : ℕ) (y : X _⦋0⦌) (f : Edge e y)
    (L : IteratedLoopSpace n f) : Edge e (IteratedLoopSpace.obj n y f L) :=
  match n, y, f, L with
  | 0, _, f, _ => f
  | n + 1, _, _, ⟨L, L'⟩ => IteratedLoopSpace.point n L.obj L.point L'

namespace QCat

/-- `γ : C ⟶ L` is a *right Bousfield localisation*: it has a fully faithful left adjoint `F ⊣ γ`
(every `h Fun(A, L) ⥤ h Fun(A, C)`, `g ↦ F ∘ g`, is full and faithful).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 7.11.1.
See more: Lurie, Kerodon, Variant 6.3.3.11 (tag 04JR).
Catalogue: ht-def-right-bousfield-localization. -/
def IsRightBousfieldLocalization {C L : QCat.{u}} (γ : C ⟶ L) : Prop :=
  ∃ (F : L ⟶ C) (_ : Bicategory.Adjunction F γ), ∀ A : QCat.{u},
    ((Bicategory.postcomposing A L C).obj F).Full ∧
      ((Bicategory.postcomposing A L C).obj F).Faithful

/-- The comparison `Hom_L(x, y) ⟶ Hom_S(e, R y)` induced by a point `u : e ⟶ R(x)` (Yoneda):
maps `map y` with 2-simplices `(u, R(f), map y f)` depending on `f ∈ Hom_L(x, y)`, so that
`map y f = R(f) ∘ u`. For `x = X`, `R = R Map(X, -)`, `e` final and `u ↔ 1_X`, Cisinski's map.
Original citation: Cisinski, Higher Categories and Homotopical Algebra.
See more: Lurie, Kerodon, Proposition 8.3.1.3.
Catalogue: ht-con-canonical-comparison-map-hom-l-c-x-y-r-map-x-y. -/
structure YonedaComparison {L S : QCat.{u}} (R : L ⟶ S) {x : L.obj _⦋0⦌} {e : S.obj _⦋0⦌}
    (u : Edge e (R.hom.app _ x)) where
  /-- the comparison map at `y` -/
  map (y : L.obj _⦋0⦌) : L.obj.homSpace x y ⟶ S.obj.homSpace e (R.hom.app _ y)
  /-- the family of 2-simplices exhibiting `map y f` as `R(f) ∘ u` -/
  witness (y : L.obj _⦋0⦌) : Δ[2] ⊗ L.obj.homSpace x y ⟶ S.obj
  witness_δ₂ (y : L.obj _⦋0⦌) : ((stdSimplex.δ (2 : Fin 3) : Δ[1] ⟶ Δ[2]) ▷ _) ≫ witness y =
    fst _ _ ≫ yonedaEquiv.symm u.edge
  witness_δ₀ (y : L.obj _⦋0⦌) : ((stdSimplex.δ (0 : Fin 3) : Δ[1] ⟶ Δ[2]) ▷ _) ≫ witness y =
    uncurry (pullback.fst _ _ : L.obj.homSpace x y ⟶ _) ≫ R.hom
  witness_δ₁ (y : L.obj _⦋0⦌) : ((stdSimplex.δ (1 : Fin 3) : Δ[1] ⟶ Δ[2]) ▷ _) ≫ witness y =
    (Δ[1] ◁ map y) ≫ uncurry (pullback.fst _ _ : S.obj.homSpace e (R.hom.app _ y) ⟶ _)

end QCat

open SSet.modelCategoryQuillen in
/-- `N(Kan)` with the Kan–Quillen structure: final object `Δ[0]`, weak equivalences the weak
homotopy equivalences and fibrations the Kan fibrations.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.10.7.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040.
Catalogue: ht-def-mapping-space-in-a-model-category. -/
noncomputable def kanQuillenFibrationData :
    FibrationData (nerve (ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y)) where
  final := nerveEquiv.symm ⟨Δ[0], (isFibrant_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2
    inferInstance⟩
  weakEquivalences := {s | IsWeakEquivalence s.hom.hom}
  fibrations := {s | J.rlp s.hom.hom}

end SSet

namespace HomotopicalAlgebra

variable (C : Type (w + 1)) [Category.{w} C] [ModelCategory C]

/-- `N(C_f)` with the structure induced by the model category: final object `⊤_ C`, weak
equivalences and fibrations those of `C`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.10.7.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040.
Catalogue: ht-def-mapping-space-in-a-model-category. -/
noncomputable def fibrantObjectsFibrationData : SSet.FibrationData (nerve (FibrantObject C)) where
  final := nerveEquiv.symm ⟨⊤_ C, (isFibrant_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2
    ((fibration_iff _).2 ((fibrations C).id_mem _))⟩
  weakEquivalences := {s | WeakEquivalence s.hom.hom}
  fibrations := {s | Fibration s.hom.hom}

/-- A *mapping space* of `X`: a functor `Map(X, -) : C_f ⥤ Kan` whose nerve is homotopy
`w`-continuous, with a bijection `π₀ Map(X, Y) ≃ Hom_{ho(C)}(X, Y)` natural in fibrant `Y`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.10.7.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040.
Catalogue: ht-def-mapping-space-in-a-model-category. -/
structure MappingSpace (X : C) where
  /-- the functor `Map(X, -)` -/
  functor : FibrantObject C ⥤ ObjectProperty.FullSubcategory fun Y : SSet.{w} => SSet.KanComplex Y
  /-- (a) its nerve is homotopy continuous -/
  isHomotopyContinuous : SSet.FibrationData.IsHomotopyContinuous.{w}
    (fibrantObjectsFibrationData C) SSet.kanQuillenFibrationData (nerveMap functor)
  /-- (b) the bijection `π₀ Map(X, Y) ≃ Hom_{ho(C)}(X, Y)` -/
  π₀Equiv (Y : FibrantObject C) : SSet.π₀ (functor.obj Y).obj ≃
    ((weakEquivalences C).Q.obj X ⟶ (weakEquivalences C).Q.obj Y.obj)
  π₀Equiv_naturality {Y Y' : FibrantObject C} (g : Y ⟶ Y') (a : SSet.π₀ (functor.obj Y).obj) :
    π₀Equiv Y' (SSet.mapπ₀ (functor.map g).hom a) = π₀Equiv Y a ≫ (weakEquivalences C).Q.map g.hom

variable {C}

/-- `R : L ⟶ S` is the *derived mapping space* `R Map(X, -)` of `M`: `γ` and `δ` localise `N(C)`
and `N(Kan)` at the weak equivalences, and `R ∘ γ ∘ N(ι_f) ≅ δ ∘ N(Map(X, -))`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra.
See more: Hinich, Dwyer-Kan localization revisited, arXiv:1311.4128, §1.3, Theorem 1.3.3 and
Proposition 1.3.5; Bunk, An ∞-Categorical Localisation Functor for Diagrams of Simplicial Sets,
arXiv:2207.14608, Definition A.8.
Catalogue: ht-con-derived-mapping-space. -/
def MappingSpace.IsDerived {X : C} (M : MappingSpace C X) {L S : SSet.QCat.{w + 1}}
    (γ : (⟨nerve C, inferInstance⟩ : SSet.QCat.{w + 1}) ⟶ L)
    (δ : (⟨nerve (ObjectProperty.FullSubcategory fun Y : SSet.{w} => SSet.KanComplex Y),
      inferInstance⟩ : SSet.QCat.{w + 1}) ⟶ S) (R : L ⟶ S) : Prop :=
  SSet.QCat.IsLocalization γ {s | WeakEquivalence s.hom} ∧
    SSet.QCat.IsLocalization δ SSet.kanQuillenFibrationData.weakEquivalences ∧
    Nonempty (@Iso _ (Bicategory.homCategory _ S)
      ((ObjectProperty.homMk (nerveMap (FibrantObject.ι (C := C))) :
        (⟨nerve (FibrantObject C), inferInstance⟩ : SSet.QCat.{w + 1}) ⟶ _) ≫ γ ≫ R)
      (ObjectProperty.homMk (nerveMap M.functor) ≫ δ))

end HomotopicalAlgebra
