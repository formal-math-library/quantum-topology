import Canon.AlgebraicTopology.HomotopyColimit.Basic
import Canon.AlgebraicTopology.SimplicialSet.Pointed
import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

universe w v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite HomotopicalAlgebra

namespace CategoryTheory.SimplicialCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- For a diagram `F : J ⥤ C` in a simplicial category and any `E : J ⥤ sSet`, the natural
transformation `E ⟶ ∗ ⟶ Map(lim F, F)` picking, at `j`, the vertex of the projection
`lim F ⟶ F j`.
See more: Schwede, Symmetric spectra, §3, unnumbered, opening paragraphs before Definition 3.1.
Catalogue: ht-def-homotopy-fixed-points-4. -/
noncomputable def limitVertex {J : Type*} [Category J] (E : J ⥤ SSet.{v}) (F : J ⥤ C)
    [HasLimit F] : E ⟶ F ⋙ (sHomFunctor C).obj (op (limit F)) where
  app j := toUnit _ ≫ eHomEquiv SSet (limit.π F j)
  naturality j j' h := by
    have key : eHomEquiv SSet (limit.π F j) ≫ eHomWhiskerLeft SSet (limit F) (F.map h) =
        eHomEquiv SSet (limit.π F j') := by
      rw [← limit.w F h, eHomEquiv_comp, eHomWhiskerLeft, unitors_inv_equal,
        rightUnitor_inv_naturality_assoc, tensorHom_def_assoc]
    exact (comp_toUnit_assoc _ _).trans
      ((congrArg (toUnit (E.obj j) ≫ ·) key).symm.trans (Category.assoc _ _ _).symm)

end CategoryTheory.SimplicialCategory

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [CategoryWithWeakEquivalences C] [CategoryWithFibrations C]
  [HasTerminal C] [HasPullbacks C]

/-- A square `t ≫ r = l ≫ b` (`W → X → Y`, `W → Z → Y`) is homotopy cartesian if for a fibrant
replacement `y : Y ⟶ Y'` and factorisations `X ⟶ X' ⟶ Y'`, `Z ⟶ Z' ⟶ Y'` of `r ≫ y`, `b ≫ y`
into a weak equivalence followed by a fibration, `W ⟶ X' ×_{Y'} Z'` is a weak equivalence.
See more: Schwede, Symmetric spectra, Definition 3.1 (fifth bullet, with square (3.2)).
Catalogue: ht-def-strict-genuine-homotopically-correct-fibration-of-g-objects. -/
def IsHomotopyCartesian {W X Z Y : C} (t : W ⟶ X) (l : W ⟶ Z) (r : X ⟶ Y) (b : Z ⟶ Y) : Prop :=
  t ≫ r = l ≫ b ∧ ∃ (Y' X' Z' : C) (y : Y ⟶ Y') (x : X ⟶ X') (z : Z ⟶ Z') (p : X' ⟶ Y')
    (q : Z' ⟶ Y') (_ : x ≫ p = r ≫ y) (_ : z ≫ q = b ≫ y) (hw : (t ≫ x) ≫ p = (l ≫ z) ≫ q),
    IsFibrant Y' ∧ WeakEquivalence y ∧ WeakEquivalence x ∧ WeakEquivalence z ∧ Fibration p ∧
      Fibration q ∧ WeakEquivalence (pullback.lift (t ≫ x) (l ≫ z) hw)

end HomotopicalAlgebra

namespace Action

variable {C : Type u} [Category.{v} C] {G : Type w} [Group G]

variable (C) in
/-- The diagram `SingleObj H ⥤ C` of a `G`-object restricted to a subgroup `H`.
See more: Schwede, Symmetric spectra, §3, unnumbered, opening paragraphs before Definition 3.1.
Catalogue: ht-def-fixed-points. -/
def fixedPointDiagram (H : Subgroup G) : Action C G ⥤ SingleObj H ⥤ C :=
  res C H.subtype ⋙ (functorCategoryEquivalence C H).functor

variable (C) in
/-- The fixed points `X^H` of a `G`-object `X` for a subgroup `H`: the limit of `X` as a diagram
`SingleObj H ⥤ C` (Schwede's equaliser of `X ⇉ map(H, X)`), as a functor `GC ⥤ C`.
See more: Schwede, Symmetric spectra, §3, unnumbered, opening paragraphs before Definition 3.1.
Catalogue: ht-def-fixed-points. -/
noncomputable def fixedPointsFunctor (H : Subgroup G) [HasLimitsOfShape (SingleObj H) C] :
    Action C G ⥤ C :=
  fixedPointDiagram C H ⋙ lim

section Homotopy

variable [SimplicialCategory C]

/-- Auxiliary: the equivariant mapping functor `X ↦ (A ↦ Hom_H(E, Map(A, X)))` of
`H`-equivariant maps from any `G`-simplicial set `E` to the mapping spaces `Map(A, X)` (`H` acting
through `X`); `map(E, X)^H` represents it. The print uses it at `E = ∗` and `E = EG`.
See more: Schwede, Symmetric spectra, §3, unnumbered, opening paragraphs before Definition 3.1
(auxiliary; the printed notion is `homotopyFixedPointsFunctorEG`).
Catalogue: ht-def-homotopy-fixed-points-4. -/
noncomputable def homotopyFixedPointsFunctor (E : Action SSet.{v} G) (H : Subgroup G) :
    Action C G ⥤ Cᵒᵖ ⥤ Type v :=
  fixedPointDiagram C H ⋙ (SimplicialCategory.sHomFunctor C ⋙
    Functor.whiskeringRight (SingleObj H) C SSet.{v} ⋙
      (Functor.whiskeringRight (SingleObj H ⥤ C) (SingleObj H ⥤ SSet.{v}) (Type v)).obj
        (coyoneda.obj (op ((fixedPointDiagram SSet.{v} H).obj E)))).flip

/-- Auxiliary: the object `map(E, X)^H` representing `A ↦ Hom_H(E, Map(A, X))`, for any
`G`-simplicial set `E`.
See more: Schwede, Symmetric spectra, §3, unnumbered, opening paragraphs before Definition 3.1
(auxiliary; the printed notion is `homotopyFixedPointsEG`).
Catalogue: ht-def-homotopy-fixed-points-4. -/
noncomputable abbrev homotopyFixedPoints (E : Action SSet.{v} G) (H : Subgroup G)
    (X : Action C G) [((homotopyFixedPointsFunctor E H).obj X).IsRepresentable] : C :=
  ((homotopyFixedPointsFunctor E H).obj X).reprX

/-- Auxiliary: the comparison `X^H ⟶ map(E, X)^H` induced by `E ⟶ ∗`, for any `G`-simplicial
set `E` and any representing object.
See more: Schwede, Symmetric spectra, §3, unnumbered, opening paragraphs before Definition 3.1
(auxiliary; the printed notion is `toHomotopyFixedPointsEG`).
Catalogue: ht-def-homotopy-fixed-points-4. -/
noncomputable def toHomotopyFixedPoints {E : Action SSet.{v} G} {H : Subgroup G}
    {X : Action C G} [HasLimitsOfShape (SingleObj H) C] {Z : C}
    (R : ((homotopyFixedPointsFunctor E H).obj X).RepresentableBy Z) :
    (fixedPointsFunctor C H).obj X ⟶ Z :=
  R.homEquiv.symm (SimplicialCategory.limitVertex ((fixedPointDiagram SSet.{v} H).obj E)
    ((fixedPointDiagram C H).obj X))

/-- Auxiliary: the map `map(E, X)^H ⟶ map(E, Y)^H` induced by `f : X ⟶ Y`, for any
`G`-simplicial set `E` and representing objects.
See more: Schwede, Symmetric spectra, §3, unnumbered, opening paragraphs before Definition 3.1
(auxiliary; the printed notion is `homotopyFixedPointsMapEG`).
Catalogue: ht-def-homotopy-fixed-points-4. -/
noncomputable def homotopyFixedPointsMap {E : Action SSet.{v} G} {H : Subgroup G}
    {X Y : Action C G} (f : X ⟶ Y) {ZX ZY : C}
    (RX : ((homotopyFixedPointsFunctor E H).obj X).RepresentableBy ZX)
    (RY : ((homotopyFixedPointsFunctor E H).obj Y).RepresentableBy ZY) : ZX ⟶ ZY :=
  RY.homEquiv.symm (((homotopyFixedPointsFunctor E H).map f).app (op ZX) (RX.homEquiv (𝟙 ZX)))

variable (G) in
/-- The free contractible `G`-simplicial set `EG`: its `n`-simplices are `G^{n+1}` (here
`Fin (n + 1) → G`, with `G` shrunk to the universe of `SSet`), the simplicial operators act by
precomposition and `g` acts diagonally by left multiplication.
Not claimed: contractibility (no lemma here).
See more: Schwede, Symmetric spectra, §3, unnumbered, opening paragraphs before Definition 3.1
(the description of `EG` there).
Catalogue: ht-def-homotopy-fixed-points-4. -/
noncomputable def simplicialEG [Small.{v} G] : Action SSet.{v} G where
  V :=
    { obj n := Fin (n.unop.len + 1) → Shrink.{v} G
      map f := ↾fun x => x ∘ f.unop.toOrderHom }
  ρ :=
    { toFun g :=
        { app _ := ↾fun x i => equivShrink G (g * (equivShrink G).symm (x i)) }
      map_one' := NatTrans.ext <| funext fun _ => by
        refine ConcreteCategory.hom_ext _ _ fun x => funext fun i => ?_
        exact (congrArg (equivShrink G) (one_mul _)).trans (Equiv.apply_symm_apply _ _)
      map_mul' g g' := NatTrans.ext <| funext fun _ => by
        refine ConcreteCategory.hom_ext _ _ fun x => funext fun i => ?_
        exact congrArg (equivShrink G) ((mul_assoc _ _ _).trans
          (congrArg (g * ·) (Equiv.symm_apply_apply _ _).symm)) }

/-- The equivariant mapping functor `X ↦ (A ↦ Hom_H(EG, Map(A, X)))` at `E = EG`
(`simplicialEG`); `map(EG, X)^H` represents it.
See more: Schwede, Symmetric spectra, §3, unnumbered, opening paragraphs before Definition 3.1.
Catalogue: ht-def-homotopy-fixed-points-4. -/
noncomputable def homotopyFixedPointsFunctorEG [Small.{v} G] (H : Subgroup G) :
    Action C G ⥤ Cᵒᵖ ⥤ Type v :=
  homotopyFixedPointsFunctor (simplicialEG G) H

/-- The homotopy fixed points `X^{hH} = map(EG, X)^H`, `EG = simplicialEG G`: the object
representing `A ↦ Hom_H(EG, Map(A, X))`.
See more: Schwede, Symmetric spectra, §3, unnumbered, opening paragraphs before Definition 3.1.
Catalogue: ht-def-homotopy-fixed-points-4. -/
noncomputable abbrev homotopyFixedPointsEG [Small.{v} G] (H : Subgroup G) (X : Action C G)
    [((homotopyFixedPointsFunctorEG H).obj X).IsRepresentable] : C :=
  ((homotopyFixedPointsFunctorEG H).obj X).reprX

/-- The comparison `X^H ⟶ X^{hH}` induced by `EG ⟶ ∗` (`EG = simplicialEG G`), for any
representing object of `X^{hH}`.
See more: Schwede, Symmetric spectra, §3, unnumbered, opening paragraphs before Definition 3.1.
Catalogue: ht-def-homotopy-fixed-points-4. -/
noncomputable def toHomotopyFixedPointsEG [Small.{v} G] {H : Subgroup G} {X : Action C G}
    [HasLimitsOfShape (SingleObj H) C] {Z : C}
    (R : ((homotopyFixedPointsFunctorEG H).obj X).RepresentableBy Z) :
    (fixedPointsFunctor C H).obj X ⟶ Z :=
  toHomotopyFixedPoints R

/-- The map `f^{hH} : X^{hH} ⟶ Y^{hH}` induced by `f : X ⟶ Y` (`EG = simplicialEG G`), for
representing objects.
See more: Schwede, Symmetric spectra, §3, unnumbered, opening paragraphs before Definition 3.1, and
square (3.2) of Definition 3.1.
Catalogue: ht-def-homotopy-fixed-points-4. -/
noncomputable def homotopyFixedPointsMapEG [Small.{v} G] {H : Subgroup G} {X Y : Action C G}
    (f : X ⟶ Y) {ZX ZY : C} (RX : ((homotopyFixedPointsFunctorEG H).obj X).RepresentableBy ZX)
    (RY : ((homotopyFixedPointsFunctorEG H).obj Y).RepresentableBy ZY) : ZX ⟶ ZY :=
  homotopyFixedPointsMap f RX RY

end Homotopy

variable (C G)

/-- The weak (underlying, naive) `G`-equivalences: maps whose underlying map is a weak
equivalence of `C`.
See more: Schwede, Symmetric spectra, Definition 3.1 (first bullet).
Catalogue: ht-def-underlying-naive-equivalence-of-g-objects. -/
def underlyingWeakEquivalences [CategoryWithWeakEquivalences C] : MorphismProperty (Action C G) :=
  (weakEquivalences C).inverseImage (forget C G)

/-- The weak (underlying, naive) `G`-fibrations: maps whose underlying map is a fibration of `C`.
See more: Schwede, Symmetric spectra, Definition 3.1 (third bullet).
Catalogue: ht-def-underlying-naive-fibration-of-g-objects. -/
def underlyingFibrations [CategoryWithFibrations C] : MorphismProperty (Action C G) :=
  (fibrations C).inverseImage (forget C G)

/-- The strong (genuine) `G`-equivalences: `f^H : X^H ⟶ Y^H` is a weak equivalence for every
subgroup `H` of `G`.
See more: Schwede, Symmetric spectra, Definition 3.1 (second bullet).
Catalogue: ht-def-strong-genuine-equivalence-of-g-objects. -/
def strongWeakEquivalences [CategoryWithWeakEquivalences C]
    [∀ H : Subgroup G, HasLimitsOfShape (SingleObj H) C] : MorphismProperty (Action C G) :=
  fun _ _ f => ∀ H : Subgroup G, weakEquivalences C ((fixedPointsFunctor C H).map f)

/-- The strong (genuine) `G`-fibrations: `f^H : X^H ⟶ Y^H` is a fibration for every subgroup `H`.
See more: Schwede, Symmetric spectra, Definition 3.1 (fourth bullet).
Catalogue: ht-def-strong-genuine-fibration-of-g-objects. -/
def strongFibrations [CategoryWithFibrations C]
    [∀ H : Subgroup G, HasLimitsOfShape (SingleObj H) C] : MorphismProperty (Action C G) :=
  fun _ _ f => ∀ H : Subgroup G, fibrations C ((fixedPointsFunctor C H).map f)

/-- Auxiliary: strong `G`-fibrations `f` such that for every subgroup `H` the square
`X^H ⟶ map(E, X)^H`, `f^H`, `f^{hH}`, `Y^H ⟶ map(E, Y)^H` (3.2) is homotopy cartesian, for any
`G`-simplicial set `E`.
See more: Schwede, Symmetric spectra, Definition 3.1 (fifth bullet, with square (3.2))
(auxiliary; the printed notion is `strictFibrationsEG`).
Catalogue: ht-def-strict-genuine-homotopically-correct-fibration-of-g-objects. -/
def strictFibrations [CategoryWithWeakEquivalences C] [CategoryWithFibrations C] [HasTerminal C]
    [HasPullbacks C] [∀ H : Subgroup G, HasLimitsOfShape (SingleObj H) C] [SimplicialCategory C]
    (E : Action SSet.{v} G) : MorphismProperty (Action C G) :=
  fun X Y f => strongFibrations C G f ∧ ∀ H : Subgroup G, ∃ (ZX ZY : C)
    (RX : ((homotopyFixedPointsFunctor E H).obj X).RepresentableBy ZX)
    (RY : ((homotopyFixedPointsFunctor E H).obj Y).RepresentableBy ZY),
    IsHomotopyCartesian (toHomotopyFixedPoints RX) ((fixedPointsFunctor C H).map f)
      (homotopyFixedPointsMap f RX RY) (toHomotopyFixedPoints RY)

/-- The strict `G`-fibrations: strong `G`-fibrations `f` such that for every subgroup `H` the
square `X^H ⟶ X^{hH}`, `f^H`, `f^{hH}`, `Y^H ⟶ Y^{hH}` (3.2) is homotopy cartesian, with
`X^{hH} = map(EG, X)^H` and `EG = simplicialEG G`.
See more: Schwede, Symmetric spectra, Definition 3.1 (fifth bullet, with square (3.2)).
Catalogue: ht-def-strict-genuine-homotopically-correct-fibration-of-g-objects. -/
def strictFibrationsEG [CategoryWithWeakEquivalences C] [CategoryWithFibrations C] [HasTerminal C]
    [HasPullbacks C] [∀ H : Subgroup G, HasLimitsOfShape (SingleObj H) C] [SimplicialCategory C]
    [Small.{v} G] : MorphismProperty (Action C G) :=
  strictFibrations C G (simplicialEG G)

end Action

namespace PointedGSSet

variable {G : Type u} [Group G]

/-- Auxiliary: for any `G`-simplicial set `E`, every fixed-point object `L^H` is a Kan complex
and `L^H ⟶ map(E, L)^H` is a weak equivalence.
See more: Schwede, Symmetric spectra, Definition 4.3
(auxiliary; the printed notion is `IsStrictlyFibrantEG`).
Catalogue: ht-def-strongly-genuinely-fibrant-equivariant-simplicial-set. -/
def IsStrictlyFibrant (E : Action SSet.{u} G) (L : PointedGSSet G) : Prop :=
  ∀ H : Subgroup G, SSet.KanComplex ((Action.fixedPointsFunctor SSet.{u} H).obj L.right) ∧
    ∃ (Z : SSet.{u}) (R : ((Action.homotopyFixedPointsFunctor E H).obj L.right).RepresentableBy Z),
      SSet.IsWeakEquivalence (Action.toHomotopyFixedPoints R)

/-- A based `G`-simplicial set `L` is strictly (genuinely) `G`-fibrant if for every subgroup `H`
the fixed points `L^H` are a Kan complex and `L^H ⟶ L^{hH}` is a weak equivalence, with
`L^{hH} = map(EG, L)^H` and `EG = Action.simplicialEG G`. Schwede states it for `G = Σ_m`.
See more: Schwede, Symmetric spectra, Definition 4.3.
Catalogue: ht-def-strongly-genuinely-fibrant-equivariant-simplicial-set. -/
def IsStrictlyFibrantEG (L : PointedGSSet G) : Prop :=
  IsStrictlyFibrant (Action.simplicialEG G) L

end PointedGSSet
