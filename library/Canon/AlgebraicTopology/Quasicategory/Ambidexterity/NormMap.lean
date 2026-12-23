import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.LocalSystem

universe u

open CategoryTheory CartesianMonoidalCategory MonoidalClosed Bicategory Simplicial

namespace SSet

/-- The hom-categories of the homotopy 2-category `QCat`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, §4, unnumbered, prose
(p. 90).
Catalogue: ht-con-norm-map-2. -/
local instance homCategoryQCatNormMap (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

/-- The *base-change* 2-cell `π₁^* ≫ π₂! ⟶ L ≫ p` of a square `p ≫ π₁^* = p ≫ π₂^*`,
the mate of the equality through `L ⊣ p` and `π₂! ⊣ π₂^*`. For `p = δ`, `L = C_*(X; -)` and the
projections `π₁, π₂ : X × X ⟶ X` it is the comparison `colim_{x} L_x ⟶ colim_{x} L_x` at each `y`
(invertible in the ∞-category).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, §4, unnumbered, prose
(p. 90).
Catalogue: ht-con-norm-map-2. -/
noncomputable def localSystemNormBaseChange {Y W : SSet.{u}} {C A : QCat.{u}}
    {p : A ⟶ localSystems Y C} {L : localSystems Y C ⟶ A} (adjL : L ⊣ p) {π₁ π₂ : W ⟶ Y}
    (hsq : p ≫ localSystemPullback π₁ C = p ≫ localSystemPullback π₂ C)
    (S : LocalSystemPushforward π₂ C) :
    localSystemPullback π₁ C ≫ S.pushLeft ⟶ L ≫ p :=
  (mateEquiv adjL S.leftAdj).symm (eqToHom hsq)

/-- The 2-cell `L ⟶ R` *assembled* from a family `Φ : π₁^* ⟶ π₂^*` over `W`, for
adjunctions `L ⊣ p ⊣ R` with `p ≫ π₁^* = p ≫ π₂^*` and an invertible base change: `Φ` is a 2-cell
`π₁^* ≫ π₂! ⟶ id` (`π₂! ⊣ π₂^*`), precomposed with the inverse base change a 2-cell
`L ≫ p ⟶ id`, i.e. a 2-cell `L ⟶ R` (`p ⊣ R`). For `p = δ`, `W = X × X`: the map
`colim_{x} L_x ⟶ lim_{y} L_y` whose components are `Φ_{x,y} : L_x ⟶ L_y`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, §4, unnumbered, prose
(p. 90).
Catalogue: ht-con-norm-map-2. -/
noncomputable def localSystemNormOfFamily {Y W : SSet.{u}} {C A : QCat.{u}}
    {p : A ⟶ localSystems Y C} {L R : localSystems Y C ⟶ A} (adjL : L ⊣ p) (adjR : p ⊣ R)
    {π₁ π₂ : W ⟶ Y} (hsq : p ≫ localSystemPullback π₁ C = p ≫ localSystemPullback π₂ C)
    (S : LocalSystemPushforward π₂ C) [IsIso (localSystemNormBaseChange adjL hsq S)]
    (Φ : localSystemPullback π₁ C ⟶ localSystemPullback π₂ C) : L ⟶ R :=
  adjR.homEquiv₂ (inv (localSystemNormBaseChange adjL hsq S) ≫
    S.leftAdj.homEquiv₂.symm (Φ ≫ (λ_ (localSystemPullback π₂ C)).inv)) ≫ (λ_ R).hom

/-- The *norm map* `Nm_X : C_*(X; -) ⟶ C^*(X; -)` of a Kan complex `X`, for path-space
transformations `μ_{P_{x,y}} : C^*(P_{x,y}; -) ⟶ C_*(P_{x,y}; -)` chosen functorially in `x, y`
(one `μ : e_* ⟶ e_!` along the path fibration `e : Fun(Δ¹, X) ⟶ X × X`): every local system `L`
gives `φ_{x,y} : P_{x,y} ⟶ Map(L_x, L_y)` (the transport class `ρ`), hence integrals
`∫_{P_{x,y}} φ_{x,y} dμ : L_x ⟶ L_y` (the relative integral `∫_e ρ dμ`), which assemble into
`Nm_X(L) : colim_{x ∈ X} L_x ⟶ lim_{y ∈ X} L_y`, naturally in `L`. The assembly uses a left
adjoint `S` of `π₂^*` with invertible base change (`colim_x` computed fibrewise).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, §4, unnumbered, prose
(p. 90).
Catalogue: ht-con-norm-map-2. -/
noncomputable def LocalSystemHomology.normMap {X : SSet.{u}} [KanComplex X] {C : QCat.{u}}
    (H : LocalSystemHomology X C) (E : LocalSystemPushforward (pathFibration X) C)
    (μ : E.pushRight ⟶ E.pushLeft)
    (ρ : {ρ : localSystemPullback (fst X X) C ≫ localSystemPullback (pathFibration X) C ⟶
        localSystemPullback (snd X X) C ≫ localSystemPullback (pathFibration X) C //
      IsHomotopyClassOf ρ (pathTransport X C)})
    (hsq : constLocalSystem X C ≫ localSystemPullback (fst X X) C =
      constLocalSystem X C ≫ localSystemPullback (snd X X) C)
    (S : LocalSystemPushforward (snd X X) C)
    [IsIso (localSystemNormBaseChange H.homologyAdj hsq S)] :
    H.homology ⟶ H.cohomology :=
  localSystemNormOfFamily H.homologyAdj H.cohomologyAdj hsq S (E.integral μ ρ.1)

end SSet
