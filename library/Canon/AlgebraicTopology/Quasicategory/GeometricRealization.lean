import Canon.AlgebraicTopology.Quasicategory.Colimit
import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.LocalSystem
/-!
# Geometric realization as a colimit of points

A Kan complex is a vertex of the ∞-category of spaces. A space is a geometric realization of a
simplicial set `C` when it is a colimit of the diagram of shape `C` that is constant at the point
(`SSet.IsGeometricRealization`).
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

namespace SSet

/-- The vertex of `Spc` (Canon's `SSet.kanComplexNerve`) at a Kan complex `K`: the simplicial
functor on the thickening of `[0]` with value `K`, the identity on the path `0 → 0`.
Formula (2.3) does not define this vertex; the vertex only serves to state `∗`.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §2.1.5, formula (2.3).
Catalogue: qt-con-geometric-realization-of-a-quasi-category-as-a-colimit. -/
def kanComplexNerve.ofKanComplex
    (K : ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y) :
    kanComplexNerve.{u} _⦋0⦌ where
  obj _ := K
  map _ _ := toUnit _ ≫ eId SSet.{u} K
  map_id _ := by
    rw [← Category.assoc, comp_toUnit, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
  map_comp _ _ _ := by
    rw [comp_toUnit_assoc, ← tensorHom_comp_tensorHom,
      show toUnit _ ⊗ₘ toUnit _ = toUnit _ ≫ (λ_ (𝟙_ SSet.{u})).inv from
        CartesianMonoidalCategory.hom_ext _ _ (toUnit_unique _ _) (toUnit_unique _ _),
      Category.assoc, Category.assoc, MonoidalCategory.tensorHom_def', Category.assoc,
      ← leftUnitor_inv_naturality_assoc, e_id_comp, Category.comp_id]

/-- The point `∗ = Δ⁰`, as a vertex of `Spc`.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §2.1.5, formula (2.3).
Catalogue: qt-con-geometric-realization-of-a-quasi-category-as-a-colimit. -/
def kanComplexNerve.point : kanComplexNerve.{u} _⦋0⦌ :=
  kanComplexNerve.ofKanComplex ⟨Δ[0], by
    have : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
      isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
    infer_instance⟩

/-- The functor `∗ : C → Spc` with constant value the point, for a simplicial set `C : SSet.{u}`
lifted to the universe `u + 1` of `Spc`.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §2.1.5, formula (2.3).
Catalogue: qt-con-geometric-realization-of-a-quasi-category-as-a-colimit. -/
noncomputable def constPointSpc (C : SSet.{u}) : uliftFunctor.{u + 1}.obj C ⟶ kanComplexNerve.{u} :=
  const kanComplexNerve.point

/-- `X` is a *geometric realization* `|C| = colim_C ∗` of `C`: `X` is the apex of a colimit
cocone, in the ∞-category `Spc` of spaces, of the functor `∗ : C → Spc` constant at the point.
A predicate on vertices of `Spc` (the relational form), not a chosen colimit; `C` is any
simplicial set and is not assumed a quasi-category.
The source reserves the name geometric realization for colimits over `Δᵒᵖ` and describes
`C ↦ |C|` as inverting all morphisms. For `C = ∅` the predicate is hom-initiality of `X`,
the point realizes `Δ⁰` and the walking arrow `Δ¹`, which two points do not, and the space with
two points realizes two vertices (`GeometricRealizationSanity.isGeometricRealization_empty_iff`,
`…_stdSimplex_zero`, `…_interval`, `…_twoVertices`, `not_isGeometricRealization_interval_twoPoints`).
Statements that need `C` a quasi-category, such as the adjunction with `Spc → 1-Cat`, must
carry that hypothesis themselves.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §2.1.5, formula (2.3).
Catalogue: qt-con-geometric-realization-of-a-quasi-category-as-a-colimit. -/
def IsGeometricRealization (C : SSet.{u}) (X : kanComplexNerve.{u} _⦋0⦌) : Prop :=
  ∃ c : (coconeSpace (constPointSpc C)) _⦋0⦌, IsColimitCocone c ∧ coconeApex c = X

end SSet
