import Canon.AlgebraicTopology.ModelCategory.TopCat
import Mathlib.CategoryTheory.Groupoid

universe u v₁ v₂ u₁ u₂

open CategoryTheory Limits Simplicial HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

namespace CategoryTheory.Groupoid

variable {G : Type u₁} [Groupoid.{v₁} G] {H : Type u₂} [Groupoid.{v₂} H]

/-- A morphism of groupoids `f : G → H` is a *fibration* if for every object `y` of `G`, every
object `x` of `H` and every morphism `φ : x → f(y)` of `H` there is a morphism `ψ : x' → y` of `G`
with `f(ψ) = φ` (so `f(x') = x`). Equivalently (a theorem), the nerve `BG → BH` is a Kan
fibration.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 54, prose.
Catalogue: ht-def-isofibration-2. -/
def IsFibration (f : G ⥤ H) : Prop :=
  ∀ (y : G) (x : H) (φ : x ⟶ f.obj y),
    ∃ (x' : G) (ψ : x' ⟶ y) (h : x = f.obj x'), φ = eqToHom h ≫ f.map ψ

end CategoryTheory.Groupoid

namespace SSet

/-- A commutative square of simplicial sets `g : X → Z`, `p : X → Y`, `q : Z → W`, `f : Y → W`,
with `p` and `q` Kan fibrations, is a *homotopy pullback square* if the induced map
`X → Y ×_W Z` is a weak equivalence (its realization is a weak homotopy equivalence). The
fibration hypotheses are part of the notion.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 3.4.11.
Catalogue: ht-def-homotopy-pullback-square-2. -/
def IsHomotopyPullback {X Y Z W : SSet.{u}} (g : X ⟶ Z) (p : X ⟶ Y) (q : Z ⟶ W) (f : Y ⟶ W) :
    Prop :=
  fibrations SSet.{u} p ∧ fibrations SSet.{u} q ∧ ∃ h : p ≫ f = g ≫ q,
    TopCat.quillenWeakEquivalencesOf SSet.toTop (pullback.lift p g h)

end SSet
