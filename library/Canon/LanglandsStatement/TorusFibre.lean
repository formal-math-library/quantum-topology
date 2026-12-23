import Canon.ClassicalLanglands.BeilinsonDrinfeld
import Canon.LanglandsStatement.TorusDivisor

/-!
# The fibres of the Beilinson–Drinfeld Grassmannian of a torus

The fibre at a tuple `x` of rational points of a curve consists of the isomorphism classes of
torsors under the torus trivialised away from the entries of `x`.  Each has a divisor with values
in the cocharacters.

## Main definitions

* `LanglandsStatement.TorusFibre`: the fibre at a tuple.
* `LanglandsStatement.TorusFibre.HasDivisor`: the divisor of a point of the fibre.
* `LanglandsStatement.entryDivisors`: the divisors supported on the entries of a tuple.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

namespace LanglandsStatement

open AlgebraicGeometry.BeilinsonDrinfeld

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {I : Type u} [Finite I]

variable (M : Type u) [AddCommGroup M] in
/-- The rational points of the fibre at `x` of the Beilinson–Drinfeld Grassmannian of the torus
with character lattice `M`: the isomorphism classes of its torsors on `X` with a trivialisation
away from the entries of `x`.

See more: zhu-intro-affine-grassmannians p.38 -/
def TorusFibre (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X I) : Type (u + 1) :=
  TrivialisedTorsor.Class (torusScheme k M) (openInclusion (offGraphs x))

variable {M : Type u} [AddCommGroup M] [IsIntegral X.left] [IsLocallyNoetherian X.left]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X I}

/-- `D` is the divisor of the point `c` of the fibre: that of the trivialised torsor on `X`.

See more: zhu-intro-affine-grassmannians p.64 -/
def TorusFibre.HasDivisor (c : TorusFibre M x)
    (D : (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) →₀ (M →+ ℤ)) : Prop :=
  IsTorusDivisor (c.pullbackOpen (lift (𝟙 X) (toUnit X)) le_rfl) D

variable (M) in
/-- The divisors with values in the cocharacters that are supported on the entries of `x`.

See more: zhu-intro-affine-grassmannians p.64 -/
def entryDivisors (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X I) :
    Set ((Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) →₀ (M →+ ℤ)) :=
  {D | ∀ p ∈ D.support, ∃ i, coord x i = p}

end LanglandsStatement
