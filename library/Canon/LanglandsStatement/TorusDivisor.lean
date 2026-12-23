import Canon.ClassicalLanglands.BeilinsonDrinfeld
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.OrderOfVanishing
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The divisor of a trivialised torsor under a torus

Let `T = Spec k[M]` be the torus with character lattice `M` over a field `k` and let `P` be a
`T`-torsor on an integral curve `X`, trivialised by a section `s` over an open `U`.  A character
`χ` gives a line bundle `L_χ = P ×^T k_χ` with the rational section `[s, 1]`.  If `e` is a
section of `P` near a point `p` and `s = e g` where both are defined, then
`[s, 1] = χ(g) [e, 1]`, so the divisor of this rational section has coefficient `ord_p χ(g)` at
`p`.  These coefficients are linear in `χ` and make a divisor with values in the cocharacters.

## Main definitions

* `LanglandsStatement.torusScheme`: the torus with a given character lattice, as a group scheme.
* `LanglandsStatement.IsTorusDivisor`: the divisor of a trivialised torsor under a torus.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

namespace LanglandsStatement

variable (k : Type u) [Field k] (M : Type u) [AddCommGroup M]

/-- The torus `Spec k[M]` with character lattice `M`, as a group scheme over `k`.

See more: standard textbooks
Convention: defined for any abelian group `M`; it is a torus when `M` is free of finite rank. -/
abbrev torusScheme : Over (Spec (CommRingCat.of k)) :=
  (Spec (CommRingCat.of (AddMonoidAlgebra k M))).asOver (Spec (CommRingCat.of k))

variable {k M}

/-- The function `χ(g)` of a point `g` of the torus with values in an open subscheme `W`. -/
def characterValue {X : Over (Spec (CommRingCat.of k))} {W : X.left.Opens}
    (g : Over.mk (W.ι ≫ X.hom) ⟶ torusScheme k M) (χ : M) : Γ(X.left, W) :=
  W.topIso.hom.hom (g.left.appTop.hom
    ((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k M))).inv.hom
      (AddMonoidAlgebra.single χ 1)))

variable {X : Over (Spec (CommRingCat.of k))} [IsIntegral X.left] [IsLocallyNoetherian X.left]
  {U : X.left.Opens}

/-- The trivialised torsor `a` has coefficient `l` at the point `p`: near `p` the torsor has a
section `e`, the trivialisation is `e g` where both are defined, and for every character `χ` the
function `χ(g)` has order `⟨l, χ⟩` at `p`. -/
def HasCoefficientAt (a : TrivialisedTorsor (torusScheme k M) (openInclusion U)) (p : X.left)
    (l : M →+ ℤ) : Prop :=
  ∃ (V : X.left.Opens) (e : Over.mk (V.ι ≫ X.hom) ⟶ a.torsor.tot)
    (g : Over.mk ((V ⊓ U).ι ≫ X.hom) ⟶ torusScheme k M) (_ : Nonempty (V ⊓ U : X.left.Opens).toScheme),
    p ∈ V ∧ e ≫ a.torsor.proj = openInclusion V ∧
      openRestriction (𝟙 X) (show V ⊓ U ≤ (𝟙 X : X ⟶ X).left ⁻¹ᵁ U from inf_le_right) ≫ a.triv =
        lift (openRestriction (𝟙 X) (show V ⊓ U ≤ (𝟙 X : X ⟶ X).left ⁻¹ᵁ V from inf_le_left) ≫ e)
          g ≫ a.torsor.act ∧
      ∀ χ : M, Scheme.ord (X.left.germToFunctionField (V ⊓ U) (characterValue g χ)) p = l χ

/-- `D` is **the divisor** of the isomorphism class `c` of torsors under the torus with character
lattice `M` on the smooth curve `X`, trivialised on `U`: for every character `χ` the divisor
`⟨D, χ⟩` is that of the rational section which the trivialisation induces in the line bundle
attached to `χ`.  The coefficient at a point is read in a local section `e` of the torsor: if the
trivialisation is `e g`, the rational section is `χ(g)` times the frame given by `e`.  A class has
at most one.

See more: zhu-intro-affine-grassmannians p.64
Convention: the section `1` of `O(D)` has divisor `D`.  A divisor is a finitely supported function on the rational points of `X`, all its closed points when `k` is algebraically closed.  Off smooth curves over algebraically closed fields no class has one. -/
def IsTorusDivisor (c : TrivialisedTorsor.Class (torusScheme k M) (openInclusion U))
    (D : (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) →₀ (M →+ ℤ)) : Prop :=
  IsAlgClosed k ∧ SmoothOfRelativeDimension 1 X.hom ∧
    ∃ a : TrivialisedTorsor (torusScheme k M) (openInclusion U), a.toClass = c ∧
      ∀ p, HasCoefficientAt a (p.left (IsLocalRing.closedPoint k)) (D p)

end LanglandsStatement
