import Canon.AlgebraicGeometry.Spectral.EllipticCurve
import Canon.AlgebraicTopology.OrthogonalSpace.EquivariantHomotopySet
import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley
import Canon.InfinityCat.CoherentNerve
import Canon.InfinityCat.EquivalentFunctors
import Canon.Lemmas.ComplementaryLemmas.TorusCharacters
import Canon.Lemmas.InfinityCat.SingularKan
import Canon.Lemmas.SSet.FunctorComplexVertex
import Canon.Topology.ClassifyingSpace
import Mathlib.Algebra.Exact.Basic

/-!
# Classifying spaces for compact Lie groups

A commutative group `X` over an `E∞`-ring `A` gives derived schemes `M_G` for the compact abelian
Lie groups `G`.
-/

open CategoryTheory Opposite MonoidalClosed Simplicial

noncomputable section

namespace ComplementaryLemmas.EquivariantSchemes

/-- `1 → G → T → T' → 1` is an exact sequence of compact Lie groups, with `T` abelian. -/
structure IsAbelianExtension {G T T' : CompactLieGroupCat} (i : G.carrier →ₜ* T.carrier)
    (f : T.carrier →ₜ* T'.carrier) : Prop where
  mul_comm (x y : T.carrier) : x * y = y * x
  injective : Function.Injective i
  exact : Function.MulExact i f
  surjective : Function.Surjective f

/-- The classifying space `BG`, a functor of the compact Lie group `G`. -/
def classifyingSpaces : CompactLieGroupCat ⥤ TopCat.{0} where
  obj G := ClassifyingSpace G.carrier
  map f := TopCat.ofHom (ClassifyingSpace.map f)
  map_id G := by
    ext x
    induction x using Quotient.ind with | _ x
    induction x using Quot.ind with | _ x
    rfl
  map_comp f g := by
    ext x
    induction x using Quotient.ind with | _ x
    induction x using Quot.ind with | _ x
    rfl

/-- `G ↦ BG`, with values in the ∞-category of spaces. -/
def classifyingDiagram : nerve CompactLieGroupCat ⟶ SSet.infinityCategoryOfSpaces.{0} :=
  nerveMap (classifyingSpaces ⋙ ObjectProperty.lift _ TopCat.toSSet fun X =>
    TopCat.kanComplex_toSSet_obj X) ≫ CoherentNerve.ofNerve _

end ComplementaryLemmas.EquivariantSchemes
