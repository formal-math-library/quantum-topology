/-
Bosonic topological orders in three dimensions are twisted gauge theories.
-/
import Canon.HigherFusion.FusionTwo.Bosonic.Statements
import Canon.Lemmas.TopologicalTheories.Fusion.TwistedGaugeTheory

/-!
# Bosonic topological orders in three dimensions are twisted gauge theories

* `HigherFusion.exists_isLinearDrinfeldCentre_gradedTwoVect_proved`: the theorem.
-/

universe w v u

open CategoryTheory Bicategory

namespace HigherFusion

/-- Bosonic (3+1)-dimensional topological orders are Dijkgraaf–Witten theories.

Route: the first step is that of the source, to condense the algebra of a fibre functor.  The fibre
functor of the Tannakian point particles gives an algebra of their full dimension
(`FarTopology.Fusion.exists_isCondensable_of_isTannakian`), and its dual has no point particle but
the identity (`FarTopology.Fusion.exists_dual_of_FPdimCat_le`).  Departures: since a fibre functor
is assumed, Deligne's reconstruction (Theorem 7) is not needed; nor are the classification of
fermionic orders (Theorem 8), the descent from it and the Witt group of invertible 3-categories.
Instead the dual is recognised as `2Vect_G^ω` (`exists_gradedTwoVect_equivalence`), and the Drinfeld
centre is exhibited by alpha induction (`FarTopology.Fusion.exists_centre_gradedTwoVect`).  This is
a linear central homomorphism into the endomorphisms of the module, with a counting point and
dominant images (`FarTopology.Fusion.alphaCentral`,
`FarTopology.Fusion.hasCountingPoint_alphaPseudo`,
`FarTopology.Fusion.hasDominantImages_alphaPseudo`).  It restricts to the subgroup of degrees that
it reaches (`FarTopology.Fusion.exists_central_restrict`), and nondegeneracy then makes it exhibit
the Drinfeld centre (`FarTopology.Fusion.isDrinfeldCentre_of_countingPoint`).  The case of emergent
fermions is not treated, and uniqueness of the group and the class is not claimed. -/
theorem exists_isLinearDrinfeldCentre_gradedTwoVect_proved {B : Type u} [Bicategory.{w, v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear ℂ (a ⟶ b)] (MB : MonoidalBicategory B)
    (Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
      MB.tensorUnit MB.twoUnitors)
    (hB : IsFusionTwoCategory ℂ MB) (hnd : IsNondegenerate ℂ Br)
    (hT : HasTannakianPointParticles ℂ MB) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (ω : (Fin 4 → G) → ℂˣ)
      (hω : IsNormalizedCocycle ω),
      IsLinearDrinfeldCentre Br ℂ (GradedTwoVect.monoidal ω hω) :=
  FarTopology.Fusion.exists_centre_gradedTwoVect MB Br hB hnd hT

end HigherFusion
