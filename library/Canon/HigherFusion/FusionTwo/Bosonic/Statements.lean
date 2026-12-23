import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory
import Canon.HigherFusion.FusionTwo.DrinfeldCentre
import Canon.HigherFusion.FusionTwo.GradedTwoVect.Monoidal
import Canon.HigherFusion.FusionTwo.Nondegenerate
import Canon.HigherFusion.FusionTwo.PointParticles
import Mathlib.Analysis.Complex.Basic

/-!
# Statement: bosonic topological orders in three dimensions are twisted gauge theories
-/

universe w v u

open CategoryTheory Bicategory

namespace HigherFusion

/-- **Bosonic (3+1)-dimensional topological orders are Dijkgraaf–Witten theories.** Let `B` be a
braided fusion 2-category over `ℂ` that is nondegenerate and whose point particles are Tannakian.
Then there are a finite group `G` and a normalised 4-cocycle `ω` on `G` with values in `ℂˣ` such
that `B` is the Drinfeld centre of `2Vect_G^ω`, that is, `B` is equivalent to it as a braided
monoidal 2-category.

Catalogue: qt-thm-w-bosonic-3-1-d-topological-orders-are-dijkgraafwi
First proved or stated (we believe): Lan, Kong, Wen (2018), Classification of (3+1)D bosonic topological orders (physical argument); Johnson-Freyd (2022), On the classification of topological orders (rigorous proof).
See more: johnson-freyd-classification-topological-orders p.29
Convention: the order is modelled by `B`; `2Vect_G^ω` is in coordinates, `ω` on the pentagonator from the path of three associators to that of two (the other direction gives the inverse class); the centre is characterised up to braided equivalence by a central homomorphism; duals need no triangle equations. -/
theorem exists_isLinearDrinfeldCentre_gradedTwoVect {B : Type u} [Bicategory.{w, v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear ℂ (a ⟶ b)] (MB : MonoidalBicategory B)
    (Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
      MB.tensorUnit MB.twoUnitors)
    (hB : IsFusionTwoCategory ℂ MB) (hnd : IsNondegenerate ℂ Br)
    (hT : HasTannakianPointParticles ℂ MB) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (ω : (Fin 4 → G) → ℂˣ)
      (hω : IsNormalizedCocycle ω),
      IsLinearDrinfeldCentre Br ℂ (GradedTwoVect.monoidal ω hω) := sorry

end HigherFusion
