/-
Proof that surgery presentations of one homology sphere give one class.
-/
import Canon.Bridge.Proofs.LMO.SurgeryExistence
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Bridge.Proofs.Surgery.Converse
import Canon.Bridge.Proofs.Surgery.Framing
import Canon.Export.FiniteType.ExistsHomeoClassEq.Statements
import Canon.Lemmas.Clasper.YHomology
import Canon.Lemmas.Kirby.SurgeryIsotopy

/-!
# Classes of homology spheres from surgery presentations: proof
-/

open scoped Manifold
open Metric (sphere)

namespace Export

/-- A second presentation of a homology sphere presents a homology sphere of its class.

Route: surgery on every framed link exists (`Kirby.exists_isSurgeryPresentation_and_isSurgery`);
being homeomorphic to an integral homology sphere it is one
(`Clasper.isIntegralHomologySphere_of_homeomorph`, in place of the determinant criterion of the older
proof), and the given homeomorphism carries it onto the first one. -/
theorem exists_homeoClass_eq_proved {m m' : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m')
    (M : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier)
    (hL : Kirby.IsSurgery L M.carrier M.orientation)
    (h : ∀ X : BordismB.ClosedOrientedManifold 3, Kirby.IsSurgery L' X.carrier X.orientation →
      ∃ f : X.carrier ≃ₜ M.carrier, X.orientation.HomeomorphPreserves M.orientation f) :
    ∃ N : BordismB.ClosedOrientedManifold 3,
      Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier ∧
        Kirby.IsSurgery L' N.carrier N.orientation ∧
        ∃ f : N.carrier ≃ₜ M.carrier, N.orientation.HomeomorphPreserves M.orientation f := by
  obtain ⟨F, e, hF⟩ := Knot.IntFramedLink.exists_isotopicB_ofPeriodOne L'
  obtain ⟨N, -, hS⟩ := Kirby.exists_isSurgeryPresentation_and_isSurgery
    (L := Knot.IntFramedLink.ofPeriodOne F e) rfl fun _ => rfl
  have hN : Kirby.IsSurgery L' (BordismB.ClosedOrientedManifold.ofOther N).carrier
      (BordismB.ClosedOrientedManifold.ofOther N).orientation := hS.of_isotopicB hF.symm
  obtain ⟨f, hf⟩ := h _ hN
  exact ⟨_, Clasper.isIntegralHomologySphere_of_homeomorph f.symm hM, hN, f, hf⟩

end Export
