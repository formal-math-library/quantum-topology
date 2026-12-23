import Canon.Bridge.Proofs.Casson.AdditiveRokhlin
import Canon.Bridge.Proofs.Casson.Transfer
import Canon.Bridge.Proofs.Export.Surgery.MatrixSignature
import Canon.Bridge.Proofs.Manifold.HomologySphereDegrees
import Canon.Bridge.Proofs.Surgery.Converse
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EvenPresentation.Manifold
import Canon.Other.Proofs.Manifold.Casson.Basic.Proofs
import Canon.Other.Proofs.Manifold.Casson.Rokhlin.Proofs

/-!
# The Rokhlin invariant on an even surgery presentation

An oriented integral homology sphere is surgery on a framed link of the sphere with even framings
and unimodular linking matrix, and an eighth of the signature of that matrix has the parity of the
Rokhlin invariant read on spin fillings.

## Main results

* `Export.exists_isRokhlinInvariantMod2_evenPresentation`
-/

noncomputable section

open scoped Manifold ContDiff
open Metric

namespace Export

-- The statements cast to `ZMod 2` through `ZMod.commRing`; the field structure that the imports
-- of this file add must not be picked instead.
attribute [local instance 2000] ZMod.commRing CommRing.toRing

/-- An oriented integral homology sphere has a Rokhlin invariant modulo two, and it is surgery on
an even unimodular framed link whose signature is eight times a number of that parity. -/
theorem exists_isRokhlinInvariantMod2_evenPresentation (M : BordismB.ClosedOrientedManifold 3)
    (hM : M.IsIntegralHomologySphere) :
    ∃ μ : ZMod 2, Manifold3.IsRokhlinInvariantMod2 M.orientation μ ∧
      ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (k : ℤ),
        Kirby.IsSurgery L M.carrier M.orientation ∧ (∀ i, Even (L.framing i)) ∧
          IsUnit (L.toLink.linkingMatrix L.framing).det ∧
          ((L.toLink.linkingMatrix L.framing).map fun a : ℤ => (a : ℝ)).signature = 8 * k ∧
          μ = (k : ZMod 2) := by
  have hM' : Canon.IsIntegralHomologySphere M.carrier := hM.toOther
  have h' : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier :=
    (Manifold3.isIntegralHomologySphere_iff_other_of_bundled M).2 hM'
  obtain ⟨f, hf, -⟩ := Canon.existsUnique_cassonInvariant_proved.2
  let S : Canon.OrientedHomologySphere := Canon.OrientedHomologySphere.ofBundled M h'
  obtain ⟨μ, hμ⟩ :=
    Canon.ClosedOrientedManifold.exists_isRokhlinInvariant (M := M.toOther) hM'
  have hfμ : (f S : ZMod 2) = μ := hf.intCast_eq_rokhlin (M := S) hμ
  have hRok : Manifold3.IsRokhlinInvariantMod2 M.orientation μ :=
    (Casson.isRokhlinInvariantMod2_iff_of_agree (lam := Casson.toOurs f) hf (fun _ _ => rfl)
      M.orientation h' μ).2 hfμ.symm
  obtain ⟨F, hF, ⟨hsymm, heven⟩, ⟨-, hdet⟩, k, hk, hμk⟩ := hμ
  refine ⟨μ, hRok, F.numComponents,
    (Knot.IntFramedLink.ofPeriodOne F (Equiv.refl _)).toSphere, k,
    Kirby.isSurgery_of_isIntegralSurgery hF (Equiv.refl _), fun i => ?_, ?_, ?_, hμk⟩
  · have h := heven i
    rwa [Canon.SpatialFramedLink.linkingMatrix, dif_pos rfl] at h
  all_goals
    rw [Knot.IntFramedLink.linkingMatrix_toSphere_ofPeriodOne, Equiv.coe_refl,
      Matrix.submatrix_id_id]
  · exact hdet
  · exact (signature_map_intCast_eq_integralFormSignature hsymm).trans hk

end Export

end
