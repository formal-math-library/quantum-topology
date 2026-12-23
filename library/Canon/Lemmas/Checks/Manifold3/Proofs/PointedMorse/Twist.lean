/-
A smooth circle on the sphere is the image of the equator under a map isotopic to the identity.
-/
import Canon.Lemmas.Checks.Surface.Proofs.SphereFour.EssentialCurves
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.NodeCurves
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.BallMotion
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Sublevel.LowSystem

/-!
# Circles on the sphere by isotopies

## Main result

* `Checks.MorseDiagrams.exists_isotopic_equator`: a smoothly embedded circle on the two-sphere is
  the image of the equator under a diffeomorphism isotopic to the identity.
-/

noncomputable section

open Set Metric Canon
open scoped Manifold ContDiff Topology

namespace Checks.MorseDiagrams

/-- A smoothly embedded circle on the two-sphere is the image of the equator under a diffeomorphism
isotopic to the identity. -/
theorem exists_isotopic_equator {γ : Circle → UnitSphere 2}
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ) :
    ∃ T : UnitSphere 2 → UnitSphere 2, IsCompactlyIsotopicToId (𝓡 2) T ∧
      T '' {v | (v : EuclideanSpace ℝ (Fin 3)) 2 = 0} = range γ := by
  have : ConnectedSpace (UnitSphere 2) := isSurfaceOfType_sphere.connectedSpace
  obtain ⟨x, hx⟩ := FloerAnalysis.MOV.exists_simpleClosedCurve hγ
  obtain ⟨T, hT, hTx⟩ := SphereFour.exists_diffeomorph_image_equator (Manifold.sphereOrientation 2)
    isSurfaceOfType_sphere x
  have hT' := ((Manifold.sphereOrientation 2).preserves_toOther_iff (Manifold.sphereOrientation 2)
    T).2 hT
  have := MappingClassGroup.subsingleton_sphere (Manifold.sphereOrientation 2).toOther
  obtain ⟨F, G, hF, hG, hGF, hFG, -, h0, h1⟩ := MappingClassGroup.mk_eq_one_iff.1
    (Subsingleton.elim (MappingClassGroup.mk (Manifold.sphereOrientation 2).toOther ∅
      ⟨T.toHomeomorph, ⟨T.contMDiff, T.symm.contMDiff⟩, hT', image_empty _⟩) 1)
  exact ⟨T, ⟨fun t =>
    { toFun := fun x => F (t, x)
      invFun := fun x => G (t, x)
      left_inv := hGF t
      right_inv := hFG t
      contMDiff_toFun := hF.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hG.comp (contMDiff_const.prodMk contMDiff_id) }, hF, hG, h0, funext h1,
    univ, isCompact_univ, fun _ _ h => absurd (mem_univ _) h⟩, hTx.trans hx⟩

end Checks.MorseDiagrams
