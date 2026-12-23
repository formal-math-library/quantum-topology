/-
Orientation-preserving diffeomorphisms of the 2-sphere are isotopic.
-/
import Canon.Bordism.ExtendedMorphism
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Port.Compare.SmoothOrientation
import Canon.Lemmas.Port.Manifold.Surface.SphereMappingClass

/-!
# Diffeomorphisms of the 2-sphere

## Main results

* `BordismB.ClosedOrientedManifold.exists_isotopy_sphere`: an orientation-preserving diffeomorphism
  of the 2-sphere is smoothly isotopic to the identity.
* `BordismB.ClosedOrientedManifold.subsingleton_isotopyClass_sphere`: any two orientation-preserving
  diffeomorphisms of the 2-sphere are isotopic.
-/

open Set
open scoped Manifold ContDiff

namespace BordismB.ClosedOrientedManifold

/-- An orientation-preserving diffeomorphism of the 2-sphere is smoothly isotopic to the
identity. -/
theorem exists_isotopy_sphere {φ : (sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (sphere 2).carrier}
    (hφ : (sphere 2).orientation.Preserves (sphere 2).orientation φ) :
    ∃ ψ : ℝ → (sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (sphere 2).carrier,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun z : ℝ × (sphere 2).carrier => ψ z.1 z.2) ∧
        ψ 0 = Diffeomorph.refl (𝓡 2) (sphere 2).carrier ∞ ∧ ψ 1 = φ := by
  let o : Manifold.Orientation (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (sphere 2).orientation
  let φ' : Port.markedDiffeomorphismGroup o.toPort ∅ := ⟨φ.toHomeomorph,
    ⟨φ.contMDiff, φ.symm.contMDiff⟩, (o.preserves_toPort_iff o φ).2 hφ, image_empty _⟩
  have := Port.MappingClassGroup.subsingleton_sphere o.toPort
  obtain ⟨F, G, hF, hG, hGF, hFG, -, h0, h1⟩ := Port.MappingClassGroup.mk_eq_one_iff.1
    (Subsingleton.elim (Port.MappingClassGroup.mk _ _ φ') 1)
  exact ⟨fun t =>
    { toFun := fun x => F (t, x)
      invFun := fun x => G (t, x)
      left_inv := hGF t
      right_inv := hFG t
      contMDiff_toFun := hF.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hG.comp (contMDiff_const.prodMk contMDiff_id) }, hF, Diffeomorph.ext h0,
    Diffeomorph.ext h1⟩

/-- Any two orientation-preserving diffeomorphisms of the 2-sphere are isotopic. -/
instance subsingleton_isotopyClass_sphere : Subsingleton (IsotopyClass (sphere 2) (sphere 2)) := by
  refine subsingleton_of_forall_eq
    (IsotopyClass.mk ⟨Diffeomorph.refl _ _ _, (sphere 2).orientation.preserves_diffeomorph_refl⟩) ?_
  rintro ⟨f⟩
  obtain ⟨ψ, hψ, h0, h1⟩ := exists_isotopy_sphere f.2
  have ho := (sphere 2).orientation.preserves_of_diffeomorph_family ψ hψ h0
  exact (Quot.sound ⟨fun t => ⟨ψ t, ho t⟩, hψ, Subtype.ext h0, Subtype.ext h1⟩).symm

end BordismB.ClosedOrientedManifold
