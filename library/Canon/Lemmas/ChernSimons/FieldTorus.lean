/-
Fields over the torus for the groups of units, and their isomorphisms.
-/
import Canon.Lemmas.ChernSimons.FieldGroupoid
import Canon.Lemmas.ChernSimons.SurfaceGauge
import Canon.Lemmas.ChernSimons.UnitsTorusGauge
import Canon.Lemmas.Manifold.FlatTorusDiffeo

/-!
# Fields over the torus

The isomorphisms over the identity between the fields of two connections on one bundle are the
gauge transformations that pull the one connection back to the other. For `T² × Rˣ` the
translations of the torus are isomorphisms of fields, and for the real units the fields of `dx`
and of the product connection are not isomorphic over the identity.

## Main results

* `ChernSimons.SurfaceBundle.exists_iso_field_iff`
* `ChernSimons.UnitsGauge.exists_iso_translate`
* `ChernSimons.UnitsGauge.not_exists_iso_dx`
-/

open Bundle MulOpposite Set
open Manifold (FlatTorus)
open ChernSimons.UnitsTorus
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

namespace SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] {P : SurfaceBundle I G} {A' A : P.Connection}

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The fields of two connections on one bundle are isomorphic over the identity exactly when a
gauge transformation pulls the one connection back to the other. -/
theorem exists_iso_field_iff :
    (∃ h : SurfaceField.Iso (P.field A') (P.field A), ⇑h.base = id) ↔
      ∃ φ : P.Gauge, P.IsPullback φ A' A := by
  refine ⟨fun ⟨h, hb⟩ => ?_, fun ⟨φ, hφ⟩ => ?_⟩
  · obtain ⟨k, -, hkh, hhk⟩ := h.exists_inverse
    refine ⟨{ toDiffeomorph :=
                { toFun := h.map
                  invFun := k.map
                  left_inv := hkh
                  right_inv := hhk
                  contMDiff_toFun := h.mem_connectionMaps.1
                  contMDiff_invFun := k.mem_connectionMaps.1 }
              proj_apply := fun q => (h.proj_map q).trans (congrFun hb _)
              map_smul := h.mem_connectionMaps.2.1 }, funext fun q => ?_⟩
    exact (h.mem_connectionMaps.2.2 q).symm
  · exact ⟨{ base := Diffeomorph.refl (𝓡 2) P.surface.carrier ∞
             preserves := Manifold.Orientation.Preserves.id _
             map := φ.toDiffeomorph
             mem_connectionMaps := hφ.mem_connectionMaps
             proj_map := φ.proj_apply }, rfl⟩

end SurfaceBundle

namespace UnitsGauge

attribute [local instance] PrincipalBundle.rightMulAction

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

omit [CompleteSpace R] in
/-- A potential stays smooth under a translation of the torus. -/
theorem contMDiff_comp_add (a : FlatTorus 2) {A : FlatTorus 2 → Plane →L[ℝ] R}
    (hA : ContMDiff (𝓡 2) 𝓘(ℝ, Plane →L[ℝ] R) ∞ A) :
    ContMDiff (𝓡 2) 𝓘(ℝ, Plane →L[ℝ] R) ∞ fun x => A (a + x) :=
  hA.comp (FlatTorus.addDiffeo a).contMDiff

/-- A translation of the torus is an isomorphism from the field of the translated potential to
the field of the potential. -/
theorem exists_iso_translate (a : FlatTorus 2) {A : FlatTorus 2 → Plane →L[ℝ] R}
    (hA : ContMDiff (𝓡 2) 𝓘(ℝ, Plane →L[ℝ] R) ∞ A) :
    ∃ h : SurfaceField.Iso ((torusUnits R).field (ofPotential (fun x => A (a + x))
        (contMDiff_comp_add a hA))) ((torusUnits R).field (ofPotential A hA)),
      ∀ x, h.base x = a + x := by
  refine ⟨{ base := FlatTorus.addDiffeo a
            preserves := FlatTorus.preserves_addDiffeo a
            map := fun q : (product R).E => ((a + q.1, q.2) : (product R).E)
            mem_connectionMaps := ⟨((FlatTorus.addDiffeo a).contMDiff.comp
              contMDiff_fst).prodMk contMDiff_snd, fun _ _ => rfl, fun q => ?_⟩
            proj_map := fun _ => rfl }, fun _ => rfl⟩
  refine ContinuousLinearMap.ext fun v => ?_
  have h := (((FlatTorus.addDiffeo a).mdifferentiable (by simp) q.1).hasMFDerivAt.comp q
    (hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓘(ℝ, R)) q)).prodMk
    (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ, R)) q)
  rw [FlatTorus.mfderiv_addDiffeo] at h
  show form A ((a + q.1, q.2) : (product R).E) (mfderiv ((𝓡 2).prod 𝓘(ℝ, R))
    ((𝓡 2).prod 𝓘(ℝ, R)) (fun p : (product R).E => ((a + p.1, p.2) : (product R).E)) q v) = _
  erw [h.mfderiv]
  rfl

/-- For the real units the fields of `dx` and of the product connection are not isomorphic over
the identity. -/
theorem not_exists_iso_dx :
    ¬ ∃ h : SurfaceField.Iso ((torusUnits ℝ).field dx) ((torusUnits ℝ).field (zero ℝ)),
      ⇑h.base = id := fun h => by
  obtain ⟨φ, hφ⟩ := SurfaceBundle.exists_iso_field_iff.1 h
  exact not_isPullback_dx φ hφ

end UnitsGauge

end ChernSimons
