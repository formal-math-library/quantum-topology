/-
Gluing relabelled cylinders to extended bordisms.
-/
import Canon.Bordism.Extended
import Canon.Bordism.Relabel
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.CylinderUnitLeft
import Canon.Lemmas.Bordism.CylinderUnitProduct
import Canon.Lemmas.Bordism.Relabel
import Canon.Lemmas.Bordism.SignatureCollarShrink
import Canon.Lemmas.CGP.CylinderLagrangian
import Canon.Lemmas.LinearAlgebra.MaslovVanishing

/-!
# Relabelled cylinders as units

The cylinder of a surface, read at the incoming end through a diffeomorphism that carries the
Lagrangian subspaces, is glued to a bordism to give the bordism read through the diffeomorphism,
with no correction of the weight.  The two maps are a shift along a collar shrunk to a given depth
and a map of the cylinder into that collar, so they keep whatever is a product there.

## Main results

* `FieldTheoryResults.RTDefect.exists_isGluing_relabelIn_cylinder`: the cylinder comes first.
* `FieldTheoryResults.RTDefect.exists_isGluing_relabelOut_cylinder`: the cylinder comes last.
-/

open scoped Manifold ContDiff
open Set BordismB AlgebraicTopology Manifold

noncomputable section

namespace FieldTheoryResults.RTDefect

variable {S T U : BordismB.ExtendedSurface}

/-- **A relabelled cylinder glued in front of a bordism relabels its incoming end.** -/
theorem exists_isGluing_relabelIn_cylinder (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hL : S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = T.lagrangian)
    (V : ExtendedBordismB T U) {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ β : ℝ → ℝ,
      (⟨(cylinder T.surface).relabelIn f hf, 0⟩ : ExtendedBordismB S T).IsGluing V
        ⟨V.toBordismB.relabelIn f hf, V.weight⟩
        (fun w => V.toBordismB.inCollar (halfLineMap (SmoothReparam.shrink ε)
          (halfLineMk (β (cylinderDiffeomorph T.surface w).1)),
            (cylinderDiffeomorph T.surface w).2))
        (collarTwist (shrunkCollar V.toBordismB.inCollar ε) Φ) := by
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  obtain ⟨Φ, hmono, hΦ0, hΦR⟩ := exists_diffeomorph_shift_eq_id one_pos
  have hg := isGluing_cylinder_left (V.toBordismB.shrinkInCollar hε) (cylinder T.surface)
    (cylinderDiffeomorph T.surface) (fun _ => rfl) (fun _ => rfl) hβ Φ hmono hΦ0
    fun t ht => hΦR t (by linarith)
  have hsame : ∃ δ : ℝ, 0 < δ ∧ ∀ p : EuclideanHalfSpace 1 × T.surface.carrier, p.1.1 0 < δ →
      (V.toBordismB.shrinkInCollar hε).inCollar p = V.toBordismB.inCollar p :=
    ⟨ε / 4, by linarith, fun p hp => shrunkCollar_of_lt hε hp⟩
  have hg' := (hg.of_equiv_source (W₂' := V.toBordismB) (Diffeomorph.refl _ _ _)
    (Manifold.Orientation.Preserves.id _) ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩
    (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _) hsame
    ⟨1, one_pos, fun _ _ => rfl⟩).of_equiv_target (X' := V.toBordismB)
    (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _) hsame ⟨1, one_pos, fun _ _ => rfl⟩
  obtain ⟨B, hB, hT⟩ := T.isLagrangian
  refine ⟨Φ, β, hg'.relabelIn f hf, B, hB, ?_⟩
  have hpush : ((cylinder T.surface).relabelIn f hf).pushLagrangian S.lagrangian =
      T.lagrangian := by
    show (S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
      ((cylinder T.surface).inEnd.comp ⟨f, f.continuous⟩))).map
        (singularCohomologyB.map ℝ ℝ 1 (cylinder T.surface).outEnd) = _
    rw [singularCohomologyB.map_comp, Submodule.comap_comp, hL, map_comap_map_inEnd_cylinder]
  rw [hpush, LinearMap.BilinForm.maslovIndexB_eq_zero_of_forall_mem B hT.1 fun x hx _ _ _ => hx]
  simp

/-- **A relabelled cylinder glued after a bordism relabels its outgoing end.** -/
theorem exists_isGluing_relabelOut_cylinder
    (f : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ U.surface.carrier)
    (hf : T.surface.orientation.Preserves U.surface.orientation f)
    (hL : T.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = U.lagrangian)
    (V : ExtendedBordismB S T) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ β : ℝ → ℝ,
      V.IsGluing (⟨(cylinder U.surface).relabelIn f hf, 0⟩ : ExtendedBordismB T U)
        ⟨V.toBordismB.relabelOut f hf, V.weight⟩
        (collarTwist (shrunkCollar (V.toBordismB.relabelOut f hf).outCollar ε) σ)
        (fun w => (V.toBordismB.relabelOut f hf).outCollar (halfLineMap (SmoothReparam.shrink ε)
          (halfLineMk (1 - β (cylinderDiffeomorph U.surface w).1)),
            (cylinderDiffeomorph U.surface w).2)) := by
  obtain ⟨σ, β, -, -, hg⟩ := exists_isGluing_cylinder_shrink (V.toBordismB.relabelOut f hf) hε
  obtain ⟨B, hB, hT⟩ := T.isLagrangian
  refine ⟨σ, β, (IsGluing.relabelOut_left_iff f hf).1 hg, B, hB, ?_⟩
  have hpull : ((cylinder U.surface).relabelIn f hf).pullLagrangian U.lagrangian =
      T.lagrangian := by
    show (U.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 (cylinder U.surface).outEnd)).map
      (singularCohomologyB.map ℝ ℝ 1 ((cylinder U.surface).inEnd.comp ⟨f, f.continuous⟩)) = _
    rw [singularCohomologyB.map_comp, Submodule.map_comp, map_comap_map_outEnd_cylinder, ← hL,
      Submodule.map_comap_eq_of_surjective (CGP.surjective_map_of_leftInverse
        ⟨f, f.continuous⟩ ⟨f.symm, f.symm.continuous⟩ f.symm_apply_apply)]
  rw [hpull, LinearMap.BilinForm.maslovIndexB_eq_zero_of_forall_mem B hT.1
    fun x _ y hy hxy => by simpa using T.lagrangian.sub_mem hxy hy]
  simp

end FieldTheoryResults.RTDefect

end
