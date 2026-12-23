/-
The dual of a triangulated bordism whose vertices have other numbers.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.LinkedFamilies
import Canon.Lemmas.DefectTQFT.SmoothBord.SmoothedGluing
import Canon.Lemmas.DefectTQFT.SmoothBord.Smoothing.Growth

/-!
# Duals and numbers of the vertices

The smoothed coordinates of a triangulated bordism, with other numbers for the vertices that
increase on each simplex, and zeros are a transverse family with the same dual.

## Main results

* `DefectTQFT.SmoothedBordism.isTransverseFamily_extend`: the family.
* `DefectTQFT.SmoothedBordism.toHom_dual_extend`: its dual.
-/

open Set Filter Topology Function OrientedStratified
open Manifold (IsSmoothable innerVal)
open scoped Manifold ContDiff

namespace DefectTQFT.SmoothedBordism

universe u

variable {m : ℕ} {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
  {s : SmoothedTriangulation X} {t : SmoothedTriangulation Y} (u : SmoothedBordism W s t) {N : ℕ}
  {e : Fin u.toTriangulation.numVertices → Fin N}

theorem contMDiff_extend (he : Injective e) :
    ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, Fin N → ℝ) ∞ fun x => extend e (u.coord x) 0 :=
  .function_extend he u.isSmoothed.contMDiff

theorem isSmoothable_extend (he : Injective e) :
    IsSmoothable (𝓡∂ (m + 1)) ((𝓡∂ (m + 1)).interior W.carrier) fun x =>
      extend e (u.coord x) (0 : Fin N → ℝ) := by
  have hε : 0 < smoothingError m := by unfold smoothingError; positivity
  have h (x) (hx : x ∈ (𝓡∂ (m + 1)).interior W.carrier) :=
    (u.isOfClass.followsAt_of_isSmoothedAt hε hx ((u.isSmoothed.contMDiff x).of_le (by simp))
      (u.isSmoothed.isSmoothedAt x)).extend he
  exact ⟨(u.contMDiff_extend he).continuous, ⟨∅, empty_subset _, isCompact_empty, fun x _ =>
    u.contMDiff_extend he x⟩, fun x hx => (h x hx).isLipschitzAt, fun x hx =>
    u.isOfClass.isIndependentAt (fun _ => u.smoothingError_mul_card_le) hx he.card_filter_le_two
      (h x hx)⟩

/-- The smoothed coordinates with other numbers for the vertices are a transverse family. -/
theorem isTransverseFamily_extend (he : Injective e) (hin : StrictMono fun v => e (u.inVertex v))
    (hout : StrictMono fun v => e (u.outVertex v)) :
    W.IsTransverseFamily s.coord t.coord fun x => extend e (u.coord x) (0 : Fin N → ℝ) where
  isTransverseAt x := by
    have : Nonempty (Fin N) := ⟨e (u.exists_pos (innerVal x)).choose⟩
    exact BordismB.isTransverseAt_of_isSmoothable (u.contMDiff_extend he)
      (u.isSmoothable_extend he) x
  exists_inCollar := by
    obtain ⟨δ, hδ, h⟩ := u.isSmoothed.exists_inCollar
    refine ⟨_, hin, δ, hδ, fun p hp => ?_⟩
    rw [h p hp]
    exact (u.strictMono_inVertex.injective.extend_comp he _ _).symm
  exists_outCollar := by
    obtain ⟨δ, hδ, h⟩ := u.isSmoothed.exists_outCollar
    refine ⟨_, hout, δ, hδ, fun p hp => ?_⟩
    rw [h p hp]
    exact (u.strictMono_outVertex.injective.extend_comp he _ _).symm
  exists_pos_in := s.exists_pos
  exists_pos_out := t.exists_pos

variable {L : Fin (m + 2) → Type u} {A : DualLabels L} {F : (adjacencyLevel.{u} (m + 1)).Maps L}

/-- The dual does not change when the vertices get other numbers that increase on each simplex. -/
theorem toHom_dual_extend (hA : A.HasDualModels F) (he : Injective e)
    (hm : ∀ c ∈ u.toTriangulation.faces, StrictMonoOn e c)
    (h : W.IsTransverseFamily s.coord t.coord fun x => extend e (u.coord x) (0 : Fin N → ℝ)) :
    (u.dual hA).toHom = (h.dual hA (s.isTransverseAt _) (t.isTransverseAt _)).toHom :=
  u.isTransverseFamily.toHom_dual_eq hA _ _ h (.refl _) (fun x _ =>
    ⟨(Diffeomorph.refl _ _ _).isLocalDiffeomorph x, Manifold.Orientation.Preserves.id _ x, by
      obtain ⟨c, hc, hxc⟩ := u.exists_largest_subset x
      exact ⟨e, (hm c hc).mono hxc, largest_extend he (u.exists_pos x), 1, .of_forall fun y =>
        ⟨continuousAt_const, one_pos, fun v _ w _ => by simp [he.extend_apply]⟩⟩⟩)
    one_pos (fun _ _ => rfl) fun _ _ => rfl

end DefectTQFT.SmoothedBordism
