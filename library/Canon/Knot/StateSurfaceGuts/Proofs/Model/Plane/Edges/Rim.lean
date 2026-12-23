/-
The rim of a level of a plane system.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Slabs
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.System
import Canon.Lemmas.Topology.InvarianceOfDomainPlane

/-!
# The rim of a level of a plane system

A level of a disc of a plane system and the disc of the shell are two embeddings of the closed disc
with one image, so invariance of domain carries the rim onto the frontier of the face, straightened.
There the rim is on the surface exactly off the windows.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.IsPlaneSystem.exists_rim`
-/

open Set Topology Metric

noncomputable section

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n} {X : BoxSystem D} {r R : ℝ}

/-- An injective continuous map of the closed disc into itself keeps the open disc. -/
theorem norm_lt_one_of_injective {g : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1}
    (hg : Continuous g) (hi : Function.Injective g) {z : closedBall (0 : ℂ) 1}
    (hz : ‖(z : ℂ)‖ < 1) : ‖(g z : ℂ)‖ < 1 := by
  set U : Set (closedBall (0 : ℂ) 1) := {w | ‖(w : ℂ)‖ < 1}
  set f : ℂ → ℂ := Function.extend Subtype.val (fun w => (g w : ℂ)) 0
  have hf : ∀ w : closedBall (0 : ℂ) 1, f w = g w := Subtype.val_injective.extend_apply _ _
  have himg : Subtype.val '' U = ball (0 : ℂ) 1 := by
    ext w
    exact ⟨fun ⟨v, hv, e⟩ => e ▸ mem_ball_zero_iff.2 hv,
      fun hw => ⟨⟨w, ball_subset_closedBall hw⟩, mem_ball_zero_iff.1 hw, rfl⟩⟩
  have hfc : ContinuousOn f (ball (0 : ℂ) 1) := himg ▸
    (Topology.IsInducing.subtypeVal.continuousOn_image_iff).2
      ((continuous_subtype_val.comp hg).continuousOn.congr fun w _ => hf w)
  have hfi : InjOn f (ball (0 : ℂ) 1) := by
    rw [← himg]
    rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ e
    rw [hf, hf] at e
    exact congrArg Subtype.val (hi (Subtype.ext e))
  have hsub : f '' ball (0 : ℂ) 1 ⊆ closedBall 0 1 := by
    rw [← himg]
    rintro _ ⟨_, ⟨w, -, rfl⟩, rfl⟩
    exact hf w ▸ (g w).2
  have h := interior_maximal hsub (isOpen_image_of_continuousOn_of_injOn_of_finrank_eq_two Complex.finrank_real_complex
    Complex.finrank_real_complex isOpen_ball hfc hfi)
    ⟨z, mem_ball_zero_iff.2 hz, rfl⟩
  rwa [interior_closedBall _ one_ne_zero, mem_ball_zero_iff, hf] at h

/-- A homeomorphism of the closed disc keeps its rim. -/
theorem norm_eq_one_iff (g : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1)
    (z : closedBall (0 : ℂ) 1) : ‖(g z : ℂ)‖ = 1 ↔ ‖(z : ℂ)‖ = 1 := by
  have h1 := mem_closedBall_zero_iff.1 (g z).2
  have h2 := mem_closedBall_zero_iff.1 z.2
  refine ⟨fun h => h2.eq_or_lt.resolve_right fun hz => ?_,
    fun h => h1.eq_or_lt.resolve_right fun hz => ?_⟩
  · exact (norm_lt_one_of_injective g.continuous g.injective hz).ne h
  · have := norm_lt_one_of_injective g.symm.continuous g.symm.injective hz
    rw [g.symm_apply_apply] at this
    exact this.ne h

namespace IsPlaneSystem

variable {Y : Type*} [TopologicalSpace Y] {P : Set Y} {m : ℕ}
  {π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {Ds : DiscSystem P m}
  {face : Fin m → Set (EuclideanSpace ℝ (Fin 2))}

/-- **The rim of a level is carried onto the frontier of its face**, and it lies on the surface
exactly off the windows. -/
theorem exists_rim (hsys : X.IsPlaneSystem π r R Ds face) (hπ : Continuous π) (S : X.StateDiscs)
    (hP : ∀ y, y ∈ P ↔ π y ∈ Knot.stereoInv '' S.canSurface (1 / 4) one_pos)
    (hR : S.IsRoom R) (hr : r ∈ Ioo 0 outer) {C : Diagram.PD} {o : C.Orientation}
    (hC : C.Presents o D) (hc : C.IsConnected) (i : Fin m) (t : ℝ) :
    ∃ φ : closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 2), Continuous φ ∧
      BijOn φ {z | ‖(z : ℂ)‖ = 1} (frontier (face i)) ∧
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → π (Ds.slab i (z, t)) = Knot.stereoInv
        (X.levelMap (face i) r (slabLevel t) (X.straighten (face i) (slabLevel t) (φ z)))) ∧
      ∀ z : closedBall (0 : ℂ) 1, z ∈ Ds.edges i ↔
        ‖(z : ℂ)‖ = 1 ∧ φ z ∉ X.window (face i) := by
  set K := face i
  set s := slabLevel t
  have hs : s ∈ Ioo (-1 : ℝ) 1 := slabLevel_mem t
  have hK : X.IsFace K := hsys.isFace i
  obtain ⟨H, b, hH, hHf⟩ := hK.exists_homeomorph hC hc
  set f : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun z => π (Ds.slab i (z, t)) with hfdef
  have hfc : Continuous f :=
    hπ.comp ((Ds.isOpenEmbedding_slab i).continuous.comp (continuous_id.prodMk continuous_const))
  set Ψ : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun z => Knot.stereoInv (X.faceDisc K H b r R (s, z))
  have hΨ : IsEmbedding Ψ := by
    refine (Continuous.isClosedEmbedding (Knot.isOpenEmbedding_stereoInv.continuous.comp
      ((hK.continuousOn_faceDisc S hR hH).comp_continuous
        (f := fun z : closedBall (0 : ℂ) 1 => (s, (z : ℂ))) (by fun_prop) fun z => ⟨hs, z.2⟩))
      fun a a' e => Subtype.ext (congrArg Prod.snd (hK.injOn_faceDisc S hr hR hH
        (mk_mem_prod hs a.2) (mk_mem_prod hs a'.2) (Knot.stereoInv_injective e)))).isEmbedding
  have hfwd : ∀ z, ∃ w, Ψ w = f z := fun z => by
    obtain ⟨P', hP', e⟩ := (hsys.image_level i t).le ⟨_, ⟨(z, t), rfl, rfl⟩, rfl⟩
    rw [← hK.image_faceDisc S hR hH hs] at hP'
    obtain ⟨w, hw, rfl⟩ := hP'
    exact ⟨⟨w, hw⟩, e⟩
  choose g hg using hfwd
  have hgc : Continuous g := hΨ.continuous_iff.2 (hfc.congr fun z => (hg z).symm)
  have hgi : Function.Injective g := fun a a' e =>
    hsys.injOn_level i t (mem_univ a) (mem_univ a') (show f a = f a' by rw [← hg, ← hg, e])
  have hgs : Function.Surjective g := fun w => by
    obtain ⟨_, ⟨⟨z, t'⟩, (rfl : t' = t), rfl⟩, e⟩ := (hsys.image_level i t).ge
      ⟨_, (hK.image_faceDisc S hR hH hs).le ⟨w, w.2, rfl⟩, rfl⟩
    exact ⟨z, hΨ.injective ((hg z).trans e)⟩
  let G : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hgi, hgs⟩) hgc
  have hlev : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → f z =
      Knot.stereoInv (X.levelMap K r s (X.straighten K s (H (g z)))) := fun z hz => by
    rw [← hg z]
    simp only [Ψ]
    rw [hK.faceDisc_rim (b := b) hR hHf hs
      (show ‖(g z : ℂ)‖ = 1 from (norm_eq_one_iff G z).2 hz)]
  refine ⟨fun z => H (g z), H.continuous.comp (continuous_subtype_val.comp hgc),
    ⟨fun z hz => ?_, fun a _ a' _ e => hgi (Subtype.ext (H.injective e)), fun q hq => ?_⟩, hlev,
    fun z => ?_⟩
  · rw [hHf]
    exact mem_image_of_mem H (mem_sphere_zero_iff_norm.2 ((norm_eq_one_iff G z).2 hz))
  · rw [hHf] at hq
    obtain ⟨w, hw, rfl⟩ := hq
    obtain ⟨z, hz⟩ := hgs ⟨w, sphere_subset_closedBall hw⟩
    refine ⟨z, (norm_eq_one_iff G z).1 ?_, by simp only [hz]⟩
    show ‖(g z : ℂ)‖ = 1
    rw [hz]
    exact mem_sphere_zero_iff_norm.1 hw
  · have hkey : ‖(z : ℂ)‖ = 1 → (Ds.slab i (z, t) ∈ P ↔ H (g z) ∉ X.window K) := fun hz => by
      rw [hP, show π (Ds.slab i (z, t)) = f z from rfl, hlev z hz,
        Knot.stereoInv_injective.mem_set_image]
      refine ⟨fun h hw => ?_, hK.levelMap_straighten_of_notMem_window S hr hs
        (hHf ▸ mem_image_of_mem H (mem_sphere_zero_iff_norm.2 ((norm_eq_one_iff G z).2 hz)))⟩
      obtain ⟨x, p, α, hp, hα, e⟩ := levelMap_straighten_of_mem_window (r := r) hs hw
      exact tubePoint_notMem_canSurface S hr x hp hα (e ▸ h)
    exact ⟨fun h => ⟨h.1, (hkey h.1).1 ((Ds.slab_mem_iff i (z, t)).2 h)⟩,
      fun h => (Ds.slab_mem_iff i (z, t)).1 ((hkey h.1).2 h.2)⟩

end IsPlaneSystem

end SkeinStructure.StateSurface.BoxSystem

end
