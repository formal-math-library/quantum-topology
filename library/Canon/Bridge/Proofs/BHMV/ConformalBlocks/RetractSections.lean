import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Sections of a covering near a closed embedded absolute extensor

A closed embedded copy of a space with the Tietze extension property is a retract of an open
subset of a normed space, and near it the retraction is homotopic to the identity by segments. So
a covering has, over a connected neighbourhood of such a copy, a section through every point, even
when the copy is wild.

## Main results

* `Canon.RetractSections.exists_nhds_sections`
-/

noncomputable section

open Set Topology Filter
open scoped unitInterval

namespace Canon.RetractSections

universe u v w

variable {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] {U : TopologicalSpace.Opens G}
  {Q : Type v} [TopologicalSpace Q]
  [SimplyConnectedSpace Q] [LocallyPathConnectedSpace Q] [TietzeExtension.{u, v} Q]

/-- A covering has a section through every point over some connected open neighbourhood of a
closed embedded absolute extensor. -/
theorem exists_nhds_sections {P : C(Q, U)} (hP : IsClosedEmbedding P) :
    ∃ W : Set U, IsOpen W ∧ range P ⊆ W ∧ IsPreconnected W ∧
      ∀ {E : Type w} [TopologicalSpace E] {p : E → U}, IsCoveringMap p → ∀ (x : W)
          (z : E), p z = x.1 →
         ∃ s : C(W, E), s x = z ∧ ∀ y, p (s y) = y.1 := by
  obtain ⟨ρ, hρ⟩ := (ContinuousMap.id Q).exists_extension hP
  have hρP : ∀ q, ρ (P q) = q := fun q => DFunLike.congr_fun hρ q
  let seg : I × U → G := fun q => (1 - (q.1 : ℝ)) • (P (ρ q.2) : G) + (q.1 : ℝ) • (q.2 : G)
  have hseg : Continuous seg := by fun_prop
  let W₀ : Set U := {x | ∀ t : I, seg (t, x) ∈ U}
  have hW₀ : IsOpen W₀ := by
    rw [isOpen_iff_eventually]
    intro x hx
    have h := isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun (y : U) (t : I) => seg (t, y) ∈ U) fun t _ =>
        ((U.isOpen.preimage (hseg.comp continuous_swap)).mem_nhds (x := (x, t)) (hx t))
    filter_upwards [h] with y hy using fun t => hy t (mem_univ t)
  have hPW₀ : range P ⊆ W₀ := by
    rintro _ ⟨q, rfl⟩ t
    show seg (t, P q) ∈ U
    simp only [seg, hρP, ← add_smul, sub_add_cancel, one_smul, SetLike.coe_mem]
  obtain ⟨q₀⟩ : Nonempty Q := inferInstance
  have := U.isOpen.locallyConnectedSpace
  set W := connectedComponentIn W₀ (P q₀) with hW
  have hsub : ∀ y : W, (y : U) ∈ W₀ := fun y => connectedComponentIn_subset _ _ y.2
  let h : C(I × W, U) := ⟨fun q => ⟨seg (q.1, q.2.1), hsub q.2 q.1⟩, by fun_prop⟩
  have h0 : ∀ y : W, h (0, y) = P (ρ y) := fun y => Subtype.ext (by simp [h, seg])
  have h1 : ∀ y : W, h (1, y) = y := fun y => Subtype.ext (by simp [h, seg])
  refine ⟨W, hW₀.connectedComponentIn,
    (isPreconnected_range P.continuous).subset_connectedComponentIn ⟨q₀, rfl⟩ hPW₀,
    isPreconnected_connectedComponentIn, fun {E} _ {p} hp x z hz => ?_⟩
  -- lift the segment of `x` backwards from `z`
  let back : C(I, U) := ⟨fun t => h (unitInterval.symm t, x), by fun_prop⟩
  obtain ⟨L, hL, hL0⟩ := hp.exists_path_lifts back z (by simpa [back, h1] using hz.symm)
  obtain ⟨Ph, ⟨hPh, hPhp⟩, -⟩ := hp.existsUnique_continuousMap_lifts P (ρ x) (L 1)
    ((congrFun hL 1).trans (by simp [back, h0]))
  have hf : ∀ y : W, h (0, y) = p ((Ph.comp (ρ.comp ⟨Subtype.val, continuous_subtype_val⟩)) y) :=
    fun y => (h0 y).trans (congrFun hPhp (ρ y)).symm
  have hlift := congrFun (hp.liftHomotopy_lifts h _ hf)
  refine ⟨⟨fun y => hp.liftHomotopy h _ hf (1, y), by fun_prop⟩, ?_,
    fun y => (hlift (1, y)).trans (h1 y)⟩
  have := congrFun (hp.eq_of_comp_eq (g₁ := fun t => hp.liftHomotopy h _ hf (t, x))
    (g₂ := fun t => L (unitInterval.symm t)) (by fun_prop) (by fun_prop)
    (funext fun t => (hlift (t, x)).trans (by simp [show p (L (unitInterval.symm t)) = back
        (unitInterval.symm t) from congrFun hL _,
      back]))
    0 (by simp [hp.liftHomotopy_zero h _ hf, hPh])) 1
  simpa [hL0] using this

end Canon.RetractSections

end
