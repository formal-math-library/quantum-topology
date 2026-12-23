/-
Lifts to a covering that are given on a dense set.
-/
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.ExtendFrom

/-!
# Lifts given on a dense set

A lift to a covering space extends from a dense set that is connected near every point.

## Main result

* `IsCoveringMap.exists_lift_of_dense`
-/

open Filter Set Topology

/-- **A lift extends from a dense set** that is connected near every point. -/
theorem IsCoveringMap.exists_lift_of_dense {S Y M : Type*} [TopologicalSpace S]
    [TopologicalSpace Y] [T3Space Y] [TopologicalSpace M] {c : Y → M} (hc : IsCoveringMap c)
    {f : S → M} (hf : Continuous f) {D : Set S} (hD : Dense D)
    (hconn : ∀ x, ∀ V ∈ 𝓝 x, ∃ V' ∈ 𝓝 x, V' ⊆ V ∧ IsPreconnected (V' ∩ D)) {g : S → Y}
    (hg : ContinuousOn g D) (hgf : ∀ x ∈ D, c (g x) = f x) :
    ∃ F : C(S, Y), EqOn F g D ∧ ∀ x, c (F x) = f x := by
  have key : ∀ x, ∃ y, c y = f x ∧ Tendsto g (𝓝[D] x) (𝓝 y) := fun x => by
    obtain ⟨_, U, hxU, hU, hcU, H, hH⟩ := hc (f x)
    obtain ⟨V, hV, hVU, hVc⟩ := hconn x _ (hf.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU))
    obtain ⟨a, ha⟩ := mem_closure_iff_nhds.1 (hD x) V hV
    have hs (s : ↥(V ∩ D)) : g s ∈ c ⁻¹' U := by
      rw [mem_preimage, hgf s s.2.2]
      exact hVU s.2.1
    have := isPreconnected_iff_preconnectedSpace.1 hVc
    have hcont : Continuous fun s : ↥(V ∩ D) => H ⟨g s, hs s⟩ :=
      H.continuous.comp ((hg.mono inter_subset_right).domRestrict.subtype_mk _)
    obtain ⟨i, hi⟩ : ∃ i, ∀ s : ↥(V ∩ D), (H ⟨g s, hs s⟩).2 = i := ⟨_, fun s =>
      PreconnectedSpace.constant ‹_› (continuous_snd.comp hcont) (y := ⟨a, ha⟩)⟩
    refine ⟨H.symm (⟨f x, hxU⟩, i), by rw [← hH, H.apply_symm_apply], fun W hW => ?_⟩
    have h1 : Continuous fun u : U => (H.symm (u, i) : Y) :=
      continuous_subtype_val.comp (H.symm.continuous.comp (by fun_prop))
    have h2 := hU.isOpenMap_subtype_val.image_mem_nhds (h1.continuousAt.preimage_mem_nhds hW)
    rw [mem_map]
    filter_upwards [mem_nhdsWithin_of_mem_nhds hV, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hf.continuousAt.preimage_mem_nhds h2)]
      with s hsV hsD ⟨u, hu, hus⟩
    have h3 : H ⟨g s, hs ⟨s, hsV, hsD⟩⟩ = (u, i) :=
      Prod.ext (Subtype.ext ((hH _).trans ((hgf s hsD).trans hus.symm))) (hi ⟨s, hsV, hsD⟩)
    have h4 : (H.symm (u, i) : Y) ∈ W := hu
    rwa [← h3, H.symm_apply_apply] at h4
  choose F hF hgF using key
  have heq : extendFrom D g = F := funext fun x => extendFrom_eq (hD x) (hgF x)
  refine ⟨⟨F, heq ▸ continuous_extendFrom hD fun x => ⟨_, hgF x⟩⟩, fun x hx => ?_, hF⟩
  have := mem_closure_iff_nhdsWithin_neBot.1 (hD x)
  exact tendsto_nhds_unique (hgF x) (hg x hx)
