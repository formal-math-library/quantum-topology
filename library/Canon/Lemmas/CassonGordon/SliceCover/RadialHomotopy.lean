/-
Homotopies of the base lift to the completion of a covering.
-/
import Canon.Lemmas.CassonGordon.SliceCover.BranchedCompletion
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Homotopies and compact sets in the completion

A homotopy of the base that starts at the identity and keeps the branch set and its complement
lifts to the completion of a covering.  For a covering with finite fibres the projection of the
completion is proper.

## Main results

* `CassonGordon.Completion.exists_liftHomotopy`.
* `CassonGordon.Completion.isProperMap_proj`.
-/

open Set Topology Filter unitInterval

namespace CassonGordon.Completion

variable {X : Type} [TopologicalSpace X] {Z : Set X} {E : Type} [TopologicalSpace E]
  {p : E → ↥Zᶜ} (hp : IsCoveringMap p)

include hp in
/-- **Lifting homotopies.**  A homotopy of the base from the identity, under which a point stays
in the branch set or off it, lifts to a homotopy of the completion from the identity. -/
theorem exists_liftHomotopy (H : C(I × X, X)) (h0 : ∀ x, H (0, x) = x)
    (hZ : ∀ t x, H (t, x) ∈ Z ↔ x ∈ Z) :
    ∃ H' : C(I × Completion p, Completion p), (∀ u, H' (0, u) = u) ∧
      ∀ t u, proj (H' (t, u)) = H (t, proj u) := by
  classical
  let G : C(I × E, ↥Zᶜ) :=
    ⟨fun a => ⟨H (a.1, p a.2), fun h => (p a.2).2 ((hZ _ _).1 h)⟩,
      (H.continuous.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp (hp.continuous.comp continuous_snd)))).subtype_mk _⟩
  have hG0 : ∀ a, G (0, a) = p ((ContinuousMap.id E) a) := fun a => Subtype.ext (h0 _)
  let L := hp.liftHomotopy G (ContinuousMap.id E) hG0
  have hL : ∀ t a, (p (L (t, a)) : X) = H (t, p a) := fun t a =>
    congrArg Subtype.val (congrFun (hp.liftHomotopy_lifts G _ hG0) (t, a))
  let F : I × Completion p → Completion p := fun a =>
    match a.2 with
    | Sum.inl b => ofCover (L (a.1, b))
    | Sum.inr z => ofBranch ⟨H (a.1, z), (hZ _ _).2 z.2⟩
  have hproj : ∀ t u, proj (F (t, u)) = H (t, proj u) := by
    intro t u
    rcases exists_eq u with ⟨a, rfl⟩ | ⟨z, rfl⟩
    · exact hL t a
    · rfl
  have hι := isOpenEmbedding_ofCover (p := p) hp.continuous
  refine ⟨⟨F, continuous_iff.2 ⟨?_, fun W hW => ?_⟩⟩, fun u => ?_, hproj⟩
  · exact (H.continuous.comp (continuous_fst.prodMk (continuous_proj.comp continuous_snd))).congr
      fun a => (hproj a.1 a.2).symm
  · have h : F ⁻¹' (ofCover '' W) = Prod.map id ofCover '' (L ⁻¹' W) := by
      ext ⟨t, u⟩
      rcases exists_eq u with ⟨a, rfl⟩ | ⟨z, rfl⟩
      · constructor
        · rintro ⟨b, hb, hbu⟩
          exact ⟨(t, a), show L (t, a) ∈ W from ofCover_injective hbu ▸ hb, rfl⟩
        · rintro ⟨⟨s, b⟩, hb, hsb⟩
          obtain ⟨rfl, h2⟩ := Prod.mk.injEq _ _ _ _ ▸ hsb
          obtain rfl := ofCover_injective h2
          exact ⟨_, hb, rfl⟩
      · exact ⟨fun ⟨_, _, h⟩ => absurd h Sum.inl_ne_inr,
          fun ⟨_, _, h⟩ => absurd (congrArg Prod.snd h) Sum.inl_ne_inr⟩
    rw [h]
    exact (IsOpenMap.id.prodMap hι.isOpenMap) _ (hW.preimage L.continuous)
  · rcases exists_eq u with ⟨a, rfl⟩ | ⟨z, rfl⟩
    · exact congrArg ofCover (hp.liftHomotopy_zero G _ hG0 a)
    · exact congrArg ofBranch (Subtype.ext (h0 z))

include hp in
/-- The projection of the completion of a covering with finite fibres is proper. -/
theorem isProperMap_proj (hZc : IsClosed Z) (hfin : ∀ x, Finite (p ⁻¹' {x})) :
    IsProperMap (proj (p := p)) := by
  refine isProperMap_iff_ultrafilter.2 ⟨continuous_proj, fun 𝒰 x h => ?_⟩
  by_cases hx : x ∈ Z
  · refine ⟨ofBranch ⟨x, hx⟩, rfl, ?_⟩
    rw [nhds_ofBranch]
    exact map_le_iff_le_comap.1 h
  · obtain ⟨hd, U, hxU, hUo, -, Φ, hΦ⟩ := hp ⟨x, hx⟩
    have := hfin ⟨x, hx⟩
    obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 hUo
    let ι : ↥(p ⁻¹' U) → Completion p := ofCover ∘ Subtype.val
    have hι : Function.Injective ι := ofCover_injective.comp Subtype.val_injective
    have hrange : range ι ∈ 𝒰 := by
      have hxO : x ∈ O := by rw [← hOU] at hxU; exact hxU
      refine mem_of_superset (h (inter_mem (hO.mem_nhds hxO)
        (hZc.isOpen_compl.mem_nhds hx))) ?_
      rintro u ⟨hu, huZ⟩
      obtain ⟨a, rfl⟩ := exists_ofCover_of_proj_notMem huZ
      exact ⟨⟨a, show p a ∈ U from hOU ▸ hu⟩, rfl⟩
    -- the sheet that carries the ultrafilter
    let 𝒱 := 𝒰.comap hι hrange
    have hmap : Tendsto ι 𝒱 𝒰 := map_comap_le
    have hfst : Tendsto (fun a => (Φ a).1) 𝒱 (𝓝 ⟨⟨x, hx⟩, hxU⟩) := by
      rw [tendsto_subtype_rng, tendsto_subtype_rng]
      exact (Tendsto.comp h hmap).congr fun a => congrArg Subtype.val (hΦ a).symm
    obtain ⟨i, hi⟩ := Ultrafilter.eq_pure_of_finite (𝒱.map fun a => (Φ a).2)
    have hsnd : Tendsto (fun a => (Φ a).2) 𝒱 (𝓝 i) := by
      show (Ultrafilter.map (fun a => (Φ a).2) 𝒱 : Filter _) ≤ 𝓝 i
      rw [hi, Ultrafilter.coe_pure]
      exact pure_le_nhds i
    refine ⟨ι (Φ.symm (⟨⟨x, hx⟩, hxU⟩, i)), ?_, ?_⟩
    · show (p (Φ.symm (⟨⟨x, hx⟩, hxU⟩, i)).1 : X) = x
      rw [← hΦ, Φ.apply_symm_apply]
    · have h1 : Tendsto (fun a => Φ.symm ((Φ a).1, (Φ a).2)) 𝒱
          (𝓝 (Φ.symm (⟨⟨x, hx⟩, hxU⟩, i))) :=
        (Φ.symm.continuous.tendsto _).comp (hfst.prodMk_nhds hsnd)
      have h2 : Tendsto ι 𝒱 (𝓝 (ι (Φ.symm (⟨⟨x, hx⟩, hxU⟩, i)))) :=
        (((isOpenEmbedding_ofCover hp.continuous).continuous.comp
          continuous_subtype_val).tendsto _).comp (h1.congr fun a => Φ.symm_apply_apply a)
      rw [Tendsto, show (𝒱 : Filter _) = comap ι 𝒰 from rfl, map_comap_of_mem hrange] at h2
      exact h2

end CassonGordon.Completion
