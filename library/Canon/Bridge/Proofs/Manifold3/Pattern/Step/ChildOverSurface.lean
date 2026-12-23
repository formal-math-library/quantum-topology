/-
Regions of a child inside the lifted surface.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.ChildOldRegions

/-!
# Regions of a child over the surface

An open connected part of the lifted surface inside the closed region of a vertex, off the
boundary and off the web of the child, with its frontier in the web, lifts to a component of the
child.  It is the region of a set of faces drawn in the parent's cover if its frontier is in their
places and links and its closure reaches those.

## Main results

* `Manifold3.Pattern.Cut.child_component_over_surface`: the component.
* `Manifold3.Pattern.Cut.child_isCellRegion_over_surface`: **the region of its faces**.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology Filter TopManifold

namespace Manifold3.Pattern.Cut

variable {X W X' : Type} [TopologicalSpace X] [TopologicalSpace W] [TopologicalSpace X']
  {p : W → X} {m : Marking X} {m' : Marking X'} [T2Space X] [LocallyPathConnectedSpace W]
  [CompactSpace X'] [PathConnectedSpace X] [LocallyPathConnectedSpace X] (c : Cut m m')
  (hp : Canon.IsUniversalCover p) (w₀ : W) {v : Canon.Piece (p w₀) c.C.surfaceᶜ}
  (hX : IsTopologicalManifold 3 X) {U : Set W} (hUv : U ⊆ c.C.region hp w₀ v)
  (hUp : IsPreconnected U) (hUb : ∀ t ∈ U, p t ∉ boundary 3 X) (hUS : U ⊆ p ⁻¹' c.C.surface)
  (hUo : ∀ t ∈ U, ∀ᶠ w in 𝓝 t, p w ∈ c.C.surface → w ∈ closure U)
  {Wb : Set (c.LiftedPiece hp w₀ v)}
  (hUw : ∀ y : c.LiftedPiece hp w₀ v, y.1.1.2 ∈ U → y ∉ Wb)
  (hfront : ∀ y : c.LiftedPiece hp w₀ v, y.1.1.2 ∈ closure U → y.1.1.2 ∉ U → y ∈ Wb)

include hX hUv hUp hUb hUS hUo hUw hfront in
/-- **A part of the surface cut off by the web lifts to a component.** -/
theorem child_component_over_surface {y : c.LiftedPiece hp w₀ v} (hy : y.1.1.2 ∈ U) :
    connectedComponentIn ((fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \ Wb) y =
      {u | u.1.1.2 ∈ U} := by
  set R := {u : c.LiftedPiece hp w₀ v | u.1.1.2 ∈ U}
  set A := (fun u : c.LiftedPiece hp w₀ v => u.1.1.1) ⁻¹' boundary 3 X' \ Wb
  have hc : Continuous fun u : c.LiftedPiece hp w₀ v => u.1.1.2 := by fun_prop
  have hRA : R ⊆ A := fun u hu => ⟨by
    rw [c.preimage_boundary hp w₀]
    exact .inr (hUS hu), hUw u hu⟩
  refine ((c.isPreconnected_preimage_region hp w₀ hX hUp hUv).subset_connectedComponentIn hy
    hRA).antisymm' ?_
  -- the rest is closed
  let O := {u : c.LiftedPiece hp w₀ v | ∀ᶠ x in 𝓝 u, x ∈ A → x ∈ R}
  have hO : IsOpen O := isOpen_setOfPred_eventually_nhds
  have hRO : R ⊆ O := by
    intro u hu
    have hbd : IsClosed (p ⁻¹' boundary 3 X) :=
      (isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x).preimage
        hp.isCoveringMap.continuous
    filter_upwards [hc.continuousAt.eventually (hUo _ hu),
      hc.continuousAt.preimage_mem_nhds (hbd.isOpen_compl.mem_nhds (hUb _ hu))] with x hx hxb hxA
    have hxS : p x.1.1.2 ∈ c.C.surface := by
      have := hxA.1
      rw [c.preimage_boundary hp w₀] at this
      exact this.resolve_left hxb
    by_contra hn
    exact hxA.2 (hfront x (hx hxS) hn)
  have hclos : closure R ∩ A ⊆ R := by
    rintro u ⟨hu, huA⟩
    by_contra hn
    rw [c.closure_preimage_region hp w₀ hX hUv] at hu
    exact huA.2 (hfront u hu hn)
  intro u hu
  have hC := connectedComponentIn_subset A y
  by_contra hn
  obtain ⟨x, hx, hxR, hxO⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn
    _ _ isClosed_closure hO.isClosed_compl
    (fun x hx => or_iff_not_imp_left.2 fun hxR hxO =>
      hxR (subset_closure (hxO.self_of_nhds (hC hx))))
    ⟨y, mem_connectedComponentIn (hRA hy), subset_closure hy⟩
    ⟨u, hu, fun huO => hn (huO.self_of_nhds (hC hu))⟩
  exact hxO (hRO (hclos ⟨hxR, hC hx⟩))

variable {F' : Type} {D' : SimpleGraph F'} {P : F' → Set W} {L : F' → F' → Set W}

include hX hUv in
/-- **It is the region of faces** whose places and links in the cover hold its frontier and
reach its closure. -/
theorem child_isCellRegion_over_surface {s : Set F'} (hK : IsCompact (closure U))
    (hsub : closure U \ U ⊆ web D' P L s)
    (hmeet : ∀ a ∈ s, (closure U ∩ P a).Nonempty)
    (hlink : ∀ a ∈ s, ∀ b ∈ s, D'.Adj a b → L a b ⊆ closure U) :
    IsCellRegion D' (fun a => {u : c.LiftedPiece hp w₀ v | u.1.1.2 ∈ P a})
      (fun a b => {u : c.LiftedPiece hp w₀ v | u.1.1.2 ∈ L a b}) s
      {u : c.LiftedPiece hp w₀ v | u.1.1.2 ∈ U} := by
  have hcl := c.closure_preimage_region hp w₀ hX hUv
  refine ⟨?_, fun u hu => ?_, fun a ha => ?_, fun a ha b hb h u hu => ?_⟩
  · rw [hcl]
    exact c.isCompact_preimage_region hp w₀ hX hK
  · rw [hcl] at hu
    rcases hsub ⟨hu.1, hu.2⟩ with h | h
    · refine .inl ?_
      simp only [mem_iUnion] at h ⊢
      exact h
    · refine .inr ?_
      simp only [mem_iUnion] at h ⊢
      exact h
  · obtain ⟨t, ht, hta⟩ := hmeet a ha
    have htv : t ∈ c.C.region hp w₀ v :=
      closure_minimal hUv (c.C.isClosed_region hp w₀ v) ht
    set e := c.splitting.regionHomeomorph hp w₀ c.isManifold
      (IsSplitting.exists_nhds_loops_null hX) v
    have hx : (e.symm ⟨t, htv⟩).1.1.2 = t := congrArg Subtype.val (e.apply_symm_apply ⟨t, htv⟩)
    refine ⟨e.symm ⟨t, htv⟩, ?_, mem_of_eq_of_mem (s := P a) hx hta⟩
    rw [hcl]
    exact mem_of_eq_of_mem (s := closure U) hx ht
  · rw [hcl]
    exact hlink a ha b hb h hu

end Manifold3.Pattern.Cut

end
