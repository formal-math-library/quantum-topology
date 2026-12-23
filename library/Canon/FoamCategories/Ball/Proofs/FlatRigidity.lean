/-
Tangle maps of the arcs of flat windows are told by the root value.
-/
import Canon.Bridge.Proofs.Knot.SphereLink
import Canon.FoamCategories.Ball.Proofs.FlatWindowValues
import Canon.Lemmas.FloerLinks.Locality.Joined
import Canon.Lemmas.FoamCategories.Lasagna.RoundDisc

/-!
# Rigidity of the arc of a flat window

At either time of a flat window the segments of a drawing in its disc make up one arc, which
reaches the rim where a segment outside goes on, the same on both sides.  So in every completion
the segments inside take the one pigment of that segment, and tangle maps are told by the root
value.

## Main results

* `FloerLinks.LocalMaps.insideSupport_flatWindow`: the arc.
* `FloerLinks.LocalMaps.hasFlatRigidity`: **the arcs are rigid.**
-/

noncomputable section

open CategoryTheory FoamCat Set Canon.LinkCobordism

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b τ : ℝ}
  {W : Canon.DrawnDiagram}

/-- **At either time of a flat window the segments in the disc make up what the diagram has in the
disc, connected and reaching the rim.** -/
theorem insideSupport_flatWindow (h : T.IsFlatWindow c r a b) (hτ : τ ∈ ({a, b} : Set ℝ))
    (hW : T.IsSliceAt τ W.link) {A : Drawn W.link} {o : ℝ × ℝ} {ρ : ℝ} {m : ℕ}
    (hdisc : A.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (hfit : FitsDisc A.diagram (Canon.roundDisc o ρ) m) :
    Locality.insideSupport (Canon.roundDisc o ρ) A.diagram =
        diagramSupport A.diagram ∩ Canon.roundDisc o ρ ∧
      _root_.IsPreconnected (Locality.insideSupport (Canon.roundDisc o ρ) A.diagram) ∧
      ∃ x ∈ Locality.insideSupport (Canon.roundDisc o ρ) A.diagram,
        x ∉ interior (Canon.roundDisc o ρ) := by
  set U := Canon.roundDisc o ρ
  have hU : StrictConvex ℝ U := strictConvex_roundDisc o ρ
  have hτ' : τ ∈ Icc a b := by
    rcases hτ with rfl | rfl
    exacts [left_mem_Icc.2 h.lt.le, right_mem_Icc.2 h.lt.le]
  obtain ⟨φ⟩ := h.arc τ hτ
  let g : Icc (0 : ℝ) 1 → ℝ × ℝ := fun x => A.chart.symm (Canon.shadowPoint (φ.symm x).1)
  have hgc : Continuous g := by
    have hs : Continuous Canon.shadowPoint := by
      unfold Canon.shadowPoint
      fun_prop
    exact A.chart.symm.continuous.comp
      (hs.comp (continuous_subtype_val.comp φ.symm.continuous))
  have hgi : Function.Injective g := fun x y e => φ.symm.injective (Subtype.ext (h.injOn
    ⟨(φ.symm x).2.1, (φ.symm x).2.2.2, (φ.symm x).2.2.1.symm ▸ hτ'⟩
    ⟨(φ.symm y).2.1, (φ.symm y).2.2.2, (φ.symm y).2.2.1.symm ▸ hτ'⟩
    (Prod.ext (A.chart.symm.injective e)
      ((φ.symm x).2.2.1.trans (φ.symm y).2.2.1.symm))))
  have himg : A.chart '' diagramSupport A.diagram = planeProj '' W.link.image := by
    rw [Placement.image_support A.draws, Knot.Link.carrier_ofPeriodOne]
  have hmemU : ∀ {x}, x ∈ U ↔ A.chart x ∈ Canon.roundDisc c r := fun {x} => by
    rw [← hdisc, A.chart.injective.mem_set_image]
  have hrange : range g = diagramSupport A.diagram ∩ U := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨hp, hpτ, hpd⟩ := (φ.symm x).2
      refine ⟨?_, hmemU.2 (by rw [Homeomorph.apply_symm_apply]; exact hpd)⟩
      rw [← A.chart.injective.mem_set_image, himg, Homeomorph.apply_symm_apply]
      refine ⟨(φ.symm x).1.1, hW.1.subset ?_, rfl⟩
      show ((φ.symm x).1.1, τ) ∈ T.carrier
      exact (Prod.ext rfl hpτ : (φ.symm x).1 = ((φ.symm x).1.1, τ)) ▸ hp
    · rintro ⟨hz, hzU⟩
      obtain ⟨q, hq, hqz⟩ := himg.subset (mem_image_of_mem A.chart hz)
      have hq' : ((q, τ) : Canon.SpaceTime) ∈
          {p ∈ T.carrier | p.2 = τ ∧ Canon.shadowPoint p ∈ Canon.roundDisc c r} :=
        ⟨hW.1.symm.subset hq, rfl, (hqz.symm ▸ hmemU.1 hzU : planeProj q ∈ _)⟩
      refine ⟨φ ⟨_, hq'⟩, A.chart.injective ?_⟩
      simp only [g, Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply]
      exact hqz
  have hpre : _root_.IsPreconnected (diagramSupport A.diagram ∩ U) :=
    hrange ▸ isPreconnected_range hgc
  have hnt : (diagramSupport A.diagram ∩ U).Nontrivial :=
    hrange ▸ ⟨g ⟨0, by simp⟩, mem_range_self _, g ⟨1, by simp⟩, mem_range_self _,
      fun e => zero_ne_one (congrArg Subtype.val (hgi e))⟩
  set S := Locality.insideSupport U A.diagram
  have hSsub : S ⊆ diagramSupport A.diagram ∩ U := iUnion₂_subset fun e he =>
    subset_inter (subset_iUnion (fun e => segment ℝ (A.diagram.tail e) (A.diagram.head e)) e)
      (hU.convex.segment_subset he.1 he.2)
  have hB : ((diagramSupport A.diagram ∩ U) \ S).Finite := by
    refine (Set.Finite.biUnion (Set.toFinite {e | ¬ InDisc A.diagram U e})
      (t := fun e => segment ℝ (A.diagram.tail e) (A.diagram.head e) ∩ U) fun e he =>
        Set.Subsingleton.finite ?_).subset ?_
    · rintro x ⟨hx, hxU⟩ y ⟨hy, hyU⟩
      by_contra hne
      obtain ⟨w, hw⟩ : (openSegment ℝ x y).Nonempty := ⟨(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y,
        1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
      exact notMem_interior_of_not_inDisc hfit he
        ((convex_segment _ _).segment_subset hx hy (openSegment_subset_segment ℝ x y hw))
        (hU.openSegment_subset hxU hyU hne hw)
    · rintro x ⟨⟨hx, hxU⟩, hxS⟩
      obtain ⟨e, he⟩ := mem_iUnion.1 hx
      exact mem_biUnion (x := e) (fun hin => hxS (mem_biUnion (x := e) hin he)) ⟨he, hxU⟩
  obtain ⟨x₀, hx₀⟩ : S.Nonempty := by
    by_contra hS
    rw [not_nonempty_iff_eq_empty] at hS
    rw [hS, sdiff_empty] at hB
    exact _root_.IsPreconnected.infinite_of_nontrivial hpre hnt hB
  have hSeq : S = diagramSupport A.diagram ∩ U := by
    refine hSsub.antisymm fun x hx => by_contra fun hxS => ?_
    have hclosed : IsClosed S := (Set.toFinite _).isClosed_biUnion fun e _ => by
      rw [← convexHull_pair]
      exact (Set.toFinite _).isClosed_convexHull (𝕜 := ℝ)
    obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 hpre S _ hclosed hB.isClosed
      (fun z hz => (Classical.em (z ∈ S)).imp_right fun h' => ⟨hz, h'⟩)
      ⟨x₀, hSsub hx₀, hx₀⟩ ⟨x, hx, hx, hxS⟩
    exact hy'.2 hy
  refine ⟨hSeq, hSeq ▸ hpre, ?_⟩
  -- the arc has its two ends on the rim
  obtain ⟨n, e, he⟩ := h.toIsWindow.exists_isRimList hτ' hW
  obtain ⟨F⟩ := Canon.Link.HoleFilling.nonempty (H := .disc c r) W.drawing.generic
    (fun _ _ he => (Canon.PictureHole.disc.inj he).2 ▸ h.radius_pos) he
  obtain ⟨-, -, hn⟩ := h.tangle_eq hτ hW F.isFilling
  set j : Fin n := ⟨0, by omega⟩
  obtain ⟨i, u, hu, -⟩ := he.1 j
  have hz : A.chart.symm (planeProj (e j).1) ∈ diagramSupport A.diagram ∩ U := by
    refine ⟨?_, hmemU.2 (by rw [Homeomorph.apply_symm_apply]; exact he.mem_roundDisc j)⟩
    rw [← A.chart.injective.mem_set_image, himg, Homeomorph.apply_symm_apply]
    exact ⟨(e j).1, hu ▸ mem_iUnion.2 ⟨i, u, rfl⟩, rfl⟩
  refine ⟨_, hSeq ▸ hz, fun hint => ?_⟩
  have := mem_image_of_mem A.chart hint
  rw [A.chart.image_interior, hdisc, Homeomorph.apply_symm_apply] at this
  exact he.notMem_openRoundDisc j
    (sub_neg.1 ((MorseFlat.mem_interior_iff_discFun h.radius_pos.ne').1 this))

/-- **Tangle maps of the arcs of flat windows are told by the root value.** -/
theorem hasFlatRigidity {N : ℕ} (hN : 0 < N) : HasFlatRigidity N := by
  intro L₀ L₁ G c r a b h U V hU hV A₀ A E o ρ m₀ m _ hdisc hdisc' hfit _ hrimE _ hag hin d
  obtain ⟨-, hS, x, hx, hxi⟩ :=
    insideSupport_flatWindow h (mem_insert _ _) hU hdisc hfit
  obtain ⟨hSeq', hS', -⟩ :=
    insideSupport_flatWindow h (mem_insert_of_mem _ rfl) hV hdisc' hag.2.2.2.2.2.2.1
  rw [Locality.insideSupport_congr hin] at hS hx
  have hA := numCrossings_eq_of_isFlatWindow h (right_mem_Icc.2 h.lt.le) hV hag.1.convex hdisc'
    hag.2.2.2.2.2.2.1
  have hE : E.numCrossings = m := by
    have := numCrossings_eq_of_isFlatWindow h (left_mem_Icc.2 h.lt.le) hU hag.1.convex hdisc hfit
    have := hin.2.1
    omega
  -- the two insides have a point of the rim in common
  have hx' : x ∈ Locality.insideSupport (Canon.roundDisc o ρ) A.diagram := by
    obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hx
    obtain ⟨g, hg, hgx⟩ : ∃ g, ¬ InDisc E (Canon.roundDisc o ρ) g ∧
        x ∈ segment ℝ (E.tail g) (E.head g) := by
      rw [← convexHull_pair] at hxe
      rcases mem_of_mem_convexHull_of_notMem_interior hag.1
        (insert_subset he.1 (singleton_subset_iff.2 he.2)) hxe hxi with rfl | hh
      · obtain ⟨g, hg, hg'⟩ := ((hrimE e he).1).resolve_left hxi
        exact ⟨g, hg, hg' ▸ right_mem_segment ℝ _ _⟩
      · rw [mem_singleton_iff] at hh
        subst hh
        obtain ⟨g, hg, hg'⟩ := ((hrimE e he).2).resolve_left hxi
        exact ⟨g, hg, hg' ▸ left_mem_segment ℝ _ _⟩
    obtain ⟨g', -, gt, gh⟩ := hag.exists_not_inDisc hg
    refine hSeq'.symm.subset ⟨mem_iUnion.2 ⟨g', ?_⟩, hag.1.convex.segment_subset he.1 he.2 hxe⟩
    rwa [← gt, ← gh]
  refine (Locality.isRigid_of_hasOnePigmentInside hE hA
    (Locality.hasOnePigmentInside_of_joined hN hE hA hrimE ?_)).isRigidAt
      (TangleMaps.sameInside_refl _ _ _) (TangleMaps.sameInside_refl _ _ _)
  intro β κ hconst hrim
  have hall : ∀ b' y, y ∈ Locality.insideSupport (Canon.roundDisc o ρ)
      (cond b' A.diagram E) → κ b' y = κ false x := fun b' y hy => by
    cases b'
    exacts [hconst false _ hS subset_rfl y hy x hx,
      (hconst true _ hS' subset_rfl y hy x hx').trans (hrim x hxi hx hx').symm]
  exact fun b₁ b₂ y z hy hz => (hall b₁ y hy).trans (hall b₂ z hz).symm

end FloerLinks.LocalMaps

end
