/-
The closed arcs of a picture that is put together from pictures.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Placing.PlacedArcs
import Canon.Lemmas.BarNatan.ArcPicture.Placing.Regions

/-!
# The sides of the closed arcs of the result

Pictures are placed into the holes of a picture.  The two regions at a closed arc of a picture are
those that one sees near any one of its points.  So the regions at a closed arc of the result are
seen in that picture which contains a part of the closed arc.

## Main results

* `BarNatan.ArcPicture.IsNumbering.sides_eq_of_eventually`: the sides of a closed arc are seen near
  any one of its points.
* `BarNatan.ArcPicture.IsPlacing.glue_sides`: the sides of the closed arcs of the result.
* `BarNatan.ArcPicture.IsPlacing.isGluing`: the record of the result.
-/

open Set Metric Filter Topology Jordan

noncomputable section

namespace BarNatan

namespace ArcPicture

section Near

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ} {P : ArcPicture ι ks k}
  {c : PlanarArcCode ι ks k} {L : Fin c.toArcDiagram.loops → Set ℂ} {R : Fin c.regions → Set ℂ}

/-- The sides of a closed arc are seen near any one of its points. -/
theorem IsNumbering.sides_eq_of_eventually (h : P.IsNumbering c L R)
    {l : Fin c.toArcDiagram.loops} {z : ℂ} (hz : z ∈ L l) {r r' : Fin c.regions}
    (hr : ∀ᶠ p in 𝓝 z, p ∈ L l ∪ R r ∪ R r') : c.sides l = s(r, r') := by
  obtain ⟨hA, hJ⟩ := h.closed_arcs.mapsTo (mem_univ l)
  obtain ⟨S, hS, S', hS', hin, hout, hc, hc', -⟩ := exists_regions_closed hA hJ
  obtain ⟨s, -, rfl⟩ := h.regions.surjOn hS
  obtain ⟨s', -, rfl⟩ := h.regions.surjOn hS'
  have key : ∀ t, z ∈ closure (R t) → t = r ∨ t = r' := fun t ht => by
    obtain ⟨p, hp, hp'⟩ := ((mem_closure_iff_frequently.1 ht).and_eventually hr).exists
    rcases hp' with (h1 | h1) | h1
    · exact absurd h1 (disjoint_left.1
        (disjoint_of_mem_regions (h.regions.mapsTo (mem_univ t)) hA) hp)
    · exact .inl (h.eq_of_mem hp h1)
    · exact .inr (h.eq_of_mem hp h1)
  have hne : s ≠ s' := fun e => by
    obtain ⟨p, hp⟩ := nonempty_of_mem_regions hS
    exact disjoint_left.1 (disjoint_inside_outside _) (hin hp) (hout (e ▸ hp))
  have hs : c.sides l = s(s, s') := (Sym2.mem_and_mem_iff hne).1
    ⟨(h.sides l s).2 ⟨z, hz, hc hz⟩, (h.sides l s').2 ⟨z, hz, hc' hz⟩⟩
  rcases key s (hc hz) with rfl | rfl <;> rcases key s' (hc' hz) with rfl | rfl
  exacts [absurd rfl hne, hs, hs.trans Sym2.eq_swap, absurd rfl hne]

/-- The sides of a closed arc are all there is near it. -/
theorem IsNumbering.exists_sides_eventually (h : P.IsNumbering c L R)
    (l : Fin c.toArcDiagram.loops) : ∃ r r', c.sides l = s(r, r') ∧
      ∃ z ∈ L l, ∀ᶠ p in 𝓝 z, p ∈ L l ∪ R r ∪ R r' := by
  obtain ⟨hA, hJ⟩ := h.closed_arcs.mapsTo (mem_univ l)
  obtain ⟨S, hS, S', hS', -, -, -, -, hn⟩ := exists_regions_closed hA hJ
  obtain ⟨s, -, rfl⟩ := h.regions.surjOn hS
  obtain ⟨s', -, rfl⟩ := h.regions.surjOn hS'
  obtain ⟨z, hz⟩ := hJ.nonempty
  have hz' : ∀ᶠ p in 𝓝 z, p ∈ L l ∪ R s ∪ R s' := by
    filter_upwards [hn z hz, P.isOpen_inner.mem_nhds (subset_inner_of_isJordanCurve hA hJ hz)]
      with p hp hp' using hp (P.inner_subset_surface hp')
  exact ⟨s, s', h.sides_eq_of_eventually hz hz', z, hz, hz'⟩

/-- A region begins at its marked point. -/
theorem IsNumbering.eventually_mem_region (h : P.IsNumbering c L R) (x : ArcEnd ι ks k) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), P.point (ArcDiagram.circle x)
      (P.angle x - HoledDisc.sense (ArcDiagram.circle x) * t) ∈ R (c.region x) := by
  have h1 (ε : ℝ) : Tendsto (fun t : ℝ => P.angle x - ε * t) (𝓝[>] 0) (𝓝 (P.angle x)) := by
    have h2 : Continuous fun t : ℝ => P.angle x - ε * t := by fun_prop
    simpa using (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rcases x with q | y
  · refine (tendsto_nhdsWithin_iff.2 ⟨h1 (-1), ?_⟩).eventually (h.region_outer q)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have : 0 < t := ht
    simpa using this
  · refine (tendsto_nhdsWithin_iff.2 ⟨h1 1, ?_⟩).eventually (h.region_hole y)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have : 0 < t := ht
    simpa using this

/-- The regions at the two ends of an arc are all there is near a point of the arc. -/
theorem IsNumbering.exists_arcAt_eventually (h : P.IsNumbering c L R) (x : ArcEnd ι ks k) :
    ∃ z ∈ P.arcAt x, ∀ᶠ p in 𝓝 z,
      p ∈ P.arcAt x ∪ R (c.region x) ∪ R (c.region (c.toArcDiagram.pair x)) := by
  have hA := isArc_arcAt h.pair x
  have hin : P.arcAt x \ {P.mark x, P.mark (c.toArcDiagram.pair x)} ⊆ P.inner := by
    rintro z ⟨hz, hz'⟩
    rcases mem_inner_or_exists_mark (arcAt_mem x) hz with h1 | ⟨y, rfl⟩
    · exact h1
    · rcases eq_or_of_mark_mem_arcAt h.pair hz with rfl | rfl
      · exact absurd (.inl rfl) hz'
      · exact absurd (.inr (by rw [c.toArcDiagram.pair_pair]; rfl)) hz'
  obtain ⟨S, hS, S', hS', hends, hn⟩ := exists_regions_arc (arcAt_mem x) hA hin
  obtain ⟨s, -, rfl⟩ := h.regions.surjOn hS
  obtain ⟨s', -, rfl⟩ := h.regions.surjOn hS'
  obtain ⟨t, h1, h2, h3⟩ := (hends.and ((h.eventually_mem_region x).and
    (h.eventually_mem_region (c.toArcDiagram.pair x)))).exists
  obtain rfl := h.eq_of_mem h1.1 h2
  obtain rfl := h.eq_of_mem h1.2.2.2 h3
  obtain ⟨z, hz, hzx, hzy⟩ := hA.exists_mem_ne
  refine ⟨z, hz, ?_⟩
  filter_upwards [hn z hz, P.isOpen_inner.mem_nhds (hin ⟨hz, not_or.2 ⟨hzx, hzy⟩⟩)] with p hp hp'
    using hp (P.inner_subset_surface hp')

end Near

variable {ι : Type} {ks : ι → ℕ} {k : ℕ} {κ : ι → Type} {ls : ∀ i, κ i → ℕ} {ι' : Type}
  {D : ArcPicture ι ks k} {E : ∀ i, ArcPicture (κ i) (ls i) (ks i)}
  {τ : (Σ i, κ i) ≃ ι'} {F : ArcPicture ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k}
  [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [Fintype ι']
  [DecidableEq ι'] {d : PlanarArcCode ι ks k} {e : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)}
  {f : PlanarArcCode ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k}
  {L : Fin d.toArcDiagram.loops → Set ℂ} {R : Fin d.regions → Set ℂ}
  {L' : ∀ i, Fin (e i).toArcDiagram.loops → Set ℂ} {R' : ∀ i, Fin (e i).regions → Set ℂ}
  {L₁ : Fin f.toArcDiagram.loops → Set ℂ} {R₁ : Fin f.regions → Set ℂ}

/-- A closed curve made up of arcs of several pictures runs through a seam. -/
theorem exists_onSubstLoop {G : ArcDiagram ι ks k} {K : ∀ i, ArcDiagram (κ i) (ls i) (ks i)}
    (hθ : ∀ i p, (E i).angle (Sum.inl p) = D.angle (Sum.inr ⟨i, p⟩))
    (hG : ∀ x, ∃ A ∈ D.arcs, IsArc A (D.mark x) (D.mark (G.pair x)))
    (hK : ∀ i x, ∃ A ∈ (E i).arcs, IsArc A ((E i).mark x) ((E i).mark ((K i).pair x)))
    {z : ArcDiagram.SubstEnd ι ks k κ ls} (hz : IsJordanCurve (seamCurve G K D E z)) :
    ∃ i p, PlanarArcCode.OnSubstLoop G K i p ∧
      seamCurve G K D E (Sum.inl (Sum.inr ⟨i, p⟩)) = seamCurve G K D E z := by
  have hno := (isJordanCurve_seamCurve_iff hθ hG hK).1 hz
  have key : ∀ i p, curveSetoid (ArcDiagram.substArc_involutive G K)
      ArcDiagram.substSeam_involutive z (Sum.inl (Sum.inr ⟨i, p⟩)) → ∃ i p,
        PlanarArcCode.OnSubstLoop G K i p ∧
          seamCurve G K D E (Sum.inl (Sum.inr ⟨i, p⟩)) = seamCurve G K D E z := fun i p h =>
    ⟨i, p, fun x hx => hno x (Setoid.trans' _ h hx), (seamCurve_eq h).symm⟩
  rcases z with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩
  · exact absurd rfl (hno _ (Setoid.refl' _ _))
  · exact key i p (Setoid.refl' _ _)
  · exact key i p (.inr (.refl _ _))
  · exact absurd rfl (hno _ (Setoid.refl' _ _))

section Loops

variable (h : D.IsPlacing E τ F) (hd : D.IsNumbering d L R)
  (he : ∀ i, (E i).IsNumbering (e i) (L' i) (R' i)) (hf : F.IsNumbering f L₁ R₁)
  {J : PlanarArcCode.SubstRegion d e → Fin f.regions}
include h hd he hf

/-- A closed arc of the picture is a closed arc of the result. -/
theorem IsPlacing.exists_loop (hJ : ∀ r, R r ⊆ R₁ (J (Sum.inl r)))
    (l : Fin d.toArcDiagram.loops) :
    ∃ l', L₁ l' = L l ∧ f.sides l' = (d.sides l).map fun a => J (Sum.inl a) := by
  have hl := hd.closed_arcs.mapsTo (mem_univ l)
  obtain ⟨l', -, hl'⟩ := hf.closed_arcs.surjOn
    ⟨h.arcs_eq hd.pair (fun i => (he i).pair) ▸ .inl (.inl hl), hl.2⟩
  obtain ⟨r, r', hr, z, hz, hn⟩ := hd.exists_sides_eventually l
  refine ⟨l', hl', hr ▸ hf.sides_eq_of_eventually (hl' ▸ hz) (hn.mono fun p hp => ?_)⟩
  rw [hl']
  exact union_subset_union (union_subset_union_right _ (hJ r)) (hJ r') hp

/-- A closed arc of a picture in a hole is a closed arc of the result. -/
theorem IsPlacing.exists_loop_hole
    (hJ' : ∀ i r, D.inHole i (E i).toHoledDisc '' R' i r ⊆ R₁ (J (Sum.inr ⟨i, r⟩))) (i : ι)
    (l : Fin (e i).toArcDiagram.loops) : ∃ l', L₁ l' = D.inHole i (E i).toHoledDisc '' L' i l ∧
      f.sides l' = ((e i).sides l).map fun b => J (Sum.inr ⟨i, b⟩) := by
  have hi := D.isHomeomorph_inHole i (E i).toHoledDisc
  have hl := (he i).closed_arcs.mapsTo (mem_univ l)
  obtain ⟨l', -, hl'⟩ := hf.closed_arcs.surjOn
    ⟨h.arcs_eq hd.pair (fun i => (he i).pair) ▸ .inl (.inr (mem_iUnion.2 ⟨i, _, hl, rfl⟩)),
      hl.2.image (hi.homeomorph _)⟩
  obtain ⟨r, r', hr, z, hz, hn⟩ := (he i).exists_sides_eventually l
  refine ⟨l', hl', hr ▸ hf.sides_eq_of_eventually (hl' ▸ mem_image_of_mem _ hz) ?_⟩
  filter_upwards [hi.isOpenMap.image_mem_nhds hn] with p hp
  rw [hl']
  obtain ⟨q, (hq | hq) | hq, rfl⟩ := hp
  exacts [.inl (.inl ⟨q, hq, rfl⟩), .inl (.inr (hJ' i r ⟨q, hq, rfl⟩)),
    .inr (hJ' i r' ⟨q, hq, rfl⟩)]

/-- A closed curve through a seam is a closed arc of the result. -/
theorem IsPlacing.exists_loop_seam (hJ : ∀ r, R r ⊆ R₁ (J (Sum.inl r))) {i : ι} {p : Fin (ks i)}
    (hp : PlanarArcCode.OnSubstLoop d.toArcDiagram (fun i => (e i).toArcDiagram) i p) :
    ∃ l', L₁ l' = seamCurve d.toArcDiagram (fun i => (e i).toArcDiagram) D E
        (Sum.inl (Sum.inr ⟨i, p⟩)) ∧ f.sides l' = s(J (Sum.inl (d.region (Sum.inr ⟨i, p⟩))),
          J (Sum.inl (d.region (d.toArcDiagram.pair (Sum.inr ⟨i, p⟩))))) := by
  obtain ⟨l', -, hl'⟩ := hf.closed_arcs.surjOn
    ⟨h.arcs_eq hd.pair (fun i => (he i).pair) ▸ .inr ⟨Sum.inl (Sum.inr ⟨i, p⟩), rfl⟩,
      isJordanCurve_seamCurve h.angle_eq hd.pair (fun i => (he i).pair) hp⟩
  obtain ⟨z, hz, hn⟩ := hd.exists_arcAt_eventually (Sum.inr ⟨i, p⟩)
  have hsub : D.arcAt (Sum.inr ⟨i, p⟩) ⊆ L₁ l' := by
    rw [hl']
    exact seamArc_subset_seamCurve (Sum.inl (Sum.inr ⟨i, p⟩))
  exact ⟨l', hl', hf.sides_eq_of_eventually (hsub hz) (hn.mono fun p hp =>
    union_subset_union (union_subset_union hsub (hJ _)) (hJ _) hp)⟩

/-- The closed arcs of the result: the closed arcs of all the pictures and the closed curves through
seams. -/
theorem IsPlacing.loop_cases (l' : Fin f.toArcDiagram.loops) : (∃ l, L₁ l' = L l) ∨
    (∃ i l, L₁ l' = D.inHole i (E i).toHoledDisc '' L' i l) ∨
      ∃ i p, PlanarArcCode.OnSubstLoop d.toArcDiagram (fun i => (e i).toArcDiagram) i p ∧
        L₁ l' = seamCurve d.toArcDiagram (fun i => (e i).toArcDiagram) D E
          (Sum.inl (Sum.inr ⟨i, p⟩)) := by
  obtain ⟨hl, hlJ⟩ := hf.closed_arcs.mapsTo (mem_univ l')
  rw [h.arcs_eq hd.pair fun i => (he i).pair] at hl
  rcases hl with (hl | hl) | ⟨z, hz⟩
  · obtain ⟨m, -, hm⟩ := hd.closed_arcs.surjOn hl
    exact .inl ⟨m, hm.symm⟩
  · obtain ⟨i, A, hA, hAl⟩ := mem_iUnion.1 hl
    obtain ⟨m, -, rfl⟩ := (he i).closed_arcs.surjOn hA
    exact .inr (.inl ⟨i, m, hAl.symm⟩)
  · obtain ⟨i, p, hp, hpz⟩ := exists_onSubstLoop h.angle_eq hd.pair (fun i => (he i).pair)
      (hz ▸ hlJ)
    exact .inr (.inr ⟨i, p, hp, (hpz.trans hz).symm⟩)

/-- **The sides of the closed arcs of the result.** -/
theorem IsPlacing.glue_sides (hJ : ∀ r, R r ⊆ R₁ (J (Sum.inl r)))
    (hJ' : ∀ i r, D.inHole i (E i).toHoledDisc '' R' i r ⊆ R₁ (J (Sum.inr ⟨i, r⟩)))
    (u : Sym2 (Fin f.regions)) : (∃ l, f.sides l = u) ↔
      (∃ l, (d.sides l).map (fun a => J (Sum.inl a)) = u) ∨
      (∃ i l, ((e i).sides l).map (fun b => J (Sum.inr ⟨i, b⟩)) = u) ∨
      ∃ i p, PlanarArcCode.OnSubstLoop d.toArcDiagram (fun i => (e i).toArcDiagram) i p ∧
        s(J (Sum.inl (d.region (Sum.inr ⟨i, p⟩))),
          J (Sum.inl (d.region (d.toArcDiagram.pair (Sum.inr ⟨i, p⟩))))) = u := by
  constructor
  · rintro ⟨l, rfl⟩
    have key {l'} (h' : L₁ l' = L₁ l) : f.sides l' = f.sides l :=
      congrArg _ (hf.closed_arcs.injOn (mem_univ _) (mem_univ _) h')
    rcases h.loop_cases hd he hf l with ⟨m, hm⟩ | ⟨i, m, hm⟩ | ⟨i, p, hp, hm⟩
    · obtain ⟨l', hl', hs⟩ := h.exists_loop hd he hf hJ m
      exact .inl ⟨m, hs.symm.trans (key (hl'.trans hm.symm))⟩
    · obtain ⟨l', hl', hs⟩ := h.exists_loop_hole hd he hf hJ' i m
      exact .inr (.inl ⟨i, m, hs.symm.trans (key (hl'.trans hm.symm))⟩)
    · obtain ⟨l', hl', hs⟩ := h.exists_loop_seam hd he hf hJ hp
      exact .inr (.inr ⟨i, p, hp, hs.symm.trans (key (hl'.trans hm.symm))⟩)
  · rintro (⟨l, rfl⟩ | ⟨i, l, rfl⟩ | ⟨i, p, hp, rfl⟩)
    exacts [(h.exists_loop hd he hf hJ l).imp fun _ h' => h'.2,
      (h.exists_loop_hole hd he hf hJ' i l).imp fun _ h' => h'.2,
      (h.exists_loop_seam hd he hf hJ hp).imp fun _ h' => h'.2]

/-- **The record of the result** is glued from the records of the pictures. -/
theorem IsPlacing.isGluing (hJ : ∀ r, R r ⊆ R₁ (J (Sum.inl r)))
    (hJ' : ∀ i r, D.inHole i (E i).toHoledDisc '' R' i r ⊆ R₁ (J (Sum.inr ⟨i, r⟩))) :
    PlanarArcCode.IsGluing d e τ f J := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h.glue_regions hd he hf hJ hJ'
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h.glue_sides hd he hf hJ hJ'⟩

end Loops

end ArcPicture

end BarNatan
