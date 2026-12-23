/-
The points of a link with a tangle in the slab of a chart, and what determines it up to isotopy.
-/
import Canon.Bridge.Proofs.Clasper.PureBraid.BoxTangle
import Canon.Bridge.Proofs.Clasper.PureBraid.SlabReading
import Canon.Other.Proofs.Lemmas.FiniteType.Goussarov.PkPrimeTransitivity
import Canon.Other.Proofs.Lemmas.Manifold.Link.Move

/-!
# Links read through a slab chart

A link with a tangle in the slab of a chart consists of the link outside the slab and the image
of the tangle.  A link with the same points which runs like the first one outside the box of the
segments is isotopic to it, as every component has points there.

## Main results

* `Canon.IsSlabChart.linkOf_image_eq`
* `Canon.IsSlabChart.isIsotopic_linkOf_of_image_eq`
* `Canon.ProperLink.ReplacesBraid.exists_isSlabChart`: a replacement of a word is the reading of
  its tangle in a slab chart.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon.IsSlabChart

open BraidWord (strand geometricBraid box componentSet)

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- The closed slab. -/
private abbrev slab : Set V := {p | p 2 ∈ Icc (0 : ℝ) 1}

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ V H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {c a n : ℕ}
  {o : ManifoldOrientation J M} {e : V → M} {L : ProperLink J M c a}

/-- A point of the link off the box of the segments is off the slab. -/
theorem notMem_slab (h : IsSlabChart o n e L) {x : M} (hx : x ∈ L.image) (hb : x ∉ e '' box n) :
    x ∉ e '' slab := fun hs =>
  hb (image_mono (BraidWord.geometricBraid_subset_box _) (h.inter_slab.subset ⟨hx, hs⟩))

/-- The link with a tangle in it consists of the link outside the slab and the tangle. -/
theorem linkOf_image_eq (h : IsSlabChart o n e L) (X : SlabTangle n 0) :
    (h.linkOf X).image = L.image \ e '' slab ∪ e '' X.image := by
  refine Subset.antisymm (fun y hy => ?_) ?_
  · by_cases hb : y ∈ e '' slab
    · exact .inr ((h.linkOf_inter_slab X).subset ⟨hy, hb⟩)
    rw [h.linkOf_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rcases h.inside_or_outside hx with ⟨p, z, hz, rfl⟩ | hout
    · rw [h.place_strand X p hz] at hb
      exact absurd (mem_image_of_mem e (X.toFun_mem_slab p hz)) hb
    · rw [place_of_notMem X hout]
      exact .inl ⟨hx, hout⟩
  · rintro y (⟨hy, hout⟩ | hy)
    · rw [h.linkOf_image]
      exact ⟨y, hy, place_of_notMem X hout⟩
    · exact ((h.linkOf_inter_slab X).symm.subset hy).1

/-- The straight tangle gives back the link. -/
theorem isIsotopic_linkOf_thinTangle_nil (h : IsSlabChart o n e L) :
    (h.linkOf (BraidWord.thinTangle [] (by simp [BraidGroup.ofWord]))).IsIsotopic L := by
  have key : ∀ x, place e (BraidWord.thinTangle ([] : BraidWord n) (by simp [BraidGroup.ofWord]))
      x = x := fun x => by
    unfold place BraidWord.relink
    split
    · next hx =>
      rw [show (BraidWord.thinTangle ([] : BraidWord n) _).toFun hx.choose hx.choose_spec.choose =
        strand ([] : BraidWord n) hx.choose hx.choose_spec.choose from
          BraidWord.thinStrand_nil 1 _ _]
      exact hx.choose_spec.choose_spec.2
    · rfl
  exact ProperLink.isIsotopic_of_eqOn (fun i t => key _) fun i t _ => key _

/-- **A link with the points of the link with a tangle in it, which runs like the link outside
the box of the segments, is isotopic to it.** -/
theorem isIsotopic_linkOf_of_image_eq (h : IsSlabChart o n e L) {Y : SlabTangle n 0}
    {L' : ProperLink J M c a} (himg : L'.image = (h.linkOf Y).image)
    (hc : ∀ i t, L.circle i t ∉ e '' box n → L'.circle i t = L.circle i t)
    (ha : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, L.arc i t ∉ e '' box n → L'.arc i t = L.arc i t) :
    L'.IsIsotopic (h.linkOf Y) := by
  have hs := h.seesBraidIn
  have hYc : ∀ i t, L.circle i t ∉ e '' box n → (h.linkOf Y).circle i t = L.circle i t :=
    fun i t ht => place_of_notMem Y (h.notMem_slab (BraidWord.circle_mem_image L i t) ht)
  -- every circle has a point off the box
  have hcirc : ∀ i, ∃ s, L.circle i s ∉ e '' box n := fun i => by
    rcases hs.inside_or_outside (BraidWord.circle_mem_image L i 0) with ⟨p, z, hz, h0⟩ | h0
    · have hseg : IsPreconnected (e '' (strand ([] : BraidWord n) p '' Icc 0 1)) :=
        (isPreconnected_Icc.image _ (BraidWord.contDiff_strand _ p).continuous.continuousOn).image
          _ hs.contMDiff.continuous.continuousOn
      have h1 : e (strand ([] : BraidWord n) p 1) ∈ componentSet L (Sum.inl i) :=
        BraidWord.subset_componentSet hseg
          (fun x ⟨_, ⟨u, hu, rfl⟩, hx⟩ =>
            (hs.inter_box.symm.subset ⟨_, mem_iUnion.2 ⟨p, u, hu, rfl⟩, hx⟩).1)
          ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          (show e (strand ([] : BraidWord n) p z) ∈ componentSet L (Sum.inl i) from
            h0 ▸ mem_range_self 0)
          ⟨_, ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩, rfl⟩
      obtain ⟨_, ⟨s, rfl⟩, hs'⟩ := closure_nonempty_iff.1 ⟨_, hs.top_mem_closure h1⟩
      exact ⟨s, hs'⟩
    · exact ⟨0, h0⟩
  have hends : ∀ i, ∀ t ∈ ({0, 1} : Set ℝ),
      L'.arc i t = L.arc i t ∧ (h.linkOf Y).arc i t = L.arc i t := fun i t ht => by
    have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    have hb : J.IsBoundaryPoint (L.arc i t) :=
      (L.isProperLinkFamily.arc_boundary i t htI).2 ht
    refine ⟨ha i t htI fun ⟨y, _, hy⟩ => ?_, h.place_of_isBoundaryPoint Y hb⟩
    exact (J.isBoundaryPoint_iff_not_isInteriorPoint _).1 hb (hy ▸ hs.isInteriorPoint y)
  have hcomp : ∀ k, componentSet L' k = componentSet (h.linkOf Y) k := by
    have hconn : ∀ (A : ProperLink J M c a) k, IsPreconnected (componentSet A k) := fun A k => by
      rcases k with i | i
      · exact isPreconnected_range (A.isProperLinkFamily.circle_smooth i).continuous
      · exact isPreconnected_Icc.image _ (A.isProperLinkFamily.arc_smooth i).continuousOn
    intro k
    obtain ⟨x, hx, hx'⟩ : ∃ x, x ∈ componentSet L' k ∧ x ∈ componentSet (h.linkOf Y) k := by
      rcases k with i | i
      · obtain ⟨s, hs'⟩ := hcirc i
        exact ⟨L.circle i s, ⟨s, hc i s hs'⟩, ⟨s, hYc i s hs'⟩⟩
      · exact ⟨L.arc i 0, ⟨0, by simp, (hends i 0 (by simp)).1⟩,
          ⟨0, by simp, (hends i 0 (by simp)).2⟩⟩
    exact Subset.antisymm
      (BraidWord.subset_componentSet (hconn L' k)
        (himg ▸ BraidWord.componentSet_subset_image k) hx hx')
      (BraidWord.subset_componentSet (hconn _ k)
        (himg.symm ▸ BraidWord.componentSet_subset_image k) hx' hx)
  refine ProperLink.isIsotopic_of_range_eq (fun i => ⟨hcomp (Sum.inl i), ?_⟩) fun i =>
    ⟨hcomp (Sum.inr i), (hends i 0 (by simp)).1.trans (hends i 0 (by simp)).2.symm,
      (hends i 1 (by simp)).1.trans (hends i 1 (by simp)).2.symm⟩
  obtain ⟨s, hs'⟩ := hcirc i
  refine ⟨s, s, (hc i s hs').trans (hYc i s hs').symm, ?_⟩
  have hev : L'.circle i =ᶠ[𝓝 s] (h.linkOf Y).circle i :=
    ((L.isProperLinkFamily.circle_smooth i).continuous.continuousAt.eventually_mem
      (hs.isClosed_image_box.isOpen_compl.mem_nhds hs')).mono fun u hu =>
        (hc i u hu).trans (hYc i u hu).symm
  rw [show (curveVelocity J (L'.circle i) s : (EuclideanSpace ℝ (Fin 3))) = curveVelocity J
      ((h.linkOf Y).circle i) s by
    simp only [curveVelocity, hev.mfderiv_eq]; rfl]
  exact SameRay.refl _

end Canon.IsSlabChart

namespace Canon

open BraidWord (strand geometricBraid thinStrand thinTangle)

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {c a m : ℕ}
  {o : ManifoldOrientation J M} {g g' : ProperLink J M c a}

/-- A link that has the braid of a pure word in a ball, where the second has straight strands, is
isotopic to the second with the tangle of the word in the slab of a chart. -/
theorem ProperLink.ReplacesBraid.exists_isSlabChart {w : BraidWord m}
    (hw : BraidGroup.toPerm (BraidGroup.ofWord w) = 1) (hr : g.ReplacesBraid o w g') :
    ∃ (e : (EuclideanSpace ℝ (Fin 3)) → M) (hch : IsSlabChart o m e g'), g.IsIsotopic
        (hch.linkOf (thinTangle w hw)) := by
  obtain ⟨e₀, hpos, h₀, hrel⟩ := BraidWord.exists_straight_box hw hr
  obtain ⟨s, hs, hsbox, hsfix⟩ := BraidWord.exists_boxSqueeze m
  have hfix : ∀ (v : BraidWord m) u p z, s (thinStrand v u p z) = thinStrand v u p z :=
    fun v u p z => by
      obtain ⟨⟨h1, h2⟩, h3⟩ := BraidWord.thinStrand_mem v u p z
      exact hsfix _ ⟨by linarith, by linarith⟩ h3
  have hseg : ∀ (p : Fin m) z,
      s (strand ([] : BraidWord m) p z) = strand ([] : BraidWord m) p z := fun p z => by
    simpa only [BraidWord.thinStrand_zero] using hfix [] 0 p z
  set e : (EuclideanSpace ℝ (Fin 3)) → M := e₀ ∘ s with he
  have hgeo : e '' geometricBraid ([] : BraidWord m) =
      e₀ '' geometricBraid ([] : BraidWord m) := by
    refine image_congr fun x hx => ?_
    obtain ⟨p, z, -, rfl⟩ := mem_iUnion.1 hx
    exact congrArg e₀ (hseg p z)
  have hslab : e '' geometricBraid ([] : BraidWord m) ⊆ e ''
      {p : (EuclideanSpace ℝ (Fin 3)) | p 2 ∈ Icc (0 : ℝ) 1} :=
    image_mono fun y hy => (BraidWord.geometricBraid_subset_box _ hy).2.2
  have hch : IsSlabChart o m e g' := by
    refine ⟨Skein.isPositiveEmbedding_of_isOrientationPreserving (hpos.2.1.comp hs.2.1)
      (hpos.1.injective.comp hs.1.injective)
      (hpos.isOrientationPreserving.comp hs.isOrientationPreserving
        (hpos.2.1.mdifferentiable (by simp)) (hs.2.1.mdifferentiable (by simp))),
      Subset.antisymm (fun x hx => ?_) fun x hx => ⟨?_, hslab hx⟩⟩
    · obtain ⟨hx, y, hy, rfl⟩ := hx
      exact hgeo.symm.subset (h₀.inter_box.subset ⟨hx, s y, hsbox y hy, rfl⟩)
    · exact (h₀.inter_box.symm.subset (hgeo.subset hx)).1
  refine ⟨e, hch, ?_⟩
  -- the strands are pressed by graphs that never meet
  set σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hP := fun u (_ : u ∈ Icc (0 : ℝ) 1) => BraidWord.isStrands_thinStrand w hw (hσ u)
  have hsm : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => thinStrand w (σ x.1) p x.2 := fun p =>
    ContDiff.comp (g := fun x : ℝ × ℝ => thinStrand w x.1 p x.2)
      (f := fun x : ℝ × ℝ => (σ x.1, x.2)) (BraidWord.contDiff_thinStrand w p)
      ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hfam := h₀.isIsotopic_relinkLink (P := fun u => thinStrand w (σ u)) hsm hP
    fun u p z hz => BraidWord.thinStrand_eq_nil w hw p (BraidWord.thinHeight_notMem (hσ u) hz)
  have hzero : thinStrand w (σ 0) = strand w := by
    funext p z
    simp only [σ, Real.smoothTransition.zero, BraidWord.thinStrand_zero]
  have hS : BraidWord.IsStrands (strand w) := hzero ▸ hP 0 (by simp)
  have hstart : (h₀.relinkLink (hP 0 (by simp))).IsIsotopic g :=
    .trans _ (h₀.relinkLink hS) _ (ProperLink.isIsotopic_of_eqOn
      (fun i t => congrArg (fun Q => BraidWord.relink e₀ (strand []) Q (g'.circle i t)) hzero)
      fun i t _ => congrArg (fun Q => BraidWord.relink e₀ (strand []) Q (g'.arc i t)) hzero)
      (hrel hS)
  have hpt : ∀ x ∈ g'.image, BraidWord.relink e₀ (strand ([] : BraidWord m))
      (thinStrand w (σ 1)) x = IsSlabChart.place e (thinTangle w hw) x := fun x hx => by
    rcases hch.inside_or_outside hx with ⟨p, z, hz, rfl⟩ | hout
    · rw [hch.place_strand _ p hz, he, comp_apply, hseg, h₀.relink_strand _ p hz, comp_apply,
        show σ 1 = 1 from Real.smoothTransition.one]
      exact congrArg e₀ (hfix w 1 p z).symm
    · rw [IsSlabChart.place_of_notMem _ hout, BraidWord.SeesBraidIn.relink_of_notMem]
      exact fun hb => hout (hslab (hgeo.symm.subset (h₀.inter_box.subset ⟨hx, hb⟩)))
  exact .trans _ _ _ (.symm _ _ hstart) (.trans _ _ _ hfam (ProperLink.isIsotopic_of_eqOn
    (fun i t => hpt _ (BraidWord.circle_mem_image g' i t))
    fun i t ht => hpt _ (BraidWord.arc_mem_image g' i ht)))

end Canon
