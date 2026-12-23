/-
Polylines at the rim points of a drawing join it to a drawing of the same link in a larger disc.
-/
import Canon.FoamCategories.Ball.Proofs.Transport.CollapseDrawn
import Canon.FoamCategories.Ball.Proofs.Transport.EnlargedArcs
import Canon.FoamCategories.Ball.Proofs.Transport.Polylines
import Canon.FoamCategories.Ball.Proofs.Transport.RimEnds
import Canon.Lemmas.FloerLinks.SameLink.Matching

/-!
# Polylines between two drawings

Two drawings of one link have concentric round discs that their charts take onto one.  Polylines
from the points where the first leaves the small disc to where the second has the same points of
the link join the two diagrams, and a homeomorphism that prolongs the passage between the charts
on the rim stretches the first diagram over them.

## Main results

* `FloerLinks.LocalMaps.exists_stretches`: the homeomorphism.
-/

open Set GlFoam FoamCat
open FloerLinks.Adapted
open FloerLinks.Enlarging (arcFrom Joins Stretches)
open FloerLinks.Transport (IsPolylines)
open FloerLinks.MorseFlat (discFun mem_roundDisc_iff_discFun mem_frontier_iff_discFun
  mem_interior_iff_discFun)

noncomputable section

namespace FloerLinks.LocalMaps

variable {L : Canon.Link} {o c : ℝ × ℝ} {ρ₀ ρ r : ℝ} {m₀ m n : ℕ} {ι : Type}
  {rad : ℕ → ℝ} {v : ι → ℕ → ℝ × ℝ} {fwd : ι → Bool} {A A' : Drawn L}

/-- The polylines start at the points where segments outside the small disc reach its rim, lead
outwards exactly where one starts, and end where the second drawing has these points. -/
structure RimLines (A A' : Drawn L) (o : ℝ × ℝ) (ρ₀ : ℝ) (n : ℕ) (v : ι → ℕ → ℝ × ℝ)
    (fwd : ι → Bool) : Prop where
  /-- The starts are the rim points. -/
  start_iff : ∀ x, (∃ i, v i 0 = x) ↔ x ∈ FoamCat.roundDisc o ρ₀ ∧
    ∃ e, ¬InDisc A.diagram (FoamCat.roundDisc o ρ₀) e ∧
      (x = A.diagram.tail e ∨ x = A.diagram.head e)
  /-- Where one leads outwards a segment outside starts. -/
  fwd_iff : ∀ i, fwd i = true ↔
    ∃ e, ¬InDisc A.diagram (FoamCat.roundDisc o ρ₀) e ∧ A.diagram.tail e = v i 0
  /-- Their ends. -/
  end_eq : ∀ i, v i n = A'.chart.symm (A.chart (v i 0))

variable (hcr : CrossesRim (Knot.Link.ofPeriodOne L (Equiv.refl _)) c r)
  (hfit : FitsDisc A.diagram (FoamCat.roundDisc o ρ₀) m₀)
  (himg : A.chart '' FoamCat.roundDisc o ρ₀ = FoamCat.roundDisc c r)
include hcr hfit himg

/-- At one point of the rim no segment outside starts where another stops. -/
theorem not_tail_head {e e' : Fin A.diagram.numEdges}
    (he : ¬InDisc A.diagram (FoamCat.roundDisc o ρ₀) e)
    (he' : ¬InDisc A.diagram (FoamCat.roundDisc o ρ₀) e')
    (hx : A.diagram.tail e ∈ FoamCat.roundDisc o ρ₀) :
    A.diagram.tail e ≠ A.diagram.head e' := fun h => by
  obtain ⟨g, hg, hgt⟩ := (exists_inDisc_at_rim A.draws hcr himg hfit he').2 (h ▸ hx)
  exact he (A.diagram.tail_injective (hgt.trans h.symm) ▸ hg)

variable (hρ₀ : 0 < ρ₀) (hlt : ρ₀ < ρ) (hfit' : FitsDisc A'.diagram (FoamCat.roundDisc o ρ) m)
  (himg' : A'.chart '' FoamCat.roundDisc o ρ = FoamCat.roundDisc c r)
  (hv : IsPolylines o ρ₀ ρ n rad v) (hl : RimLines A A' o ρ₀ n v fwd)
include hρ₀ hlt hfit' himg' hv hl

/-- The polylines join the two diagrams. -/
theorem joins_of_rimLines : Joins A.diagram A'.diagram (FoamCat.roundDisc o ρ₀)
    (FoamCat.roundDisc o ρ) m₀ m n v fwd := by
  have hρ : 0 < ρ := hρ₀.trans hlt
  have hsub : FoamCat.roundDisc o ρ₀ ⊆ interior (FoamCat.roundDisc o ρ) := fun x hx => by
    rw [mem_interior_iff_discFun hρ.ne']
    have h := mem_roundDisc_iff_discFun.1 hx
    have := pow_lt_pow_left₀ hlt hρ₀.le two_ne_zero
    simp only [discFun] at h ⊢
    linarith
  have hstart : ∀ i, v i 0 ∈ FoamCat.roundDisc o ρ₀ ∧ v i 0 ∉ interior (FoamCat.roundDisc o ρ₀) :=
    fun i => by
      obtain ⟨hx, e, he, hxe⟩ := (hl.start_iff _).1 ⟨i, rfl⟩
      refine ⟨hx, notMem_interior_of_not_inDisc hfit he ?_⟩
      rcases hxe with h | h <;> rw [h]
      exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  -- the passage between the charts takes the small disc onto the large one
  have hpass : A.chart.trans A'.chart.symm '' FoamCat.roundDisc o ρ₀ = FoamCat.roundDisc o ρ := by
    rw [show ⇑(A.chart.trans A'.chart.symm) = ⇑A'.chart.symm ∘ ⇑A.chart from rfl, image_comp,
      himg, ← himg', ← image_comp, A'.chart.symm_comp_self, image_id]
  have hback : ∀ x, A.chart x ∈ FoamCat.roundDisc c r → x ∈ FoamCat.roundDisc o ρ₀ := fun x hx =>
    A.chart.injective.mem_set_image.1 (himg.symm ▸ hx)
  have hmid : ∀ i k, 0 < k → k < n → v i k ∈
      interior (FoamCat.roundDisc o ρ) \ FoamCat.roundDisc o ρ₀ := fun i k h0 hkn => by
    have e := (mem_frontier_iff_discFun (hv.radius_pos hkn.le).ne').1 (hv.mem_circle i k hkn.le)
    have a := hv.sq_radius_lt h0 hkn.le
    have b := hv.sq_radius_lt hkn le_rfl
    rw [hv.radius_first] at a
    rw [hv.radius_last] at b
    refine ⟨(mem_interior_iff_discFun hρ.ne').2 ?_, fun hm => ?_⟩
    · simp only [discFun] at e ⊢
      linarith
    · rw [mem_roundDisc_iff_discFun] at hm
      simp only [discFun] at e hm
      linarith
  refine
    { convex₀ := strictConvex_roundDisc o ρ₀
      convex := strictConvex_roundDisc o ρ
      subset := hsub
      fit₀ := hfit
      fit := hfit'
      pos := by have := hv.two_le; omega
      start_mem := hstart
      end_mem := fun i => ?_
      middle_mem := hmid
      ne := fun i k hk => hv.ne_next hk
      open_subset := fun i k hk => hv.open_subset_annulus hk
      meet := fun i j k l hk hl x hx hx' => ?_
      inner_head := fun e he hx => ?_
      inner_tail := fun e he hx => ?_
      inner_start := fun i hi => ?_
      outer_tail := fun e he hx => ?_
      outer_head := fun e he hx => ?_
      outer_start := fun i hi => ?_
      outer_end := fun i hi => ?_
      outer_rim := fun e he x => mem_ends_of_not_inDisc A'.draws hcr himg' hfit' he }
  · rw [hl.end_eq, ← A.chart.trans_apply A'.chart.symm]
    refine ⟨hpass ▸ mem_image_of_mem _ (hstart i).1, fun h => (hstart i).2 ?_⟩
    rwa [← hpass, ← Homeomorph.image_interior,
      (A.chart.trans A'.chart.symm).injective.mem_set_image] at h
  · by_cases hij : (i, k) = (j, l)
    · exact ⟨congrArg Prod.fst hij, .inl (congrArg Prod.snd hij)⟩
    · obtain ⟨rfl, h⟩ := hv.meet hk hl hij hx hx'
      refine ⟨rfl, .inr (h.imp (fun h => ⟨h.1.symm, h.2⟩) fun h => ⟨h.1.symm, h.2⟩)⟩
  · obtain ⟨e', he', hee⟩ := (exists_not_inDisc_at_rim A.draws hcr himg he).1 hx
    obtain ⟨i, hi⟩ := (hl.start_iff _).2 ⟨he.2, e', he', .inl hee.symm⟩
    exact ⟨i, (hl.fwd_iff i).2 ⟨e', he', hee.trans hi.symm⟩, hi⟩
  · obtain ⟨e', he', hee⟩ := (exists_not_inDisc_at_rim A.draws hcr himg he).2 hx
    obtain ⟨i, hi⟩ := (hl.start_iff _).2 ⟨he.1, e', he', .inr hee.symm⟩
    refine ⟨i, Bool.eq_false_iff.2 fun hf => ?_, hi⟩
    obtain ⟨e'', he'', h⟩ := (hl.fwd_iff i).1 hf
    exact he'' (A.diagram.tail_injective (h.trans hi) ▸ he)
  · obtain ⟨hx, e, he, hxe⟩ := (hl.start_iff _).1 ⟨i, rfl⟩
    rcases hxe with h | h
    · exact absurd ((hl.fwd_iff i).2 ⟨e, he, h.symm⟩) (Bool.eq_false_iff.1 hi)
    · obtain ⟨g, hg, hgt⟩ := (exists_inDisc_at_rim A.draws hcr himg hfit he).2 (h ▸ hx)
      exact ⟨g, hg, hgt.trans h.symm⟩
  · obtain ⟨e', he', hee⟩ := exists_outerTail A'.draws hcr himg' hfit' A.draws himg hfit he hx
    have hin : A.diagram.tail e' ∈ FoamCat.roundDisc o ρ₀ :=
      hback _ (by rw [hee]; exact himg' ▸ mem_image_of_mem _ hx)
    obtain ⟨i, hi⟩ := (hl.start_iff _).2 ⟨hin, e', he', .inl rfl⟩
    refine ⟨i, (hl.fwd_iff i).2 ⟨e', he', hi.symm⟩, ?_⟩
    rw [hl.end_eq, hi, hee, A'.chart.symm_apply_apply]
  · obtain ⟨e', he', hee⟩ := exists_outerHead A'.draws hcr himg' hfit' A.draws himg hfit he hx
    have hin : A.diagram.head e' ∈ FoamCat.roundDisc o ρ₀ :=
      hback _ (by rw [hee]; exact himg' ▸ mem_image_of_mem _ hx)
    obtain ⟨i, hi⟩ := (hl.start_iff _).2 ⟨hin, e', he', .inr rfl⟩
    refine ⟨i, Bool.eq_false_iff.2 fun hf => ?_, ?_⟩
    · obtain ⟨e'', he'', h⟩ := (hl.fwd_iff i).1 hf
      exact not_tail_head hcr hfit himg he'' he' (h ▸ (hstart i).1) (h.trans hi)
    · rw [hl.end_eq, hi, hee, A'.chart.symm_apply_apply]
  · obtain ⟨e, he, het⟩ := (hl.fwd_iff i).1 hi
    obtain ⟨e', he', hee⟩ :=
      exists_outerTail A.draws hcr himg hfit A'.draws himg' hfit' he (het ▸ (hstart i).1)
    exact ⟨e', he', by rw [hl.end_eq, ← het, ← hee, A'.chart.symm_apply_apply]⟩
  · obtain ⟨hx, e, he, hxe⟩ := (hl.start_iff _).1 ⟨i, rfl⟩
    rcases hxe with h | h
    · exact absurd ((hl.fwd_iff i).2 ⟨e, he, h.symm⟩) (Bool.eq_false_iff.1 hi)
    · obtain ⟨e', he', hee⟩ :=
        exists_outerHead A.draws hcr himg hfit A'.draws himg' hfit' he (h ▸ hx)
      exact ⟨e', he', by rw [hl.end_eq, h, ← hee, A'.chart.symm_apply_apply]⟩

/-- **The diagram is stretched over the polylines** by a homeomorphism that prolongs the passage
between the charts on the rim. -/
theorem exists_stretches [Finite ι] :
    ∃ F : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), F '' FoamCat.roundDisc o ρ₀ = FoamCat.roundDisc o ρ ∧
      EqOn F (A.chart.trans A'.chart.symm) (frontier (FoamCat.roundDisc o ρ₀)) ∧
      Stretches A.diagram A'.diagram (FoamCat.roundDisc o ρ₀) (FoamCat.roundDisc o ρ) m₀ m n v
        fwd F := by
  have hj := joins_of_rimLines hcr hfit himg hρ₀ hlt hfit' himg' hv hl
  have hfr : ∀ {x}, x ∈ frontier (FoamCat.roundDisc o ρ₀) ↔
      x ∈ FoamCat.roundDisc o ρ₀ ∧ x ∉ interior (FoamCat.roundDisc o ρ₀) := by
    intro x
    rw [(isCompact_roundDisc o ρ₀).isClosed.frontier_eq]
    rfl
  have hpass : A.chart.trans A'.chart.symm '' FoamCat.roundDisc o ρ₀ = FoamCat.roundDisc o ρ := by
    rw [show ⇑(A.chart.trans A'.chart.symm) = ⇑A'.chart.symm ∘ ⇑A.chart from rfl, image_comp,
      himg, ← himg', ← image_comp, A'.chart.symm_comp_self, image_id]
  have hzero : ∀ i, (⋃ k ∈ Iio n, segment ℝ (v i k) (v i (k + 1))) = arcFrom v n i 0 := fun i => by
    refine Subset.antisymm (iUnion₂_subset fun k hk =>
      Enlarging.segment_subset_arcFrom (Nat.zero_le k) hk) (insert_subset_iff.2 ⟨?_, ?_⟩)
    · exact mem_biUnion (show n - 1 ∈ Iio n from Nat.sub_lt hj.pos one_pos)
        (by rw [Nat.sub_add_cancel hj.pos]; exact right_mem_segment ℝ _ _)
    · exact biUnion_subset_biUnion_left fun k hk => hk.2
  -- the arc at each rim point
  set Q : ℝ × ℝ → Set (ℝ × ℝ) := fun p => ⋃ i ∈ {i | v i 0 = p}, arcFrom v n i 0 with hQdef
  have hQ : ∀ i, Q (v i 0) = arcFrom v n i 0 := fun i => by
    refine Subset.antisymm (iUnion₂_subset fun j hj' => ?_)
      (fun x hx => mem_biUnion (x := i) rfl hx)
    rw [hj.eq_of_start hj']
  obtain ⟨F, -, hFU, hFφ, hend, hcross, himage⟩ := exists_collapse_drawn (ρ := ρ) A hρ₀ hlt hfit
    himg hcr (φ := A.chart.trans A'.chart.symm)
    (SameLink.exists_matchesCrossings A.draws A'.draws).1 hpass (P := Q)
    (X := range fun i => v i 0)
    (fun e he w hw hwf => by
      rcases hw with rfl | rfl
      · obtain ⟨i, -, hi⟩ := hj.inner_tail e he (hfr.1 hwf).2
        exact ⟨i, hi⟩
      · obtain ⟨i, -, hi⟩ := hj.inner_head e he (hfr.1 hwf).2
        exact ⟨i, hi⟩)
    (by
      rintro _ ⟨i, rfl⟩
      rw [hQ, ← hzero, show A.chart.trans A'.chart.symm (v i 0) = v i n from (hl.end_eq i).symm]
      exact hv.isArc i)
    (by
      rintro _ ⟨i, rfl⟩
      rw [hQ, ← hzero, show A.chart.trans A'.chart.symm (v i 0) = v i n from (hl.end_eq i).symm]
      exact hv.arc_subset i)
    (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
      rw [hQ, hQ, ← hzero, ← hzero]
      exact hv.disjoint_arc fun h => hne (congrArg (fun i => v i 0) h))
  refine ⟨F, hFU, hFφ,
    { toJoins := hj
      inner_end := fun i hi => ?_
      end_fixed := fun e he x hx hxi => hend e he x hx fun h => (hfr.1 h).2 hxi
      cross_fixed := hcross
      start_map := fun i => (hFφ (hfr.2 (hj.start_mem i))).trans (hl.end_eq i).symm
      image_eq := fun e he => (himage e he).trans (congrArg _ (Set.ext fun x => ?_)) }⟩
  · obtain ⟨e, he, het⟩ := (hl.fwd_iff i).1 hi
    obtain ⟨g, hg, hgh⟩ :=
      (exists_inDisc_at_rim A.draws hcr himg hfit he).1 (het ▸ (hj.start_mem i).1)
    exact ⟨g, hg, hgh.trans het⟩
  · simp only [mem_iUnion₂, mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq,
      exists_prop, hQdef]
    constructor
    · rintro ⟨p, ⟨hp, -⟩, i, rfl, hx⟩
      exact ⟨i, hp, hx⟩
    · rintro ⟨i, hi, hx⟩
      exact ⟨v i 0, ⟨hi, hfr.2 (hj.start_mem i)⟩, i, rfl, hx⟩

end FloerLinks.LocalMaps

end
