/-
Discs whose rims cancel in pairs separate points.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscSuperset
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Parity of three discs

Let three closed discs be given in a surface without compact components, with rims that lie,
off finitely many small closed sets, in pairs along the same arcs.  The parity of the number of
open discs through a point is then locally constant there, so it vanishes, and if the third disc
holds one of two points and not the other, so does one of the first two.

## Main results

* `Sutured.Slides.exists_mem_iff_of_rim`: a disc lies on one side of its rim.
* `Sutured.Slides.exists_disc_separating`: the parity statement.
-/

open Set Filter Topology Function Metric Canon

noncomputable section

namespace Sutured.Slides

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

/-- Near a point where the rim of a disc is a straight line, the open disc is one of the halves. -/
theorem exists_mem_iff_of_rim (hY : HasPlaneCharts Y) {g : ℂ → Y} (hg : IsDiscMap g)
    {h : ℝ × ℝ → Y} (hh : IsOpenEmbedding h)
    (hr : range h ∩ g '' sphere 0 1 = h '' {q | q.2 = 0}) :
    ∃ b : Bool, ∀ q : ℝ × ℝ, h q ∈ g '' ball 0 1 ↔ 0 < bif b then q.2 else -q.2 := by
  set O := g '' ball 0 1
  have hO : IsOpen O := hg.isOpen_image_ball hY
  have hD : IsClosed (g '' closedBall 0 1) := hg.isCompact_image.isClosed
  have hrim : g '' sphere 0 1 = g '' closedBall 0 1 \ O := by
    rw [← hg.injOn.image_sdiff_subset ball_subset_closedBall, closedBall_sdiff_ball]
  have hline : ∀ q, h q ∈ g '' sphere 0 1 ↔ q.2 = 0 := fun q => by
    refine ⟨fun hq => ?_, fun hq => (hr.symm.subset ⟨q, hq, rfl⟩).2⟩
    obtain ⟨q', hq', he⟩ := hr.subset ⟨mem_range_self q, hq⟩
    exact hh.injective he ▸ hq'
  have hhalf : ∀ b : Bool, (∀ q : ℝ × ℝ, (0 < bif b then q.2 else -q.2) → h q ∈ O) ∨
      ∀ q : ℝ × ℝ, (0 < bif b then q.2 else -q.2) → h q ∉ g '' closedBall 0 1 := by
    intro b
    set S : Set (ℝ × ℝ) := {q | 0 < bif b then q.2 else -q.2}
    have hS : IsPreconnected S := by
      refine Convex.isPreconnected ?_
      cases b
      · simpa [S] using convex_halfSpace_lt (f := fun q : ℝ × ℝ => q.2) ⟨by simp, by simp⟩ 0
      · simpa [S] using convex_halfSpace_gt (f := fun q : ℝ × ℝ => q.2) ⟨by simp, by simp⟩ 0
    have hsub : h '' S ⊆ O ∪ (g '' closedBall 0 1)ᶜ := by
      rintro _ ⟨q, hq, rfl⟩
      by_contra hn
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hn
      have hm : h q ∈ g '' sphere 0 1 := by
        rw [hrim]
        exact ⟨hn.2, hn.1⟩
      have h0 := (hline q).1 hm
      cases b <;> simp [S, h0] at hq
    have hdis : (h '' S) ∩ (O ∩ (g '' closedBall 0 1)ᶜ) = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy => hy.2.2 (image_mono ball_subset_closedBall hy.2.1)
    rcases isPreconnected_iff_subset_of_disjoint.1 (hS.image h hh.continuous.continuousOn) _ _ hO
      hD.isOpen_compl hsub hdis with h' | h'
    · exact Or.inl fun q hq => h' ⟨q, hq, rfl⟩
    · exact Or.inr fun q hq => h' ⟨q, hq, rfl⟩
  have h0 : h (0, 0) ∈ g '' sphere 0 1 := (hline _).2 rfl
  obtain ⟨z, hz, hze⟩ := h0
  rw [mem_sphere_zero_iff_norm] at hz
  have hnin : h (0, 0) ∉ interior (g '' closedBall 0 1) := hze ▸ hg.notMem_interior hY hz
  have hsplit : ∀ q : ℝ × ℝ, q.2 ≠ 0 → ∃ b : Bool, 0 < bif b then q.2 else -q.2 := fun q hq =>
    (lt_or_gt_of_ne hq).elim (fun h => ⟨false, by simpa using h⟩) fun h => ⟨true, by simpa using h⟩
  -- not both halves inside
  have hnot : ¬∀ (b : Bool) (q : ℝ × ℝ), (0 < bif b then q.2 else -q.2) → h q ∈ O := by
    intro hall
    refine hnin (interior_maximal ?_ hh.isOpen_range (mem_range_self _))
    rintro _ ⟨q, rfl⟩
    by_cases hq : q.2 = 0
    · exact image_mono sphere_subset_closedBall ((hline q).2 hq)
    · obtain ⟨b, hb⟩ := hsplit q hq
      exact image_mono ball_subset_closedBall (hall b q hb)
  -- not both outside
  have hsome : ∃ q, h q ∈ O := by
    have hcl : h (0, 0) ∈ closure O := by
      rw [← hze]
      refine ContinuousWithinAt.mem_closure_image
        ((hg.continuousOn z (mem_closedBall_zero_iff.2 hz.le)).mono ball_subset_closedBall) ?_
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact mem_closedBall_zero_iff.2 hz.le
    obtain ⟨_, ⟨q, rfl⟩, hy⟩ := mem_closure_iff.1 hcl _ hh.isOpen_range (mem_range_self _)
    exact ⟨q, hy⟩
  obtain ⟨q₁, hq₁⟩ := hsome
  obtain ⟨b, hb⟩ := hsplit q₁ fun hq => by
    have hm := (hline q₁).2 hq
    rw [hrim] at hm
    exact hm.2 hq₁
  have hin : ∀ q : ℝ × ℝ, (0 < bif b then q.2 else -q.2) → h q ∈ O :=
    (hhalf b).resolve_right fun ho => ho q₁ hb (image_mono ball_subset_closedBall hq₁)
  have hout : ∀ q : ℝ × ℝ, (0 < bif !b then q.2 else -q.2) → h q ∉ g '' closedBall 0 1 :=
    (hhalf !b).resolve_left fun hi => hnot fun b' => by
      rcases eq_or_ne b' b with rfl | hne
      · exact hin
      · obtain rfl : b' = !b := Bool.eq_not_of_ne hne
        exact hi
  refine ⟨b, fun q => ⟨fun hq => ?_, hin q⟩⟩
  by_contra hn
  rcases eq_or_ne q.2 0 with h0 | h0
  · have hm := (hline q).2 h0
    rw [hrim] at hm
    exact hm.2 hq
  · refine hout q ?_ (image_mono ball_subset_closedBall hq)
    cases b <;> simp only [Bool.not_false, Bool.not_true, cond_true, cond_false] at hn ⊢ <;>
      rcases lt_or_gt_of_ne h0 with h | h <;> linarith

/-- **Parity.** Three discs with rims cancelling in pairs off small closed sets `B j`, each inside
an open set `U j` with connected rest: if the third open disc holds `p` and not `q`, one of the
other two holds exactly one of them. -/
theorem exists_disc_separating (hY : HasPlaneCharts Y) {g : Fin 3 → ℂ → Y}
    (hg : ∀ l, IsDiscMap (g l)) {κ : Type*} [Finite κ] {U B : κ → Set Y}
    (hU : ∀ j, IsOpen (U j)) (hUc : ∀ j, IsCompact (closure (U j)))
    (hB : ∀ j, IsClosed (B j)) (hBU : ∀ j, B j ⊆ U j)
    (hdis : Pairwise fun j k => Disjoint (U j) (U k))
    (hann : ∀ j, IsPreconnected (U j \ B j))
    (hlocal : ∀ y, (∀ j, y ∉ B j) → (∃ l, y ∈ g l '' sphere 0 1) →
      ∃ h : ℝ × ℝ → Y, IsOpenEmbedding h ∧ h (0, 0) = y ∧ ∃ l,
        Disjoint (range h) (g l '' sphere 0 1) ∧
          ∀ l', l' ≠ l → range h ∩ g l' '' sphere 0 1 = h '' {q | q.2 = 0})
    (hnc : ∀ y : Y, ¬IsCompact (connectedComponent y)) {p q : Y}
    (hp : ∀ j, p ∉ U j) (hq : ∀ j, q ∉ U j) (hpr : ∀ l, p ∉ g l '' sphere 0 1)
    (hqr : ∀ l, q ∉ g l '' sphere 0 1)
    (hp2 : p ∈ g 2 '' ball 0 1) (hq2 : q ∉ g 2 '' ball 0 1) :
    ∃ l : Fin 3, l ≠ 2 ∧
      ((p ∈ g l '' ball 0 1 ∧ q ∉ g l '' ball 0 1) ∨
        (q ∈ g l '' ball 0 1 ∧ p ∉ g l '' ball 0 1)) := by
  classical
  set R := ⋃ l, g l '' sphere 0 1
  let cnt : Y → ZMod 2 := fun y => ∑ l, if y ∈ g l '' ball 0 1 then 1 else 0
  have hRc : IsClosed R := isClosed_iUnion_of_finite fun l =>
    ((isCompact_sphere 0 1).image_of_continuousOn
      ((hg l).continuousOn.mono sphere_subset_closedBall)).isClosed
  have hBc : IsClosed (⋃ j, B j) := isClosed_iUnion_of_finite hB
  have hbase : ∀ y ∉ R, ∀ᶠ z in 𝓝 y, z ∉ R ∧ cnt z = cnt y := by
    intro y hy
    have hall : ∀ l, ∀ᶠ z in 𝓝 y, (z ∈ g l '' ball 0 1 ↔ y ∈ g l '' ball 0 1) := fun l => by
      by_cases hyl : y ∈ g l '' ball 0 1
      · filter_upwards [((hg l).isOpen_image_ball hY).mem_nhds hyl] with z hz
        simp [hz, hyl]
      · have hyD : y ∉ g l '' closedBall 0 1 := by
          rintro ⟨w, hw, rfl⟩
          rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h | h
          · exact hyl ⟨w, mem_ball_zero_iff.2 h, rfl⟩
          · exact hy (mem_iUnion.2 ⟨l, w, mem_sphere_zero_iff_norm.2 h, rfl⟩)
        filter_upwards [(hg l).isCompact_image.isClosed.isOpen_compl.mem_nhds hyD] with z hz
        exact iff_of_false (fun h => hz (image_mono ball_subset_closedBall h)) hyl
    filter_upwards [hRc.isOpen_compl.mem_nhds hy, eventually_all.2 hall] with z hz hzl
    exact ⟨hz, by simp only [cnt, hzl]⟩
  -- near every point off the small sets the parity off the rims is one value, attained
  have hval : ∀ y, (∀ j, y ∉ B j) → ∃ c, (∀ᶠ z in 𝓝 y, z ∉ R → cnt z = c) ∧
      ∃ᶠ z in 𝓝 y, z ∉ R := by
    intro y hyB
    by_cases hy : y ∈ R
    · obtain ⟨h, hh, rfl, l, hl, hl'⟩ := hlocal y hyB (mem_iUnion.1 hy)
      have hline : ∀ q, h q ∉ R → q.2 ≠ 0 := fun q hq h0 => by
        obtain ⟨l', hne⟩ := exists_ne l
        exact hq (mem_iUnion.2 ⟨l', ((hl' l' hne).symm.subset ⟨q, h0, rfl⟩).2⟩)
      choose! s hs using fun l' (hne : l' ≠ l) =>
        exists_mem_iff_of_rim hY (hg l') hh (hl' l' hne)
      have hconst : ∀ q, q.2 ≠ 0 → (h q ∈ g l '' ball 0 1 ↔ h (0, 0) ∈ g l '' ball 0 1) := by
        intro q _
        have hsub : range h ⊆ g l '' ball 0 1 ∪ (g l '' closedBall 0 1)ᶜ := by
          intro x hx
          by_contra hn
          simp only [mem_union, mem_compl_iff, not_or, not_not] at hn
          obtain ⟨w, hw, rfl⟩ := hn.2
          rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h' | h'
          · exact hn.1 ⟨w, mem_ball_zero_iff.2 h', rfl⟩
          · exact disjoint_left.1 hl hx ⟨w, mem_sphere_zero_iff_norm.2 h', rfl⟩
        rcases isPreconnected_iff_subset_of_disjoint.1 (isPreconnected_range hh.continuous) _ _
            ((hg l).isOpen_image_ball hY) (hg l).isCompact_image.isClosed.isOpen_compl hsub
            (eq_empty_of_forall_notMem fun x hx =>
              hx.2.2 (image_mono ball_subset_closedBall hx.2.1)) with h' | h'
        · exact iff_of_true (h' (mem_range_self q)) (h' (mem_range_self _))
        · exact iff_of_false (fun hc => h' (mem_range_self q) (image_mono ball_subset_closedBall hc))
            fun hc => h' (mem_range_self _) (image_mono ball_subset_closedBall hc)
      refine ⟨cnt (h (0, 1)), ?_, ?_⟩
      · filter_upwards [hh.isOpen_range.mem_nhds (mem_range_self ((0 : ℝ), (0 : ℝ)))]
        rintro _ ⟨q, rfl⟩ hq
        have hq0 := hline q hq
        simp only [cnt]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l),
          ← Finset.add_sum_erase (f := fun l => if h (0, 1) ∈ g l '' ball 0 1 then (1 : ZMod 2) else 0)
            _ (Finset.mem_univ l)]
        congr 1
        · simp only [(hconst q hq0).trans (hconst (0, 1) one_ne_zero).symm]
        · -- the other two flip together
          rcases lt_or_gt_of_ne hq0 with hneg | hpos
          · have hflip : ∀ l' ≠ l, (h q ∈ g l' '' ball 0 1 ↔ ¬h (0, 1) ∈ g l' '' ball 0 1) :=
              fun l' hne => by
                rw [hs l' hne, hs l' hne]
                cases s l' <;> simp <;> linarith
            have hadd : ∀ l' ≠ l, (if h q ∈ g l' '' ball 0 1 then (1 : ZMod 2) else 0) =
                (if h (0, 1) ∈ g l' '' ball 0 1 then 1 else 0) + 1 := fun l' hne => by
              by_cases hm : h (0, 1) ∈ g l' '' ball 0 1 <;> simp [hflip l' hne, hm]
              decide
            rw [Finset.sum_congr rfl fun l' hl'' => hadd l' (Finset.ne_of_mem_erase hl''),
              Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ l),
              Finset.card_univ, Fintype.card_fin]
            simp [show (2 : ZMod 2) = 0 from rfl]
          · refine Finset.sum_congr rfl fun l' hl'' => ?_
            have hsame : (h q ∈ g l' '' ball 0 1 ↔ h (0, 1) ∈ g l' '' ball 0 1) := by
              rw [hs l' (Finset.ne_of_mem_erase hl''), hs l' (Finset.ne_of_mem_erase hl'')]
              cases s l' <;> simp only [cond_true, cond_false] <;> constructor <;> intro <;> linarith
            simp only [hsame]
      · have hc : Tendsto (fun r : ℝ => h (0, r)) (𝓝[≠] 0) (𝓝 (h (0, 0))) :=
          ((hh.continuous.comp (by fun_prop : Continuous fun r : ℝ => ((0 : ℝ), r))).tendsto 0
            ).mono_left nhdsWithin_le_nhds
        refine hc.frequently (Eventually.frequently
          (eventually_mem_nhdsWithin.mono fun r (hr : r ≠ 0) hR => ?_))
        obtain ⟨l', hl''⟩ := mem_iUnion.1 hR
        rcases eq_or_ne l' l with rfl | hne
        · exact disjoint_left.1 hl (mem_range_self _) hl''
        · obtain ⟨q', hq', he⟩ := (hl' l' hne).subset ⟨mem_range_self _, hl''⟩
          rw [hh.injective he] at hq'
          exact hr hq'
    · exact ⟨cnt y, (hbase y hy).mono fun z hz _ => hz.2,
        (hbase y hy).frequently.mono fun z hz => hz.1⟩
  choose! val hv hfreq using hval
  have hvalR : ∀ y, (∀ j, y ∉ B j) → y ∉ R → val y = cnt y := fun y hyB hy =>
    ((hv y hyB).self_of_nhds hy).symm
  have hvloc : ∀ y, (∀ j, y ∉ B j) → ∀ᶠ z in 𝓝 y, val z = val y := fun y hyB => by
    filter_upwards [eventually_eventually_nhds.2 (hv y hyB), hBc.isOpen_compl.mem_nhds
      (show y ∉ ⋃ j, B j from fun h => let ⟨j, hj⟩ := mem_iUnion.1 h; hyB j hj)] with z hz hzB
    have hzB' : ∀ j, z ∉ B j := fun j hj => hzB (mem_iUnion.2 ⟨j, hj⟩)
    obtain ⟨w, hw, ⟨hw₁, hw₂⟩⟩ := ((hfreq z hzB').and_eventually (hz.and (hv z hzB'))).exists
    rw [← hw₁ hw, hw₂ hw]
  -- extended over the small sets
  set rep : κ → ZMod 2 := fun j => if hj : (U j \ B j).Nonempty then val hj.choose else 0
  have hrep : ∀ j, ∀ z ∈ U j \ B j, val z = rep j := fun j z hz => by
    have hj : (U j \ B j).Nonempty := ⟨z, hz⟩
    have := Subtype.preconnectedSpace (hann j)
    simp only [rep, dif_pos hj]
    refine IsLocallyConstant.apply_eq_of_preconnectedSpace (f := fun w : ↥(U j \ B j) => val w)
      ((IsLocallyConstant.iff_eventually_eq _).2 fun w =>
        (continuous_subtype_val.tendsto w).eventually (hvloc w fun k hk => ?_)) ⟨z, hz⟩
      ⟨_, hj.choose_spec⟩
    rcases eq_or_ne k j with rfl | hne
    · exact w.2.2 hk
    · exact disjoint_left.1 (hdis hne) (hBU k hk) w.2.1
  set F : Y → ZMod 2 := fun y => if h : ∃ j, y ∈ U j then rep h.choose else val y
  have hFU : ∀ j, ∀ y ∈ U j, F y = rep j := fun j y hy => by
    have h : ∃ k, y ∈ U k := ⟨j, hy⟩
    simp only [F, dif_pos h]
    congr 1
    by_contra hne
    exact disjoint_left.1 (hdis hne) h.choose_spec hy
  have hFv : ∀ y, (∀ j, y ∉ B j) → F y = val y := fun y hy => by
    by_cases h : ∃ j, y ∈ U j
    · obtain ⟨j, hj⟩ := h
      rw [hFU j y hj, hrep j y ⟨hj, hy j⟩]
    · simp only [F, dif_neg h]
  have hF : IsLocallyConstant F := (IsLocallyConstant.iff_eventually_eq _).2 fun y => by
    by_cases h : ∃ j, y ∈ B j
    · obtain ⟨j, hj⟩ := h
      filter_upwards [(hU j).mem_nhds (hBU j hj)] with z hz
      rw [hFU j z hz, hFU j y (hBU j hj)]
    · have hy := not_exists.1 h
      filter_upwards [hvloc y hy, hBc.isOpen_compl.mem_nhds
        (show y ∉ ⋃ j, B j from fun hm => let ⟨j, hj⟩ := mem_iUnion.1 hm; hy j hj)] with z hz hzB
      rw [hFv z fun j hj => hzB (mem_iUnion.2 ⟨j, hj⟩), hFv y hy, hz]
  -- it vanishes
  have hzero : ∀ y, F y = 0 := by
    intro y
    by_contra hne
    refine hnc y (((isCompact_iUnion fun l => (hg l).isCompact_image).union
      (isCompact_iUnion hUc)).of_isClosed_subset isClosed_connectedComponent fun z hz => ?_)
    have hz' : F z = F y := hF.apply_eq_of_isPreconnected isPreconnected_connectedComponent hz
      mem_connectedComponent
    by_contra hout
    simp only [mem_union, mem_iUnion, not_or, not_exists] at hout
    have hzR : z ∉ R := fun h =>
      let ⟨l, hl⟩ := mem_iUnion.1 h
      hout.1 l (image_mono sphere_subset_closedBall hl)
    have hzB : ∀ j, z ∉ B j := fun j h => hout.2 j (subset_closure (hBU j h))
    refine hne ?_
    rw [← hz', hFv z hzB, hvalR z hzB hzR]
    exact Finset.sum_eq_zero fun l _ => if_neg fun h => hout.1 l (image_mono ball_subset_closedBall h)
  have hpt : ∀ x, (∀ j, x ∉ U j) → (∀ l, x ∉ g l '' sphere 0 1) → cnt x = 0 := fun x hx hxr => by
    have hxB : ∀ j, x ∉ B j := fun j h => hx j (hBU j h)
    rw [← hvalR x hxB fun h => let ⟨l, hl⟩ := mem_iUnion.1 h; hxr l hl, ← hFv x hxB, hzero]
  have hcp := hpt p hp hpr
  have hcq := hpt q hq hqr
  simp only [cnt, Fin.sum_univ_three, hp2, hq2, if_true, if_false] at hcp hcq
  by_cases h0 : p ∈ g 0 '' ball 0 1 ↔ q ∈ g 0 '' ball 0 1
  · by_cases h1 : p ∈ g 1 '' ball 0 1 ↔ q ∈ g 1 '' ball 0 1
    · simp only [h0, h1] at hcp
      have hone : (1 : ZMod 2) = 0 := by linear_combination hcp - hcq
      exact absurd hone (by decide)
    · exact ⟨1, by decide, by tauto⟩
  · exact ⟨0, by decide, by tauto⟩

end Sutured.Slides

end
