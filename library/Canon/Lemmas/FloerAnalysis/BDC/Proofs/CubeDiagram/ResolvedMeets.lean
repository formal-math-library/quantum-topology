import Canon.HeegaardFloer.Hat
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.FlatCorners
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.CircleSeparates
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.ResolvedCode

/-!
# A resolution leaves a crossing on every circle

An upper circle with all its crossings on the first arc of a strip would be disjoint from the
lower circles of the resolved diagram, so it would separate their complement. The side without
the basepoint would be a flat function without negative values and without end points, hence a
periodic domain of the code, which an admissible code does not have.

## Main results

* `FloerAnalysis.BDC.IsResolution.meetsCircles_outsideArc`.
-/

noncomputable section

open Set Function Metric Filter Topology HeegaardFloer
open scoped Topology

namespace FloerAnalysis.BDC

open Gadget
open CodeDarts (IsDartCode endColour alternation)

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {m g : ℕ} {H₁ H₂ : Set Y}
  {a : Fin g × Circle → Y} {a' b : Fin g → Circle → Y} {w : Y}
  {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {pt : Fin m → Y}
  {c : Fin m → OpenPartialHomeomorph (H₁ ∩ H₂ : Set Y) ℂ}
  {arc : Fin m × ZMod 4 → ℝ → Y} {hc : IsDartCode edge circ} {o : Fin m × ZMod 4} {L k N : ℕ}
  {γ : ℝ → Y} {t₀ t₁ : ℝ}

/-- The middle points of two neighbouring quarters have one real part or one imaginary part. -/
private theorem segment_cornerDir :
    (∀ z ∈ segment ℝ (cornerDir 1) (cornerDir 2), z.re ≠ 0) ∧
    (∀ z ∈ segment ℝ (cornerDir 3) (cornerDir 0), z.re ≠ 0) ∧
    (∀ z ∈ segment ℝ (cornerDir 0) (cornerDir 1), z.im ≠ 0) ∧
    ∀ z ∈ segment ℝ (cornerDir 3) (cornerDir 2), z.im ≠ 0 := by
  have h1 : (1 : ZMod 4).val = 1 := rfl
  have h2 : (2 : ZMod 4).val = 2 := rfl
  have h3 : (3 : ZMod 4).val = 3 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro z ⟨s, t, hs, ht, hst, rfl⟩ <;>
    simp [cornerDir, h1, h2, h3, pow_succ] <;> intro h <;> linarith

/-- **A resolution of a strip in an admissible code leaves a crossing on every circle.** -/
theorem IsResolution.meetsCircles_outsideArc
    (R : IsResolution (H₁ ∩ H₂) a (uncurry b) w P pt c arc hc o L k N γ t₀ t₁)
    (hadm : IsAdmissibleCode edge P) (hdiag : Manifold3.IsHeegaardDiagram g H₁ H₂ a' b)
    (ha : range (uncurry a') = resolvedLower hc o a arc k γ t₀ t₁) :
    MeetsCircles circ (outsideArc hc o k) := by
  classical
  have h := R.strip
  have hR := R.cells.readOff
  intro e p
  cases e
  · by_cases hp : circ (p, false) = circ (o.1, false)
    · exact ⟨Gadget.pt hc o 0, (h.mem_outsideArc h.pos_pos).2 (Or.inl rfl),
        (h.circ_pt 0).trans hp.symm⟩
    · exact ⟨p, fun i _ _ q => hp (q ▸ h.circ_pt i), rfl⟩
  set j := circ (p, true) with hj
  by_contra hnone
  have hnone : ∀ q ∈ outsideArc hc o k, circ (q, true) ≠ j := fun q hq e => hnone ⟨q, hq, e⟩
  obtain ⟨χ, hχ⟩ := R.exists_charts
  have hax : ∀ q, ∀ z ∈ ball (0 : ℂ) 1,
      ((((χ q).symm z : (H₁ ∩ H₂ : Set Y)) : Y) ∈ range a ↔ z.im = 0) ∧
      ((((χ q).symm z : (H₁ ∩ H₂ : Set Y)) : Y) ∈ range (uncurry b) ↔ z.re = 0) := by
    intro q z hz
    obtain ⟨r, hr0, hr1, er⟩ := hχ.shrink q
    have hb : (r : ℂ) * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      nlinarith [norm_nonneg z]
    rw [er, shrinkChart_symm_apply, ((hR.chart q).2.2 _ hb).1, ((hR.chart q).2.2 _ hb).2,
      Complex.im_ofReal_mul, Complex.re_ofReal_mul, mul_eq_zero, mul_eq_zero,
      or_iff_right hr0.ne', or_iff_right hr0.ne']
    exact ⟨Iff.rfl, Iff.rfl⟩
  -- the upper circle misses the new lower circles
  have hub : ∀ q, ∀ i, pt q ∈ range (b i) → circ (q, true) = i := fun q i hi => by
    obtain ⟨u, hu⟩ := (hR.circles q).2
    exact by_contra fun hne => disjoint_left.1 (hdiag.upper_disjoint hne) ⟨u, hu⟩ hi
  have hbj : range (b j) ⊆ range (uncurry b) := fun y ⟨u, hu⟩ => ⟨(j, u), hu⟩
  have hdis : Disjoint (range (uncurry a')) (range (b j)) := by
    refine disjoint_left.2 fun y hy hyj => ?_
    obtain ⟨q, hq, rfl⟩ := R.mem_resolved_inter.2 ⟨ha ▸ hy, hbj hyj⟩
    exact hnone q hq (hub q j hyj)
  set C₂ := range (uncurry a') ∪ range (b j) with hC₂
  have hnew : C₂ ⊆ newCircles hc o a (uncurry b) arc k γ t₀ t₁ := by
    rintro y (hy | hy)
    exacts [Or.inl (ha ▸ hy), Or.inr (hbj hy)]
  have hsep : ¬ IsPreconnected ((H₁ ∩ H₂) \ C₂) := by
    refine not_isPreconnected_diff_circle hdiag (fun y hy => ?_) (hdiag.upper_isEmbedding j)
      (hdiag.upper_subset j) hdis
    obtain ⟨q, hq, rfl⟩ := R.mem_resolved_inter.2 ⟨ha ▸ hy.1, hy.2⟩
    refine ⟨χ q, hχ.target_eq hR q, hχ.symm_zero hR q, fun z hz => ⟨?_, (hax q z hz).2⟩⟩
    rw [ha]
    exact (hχ.kept q hq z hz).trans (hax q z hz).1
  -- a side without the basepoint
  obtain ⟨y₀, hy₀, hwU⟩ : ∃ y ∈ (H₁ ∩ H₂) \ C₂,
      w ∉ connectedComponentIn ((H₁ ∩ H₂) \ C₂) y := by
    by_contra hcon
    exact hsep (isPreconnected_of_forall w fun y hy => ⟨_, connectedComponentIn_subset _ _,
      by_contra fun hw => hcon ⟨y, hy, hw⟩, mem_connectedComponentIn hy,
      isPreconnected_connectedComponentIn⟩)
  set U := connectedComponentIn ((H₁ ∩ H₂) \ C₂) y₀ with hU
  have hoff : (H₁ ∩ H₂) \ newCircles hc o a (uncurry b) arc k γ t₀ t₁ ⊆ (H₁ ∩ H₂) \ C₂ :=
    Set.sdiff_subset_sdiff_right hnew
  have hjoinU : ∀ {T : Set Y}, IsPreconnected T → T ⊆ (H₁ ∩ H₂) \ C₂ → ∀ {x y}, x ∈ T → y ∈ T →
      x ∈ U → y ∈ U := fun {T} hT hsub {x y} hx hy hxU => by
    rw [hU, connectedComponentIn_eq hxU]
    exact hT.subset_connectedComponentIn hx hsub hy
  let pd : Fin m × ZMod 4 → Y := fun d => (((χ d.1).symm (cornerDir d.2) : (H₁ ∩ H₂ : Set Y)) : Y)
  let f : Fin m × ZMod 4 → ℤ := fun d => if pd d ∈ U then 1 else 0
  have hjoin : ∀ {T : Set Y}, IsPreconnected T → T ⊆ (H₁ ∩ H₂) \ C₂ → ∀ {d d'}, pd d ∈ T →
      pd d' ∈ T → f d = f d' := fun {T} hT hsub {d d'} hd hd' =>
    if_congr ⟨hjoinU hT hsub hd hd', hjoinU hT hsub hd' hd⟩ rfl rfl
  have hpd : ∀ d, pd d ∈ cornerRegion (newCircles hc o a (uncurry b) arc k γ t₀ t₁) χ d := fun d =>
    R.cornerSet_subset_newRegion hχ d (cornerDir_mem_cornerSet χ d)
  have hregT : ∀ {y}, region (H₁ ∩ H₂) (newCircles hc o a (uncurry b) arc k γ t₀ t₁) y ⊆
      (H₁ ∩ H₂) \ C₂ := fun {y} => (connectedComponentIn_subset _ _).trans hoff
  have hsame : ∀ {d d'}, cornerRegion (newCircles hc o a (uncurry b) arc k γ t₀ t₁) χ d =
      cornerRegion (newCircles hc o a (uncurry b) arc k γ t₀ t₁) χ d' → f d = f d' :=
    fun {d d'} e => hjoin isPreconnected_connectedComponentIn hregT (hpd d)
      (show pd d' ∈ cornerRegion _ χ d by rw [e]; exact hpd d')
  have hzero : ∀ d ∈ P, f d = 0 := fun d hd => if_neg fun hdU => hwU <| by
    have e := R.cornerRegion_of_mem_base hχ hd
    refine hjoinU isPreconnected_connectedComponentIn hregT (hpd d) ?_ hdU
    show w ∈ cornerRegion _ χ d
    rw [e]
    exact mem_connectedComponentIn
      ⟨hR.base.1.1, fun q => R.base_mem_cut.2 (newCircles_subset q)⟩
  -- steps along the boundaries
  have hupper : ∀ d, endColour d = true → f (faceNext edge d) = f d := fun d hd => by
    obtain ⟨s, hs⟩ := R.exists_run hχ (d := d) fun q => by
      rw [R.colour_of_isFirstArc q] at hd
      exact absurd hd (by decide)
    exact (hsame (R.cornerRegion_eq_of_run hχ hs)).symm
  have hold : ∀ d, d ∉ square hc o k 1 → f (faceNext edge d) = f d := fun d hd => by
    have hne : cornerRegion (range a ∪ range (uncurry b)) c d ≠
        cornerRegion (range a ∪ range (uncurry b)) c (corner hc o k 0) :=
      fun q => hd (R.mem_square_of_region q)
    have e := hR.cornerRegion_faceNext d
    have e1 := R.tile_eq_region hχ hne
    have e2 := (R.tile_eq_region hχ (x := faceNext edge d) (e ▸ hne)).trans (e.trans e1.symm)
    refine (hjoin isPreconnected_connectedComponentIn hregT (hpd d) ?_).symm
    refine tile_subset_newRegion (hc := hc) χ d ?_
    rw [← e2]
    exact R.cornerSet_subset_tile hχ _ (cornerDir_mem_cornerSet χ _)
  -- neighbours at one crossing
  have hcont : ∀ q, ContinuousOn (fun z => (((χ q).symm z : (H₁ ∩ H₂ : Set Y)) : Y))
      (ball 0 1) := fun q =>
    continuous_subtype_val.comp_continuousOn ((χ q).continuousOn_symm.mono
      (hχ.target_eq hR q).ge)
  have hseg : ∀ u v : ZMod 4, segment ℝ (cornerDir u) (cornerDir v) ⊆ ball (0 : ℂ) 1 := fun u v =>
    (convex_ball _ _).segment_subset (Manifold3.sector_subset_ball _ (cornerDir_mem_sector u))
      (Manifold3.sector_subset_ball _ (cornerDir_mem_sector v))
  have hacross : ∀ q (u v : ZMod 4), (∀ z ∈ segment ℝ (cornerDir u) (cornerDir v),
      (((χ q).symm z : (H₁ ∩ H₂ : Set Y)) : Y) ∉ C₂) → f (q, u) = f (q, v) := fun q u v hz =>
    hjoin ((convex_segment _ _).isPreconnected.image _ ((hcont q).mono (hseg u v)))
      (by rintro _ ⟨z, hz', rfl⟩; exact ⟨Subtype.coe_prop _, hz z hz'⟩)
      (mem_image_of_mem _ (left_mem_segment ℝ _ _)) (mem_image_of_mem _ (right_mem_segment ℝ _ _))
  have hflat0 : ∀ q, q ∉ outsideArc hc o k → f (q, 1) = f (q, 2) ∧ f (q, 3) = f (q, 0) := by
    intro q hq
    constructor <;> refine hacross q _ _ fun z hz => ?_ <;> rintro (hC | hC)
    · exact hχ.deleted q hq z (hseg _ _ hz) (ha ▸ hC)
    · exact segment_cornerDir.1 z hz ((hax q z (hseg _ _ hz)).2.1 (hbj hC))
    · exact hχ.deleted q hq z (hseg _ _ hz) (ha ▸ hC)
    · exact segment_cornerDir.2.1 z hz ((hax q z (hseg _ _ hz)).2.1 (hbj hC))
  have hbal0 : ∀ q ∈ outsideArc hc o k, f (q, 0) = f (q, 1) ∧ f (q, 3) = f (q, 2) := by
    intro q hq
    have hline : ∀ z ∈ ball (0 : ℂ) 1,
        (((χ q).symm z : (H₁ ∩ H₂ : Set Y)) : Y) ∉ range (b j) := fun z hz hzj => by
      have hre := (hax q z hz).2.1 (hbj hzj)
      have hs : segment ℝ (0 : ℂ) z ⊆ ball 0 1 :=
        (convex_ball _ _).segment_subset (mem_ball_self one_pos) hz
      have hT := (convex_segment (0 : ℂ) z).isPreconnected.image _ ((hcont q).mono hs)
      obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 hT (range (b j))
        (⋃ i : {i // i ≠ j}, range (b i.1))
        ((isCompact_range (hdiag.upper_isEmbedding j).continuous).isClosed)
        (isClosed_iUnion_of_finite fun i =>
          (isCompact_range (hdiag.upper_isEmbedding i.1).continuous).isClosed)
        (by
          rintro _ ⟨x, hx, rfl⟩
          obtain ⟨⟨i, u⟩, hu⟩ := (hax q x (hs hx)).2.2 (by
            obtain ⟨s, t, -, -, -, rfl⟩ := hx
            simp [hre])
          by_cases hi : i = j
          exacts [Or.inl ⟨u, hi ▸ hu⟩, Or.inr (mem_iUnion.2 ⟨⟨i, hi⟩, u, hu⟩)])
        ⟨_, mem_image_of_mem _ (right_mem_segment ℝ _ _), hzj⟩
        ⟨_, mem_image_of_mem _ (left_mem_segment ℝ _ _), mem_iUnion.2
          ⟨⟨circ (q, true), hnone q hq⟩, by
            obtain ⟨u, hu⟩ := (hR.circles q).2
            exact ⟨u, hu.trans (hχ.symm_zero hR q).symm⟩⟩⟩
      obtain ⟨⟨i, hi⟩, hyi⟩ := mem_iUnion.1 hy'
      exact disjoint_left.1 (hdiag.upper_disjoint hi) hyi hy
    constructor <;> refine hacross q _ _ fun z hz => ?_ <;> rintro (hC | hC)
    · exact segment_cornerDir.2.2.1 z hz
        ((hax q z (hseg _ _ hz)).1.1 ((hχ.kept q hq z (hseg _ _ hz)).1 (ha ▸ hC)))
    · exact hline z (hseg _ _ hz) hC
    · exact segment_cornerDir.2.2.2 z hz
        ((hax q z (hseg _ _ hz)).1.1 ((hχ.kept q hq z (hseg _ _ hz)).1 (ha ▸ hC)))
    · exact hline z (hseg _ _ hz) hC
  have := h.lt_left
  have := h.lt_right
  have := h.one_le
  have hcol := endColour_corner hc o h.colour
  have hflat : IsFlat edge (outsideArc hc o k) P f := by
    refine ⟨hupper, fun d hd hdK => hold d fun hm => ?_, fun x hx hxK => ?_,
      fun x hx _ => hzero x hx⟩
    · rcases mem_square_iff.1 hm with rfl | rfl | rfl | rfl
      · exact hdK 1 le_rfl (by omega) rfl
      · rw [hcol] at hd
        exact absurd hd (by decide)
      · exact hdK k (by omega) le_rfl (by simp [corner])
      · rw [hcol] at hd
        exact absurd hd (by decide)
    · obtain ⟨q, v⟩ := x
      have hv : v = 1 ∨ v = 3 := by simpa [endColour] using hx
      rcases hv with rfl | rfl
      exacts [(hflat0 q hxK).1.symm, (hflat0 q hxK).2.symm]
  have heq : ∀ q, alternation f q = 0 := fun q => by
    by_cases hq : q ∈ outsideArc hc o k
    · obtain ⟨e1, e2⟩ := hbal0 q hq
      simp only [alternation]
      omega
    · exact hflat.balanced hq
  have hpos : ∀ d, 0 ≤ f d := fun d => by
    show 0 ≤ if pd d ∈ U then (1 : ℤ) else 0
    split_ifs <;> norm_num
  -- the two halves of the first square agree
  have hAB : f (corner hc o 0 3) = f (corner hc o (k + 1) 1) := by
    have hx : IsAt hc o L {Gadget.pt hc o 0} 0 :=
      ⟨h.pos_pos, fun i hi => by rw [Finset.mem_singleton, h.pt_eq_iff hi h.pos_pos]⟩
    have heq' : ∀ q, alternation f q =
        (if q ∈ ({Gadget.pt hc o 0} : Finset (Fin m)) then 1 else 0) -
        (if q ∈ ({Gadget.pt hc o 0} : Finset (Fin m)) then 1 else 0) := fun q => by
      rw [heq, sub_self]
    have hstart := h.flat_jump_start hflat heq' hx hx
    have hend := h.flat_jump hflat heq' hx hx (show k + 1 ≤ k + N + 1 by omega)
      (show k + N + 1 ≤ L by omega)
    have h0 : f (corner hc o (k + N + 1) 1) = 0 := by
      rw [← (h.flat_next hflat (show k < k + N by omega) (by omega)).1]
      exact hzero _ ((h.faceNext_rung le_rfl).1 ▸ (R.sat _).2 h.bottom)
    rw [jump, hzero _ h.top] at hstart
    rw [jump, h0] at hend
    have := hpos (corner hc o 0 1)
    have := hpos (corner hc o (k + N + 1) 2)
    omega
  obtain ⟨⟨e0, -, -⟩, f0, -, -⟩ := h.flat_corners hflat
  have hdom : HeegaardFloer.IsDomain edge P f ∅ ∅ := by
    refine ⟨fun d => ?_, hzero, fun q => by simpa [alternation] using heq q⟩
    by_cases hd : d ∈ square hc o k 1
    · cases hcd : endColour d
      · rcases mem_square_iff.1 hd with rfl | rfl | rfl | rfl
        · rw [faceNext_corner_two, f0, hAB]
        · rw [hcol] at hcd
          exact absurd hcd (by decide)
        · rw [show k + (1 - 1) = k from rfl, faceNext_corner_zero, e0, hAB]
        · rw [hcol] at hcd
          exact absurd hcd (by decide)
      · exact hupper d hcd
    · exact hold d hd
  -- but it does not vanish
  suffices ∃ x, pd x ∈ U by
    obtain ⟨x, hx⟩ := this
    exact absurd (hadm f hdom hpos x) (by simp [f, hx])
  have hy₀U : y₀ ∈ U := mem_connectedComponentIn hy₀
  suffices ∃ y ∈ U, y ∈ (H₁ ∩ H₂) \ newCircles hc o a (uncurry b) arc k γ t₀ t₁ by
    obtain ⟨y, hyU, hy⟩ := this
    obtain ⟨x, hx⟩ := R.exists_newRegion_eq hχ hy fun hw => hwU <|
      hjoinU isPreconnected_connectedComponentIn hregT (mem_connectedComponentIn hy) hw hyU
    exact ⟨x, hjoinU isPreconnected_connectedComponentIn hregT (mem_connectedComponentIn hy)
      (show pd x ∈ region _ _ y by rw [← hx]; exact hpd x) hyU⟩
  by_cases hyn : y₀ ∈ newCircles hc o a (uncurry b) arc k γ t₀ t₁
  swap
  · exact ⟨y₀, hy₀U, hy₀.1, hyn⟩
  have hyb : y₀ ∈ range (uncurry b) := hyn.resolve_left fun q => hy₀.2 (Or.inl (ha ▸ q))
  rcases R.cells.cover (Or.inr hyb) with ⟨q, rfl⟩ | hy
  · refine ⟨pd (q, 0), ?_, R.cornerSet_subset_off hχ (q, 0) (cornerDir_mem_cornerSet χ _)⟩
    have hs : segment ℝ (0 : ℂ) (cornerDir 0) ⊆ ball 0 1 := (convex_ball _ _).segment_subset
      (mem_ball_self one_pos) (Manifold3.sector_subset_ball _ (cornerDir_mem_sector 0))
    refine hjoinU ((convex_segment _ _).isPreconnected.image _ ((hcont q).mono hs)) ?_
      ⟨0, left_mem_segment ℝ _ _, hχ.symm_zero hR q⟩
      (mem_image_of_mem _ (right_mem_segment ℝ _ _)) hy₀U
    rintro _ ⟨z, ⟨s, t, hs', ht, hst, rfl⟩, rfl⟩
    rcases ht.eq_or_lt with rfl | ht0
    · simpa [hχ.symm_zero hR q] using hy₀
    · refine hoff (R.cornerSet_subset_off hχ (q, 0) ⟨_, ?_, rfl⟩)
      simpa using Manifold3.smul_mem_sector (cornerDir_mem_sector 0) ht0 (by linarith)
  obtain ⟨d, t, ht, rfl⟩ := mem_iUnion.1 hy
  have hd : ¬ IsFirstArc hc o k d := fun q => by
    have := R.cells.arc_notMem_other (d := d) ht
    rw [R.colour_of_isFirstArc q, cond_false] at this
    exact this hyb
  obtain ⟨s, hs, hbot, hside⟩ := R.cells.strip d
  obtain ⟨r, hr, hav⟩ := exists_scale_notMem hs
    (isCompact_Icc.image_of_continuousOn R.continuousOn).isClosed fun u hu => by
      rw [hbot u hu]
      exact R.arc_notMem_crosscut hd hu
  have htI : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  have hline : ∀ u ∈ Ioc (0 : ℝ) r,
      s t u ∈ (H₁ ∩ H₂) \ newCircles hc o a (uncurry b) arc k γ t₀ t₁ := fun u hu => by
    have hC := (hside u ⟨hu.1, hu.2.trans hr.2⟩).2.2 t htI
    refine ⟨hC.1, fun q => ?_⟩
    exact (newCircles_subset q).elim hC.2 (hav t htI u (Ioc_subset_Icc_self hu))
  refine ⟨s t r, hjoinU (isPreconnected_Icc.image _ (hs.comp (f := fun u : ℝ => (t, u))
      (by fun_prop) fun u hu => ⟨htI, hu.1, hu.2.trans hr.2⟩)) ?_ ⟨0, left_mem_Icc.2 hr.1.le, hbot t htI⟩
    (mem_image_of_mem _ (right_mem_Icc.2 hr.1.le)) hy₀U, hline r ⟨hr.1, le_rfl⟩⟩
  rintro _ ⟨u, hu, rfl⟩
  rcases hu.1.eq_or_lt with rfl | hu0
  · show s t 0 ∈ _
    rw [hbot t htI]
    exact hy₀
  · exact hoff (hline u ⟨hu0, hu.2⟩)

end FloerAnalysis.BDC

end
