/-
Lifts and test points of the domains of a thin slide.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinCore
import Canon.Lemmas.FloerAnalysis.HS.BandPiece
import Canon.Lemmas.FloerAnalysis.MOV.AdmissibleIsotopy
import Canon.Lemmas.FloerAnalysis.MOV.CircleCuts

/-!
# The thin domains as lifts

The domain of a thin circle is the value of a lift whose coefficient on the thin cuts is that
circle alone.  Each of the domains takes both signs near a diameter of the pants or in its band
where the others vanish, except that the domain of the slid circle meets that of the kept one.
So a combination of them that is non-negative on a dense set is trivial.

## Main results

* `FarFloer.Signs.thinDomain_eq_zero_of_mem`: the domains vanish on the avoided set.
* `FarFloer.Signs.exists_thinLift`: their lifts.
* `FarFloer.Signs.eq_zero_of_thinDomain_sum_nonneg`: non-negative combinations are trivial.
-/

open Set Function Filter Topology Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.HS
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

/-- A real function keeps its sign near a point where it is continuous and not zero. -/
theorem eventually_neg_iff {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) {x : X}
    (hx : f x ≠ 0) : ∀ᶠ y in 𝓝 x, f y < 0 ↔ f x < 0 := by
  rcases hx.lt_or_gt with h | h
  · exact (hf.continuousAt.eventually_lt continuousAt_const h).mono fun y hy => iff_of_true hy h
  · exact (continuousAt_const.eventually_lt hf.continuousAt h).mono fun y hy =>
      iff_of_false hy.not_gt h.not_gt

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {K : Set S} {B : SlideFrame S d K} {ν η : ℝ}

omit [CompactSpace S] in
/-- The thin domains vanish on the avoided set. -/
theorem thinDomain_eq_zero_of_mem (l : Fin d) {y : S} (hy : y ∈ K) :
    thinDomain B ν η l y = 0 := by
  by_cases hl : l = B.slid ∨ l = B.kept
  · exact (thinDomain_eq_zero l).1 hl fun h => disjoint_left.1 B.disjoint_avoid h hy
  · refine (thinDomain_eq_zero l).2 hl ?_
    rintro ⟨q, hq, rfl⟩
    exact B.isBandFamily_shell.notMem l q (abs_lt.2 hq.2) hy

variable (P : IsThinParam B ν η)
include P

/-- The thin family is a family of circles off the avoided set. -/
theorem thinFamily_spec : IsCurveFamily (thinFamily B ν η) ∧
    Disjoint K (circleSet (thinFamily B ν η)) :=
  have h := thinFamilyAt_spec P (s := 1) ⟨zero_le_one, le_rfl⟩
  ⟨Diag.isCurveFamily_of_isSmoothEmbedding (fun l => (h.1 l).1) h.2,
    disjoint_iUnion_right.2 fun l => (h.1 l).2.symm⟩

variable (hb : IsCurveFamily B.coreCurve)
include hb

/-- At a point of a thin circle off the cores a thin domain is a constant plus, for its own
circle, the indicator of a side. -/
theorem exists_thinDomain_near (l j : Fin d) {q : S} (hq : q ∈ range (thinFamily B ν η j))
    (hqb : q ∉ circleSet B.coreCurve) :
    ∃ (e : ℤ) (T : Set S), IsOpen T ∧ q ∈ T ∧
      IsSideIndicator T (range (thinFamily B ν η j)) (thinSide B ν η j) ∧
      ∀ᶠ y in 𝓝 q, thinDomain B ν η l y = e + (if l = j then thinSide B ν η j y else 0) := by
  have hc := (thinFamily_spec P).1
  have hopen : IsOpen (B.chart '' B.window) :=
    B.isDisc.isOpen_image B.isOpen_window B.window_subset
  have hband : ∀ u, IsOpen (B.shell u '' bandStrip) := fun u =>
    B.isBandFamily_shell.isBandSystem.isOpen_image u bandStrip (isOpen_univ.prod isOpen_Ioo)
      subset_rfl
  have hoff : ∀ u, q ∉ range (B.coreCurve u) := fun u h => hqb (mem_iUnion.2 ⟨u, h⟩)
  have hne : ∀ u, u ≠ j → q ∉ range (thinFamily B ν η u) := fun u hu h =>
    disjoint_left.1 (hc.disjoint hu) h hq
  by_cases hj : j = B.slid ∨ j = B.kept
  · have hqT := ((range_subset_pants P).1 hj).2 hq
    have hcore : ∀ u, (u = B.slid ∨ u = B.kept) →
        ∀ᶠ y in 𝓝 q, coreSide B u y = coreSide B u q := fun u hu =>
      eventually_side_eq hopen (isSideIndicator_pants P hu).1 (hb.isClosed_range u) hqT (hoff u)
    by_cases hl : l = B.slid ∨ l = B.kept
    · refine ⟨(if l = j then 0 else thinSide B ν η l q) - coreSide B l q -
        (if l = B.slid then coreSide B B.kept q else 0), _, hopen, hqT,
        (isSideIndicator_pants P hj).2, ?_⟩
      by_cases hlj : l = j
      · subst hlj
        filter_upwards [hcore l hl, hcore B.kept (Or.inr rfl)] with y h h'
        simp only [thinDomain, h, h', ↓reduceIte]
        ring
      · filter_upwards [hcore l hl, hcore B.kept (Or.inr rfl), eventually_side_eq hopen
          (isSideIndicator_pants P hl).2 (hc.isClosed_range l) hqT (hne l hlj)] with y h h' h''
        simp only [thinDomain, h, h', h'', if_neg hlj]
        ring
    · refine ⟨0, _, hopen, hqT, (isSideIndicator_pants P hj).2,
        (hopen.eventually_mem hqT).mono fun y hy => ?_⟩
      rw [if_neg (fun e : l = j => hl (by rw [e]; exact hj)), (thinDomain_eq_zero l).2 hl fun h =>
        disjoint_left.1 ((range_subset_pants P (l := l)).2 hl).2 h hy]
      simp
  · obtain ⟨⟨-, hsub⟩, hdis⟩ := (range_subset_pants P (l := j)).2 hj
    have hqT := hsub hq
    obtain ⟨hgj, hhj⟩ := isSideIndicator_band P (not_or.1 hj).1 (not_or.1 hj).2
    by_cases hlj : l = j
    · subst hlj
      refine ⟨-coreSide B l q, _, hband l, hqT, hhj, ?_⟩
      filter_upwards [eventually_side_eq (hband l) hgj (hb.isClosed_range l) hqT (hoff l)]
        with y h
      simp only [thinDomain, h, (not_or.1 hj).1, ↓reduceIte]
      ring
    · refine ⟨0, _, hband j, hqT, hhj, ((hband j).eventually_mem hqT).mono fun y hy => ?_⟩
      rw [if_neg hlj, add_zero]
      by_cases hl : l = B.slid ∨ l = B.kept
      · exact (thinDomain_eq_zero l).1 hl (disjoint_left.1 hdis hy)
      · refine (thinDomain_eq_zero l).2 hl fun h => hlj ?_
        obtain ⟨u, hu, he⟩ := h
        obtain ⟨v, hv, he'⟩ := hy
        exact (B.isBandFamily_shell.isBandSystem.eq_of_apply_eq l j u v hu hv
          (he.trans he'.symm)).1

/-- **The lift of a thin domain**: for cuts along the cores and along the thin circles, its
coefficient on the thin cuts is not zero on its own circle alone. -/
theorem exists_thinLift {G H : CutFamily S (Fin d)}
    (hG : range G.curve = range (range ∘ B.coreCurve))
    (hH : ∀ i, H.curve i = range (thinFamily B ν η i)) (l : Fin d) :
    ∃ (k m : Fin d → ℤ) (L : C(S, ℝ)), (∀ j, m j = 0 ↔ j ≠ l) ∧
      ∀ x ∉ circleSet B.coreCurve ∪ circleSet (thinFamily B ν η),
        L x = thinDomain B ν η l x + (G.combo k x + H.combo m x) := by
  classical
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  obtain ⟨hc, -⟩ := thinFamily_spec P
  have hGu : G.union = circleSet B.coreCurve := union_eq_circleSet hG
  have hHu : H.union = circleSet (thinFamily B ν η) :=
    union_eq_circleSet (congrArg range (funext hH))
  have hX : ∀ p ∈ circleSet B.coreCurve ∩ circleSet (thinFamily B ν η),
      ∃ ch, IsCrossingChart univ (circleSet B.coreCurve) (circleSet (thinFamily B ν η)) p ch :=
    fun p hp => MOV.exists_isCrossingChart_of_crosses hb hc (crosses_core_thinFamily P) hp
  have hsplit : IsSplit (circleSet B.coreCurve) (circleSet (thinFamily B ν η))
      (thinDomain B ν η l) := by
    refine isSplit_of_isPeriodicDomain (isClosed_iUnion_of_finite fun k => hb.isClosed_range k)
      (isClosed_iUnion_of_finite fun k => hc.isClosed_range k) hX (b := ∅)
      (isPeriodicDomain_of_isSideSum hb hc (fun y hy y' hy' => ?_) (fun _ h => h.elim)
        fun p hp => ?_)
    · exact isPreconnected_connectedComponentIn.constant
        (fun x hx => (continuousWithinAt_const (b := thinDomain B ν η l x)).congr_of_eventuallyEq
          (nhdsWithin_le_nhds (eventually_thinDomain_eq P hc hb l
            (connectedComponentIn_subset _ _ hx))) rfl) hy'
        (mem_connectedComponentIn hy)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp.1
      obtain ⟨j, hj⟩ := mem_iUnion.1 hp.2
      obtain ⟨e, n, h⟩ := isSideSum_thinDomain P hc hb l i j hi hj
      exact ⟨i, j, e, n, _, h⟩
  rw [← hGu, ← hHu] at hsplit hX
  have hHG := subset_closure_sdiff_union (exists_crossingChart_swap hX)
  obtain ⟨k, m, L, -, hv⟩ := exists_periodicLift_of_isSplit (b := ∅) (empty_subset _) hsplit
    (fun _ h => h.elim) (subset_closure_sdiff_union hX) hHG
  have hL : ∀ x ∉ G.union ∪ H.union, L x = thinDomain B ν η l x + (G.combo k x + H.combo m x) :=
    fun x hx => by linarith [hv x hx, show liftValue G H k m L x = L x - _ from rfl]
  refine ⟨k, m, L, fun j => ?_, fun x hx => hL x (by rwa [hGu, hHu])⟩
  -- a point of the thin circle off the cores
  obtain ⟨q, hqj, hqG⟩ : ∃ q ∈ H.curve j, q ∉ G.union := by
    obtain ⟨p, hp⟩ := (H.isConnected j).nonempty
    obtain ⟨q, -, hq⟩ := mem_closure_iff.1 (hHG j hp) univ isOpen_univ (mem_univ p)
    exact ⟨q, hq.1, hq.2⟩
  obtain ⟨e, T, hT, hqT, hside, hev⟩ :=
    exists_thinDomain_near P hb l j (hH j ▸ hqj) (hGu ▸ hqG)
  have hD : (H.union ∪ G.union)ᶜ ∈ 𝓝[(H.union ∪ G.union)ᶜ] q := self_mem_nhdsWithin
  have hcont : ContinuousAt (fun x => L x - G.combo k x) q :=
    L.continuous.continuousAt.sub (G.continuousAt_combo_of_notMem _ hqG)
  constructor
  · rintro hm rfl
    -- the side indicator would have a limit
    have hlim : Tendsto (fun x => (thinSide B ν η j x : ℝ)) (𝓝[(H.union ∪ G.union)ᶜ] q)
        (𝓝 (L q - G.combo k q - H.combo m q - e)) := by
      refine ((((hcont.sub (H.continuousAt_combo m fun i hi => ?_)).sub
        (continuousAt_const (y := (e : ℝ)))).tendsto).mono_left nhdsWithin_le_nhds).congr' ?_
      · rw [H.eq_of_mem hi hqj]; exact hm
      filter_upwards [hD, nhdsWithin_le_nhds hev] with x hx hx'
      simp only [Pi.sub_apply]
      rw [hL x (by rwa [union_comm] at hx), hx', if_pos rfl]
      push_cast
      ring
    have hval : ∀ v : ℤ, q ∈ closure {x ∈ T \ range (thinFamily B ν η j) | thinSide B ν η j x = v} →
        (v : ℝ) = L q - G.combo k q - H.combo m q - e := fun v hq' => by
      set V := {x ∈ T \ range (thinFamily B ν η j) | thinSide B ν η j x = v}
      have : (𝓝[V] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hq'
      refine tendsto_nhds_unique (f := fun x => (thinSide B ν η j x : ℝ)) (l := 𝓝[V] q)
        (tendsto_const_nhds.congr'
          (eventually_nhdsWithin_of_forall fun x hx => by simp only [hx.2])) ?_
      refine hlim.mono_left (nhdsWithin_le_iff.2 ?_)
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (G.isClosed_union.isOpen_compl.mem_nhds hqG),
        nhdsWithin_le_nhds (H.others_compl_mem_nhds hqj)] with x hx hxG hxo
      rintro (h | h)
      · obtain ⟨i, hi⟩ := H.mem_union.1 h
        by_cases hij : i = j
        · exact hx.1.2 (hH j ▸ hij ▸ hi)
        · exact hxo (mem_iUnion₂.2 ⟨i, hij, hi⟩)
      · exact hxG h
    have hq' : q ∈ range (thinFamily B ν η j) ∩ T := ⟨hH j ▸ hqj, hqT⟩
    have h1 := hval 1 (hside.mem_closure_one q hq')
    rw [← hval 0 (hside.mem_closure_zero q hq')] at h1
    norm_num at h1
  · intro hjl
    refine H.eq_zero_of_tendsto_combo m hqj G.isClosed_union hqG (L := L q - G.combo k q - e)
      (((hcont.sub (continuousAt_const (y := (e : ℝ)))).tendsto.mono_left
        nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [hD, nhdsWithin_le_nhds hev] with x hx hx'
    simp only [Pi.sub_apply]
    rw [hL x (by rwa [union_comm] at hx), hx', if_neg (Ne.symm hjl)]
    push_cast
    ring

omit hb in
/-- **Non-negative combinations of the thin domains are trivial.** -/
theorem eq_zero_of_thinDomain_sum_nonneg (n : Fin d → ℤ) {E : Set S} (hE : Dense E)
    (h : ∀ y ∈ E, 0 ≤ ∑ l, n l * thinDomain B ν η l y) : n = 0 := by
  classical
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have hη := P.η_pos; have := P.η_le
  -- the values on an open set that meets `E`
  have hat : ∀ {U : Set S} {v : Fin d → ℤ}, IsOpen U → U.Nonempty →
      (∀ y ∈ U, ∀ u, thinDomain B ν η u y = v u) → 0 ≤ ∑ u, n u * v u := fun hU hne hv => by
    obtain ⟨y, hyU, hyE⟩ := hE.inter_open_nonempty _ hU hne
    simpa [hv y hyU] using h y hyE
  -- bands
  have hband : ∀ l, ¬(l = B.slid ∨ l = B.kept) → n l = 0 := fun l hl => by
    obtain ⟨hls, hlk⟩ := not_or.1 hl
    have hG := B.isBandFamily_shell.isBandSystem
    obtain ⟨-, hdis⟩ := (range_subset_pants P (l := l)).2 hl
    have hkey : ∀ (θ t : ℝ) (v : ℤ), |t| < 1 → t ≠ wave 0 θ → t ≠ wave (η, 0) θ →
        ((if t < wave (η, 0) θ then 1 else 0) - if t < wave 0 θ then 1 else 0) = v →
        0 ≤ n l * v := by
      intro θ t v ht h0 h1 hv
      set W : Set (ℝ × ℝ) := {p | p ∈ bandStrip ∧
        ((if p.2 < wave (η, 0) p.1 then (1 : ℤ) else 0) - if p.2 < wave 0 p.1 then 1 else 0) = v}
      have hcw : ∀ w, Continuous fun p : ℝ × ℝ => wave w p.1 := fun w =>
        (contDiff_wave w).continuous.comp continuous_fst
      have hW : W ∈ 𝓝 (θ, t) := by
        filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds
          (show (θ, t) ∈ bandStrip from ⟨mem_univ _, abs_lt.1 ht⟩),
          eventually_neg_iff (continuous_snd.sub (hcw 0)) (x := (θ, t)) (sub_ne_zero.2 h0),
          eventually_neg_iff (continuous_snd.sub (hcw (η, 0))) (x := (θ, t)) (sub_ne_zero.2 h1)]
          with p hp e0 e1
        simp only [Pi.sub_apply, sub_neg] at e0 e1
        exact ⟨hp, by rw [← hv, if_congr e1 rfl rfl, if_congr e0 rfl rfl]⟩
      obtain ⟨O, hOW, hO, hpO⟩ := mem_nhds_iff.1 hW
      have hval : ∀ y ∈ B.shell l '' O, ∀ u,
          thinDomain B ν η u y = (Pi.single l v : Fin d → ℤ) u := by
        rintro _ ⟨p, hp, rfl⟩ u
        obtain ⟨hps, hpv⟩ := hOW hp
        by_cases hu : u = l
        · subst hu
          rw [Pi.single_eq_same]
          simp only [thinDomain, coreSide, thinSide, hls, hlk, if_false, sub_zero,
            belowGraph_apply hG (periodic_wave _) hps]
          exact hpv
        · rw [Pi.single_eq_of_ne hu]
          by_cases hup : u = B.slid ∨ u = B.kept
          · exact (thinDomain_eq_zero u).1 hup (disjoint_left.1 hdis (mem_image_of_mem _ hps))
          · refine (thinDomain_eq_zero u).2 hup fun ⟨q, hq, he⟩ => hu ?_
            exact (hG.eq_of_apply_eq u l q p hq hps he).1
      have h3 := hat (hG.isOpen_image l O hO fun p hp => (hOW hp).1)
        ⟨_, mem_image_of_mem _ hpO⟩ hval
      rwa [Finset.sum_eq_single l (fun u _ hu => by simp [Pi.single_eq_of_ne hu]) (by simp),
        Pi.single_eq_same] at h3
    have hw : ∀ θ, wave (0 : ℝ × ℝ) θ = 0 ∧ wave (η, 0) θ = η * Real.sin θ := fun θ => by
      simp [wave]
    have hη1 := P.η_lt
    have e1 := hkey (Real.pi / 2) (η / 2) 1 (abs_lt.2 ⟨by linarith, by linarith⟩)
    have e2 := hkey (-(Real.pi / 2)) (-(η / 2)) (-1) (abs_lt.2 ⟨by linarith, by linarith⟩)
    simp only [(hw _).1, (hw _).2, Real.sin_neg, Real.sin_pi_div_two] at e1 e2
    specialize e1 (by linarith) (by linarith)
      (by rw [if_pos (by linarith), if_neg (by linarith)]; rfl)
    specialize e2 (by linarith) (by linarith)
      (by rw [if_neg (by linarith), if_pos (by linarith)]; rfl)
    linarith
  -- points of the diameter of the pants
  have haxis : ∀ {x : ℝ}, (x : ℂ) ∈ B.window →
      ∀ vT vO v0 v1 : ℤ,
        thinForm B ν η x ≠ 0 → roundForm B.shape.oldLeft B.shape.oldRight x ≠ 0 →
        roundForm B.shape.keptLeft B.shape.keptRight x ≠ 0 →
        roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) x ≠ 0 →
        (if thinForm B ν η x < 0 then 1 else 0) = vT →
        (if roundForm B.shape.oldLeft B.shape.oldRight x < 0 then 1 else 0) = vO →
        (if roundForm B.shape.keptLeft B.shape.keptRight x < 0 then 1 else 0) = v0 →
        (if roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) x < 0
          then 1 else 0) = v1 →
        0 ≤ n B.slid * (vT - vO - v0) + n B.kept * (v1 - v0) := by
    intro x hxW vT vO v0 v1 nT nO n0 n1 hT hO h0 h1
    have hTc : Continuous fun z : ℂ => thinForm B ν η z := by
      unfold thinForm
      exact (((Complex.continuous_re.sub continuous_const).mul
        (Complex.continuous_re.sub continuous_const)).mul
        (P.contDiff_slidProfile.continuous.comp Complex.continuous_re)).add
          (Complex.continuous_im.pow 2)
    have hrc : ∀ a b : ℝ, Continuous fun z : ℂ => roundForm a b z := fun a b => by
      unfold roundForm; fun_prop
    have hev : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), z ∈ B.window ∧
        ((thinForm B ν η z < 0 ↔ thinForm B ν η x < 0) ∧
        (roundForm B.shape.oldLeft B.shape.oldRight z < 0 ↔
          roundForm B.shape.oldLeft B.shape.oldRight x < 0)) ∧
        ((roundForm B.shape.keptLeft B.shape.keptRight z < 0 ↔
          roundForm B.shape.keptLeft B.shape.keptRight x < 0) ∧
        (roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) z < 0 ↔
          roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) x < 0)) :=
      (B.isOpen_window.eventually_mem hxW).and
        (((eventually_neg_iff hTc nT).and (eventually_neg_iff (hrc _ _) nO)).and
          ((eventually_neg_iff (hrc _ _) n0).and (eventually_neg_iff (hrc _ _) n1)))
    obtain ⟨O, hOW, hO', hxO⟩ := _root_.eventually_nhds_iff.1 hev
    have hkey := hat (B.isDisc.isOpen_image hO' fun z hz => B.window_subset (hOW z hz).1)
      ⟨_, mem_image_of_mem _ hxO⟩ (v := fun u => if u = B.slid then vT - vO - v0
        else if u = B.kept then v1 - v0 else 0) ?_
    · rw [Fintype.sum_eq_add B.slid B.kept B.kept_ne.symm (fun u hu => by simp [hu.1, hu.2])]
        at hkey
      simpa [B.kept_ne] using hkey
    rintro _ ⟨z, hz, rfl⟩ u
    obtain ⟨hzW, ⟨eT, eO⟩, e0, e1⟩ := hOW z hz
    have hval : ∀ a b, insideIndicator B.chart B.window a b (B.chart z) =
        if roundForm a b z < 0 then 1 else 0 := fun a b =>
      insideIndicator_apply (B.isDisc.injOn.mono B.window_subset) hzW
    by_cases hus : u = B.slid
    · subst hus
      simp only [thinDomain, ↓reduceIte, thinSide_slid_apply P hzW, coreSide, B.kept_ne, hval,
        if_congr eT rfl rfl, if_congr eO rfl rfl, if_congr e0 rfl rfl, hT, hO, h0]
    by_cases huk : u = B.kept
    · subst huk
      simp only [thinDomain, thinSide, coreSide, B.kept_ne, ↓reduceIte, hval, sub_zero,
        if_congr e1 rfl rfl, if_congr e0 rfl rfl, h1, h0]
    simp only [hus, huk, if_false]
    exact (thinDomain_eq_zero u).2 (not_or.2 ⟨hus, huk⟩) fun h' => disjoint_left.1
      ((range_subset_pants P (l := u)).2 (not_or.2 ⟨hus, huk⟩)).2 h' (mem_image_of_mem _ hzW)
  have hwin : ∀ {a b : ℝ}, a < b → a ∈ B.shape.axis (8 * B.δ) → b ∈ B.shape.axis (8 * B.δ) →
      (a : ℂ) ∈ B.window ∧ (b : ℂ) ∈ B.window := fun {a b} hab ha hb' => by
    have hs := B.range_roundCurve_subset_window hab ha hb'
    rw [range_roundCurve hab] at hs
    exact ⟨hs (by simp [roundCircle, roundForm_eq]), hs (by simp [roundCircle, roundForm_eq])⟩
  have hpos := P.slidProfile_pos
  have hTx : ∀ x : ℝ, thinForm B ν η x =
      (x - (B.shape.oldLeft + η)) * (x - (B.shape.keptRight + η)) * slidProfile B ν η x :=
    fun x => by
    simp [thinForm]
  have hRx : ∀ a b x : ℝ, roundForm a b x = (x - a) * (x - b) := fun a b x => by
    simp [roundForm_eq]
  have hin : ∀ {a b x : ℝ}, a < x → x < b → (x - a) * (x - b) < 0 := fun h1 h2 =>
    mul_neg_of_pos_of_neg (sub_pos.2 h1) (sub_neg.2 h2)
  have hout : ∀ {a b x : ℝ}, a < b → x < a ∨ b < x → 0 < (x - a) * (x - b) := fun hab h => by
    rcases h with h | h
    · exact mul_pos_of_neg_of_neg (sub_neg.2 h) (sub_neg.2 (h.trans hab))
    · exact mul_pos (sub_pos.2 (hab.trans h)) (sub_pos.2 h)
  obtain ⟨hxL, hxR⟩ := hwin (a := B.shape.oldLeft + η / 2) (b := B.shape.keptRight + 3 * η / 4)
    (by linarith) (Or.inl (Or.inl ⟨by linarith, by linarith⟩)) (Or.inr ⟨by linarith, by linarith⟩)
  obtain ⟨hkL, hkR⟩ := hwin (a := B.shape.keptLeft + η / 4) (b := B.shape.keptRight + η / 4)
    (by linarith) (Or.inl (Or.inr ⟨by linarith, by linarith⟩)) (Or.inr ⟨by linarith, by linarith⟩)
  have lr : B.shape.oldLeft + η < B.shape.keptRight + η := by linarith
  have kl : B.shape.keptLeft + η / 2 < B.shape.keptRight + η / 2 := by linarith
  have ok := B.shape.old_lt
  have kk := B.shape.kept_lt
  have hs1 : n B.slid = 0 := by
    have eT : 0 < thinForm B ν η ((B.shape.oldLeft + η / 2 : ℝ) : ℂ) := by
      rw [hTx]; exact mul_pos (hout lr (Or.inl (by linarith))) (hpos _)
    have eT' : thinForm B ν η ((B.shape.keptRight + 3 * η / 4 : ℝ) : ℂ) < 0 := by
      rw [hTx]; exact mul_neg_of_neg_of_pos (hin (by linarith) (by linarith)) (hpos _)
    have eO := (hRx _ _ _).trans_lt (hin (a := B.shape.oldLeft) (b := B.shape.oldRight)
      (x := B.shape.oldLeft + η / 2) (by linarith) (by linarith))
    have eO' := (hout ok (x := B.shape.keptRight + 3 * η / 4) (Or.inr (by linarith))).trans_eq
      (hRx _ _ _).symm
    have e0 := (hout kk (x := B.shape.oldLeft + η / 2) (Or.inl (by linarith))).trans_eq
      (hRx _ _ _).symm
    have e0' := (hout kk (x := B.shape.keptRight + 3 * η / 4) (Or.inr (by linarith))).trans_eq
      (hRx _ _ _).symm
    have e1 := (hout kl (x := B.shape.oldLeft + η / 2) (Or.inl (by linarith))).trans_eq
      (hRx _ _ _).symm
    have e1' := (hout kl (x := B.shape.keptRight + 3 * η / 4) (Or.inr (by linarith))).trans_eq
      (hRx _ _ _).symm
    have p1 := haxis hxL 0 1 0 0 eT.ne' eO.ne e0.ne' e1.ne' (if_neg eT.not_gt) (if_pos eO)
      (if_neg e0.not_gt) (if_neg e1.not_gt)
    have p2 := haxis hxR 1 0 0 0 eT'.ne eO'.ne' e0'.ne' e1'.ne' (if_pos eT') (if_neg eO'.not_gt)
      (if_neg e0'.not_gt) (if_neg e1'.not_gt)
    linarith
  have hk1 : n B.kept = 0 := by
    have eT : thinForm B ν η ((B.shape.keptLeft + η / 4 : ℝ) : ℂ) < 0 := by
      rw [hTx]; exact mul_neg_of_neg_of_pos (hin (by linarith) (by linarith)) (hpos _)
    have eT' : thinForm B ν η ((B.shape.keptRight + η / 4 : ℝ) : ℂ) < 0 := by
      rw [hTx]; exact mul_neg_of_neg_of_pos (hin (by linarith) (by linarith)) (hpos _)
    have eO := (hout ok (x := B.shape.keptLeft + η / 4) (Or.inr (by linarith))).trans_eq
      (hRx _ _ _).symm
    have eO' := (hout ok (x := B.shape.keptRight + η / 4) (Or.inr (by linarith))).trans_eq
      (hRx _ _ _).symm
    have e0 := (hRx _ _ _).trans_lt (hin (a := B.shape.keptLeft) (b := B.shape.keptRight)
      (x := B.shape.keptLeft + η / 4) (by linarith) (by linarith))
    have e0' := (hout kk (x := B.shape.keptRight + η / 4) (Or.inr (by linarith))).trans_eq
      (hRx _ _ _).symm
    have e1 := (hout kl (x := B.shape.keptLeft + η / 4) (Or.inl (by linarith))).trans_eq
      (hRx _ _ _).symm
    have e1' := (hRx _ _ _).trans_lt (hin (a := B.shape.keptLeft + η / 2)
      (b := B.shape.keptRight + η / 2) (x := B.shape.keptRight + η / 4) (by linarith) (by linarith))
    have p1 := haxis hkL 1 0 1 0 eT.ne eO.ne' e0.ne e1.ne' (if_pos eT) (if_neg eO.not_gt)
      (if_pos e0) (if_neg e1.not_gt)
    have p2 := haxis hkR 1 0 0 1 eT'.ne eO'.ne' e0'.ne' e1'.ne (if_pos eT') (if_neg eO'.not_gt)
      (if_neg e0'.not_gt) (if_pos e1')
    simp only [hs1] at p1 p2
    linarith
  funext l
  by_cases hl : l = B.slid ∨ l = B.kept
  · rcases hl with rfl | rfl
    exacts [hs1, hk1]
  · exact hband l hl

end FarFloer.Signs

end
