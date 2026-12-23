/-
Compactness of the pieces of the spaces of rectangles.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBreaking
import Canon.Lemmas.FloerAnalysis.TRI.RectangleLimit
import Canon.Lemmas.FloerAnalysis.TRI.RectanglePieceSetsBounds

/-!
# Compactness of the pieces of rectangles

For heights converging to `h₀` and families over the disc whose coefficients converge, the
rectangles in the piece of level `K` subconverge uniformly on the closed disc to a rectangle of
height `h₀` in the same piece: the bounds give equicontinuity at every point of the disc, the
vertices included, and little energy in small discs gives bounds on all derivatives off them.  So structures for compactness are
asked for on the three domains of the strip cut at bounded times only.

## Main results

* `FloerAnalysis.exists_subseq_pieceRectangle`: compactness of a piece.
-/

open Set Filter Metric Complex Topology
open HeegaardFloer (strip diskExtension stripMap stripInv stripMap_ne_neg_I)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis

variable {X : Type*} [TopologicalSpace X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : X → W} {x y z v : X} {K : ℝ}

/-- Values of converging maps at converging points of the strip converge. -/
theorem tendsto_stripForm_eval {u : ℕ → C(closedBall (0 : ℂ) 1, X)}
    {U : C(closedBall (0 : ℂ) 1, X)} (hU : Tendsto u atTop (𝓝 U)) {q : ℕ → ℝ × ℝ} {q₀ : ℝ × ℝ}
    (hq : ∀ᶠ n in atTop, q n ∈ strip) (hq₀ : q₀ ∈ strip) (hlim : Tendsto q atTop (𝓝 q₀)) :
    Tendsto (fun n => stripForm (u n) (q n)) atTop (𝓝 (stripForm U q₀)) := by
  classical
  have hmem : ∀ q ∈ strip, stripMap (equivRealProdCLM.symm q) ∈ closedBall (0 : ℂ) 1 :=
    fun q hq => StripDisc.stripMap_mem_closedBall (by
      rw [StripDisc.re_equivRealProdCLM_symm]; exact hq.1)
  set ζ : ℕ → closedBall (0 : ℂ) 1 := fun n =>
    if h : q n ∈ strip then ⟨_, hmem _ h⟩ else ⟨_, hmem _ hq₀⟩
  have hζ : Tendsto ζ atTop (𝓝 ⟨_, hmem _ hq₀⟩) := by
    rw [tendsto_subtype_rng]
    have hc : ContinuousAt (fun q : ℝ × ℝ => stripMap (equivRealProdCLM.symm q)) q₀ :=
      (StripDisc.contDiffAt_stripMap (n := 0) (HeegaardFloer.exp_pi_I_mul_add_I_ne_zero
        (by rw [StripDisc.re_equivRealProdCLM_symm]; exact hq₀.1.1)
        (by rw [StripDisc.re_equivRealProdCLM_symm]; exact hq₀.1.2))).continuousAt.comp
        equivRealProdCLM.symm.continuous.continuousAt
    refine (hc.tendsto.comp hlim).congr' (hq.mono fun n hn => ?_)
    simp [ζ, hn]
  rw [StripDisc.stripForm_eq, StripDisc.diskExtension_apply (hmem _ hq₀)]
  refine ((continuous_eval.tendsto (U, (⟨_, hmem _ hq₀⟩ : closedBall (0 : ℂ) 1))).comp
    (hU.prodMk_nhds hζ)).congr' (hq.mono fun n hn => ?_)
  simp only [Function.comp_apply, ζ, dif_pos hn]
  rw [StripDisc.stripForm_eq, StripDisc.diskExtension_apply (hmem _ hn)]

/-- **A piece is closed** under uniform limits of converging heights, given convergence of the
gradient inside. -/
theorem isPieceRectangle_of_tendsto (he : Continuous e) {h : ℕ → ℝ} {h₀ : ℝ}
    (hh₀ : 1 / 5 ≤ h₀) (hlim : Tendsto h atTop (𝓝 h₀))
    {u : ℕ → C(closedBall (0 : ℂ) 1, X)} {U : C(closedBall (0 : ℂ) 1, X)}
    (hU : Tendsto u atTop (𝓝 U)) (hp : ∀ n, IsPieceRectangle e x y z v (h n) K (u n))
    (hsm : ∀ n, ContDiffOn ℝ ∞ (e ∘ stripForm (u n)) (rectangleStrip (h n)))
    (hsmU : ContDiffOn ℝ ∞ (e ∘ stripForm U) (rectangleStrip h₀))
    (hder : ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      Tendsto (fun n => fderiv ℝ (e ∘ stripForm (u n)) q) atTop
        (𝓝 (fderiv ℝ (e ∘ stripForm U) q))) :
    IsPieceRectangle e x y z v h₀ K U := by
  have hC := isSpaced_pair hh₀
  have hexp : Continuous fun w : ℝ × ℝ => K * Real.exp (w.2 / K) := by fun_prop
  have hval : ∀ (c : X) (q : ℕ → ℝ × ℝ) (q₀ : ℝ × ℝ) (b : ℝ), q₀ ∈ strip →
      Tendsto q atTop (𝓝 q₀) → (∀ᶠ n in atTop, q n ∈ strip ∧
        dist (e (stripForm (u n) (q n))) (e c) ≤ b) →
      dist (e (stripForm U q₀)) (e c) ≤ b := fun c q q₀ b hq₀ hq hev =>
    le_of_tendsto (((he.tendsto _).comp (tendsto_stripForm_eval hU (hev.mono fun _ h => h.1) hq₀
      hq)).dist tendsto_const_nhds) (hev.mono fun _ h => h.2)
  have hin : ∀ p ∈ rectangleStrip h₀, ∀ᶠ n in atTop, p ∈ rectangleStrip (h n) := fun p hp' => by
    obtain ⟨hs, hne⟩ := (mem_rectangleStrip (s := p.1) (t := p.2)).1 hp'
    rcases eq_or_ne p.1 0 with h1 | h1
    · exact (hlim.eventually (eventually_ne_nhds (hne h1).2.symm)).mono fun n hn =>
        (mem_rectangleStrip (s := p.1) (t := p.2)).2 ⟨hs, fun _ => ⟨(hne h1).1, hn.symm⟩⟩
    · exact Eventually.of_forall fun n =>
        (mem_rectangleStrip (s := p.1) (t := p.2)).2 ⟨hs, fun h' => absurd h' h1⟩
  -- the two distances at a puncture
  have hcorner : ∀ (c : ℕ → ℝ) (c₀ : ℝ) (q : X), Tendsto c atTop (𝓝 c₀) →
      (∀ n, ∀ w ∈ strip, Real.exp (2 * π * w.2) ≤ 1 / 16 →
        dist (e (stripForm (u n) (holoMap (cornerInv (c n)) w))) (e q) ≤ K * Real.exp (w.2 / K)) →
      ∀ w ∈ strip, Real.exp (2 * π * w.2) ≤ 1 / 16 →
        dist (e (stripForm U (holoMap (cornerInv c₀) w))) (e q) ≤ K * Real.exp (w.2 / K) := by
    intro c c₀ q hc hb w hw hd
    have hmem : ∀ b : ℝ, holoMap (cornerInv b) w ∈ strip := fun b => by
      refine ⟨?_, mem_univ _⟩
      rw [holoMap_cornerInv_eq, Prod.fst_add, add_zero]
      exact (cornerInv_point hw.1 (neg_of_exp_le hd)).1.1.1
    refine hval q (fun n => holoMap (cornerInv (c n)) w) _ _ (hmem _) ?_
      (Eventually.of_forall fun n => ⟨hmem _, hb n w hw hd⟩)
    rw [show (fun n => holoMap (cornerInv (c n)) w) =
        fun n => holoMap (cornerInv 0) w + (0, c n) from funext fun n => holoMap_cornerInv_eq _ w,
      holoMap_cornerInv_eq c₀ w]
    exact tendsto_const_nhds.add (tendsto_const_nhds.prodMk_nhds hc)
  -- the gradient at a puncture
  have hcgrad : ∀ (c : ℕ → ℝ) (c₀ : ℝ), Tendsto c atTop (𝓝 c₀) →
      (∀ n, c n ∈ ({0, h n} : Finset ℝ)) → c₀ ∈ ({0, h₀} : Finset ℝ) →
      ∀ w ∈ strip, Real.exp (2 * π * w.2) ≤ 1 / 16 →
        ‖fderivWithin ℝ (fun q => e (stripForm U (holoMap (cornerInv c₀) q))) strip w‖ ≤
          K * Real.exp (w.2 / K) := by
    intro c c₀ hc hcn hc₀ w hw hdw
    set O : Set (ℝ × ℝ) := strip ∩ {w | Real.exp (2 * π * w.2) < 1 / 12}
    have hO : UniqueDiffOn ℝ O := TR.uniqueDiffOn_strip.inter Punctured.isOpen_deep
    set g : ℝ × ℝ → W := fun q => e (stripForm U (holoMap (cornerInv c₀) q))
    have hgs : ContDiffOn ℝ ∞ g O := fun q hq =>
      ((rectangleStrip_eq h₀ ▸ hsmU) _
        (Punctured.cornerInv_mem hC hc₀ hq.1 hq.2).1).comp q
        (Punctured.contDiffAt_cornerInv (by
          have h' : Real.exp (2 * π * q.2) < 1 :=
            (show Real.exp (2 * π * q.2) < 1 / 12 from hq.2).trans (by norm_num)
          nlinarith [Real.exp_lt_one_iff.1 h', Real.pi_pos])).contDiffWithinAt
        fun r hr => (Punctured.cornerInv_mem hC hc₀ hr.1 hr.2).1
    set A : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Iio (Real.log (1 / 16) / (2 * π))
    have hlog : ∀ t : ℝ, Real.exp (2 * π * t) ≤ 1 / 16 ↔ t ≤ Real.log (1 / 16) / (2 * π) :=
      fun t => by
        rw [← Real.le_log_iff_exp_le (by norm_num), le_div_iff₀ (by positivity : (0 : ℝ) < 2 * π),
          mul_comm t]
    have hAO : ∀ q ∈ A, q ∈ O ∧ Real.exp (2 * π * q.2) ≤ 1 / 16 := fun q hq => by
      have h16 := (hlog q.2).2 hq.2.le
      exact ⟨⟨⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩, h16.trans_lt (by norm_num)⟩, h16⟩
    have hwA : w ∈ closure A := by
      rw [closure_prod_eq, closure_Ioo zero_lt_one.ne, closure_Iio]
      exact ⟨hw.1, (hlog w.2).1 hdw⟩
    have hwO : w ∈ O := ⟨hw, hdw.trans_lt (by norm_num)⟩
    have hcont : ContinuousWithinAt (fun q => ‖fderivWithin ℝ g strip q‖) A w := by
      refine ((((hgs.continuousOn_fderivWithin hO (by simp)).congr fun q hq => ?_).norm) w
        hwO).mono fun q hq => (hAO q hq).1
      exact (fderivWithin_inter (Punctured.isOpen_deep.mem_nhds hq.2)).symm
    refine hcont.closure_le hwA hexp.continuousWithinAt fun q hq => ?_
    obtain ⟨hqO, hq16⟩ := hAO q hq
    have hq0 : q.2 < 0 := neg_of_exp_le hq16
    have hqint : q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨hq.1, mem_univ _⟩
    -- a point of the strip read in the moving coordinates
    set P := holoMap (cornerInv c₀) q
    obtain ⟨hPT, hPc, hPd⟩ := cornerInv_point (Ioo_subset_Icc_self hq.1) hq0
    have hP : P ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
      refine ⟨?_, mem_univ _⟩
      have := mapsTo_cornerInv (c := c₀) (show equivRealProdCLM.symm q ∈ complexStrip by
        show (equivRealProdCLM.symm q).re ∈ Ioo (0 : ℝ) 1
        simpa [equivRealProdCLM_symm_apply] using hq.1)
      simpa [P, holoMap, equivRealProdCLM_apply, complexStrip] using this
    set Q : ℕ → ℝ × ℝ := fun n => cornerCoord (P + (0, -c n))
    have hP0 : P + (0, -c₀) = holoMap (cornerInv 0) q := by
      simp only [P]
      rw [holoMap_cornerInv_eq, add_assoc]
      simp
    have hQ : Tendsto Q atTop (𝓝 q) := by
      have h1 : Tendsto (fun n => P + (0, -c n)) atTop (𝓝 (holoMap (cornerInv 0) q)) :=
        hP0 ▸ tendsto_const_nhds.add (tendsto_const_nhds.prodMk_nhds hc.neg)
      have h2 : ContinuousAt cornerCoord (holoMap (cornerInv 0) q) :=
        (contDiffOn_cornerCoord.continuousOn _ hPT).continuousAt (inter_mem
          (Icc_prod_univ_mem_nhds ⟨by simpa [← hP0] using hP.1, mem_univ _⟩)
          (isClosed_singleton.isOpen_compl.mem_nhds hPT.2))
      have := h2.tendsto.comp h1
      rwa [hPc] at this
    have hback : ∀ n, holoMap (cornerInv (c n)) (Q n) = P := fun n => by
      have hT : P + (0, -c n) ∈ triangleStrip := ⟨⟨by simpa using Ioo_subset_Icc_self hP.1,
        trivial⟩, fun h0 => by
          have := congrArg Prod.fst (mem_singleton_iff.1 h0)
          simp only [Prod.fst_add, add_zero, Prod.fst_zero] at this
          exact hP.1.1.ne' this⟩
      simp only [Q]
      rw [holoMap_cornerInv_eq, cornerInv_cornerCoord hT, add_assoc]
      simp
    have hchain : ∀ (f : ℝ × ℝ → W) (b : ℝ) (r : ℝ × ℝ), r ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
        r.2 < 0 → holoMap (cornerInv b) r = P → DifferentiableAt ℝ f P →
        fderivWithin ℝ (fun s => f (holoMap (cornerInv b) s)) strip r =
          (fderiv ℝ f P).comp (fderiv ℝ (holoMap (cornerInv 0)) r) := by
      intro f b r hr hr0 hrP hf
      rw [fderivWithin_of_mem_nhds (s := strip) (Icc_prod_univ_mem_nhds hr), ← hrP,
        fderiv_fun_comp (x := r) (hrP.symm ▸ hf)
          ((Punctured.contDiffAt_cornerInv (c := b) hr0 (n := ∞)).differentiableAt (by simp))]
      congr 1
      rw [show holoMap (cornerInv b) = fun s => holoMap (cornerInv 0) s + (0, b) from
        funext (holoMap_cornerInv_eq b), fderiv_add_const]
    have hdiff : ∀ (f : ℝ × ℝ → W) (b : ℝ), ContDiffOn ℝ ∞ f (rectangleStrip b) →
        DifferentiableAt ℝ f P := fun f b hf =>
      ((hf.contDiffWithinAt ((mem_rectangleStrip (s := P.1) (t := P.2)).2
        ⟨Ioo_subset_Icc_self hP.1, fun h0 => absurd h0 hP.1.1.ne'⟩)).contDiffAt (mem_of_superset
          ((isOpen_Ioo.prod isOpen_univ).mem_nhds hP) fun r hr =>
            (mem_rectangleStrip (s := r.1) (t := r.2)).2
              ⟨Ioo_subset_Icc_self hr.1, fun h0 => absurd h0 hr.1.1.ne'⟩)).differentiableAt
        (by simp)
    refine le_of_eq_of_le
      (congrArg norm (hchain (e ∘ stripForm U) c₀ q hqint hq0 rfl (hdiff _ _ hsmU))) ?_
    have hI : Tendsto (fun n => (fderiv ℝ (e ∘ stripForm (u n)) P).comp
        (fderiv ℝ (holoMap (cornerInv 0)) (Q n))) atTop
        (𝓝 ((fderiv ℝ (e ∘ stripForm U) P).comp (fderiv ℝ (holoMap (cornerInv 0)) q))) :=
      ((continuous_fst.clm_comp continuous_snd).tendsto
        (fderiv ℝ (e ∘ stripForm U) P, fderiv ℝ (holoMap (cornerInv 0)) q)).comp
        ((hder P hP).prodMk_nhds (((Punctured.contDiffAt_cornerInv (c := 0) hq0
          (n := ∞)).continuousAt_fderiv (by simp)).tendsto.comp hQ))
    refine le_of_tendsto_of_tendsto hI.norm ((hexp.tendsto q).comp hQ) ?_
    have hlt : Real.exp (2 * π * q.2) < 1 / 16 := by
      rw [← Real.lt_log_iff_exp_lt (by norm_num)]
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * π)).1 hq.2
      linarith
    filter_upwards [hQ.eventually ((isOpen_Ioo.prod isOpen_univ).mem_nhds hqint),
      ((by fun_prop : Continuous fun r : ℝ × ℝ => Real.exp (2 * π * r.2)).tendsto q |>.comp
        hQ).eventually_lt_const hlt] with n hn hn16
    have hn0 : (Q n).2 < 0 := neg_of_exp_le hn16.le
    have key := (hp n).norm_fderiv_corner_le _ (hcn n) (Q n)
      ⟨Ioo_subset_Icc_self hn.1, mem_univ _⟩ hn16.le
    exact le_of_eq_of_le (congrArg norm
      (hchain (e ∘ stripForm (u n)) (c n) (Q n) hn hn0 (hback n) (hdiff _ _ (hsm n))).symm) key
  have h00 : ∀ n, (0 : ℝ) ∈ ({0, h n} : Finset ℝ) := fun n => Finset.mem_insert_self _ _
  refine ⟨fun p hp' ht => hval x (fun _ => p) p _ hp'.1 tendsto_const_nhds
      ((hin p hp').mono fun n hn => ⟨hp'.1, (hp n).dist_left_le p hn ht⟩),
    fun p hp' ht => hval v (fun _ => p) p _ hp'.1 tendsto_const_nhds
      ((hin p hp').mono fun n hn => ⟨hp'.1, (hp n).dist_right_le p hn ht⟩),
    fun p hp' hsz => ?_,
    hcorner (fun _ => 0) 0 y tendsto_const_nhds fun n => (hp n).dist_first_le,
    hcorner h h₀ z hlim fun n => (hp n).dist_second_le, fun c hc => ?_⟩
  · set O : Set (ℝ × ℝ) :=
      {q | ∀ c ∈ ({0, h₀} : Finset ℝ), 1 / 512 < cornerSize c (equivRealProdCLM.symm q)}
    have hO : IsOpen O := by
      simp only [O, ofPred_forall]
      exact isOpen_biInter_finset fun c _ =>
        isOpen_lt continuous_const (contDiff_cornerSize c).continuous
    set A : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∩ O
    have hcl : p ∈ closure A := by
      rw [show A = O ∩ Ioo (0 : ℝ) 1 ×ˢ univ from inter_comm _ _]
      refine hO.inter_closure ⟨hsz, ?_⟩
      rw [closure_prod_eq, closure_Ioo zero_lt_one.ne, closure_univ]
      exact hp'.1
    have hAP : ∀ q ∈ A, q ∈ rectangleStrip h₀ := fun q hq =>
      (mem_rectangleStrip (s := q.1) (t := q.2)).2
        ⟨Ioo_subset_Icc_self hq.1.1, fun h0 => absurd h0 hq.1.1.1.ne'⟩
    have hS := rectangleStrip_eq h₀
    have hcont : ContinuousOn (fun q => ‖fderivWithin ℝ (e ∘ stripForm U) strip q‖)
        (rectangleStrip h₀) := by
      rw [hS] at hsmU ⊢
      refine (((hsmU.continuousOn_fderivWithin (Punctured.uniqueDiffOn_puncturedStrip _)
        (by simp))).congr fun q hq => ?_).norm
      exact fderivWithin_of_mem_nhdsWithin (Punctured.puncturedStrip_mem_nhdsWithin hq)
        (TR.uniqueDiffOn_strip q hq.1) ((hsmU.differentiableOn (by simp)) q hq)
    refine ((hcont p hp').mono hAP).closure_le hcl
      (by fun_prop : Continuous fun q : ℝ × ℝ => K * Real.exp (-|q.2| / K)).continuousWithinAt
      fun q hq => ?_
    rw [fderivWithin_of_mem_nhds (s := strip) (Icc_prod_univ_mem_nhds hq.1)]
    refine le_of_tendsto (hder q hq.1).norm ?_
    have hev : ∀ᶠ n in atTop,
        (1 / 512 : ℝ) < cornerSize (h n) (equivRealProdCLM.symm q) := by
      have hc : Continuous fun b : ℝ => cornerSize b (equivRealProdCLM.symm q) := by
        simp only [cornerSize, cornerExp]
        fun_prop
      exact ((hc.tendsto h₀).comp hlim).eventually_const_lt (hq.2 h₀ (by simp))
    filter_upwards [hev] with n hn
    rw [← fderivWithin_of_mem_nhds (s := strip) (Icc_prod_univ_mem_nhds hq.1)]
    refine (hp n).norm_fderiv_le q ((mem_rectangleStrip (s := q.1) (t := q.2)).2
      ⟨Ioo_subset_Icc_self hq.1.1, fun h0 => absurd h0 hq.1.1.1.ne'⟩) fun c hc => ?_
    rcases Finset.mem_insert.1 hc with rfl | hc'
    · exact hq.2 0 (by simp)
    · exact Finset.mem_singleton.1 hc' ▸ hn
  · rcases Finset.mem_insert.1 hc with rfl | hc'
    · exact hcgrad (fun _ => 0) 0 tendsto_const_nhds h00 (by simp)
    · obtain rfl := Finset.mem_singleton.1 hc'
      exact hcgrad h c hlim (fun n => by simp) (by simp)

variable {d : ℕ} [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [CompactSpace X]
  [FiniteDimensional ℝ W] {Ta Tb Tc Td : Set X}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [CompactSpace X] in
/-- The vertices of a rectangle lie on the pairs of edges that meet there. -/
theorem vertices_mem_of_boundaryIn {h : ℝ}
    {J : ℂ → ∀ p : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p}
    {u : C(closedBall (0 : ℂ) 1, X)} (hh : 0 ≤ h)
    (hu : IsHolomorphicRectangle Ta Tb Tc Td h J (diskExtension u))
    (hB : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h)) Ta Tb Tc Td x y z v) u) :
    x ∈ Tb ∩ Ta ∧ y ∈ Tc ∩ Tb ∧ z ∈ Td ∩ Tc ∧ v ∈ Td ∩ Ta := by
  have hval := apply_rectangleVertex hB
  have e0 : u (rectangleVertex h 0) = x := hval 0
  have e3 : u (rectangleVertex h 3) = v := hval 3
  have h0 : diskExtension u (-I) = x ∧ diskExtension u I = v := by
    refine ⟨?_, ?_⟩ <;> rw [StripDisc.diskExtension_apply (by simp)]
    · exact (hB _ (by simp)).1 rfl
    · exact (hB _ (by simp)).2.2.2.1 rfl
  have hy : diskExtension u (stripMap (((0 : ℝ) : ℂ) * I)) = y :=
    (StripDisc.diskExtension_apply (heightPoint 0).2).trans (hval 1)
  have hz : diskExtension u (stripMap ((h : ℂ) * I)) = z :=
    (StripDisc.diskExtension_apply (heightPoint h).2).trans (hval 2)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [← e0]
    exact (hB _ (by simp [rectangleVertex, endVertex])).2.2.2.2.2.1
      (by simp [rectangleVertex, endVertex]) (by simp [rectangleVertex, endVertex])
  · exact h0.1 ▸ hu.edge_right _ (by simp) (by simp)
  · exact hy ▸ hu.edge_middle 0 le_rfl hh
  · exact hy ▸ hu.edge_lower 0 le_rfl
  · exact hz ▸ hu.edge_upper _ le_rfl
  · exact hz ▸ hu.edge_middle _ hh le_rfl
  · rw [← e3]
    exact (hB _ (by simp [rectangleVertex, endVertex])).2.2.2.2.2.2.2
      (by simp [rectangleVertex, endVertex])
      (by simpa [rectangleVertex, endVertex] using (Real.tanh_lt_one _).le)
  · exact h0.2 ▸ hu.edge_right _ (by simp) (by simp)

/-- **Compactness of a piece.**  Holomorphic rectangles of converging heights and families in the
piece of level `K` have a subsequence that converges uniformly to a holomorphic rectangle of the
limit in the same piece. -/
theorem exists_subseq_pieceRectangle (hlow : IsStripTarget (E := Fin d → ℂ) Tb Ta e)
    (hmid : IsStripTarget (E := Fin d → ℂ) Tc Ta e)
    (habove : IsStripTarget (E := Fin d → ℂ) Td Ta e) (hK : 0 < K) {h : ℕ → ℝ} {h₀ : ℝ}
    (hh : ∀ n, 1 / 5 ≤ h n) (hlimh : Tendsto h atTop (𝓝 h₀))
    {J : ℕ → ℂ → ∀ p : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p}
    {J' : ℂ → ∀ p : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p}
    (hJ' : ∀ w ∈ ball (0 : ℂ) 1, ∀ (p : X) (a : TangentSpace 𝓘(ℝ, Fin d → ℂ) p),
      J' w p (J' w p a) = -a)
    (hfamLow : ∀ T : ℝ, IsLocalStructureFamily Tb Ta (lowerDomain ∩ {p | |p.2| < T})
      fun n (q : ℝ × ℝ) => J n (discChart 1 (q.1 + q.2 * I)))
    (hfamMid : ∀ b, 0 < b → b < h₀ → ∀ T : ℝ, ∀ᶠ N in atTop,
      IsLocalStructureFamily Tc Ta (middleDomain b ∩ {p | |p.2| < T})
        fun n (q : ℝ × ℝ) => J (n + N) (discChart 1 (q.1 + q.2 * I)))
    (hfamAbove : ∀ b, h₀ < b → ∀ T : ℝ, ∀ᶠ N in atTop,
      IsLocalStructureFamily Td Ta (aboveDomain b ∩ {p | |p.2| < T})
        fun n (q : ℝ × ℝ) => J (n + N) (discChart 1 (q.1 + q.2 * I)))
    (hcoef : ∀ (p : X), ∀ w ∈ rectangleStrip h₀, ∀ c ∈ (chartAt (Fin d → ℂ) p).target,
      Tendsto (fun q : ℕ × (Fin d → ℂ) => chartCoeff (chartAt (Fin d → ℂ) p)
          (fun r => J q.1 (discChart 1 (r.1 + r.2 * I))) (w, q.2)) (atTop ×ˢ 𝓝 c)
        (𝓝 (chartCoeff (chartAt (Fin d → ℂ) p)
          (fun r => J' (discChart 1 (r.1 + r.2 * I))) (w, c))))
    {u : ℕ → C(closedBall (0 : ℂ) 1, X)}
    (hu : ∀ n, IsHolomorphicRectangle Ta Tb Tc Td (h n) (J n) (diskExtension (u n)))
    (hB : ∀ n, BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h n)) Ta Tb Tc Td x y z v) (u n))
    (hp : ∀ n, IsPieceRectangle e x y z v (h n) K (u n)) :
    ∃ (ψ : ℕ → ℕ) (U : C(closedBall (0 : ℂ) 1, X)), StrictMono ψ ∧
      Tendsto (fun n => u (ψ n)) atTop (𝓝 U) ∧
      BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h₀)) Ta Tb Tc Td x y z v) U ∧
      IsHolomorphicRectangle Ta Tb Tc Td h₀ J' (diskExtension U) ∧
      IsPieceRectangle e x y z v h₀ K U := by
  classical
  have hh₀ : 1 / 5 ≤ h₀ := ge_of_tendsto hlimh (Eventually.of_forall hh)
  have hec := hlow.isClosedEmbedding.continuous
  let : MetricSpace X := hlow.isClosedEmbedding.isEmbedding.comapMetricSpace e
  have hdist : ∀ p q : X, dist p q = dist (e p) (e q) := fun _ _ => rfl
  have hval : ∀ n k, u n (rectangleVertex (h n) k) = ![x, y, z, v] k :=
    fun n => apply_rectangleVertex (hB n)
  have hsm : ∀ n, ContDiffOn ℝ ∞ (e ∘ stripForm (u n)) (rectangleStrip (h n)) := fun n =>
    contMDiffOn_iff_contDiffOn.1 (hlow.contMDiff.comp_contMDiffOn (hu n).contMDiffOn_stripForm)
  -- the bounded pieces
  have hmk : ∀ {T₀ : Set X} {D : Set (ℝ × ℝ)} (N : ℕ),
      IsStripTarget (E := Fin d → ℂ) T₀ Ta e → IsOpen D →
      D ∩ Icc (0 : ℝ) 1 ×ˢ univ ⊆ rectangleStrip h₀ →
      (∀ n, (0 : ℝ × ℝ) ∉ D ∧ ((0, h (n + N)) : ℝ × ℝ) ∉ D) →
      (∀ n, IsStripSolution T₀ Ta (fun p => J (n + N) (discChart 1 (p.1 + p.2 * I))) D
        (cornerForm 1 (diskExtension (u (n + N))))) →
      IsLocalStructureFamily T₀ Ta D
        (fun n (q : ℝ × ℝ) => J (n + N) (discChart 1 (q.1 + q.2 * I))) →
      IsBoundedPiece T₀ Ta e D (fun n p => J (n + N) (discChart 1 (p.1 + p.2 * I)))
        (fun p => J' (discChart 1 (p.1 + p.2 * I)))
        fun n => cornerForm 1 (diskExtension (u (n + N))) :=
    fun {T₀ D} N T hDo hDh hD hsol hfam => ⟨T, hDo, hsol, hfam,
      fun η hη δ hδ => IsPieceRectangle.lintegral_small (fun n => hh _) (fun n => hsm _)
        (fun n => hp _) hK hD hη hδ,
      fun p w hw hwD c hc => (hcoef p w (hDh ⟨hwD, hw⟩) c hc).comp
        (((tendsto_add_atTop_nat N).comp tendsto_fst).prodMk tendsto_snd)⟩
  have hdom : ∀ {D : Set (ℝ × ℝ)}, (∀ t : ℝ, ((0, t) : ℝ × ℝ) ∈ D → t ≠ 0 ∧ t ≠ h₀) →
      D ∩ Icc (0 : ℝ) 1 ×ˢ univ ⊆ rectangleStrip h₀ := fun hD p hp' =>
    (mem_rectangleStrip (s := p.1) (t := p.2)).2 ⟨hp'.2.1, fun h0 => hD p.2 (by
      rw [← h0, Prod.mk.eta]; exact hp'.1)⟩
  have hband : ∀ T : ℝ, IsOpen {p : ℝ × ℝ | |p.2| < T} := fun T =>
    isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
  have hP₁ : ∀ T : ℝ, IsBoundedPiece Tb Ta e (lowerDomain ∩ {p | |p.2| < T})
      (fun n p => J (n + 0) (discChart 1 (p.1 + p.2 * I)))
      (fun p => J' (discChart 1 (p.1 + p.2 * I)))
      fun n => cornerForm 1 (diskExtension (u (n + 0))) := fun T =>
    hmk 0 hlow (isOpen_lowerDomain.inter (hband T)) (hdom fun t ht => by
      have ht' : t < 0 := ht.1.resolve_left (lt_irrefl _)
      exact ⟨ht'.ne, ((ht'.trans_le (by norm_num)).trans_le hh₀ : t < h₀).ne⟩)
    (fun n => ⟨fun h' => by simp [lowerDomain] at h', fun h' => by
      have h2 : h (n + 0) < 0 := h'.1.resolve_left (lt_irrefl _)
      exact (hh (n + 0)).not_gt (h2.trans_le (by norm_num))⟩)
    (fun n => (hu _).isStripSolution_lower.mono (isOpen_lowerDomain.inter (hband T))
      inter_subset_left) (hfamLow T)
  have hP₂ : ∀ b, 0 < b → b < h₀ → ∀ T : ℝ, ∃ N, IsBoundedPiece Tc Ta e
      (middleDomain b ∩ {p | |p.2| < T})
      (fun n p => J (n + N) (discChart 1 (p.1 + p.2 * I)))
      (fun p => J' (discChart 1 (p.1 + p.2 * I)))
      fun n => cornerForm 1 (diskExtension (u (n + N))) := fun b hb0 hb T => by
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hlimh.eventually_const_lt hb)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hfamMid b hb0 hb T)
    have ho := (isOpen_middleDomain b).inter (hband T)
    refine ⟨max N₁ N₂, hmk _ hmid ho (hdom fun t ht => ?_)
      (fun n => ⟨fun h' => by simp [middleDomain] at h', fun h' => ?_⟩)
      (fun n => ((hu _).isStripSolution_middle (hN₁ _ (by omega)).le).mono ho inter_subset_left)
      (hN₂ _ (le_max_right _ _))⟩
    · obtain ⟨t0, t1⟩ := ht.1.resolve_left (lt_irrefl _)
      exact ⟨t0.ne', (t1.trans hb).ne⟩
    · have := hN₁ (n + max N₁ N₂) (by omega)
      have h2 := (h'.1.resolve_left (lt_irrefl _)).2
      simp at h2
      linarith
  have hP₃ : ∀ b, h₀ < b → ∀ T : ℝ, ∃ N, IsBoundedPiece Td Ta e
      (aboveDomain b ∩ {p | |p.2| < T})
      (fun n p => J (n + N) (discChart 1 (p.1 + p.2 * I)))
      (fun p => J' (discChart 1 (p.1 + p.2 * I)))
      fun n => cornerForm 1 (diskExtension (u (n + N))) := fun b hb T => by
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hlimh.eventually_lt_const hb)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hfamAbove b hb T)
    have ho := (isOpen_aboveDomain b).inter (hband T)
    refine ⟨max N₁ N₂, hmk _ habove ho (hdom fun t ht => ?_)
      (fun n => ⟨fun h' => ?_, fun h' => ?_⟩)
      (fun n => ((hu _).isStripSolution_above (hN₁ _ (by omega)).le).mono ho inter_subset_left)
      (hN₂ _ (le_max_right _ _))⟩
    · have ht' : b < t := ht.1.resolve_left (lt_irrefl _)
      exact ⟨(by linarith : 0 < t).ne', (hb.trans ht').ne'⟩
    · have h2 : b < 0 := h'.1.resolve_left (lt_irrefl _)
      exact hh₀.not_gt (hb.trans_le (h2.le.trans (by norm_num)))
    · have := hN₁ (n + max N₁ N₂) (by omega)
      have h2 : b < h (n + max N₁ N₂) := h'.1.resolve_left (lt_irrefl _)
      exact this.not_ge h2.le
  -- equicontinuity at every point of the disc, the vertices included
  have heq : ∀ ζ, ∀ ε > (0 : ℝ), ∃ O ∈ 𝓝 ζ, ∀ᶠ n in atTop, ∀ ξ ∈ O,
      dist (u n ζ) (u n ξ) < ε := by
    intro ζ ε hε
    by_cases hv : ζ ∈ range (rectangleVertex h₀)
    · obtain ⟨k, rfl⟩ := hv
      obtain ⟨O, hO, hOe⟩ := exists_nhds_dist_vertex_lt hh hlimh hK hval hp k (half_pos hε)
      refine ⟨O, hO, hOe.mono fun n hn ξ hξ => ?_⟩
      rw [hdist]
      linarith [hn _ (mem_of_mem_nhds hO), hn ξ hξ,
        dist_triangle_right (e (u n (rectangleVertex h₀ k))) (e (u n ξ)) (e (![x, y, z, v] k))]
    rw [← coe_mem_rectangleCorners] at hv
    have hne : (ζ : ℂ) ∉ ({-I, I} : Set ℂ) := fun h' => hv (pair_subset_rectangleCorners h₀ h')
    have hT := lt_add_one |(stripInv (ζ : ℂ)).im|
    rcases exists_mem_rectangle_domain (mem_closedBall_zero_iff.1 ζ.2) hv with
      hd | ⟨b, hb0, hb, hd⟩ | ⟨b, hb, hd⟩
    · exact eventually_dist_lt_of_piece (N := 0) (hP₁ _) hne ⟨hd, hT⟩ hε
    · obtain ⟨N, hN⟩ := hP₂ b hb0 hb _
      exact eventually_dist_lt_of_piece hN hne ⟨hd, hT⟩ hε
    · obtain ⟨N, hN⟩ := hP₃ b hb _
      exact eventually_dist_lt_of_piece hN hne ⟨hd, hT⟩ hε
  obtain ⟨φ, g, hφ, hg, hgu⟩ := exists_subseq_tendstoLocallyUniformly
    (equicontinuous_of_eventually (f := fun n => ⇑(u n)) (fun n => (u n).continuous) heq)
  set U : C(closedBall (0 : ℂ) 1, X) := ⟨g, hg⟩
  have hU : Tendsto (fun n => u (φ n)) atTop (𝓝 U) :=
    ContinuousMap.tendsto_iff_tendstoUniformly.2
      (tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace.1 hgu)
  have hpt : ∀ ζ, Tendsto (fun n => u (φ n) ζ) atTop (𝓝 (U ζ)) := fun ζ =>
    ((continuous_eval_const ζ).tendsto U).comp hU
  have hlimφ := hlimh.comp hφ.tendsto_atTop
  have hUval : ∀ k, U (rectangleVertex h₀ k) = ![x, y, z, v] k := fun k => by
    have hvc : Tendsto (fun n => rectangleVertex (h (φ n)) k) atTop
        (𝓝 (rectangleVertex h₀ k)) := by
      fin_cases k
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
      · refine tendsto_subtype_rng.2 ?_
        show Tendsto (fun n => stripMap ((h (φ n) : ℂ) * I)) atTop (𝓝 (stripMap ((h₀ : ℂ) * I)))
        exact ((StripDisc.contDiffAt_stripMap (n := 0) (HeegaardFloer.exp_pi_I_mul_add_I_ne_zero
          (by simp) (by simp))).continuousAt.tendsto).comp
          (((continuous_ofReal.tendsto h₀).comp hlimφ).mul_const I)
      · exact tendsto_const_nhds
    refine tendsto_nhds_unique (((continuous_eval.tendsto (U, rectangleVertex h₀ k))).comp
      (hU.prodMk_nhds hvc)) (tendsto_const_nhds.congr fun n => (hval (φ n) k).symm)
  -- the limit solves the equation
  have hpts : ∀ {D : Set (ℝ × ℝ)} (ψ : ℕ → ℕ), (∀ᶠ n in atTop, ψ n = φ n) →
      ∀ p ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      Tendsto (fun n => cornerForm 1 (diskExtension (u (ψ n))) p) atTop
        (𝓝 (cornerForm 1 (diskExtension U) p)) := fun ψ hψ p hp' => by
    simp only [← stripForm_eq_cornerForm]
    exact (tendsto_stripForm_eval hU (Eventually.of_forall fun _ => hp'.2) hp'.2
      tendsto_const_nhds).congr' (hψ.mono fun n hn => by simp only [hn])
  have hsolU : ∀ {T₀ : Set X} {D : Set (ℝ × ℝ)} {N : ℕ},
      IsBoundedPiece T₀ Ta e D (fun n p => J (n + N) (discChart 1 (p.1 + p.2 * I)))
        (fun p => J' (discChart 1 (p.1 + p.2 * I)))
        (fun n => cornerForm 1 (diskExtension (u (n + N)))) →
      IsStripSolution T₀ Ta (fun p => J' (discChart 1 (p.1 + p.2 * I))) D
        (cornerForm 1 (diskExtension U)) := fun {T₀ D N} hP =>
    hP.isStripSolution_limit (φ := fun n => φ n - N)
      ((tendsto_sub_atTop_nat N).comp hφ.tendsto_atTop)
      (hpts (fun n => φ n - N + N)
        ((hφ.tendsto_atTop.eventually_ge_atTop N).mono fun n hn => Nat.sub_add_cancel hn))
  have hx' := vertices_mem_of_boundaryIn (le_trans (by norm_num) (hh 0)) (hu 0) (hB 0)
  have hrect : IsHolomorphicRectangle Ta Tb Tc Td h₀ J' (diskExtension U) :=
    isHolomorphicRectangle_of_limit (lt_of_lt_of_le (by norm_num) hh₀) hlimφ hJ'
      ⟨hlow.isClosed_one, hlow.isClosed_zero, hmid.isClosed_zero, habove.isClosed_zero⟩
      (fun n => hu (φ n)) (fun ζ _ => hpt ζ) (fun k => by
        rw [hUval k]
        fin_cases k
        exacts [hx'.1, hx'.2.1, hx'.2.2.1, hx'.2.2.2])
      fun ζ hζ hv => by
        have hT := lt_add_one |(stripInv ζ).im|
        rcases exists_mem_rectangle_domain hζ hv with hd | ⟨b, hb0, hb, hd⟩ | ⟨b, hb, hd⟩
        · refine ⟨Tb, _, ?_, hsolU (hP₁ (|(stripInv ζ).im| + 1))⟩
          exact ⟨hd, hT⟩
        · obtain ⟨N, hN⟩ := hP₂ b hb0 hb (|(stripInv ζ).im| + 1)
          refine ⟨Tc, _, ?_, hsolU hN⟩
          exact ⟨hd, hT⟩
        · obtain ⟨N, hN⟩ := hP₃ b hb (|(stripInv ζ).im| + 1)
          refine ⟨Td, _, ?_, hsolU hN⟩
          exact ⟨hd, hT⟩
  refine ⟨φ, U, hφ, hU, hrect.boundaryIn hUval hx'.1.1 hx'.2.2.2.1, hrect, ?_⟩
  refine isPieceRectangle_of_tendsto hec hh₀ hlimφ hU (fun n => hp _)
    (fun n => hsm _)
    (contMDiffOn_iff_contDiffOn.1 (hlow.contMDiff.comp_contMDiffOn hrect.contMDiffOn_stripForm))
    fun q hq => ?_
  have hP := hP₁ (|q.2| + 1)
  obtain ⟨C, hC⟩ := hP.exists_bounds
  simp only [stripForm_eq_cornerForm]
  exact (isStripSolution_of_tendsto_bounded hlow
    (J := fun n p => J (φ n) (discChart 1 (p.1 + p.2 * I)))
    (v := fun n => cornerForm 1 (diskExtension (u (φ n))))
    (fun p w hw hwD c hc => (hP.tendsto_coeff p w hw hwD c hc).comp
      ((hφ.tendsto_atTop.comp tendsto_fst).prodMk tendsto_snd))
    hP.isOpen (fun n => hP.solution (φ n))
    (fun r hr k n => hC r hr k (φ n))
    (hpts φ (Eventually.of_forall fun _ => rfl))).2.2 q ⟨⟨Or.inl hq.1.1, (lt_add_one |q.2| :)⟩, hq⟩

end FloerAnalysis
