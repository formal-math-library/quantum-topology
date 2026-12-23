/-
A site for a slide inside an open set of the surface.
-/
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Algorithm.MapIso
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Named
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Regions

/-!
# A site for a slide inside an open set

Let an open set hold two beta circles and the regions on one side of the second, and let a slide
of the map join edges of the two circles on one face.  A site of the slide exists without asking
that all regions be discs, and squeezing it towards the two circles puts it in the open set.

## Main results

* `Sutured.Nice.exists_site_in`.
-/

noncomputable section

open Set Filter Function Topology
open Canon (ManifoldOrientation PreservesOrientation PreservesOrientationAt differential
  squeezeLine squeezeLine_zero abs_squeezeLine_lt)
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem Canon.Floer.Heegaard.Nice
open Canon.Floer.Heegaard.Slide
open scoped Manifold ContDiff

namespace Sutured.Nice

attribute [local implicit_reducible] CurveSystem.CurveFrame.toSquareMap

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ} {H : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S}

/-- The heights of a squeezed site: they stay near `0` up to one and near `3` from two on. -/
def narrowHeight (η y : ℝ) : ℝ := siteHeight η y + 2 * Real.smoothTransition (y - 1)

theorem narrowHeight_of_le {η y : ℝ} (hy : y ≤ 1) : narrowHeight η y = squeezeLine η y := by
  rw [narrowHeight, siteHeight_of_le hy, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem narrowHeight_of_ge {η y : ℝ} (hy : 2 ≤ y) :
    narrowHeight η y = 3 + squeezeLine η (y - 3) := by
  rw [narrowHeight, siteHeight_of_ge hy, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem contDiff_narrowHeight (η : ℝ) : ContDiff ℝ ∞ (narrowHeight η) :=
  (contDiff_siteHeight η).add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))

theorem deriv_narrowHeight_pos {η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 3) (y : ℝ) :
    0 < deriv (narrowHeight η) y := by
  have hs : DifferentiableAt ℝ (fun y => Real.smoothTransition (y - 1)) y :=
    ((Real.smoothTransition.contDiff (n := 1)).comp
      (contDiff_id.sub contDiff_const)).differentiable (by simp) y
  have hmono : Monotone fun y => Real.smoothTransition (y - 1) := fun a b hab =>
    Real.smoothTransition.monotone (by linarith)
  rw [show narrowHeight η = fun y => siteHeight η y + 2 * Real.smoothTransition (y - 1) from rfl,
    deriv_fun_add ((contDiff_siteHeight η).differentiable (by simp) y) (hs.const_mul 2),
    deriv_const_mul _ hs]
  linarith [deriv_siteHeight_pos h0 h1 y, hmono.deriv_nonneg (x := y)]

theorem strictMono_narrowHeight {η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 3) :
    StrictMono (narrowHeight η) :=
  strictMono_of_deriv_pos (deriv_narrowHeight_pos h0 h1)

variable (site : H.SlideSite o)

/-- A squeezed point of the domain of a site is in it. -/
theorem mem_bridgeDomain_narrowHeight {η r : ℝ} (h0 : 0 < η) (h1 : η < 1 / 3) {q : ℝ × ℝ}
    (hq : q ∈ bridgeDomain r) : (q.1, narrowHeight η q.2) ∈ bridgeDomain r := by
  rcases hq with h | h | h
  · exact Or.inl (show narrowHeight η q.2 < 1 by
      rw [narrowHeight_of_le h.le]; linarith [(abs_lt.1 (abs_squeezeLine_lt h0 q.2)).2])
  · exact Or.inr (Or.inl (show 2 < narrowHeight η q.2 by
      rw [narrowHeight_of_ge h.le]; linarith [(abs_lt.1 (abs_squeezeLine_lt h0 (q.2 - 3))).1]))
  · exact Or.inr (Or.inr h)

/-- The squeezed site. -/
def narrowSite {η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 3) : H.SlideSite o :=
  let h : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, narrowHeight η q.2)
  have hs : ContDiff ℝ ∞ h := contDiff_fst.prodMk ((contDiff_narrowHeight η).comp contDiff_snd)
  have hm : ∀ q ∈ bridgeDomain site.width, h q ∈ bridgeDomain site.width := fun _ hq =>
    mem_bridgeDomain_narrowHeight h0 h1 hq
  have hpos : ∀ q ∈ bridgeDomain site.width,
      PreservesOrientationAt (ManifoldOrientation.ofVectorSpace pairOrientation) o
        (site.map ∘ h) q := fun q hq => by
    have hd : HasFDerivAt h ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (deriv (narrowHeight η) q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
      hasFDerivAt_fst.prodMk (((contDiff_narrowHeight η).differentiable (by simp)
        q.2).hasDerivAt.comp_hasFDerivAt q hasFDerivAt_snd)
    have hcomp : differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (site.map ∘ h) q =
        (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) site.map (h q)).comp (fderiv ℝ h q) := by
      rw [← show differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) h q = fderiv ℝ h q from mfderiv_eq_fderiv]
      exact mfderiv_comp q ((site.contMDiffAt _ (hm q hq)).mdifferentiableAt (by simp))
        (hs.contMDiff.mdifferentiableAt (by simp))
    unfold PreservesOrientationAt
    rw [hcomp, hd.fderiv]
    refine PreservesOrientation.comp ?_ (site.preservesOrientationAt _ (hm q hq))
    refine (Canon.preservesOrientation_self_iff_det_pos _ _).2 ?_
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, deriv_narrowHeight_pos h0 h1]
  have hinj := (strictMono_narrowHeight h0 h1).injective
  have e0 : narrowHeight η 0 = 0 := by rw [narrowHeight_of_le zero_le_one, squeezeLine_zero]
  have e3 : narrowHeight η 3 = 3 := by
    rw [narrowHeight_of_ge (by norm_num), sub_self, squeezeLine_zero, add_zero]
  have hh : ∀ x, h (x, 0) = (x, 0) ∧ h (x, 3) = (x, 3) := fun x =>
    ⟨Prod.ext rfl e0, Prod.ext rfl e3⟩
  { site with
    map := site.map ∘ h
    contMDiffAt := fun q hq => (site.contMDiffAt _ (hm q hq)).comp q hs.contMDiff.contMDiffAt
    periodic := fun x y => site.periodic x _
    injective_mod := fun p hp q hq he =>
      (site.injective_mod _ (hm p hp) _ (hm q hq) he).imp_left fun h2 => hinj h2
    bijective_mfderiv := fun q hq => (hpos q hq).bijective
    preservesOrientationAt := hpos
    alpha_iff := fun q hq => by
      simp only [comp_apply, (hh q.1).1, (hh q.1).2, site.alpha_iff _ (hm q hq)]
      rcases hq with hlt | hgt | ⟨n, hn⟩
      · have : narrowHeight η q.2 < 1 := by
          rw [narrowHeight_of_le hlt.le]; linarith [(abs_lt.1 (abs_squeezeLine_lt h0 q.2)).2]
        simp [h, hlt, this, show ¬ 2 < q.2 by linarith, show ¬ 2 < narrowHeight η q.2 by linarith]
      · have : 2 < narrowHeight η q.2 := by
          rw [narrowHeight_of_ge hgt.le]
          linarith [(abs_lt.1 (abs_squeezeLine_lt h0 (q.2 - 3))).1]
        simp [h, hgt, this, show ¬ q.2 < 1 by linarith, show ¬ narrowHeight η q.2 < 1 by linarith]
      · have h0' : site.map (q.1, 0) ∉ H.alphaUnion := fun ha =>
          (site.width_le_of_mem_alpha (b := false) ha n).not_gt hn
        have h3' : site.map (q.1, 3) ∉ H.alphaUnion := fun ha =>
          (site.width_le_of_mem_alpha (b := true) ha n).not_gt hn
        simp [h, h0', h3']
    alpha_notMem := fun x hx => by
      simpa [comp_apply, (hh x).1, (hh x).2] using site.alpha_notMem x hx
    beta_iff := fun q hq => by
      rw [comp_apply, site.beta_iff _ (hm q hq)]
      exact or_congr ⟨fun e => hinj (e.trans e0.symm), fun e => by simp [h, e, e0]⟩
        ⟨fun e => hinj (e.trans e3.symm), fun e => by simp [h, e, e3]⟩
    range_src := by
      simpa [comp_apply, fun x => (hh x).1] using site.range_src
    range_over := by
      simpa [comp_apply, fun x => (hh x).2] using site.range_over
    base_notMem := fun l hl => by
      obtain ⟨q, hq, e⟩ := hl
      exact site.base_notMem l ⟨_, hm q hq, e⟩ }

/-- Near its two lines a site lies in an open set holding the two circles. -/
theorem exists_narrow_height {O : Set S} (hO : IsOpen O) (hsrc : H.beta site.src ⊆ O)
    (hover : H.beta site.over ⊆ O) :
    ∃ η > 0, η < 1 / 3 ∧ ∀ x y : ℝ, |y| < η → site.map (x, y) ∈ O ∧ site.map (x, 3 + y) ∈ O := by
  have key : ∀ c : ℝ, c < 1 ∨ 2 < c → (∀ x, site.map (x, c) ∈ O) →
      ∀ᶠ y in 𝓝 (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1, site.map (x, c + y) ∈ O := fun c hc hcO => by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun x _ => ?_
    have hd : ((x, c) : ℝ × ℝ) ∈ bridgeDomain site.width := hc.imp id Or.inl
    have ht : Tendsto (fun p : ℝ × ℝ => (p.2, c + p.1)) (𝓝 ((0 : ℝ), x)) (𝓝 (x, c)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    exact ht.eventually ((site.contMDiffAt _ hd).continuousAt.preimage_mem_nhds
      (hO.mem_nhds (hcO x)))
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.1
    ((key 0 (Or.inl one_pos) fun x => hsrc site.map_mem_beta_src).and
      (key 3 (Or.inr (by norm_num)) fun x => hover site.map_mem_beta_over))
  refine ⟨min ε (1 / 4), lt_min hε (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    fun x y hy => ?_⟩
  obtain ⟨h1, h2⟩ := he (show dist y 0 < ε by
    rw [Real.dist_0_eq_abs]; exact hy.trans_le (min_le_left _ _))
  have hf : ∀ z, site.map (x, z) = site.map (Int.fract x, z) := fun z => by
    rw [← site.map_add_int (Int.fract x) z ⌊x⌋, Int.fract_add_floor]
  have hx : Int.fract x ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  exact ⟨hf y ▸ by simpa using h1 _ hx, hf (3 + y) ▸ h2 _ hx⟩

variable [T2Space S]

/-- A frame with the bands of the squeezed site keeps the ends, and the squeezed site lies in an
open set holding its two circles and the regions below the second. -/
theorem exists_narrow {F : H.CurveFrame o} {t e : H.Dart} (hte : site.AreEnds F t e) {O : Set S}
    (hO : IsOpen O) (hsrc : H.beta site.src ⊆ O) (hover : H.beta site.over ⊆ O)
    (hbelow : ∀ d, site.IsBelow F d → H.regionSet (dartRegion F.isTransverse d) ⊆ O) :
    ∃ (site' : H.SlideSite o) (G : H.CurveFrame o), site'.src = site.src ∧
      site'.over = site.over ∧ site'.AreEnds G t e ∧
        site'.map '' bridgeDomain site'.width ⊆ O := by
  classical
  obtain ⟨η, h0, h1, hη⟩ := exists_narrow_height site hO hsrc hover
  set site' := narrowSite site h0 h1
  let band : Bool → Fin m → ℝ × ℝ → S
    | true, l => F.band true l
    | false, l => if l = site.src then site'.levelBand 0 else if l = site.over then
        site'.levelBand 3 else F.band false l
  have hcore : ∀ l x, band false l (x, 0) = F.core false l x := fun l x => by
    simp only [band]
    split_ifs with ha hb
    · subst ha
      rw [CurveFrame.core, hte.band_src, site'.levelBand_zero, site.levelBand_zero]
      show site.map (x, narrowHeight η 0) = _
      rw [narrowHeight_of_le zero_le_one, squeezeLine_zero]
    · subst hb
      rw [CurveFrame.core, hte.band_over, site'.levelBand_zero, site.levelBand_zero]
      show site.map (x, narrowHeight η 3) = _
      rw [narrowHeight_of_ge (by norm_num), sub_self, squeezeLine_zero, add_zero]
    · rfl
  let G : H.CurveFrame o :=
    { isTransverse := F.isTransverse
      band := band
      isOrientedBand := fun a l => by
        cases a
        · simp only [band]
          split_ifs
          exacts [site'.isOrientedBand_levelBand (Or.inl (by norm_num)),
            site'.isOrientedBand_levelBand (Or.inr (by norm_num)), F.isOrientedBand false l]
        · exact F.isOrientedBand true l
      range_core := fun a l => by
        cases a
        · exact (congrArg range (funext (hcore l))).trans (F.range_core false l)
        · exact F.range_core true l
      disjoint := F.disjoint }
  have hchange : ∀ l, F.IsTimeChange G false l id true := fun l =>
    { continuous := continuous_id
      strictMono := fun x y h => by simpa using h
      surjective := surjective_id
      core_eq := fun x => hcore l x }
  have hG : site'.AreEnds G t e :=
    { band_src := by simp [G, band, site', narrowSite]
      band_over := by simp [G, band, site', narrowSite, site.src_ne_over.symm]
      onEdge_src := by
        show G.OnEdge false site.src 0 true t
        simpa using (hchange site.src).onEdge hte.onEdge_src
      onEdge_over := by
        show G.OnEdge false site.over 0 false e
        simpa using (hchange site.over).onEdge hte.onEdge_over
      mod_two_src := hte.mod_two_src
      mod_two_over := hte.mod_two_over }
  refine ⟨site', G, rfl, rfl, hG, ?_⟩
  rintro _ ⟨⟨x, y⟩, hq, rfl⟩
  show site.map (x, narrowHeight η y) ∈ O
  rcases le_or_gt y 1 with hy | hy
  · rw [narrowHeight_of_le hy]
    exact (hη x _ (abs_squeezeLine_lt h0 y)).1
  rcases le_or_gt 2 y with hy2 | hy2
  · rw [narrowHeight_of_ge hy2]
    exact (hη x _ (abs_squeezeLine_lt h0 (y - 3))).2
  obtain ⟨n, hn⟩ : ∃ n : ℤ, |x - n| < site.width := by
    rcases hq with h | h | h
    exacts [absurd h hy.not_gt, absurd h hy2.not_gt, h]
  set z := narrowHeight η y
  have hz : ((x, z) : ℝ × ℝ) ∈ bridgeDomain site.width := Or.inr (Or.inr ⟨n, hn⟩)
  have hm := strictMono_narrowHeight h0 h1
  have hz0 : 0 < z := by
    have := hm (show (0 : ℝ) < y by linarith)
    rwa [narrowHeight_of_le zero_le_one, squeezeLine_zero] at this
  have hz3 : z < 3 := by
    have := hm (show y < 3 by linarith)
    rwa [narrowHeight_of_ge (by norm_num : (2 : ℝ) ≤ 3), sub_self, squeezeLine_zero,
      add_zero] at this
  have hc : site.map (x, z) ∈ H.complement := fun h => h.elim
    (site.alpha_notMem_column hz hn) fun hb => by
      rcases (site.beta_iff _ hz).1 hb with h' | h' <;> linarith [show z = _ from h']
  have hne : (F.times false site.over).Nonempty := by
    obtain ⟨-, s, σ, -, -, hs⟩ := hte.onEdge_over
    exact ⟨s, hs.mem_times⟩
  obtain ⟨d, hd, hdz⟩ := site.exists_below_of_mem F hte.hasFootBands hne hz0 hz3
    (Or.inl ⟨n, hn⟩) hc
  exact hbelow d hd hdz

variable {F : H.CurveFrame o}

/-- A slide has a site, for the darts or for the other ends of their edges, as soon as they are
in one region. -/
theorem exists_site (hw : ∀ i, H.base i ∈ H.complement) {t e : H.Dart}
    (h : F.toSquareMap.CanSlide t e)
    (hR : dartRegion F.isTransverse t = dartRegion F.isTransverse e) :
    ∃ (site : H.SlideSite o) (G : H.CurveFrame o) (t' e' : H.Dart),
      (t' = t ∧ e' = e ∨ t' = F.edgeStep false t ∧ e' = F.edgeStep false e) ∧
        (F.sideOf false t).1 = site.src ∧ (F.sideOf false e).1 = site.over ∧
        site.AreEnds G t' e' := by
  obtain ⟨i, tt, σt, v, hdt⟩ := F.exists_dartAt false t
  obtain ⟨j, te, σe, v', hde⟩ := F.exists_dartAt false e
  obtain ⟨u, hu⟩ : ∃ u, F.OnEdge false i u v t :=
    let ⟨_, h1, h2⟩ := (((CurveFrame.tendsto_sgn_mul σt).eventually hdt.eventually_onEdge).and
      (CurveFrame.eventually_sgn_mul_pos σt)).exists
    ⟨_, h1 h2⟩
  obtain ⟨u', hu'⟩ : ∃ u, F.OnEdge false j u v' e :=
    let ⟨_, h1, h2⟩ := (((CurveFrame.tendsto_sgn_mul σe).eventually hde.eventually_onEdge).and
      (CurveFrame.eventually_sgn_mul_pos σe)).exists
    ⟨_, h1 h2⟩
  have hij : i ≠ j := by
    rintro rfl
    obtain rfl | rfl : v' = v ∨ v' = !v := by cases v <;> cases v' <;> simp
    · exact h.notMem_side (true, false)
        ((F.mem_side_toSquareMap_iff (x := t)).2 (hdt.sideOf_eq.trans hde.sideOf_eq.symm))
    · exact h.notMem_side (true, true) ((F.mem_side_toSquareMap_iff (x := H.flipDart false t)).2
        (hdt.flip_side.sideOf_eq.trans hde.sideOf_eq.symm))
  obtain ⟨c, u₁, u₂, hc, hct, hcz, -, hfree, hfree', h0, h1, habove, hbelow⟩ :=
    F.exists_betaChart hij hu.1 hu'.1 hu.dartRegion (hR ▸ hu'.dartRegion) hw
  obtain ⟨σ, τ, e₀, w₀, hb₀, hcore₀, hup₀⟩ := F.exists_siteBand hc hct
    (fun z hz => (hcz z hz).2.2.1) h0 (hfree u₁ right_mem_uIcc) hw
  obtain ⟨σ', τ', e₁, w₁, hb₁, hcore₁, hup₁⟩ := F.exists_siteBand hc hct
    (fun z hz => (hcz z hz).2.2.2.1) h1 (hfree' u₂ right_mem_uIcc) hw
  obtain rfl : σ = v := by
    by_contra hne
    obtain rfl : v = !σ := by cases σ <;> cases v <;> simp_all
    obtain ⟨s, ⟨-, hs1⟩, -, hs2⟩ := (habove.and hup₀).exists
    linarith
  obtain rfl : σ' = !v' := by
    by_contra hne
    obtain rfl : v' = σ' := by cases σ' <;> cases v' <;> simp_all
    obtain ⟨s, ⟨-, hs1⟩, hs2, -⟩ := (hbelow.and hup₁).exists
    linarith
  obtain ⟨site, hsrc, hover, hmap₀, hmap₃⟩ :=
    CurveSystem.exists_site_of_bands (F.disjoint false hij) hc hct hcz hb₀ hb₁
  classical
  let band : Bool → Fin m → ℝ × ℝ → S
    | true, l => F.band true l
    | false, l => if l = i then site.levelBand 0 else if l = j then site.levelBand 3
        else F.band false l
  let G : H.CurveFrame o :=
    { isTransverse := F.isTransverse
      band := band
      isOrientedBand := fun a l => by
        cases a
        · simp only [band]
          split_ifs
          exacts [site.isOrientedBand_levelBand (Or.inl (by norm_num)),
            site.isOrientedBand_levelBand (Or.inr (by norm_num)), F.isOrientedBand false l]
        · exact F.isOrientedBand true l
      range_core := fun a l => by
        cases a
        · simp only [band]
          split_ifs with ha hb
          · subst ha
            simpa [hsrc, circle] using site.range_src
          · subst hb
            simpa [hover, circle] using site.range_over
          · exact F.range_core false l
        · exact F.range_core true l
      disjoint := F.disjoint }
  have hchange : ∀ (l : Fin m) (u₀ : ℝ) (ε : Bool), (∀ x, G.core false l x =
      F.core false l (u₀ + sgn ε * x)) →
      F.IsTimeChange G false l (fun y => sgn ε * (y - u₀)) ε := fun l u₀ ε hl =>
    { continuous := continuous_const.mul (continuous_id.sub continuous_const)
      strictMono := fun x y hxy => by
        simp only [← mul_assoc, Nice.sgn_mul_self, one_mul]
        linarith
      surjective := fun y => ⟨u₀ + sgn ε * y, by
        simp only [add_sub_cancel_left, ← mul_assoc, Nice.sgn_mul_self, one_mul]⟩
      core_eq := fun x => by
        rw [hl, ← mul_assoc, Nice.sgn_mul_self, one_mul, add_sub_cancel] }
  have hGt : G.OnEdge false i 0 true t := by
    simpa using (hchange i u₁ σ fun x => by
      simp [G, band, CurveFrame.core, hmap₀, hcore₀]).onEdge (hu.congr hfree)
  have hGe : G.OnEdge false j 0 false e := by
    simpa using (hchange j u₂ (!v') fun x => by
      simp [G, band, CurveFrame.core, hij.symm, hmap₃, hcore₁]).onEdge (hu'.congr hfree')
  have hbs : G.band false site.src = site.levelBand 0 := by simp [G, band, hsrc]
  have hbo : G.band false site.over = site.levelBand 3 := by simp [G, band, hover, hij.symm]
  have hts : (F.sideOf false t).1 = site.src := by rw [hdt.sideOf_eq, hsrc]
  have hes : (F.sideOf false e).1 = site.over := by rw [hde.sideOf_eq, hover]
  have hpar : (e.2.val % 2 = 1 ↔ t.2.val % 2 = 1) := by simpa using h.parity_eq
  by_cases hodd : t.2.val % 2 = 1
  · exact ⟨site, G, t, e, Or.inl ⟨rfl, rfl⟩, hts, hes, hbs, hbo, hsrc ▸ hGt, hover ▸ hGe, hodd,
      hpar.2 hodd⟩
  · refine ⟨site, G, _, _, Or.inr ⟨rfl, rfl⟩, hts, hes, hbs, hbo, ?_, ?_, ?_, ?_⟩
    · rw [hsrc, CurveFrame.edgeStep_congr F G]; exact hGt.edgeStep
    · rw [hover, CurveFrame.edgeStep_congr F G]; exact hGe.edgeStep
    · have := CurveFrame.edgeStep_mod_two (F := F) false t; omega
    · have := CurveFrame.edgeStep_mod_two (F := F) false e; have := hpar.not.2 hodd; omega

/-- **A site in an open set.**  A slide of the map is, up to isomorphism, named by the ends of a
site in an open set holding the two circles and the regions on the side slid over. -/
theorem exists_site_in (hw : ∀ i, H.base i ∈ H.complement) {t e : H.Dart}
    (h : F.toSquareMap.CanSlide t e) {O : Set S} (hO : IsOpen O)
    (ht : H.beta (F.sideOf false t).1 ⊆ O) (he : H.beta (F.sideOf false e).1 ⊆ O)
    (hside : ∀ x ∈ F.toSquareMap.side e, H.regionSet (dartRegion F.isTransverse x) ⊆ O) :
    ∃ (site : H.SlideSite o) (G : H.CurveFrame o) (t' e' : H.Dart),
      (t' = t ∧ e' = e ∨ t' = F.edgeStep false t ∧ e' = F.edgeStep false e) ∧
        (F.sideOf false t).1 = site.src ∧ (F.sideOf false e).1 = site.over ∧
        site.AreEnds G t' e' ∧ site.map '' bridgeDomain site.width ⊆ O := by
  have hR : ∀ {x y}, F.toSquareMap.SameFace x y →
      dartRegion F.isTransverse x = dartRegion F.isTransverse y := fun hxy => by
    induction hxy with
    | refl => rfl
    | tail _ hs ih =>
      rcases hs with rfl | rfl
      exacts [ih.trans (CurveFrame.dartRegion_edgeStep true _).symm,
        ih.trans (CurveFrame.dartRegion_edgeStep false _).symm]
  obtain ⟨site, G, t', e', hte, hs, ho, hends⟩ := exists_site hw h (hR h.sameFace)
  obtain ⟨site', G', hs', ho', hends', hsub⟩ :=
    exists_narrow site hends hO (hs ▸ ht) (ho ▸ he) fun d hd => by
      have hd' := (SlideSite.mem_side_iff hends).2 hd
      have hd2 : d ∈ F.toSquareMap.side e' :=
        ((CurveFrame.changeIso F G).image_side e' d).1 hd'
      refine hside d ?_
      rcases hte with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact hd2
      · exact SquareMap.side_sB (M := F.toSquareMap) e ▸ hd2
  exact ⟨site', G', t', e', hte, hs.trans hs'.symm, ho.trans ho'.symm, hends', hsub⟩

end Sutured.Nice

end
