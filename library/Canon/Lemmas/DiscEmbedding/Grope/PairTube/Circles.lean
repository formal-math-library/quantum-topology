import Canon.Lemmas.DiscEmbedding.Grope.PairTube.Flat
import Canon.Lemmas.DiscEmbedding.Grope.PairTube.LoopModel

/-!
# The two curves of a tube between opposite double points

A first stage has, for each couple, the circle round the middle of its tube and the circle which
runs along the tube and back between the feet in the first sheet.  Both are framed circles in
which the stages are the zero section, and they cross once: there one is an affine change of the
coordinates of the other.  It is here that the two signs of a couple have to be opposite.

## Main results

* `DiscEmbedding.PairedDiscs.exists_circles`: the two framed circles.
* `DiscEmbedding.PairedDiscs.longitude_eq_tubeMap`: their crossing.
-/

open Set Metric Function Filter Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

namespace PairTube

/-- The points at which a map is smooth and regular into the interior. -/
def regularSet (J : ModelWithCorners ℝ EM HM) (g : ℂ × ℂ → M) : Set (ℂ × ℂ) :=
  {p | ContMDiffAt 𝓘(ℝ, ℂ × ℂ) J ∞ g p ∧ Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J g p) ∧
    g p ∈ J.interior M}

/-- A map which near a point is a regular map read in regular parameters is regular near it. -/
theorem mem_interior_regularSet {f g : ℂ × ℂ → M} {φ : ℂ × ℂ → ℂ × ℂ} {U : Set (ℂ × ℂ)}
    (hU : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) J ∞ f U)
    (hbij : ∀ q ∈ U, Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J f q))
    (hint : ∀ q ∈ U, f q ∈ J.interior M) (hφ : ContDiff ℝ ∞ φ) {p : ℂ × ℂ} (hp : φ p ∈ U)
    (hφ' : Bijective (fderiv ℝ φ p)) (hg : g =ᶠ[𝓝 p] f ∘ φ) :
    p ∈ interior (regularSet J g) := by
  rw [mem_interior_iff_mem_nhds]
  have h1 : ∀ᶠ q in 𝓝 p, φ q ∈ U := hφ.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hp)
  have h2 : ∀ᶠ q in 𝓝 p,
      fderiv ℝ φ q ∈ range ((↑) : ((ℂ × ℂ) ≃L[ℝ] ℂ × ℂ) → (ℂ × ℂ →L[ℝ] ℂ × ℂ)) :=
    (hφ.continuous_fderiv (by simp)).continuousAt.preimage_mem_nhds
      ((ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := ℂ × ℂ) (F := ℂ × ℂ)).mem_nhds
        ⟨(LinearEquiv.ofBijective (fderiv ℝ φ p : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) hφ').toContinuousLinearEquiv,
          rfl⟩)
  filter_upwards [h1, h2, hg.eventuallyEq_nhds] with q hq1 ⟨E, hE⟩ hq3
  have hd := hf.contMDiffAt (hU.mem_nhds hq1)
  refine ⟨(hd.comp q hφ.contMDiff.contMDiffAt).congr_of_eventuallyEq hq3, ?_, ?_⟩
  · rw [hq3.mfderiv_eq, mfderiv_comp q (hd.mdifferentiableAt (by simp))
      (hφ.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    exact (hbij _ hq1).comp (hE ▸ E.bijective)
  · rw [hq3.eq_of_nhds]
    exact hint _ hq1

/-- The place on the loop, measured from the nearest crossing. -/
def offset (x : ℝ) : ℝ := x - round x

theorem offset_add_int (x : ℝ) (n : ℤ) : offset (x + n) = offset x := by
  simp [offset, round_add_intCast]

theorem offset_eq {x : ℝ} {n : ℤ} (h : |x - n| < 1 / 2) : offset x = x - n := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rw [offset, (round_eq_iff (n := n)).2 ⟨by linarith, by linarith⟩]

/-- The parameters on the tube of a point of the loop near the crossing number `n`. -/
def crossing (n : ℤ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (((1 / 2 + p.1.im : ℝ) : ℂ) + ((8 * (p.1.re - n) : ℝ) : ℂ) * I, p.2)

theorem contDiff_crossing (n : ℤ) : ContDiff ℝ ∞ (crossing n) :=
  (((ofRealCLM.contDiff.comp (contDiff_const.add (imCLM.contDiff.comp contDiff_fst))).add
    ((ofRealCLM.contDiff.comp (contDiff_const.mul
      ((reCLM.contDiff.comp contDiff_fst).sub contDiff_const))).mul contDiff_const))).prodMk
    contDiff_snd

theorem bijective_fderiv_crossing (n : ℤ) (p : ℂ × ℂ) : Bijective (fderiv ℝ (crossing n) p) := by
  have h : HasFDerivAt (crossing n) _ p :=
    ((((ofRealCLM.comp (imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))).hasFDerivAt).const_add
      ((1 / 2 : ℝ) : ℂ)).add (((ofRealCLM.comp ((8 : ℝ) • (reCLM.comp
        (ContinuousLinearMap.fst ℝ ℂ ℂ)))).hasFDerivAt.sub_const ((8 * n : ℝ) : ℂ)).mul_const
          I)).prodMk hasFDerivAt_snd |>.congr_of_eventuallyEq (.of_forall fun q => by
      simp [crossing, mul_sub])
  rw [h.fderiv]
  have key : ∀ L : ℂ × ℂ →L[ℝ] ℂ × ℂ, Injective L → Bijective L := fun L hinj =>
    ⟨hinj, (LinearMap.injective_iff_surjective (K := ℝ) (V := ℂ × ℂ)
      (f := (L : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ))).1 hinj⟩
  refine key _ ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
  rw [Prod.ext_iff] at hv
  obtain ⟨h1, h2⟩ := hv
  simp [Complex.ext_iff] at h1
  exact Prod.ext (Complex.ext h1.2 h1.1) (by simpa using h2)

end PairTube

namespace PairedDiscs

open PairTube

variable {ι : Type*} (P : PairedDiscs J M ι) {k k' : (ι × ℂ) × (ι × ℂ)} {ε : ℝ}

/-- The loop along the tube and back: in the tube near the crossings, in the first sheet between
its feet. -/
def loopMap (ε : ℝ) (k : (ι × ℂ) × (ι × ℂ)) (p : ℂ × ℂ) : M :=
  if |offset p.1.re| < 3 / 16 then P.tubeMap ε k (crossing (round p.1.re) p)
  else P.toFun k.1.1 ((k.1.2, 0) +
    loopModel ε P.halfLength (((Int.fract p.1.re : ℝ) : ℂ) + (p.1.im : ℂ) * I, p.2))

theorem loopMap_add (p : ℂ × ℂ) {n : ℂ} (hn : n ∈ circlePeriods) :
    P.loopMap ε k (p.1 + n, p.2) = P.loopMap ε k p := by
  obtain ⟨m, rfl⟩ := mem_circlePeriods.1 hn
  simp [loopMap, offset_add_int, crossing, round_add_intCast, Int.fract_add_intCast]

/-- On both overlaps the tube and the strip in the first sheet agree. -/
theorem tubeMap_crossing_eq (hε : 0 < ε) (hεr : 16 * ε ≤ P.radius) (h : k ∈ P.couples) {n : ℤ}
    {p : ℂ × ℂ} (hw : ‖p.2‖ < P.radius) (hn : |p.1.re - n| ∈ Ioo (1 / 8 : ℝ) (1 / 4)) :
    P.tubeMap ε k (crossing n p) = P.toFun k.1.1 ((k.1.2, 0) +
      loopModel ε P.halfLength (((Int.fract p.1.re : ℝ) : ℂ) + (p.1.im : ℂ) * I, p.2)) := by
  obtain ⟨h1, h2⟩ := hn
  have hsq : (8 * (p.1.re - n)) ^ 2 ≤ 4 := by
    nlinarith [abs_nonneg (p.1.re - n), sq_abs (p.1.re - n)]
  have hρ : ∀ θ : ℝ, ‖polarPoint (ε * (1 + (8 * (p.1.re - n)) ^ 2), θ)‖ < P.radius := fun θ => by
    rw [norm_polarPoint (q := (_, _)) (by positivity)]
    dsimp only
    nlinarith
  have hmap : ∀ b, P.tubeMap ε k (crossing n p) = P.toFun k.2.1
      ((k.2.2, 0) + tubeModel ε P.halfLength (crossing n p)) ∧
      endPair P.halfLength k b ∈ P.pairs ∧ P.sign (endPair P.halfLength k b) = b := fun b =>
    ⟨rfl, P.mem_pairs k h b⟩
  rcases lt_abs.1 h1 with h3 | h3
  · obtain ⟨e, hb, hs⟩ := hmap true
    have hfr : Int.fract p.1.re = p.1.re - n :=
      Int.fract_eq_iff.2 ⟨by linarith, by linarith [(abs_lt.1 h2).2], n, by ring⟩
    rw [e, hfr, tubeModel_of_three_quarters_lt _ _
        (show 3 / 4 < (crossing n p).1.im by simp [crossing]; linarith),
      loopModel_of_le _ _ (by simp; linarith [(abs_lt.1 h2).2])]
    have hp := P.plumbed _ hb (polarPoint (ε * (1 + (8 * (p.1.re - n)) ^ 2), 1 / 2 + p.1.im))
      p.2 (hρ _) hw
    rw [hs] at hp
    simp only [endPair, endShift, sheetFlip, if_true] at hp
    simp only [crossing, Prod.mk_add_mk, zero_add, rightRadius, ← add_assoc]
    simp [mul_sub] at hp ⊢
    exact hp.symm
  · obtain ⟨e, hb, hs⟩ := hmap false
    have hfr : Int.fract p.1.re = p.1.re - n + 1 :=
      Int.fract_eq_iff.2 ⟨by linarith [(abs_lt.1 h2).1], by linarith, n - 1, by push_cast; ring⟩
    rw [e, hfr, tubeModel_of_lt_neg _ _
        (show (crossing n p).1.im < -(3 / 4) by simp [crossing]; linarith),
      loopModel_of_ge _ _ (by simp; linarith [(abs_lt.1 h2).1])]
    have hp := P.plumbed _ hb (polarPoint (ε * (1 + (8 * (p.1.re - n)) ^ 2), -p.1.im)) (-p.2)
      (hρ _) (by rwa [norm_neg])
    rw [hs] at hp
    have hconj : (starRingEnd ℂ) (polarPoint (ε * (1 + (8 * (p.1.re - n)) ^ 2), -p.1.im)) =
        polarPoint (ε * (1 + (8 * (p.1.re - n)) ^ 2), 1 / 2 + p.1.im + 1 / 2) := by
      rw [show 1 / 2 + p.1.im + 1 / 2 = p.1.im + ((1 : ℤ) : ℝ) by push_cast; ring]
      rw [polarPoint, polarPoint, map_mul, conj_ofReal, circlePoint, circlePoint, ← exp_conj]
      congr 1
      rw [exp_eq_exp_iff_exists_int]
      refine ⟨-1, ?_⟩
      simp [Complex.conj_ofNat]
      ring
    simp only [endPair, endShift, sheetFlip, Bool.false_eq_true, if_false, hconj, map_neg] at hp
    simp only [crossing, Prod.mk_add_mk, zero_add, leftRadius, ← add_assoc]
    simp [sub_eq_add_neg] at hp ⊢
    simpa [add_assoc] using hp.symm

theorem loopMap_eq_tube (hε : 0 < ε) (hεr : 16 * ε ≤ P.radius) (h : k ∈ P.couples) {n : ℤ}
    {p : ℂ × ℂ} (hw : ‖p.2‖ < P.radius) (hn : |p.1.re - n| < 1 / 4) :
    P.loopMap ε k p = P.tubeMap ε k (crossing n p) := by
  have ho : offset p.1.re = p.1.re - n := offset_eq (by linarith)
  have hr : round p.1.re = n := by
    rw [offset] at ho
    exact_mod_cast (show (round p.1.re : ℝ) = n by linarith)
  unfold loopMap
  split_ifs with hc
  · rw [hr]
  · exact (P.tubeMap_crossing_eq hε hεr h hw ⟨by rw [ho, not_lt] at hc; linarith, hn⟩).symm

theorem loopMap_eq_sheet (hε : 0 < ε) (hεr : 16 * ε ≤ P.radius) (h : k ∈ P.couples)
    {p : ℂ × ℂ} (hw : ‖p.2‖ < P.radius)
    (hs : Int.fract p.1.re ∈ Ioo (1 / 8 : ℝ) (7 / 8)) :
    P.loopMap ε k p = P.toFun k.1.1 ((k.1.2, 0) +
      loopModel ε P.halfLength (((Int.fract p.1.re : ℝ) : ℂ) + (p.1.im : ℂ) * I, p.2)) := by
  unfold loopMap
  split_ifs with hc
  · refine P.tubeMap_crossing_eq hε hεr h hw ⟨?_, by unfold offset at hc; linarith⟩
    have h1 := round_le p.1.re (round p.1.re)
    have h2 : ∀ m : ℤ, 1 / 8 < |p.1.re - m| := fun m => by
      rw [lt_abs]
      have h3 := Int.floor_add_fract p.1.re
      rcases le_or_gt m ⌊p.1.re⌋ with h4 | h4
      · have : (m : ℝ) ≤ (⌊p.1.re⌋ : ℝ) := by exact_mod_cast h4
        exact Or.inl (by linarith [hs.1])
      · have : (⌊p.1.re⌋ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h4
        exact Or.inr (by linarith [hs.2])
    exact h2 _
  · rfl

theorem halfLength_gt (hεr : 32 * ε ≤ P.radius) (hε : 0 < ε) (h : k ∈ P.couples) :
    26 * ε < P.halfLength := by
  linarith [P.radius_lt_halfLength h]

theorem fract_or_near (x : ℝ) :
    (∃ n : ℤ, |x - n| ≤ 1 / 8) ∨ Int.fract x ∈ Ioo (1 / 8 : ℝ) (7 / 8) := by
  rcases le_or_gt (Int.fract x) (1 / 8) with h1 | h1
  · refine Or.inl ⟨⌊x⌋, ?_⟩
    rwa [Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg x)]
  · rcases le_or_gt (7 / 8) (Int.fract x) with h2 | h2
    · refine Or.inl ⟨⌊x⌋ + 1, ?_⟩
      rw [abs_le]
      push_cast
      constructor <;> linarith [Int.fract_lt_one x, Int.self_sub_floor x]
    · exact Or.inr ⟨h1, h2⟩

theorem loopMap_line_tube (hε : 0 < ε) (hεr : 16 * ε ≤ P.radius) (h : k ∈ P.couples) {n : ℤ}
    {x : ℝ} (hn : |x - n| < 1 / 4) :
    P.loopMap ε k ((x : ℂ), 0) =
      P.tubeMap ε k (((1 / 2 : ℝ) : ℂ) + ((8 * (x - n) : ℝ) : ℂ) * I, 0) := by
  rw [P.loopMap_eq_tube hε hεr h (n := n) (by simpa using P.radius_pos) (by simpa using hn)]
  simp [crossing]

theorem loopMap_line_sheet (hε : 0 < ε) (hεr : 16 * ε ≤ P.radius) (h : k ∈ P.couples) {x : ℝ}
    (hx : Int.fract x ∈ Ioo (1 / 8 : ℝ) (7 / 8)) :
    P.loopMap ε k ((x : ℂ), 0) =
      P.toFun k.1.1 (k.1.2 + ((loopAxis ε P.halfLength (Int.fract x) : ℝ) : ℂ), 0) := by
  rw [P.loopMap_eq_sheet hε hεr h (by simpa using P.radius_pos) (by simpa using hx)]
  simp [loopModel_axis]

/-- The middle line of the way back stays strictly outside the holes. -/
theorem loopAxis_outside (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius) (h : k ∈ P.couples) {s : ℝ}
    (hs : s ∈ Ioo (1 / 8 : ℝ) (7 / 8)) :
    ‖k.1.2 + (loopAxis ε P.halfLength s : ℂ)‖ < 1 ∧ ∀ k' ∈ P.couples, k'.1.1 = k.1.1 → ∀ b,
      2 * ε < ‖k.1.2 + (loopAxis ε P.halfLength s : ℂ) -
        (k'.1.2 + endShift P.halfLength b)‖ := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_loopAxis_lt hε (P.halfLength_gt hεr hε h) hs)
  refine ⟨?_, fun k' h' hi b => ?_⟩
  · refine (norm_add_le _ _).trans_lt ?_
    rw [norm_real, Real.norm_eq_abs]
    linarith [abs_lt.2 (show -P.halfLength < loopAxis ε P.halfLength s ∧
      loopAxis ε P.halfLength s < P.halfLength from ⟨by linarith, by linarith⟩),
      (P.norm_couples k h).1, P.radius_pos]
  · by_cases hk : k' = k
    · subst hk
      refine lt_of_lt_of_le ?_ (abs_re_le_norm _)
      cases b <;> simp [endShift] <;> rw [lt_abs]
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · refine lt_of_lt_of_le ?_ (abs_im_le_norm _)
      have h5 := (P.rows k h k' h').1 hi.symm (Ne.symm hk)
      simp only [sub_im, add_im, ofReal_im, im_endShift, add_zero] at h5 ⊢
      linarith

theorem eventually_fract_eq {x : ℝ} (hx : 0 < Int.fract x) :
    ∀ᶠ q : ℂ × ℂ in 𝓝 ((x : ℂ), 0), Int.fract q.1.re = q.1.re - ⌊x⌋ := by
  have h : ∀ᶠ q : ℂ × ℂ in 𝓝 ((x : ℂ), 0), q.1.re ∈ Ioo (⌊x⌋ : ℝ) (⌊x⌋ + 1) :=
    ((continuous_re.comp continuous_fst).tendsto' _ _ (by simp)).eventually
      (Ioo_mem_nhds (by linarith [Int.self_sub_floor x]) (Int.lt_floor_add_one x))
  filter_upwards [h] with q hq
  exact Int.fract_eq_iff.2 ⟨by linarith [hq.1], by linarith [hq.2], ⌊x⌋, by ring⟩

/-- The loop is regular near its middle line. -/
theorem mem_interior_regularSet_loop (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius)
    (h : k ∈ P.couples) (x : ℝ) :
    ((x : ℂ), (0 : ℂ)) ∈ interior (regularSet J (P.loopMap ε k)) := by
  have h16 : 16 * ε ≤ P.radius := by linarith
  have hw : ∀ᶠ q : ℂ × ℂ in 𝓝 ((x : ℂ), 0), ‖q.2‖ < P.radius :=
    (continuous_snd.norm.tendsto' _ _ norm_zero).eventually_lt_const P.radius_pos
  rcases fract_or_near x with ⟨n, hn⟩ | hx
  · refine mem_interior_regularSet (f := P.tubeMap ε k) (U := P.tubeDomain ε k)
      P.isOpen_tubeDomain P.contMDiffOn_tubeMap
      (fun _ hq => P.bijective_mfderiv_tubeMap hq) (fun _ hq => P.tubeMap_mem_interior hq)
      (contDiff_crossing n) ?_ (bijective_fderiv_crossing n _) ?_
    · simpa [crossing] using P.mk_zero_mem_tubeDomain hε h16 h
        (z := ((1 / 2 : ℝ) : ℂ) + ((8 * (x - n) : ℝ) : ℂ) * I)
        (by simp [abs_mul]; linarith)
    · have h1 : ∀ᶠ q : ℂ × ℂ in 𝓝 ((x : ℂ), 0), |q.1.re - n| < 1 / 4 :=
        ((continuous_abs.comp ((continuous_re.comp continuous_fst).sub continuous_const)).tendsto'
          _ _ rfl).eventually_lt_const (by simp; linarith)
      filter_upwards [hw, h1] with q hq1 hq2
      exact P.loopMap_eq_tube hε h16 h hq1 hq2
  · have hl := P.halfLength_gt hεr hε h
    set φ : ℂ × ℂ → ℂ × ℂ := fun q =>
      (k.1.2, (0 : ℂ)) + loopModel ε P.halfLength (q - ((⌊x⌋ : ℂ), 0))
    have hφ : ContDiff ℝ ∞ φ :=
      contDiff_const.add ((contDiff_loopModel ε P.halfLength).comp (contDiff_id.sub contDiff_const))
    have hx0 : ((x : ℂ), (0 : ℂ)) - ((⌊x⌋ : ℂ), 0) = (((Int.fract x : ℝ) : ℂ), 0) :=
      Prod.ext (Complex.ext (by simp [Int.self_sub_floor]) (by simp)) (by simp)
    refine mem_interior_regularSet (isOpen_ball.prod isOpen_ball) (P.contMDiffOn k.1.1)
      (P.bijective_mfderiv k.1.1) (P.mem_interior k.1.1) hφ ?_ ?_ ?_
    · simp only [φ, hx0, loopModel_axis, Prod.mk_add_mk, add_zero]
      exact P.mk_zero_mem_domain (P.loopAxis_outside hε hεr h hx).1.le
    · rw [fderiv_const_add, fderiv_comp_sub (f := loopModel ε P.halfLength), hx0]
      exact bijective_fderiv_loopModel hε hl ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · have h1 : ∀ᶠ q : ℂ × ℂ in 𝓝 ((x : ℂ), 0), q.1.re - ⌊x⌋ ∈ Ioo (1 / 8 : ℝ) (7 / 8) :=
        (((continuous_re.comp continuous_fst).sub continuous_const).tendsto' _ _
          (by simp [Int.self_sub_floor])).eventually (Ioo_mem_nhds hx.1 hx.2)
      filter_upwards [hw, h1, eventually_fract_eq (by linarith [hx.1] : 0 < Int.fract x)]
        with q hq1 hq2 hq3
      rw [P.loopMap_eq_sheet hε h16 h hq1 (hq3 ▸ hq2), hq3]
      simp only [φ, comp_apply]
      congr 3
      exact Prod.ext (Complex.ext (by simp) (by simp)) (by simp)

/-- The middle line of the loop is embedded. -/
theorem eq_of_loopMap_line (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius) (h : k ∈ P.couples)
    (h' : k' ∈ P.couples) {x y : ℝ}
    (he : P.loopMap ε k ((x : ℂ), 0) = P.loopMap ε k' ((y : ℂ), 0)) :
    k = k' ∧ ∃ m : ℤ, (m : ℝ) = y - x := by
  have h16 : 16 * ε ≤ P.radius := by linarith
  have hmix : ∀ k ∈ P.couples, ∀ k' ∈ P.couples, ∀ (x y : ℝ) (n : ℤ), |x - n| ≤ 1 / 8 →
      Int.fract y ∈ Ioo (1 / 8 : ℝ) (7 / 8) →
      P.loopMap ε k ((x : ℂ), 0) ≠ P.loopMap ε k' ((y : ℂ), 0) :=
    fun k h k' h' x y n hn hy he => by
    rw [P.loopMap_line_tube hε h16 h (n := n) (by linarith),
      P.loopMap_line_sheet hε h16 h' hy] at he
    rcases P.eq_cases_of_tubeCore hε h16 h (by simp [abs_mul]; linarith)
        (mem_closedBall_zero_iff.2 (P.loopAxis_outside hε hεr h' hy).1.le)
        (by simpa using P.radius_pos) he with ⟨-, -, h3⟩ | ⟨b, hm, h2, -⟩
    · have h4 := congrArg norm h3
      rw [norm_zero, norm_tubeFibre hε] at h4
      nlinarith [sq_nonneg (8 * (x - n))]
    · have h4 := (P.loopAxis_outside hε hεr h' hy).2 k h hm.symm b
      rw [h2] at h4
      have h5 : (8 * (x - n)) ^ 2 ≤ 1 := by
        rw [sq_le_one_iff_abs_le_one, abs_mul]
        norm_num
        linarith
      simp at h4
      nlinarith
  rcases fract_or_near x with ⟨n, hn⟩ | hx <;> rcases fract_or_near y with ⟨m, hm⟩ | hy
  · rw [P.loopMap_line_tube hε h16 h (n := n) (by linarith),
      P.loopMap_line_tube hε h16 h' (n := m) (by linarith)] at he
    obtain ⟨hk, hp⟩ := P.eq_of_tube_tube hε h16 h h' (by simp [abs_mul]; linarith)
      (by simp [abs_mul]; linarith) he
    obtain ⟨d, hd⟩ := mem_circlePeriods.1 hp
    have := congrArg Complex.im hd
    simp at this
    exact ⟨hk, m - n, by push_cast; linarith⟩
  · exact absurd he (hmix k h k' h' x y n hn hy)
  · exact absurd he.symm (hmix k' h' k h y x m hm hx)
  · rw [P.loopMap_line_sheet hε h16 h hx, P.loopMap_line_sheet hε h16 h' hy] at he
    obtain ⟨hxin, hxk⟩ := P.loopAxis_outside hε hεr h hx
    obtain ⟨hyin, hyk⟩ := P.loopAxis_outside hε hεr h' hy
    have hr : ‖(0 : ℂ)‖ < P.radius := by simpa using P.radius_pos
    obtain ⟨hi, h2, -⟩ | ⟨pq, hpq, ⟨h1, -, h3, -⟩ | ⟨-, h1, h3, -⟩⟩ := PlumbedDiscs.eq_cases
      (mem_closedBall_zero_iff.2 hxin.le) (mem_closedBall_zero_iff.2 hyin.le) hr hr he
    · obtain rfl : k = k' := by
        by_contra hne
        have h5 := (P.rows k h k' h').1 hi hne
        have h6 := congrArg Complex.im h2
        simp at h6
        simp [h6] at h5
        linarith [P.radius_pos]
      have h4 : Int.fract x = Int.fract y :=
        (strictAntiOn_loopAxis hε (P.halfLength_gt hεr hε h)).injOn (Ioo_subset_Icc_self hx)
          (Ioo_subset_Icc_self hy) (ofReal_injective (add_left_cancel h2))
      obtain ⟨m, hm⟩ := Int.fract_eq_fract.1 h4
      exact ⟨rfl, -m, by push_cast; linarith⟩
    · obtain ⟨k₀, h₀, b, rfl⟩ := P.exists_couple pq hpq
      have h4 := hxk k₀ h₀ h1 b
      simp [h3, endPair, sheetFlip_zero] at h4
      linarith
    · obtain ⟨k₀, h₀, b, rfl⟩ := P.exists_couple pq hpq
      have h4 := hyk k₀ h₀ h1 b
      simp [h3, endPair, sheetFlip_zero] at h4
      linarith

/-- Near its middle line the stages are the zero section of the loop. -/
theorem eventually_loopMap_mem_stages_iff [T2Space M] [IsManifold J ∞ M] (hε : 0 < ε)
    (hεr : 32 * ε ≤ P.radius) (h : k ∈ P.couples) (x : ℝ) :
    ∀ᶠ q in 𝓝 ((x : ℂ), (0 : ℂ)), P.loopMap ε k q ∈ ⋃ j, P.stage ε j ↔ q.2 = 0 := by
  have h16 : 16 * ε ≤ P.radius := by linarith
  have hw : ∀ᶠ q : ℂ × ℂ in 𝓝 ((x : ℂ), 0), ‖q.2‖ < P.radius :=
    (continuous_snd.norm.tendsto' _ _ norm_zero).eventually_lt_const P.radius_pos
  rcases fract_or_near x with ⟨n, hn⟩ | hx
  · have h1 : ∀ᶠ q : ℂ × ℂ in 𝓝 ((x : ℂ), 0), |q.1.re - n| < 1 / 4 :=
      ((continuous_abs.comp ((continuous_re.comp continuous_fst).sub continuous_const)).tendsto'
        _ _ rfl).eventually_lt_const (by simp; linarith)
    have hT : Tendsto (crossing n) (𝓝 ((x : ℂ), 0))
        (𝓝 (((1 / 2 : ℝ) : ℂ) + ((8 * (x - n) : ℝ) : ℂ) * I, 0)) :=
      (contDiff_crossing n).continuous.tendsto' _ _ (by simp [crossing])
    have h2 := hT.eventually (P.eventually_tubeMap_mem_stages_iff hε h16 h
      (z₀ := ((1 / 2 : ℝ) : ℂ) + ((8 * (x - n) : ℝ) : ℂ) * I) (by simp [abs_mul]; linarith))
    filter_upwards [hw, h1, h2] with q hq1 hq2 hq3
    rw [P.loopMap_eq_tube hε h16 h hq1 hq2]
    exact hq3
  · set φ : ℂ × ℂ → ℂ × ℂ := fun q =>
      (k.1.2, (0 : ℂ)) + loopModel ε P.halfLength (q - ((⌊x⌋ : ℂ), 0))
    have hT : Tendsto φ (𝓝 ((x : ℂ), 0))
        (𝓝 (k.1.2 + ((loopAxis ε P.halfLength (Int.fract x) : ℝ) : ℂ), 0)) := by
      have hc : Continuous φ := continuous_const.add
        ((contDiff_loopModel ε P.halfLength).continuous.comp (continuous_id.sub continuous_const))
      refine hc.tendsto' _ _ ?_
      simp only [φ]
      rw [show ((x : ℂ), (0 : ℂ)) - ((⌊x⌋ : ℂ), 0) = (((Int.fract x : ℝ) : ℂ), 0) from
        Prod.ext (Complex.ext (by simp [Int.self_sub_floor]) (by simp)) (by simp), loopModel_axis]
      simp
    have h2 := hT.eventually (P.eventually_mem_stages_iff hε h16
      (P.loopAxis_outside hε hεr h hx).1 (P.loopAxis_outside hε hεr h hx).2)
    have h1 : ∀ᶠ q : ℂ × ℂ in 𝓝 ((x : ℂ), 0), q.1.re - ⌊x⌋ ∈ Ioo (1 / 8 : ℝ) (7 / 8) :=
      (((continuous_re.comp continuous_fst).sub continuous_const).tendsto' _ _
        (by simp [Int.self_sub_floor])).eventually (Ioo_mem_nhds hx.1 hx.2)
    filter_upwards [hw, h1, h2, eventually_fract_eq (by linarith [hx.1] : 0 < Int.fract x)]
      with q hq1 hq2 hq3 hq4
    have he : φ q = (k.1.2, 0) + loopModel ε P.halfLength
        (((Int.fract q.1.re : ℝ) : ℂ) + (q.1.im : ℂ) * I, q.2) := by
      rw [hq4]
      simp only [φ]
      congr 2
      exact Prod.ext (Complex.ext (by simp) (by simp)) (by simp)
    rw [he] at hq3
    rw [P.loopMap_eq_sheet hε h16 h hq1 (hq4 ▸ hq2), hq3]
    simp [loopModel, Complex.exp_ne_zero]

/-- The circle round the middle of the tube of a couple. -/
def meridian (ε δ : ℝ) (k : (ι × ℂ) × (ι × ℂ)) : ℂ × ℂ → M :=
  bandCircle (P.tubeMap ε k) δ δ

/-- The circle along the tube of a couple and back in the first sheet. -/
def longitude (ε δ : ℝ) (k : (ι × ℂ) × (ι × ℂ)) : ℂ × ℂ → M :=
  bandCircle (P.loopMap ε k) δ δ

/-- **The two circles of a couple.** For all small `δ` both are framed circles in which the stages
are the zero section. -/
theorem exists_circles [T2Space M] [IsManifold J ∞ M] (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius)
    (h : k ∈ P.couples) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ →
      (IsTube J circlePeriods (P.meridian ε δ k) ∧
        ∀ p, P.meridian ε δ k p ∈ ⋃ j, P.stage ε j ↔ p.2 = 0) ∧
      IsTube J circlePeriods (P.longitude ε δ k) ∧
        ∀ p, P.longitude ε δ k p ∈ ⋃ j, P.stage ε j ↔ p.2 = 0 := by
  have h16 : 16 * ε ≤ P.radius := by linarith
  set O : Set (ℂ × ℂ) := interior (regularSet J (P.loopMap ε k)) with hO
  have hperO : ∀ {S : Set (ℂ × ℂ)}, (∀ q ∈ S, ∀ n ∈ circlePeriods, (q.1 + n, q.2) ∈ S) →
      ∀ p ∈ interior S, ∀ n ∈ circlePeriods, (p.1 + n, p.2) ∈ interior S :=
    fun {S} hS p hp n hn => by
    rw [mem_interior_iff_mem_nhds] at hp ⊢
    have hT : Tendsto (fun q : ℂ × ℂ => (q.1 - n, q.2)) (𝓝 (p.1 + n, p.2)) (𝓝 p) :=
      ((continuous_fst.sub continuous_const).prodMk continuous_snd).tendsto' _ _ (by simp)
    filter_upwards [hT hp] with q hq
    have := hS _ hq n hn
    rwa [sub_add_cancel] at this
  have hreg : ∀ q ∈ regularSet J (P.loopMap ε k), ∀ n ∈ circlePeriods,
      (q.1 + n, q.2) ∈ regularSet J (P.loopMap ε k) := fun q hq n hn => by
    have hg : P.loopMap ε k = P.loopMap ε k ∘ fun y => y - (n, 0) := funext fun y => by
      have := P.loopMap_add (ε := ε) (k := k) (y - (n, 0)) hn
      simp only [Prod.fst_sub, Prod.snd_sub, sub_add_cancel, sub_zero] at this
      exact this
    have e : (q.1 + n, q.2) - (n, (0 : ℂ)) = q := Prod.ext (by simp) (by simp)
    have hd : ContDiff ℝ ∞ fun y : ℂ × ℂ => y - (n, 0) := contDiff_id.sub contDiff_const
    refine ⟨?_, ?_, ?_⟩
    · rw [hg]
      exact ContMDiffAt.comp (g := P.loopMap ε k) (q.1 + n, q.2) (e.symm ▸ hq.1)
        hd.contMDiff.contMDiffAt
    · rw [hg, mfderiv_comp (q.1 + n, q.2) (e.symm ▸ hq.1.mdifferentiableAt (by simp))
        (hd.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, fderiv_sub_const,
        fderiv_fun_id]
      exact (e.symm ▸ hq.2.1).comp bijective_id
    · rw [show P.loopMap ε k (q.1 + n, q.2) = P.loopMap ε k q from P.loopMap_add q hn]
      exact hq.2.2
  have hline : ∀ z : ℂ, z.im ∈ Icc (0 : ℝ) 0 → z = (z.re : ℂ) := fun z hz =>
    Complex.ext (by simp) (by simp; linarith [hz.1, hz.2])
  obtain ⟨η₁, hη₁, hsub₁, hinj₁⟩ := exists_band_injective (R := P.loopMap ε k) isOpen_interior
    (fun p hp => (interior_subset hp).1.contMDiffWithinAt) (fun p hp => (interior_subset hp).2.1)
    (hperO hreg) (fun p _ hn => P.loopMap_add p hn)
    (fun z hz => hline z hz ▸ P.mem_interior_regularSet_loop hε hεr h z.re)
    (fun z z' hz hz' he => by
      rw [hline z hz, hline z' hz'] at he ⊢
      obtain ⟨-, m, hm⟩ := P.eq_of_loopMap_line hε hεr h h he
      exact mem_circlePeriods.2 ⟨m, by exact_mod_cast hm⟩)
    le_rfl
  obtain ⟨η₂, hη₂, hsub₂, hinj₂⟩ := P.exists_band_tubeMap hε h16 h
  have hper₁ : ∀ q ∈ {q | P.loopMap ε k q ∈ ⋃ j, P.stage ε j ↔ q.2 = 0}, ∀ n ∈ circlePeriods,
      (q.1 + n, q.2) ∈ {q | P.loopMap ε k q ∈ ⋃ j, P.stage ε j ↔ q.2 = 0} := fun q hq n hn => by
    simpa [P.loopMap_add q hn] using hq
  have hper₂ : ∀ q ∈ {q | P.tubeMap ε k q ∈ ⋃ j, P.stage ε j ↔ q.2 = 0}, ∀ n ∈ circlePeriods,
      (q.1 + n, q.2) ∈ {q | P.tubeMap ε k q ∈ ⋃ j, P.stage ε j ↔ q.2 = 0} := fun q hq n hn => by
    simpa [P.tubeMap_add q hn] using hq
  obtain ⟨η₃, hη₃, hsub₃⟩ := exists_band_subset isOpen_interior (hperO hper₁)
    (a := 0) (b := 0) (fun z hz => hline z hz ▸ mem_interior_iff_mem_nhds.2
      (P.eventually_loopMap_mem_stages_iff hε hεr h z.re)) le_rfl
  obtain ⟨η₄, hη₄, hsub₄⟩ := exists_band_subset isOpen_interior (hperO hper₂)
    (a := 0) (b := 0) (fun z hz => mem_interior_iff_mem_nhds.2
      (P.eventually_tubeMap_mem_stages_iff hε h16 h (by
        rw [abs_le]; constructor <;> linarith [hz.1, hz.2]))) le_rfl
  refine ⟨min (min η₁ η₂) (min η₃ η₄), lt_min (lt_min hη₁ hη₂) (lt_min hη₃ hη₄),
    fun δ hδ hδle => ?_⟩
  simp only [le_min_iff] at hδle
  obtain ⟨⟨d1, d2⟩, d3, d4⟩ := hδle
  have hband : ∀ {a b η : ℝ}, a ≤ 0 → 0 ≤ b → δ ≤ η → ∀ p : ℂ × ℂ, |p.1.im| < δ → ‖p.2‖ < δ →
      p ∈ band a b η := fun ha hb hη p h1 h2 => by
    obtain ⟨h3, h4⟩ := abs_lt.1 h1
    exact ⟨⟨by linarith, by linarith⟩, h2.trans_le hη⟩
  have hsq : ∀ p : ℂ × ℂ,
      |((p.1.re : ℂ) + OpenPartialHomeomorph.univBall (0 : ℝ) δ p.1.im * I).im| < δ ∧
        ‖OpenPartialHomeomorph.univBall (0 : ℂ) δ p.2‖ < δ := fun p =>
    ⟨by simpa using univBall_mem_ball (0 : ℝ) hδ p.1.im,
      by simpa using univBall_mem_ball (0 : ℂ) hδ p.2⟩
  have hzero : ∀ v : ℂ, OpenPartialHomeomorph.univBall (0 : ℂ) δ v = 0 ↔ v = 0 := fun v =>
    ⟨fun hv => univBall_injective _ _
      (hv.trans (OpenPartialHomeomorph.univBall_apply_zero _ _).symm),
      fun hv => by rw [hv, OpenPartialHomeomorph.univBall_apply_zero]⟩
  refine ⟨⟨isTube_bandCircle hδ hδ P.isOpen_tubeDomain P.contMDiffOn_tubeMap
      (fun _ hp => P.bijective_mfderiv_tubeMap hp) (fun _ hp => P.tubeMap_mem_interior hp)
      (fun p h1 h2 => hsub₂ (hband (by norm_num) (by norm_num) d2 p h1 h2))
      (fun p q h1 h2 h3 h4 => hinj₂ p (hband (by norm_num) (by norm_num) d2 p h1 h2) q
        (hband (by norm_num) (by norm_num) d2 q h3 h4)),
    fun p => ?_⟩, isTube_bandCircle hδ hδ isOpen_interior
      (fun p hp => (interior_subset hp).1.contMDiffWithinAt) (fun p hp => (interior_subset hp).2.1)
      (fun p hp => (interior_subset hp).2.2)
      (fun p h1 h2 => hsub₁ (hband le_rfl le_rfl d1 p h1 h2))
      (fun p q h1 h2 h3 h4 => hinj₁ p (hband le_rfl le_rfl d1 p h1 h2) q
        (hband le_rfl le_rfl d1 q h3 h4)), fun p => ?_⟩
  · exact (interior_subset (hsub₄ (hband le_rfl le_rfl d4 _ (hsq p).1 (hsq p).2))).trans
      (hzero p.2)
  · exact (interior_subset (hsub₃ (hband le_rfl le_rfl d3 _ (hsq p).1 (hsq p).2))).trans
      (hzero p.2)

/-- **The crossing.** Near its crossing number `0` the longitude is the tube of the couple in
coordinates turned by a quarter: across the longitude is along the meridian. -/
theorem longitude_eq_tubeMap (hε : 0 < ε) (hεr : 16 * ε ≤ P.radius) (h : k ∈ P.couples) {δ : ℝ}
    (hδ : 0 < δ) (hδr : δ ≤ P.radius) {p : ℂ × ℂ} (hp : |p.1.re| < 1 / 4) :
    P.longitude ε δ k p = P.tubeMap ε k
      (((1 / 2 + OpenPartialHomeomorph.univBall (0 : ℝ) δ p.1.im : ℝ) : ℂ) +
        ((8 * p.1.re : ℝ) : ℂ) * I, OpenPartialHomeomorph.univBall (0 : ℂ) δ p.2) := by
  have hw : ‖OpenPartialHomeomorph.univBall (0 : ℂ) δ p.2‖ < P.radius :=
    (show ‖_‖ < δ by simpa using univBall_mem_ball (0 : ℂ) hδ p.2).trans_le hδr
  rw [longitude, bandCircle, P.loopMap_eq_tube hε hεr h (n := 0) hw (by simpa using hp)]
  simp [crossing]

/-- A line along a tube near its middle meets the middle line of a loop only where the loop
crosses it, and only for one couple. -/
theorem eq_of_meridian_longitude (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius) (h : k ∈ P.couples)
    (h' : k' ∈ P.couples) {δ b : ℝ} (hδ : 0 < δ) (hδr : δ ≤ P.radius) {z : ℂ}
    (he : P.meridian ε δ k (z, 0) = P.longitude ε δ k' ((b : ℂ), 0)) :
    k = k' ∧ (∃ n : ℤ, (n : ℝ) = z.re - 1 / 2) ∧
      ∃ n : ℤ, 8 * (b - n) = OpenPartialHomeomorph.univBall (0 : ℝ) δ z.im := by
  have h16 : 16 * ε ≤ P.radius := by linarith
  have hr1 : P.radius < 1 := by
    linarith [(P.norm_couples k h).1, norm_nonneg k.1.2, P.halfLength_pos]
  have hball : |OpenPartialHomeomorph.univBall (0 : ℝ) δ z.im| ≤ 1 := by
    have : |OpenPartialHomeomorph.univBall (0 : ℝ) δ z.im| < δ := by
      simpa using univBall_mem_ball (0 : ℝ) hδ z.im
    linarith
  have hsq : OpenPartialHomeomorph.univBall (0 : ℝ) δ z.im ^ 2 ≤ 1 := by
    rwa [sq_le_one_iff_abs_le_one]
  simp [meridian, longitude, bandCircle, OpenPartialHomeomorph.univBall_apply_zero] at he
  rcases fract_or_near b with ⟨n, hn⟩ | hb
  · rw [P.loopMap_line_tube hε h16 h' (n := n) (by linarith)] at he
    obtain ⟨hk, hp⟩ := P.eq_of_tube_tube hε h16 h h' (by simp; linarith)
      (by simp [abs_mul]; linarith) he
    obtain ⟨m, hm⟩ := mem_circlePeriods.1 hp
    have h1 := congrArg Complex.re hm
    have h2 := congrArg Complex.im hm
    simp at h1 h2
    exact ⟨hk, ⟨-m, by push_cast; linarith⟩, n, by linarith⟩
  · rw [P.loopMap_line_sheet hε h16 h' hb] at he
    exfalso
    obtain ⟨hin, hout⟩ := P.loopAxis_outside hε hεr h' hb
    rcases P.eq_cases_of_tubeCore hε h16 h (by simp; linarith)
        (mem_closedBall_zero_iff.2 hin.le) (by simpa using P.radius_pos) he with
      ⟨-, -, h3⟩ | ⟨c, hc, h2, -⟩
    · have h4 := congrArg norm h3
      rw [norm_zero, norm_tubeFibre hε] at h4
      simp at h4
      rcases h4 with h4 | h4 <;>
        nlinarith [sq_nonneg (OpenPartialHomeomorph.univBall (0 : ℝ) δ z.im)]
    · have h4 := hout k h hc.symm c
      rw [h2] at h4
      simp at h4
      nlinarith

end PairedDiscs

end DiscEmbedding
