import Canon.Lemmas.DiscEmbedding.Good.CollarPhase
import Canon.Lemmas.DiscEmbedding.Grope.DualToriCrossing
import Canon.Lemmas.DiscEmbedding.Grope.PairTube.Circles

/-!
# Dual tori of the children of a first stage

A disc which leaves a first stage along the circle round a tube meets the normal circle tori over
the circle along the tube once, in its collar, and the other way round.  So discs on either kind of
circle of different couples have dual tori, whatever else has been built away from the circles of
the other kind, as soon as the pushed loops of these are null-homotopic.  The loops along the
tubes may be replaced by parallels at small heights.  The collars may be turned by band phases,
which are `1` near the crossings.

## Main results

* `DiscEmbedding.PairedDiscs.eventually_parallel_longitude`: parallels of the loops.
* `DiscEmbedding.PairedDiscs.exists_dualTori_meridian`: for discs on the circles round the tubes.
* `DiscEmbedding.PairedDiscs.exists_dualTori_longitude`: for discs on the circles along them.
-/

open Set Metric Function Complex Filter
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- A tube with its first coordinate shifted is a tube. -/
theorem IsTube.translate {Λ : AddSubgroup ℂ} {R : ℂ × ℂ → M} (h : IsTube J Λ R) (c : ℂ) :
    IsTube J Λ fun p => R (c + p.1, p.2) := by
  refine isTube_comp (φ := fun p => (c + p.1, p.2)) isOpen_univ h.contMDiff.contMDiffOn
    (fun p _ => h.bijective_mfderiv p) (fun p _ => h.mem_interior p)
    ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)
    (fun p => ⟨(ContinuousLinearMap.fst ℝ ℂ ℂ).prod (ContinuousLinearMap.snd ℝ ℂ ℂ),
      ((hasFDerivAt_fst (p := p)).const_add c).prodMk hasFDerivAt_snd,
      fun _ _ e => Prod.ext (Prod.ext_iff.1 e).1 (Prod.ext_iff.1 e).2⟩)
    (fun _ => mem_univ _) fun p q => ?_
  rw [h.eq_iff]
  simp

/-- A framed circle with the coordinate across it reversed is a framed circle. -/
theorem IsTube.conj_fst {R : ℂ × ℂ → M} (h : IsTube J circlePeriods R) :
    IsTube J circlePeriods fun p => R (conj p.1, p.2) := by
  refine isTube_comp (φ := fun p => (conj p.1, p.2)) isOpen_univ h.contMDiff.contMDiffOn
    (fun p _ => h.bijective_mfderiv p) (fun p _ => h.mem_interior p)
    ((conjCLE.contDiff.comp contDiff_fst).prodMk contDiff_snd)
    (fun p => ⟨((conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
        (ContinuousLinearMap.snd ℝ ℂ ℂ),
      (conjCLE.hasFDerivAt.comp p hasFDerivAt_fst).prodMk hasFDerivAt_snd,
      fun _ _ e => Prod.ext (conjCLE.injective (Prod.ext_iff.1 e).1) (Prod.ext_iff.1 e).2⟩)
    (fun _ => mem_univ _) fun p q => ?_
  rw [h.eq_iff, mem_circlePeriods, mem_circlePeriods]
  refine and_congr_right fun _ => exists_congr fun n => ?_
  constructor <;> intro hn <;> simpa using congrArg (starRingEnd ℂ) hn

/-- Near a compact family of circles in a surface which miss a closed set, that set does not
matter: the circles stay the zero section. -/
theorem exists_flat_union {κ : Type*} [Finite κ] {B : κ → ℂ × ℂ → M}
    (hB : ∀ i, IsTube J circlePeriods (B i)) {S Z : Set M} (hZ : IsClosed Z)
    (hS : ∀ i p, B i p ∈ S ↔ p.2 = 0) (hline : ∀ i (s : ℝ), B i ((s : ℂ), 0) ∉ Z) :
    ∃ r > (0 : ℝ), ∀ i, ∀ z w : ℂ, |z.im| < r → ‖w‖ < r → (B i (z, w) ∈ Z ∪ S ↔ w = 0) := by
  have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, ∀ z w : ℂ, |z.im| < r → ‖w‖ < r → B i (z, w) ∈ Zᶜ :=
    eventually_all.2 fun i => (hB i).eventually_mem hZ.isOpen_compl (hline i)
  obtain ⟨r, hr, hr0⟩ := (h.and self_mem_nhdsWithin).exists
  refine ⟨r, hr0, fun i z w hz hw => ⟨fun hm => ?_, fun hw0 => Or.inr ((hS i (z, w)).2 hw0)⟩⟩
  exact (hS i (z, w)).1 (hm.resolve_left (hr i z w hz hw))

/-- Turning a framed circle by a band phase leaves a framed circle. -/
theorem IsTube.bandTurn {R : ℂ × ℂ → M} (h : IsTube J circlePeriods R) (j : ℤ) :
    IsTube J circlePeriods fun p => R (p.1, bandPhase j p.1.re * p.2) :=
  h.phase (e := fun z => bandPhase j z.re) ((contDiff_bandPhase j).comp reCLM.contDiff)
    (fun z => norm_ne_zero_iff.1 (by simp [norm_bandPhase])) fun z l hl => by
      obtain ⟨n, rfl⟩ := mem_circlePeriods.1 hl
      simp [bandPhase_add_int]

/-- The band into which a framed circle is squeezed is no wider than the line. -/
theorem abs_univBall_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (t : ℝ) :
    |OpenPartialHomeomorph.univBall (0 : ℝ) δ t| ≤ |t| := by
  have h1 : (1 : ℝ) ≤ √(1 + t ^ 2) := Real.one_le_sqrt.2 (by nlinarith)
  have h2 : 0 ≤ (√(1 + t ^ 2))⁻¹ ∧ (√(1 + t ^ 2))⁻¹ ≤ 1 :=
    ⟨by positivity, inv_le_one_of_one_le₀ h1⟩
  simp [OpenPartialHomeomorph.univBall, OpenPartialHomeomorph.unitBallBall,
    OpenPartialHomeomorph.univUnitBall, hδ, abs_mul, abs_of_pos hδ]
  rw [← mul_assoc]
  refine mul_le_of_le_one_left (abs_nonneg t) ?_
  exact mul_le_one₀ hδ1 (inv_nonneg.2 (abs_nonneg _))
    (by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact h2.2)

namespace PairedDiscs

variable {ι : Type*} (P : PairedDiscs J M ι) {k k' : (ι × ℂ) × (ι × ℂ)} {ε δ : ℝ}

/-- The lines along two tubes near their middles are disjoint. -/
theorem eq_of_meridian_meridian (hε : 0 < ε) (hεr : 16 * ε ≤ P.radius) (h : k ∈ P.couples)
    (h' : k' ∈ P.couples) (hδ : 0 < δ) (hδr : δ ≤ P.radius) {z z' : ℂ}
    (he : P.meridian ε δ k (z, 0) = P.meridian ε δ k' (z', 0)) : k = k' := by
  have hball : ∀ x, |OpenPartialHomeomorph.univBall (0 : ℝ) δ x| ≤ 2 := fun x => by
    have h1 : |OpenPartialHomeomorph.univBall (0 : ℝ) δ x| < δ := by
      simpa using univBall_mem_ball (0 : ℝ) hδ x
    linarith [(P.norm_couples k h).1, norm_nonneg k.1.2, P.halfLength_pos]
  simp [meridian, PairTube.bandCircle, OpenPartialHomeomorph.univBall_apply_zero] at he
  exact (P.eq_of_tube_tube hε hεr h h' (by simpa using hball z.im)
    (by simpa using hball z'.im) he).1

/-- The middle lines of two loops are disjoint. -/
theorem eq_of_longitude_longitude (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius) (h : k ∈ P.couples)
    (h' : k' ∈ P.couples) {a b : ℝ}
    (he : P.longitude ε δ k ((a : ℂ), 0) = P.longitude ε δ k' ((b : ℂ), 0)) : k = k' := by
  simp [longitude, PairTube.bandCircle, OpenPartialHomeomorph.univBall_apply_zero] at he
  exact (P.eq_of_loopMap_line hε hεr h h' he).1

/-- The loop read in the coordinates of the middle of the tube which it crosses. -/
theorem exists_longitude_eq_meridian (hε : 0 < ε) (hεr : 16 * ε ≤ P.radius) (h : k ∈ P.couples)
    (hδ : 0 < δ) (hδr : δ ≤ P.radius) {z w : ℂ} (hz : |z.re| < min (δ / 8) (1 / 4)) :
    ∃ a : ℂ, P.longitude ε δ k (z, w) = P.meridian ε δ k (a, w) ∧ (a.im = 0 ↔ z.re = 0) ∧
      |a.re - 1 / 2| ≤ |z.im| := by
  obtain ⟨hz1, hz2⟩ := lt_min_iff.1 hz
  set e := OpenPartialHomeomorph.univBall (0 : ℝ) δ with he
  have h8 : 8 * z.re ∈ e.target := by
    rw [he, OpenPartialHomeomorph.univBall_target _ hδ, mem_ball_zero_iff, Real.norm_eq_abs,
      abs_mul]
    norm_num
    linarith
  refine ⟨((1 / 2 + e z.im : ℝ) : ℂ) + ((e.symm (8 * z.re) : ℝ) : ℂ) * I, ?_, ?_, ?_⟩
  · rw [P.longitude_eq_tubeMap hε hεr h hδ hδr (p := (z, w)) (by simpa using hz2)]
    show _ = PairTube.bandCircle _ δ δ _
    simp only [PairTube.bandCircle]
    congr 2
    rw [show (((1 / 2 + e z.im : ℝ) : ℂ) + ((e.symm (8 * z.re) : ℝ) : ℂ) * I).im =
      e.symm (8 * z.re) by simp, ← he, e.right_inv h8]
    simp
  · have hsymm : e.symm (8 * z.re) = 0 ↔ z.re = 0 := by
      constructor
      · intro h0
        have h1 := e.right_inv h8
        rw [h0, he, OpenPartialHomeomorph.univBall_apply_zero] at h1
        linarith
      · intro h0
        rw [h0, mul_zero, he, OpenPartialHomeomorph.univBall_symm_apply_center]
    simpa using hsymm
  · have h2 : P.radius < 1 := by
      linarith [(P.norm_couples k h).1, norm_nonneg k.1.2, P.halfLength_pos]
    simpa [he] using abs_univBall_le hδ (hδr.trans h2.le) z.im

/-- The middle of a tube read in the coordinates of the loop which crosses it. -/
theorem exists_meridian_eq_longitude (hε : 0 < ε) (hεr : 16 * ε ≤ P.radius) (h : k ∈ P.couples)
    (hδ : 0 < δ) (hδr : δ ≤ P.radius) {z w : ℂ} (hz : |z.re| < δ) :
    ∃ a : ℂ, P.meridian ε δ k (1 / 2 + z, w) = P.longitude ε δ k (a, w) ∧
      (a.im = 0 ↔ z.re = 0) ∧ |a.re| ≤ 1 / 4 := by
  set e := OpenPartialHomeomorph.univBall (0 : ℝ) δ with he
  have hre : z.re ∈ e.target := by
    rw [he, OpenPartialHomeomorph.univBall_target _ hδ]
    simpa using hz
  have hlt : |e z.im / 8| < 1 / 4 := by
    have h1 : |e z.im| < δ := by simpa using univBall_mem_ball (0 : ℝ) hδ z.im
    have h2 : P.radius < 1 := by
      linarith [(P.norm_couples k h).1, norm_nonneg k.1.2, P.halfLength_pos]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith
  refine ⟨((e z.im / 8 : ℝ) : ℂ) + ((e.symm z.re : ℝ) : ℂ) * I, ?_, ?_, ?_⟩
  · rw [P.longitude_eq_tubeMap hε hεr h hδ hδr (p := (_, w)) (by simpa using hlt)]
    show PairTube.bandCircle _ δ δ _ = _
    simp only [PairTube.bandCircle]
    congr 2
    rw [show (((e z.im / 8 : ℝ) : ℂ) + ((e.symm z.re : ℝ) : ℂ) * I).im = e.symm z.re by simp,
      show (((e z.im / 8 : ℝ) : ℂ) + ((e.symm z.re : ℝ) : ℂ) * I).re = e z.im / 8 by simp,
      ← he, e.right_inv hre]
    simp [mul_div_cancel₀]
  · have hsymm : e.symm z.re = 0 ↔ z.re = 0 := by
      constructor
      · intro h0
        have h1 := e.right_inv hre
        rw [h0, he, OpenPartialHomeomorph.univBall_apply_zero] at h1
        linarith
      · intro h0
        rw [h0, he, OpenPartialHomeomorph.univBall_symm_apply_center]
    simpa using hsymm
  · simpa using hlt.le

/-- **Parallels of the loops.** At small heights the middle lines of the loops still meet only the
lines round their own tubes, at the whole turns, and miss the other loops and their parallels. -/
theorem eventually_parallel_longitude [T2Space M] (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius)
    (hδ : 0 < δ) (hδr : δ ≤ P.radius)
    (hmer : ∀ k ∈ P.couples, IsTube J circlePeriods (P.meridian ε δ k))
    (hlong : ∀ k ∈ P.couples, IsTube J circlePeriods (P.longitude ε δ k)) :
    ∀ᶠ t : ℝ in 𝓝 0, |t| < 1 / 16 ∧ ∀ k ∈ P.couples, ∀ k' ∈ P.couples, ∀ a b : ℝ,
      (P.longitude ε δ k ((b : ℂ) + t * I, 0) = P.meridian ε δ k' ((a : ℂ), 0) →
        k = k' ∧ ∃ n : ℤ, b = n) ∧
      (k ≠ k' → P.longitude ε δ k ((b : ℂ) + t * I, 0) ≠ P.longitude ε δ k' ((a : ℂ) + t * I, 0) ∧
        P.longitude ε δ k ((b : ℂ) + t * I, 0) ≠ P.longitude ε δ k' ((a : ℂ), 0)) := by
  have h16 : 16 * ε ≤ P.radius := by linarith
  have hband : ∀ k ∈ P.couples, ∀ U : Set M, IsOpen U →
      (∀ s : ℝ, P.longitude ε δ k ((s : ℂ), 0) ∈ U) →
      ∀ᶠ t : ℝ in 𝓝 0, ∀ b : ℝ, P.longitude ε δ k ((b : ℂ) + t * I, 0) ∈ U :=
    fun k h U hU hkU => by
      obtain ⟨d, hd, hmem⟩ := (hlong k h).exists_circle_mem hU hkU
      filter_upwards [ball_mem_nhds (0 : ℝ) hd] with t ht b
      exact hmem _ _ (by simpa using ht) (by simpa using hd)
  have hline : ∀ {R : ℂ × ℂ → M}, IsTube J circlePeriods R →
      IsCompact (range fun s : ℝ => R ((s : ℂ), 0)) := fun {R} hR => by
    refine Periodic.compact_of_continuous (c := (1 : ℝ)) (fun s => ?_) one_ne_zero
      (hR.contMDiff.continuous.comp (by fun_prop))
    simpa using hR.apply_add (mem_circlePeriods.2 ⟨1, rfl⟩) (s : ℂ) 0
  refine (((continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually_lt_const (by norm_num)).and
    (P.couples.eventually_all.2 fun k h => P.couples.eventually_all.2 fun k' h' => ?_))
  by_cases hk : k = k'
  · subst hk
    set c := min (δ / 8) (1 / 4) / 2 with hc
    have hc0 : 0 < c := half_pos (lt_min (by positivity) (by norm_num))
    have hc1 : c < 1 / 4 := (half_lt_self (lt_min (by positivity) (by norm_num))).trans_le
      (min_le_right _ _)
    obtain ⟨d, hd, hfar⟩ := (hlong k h).exists_forall_mem
      (isCompact_Icc.image continuous_ofReal :
        IsCompact ((fun s : ℝ => (s : ℂ)) '' Icc c (1 - c)))
      (hline (hmer k h)).isClosed.isOpen_compl (by
        rintro _ ⟨s, hs, rfl⟩ ⟨a, he⟩
        obtain ⟨-, -, n, hn⟩ := P.eq_of_meridian_longitude hε hεr h h hδ hδr he
        rw [ofReal_im, OpenPartialHomeomorph.univBall_apply_zero] at hn
        have h1 : (0 : ℝ) < n := by linarith [hs.1]
        have h2 : (n : ℝ) < 1 := by linarith [hs.2]
        have h1' : 0 < n := by exact_mod_cast h1
        have h2' : n < 1 := by exact_mod_cast h2
        omega)
    filter_upwards [ball_mem_nhds (0 : ℝ) hd] with t ht a b
    refine ⟨fun he => ⟨rfl, ?_⟩, fun hne => absurd rfl hne⟩
    have hper : ∀ n : ℤ, P.longitude ε δ k ((b : ℂ) + t * I, 0) =
        P.longitude ε δ k (((b - n : ℝ) : ℂ) + t * I, 0) := fun n => by
      rw [← (hlong k h).apply_add (mem_circlePeriods.2 ⟨n, rfl⟩) (((b - n : ℝ) : ℂ) + t * I) 0]
      congr 2
      push_cast
      ring
    by_cases hnear : ∃ n : ℤ, |b - n| < c * 2
    · obtain ⟨n, hn⟩ := hnear
      obtain ⟨a', ha, ha', -⟩ := P.exists_longitude_eq_meridian hε h16 h hδ hδr
        (z := ((b - n : ℝ) : ℂ) + t * I) (w := 0) (by
          simpa [hc] using hn)
      obtain ⟨m, hm⟩ := mem_circlePeriods.1 ((hmer k h).eq_iff _ _ |>.1
        (ha.symm.trans ((hper n).symm.trans he))).2
      have h0 := congrArg Complex.im hm
      simp at h0
      have h1 := ha'.1 (by linarith)
      simp at h1
      exact ⟨n, by linarith⟩
    · push Not at hnear
      exfalso
      have h1 := hnear ⌊b⌋
      have h2 := hnear (⌊b⌋ + 1)
      rw [Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg _)] at h1
      push_cast at h2
      rw [abs_of_neg (by linarith [Int.lt_floor_add_one b])] at h2
      refine hfar ((Int.fract b : ℝ) : ℂ) ⟨_, ⟨by linarith, by
        linarith [Int.self_sub_floor b]⟩, rfl⟩ (t * I) 0 (by simpa using ht) (by simpa using hd)
        ⟨a, ?_⟩
      rw [← Int.self_sub_floor]
      exact he.symm.trans (hper _)
  · obtain ⟨U, V, hU, hV, hkU, hkV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
      (hline (hlong k h)) ((hline (hmer k' h')).union (hline (hlong k' h'))) (by
        rw [disjoint_left]
        rintro _ ⟨s, rfl⟩ (⟨s', he⟩ | ⟨s', he⟩)
        · exact hk (P.eq_of_meridian_longitude hε hεr h' h hδ hδr he).1.symm
        · exact hk (P.eq_of_longitude_longitude hε hεr h h' he.symm))
    filter_upwards [hband k h U hU fun s => hkU (mem_range_self s),
      hband k' h' V hV fun s => hkV (Or.inr (mem_range_self s))] with t ht ht' a b
    refine ⟨fun he => absurd (he ▸ ht b) (disjoint_right.1 hUV (hkV (Or.inl (mem_range_self a)))),
      fun _ => ⟨fun he => disjoint_left.1 hUV (ht b) (he ▸ ht' a), fun he =>
        disjoint_left.1 hUV (ht b) (he ▸ hkV (Or.inr (mem_range_self a)))⟩⟩

/-- **Dual tori of discs on the circles round the tubes.** The discs sit on different couples, on
the side `u`, turned `j` times in bands; besides the stages only `Z` lies below them, off the
parallels at height `t` of the loops of their couples. -/
theorem exists_dualTori_meridian [T2Space M] (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius) {κ : Type*}
    [Finite κ] {Z : Set M} (hZ : IsClosed Z) {D : PlumbedDiscs J M κ}
    {f : κ → (ι × ℂ) × (ι × ℂ)} (hf : Injective f) (hfP : ∀ i, f i ∈ P.couples)
    (hδ : 0 < δ) (hδr : δ ≤ P.radius) {u : ℂ} (hu : u ≠ 0) (j : κ → ℤ)
    (hmer : ∀ i, IsTube J circlePeriods (P.meridian ε δ (f i)))
    (hlong : ∀ i, IsTube J circlePeriods (P.longitude ε δ (f i)))
    (hstage : ∀ i p, P.longitude ε δ (f i) p ∈ ⋃ j, P.stage ε j ↔ p.2 = 0)
    {t : ℝ} (ht : |t| < 1 / 16)
    (hmeet : ∀ i k, ∀ a b : ℝ,
      P.longitude ε δ (f i) ((b : ℂ) + t * I, 0) = P.meridian ε δ (f k) ((a : ℂ), 0) →
        f i = f k ∧ ∃ n : ℤ, b = n)
    (hsep : ∀ i k, f i ≠ f k → ∀ a b : ℝ,
      P.longitude ε δ (f i) ((b : ℂ) + t * I, 0) ≠ P.longitude ε δ (f k) ((a : ℂ) + t * I, 0))
    (hline : ∀ i (s : ℝ), P.longitude ε δ (f i) ((s : ℂ) + t * I, 0) ∉ Z)
    (hX : D.AttachedTo (Z ∪ ⋃ j, P.stage ε j))
    (hcollar : ∀ i,
      D.HasCollar i fun p => P.meridian ε δ (f i) (p.1, u * (bandPhase (j i) p.1.re * p.2)))
    (hfst : ∀ i, ∀ ε₀ > (0 : ℝ), ∃ η ∈ Ioo 0 ε₀, IsNullIn (J.interior M \ (Z ∪ ⋃ j, P.stage ε j))
      (circleTorus (fun p => P.longitude ε δ (f i) (t * I + p.1, u * p.2)) η) (I / 2) 1 0)
    (hsnd : ∀ i, ∀ ε₀ > (0 : ℝ), ∃ η ∈ Ioo 0 ε₀, IsNullIn (J.interior M \ (Z ∪ ⋃ j, P.stage ε j))
      (circleTorus (fun p => P.longitude ε δ (f i) (t * I + p.1, u * p.2)) η) (1 / 2) I 0) :
    Nonempty (DualTori J (Z ∪ ⋃ j, P.stage ε j) D) := by
  have h16 : 16 * ε ≤ P.radius := by linarith
  have hB : ∀ i, IsTube J circlePeriods fun p => P.longitude ε δ (f i) (t * I + p.1, u * p.2) :=
    fun i => ((hlong i).smul_fibre hu).translate (t * I)
  obtain ⟨r, hr, hflat⟩ := exists_flat_union hB hZ (fun i p => by rw [hstage]; simp [hu])
    (fun i s => by simpa [add_comm] using hline i s)
  refine exists_dualTori_of_crossing _ _ (fun i => ((hmer i).smul_fibre hu).bandTurn (j i))
    hB (lt_min hr (lt_min (by positivity : 0 < δ / 8)
      (by norm_num : (0 : ℝ) < 1 / 16))) (fun i j a b he => ?_) (fun i z w hz hz' _ => ?_)
    (fun i k hik s s' he => ?_)
    (fun i z w hz hw => hflat i z w (hz.trans_le (min_le_left _ _))
      (hw.trans_le (min_le_left _ _))) hX hcollar hfst hsnd
  · simp only [mul_zero] at he
    obtain ⟨hk, hn⟩ := hmeet i j a b (by rw [add_comm]; exact he.symm)
    exact ⟨hf hk, hn⟩
  · have h1 := hz.trans_le (min_le_right _ _)
    have h2 := hz'.trans_le (min_le_right _ _)
    obtain ⟨a, ha, ha', ha''⟩ := P.exists_longitude_eq_meridian hε h16 (hfP i) hδ hδr
      (z := t * I + z) (w := u * w) (lt_min (by simpa using h1.trans_le (min_le_left _ _))
        (by simpa using (h1.trans_le (min_le_right _ _)).trans (by norm_num)))
    refine ⟨a, ?_, by simpa using ha'⟩
    show _ = P.meridian ε δ (f i) (a, u * (bandPhase (j i) a.re * w))
    rw [show a.re = 1 / 2 + (a.re - 1 / 2) by ring, bandPhase_middle, one_mul, ha]
    simp only [add_im, mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_zero, mul_one,
      add_zero] at ha''
    exact ha''.trans ((abs_add_le _ _).trans (by linarith [h2.trans_le (min_le_right _ _)]))
  · simp only [mul_zero] at he
    exact hsep i k (fun e => hik (hf e)) s' s (by simpa [add_comm] using he)

/-- **Dual tori of discs on the circles along the tubes.** The discs sit on different couples, on
the side `u`, turned `j` times in bands, the coordinate across each circle reversed; besides the
stages only `Z` lies below them, off the parallels at height `t` of the middles of their tubes
(where discs already sit on those middles, take `t ≠ 0`). -/
theorem exists_dualTori_longitude [T2Space M] (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius) {κ : Type*}
    [Finite κ] {Z : Set M} (hZ : IsClosed Z) {D : PlumbedDiscs J M κ}
    {f : κ → (ι × ℂ) × (ι × ℂ)} (hf : Injective f) (hfP : ∀ i, f i ∈ P.couples)
    (hδ : 0 < δ) (hδr : δ ≤ P.radius) {u : ℂ} (hu : u ≠ 0) (j : κ → ℤ) (t : ℝ)
    (hmer : ∀ i, IsTube J circlePeriods (P.meridian ε δ (f i)))
    (hlong : ∀ i, IsTube J circlePeriods (P.longitude ε δ (f i)))
    (hstage : ∀ i p, P.meridian ε δ (f i) p ∈ ⋃ j, P.stage ε j ↔ p.2 = 0)
    (hline : ∀ i (s : ℝ), P.meridian ε δ (f i) ((s : ℂ) + t * I, 0) ∉ Z)
    (hX : D.AttachedTo (Z ∪ ⋃ j, P.stage ε j))
    (hcollar : ∀ i, D.HasCollar i fun p =>
      P.longitude ε δ (f i) (conj p.1, u * (bandPhase (j i) p.1.re * p.2)))
    (hfst : ∀ i, ∀ ε₀ > (0 : ℝ), ∃ η ∈ Ioo 0 ε₀, IsNullIn (J.interior M \ (Z ∪ ⋃ j, P.stage ε j))
      (circleTorus (fun p => P.meridian ε δ (f i) (1 / 2 + t * I + p.1, u * p.2)) η) (I / 2) 1 0)
    (hsnd : ∀ i, ∀ ε₀ > (0 : ℝ), ∃ η ∈ Ioo 0 ε₀, IsNullIn (J.interior M \ (Z ∪ ⋃ j, P.stage ε j))
      (circleTorus (fun p => P.meridian ε δ (f i) (1 / 2 + t * I + p.1, u * p.2)) η) (1 / 2) I 0) :
    Nonempty (DualTori J (Z ∪ ⋃ j, P.stage ε j) D) := by
  have h16 : 16 * ε ≤ P.radius := by linarith
  have hB : ∀ i,
      IsTube J circlePeriods fun p => P.meridian ε δ (f i) (1 / 2 + t * I + p.1, u * p.2) :=
    fun i => ((hmer i).smul_fibre hu).translate (1 / 2 + t * I)
  have hhalf : ∀ s : ℝ, (1 / 2 : ℂ) + t * I + (s : ℂ) = ((1 / 2 + s : ℝ) : ℂ) + t * I :=
    fun s => by push_cast; ring
  obtain ⟨r, hr, hflat⟩ := exists_flat_union hB hZ (fun i p => by rw [hstage]; simp [hu])
    (fun i s => by
      show P.meridian ε δ (f i) (1 / 2 + t * I + (s : ℂ), u * 0) ∉ Z
      rw [hhalf, mul_zero]
      exact hline i (1 / 2 + s))
  refine exists_dualTori_of_crossing _ _
    (fun i => (((hlong i).smul_fibre hu).conj_fst).bandTurn (j i)) hB
    (lt_min hr hδ)
    (fun i j a b he => ?_) (fun i z w hz _ _ => ?_) (fun i k hik s s' he => ?_)
    (fun i z w hz hw => hflat i z w (hz.trans_le (min_le_left _ _))
      (hw.trans_le (min_le_left _ _))) hX hcollar hfst hsnd
  · simp only [mul_zero, hhalf, conj_ofReal] at he
    obtain ⟨hk, ⟨n, hn⟩, -⟩ := P.eq_of_meridian_longitude hε hεr (hfP i) (hfP j) hδ hδr he.symm
    simp at hn
    exact ⟨hf hk, n, by linarith⟩
  · simp only [add_assoc]
    obtain ⟨c, hc, hc', hc''⟩ := P.exists_meridian_eq_longitude hε h16 (hfP i) hδ hδr
      (z := (t : ℂ) * I + z) (w := u * w) (by simpa using hz.trans_le (min_le_right _ _))
    refine ⟨conj c, ?_, by simpa using hc'⟩
    simp only [conj_conj, conj_re, bandPhase_eq_one_of_abs_le (j i) hc'', one_mul]
    exact hc
  · simp only [mul_zero, hhalf] at he
    exact hik (hf (P.eq_of_meridian_meridian hε h16 (hfP i) (hfP k) hδ hδr he))

end PairedDiscs

end DiscEmbedding
