/-
The winding of the discs of a chain limit about the divisor of a point.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Chain
import Canon.Lemmas.FloerAnalysis.CLS.Basic
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Canon.Lemmas.FloerAnalysis.TR.TranslationAction
import Canon.Lemmas.FloerAnalysis.TRI.Pinch
import Canon.Lemmas.FloerAnalysis.TRI.TriangleStrip
import Canon.Lemmas.HeegaardFloer.WindingWindows

/-!
# Windings of chain limits

Let discs in the symmetric product converge to a chain through tuples that avoid a point.  The
line of the divisor of the point along a late disc is, in the band about each time, close to the
line along the member of the chain there, and elsewhere the disc avoids the divisor.  So the
winding of a late disc is the sum of the windings of the members.  No boundary condition beyond
the avoidance of the point is needed.

## Main results

* `FloerAnalysis.IsChainLimit.eventually_hasWindingAt`: the windings add.
-/

open Set Filter Metric HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.DivisorLift
open scoped Topology

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S] [CompactSpace S] {d : ℕ}
  {G : Type*} [MetricSpace G] {e : SymmetricProductSpace S d → G} {a : S}

/-- On the closed disc the translation in time is continuous, keeps the disc and the two ends. -/
theorem diskTranslationFun_shiftParam_spec (τ : ℝ) :
    ContinuousOn (diskTranslationFun (shiftParam τ)) (closedBall 0 1) ∧
      MapsTo (diskTranslationFun (shiftParam τ)) (closedBall 0 1) (closedBall 0 1) ∧
      diskTranslationFun (shiftParam τ) Complex.I = Complex.I ∧
      diskTranslationFun (shiftParam τ) (-Complex.I) = -Complex.I := by
  have hc := abs_shiftParam_lt τ
  have hne : ∀ z ∈ closedBall (0 : ℂ) 1, 1 + Complex.I * shiftParam τ * z ≠ 0 := fun z hz =>
    one_add_I_mul_ne_zero hc (mem_closedBall_zero_iff.1 hz)
  refine ⟨?_, fun z hz => mem_closedBall_zero_iff.2 (norm_diskTranslationFun_le hc
    (mem_closedBall_zero_iff.1 hz)), ?_, ?_⟩
  · unfold diskTranslationFun
    exact ContinuousOn.div (by fun_prop) (by fun_prop) hne
  · rw [diskTranslationFun, div_eq_iff (hne _ (by simp))]
    linear_combination -(shiftParam τ : ℂ) * Complex.I * Complex.I_mul_I
  · rw [diskTranslationFun, div_eq_iff (hne _ (by simp))]
    linear_combination -(shiftParam τ : ℂ) * Complex.I * Complex.I_mul_I

/-- The translation in time, read on the strip. -/
theorem diskTranslationFun_shiftParam_stripMap (τ : ℝ) {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) :
    diskTranslationFun (shiftParam τ) (stripMap w) = stripMap (w + τ * Complex.I) :=
  (stripMap_add_mul_I τ hw.1 hw.2).symm

/-- The translation in time does not change the winding. -/
theorem hasWinding_comp_shift {g : ℂ → ℂ} (hg : ContinuousOn g (sphere 0 1)) {n : ℤ}
    (hn : HasWinding g n) (τ : ℝ) :
    HasWinding (fun z => g (diskTranslationFun (shiftParam τ) z)) n := by
  have hc : Continuous fun p : unitInterval × closedBall (0 : ℂ) 1 =>
      diskShift ((p.1 : ℝ) * τ) p.2 :=
    (ContinuousEval.continuous_eval.comp ((continuous_diskShift.comp
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).prodMk continuous_snd))
  have hdef : IsCircleDeformation (diskShift τ) :=
    ⟨⟨_, hc⟩, fun z => by simp [diskShift_zero], fun z => by simp, fun s z hz =>
      norm_diskTranslationFun_eq (abs_shiftParam_lt _) hz⟩
  refine (hasWinding_comp_deformation hg hn hdef).congr fun z hz => ?_
  have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
  simp [discSelfExtension, dif_pos hzb, diskShift]

/-- A member of an increasing finite list of times and a time far from all of them lie in one
gap. -/
theorem exists_gap_index {m : ℕ} {c : Fin m → ℝ} (hc : Monotone c) {R t : ℝ}
    (h : ∀ i, R ≤ |t - c i|) : ∃ j : Fin (m + 1),
      (∀ i : Fin m, i.castSucc < j → c i + R ≤ t) ∧
      ∀ i : Fin m, j ≤ i.castSucc → t ≤ c i - R := by
  classical
  obtain ⟨j, hj, hmin⟩ := Set.exists_min_image
    {j : Fin (m + 1) | ∀ i : Fin m, j ≤ i.castSucc → t ≤ c i - R} id (toFinite _)
    ⟨Fin.last m, fun i hi => absurd hi (Fin.castSucc_lt_last i).not_ge⟩
  refine ⟨j, fun i hi => ?_, hj⟩
  by_contra hlt
  have hle : t ≤ c i - R := by
    rcases le_abs'.1 (h i) with h' | h'
    · linarith
    · exact absurd (by linarith) hlt
  exact (hmin i.castSucc fun i' hi' => hle.trans (by linarith [hc (Fin.castSucc_le_castSucc_iff.1
    hi')])).not_gt hi

/-- **Windings of a chain limit.**  If discs converge to a chain of discs through tuples that
avoid the point `a`, a late disc winds about the divisor of `a` as often as the members of the
chain together. -/
theorem IsChainLimit.eventually_hasWindingAt (he : Continuous e) (hinj : Function.Injective e)
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {m : ℕ}
    {Q : Fin (m + 1) → SymmetricProductSpace S d}
    {v : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {c : ℕ → Fin m → ℝ}
    (h : IsChainLimit (fun n z => e (stripForm (u n) z)) m (e ∘ Q)
      (fun i z => e (stripForm (v i) z)) c)
    (hQ : ∀ j, a ∉ SymmetricProductSpace.points (Q j)) {k : Fin m → ℤ}
    (hv : ∀ i, HasWindingAt a (v i) (k i)) :
    ∀ᶠ n in atTop, HasWindingAt a (u n) (∑ i, k i) := by
  classical
  have : CompactSpace (SymmetricProductSpace S d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  choose Gv hGv hlv hwv using hv
  have hq : Function.Surjective (SymmetricProductSpace.mk : (Fin d → S) →
      SymmetricProductSpace S d) := SymmetricProductSpace.mk_surjective
  -- where the first coordinate of a section vanishes
  have hzero : ∀ {s : SymmetricProductSpace S d} {g : Fin (d + 1) → ℂ},
      (∀ p, SymmetricProductSpace.mk p = s → ∃ b : ℂ, b ≠ 0 ∧ g = b • coordVec a p) →
      g 0 = 0 → a ∈ SymmetricProductSpace.points s := fun hg h0 => by
    obtain ⟨p, rfl, i, hi⟩ := (apply_zero_eq_zero_iff a hq hg).1 h0
    exact SymmetricProductSpace.mem_points_mk.2 ⟨i, hi⟩
  -- balls about the tuples of the chain in which the point is avoided
  have hrad : ∀ j, ∃ ε > 0, ∀ s, dist (e s) (e (Q j)) ≤ ε →
      a ∉ SymmetricProductSpace.points s := fun j => by
    have hopen : IsOpen {s : SymmetricProductSpace S d |
        ∀ x ∈ SymmetricProductSpace.points s, x ∈ ({a}ᶜ : Set S)} :=
      SymmetricProductSpace.isOpen_setOf_forall_mem isOpen_compl_singleton
    obtain ⟨ε, hε, hεs⟩ := (hopen.isClosed_compl.isCompact).exists_forall_le'
      (f := fun s => dist (e s) (e (Q j))) (he.dist continuous_const).continuousOn (a := 0)
      fun s hs => dist_pos.2 fun hse => hs fun x hx hxa => hQ j (by
        rw [← hinj hse]
        exact (mem_singleton_iff.1 hxa) ▸ hx)
    exact ⟨ε / 2, half_pos hε, fun s hs hmem => by
      linarith [hεs s fun h' => h' a hmem rfl]⟩
  choose ε hε hεa using hrad
  obtain ⟨ε₀, hε₀, hε₀le⟩ := (isCompact_univ (X := Fin (m + 1))).exists_forall_le'
    continuous_of_discreteTopology.continuousOn fun j _ => hε j
  obtain ⟨R, hR⟩ := h.neck ε₀ hε₀
  -- a height beyond all zeros and beyond the radius
  set box : Set ℂ := (fun p : ℝ × ℝ => stripMap (p.1 + p.2 * Complex.I)) ''
    (Icc (0 : ℝ) 1 ×ˢ Icc (-|R|) |R|)
  have hbox : IsCompact box := by
    refine (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn fun p hp => ?_
    have hw : ((p.1 : ℂ) + p.2 * Complex.I).re = p.1 := by simp
    have hE := exp_pi_I_mul_add_I_ne_zero (hp.1.1.trans_eq hw.symm) (hw.trans_le hp.1.2)
    exact ((StripDisc.contDiffAt_stripMap (n := 0) hE).continuousAt.comp
      (f := fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I) (by fun_prop)).continuousWithinAt
  set C : Set ℂ := box ∪ ⋃ i, {ζ ∈ closedBall (0 : ℂ) 1 | Gv i ζ 0 = 0}
  have hC : IsCompact C := hbox.union (isCompact_iUnion fun i =>
    (isCompact_closedBall _ _).of_isClosed_subset (((continuous_apply 0).comp_continuousOn
      (hGv i)).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton)
        fun ζ hζ => hζ.1)
  have himlt : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ζ ≠ Complex.I → ζ ≠ -Complex.I → |ζ.im| < 1 :=
      fun ζ hζ h1 h2 => by
    refine lt_of_le_of_ne ((Complex.abs_im_le_norm ζ).trans hζ) fun e' => ?_
    have h3 : ζ.re * ζ.re + ζ.im * ζ.im ≤ 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg ζ]
    have h4 : ζ.im * ζ.im = 1 := by rw [← sq, ← sq_abs, e', one_pow]
    have h5 : ζ.re = 0 := by nlinarith [mul_self_nonneg ζ.re]
    rcases mul_self_eq_one_iff.1 h4 with h | h
    · exact h1 (Complex.ext (by simp [h5]) (by simp [h]))
    · exact h2 (Complex.ext (by simp [h5]) (by simp [h]))
  have hstrip : ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → |(stripMap w).im| < 1 := fun w hw =>
    himlt _ (norm_stripMap_le hw.1 hw.2) (stripMap_ne_I hw)
      (stripMap_ne_neg_I (exp_pi_I_mul_add_I_ne_zero hw.1 hw.2))
  obtain ⟨γ, hγ, hγC⟩ := hC.exists_forall_le' (f := fun ζ : ℂ => 1 - |ζ.im|) (a := 0) (by fun_prop)
    fun ζ hζ => sub_pos.2 <| by
      rcases hζ with ⟨p, hp, rfl⟩ | hζ
      · exact hstrip _ (by simpa using hp.1)
      · obtain ⟨i, hζb, h0⟩ := mem_iUnion.1 hζ
        rcases (mem_closedBall_zero_iff.1 hζb).lt_or_eq with h1 | h1
        · exact (Complex.abs_im_le_norm ζ).trans_lt h1
        · exact absurd h0 ((hwv i).ne_zero h1)
  set hh := max 0 (1 - γ / 2)
  have hh1 : hh < 1 := max_lt one_pos (by linarith)
  have hChh : ∀ ζ ∈ C, |ζ.im| < hh := fun ζ hζ =>
    lt_max_of_lt_right (by linarith [hγC ζ hζ])
  -- the times of the band
  obtain ⟨R₁, hR₁⟩ := StripDisc.exists_forall_stripMap_mem_top (W := {ζ : ℂ | hh < ζ.im})
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by simpa using hh1))
  obtain ⟨R₂, hR₂⟩ := StripDisc.exists_forall_stripMap_mem_bot (W := {ζ : ℂ | ζ.im < -hh})
    ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds (by simpa using hh1))
  set T := max |R₁| |R₂| + 1
  have hband : ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → |(stripMap w).im| ≤ hh → |w.im| < T := by
    intro w hw hwim
    by_contra hT
    rcases le_abs'.1 (not_lt.1 hT) with h' | h'
    · have h1 : (stripMap w).im < -hh :=
        hR₂ w hw (by linarith [le_abs_self R₂, le_max_right |R₁| |R₂|])
      linarith [(abs_le.1 hwim).1]
    · have h1 : hh < (stripMap w).im :=
        hR₁ w hw (by linarith [le_abs_self R₁, le_max_left |R₁| |R₂|])
      linarith [(abs_le.1 hwim).2]
  have hfar : ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → hh ≤ |(stripMap w).im| → R ≤ |w.im| := by
    intro w hw hwim
    by_contra hlt
    refine (hChh _ (Or.inl ⟨(w.re, w.im), ⟨hw, abs_le.1 ?_⟩, ?_⟩)).not_ge hwim
    · exact (not_le.1 hlt).le.trans (le_abs_self R)
    · simp
  -- the bounds below in the band and the closeness they need
  set band : Set ℂ := {ζ ∈ closedBall 0 1 | |ζ.im| ≤ hh}
  have hbandc : IsCompact band := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_closedBall.inter (isClosed_le (Complex.continuous_im.abs) continuous_const))
    fun ζ hζ => hζ.1
  have hGne : ∀ i, ∀ ζ ∈ closedBall (0 : ℂ) 1, Gv i ζ ≠ 0 := fun i ζ hζ => by
    obtain ⟨p, hp⟩ := hq (diskExtension (v i) ζ)
    obtain ⟨b, hb, he'⟩ := hlv i ζ hζ p hp
    rw [he']
    exact smul_ne_zero hb (coordVec_ne_zero a p)
  have hμ : ∀ i, ∃ μ > 0, (∀ ζ ∈ band, μ ≤ ‖Gv i ζ‖) ∧
      ∀ ζ ∈ band, |ζ.im| = hh ∨ ‖ζ‖ = 1 → μ ≤ ‖Gv i ζ 0‖ := fun i => by
    obtain ⟨μ₁, h₁, hμ₁⟩ := hbandc.exists_forall_le' (f := fun ζ => ‖Gv i ζ‖)
      ((hGv i).mono fun ζ hζ => hζ.1).norm (a := 0) fun ζ hζ => norm_pos_iff.2 (hGne i ζ hζ.1)
    obtain ⟨μ₂, h₂, hμ₂⟩ := (hbandc.inter_right (s := band)
      (t := {ζ : ℂ | |ζ.im| = hh ∨ ‖ζ‖ = 1}) ((isClosed_eq Complex.continuous_im.abs
        continuous_const).union (isClosed_eq continuous_norm continuous_const))).exists_forall_le'
      (f := fun ζ => ‖Gv i ζ 0‖) (((continuous_apply 0).comp_continuousOn (hGv i)).mono
        fun ζ hζ => hζ.1.1).norm (a := 0) fun ζ hζ => norm_pos_iff.2 fun h0 => by
          rcases hζ.2 with h' | h'
          · exact (hChh ζ (Or.inr (mem_iUnion.2 ⟨i, hζ.1.1, h0⟩))).ne h'
          · exact (hwv i).ne_zero h' h0
    exact ⟨min μ₁ μ₂, lt_min h₁ h₂, fun ζ hζ => (min_le_left _ _).trans (hμ₁ ζ hζ),
      fun ζ hζ h' => (min_le_right _ _).trans (hμ₂ ζ ⟨hζ, h'⟩)⟩
  choose μ hμ0 hμband hμbd using hμ
  -- projections of the sections of the members onto nearby lines are near them
  set Φ : Fin m → ℂ × SymmetricProductSpace S d → Fin (d + 1) → ℂ := fun i x =>
    divisorProj a SymmetricProductSpace.mk x.2 (Gv i x.1)
  have hΦ : ∀ i, ContinuousOn (Φ i) (closedBall 0 1 ×ˢ univ) := fun i =>
    (continuous_divisorProj a SymmetricProductSpace.isQuotientMap_mk mk_fibres).comp_continuousOn
      (continuous_snd.continuousOn.prodMk ((hGv i).comp continuous_fst.continuousOn
        fun x hx => hx.1))
  have hclose : ∀ i, ∃ η > 0, ∀ ζ ∈ band, ∀ s, dist (e s) (e (diskExtension (v i) ζ)) < η →
      ‖Φ i (ζ, s) - Gv i ζ‖ < μ i := fun i => by
    set K := {x ∈ band ×ˢ (univ : Set (SymmetricProductSpace S d)) |
      μ i ≤ ‖Φ i x - Gv i x.1‖}
    have hK : IsCompact K := (hbandc.prod isCompact_univ).of_isClosed_subset
      ((((hΦ i).mono (prod_mono (fun ζ hζ => hζ.1) subset_rfl)).sub
        ((hGv i).comp continuous_fst.continuousOn fun x hx => hx.1.1)).norm
          |>.preimage_isClosed_of_isClosed (hbandc.isClosed.prod isClosed_univ) isClosed_Ici)
      fun x hx => hx.1
    have hd : ContinuousOn (fun x : ℂ × SymmetricProductSpace S d =>
        dist (e x.2) (e (diskExtension (v i) x.1))) K :=
      continuous_dist.comp_continuousOn ((he.comp_continuousOn continuous_snd.continuousOn).prodMk
        (he.comp_continuousOn ((StripDisc.continuousOn_diskExtension (u := v i)).comp
          continuous_fst.continuousOn fun x hx => hx.1.1.1)))
    obtain ⟨η, hη, hηK⟩ := hK.exists_forall_le' hd (a := 0) fun x hx => dist_pos.2 fun he' => by
        obtain ⟨p, hp⟩ := hq (diskExtension (v i) x.1)
        obtain ⟨b, -, hb⟩ := hlv i x.1 hx.1.1.1 p hp
        have hx2 : x.2 = SymmetricProductSpace.mk p := (hinj he').trans hp.symm
        have h0 : Φ i x = Gv i x.1 := by
          simp only [Φ, hx2, divisorProj_apply a mk_fibres, lineProj, hb,
            pairing_smul_div (coordVec_ne_zero a p)]
        have h1 := hx.2
        rw [h0, sub_self, norm_zero] at h1
        exact h1.not_gt (hμ0 i)
    refine ⟨η, hη, fun ζ hζ s hs => lt_of_not_ge fun hle => ?_⟩
    exact (hηK (ζ, s) ⟨⟨hζ, mem_univ _⟩, hle⟩).not_gt hs
  choose η hη hηΦ using hclose
  -- late discs
  have hsep : ∀ᶠ n in atTop, ∀ i j : Fin m, i < j → 2 * T < c n j - c n i :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      by_cases hij : i < j
      · exact ((h.gap i j hij).eventually (eventually_gt_atTop (2 * T))).mono fun n hn _ => hn
      · exact .of_forall fun n h' => absurd h' hij
  have hwin : ∀ᶠ n in atTop, ∀ i, ∀ z ∈ stripBox (-T) T,
      dist (e (stripForm (u n) (z.1, z.2 + c n i))) (e (stripForm (v i) z)) < η i :=
    eventually_all.2 fun i => h.tendsto i T _ (hη i)
  filter_upwards [hR, hsep, hwin] with n hneck hsep hwin
  have hT : 0 ≤ T := by positivity
  have hmono : Monotone (c n) := fun i j hij => by
    rcases hij.lt_or_eq with h' | rfl
    · linarith [hsep i j h']
    · exact le_rfl
  set τ : Fin m → ℂ → ℂ := fun i => diskTranslationFun (shiftParam (-c n i))
  have hτ := fun i => diskTranslationFun_shiftParam_spec (-c n i)
  have hτs : ∀ i (w : ℂ), w.re ∈ Icc (0 : ℝ) 1 → τ i (stripMap w) =
      stripMap (w + ((-c n i : ℝ) : ℂ) * Complex.I) ∧
      (w + ((-c n i : ℝ) : ℂ) * Complex.I).re = w.re ∧
      (w + ((-c n i : ℝ) : ℂ) * Complex.I).im = w.im - c n i := fun i w hw =>
    ⟨diskTranslationFun_shiftParam_stripMap _ hw, by simp, by simp; ring⟩
  have hends : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ i, |(τ i z).im| ≤ hh →
      z ≠ Complex.I ∧ z ≠ -Complex.I := fun z _ i hzi => by
    constructor <;> rintro rfl
    · rw [show τ i Complex.I = Complex.I from (hτ i).2.2.1] at hzi
      simp at hzi
      linarith
    · rw [show τ i (-Complex.I) = -Complex.I from (hτ i).2.2.2] at hzi
      simp at hzi
      linarith
  have hinv : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ Complex.I → z ≠ -Complex.I →
      ∃ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 ∧ stripMap w = z := fun z hz h1 h2 =>
    ⟨stripInv z, StripDisc.re_stripInv_mem hz, StripDisc.stripMap_stripInv h1 h2⟩
  have hdisk : ∀ w : ℂ, diskExtension (u n) (stripMap w) = stripForm (u n) (w.re, w.im) :=
    fun w => by simp [stripForm, Complex.re_add_im]
  -- off the bands the point is avoided
  have havoid : ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → (∀ i, R ≤ |w.im - c n i|) →
      a ∉ SymmetricProductSpace.points (stripForm (u n) (w.re, w.im)) := fun w hw hwR => by
    obtain ⟨j, h1, h2⟩ := exists_gap_index hmono hwR
    exact hεa j _ ((hneck j (w.re, w.im) ⟨hw, mem_univ _⟩ h1 h2).le.trans (hε₀le j (mem_univ _)))
  have hbound : ∀ (j : Fin (m + 1)) (l : Filter ℝ) [l.NeBot] (z : ℂ), ‖z‖ ≤ 1 →
      Tendsto (fun t : ℝ => stripMap (0 + t * Complex.I)) l (𝓝 z) →
      (∀ᶠ t in l, ∀ i : Fin m, (i.castSucc < j → c n i + R ≤ t) ∧
        (j ≤ i.castSucc → t ≤ c n i - R)) →
      a ∉ SymmetricProductSpace.points (diskExtension (u n) z) := fun j l _ z hz hl hev => by
    refine hεa j _ ((le_of_tendsto ((he.tendsto _).comp (?_ : Tendsto
      (fun t : ℝ => stripForm (u n) (0, t)) l (𝓝 (diskExtension (u n) z))) |>.dist
        tendsto_const_nhds) ?_).trans (hε₀le j (mem_univ _)))
    · refine ((StripDisc.continuousOn_diskExtension (u := u n) z
        (mem_closedBall_zero_iff.2 hz)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hl,
          .of_forall fun t => StripDisc.stripMap_mem_closedBall (by simp)⟩)).congr fun t => ?_
      simp [stripForm]
    · filter_upwards [hev] with t ht
      exact (hneck j ((0 : ℝ), t) ⟨by simp, mem_univ _⟩ (fun i => (ht i).1)
        fun i => (ht i).2).le
  have hout : ∀ z ∈ closedBall (0 : ℂ) 1, (∀ i, 0 ≤ |(τ i z).im| - hh) →
      a ∉ SymmetricProductSpace.points (diskExtension (u n) z) := fun z hz hzi => by
    by_cases h1 : z = Complex.I
    · rw [h1]
      exact hbound (Fin.last m) atTop _ (by simp) (tendsto_stripMap_atTop 0)
        ((eventually_all.2 fun i : Fin m => eventually_ge_atTop (c n i + R)).mono fun t ht i =>
          ⟨fun _ => ht i, fun h' => absurd h' (Fin.castSucc_lt_last i).not_ge⟩)
    by_cases h2 : z = -Complex.I
    · rw [h2]
      exact hbound 0 atBot _ (by simp) (tendsto_stripMap_atBot 0)
        ((eventually_all.2 fun i : Fin m => eventually_le_atBot (c n i - R)).mono fun t ht i =>
          ⟨fun h' => absurd h' (Fin.not_lt_zero _), fun _ => ht i⟩)
    obtain ⟨w, hw, rfl⟩ := hinv z hz h1 h2
    rw [hdisk]
    refine havoid w hw fun i => ?_
    obtain ⟨e1, e2, e3⟩ := hτs i w hw
    have h' : hh ≤ |(τ i (stripMap w)).im| := by linarith [hzi i]
    rw [e1] at h'
    exact e3 ▸ hfar _ (by rw [e2]; exact hw) h'
  -- in a band the line is near that of the member
  have hnear : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, |(τ i z).im| - hh ≤ 0 →
      ‖Φ i (τ i z, diskExtension (u n) z) - Gv i (τ i z)‖ < μ i := fun i z hz hzi => by
    have hzi' : |(τ i z).im| ≤ hh := by linarith
    obtain ⟨h1, h2⟩ := hends z hz i hzi'
    obtain ⟨w, hw, rfl⟩ := hinv z hz h1 h2
    obtain ⟨e1, e2, e3⟩ := hτs i w hw
    refine hηΦ i _ ⟨(hτ i).2.1 hz, hzi'⟩ _ ?_
    have hlt := hband (w + ((-c n i : ℝ) : ℂ) * Complex.I) (by rw [e2]; exact hw) (e1 ▸ hzi')
    rw [e3] at hlt
    have h3 := hwin i (w.re, w.im - c n i) ⟨hw, abs_le.1 hlt.le⟩
    simp only [sub_add_cancel] at h3
    rw [show diskTranslationFun (shiftParam (-c n i)) (stripMap w) = _ from e1, hdisk]
    refine lt_of_eq_of_lt ?_ h3
    congr 2
    simp only [stripForm]
    congr 2
    apply Complex.ext <;> simp [sub_eq_add_neg]
  -- the section along the disc
  obtain ⟨Gn, hGn, hln⟩ := exists_lift a SymmetricProductSpace.isQuotientMap_mk mk_fibres
    (isCompact_closedBall (0 : ℂ) 1) (fun z hz t ht => (convex_closedBall (0 : ℂ) 1
      ).smul_mem_of_zero_mem (mem_closedBall_self zero_le_one) hz ht)
    (MultiplicityUnique.continuousOn_diskExtension (u n))
  set P : Fin m → ℂ → Fin (d + 1) → ℂ := fun i z => Φ i (τ i z, diskExtension (u n) z)
  have hPc : ∀ i, ContinuousOn (P i) {z ∈ closedBall 0 1 | |(τ i z).im| - hh ≤ 0} := fun i =>
    (hΦ i).comp (((hτ i).1.mono fun z hz => hz.1).prodMk
      ((MultiplicityUnique.continuousOn_diskExtension (u n)).mono fun z hz => hz.1))
      fun z hz => ⟨(hτ i).2.1 hz.1, mem_univ _⟩
  have hP0 : ∀ i, ∀ z ∈ {z ∈ closedBall (0 : ℂ) 1 | |(τ i z).im| - hh ≤ 0}, P i z ≠ 0 :=
    fun i z hz h0 => by
      have h1 := hnear i z hz.1 hz.2
      rw [show Φ i (τ i z, diskExtension (u n) z) = 0 from h0, zero_sub, norm_neg] at h1
      exact h1.not_ge (hμband i _ ⟨(hτ i).2.1 hz.1, by linarith [hz.2]⟩)
  refine ⟨Gn, hGn, hln, hasWinding_sum_of_windows
    (b := fun i z => |(τ i z).im| - hh) (f := fun i z => Gv i (τ i z) 0)
    (s := fun i z => pairing (P i z) (Gn z) / pairing (P i z) (P i z))
    (δ := fun i z => P i z 0 - Gv i (τ i z) 0) (μ := μ)
    ((continuous_apply 0).comp_continuousOn hGn)
    (fun i => ((Complex.continuous_im.comp_continuousOn (hτ i).1).abs).sub continuousOn_const)
    (fun i => (continuous_apply 0).comp_continuousOn ((hGv i).comp (hτ i).1 (hτ i).2.1))
    (fun i => ?_) (fun i => ?_) (fun i j hij z hz hzi => ?_) (fun z hz hzi h0 => ?_)
    (fun i z hz hzi h0 => ?_) hμ0 (fun i z hz hzi hb => ?_) (fun i z hz hzi => ?_) fun i => ?_⟩
  · have hp : ∀ {F : ℂ → Fin (d + 1) → ℂ},
        ContinuousOn F {z ∈ closedBall 0 1 | |(τ i z).im| - hh ≤ 0} →
        ContinuousOn (fun z => pairing (P i z) (F z))
          {z ∈ closedBall 0 1 | |(τ i z).im| - hh ≤ 0} := fun {F} hF =>
      continuousOn_finsetSum _ fun l _ => (Complex.continuous_conj.comp_continuousOn
        ((continuous_apply l).comp_continuousOn (hPc i))).mul
          ((continuous_apply l).comp_continuousOn hF)
    exact (hp (hGn.mono fun z hz => hz.1)).div (hp (hPc i))
      fun z hz => pairing_self_ne_zero (hP0 i z hz)
  · exact ((continuous_apply 0).comp_continuousOn (hPc i)).sub
      (((continuous_apply 0).comp_continuousOn ((hGv i).comp (hτ i).1 (hτ i).2.1)).mono
        fun z hz => hz.1)
  · -- the bands are separated
    by_contra hle
    obtain ⟨h1, h2⟩ := hends z hz i (by linarith)
    obtain ⟨w, hw, rfl⟩ := hinv z hz h1 h2
    have key : ∀ l, |(τ l (stripMap w)).im| ≤ hh → |w.im - c n l| < T := fun l hl => by
      obtain ⟨e1, e2, e3⟩ := hτs l w hw
      exact e3 ▸ hband _ (by rw [e2]; exact hw) (e1 ▸ hl)
    have ki := abs_lt.1 (key i (by linarith))
    have kj := abs_lt.1 (key j (by linarith))
    rcases lt_or_gt_of_ne hij with h' | h'
    · linarith [hsep i j h', ki.1, ki.2, kj.1, kj.2]
    · linarith [hsep j i h', ki.1, ki.2, kj.1, kj.2]
  · exact hout z hz hzi (hzero (hln z hz) h0)
  · exact (hChh (τ i z) (Or.inr (mem_iUnion.2 ⟨i, (hτ i).2.1 hz, h0⟩))).not_ge (by linarith)
  · refine hμbd i _ ⟨(hτ i).2.1 hz, by linarith⟩ ?_
    rcases hb with hb | hb
    · exact Or.inl (by linarith)
    · exact Or.inr (norm_diskTranslationFun_eq (abs_shiftParam_lt _) hb)
  · obtain ⟨p, hp⟩ := hq (diskExtension (u n) z)
    obtain ⟨α, hα, hGα⟩ := hln z hz p hp
    obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, P i z = κ • coordVec a p :=
      ⟨pairing (coordVec a p) (Gv i (τ i z)) / pairing (coordVec a p) (coordVec a p),
        by simp only [P, Φ, ← hp, divisorProj_apply a mk_fibres, lineProj]⟩
    have hκ0 : κ ≠ 0 := fun h' => hP0 i z ⟨hz, hzi⟩ (by rw [hκ, h', zero_smul])
    have hrel : Gn z = (α / κ) • P i z := by rw [hGα, hκ, smul_smul, div_mul_cancel₀ α hκ0]
    have hs : pairing (P i z) (Gn z) / pairing (P i z) (P i z) = α / κ := by
      rw [hrel, pairing_smul_div (hP0 i z ⟨hz, hzi⟩)]
    refine ⟨hs ▸ div_ne_zero hα hκ0, ?_, ?_⟩
    · exact (norm_le_pi_norm (P i z - Gv i (τ i z)) 0).trans_lt (hnear i z hz hzi)
    · rw [hs, add_sub_cancel, hrel]
      rfl
  · exact hasWinding_comp_shift (((continuous_apply 0).comp_continuousOn (hGv i)).mono
      sphere_subset_closedBall) (hwv i) (-c n i)

end FloerAnalysis
