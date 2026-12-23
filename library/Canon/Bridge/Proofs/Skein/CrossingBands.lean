/-
Bands with an exact standard crossing along a link with a bump crossing.
-/
import Canon.Bridge.Proofs.Skein.CrossingGerm
import Canon.Bridge.Proofs.Skein.CrossingModels
import Canon.Bridge.Proofs.Skein.TrivialUnion
import Canon.Lemmas.Skein.AffineWindow

/-!
# Bands with an exact standard crossing

A link with the other part of the library's crossing is thickened to bands which meet the ball of
`crossChart ε` in the standard crossing, its two bands being lengthwise pieces of bands run at
constant speed, and whose widths stay transversal to velocity and framing.

## Main results

* `Skein.OtherBridge.exists_crossing_bands`: the bands.
-/

noncomputable section

open Set Function Filter Module
open Canon.Skein (crossingModel modelBox bend)
open scoped Manifold ContDiff Topology

namespace Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A change of the parameter along the core multiplies the velocity and keeps the width. -/
theorem coreVel_comp_lengthwise {n : ℕ} {b : Fin n → ℝ × ℝ → M} {P : Fin n → ℝ → ℝ} (i : Fin n)
    (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i)) (hP : Differentiable ℝ (P i)) (s : ℝ) :
    coreVel (I := I) (fun k p => b k (P k p.1, p.2)) i s =
        deriv (P i) s • coreVel (I := I) b i (P i s) ∧
      coreWidth (I := I) (fun k p => b k (P k p.1, p.2)) i s =
        coreWidth (I := I) b i (P i s) := by
  let A : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((deriv (P i) s) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hQ : HasFDerivAt (fun p : ℝ × ℝ => (P i p.1, p.2)) A (s, 0) := by
    refine HasFDerivAt.prodMk ?_ (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    exact (hP s).hasDerivAt.comp_hasFDerivAt ((s, 0) : ℝ × ℝ)
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have h := ((hb.mdifferentiableAt (x := ((P i s, 0) : ℝ × ℝ)) (by simp)).hasMFDerivAt.comp
    (f := fun p : ℝ × ℝ => (P i p.1, p.2)) ((s, 0) : ℝ × ℝ) hQ.hasMFDerivAt).mfderiv
  let D : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (P i s, 0)
  refine ⟨(DFunLike.congr_fun h ((1 : ℝ), (0 : ℝ))).trans ?_,
    (DFunLike.congr_fun h ((0 : ℝ), (1 : ℝ))).trans ?_⟩
  · show D (A (1, 0)) = deriv (P i) s • D (1, 0)
    rw [← map_smul]
    simp [A]
  · show D (A (0, 1)) = D (0, 1)
    simp [A]

/-- Thinning keeps the velocity and scales the width. -/
theorem coreVel_thinBand {n : ℕ} {b : Fin n → ℝ × ℝ → M} (w : ℝ) (i : Fin n)
    (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i)) (s : ℝ) :
    coreVel (I := I) (thinBand w b) i s = coreVel (I := I) b i s ∧
      coreWidth (I := I) (thinBand w b) i s = w • coreWidth (I := I) b i s := by
  let A : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (w • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hA : A (s, 0) = (s, 0) := by simp [A]
  have h := ((show MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (b i) (A (s, 0)) from
    hb.mdifferentiableAt (by simp)).hasMFDerivAt.comp ((s, 0) : ℝ × ℝ)
      A.hasFDerivAt.hasMFDerivAt).mfderiv
  have e : b i ∘ A = thinBand w b i := funext fun p => (thinBand_apply w b i p.1 p.2).symm
  rw [e] at h
  let D : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0)
  have hD : (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (A (s, 0)) : ℝ × ℝ →L[ℝ] E) = D := by rw [hA]
  refine ⟨(DFunLike.congr_fun h ((1 : ℝ), (0 : ℝ))).trans ?_,
    (DFunLike.congr_fun h ((0 : ℝ), (1 : ℝ))).trans ?_⟩
  · refine (DFunLike.congr_fun hD (A (1, 0))).trans ?_
    show D (A (1, 0)) = D (1, 0)
    simp [A]
  · refine (DFunLike.congr_fun hD (A (0, 1))).trans ?_
    show D (A (0, 1)) = w • D (0, 1)
    rw [← map_smul]
    simp [A]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- The chart of the crossing gives an oriented ball. -/
theorem isOrientedBall_crossChart {o : Manifold.Orientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : Canon.Skein.IsPositiveEmbedding o.toOther φ)
    {ε : ℝ} (hε : ε ≠ 0) : IsOrientedBall o (φ ∘ crossChart ε) := by
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ (crossChart ε) := (contDiff_crossChart ε).contMDiff
  have hso : Canon.IsOrientationPreserving (Canon.standardOrientation 3)
      (Canon.standardOrientation 3) (crossChart ε) := fun x => by
    show Canon.PreservesOrientation _ (Canon.euclideanOrientation 3) (Canon.euclideanOrientation 3)
    have hd : Canon.differential (𝓡 3) (𝓡 3) (crossChart ε) x = fderiv ℝ (crossChart ε) x := by
      rw [← mfderiv_eq_fderiv]
      rfl
    rw [Canon.preservesOrientation_self_iff_det_pos, hd]
    exact det_fderiv_crossChart_pos hε x
  refine ⟨hφ.2.1.comp hs, (Manifold.Orientation.preserves_toOther_iff _ _ _).1 ?_,
    (hφ.1.injective.comp (injective_crossChart hε)).injOn⟩
  rw [Manifold.Orientation.toOther_euclidean]
  exact hφ.isOrientationPreserving.comp hso (hφ.2.1.mdifferentiable (by simp))
    (hs.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0))

/-- A real number which is not an integer stays away from all integers. -/
theorem exists_pos_forall_le_abs_sub_int {z : ℝ} (hz : ∀ m : ℤ, z ≠ m) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 / 2 ∧ ∀ m : ℤ, d ≤ |z - m| := by
  have h0 : 0 < Int.fract z := Int.fract_pos.2 (hz _)
  have h1 := Int.fract_lt_one z
  have h2 : z = ⌊z⌋ + Int.fract z := (Int.floor_add_fract z).symm
  refine ⟨min (Int.fract z) (1 - Int.fract z), lt_min h0 (by linarith), ?_, fun m => ?_⟩
  · rcases le_total (Int.fract z) (1 / 2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  · rcases le_or_gt m ⌊z⌋ with hm | hm
    · have : (m : ℝ) ≤ ⌊z⌋ := by exact_mod_cast hm
      exact (min_le_left _ _).trans (le_trans (by linarith) (le_abs_self _))
    · have : (⌊z⌋ : ℝ) + 1 ≤ m := by exact_mod_cast hm
      exact (min_le_right _ _).trans (le_trans (by linarith) (neg_le_abs _))

variable [T2Space M] {φ : EuclideanSpace ℝ (Fin 3) → M} {L : Canon.FramedLink I M}
  {K : Set (TangentBundle I M)}

/-- **Bands with an exact crossing.** -/
theorem exists_crossing_bands [SecondCountableTopology M] (o : Manifold.Orientation I M)
    (hφ : Canon.Skein.IsPositiveEmbedding o.toOther φ) (hL : IsInterior L)
    (h : Canon.Skein.AgreesWith φ K crossingModel L) :
    ∃ (ε : ℝ) (b : Fin L.numComponents → ℝ × ℝ → M) (i₁ i₂ : Fin L.numComponents)
      (t₁ c₁ e₁ t₂ c₂ e₂ : ℝ),
      0 < ε ∧ ε ≤ 1 / 12 ∧ IsOrientedBall o (φ ∘ crossChart ε) ∧ IsBandFamily I b ∧
      c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ |e₁| = 1 ∧ |e₂| = 1 ∧ c₁ * e₁ * (c₂ * e₂) < 0 ∧
      (∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        b i₁ (t₁ + c₁ * x, e₁ * s) = φ (crossChart ε (overStrip (x, s)))) ∧
      (∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        b i₂ (t₂ + c₂ * y, e₂ * s) = φ (crossChart ε (underStrip (y, s)))) ∧
      bandSet b ∩ (φ ∘ crossChart ε) '' standardBall =
        (φ ∘ crossChart ε) '' (crossingTangle ∩ standardBall) ∧
      {x | ∃ i s, b i (s, 0) = x} = L.image ∧
      (∀ i s j t, b i (s, 0) = (L.band j t).proj → LinearIndependent ℝ
        ![coreVel (I := I) b i s, framingVec L j t, coreWidth (I := I) b i s]) ∧
      linkClass L = germClass b := by
  obtain ⟨b₀, ι, T, σ, ρ, δ, hb₀, hcore₀, hli₀, hρ, hρ64, hδ, hT, hexact⟩ :=
    exists_crossing_germ hφ hL h
  have hρI : ∀ {x : ℝ}, |x| ≤ ρ → x ∈ Icc (-ρ) ρ := fun hx => abs_le.1 hx
  have h0ρ : (0 : ℝ) ∈ Icc (-ρ) ρ := hρI (by simpa using hρ.le)
  -- the middles of the strands are apart
  have hsep : ι 0 = ι 1 → ∀ m : ℤ, T 1 0 - T 0 0 ≠ m := by
    intro hι m hm
    have h1 := ((hT 1).2.2.1 0 h0ρ).1
    have hp := (L.periodic_curve (ι 0)).int_mul m (T 0 0)
    rw [mul_one, ← hm, add_sub_cancel, hι, h1, ← hι, ((hT 0).2.2.1 0 h0ρ).1] at hp
    have := eq_of_norm_crossingLine_sub_lt (w := 0) (w' := 1) (x := 0)
      (by rw [hφ.1.injective hp]; simp)
    exact absurd this (by decide)
  obtain ⟨d, hd, hd2, hdsep⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ 1 / 2 ∧
      (ι 0 = ι 1 → ∀ m : ℤ, d ≤ |T 1 0 - T 0 0 - m|) := by
    by_cases hι : ι 0 = ι 1
    · obtain ⟨d, hd, hd2, h'⟩ := exists_pos_forall_le_abs_sub_int (hsep hι)
      exact ⟨d, hd, hd2, fun _ => h'⟩
    · exact ⟨1 / 2, by norm_num, le_rfl, fun h' => absurd h' hι⟩
  -- small coordinates
  obtain ⟨κ, hκ, hκρ, hκl, hκT⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ ρ / 2 ∧
      (∀ w x, |x| ≤ κ → ‖crossingLine w x - crossingLine w 0‖ < ρ / 4) ∧
      (∀ w x, |x| ≤ κ → |T w x - T w 0| < d / 8) := by
    have hc : ∀ w, ∀ᶠ x in 𝓝 (0 : ℝ),
        ‖crossingLine w x - crossingLine w 0‖ < ρ / 4 ∧ |T w x - T w 0| < d / 8 := fun w =>
      (((contDiff_crossingLine w).continuous.sub continuous_const).norm.continuousAt.eventually_lt
        continuousAt_const (by simpa using by positivity)).and
      (((hT w).1.continuous.sub continuous_const).abs.continuousAt.eventually_lt
        continuousAt_const (by simpa using by positivity))
    obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 ((hc 0).and (hc 1))
    refine ⟨min (r / 2) (ρ / 2), lt_min (by positivity) (by positivity), min_le_right _ _,
      fun w x hx => ?_, fun w x hx => ?_⟩ <;>
    · have := hr' (show dist x 0 < r by
        rw [dist_zero_right, Real.norm_eq_abs]
        linarith [hx.trans (min_le_left _ _)])
      fin_cases w
      · first | exact this.1.1 | exact this.1.2
      · first | exact this.2.1 | exact this.2.2
  -- thin bands stay away from the middle segment outside the windows
  let seg : Set (EuclideanSpace ℝ (Fin 3)) := {q | |q 0| ≤ κ ∧ |q 1| ≤ κ ∧ |q 2| ≤ 1 / 2}
  have hsegc : IsCompact seg := by
    have : seg = (EuclideanSpace.equiv (Fin 3) ℝ) ⁻¹'
        (Set.pi univ fun i => ![Icc (-κ) κ, Icc (-κ) κ, Icc (-(1 / 2)) (1 / 2)] i) := by
      ext q
      simp [seg, abs_le, Fin.forall_fin_succ]
    rw [this]
    exact (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isCompact_preimage.2
      (isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc)
  have hseg : IsClosed (φ '' seg) := (hsegc.image hφ.1.continuous).isClosed
  let near : Set M := ⋃ w, φ '' Metric.ball (crossingLine w 0) (ρ / 2)
  have hnear : IsOpen near := isOpen_iUnion fun w => hφ.1.isOpenMap _ Metric.isOpen_ball
  have himg : L.image = Bundle.TotalSpace.proj '' K ∪ φ '' (crossingModel ∩ modelBox) := by
    rw [Canon.FramedLink.image, h.2, image_union, Canon.Skein.localPiece, image_image]
    rfl
  have hcoreseg : ∀ i t, L.curve i t ∈ φ '' seg → L.curve i t ∈ near := by
    rintro i t ⟨q, ⟨hq0, hq1, hq2⟩, hq⟩
    have hbox : q ∈ modelBox := fun k => by
      fin_cases k <;> simp <;> linarith
    have hm : L.curve i t ∈ L.image := L.proj_band_mem_image i t
    rw [himg] at hm
    rcases hm with hK | ⟨p, ⟨hp, -⟩, hpq⟩
    · exact absurd ⟨q, hbox, hq⟩ (h.1.notMem_of_mem_left hK)
    · obtain rfl : p = q := hφ.1.injective (hpq.trans hq.symm)
      obtain ⟨w, x, rfl⟩ := mem_crossingModel_iff.1 hp
      have hx : |x| ≤ κ := by
        fin_cases w <;> simp [crossingLine] at hq0 hq1 ⊢
        · exact hq0
        · exact hq1
      exact mem_iUnion.2 ⟨w, _, mem_ball_iff_norm.2 ((hκl w x hx).trans (by linarith)), hq⟩
  obtain ⟨δ₂, hδ₂, hfar⟩ := exists_pos_forall_mem
    (fun i (p : ℝ × ℝ × ℝ) => (b₀ i p.2, L.curve i p.2.1))
    (fun i => ((hb₀.1 i).continuous.comp continuous_snd).prodMk
      ((L.contMDiff_curve i).continuous.comp (continuous_fst.comp continuous_snd)))
    (fun i _ _ s a => Prod.ext (hb₀.2.1 i s a) (L.periodic_curve i s))
    (W := (φ '' seg)ᶜ ×ˢ univ ∪ univ ×ˢ near)
    ((hseg.isOpen_compl.prod isOpen_univ).union (isOpen_univ.prod hnear))
    (fun i _ _ s => by
      by_cases hs : L.curve i s ∈ near
      · exact Or.inr ⟨trivial, hs⟩
      · exact Or.inl ⟨fun hmem => hs (hcoreseg i s (by rwa [← hcore₀ i s])), trivial⟩)
  obtain ⟨w₁, hw₁, hfam⟩ := exists_pos_forall_isBandFamily hb₀
  -- the scale
  obtain ⟨ε, hε, hε12, hεκ, hεw, hεδ, hεδ₂⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 12 ∧ 3 * ε ≤ κ ∧
      ε / 4 ≤ w₁ ∧ ε / 4 ≤ δ ∧ ε / 4 ≤ δ₂ := by
    refine ⟨min (min (1 / 12) (κ / 3)) (min w₁ (min δ δ₂)), by positivity, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      have h1 := min_le_left (min (1 / 12) (κ / 3)) (min w₁ (min δ δ₂))
      have h2 := min_le_right (min (1 / 12) (κ / 3)) (min w₁ (min δ δ₂))
      have h3 := min_le_left (1 / 12 : ℝ) (κ / 3)
      have h4 := min_le_right (1 / 12 : ℝ) (κ / 3)
      have h5 := min_le_left w₁ (min δ δ₂)
      have h6 := min_le_right w₁ (min δ δ₂)
      have h7 := min_le_left δ δ₂
      have h8 := min_le_right δ δ₂
      have h9 : 0 < min (min (1 / 12) (κ / 3)) (min w₁ (min δ δ₂)) := by positivity
      linarith
  set w := ε / 4 with hw
  have hw0 : 0 < w := by positivity
  let b₁ := thinBand w b₀
  have hb₁ : IsBandFamily I b₁ := hfam w hw0 hεw
  -- the change of parameter
  let S : Fin 2 → ℝ → ℝ := fun v y => T v (ε * y)
  have hεy : ∀ {y : ℝ}, y ∈ Icc (-3 : ℝ) 3 → |ε * y| ≤ κ := fun {y} hy => by
    rw [abs_mul, abs_of_pos hε]
    nlinarith [abs_le.2 hy]
  have hερ : ∀ {y : ℝ}, y ∈ Icc (-3 : ℝ) 3 → ε * y ∈ Icc (-ρ) ρ := fun hy =>
    hρI ((hεy hy).trans (by linarith))
  have hSs : ∀ v, ContDiff ℝ ∞ (S v) := fun v => (hT v).1.comp (contDiff_const.mul contDiff_id)
  have hSd : ∀ v y, deriv (S v) y = ε * deriv (T v) (ε * y) := fun v y => by
    have h1 := ((hT v).1.differentiable (by simp) (ε * y)).hasDerivAt.comp y
      ((hasDerivAt_id y).const_mul ε)
    rw [show deriv (S v) y = _ from h1.deriv]
    simp [mul_comm]
  have hSn : ∀ v, ∀ y ∈ Icc (-3 : ℝ) 3, |S v y - T v 0| < d / 8 := fun v y hy =>
    hκT v _ (hεy hy)
  have h3 : (3 : ℝ) ∈ Icc (-3 : ℝ) 3 := right_mem_Icc.2 (by norm_num)
  have h3' : (-3 : ℝ) ∈ Icc (-3 : ℝ) 3 := left_mem_Icc.2 (by norm_num)
  choose P hPs hPd hPper hPwin hPfix using fun v => AffineWindow.exists_lengthwise
    (S := S v) (show (-3 : ℝ) < 3 by norm_num) (hSs v)
    (by
      rcases (hT v).2.1 with hσ | hσ
      · refine Or.inl fun y hy => ?_
        have := ((hT v).2.2.1 _ (hερ hy)).2.1
        rw [hσ, one_mul] at this
        rw [hSd]
        positivity
      · refine Or.inr fun y hy => ?_
        have := ((hT v).2.2.1 _ (hερ hy)).2.1
        rw [hσ] at this
        rw [hSd]
        exact mul_neg_of_pos_of_neg hε (by linarith))
    (by
      have h1 := hSn v 3 h3
      have h2 := hSn v (-3) h3'
      rw [abs_lt] at h1 h2 ⊢
      constructor <;> linarith)
    (show 0 < d / 4 by positivity)
  let Q : Fin L.numComponents → ℝ → ℝ := fun i =>
    (if i = ι 0 then P 0 else id) ∘ (if i = ι 1 then P 1 else id)
  have hQs : ∀ i, ContDiff ℝ ∞ (Q i) := fun i => by
    refine ContDiff.comp ?_ ?_ <;> split_ifs <;> first | exact hPs _ | exact contDiff_id
  have hQper : ∀ i x, Q i (x + 1) = Q i x + 1 := fun i x => by
    simp only [Q, comp_apply]
    split_ifs <;> simp [hPper]
  have hQd : ∀ i x, 0 < deriv (Q i) x := fun i x => by
    have hd' : ∀ (c : Prop) [Decidable c] (v : Fin 2) (y : ℝ),
        0 < deriv (if c then P v else id) y := fun c _ v y => by
      split_ifs
      · exact hPd v y
      · simp
    have hdf : ∀ (c : Prop) [Decidable c] (v : Fin 2),
        Differentiable ℝ (if c then P v else id) := fun c _ v => by
      split_ifs
      · exact (hPs v).differentiable (by simp)
      · exact differentiable_id
    rw [show Q i = _ ∘ _ from rfl, deriv_comp x (hdf _ 0 _) (hdf _ 1 _)]
    exact mul_pos (hd' _ 0 _) (hd' _ 1 _)
  -- windows
  let c : Fin 2 → ℝ := fun v => (S v 3 - S v (-3)) / 6
  let t : Fin 2 → ℝ := fun v => S v (-3) + 3 * c v
  have hin : ∀ v, ∀ y ∈ Icc (-3 : ℝ) 3, |t v + c v * y - T v 0| < d / 8 := by
    intro v y hy
    have h1 := hSn v 3 h3
    have h2 := hSn v (-3) h3'
    have e : t v + c v * y - T v 0 =
        (1 - (y + 3) / 6) * (S v (-3) - T v 0) + (y + 3) / 6 * (S v 3 - T v 0) := by
      simp only [t, c]
      ring
    rw [e, abs_lt]
    rw [abs_lt] at h1 h2
    obtain ⟨hy1, hy2⟩ := hy
    set u := (y + 3) / 6
    have hu0 : 0 ≤ u := by exact div_nonneg (by linarith) (by norm_num)
    have hu1 : u ≤ 1 := by simp only [u]; linarith
    constructor
    · rcases hu0.eq_or_lt with hu | hu
      · rw [← hu]; linarith
      · nlinarith [mul_pos hu (show 0 < S v 3 - T v 0 + d / 8 by linarith),
          mul_nonneg (sub_nonneg.2 hu1) (show 0 ≤ S v (-3) - T v 0 + d / 8 by linarith)]
    · rcases hu0.eq_or_lt with hu | hu
      · rw [← hu]; linarith
      · nlinarith [mul_pos hu (show 0 < d / 8 - (S v 3 - T v 0) by linarith),
          mul_nonneg (sub_nonneg.2 hu1) (show 0 ≤ d / 8 - (S v (-3) - T v 0) by linarith)]
  have hwinQ : ∀ v, ∀ y ∈ Icc (-3 : ℝ) 3, Q (ι v) (t v + c v * y) = S v y := by
    intro v y hy
    have hP : P v (t v + c v * y) = S v y := by
      rw [← hPwin v y hy]
      congr 1
      simp only [t, c]
      ring
    have hfix : ∀ v', v' ≠ v → ι v = ι v' → ∀ s, |s - T v 0| < d / 4 → P v' s = s := by
      intro v' hne hι s hs
      refine hPfix v' s fun k hk => ?_
      have h1 := hSn v' 3 h3
      have h2 := hSn v' (-3) h3'
      have hlo : T v' 0 - d / 8 < min (S v' (-3)) (S v' 3) := by
        rw [abs_lt] at h1 h2
        exact lt_min (by linarith) (by linarith)
      have hhi : max (S v' (-3)) (S v' 3) < T v' 0 + d / 8 := by
        rw [abs_lt] at h1 h2
        exact max_lt (by linarith) (by linarith)
      rw [mem_Ioo] at hk
      rw [abs_lt] at hs
      have hv : d ≤ |T v 0 - T v' 0 - k| := by
        fin_cases v <;> fin_cases v' <;> (try exact absurd rfl hne) <;>
          simp only [Fin.zero_eta, Fin.mk_one] at *
        · rw [show T 0 0 - T 1 0 - (k : ℝ) = -(T 1 0 - T 0 0 - ((-k : ℤ) : ℝ)) by push_cast; ring,
            abs_neg]
          exact hdsep hι _
        · exact hdsep hι.symm _
      rw [le_abs] at hv
      rcases hv with hv | hv <;> linarith
    have hS' : |S v y - T v 0| < d / 4 := (hSn v y hy).trans (by linarith)
    have hin' : |t v + c v * y - T v 0| < d / 4 := (hin v y hy).trans (by linarith)
    simp only [Q, comp_apply]
    fin_cases v <;> simp only [Fin.zero_eta, Fin.mk_one, if_true] at *
    · split_ifs with h1
      · rw [hfix 1 (by decide) h1 _ hin', hP]
      · exact hP
    · split_ifs with h1
      · rw [hP, hfix 0 (by decide) h1 _ hS']
      · exact hP
  let b : Fin L.numComponents → ℝ × ℝ → M := fun i p => b₁ i (Q i p.1, p.2)
  have hb : IsBandFamily I b := hb₁.comp_lengthwise hQs hQper hQd
  have hset : bandSet b = bandSet b₁ :=
    bandSet_comp_lengthwise b₁ (fun i => (hQs i).continuous) hQper
  -- exactness
  have hside : ∀ v y s, y ∈ Icc (-3 : ℝ) 3 → |s| ≤ 1 →
      b₁ (ι v) (S v y, s) = φ (crossingLine v (ε * y) + (w * s) • sideVec σ v) := by
    intro v y s hy hs
    refine (thinBand_apply w b₀ (ι v) (S v y) s).trans (hexact v (ι v) (S v y) _ _
      ((hκl v _ (hεy hy)).le.trans (by linarith)) ((hT v).2.2.1 _ (hερ hy)).1 ?_)
    rw [abs_mul, abs_of_pos hw0]
    nlinarith
  have hover : ∀ y s, y ∈ Icc (-3 : ℝ) 3 → |s| ≤ 1 →
      crossingLine 0 (ε * y) + (w * (-σ 0 * s)) • sideVec σ 0 =
        crossChart ε (overStrip (y, s)) := by
    intro y s hy hs
    rw [crossChart_overStrip (by nlinarith [hεy hy, abs_nonneg (ε * y), sq_abs (ε * y)]) hs]
    have hσ : σ 0 * σ 0 = 1 := by rcases (hT 0).2.1 with h' | h' <;> simp [h']
    ext i
    fin_cases i <;> simp [crossingLine, sideVec]
    linear_combination (w * s) * hσ + s * hw
  have hunder : ∀ y s,
      crossingLine 1 (ε * y) + (w * (σ 1 * s)) • sideVec σ 1 =
        crossChart ε (underStrip (y, s)) := by
    intro y s
    rw [crossChart_underStrip]
    have hσ : σ 1 * σ 1 = 1 := by rcases (hT 1).2.1 with h' | h' <;> simp [h']
    ext i
    fin_cases i <;> simp [crossingLine, sideVec]
    linear_combination (w * s) * hσ + s * hw
  have habs : ∀ v, |σ v| = 1 := fun v => by rcases (hT v).2.1 with h' | h' <;> simp [h']
  have hcσ : ∀ v, 0 < σ v * c v := by
    intro v
    have hmono : StrictMonoOn (fun y => σ v * S v y) (Icc (-3 : ℝ) 3) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (continuous_const.mul (hSs v).continuous).continuousOn fun y hy => ?_
      rw [deriv_const_mul _ ((hSs v).differentiable (by simp) y), hSd]
      have := ((hT v).2.2.1 _ (hερ (interior_subset hy))).2.1
      nlinarith
    have := hmono h3' h3 (by norm_num)
    simp only [c]
    linarith
  have hinter : bandSet b ∩ (φ ∘ crossChart ε) '' standardBall =
      (φ ∘ crossChart ε) '' (crossingTangle ∩ standardBall) := by
    rw [hset]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨i, t', s, hs, rfl⟩, p, hp, hpx⟩
      obtain ⟨hb0, hb1, hb2⟩ := crossChart_bound hε hε12 hp
      have hmem : b₀ i (t', w * s) = φ (crossChart ε p) := by
        exact (thinBand_apply w b₀ i t' s).symm.trans hpx.symm
      have hws : |w * s| ≤ w := by
        rw [abs_mul, abs_of_pos hw0]
        nlinarith
      rcases hfar i 0 (left_mem_Icc.2 zero_le_one) t' (w * s) (hws.trans hεδ₂) with h' | h'
      · exact absurd ⟨_, ⟨hb0.trans hεκ, hb1.trans hεκ, hb2⟩, hmem.symm⟩ h'.1
      · obtain ⟨v, q, hq, hqt⟩ := mem_iUnion.1 h'.2
        rw [mem_ball_iff_norm] at hq
        have hex := hexact v i t' q (w * s) hq.le hqt.symm (hws.trans hεδ)
        have hpq : q + (w * s) • sideVec σ v = crossChart ε p :=
          hφ.1.injective (hex.symm.trans hmem)
        obtain ⟨x, -, -, rfl, -, -⟩ := (hT v).2.2.2 i t' q (hq.trans_le (by linarith)) hqt.symm
        have hσv : σ v * σ v = 1 := by rcases (hT v).2.1 with h' | h' <;> simp [h']
        have hy : x / ε = p (lineAxis v) := by
          have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z (lineAxis v)) hpq
          rw [div_eq_iff hε.ne']
          fin_cases v <;> simp [lineAxis, crossingLine, sideVec, crossChart_apply] at this ⊢ <;>
            linarith
        have hy3 : x / ε ∈ Icc (-3 : ℝ) 3 := hy ▸ abs_le.1 (hp _)
        have hx : ε * (x / ε) = x := by field_simp
        refine ⟨p, ⟨?_, hp⟩, hpx⟩
        fin_cases v <;> simp only [Fin.zero_eta, Fin.mk_one] at *
        · have hs' : |-σ 0 * s| ≤ 1 := by rw [abs_mul, abs_neg, habs, one_mul]; exact hs
          have h1 := hover (x / ε) (-σ 0 * s) hy3 hs'
          rw [hx, show -σ 0 * (-σ 0 * s) = σ 0 * σ 0 * s by ring, hσv, one_mul] at h1
          obtain rfl := injective_crossChart hε.ne' (h1.symm.trans hpq)
          refine Or.inl ⟨?_, by simp [overStrip]⟩
          show |(-σ 0 * s) / 4| ≤ 1 / 4
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith
        · have hs' : |σ 1 * s| ≤ 1 := by rw [abs_mul, habs, one_mul]; exact hs
          have h1 := hunder (x / ε) (σ 1 * s)
          rw [hx, show σ 1 * (σ 1 * s) = σ 1 * σ 1 * s by ring, hσv, one_mul] at h1
          obtain rfl := injective_crossChart hε.ne' (h1.symm.trans hpq)
          refine Or.inr ⟨?_, by simp [underStrip]⟩
          show |(σ 1 * s) / 4| ≤ 1 / 4
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith
    · rintro _ ⟨p, ⟨hp, hball⟩, rfl⟩
      refine ⟨?_, p, hball, rfl⟩
      rcases hp with ⟨h1, h2⟩ | ⟨h0, h2⟩
      · have hy : p 0 ∈ Icc (-3 : ℝ) 3 := abs_le.1 (hball 0)
        have hs : |4 * p 1| ≤ 1 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith
        have hp' : overStrip (p 0, 4 * p 1) = p := by
          ext i
          fin_cases i <;> simp [overStrip, h2]
        refine ⟨ι 0, S 0 (p 0), -σ 0 * (4 * p 1), by rw [abs_mul, abs_neg, habs, one_mul]; exact hs,
          ?_⟩
        rw [hside 0 _ _ hy (by rw [abs_mul, abs_neg, habs, one_mul]; exact hs),
          hover _ _ hy hs, hp']
        rfl
      · have hy : p 1 ∈ Icc (-3 : ℝ) 3 := abs_le.1 (hball 1)
        have hs : |4 * p 0| ≤ 1 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith
        have hp' : underStrip (p 1, 4 * p 0) = p := by
          ext i
          fin_cases i <;> simp [underStrip, h2]
        refine ⟨ι 1, S 1 (p 1), σ 1 * (4 * p 0), by rw [abs_mul, habs, one_mul]; exact hs, ?_⟩
        rw [hside 1 _ _ hy (by rw [abs_mul, habs, one_mul]; exact hs), hunder, hp']
        rfl
  -- cores and transversality
  have hbcore : ∀ i s, b i (s, 0) = L.curve i (Q i s) := fun i s => by
    show thinBand w b₀ i (Q i s, 0) = _
    rw [thinBand_apply, mul_zero, hcore₀]
  have hcores : {x | ∃ i s, b i (s, 0) = x} = L.image := by
    ext x
    constructor
    · rintro ⟨i, s, rfl⟩
      rw [hbcore]
      exact L.proj_band_mem_image i _
    · intro hx
      obtain ⟨i, t', rfl⟩ := Canon.FramedLink.mem_image.1 hx
      obtain ⟨s, hs⟩ := SmoothReparam.surjective_of_add_one (hQs i).continuous (hQper i) t'
      exact ⟨i, s, by rw [hbcore, hs]; rfl⟩
  have hli : ∀ i s j t', b i (s, 0) = (L.band j t').proj → LinearIndependent ℝ
      ![coreVel (I := I) b i s, framingVec L j t', coreWidth (I := I) b i s] := by
    intro i s j t' hst
    rw [hbcore] at hst
    obtain ⟨rfl, m, rfl⟩ := L.isFramedLinkBand.injective i j (Q i s) t' hst
    have hband : framingVec L i (Q i s + m) = framingVec L i (Q i s) := by
      have hp := (show Periodic (L.band i) 1 from L.isFramedLinkBand.periodic i).int_mul m (Q i s)
      rw [mul_one] at hp
      rw [framingVec, hp, framingVec]
    obtain ⟨hv, hwd⟩ := coreVel_comp_lengthwise (I := I) (b := b₁) (P := Q) i (hb₁.1 i)
      ((hQs i).differentiable (by simp)) s
    obtain ⟨hv', hwd'⟩ := coreVel_thinBand (I := I) w i (hb₀.1 i) (Q i s)
    rw [hv, hwd, hv', hwd', hband]
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have := (Fintype.linearIndependent_iff.1 (hli₀ i (Q i s)))
      ![g 0 * deriv (Q i) s, g 1, g 2 * w] (by
        simpa [Fin.sum_univ_three, smul_smul] using hg)
    intro k
    have h0 := this 0
    have h1 := this 1
    have h2 := this 2
    simp [(hQd i s).ne', hw0.ne'] at h0 h1 h2
    fin_cases k <;> assumption
  refine ⟨ε, b, ι 0, ι 1, t 0, c 0, -σ 0, t 1, c 1, σ 1, hε, hε12,
    isOrientedBall_crossChart hφ hε.ne', hb, fun hc => by simpa [hc] using hcσ 0,
    fun hc => by simpa [hc] using hcσ 1, by rw [abs_neg, habs], habs 1, ?_, fun x hx s hs => ?_,
    fun y hy s hs => ?_, hinter, hcores, hli,
    linkClass_eq_germClass_of_image_transverse hL hb.isBandGerm hcores hli⟩
  · nlinarith [mul_pos (hcσ 0) (hcσ 1)]
  · show b₁ (ι 0) (Q (ι 0) (t 0 + c 0 * x), -σ 0 * s) = _
    rw [hwinQ 0 x hx, hside 0 x _ hx (by rw [abs_mul, abs_neg, habs, one_mul]; exact abs_le.2 hs),
      hover x s hx (abs_le.2 hs)]
  · show b₁ (ι 1) (Q (ι 1) (t 1 + c 1 * y), σ 1 * s) = _
    rw [hwinQ 1 y hy, hside 1 y _ hy (by rw [abs_mul, habs, one_mul]; exact abs_le.2 hs), hunder y s]

end Skein.OtherBridge
