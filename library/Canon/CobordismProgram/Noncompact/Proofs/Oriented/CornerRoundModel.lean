import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapTriangle

/-!
# From the corner of a birth to the corner of a round disc, at each parameter

The cubic of a birth moves to the parabola and then the intervals move, until the members over the
corner are cut out of the paraboloid over the disc of radius two with the first time a coordinate.
Meanwhile the marks of the points move linearly to the coordinates themselves, the frames turn to
the coordinate vectors and the labels move to zero.  All critical points stay minima.

## Main definitions

* `CobordismProgram.Oriented.roundGrid`, `roundProfile`: the moving intervals and profile.
* `CobordismProgram.Oriented.spreadPoint`: the moving positions.
* `CobordismProgram.Oriented.roundPatches`: the patches.

## Main results

* `CobordismProgram.Oriented.isFoldModel_round`: the conditions over the corner.
* `CobordismProgram.Oriented.isPlaced_round`, `hasCriticalPointsIn_round`: they have minima only.
-/

open CategoryTheory Set Filter Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.DimensionTwo.Framed (labelType CriticalData HasCriticalPointsIn)
open CobordismLow.Opens (value)
open CobordismLow.Local (pairIndex pairCorner vertexMap)
open CobordismLow.Slices (Directions firstShare secondShare shares_mem continuous_shares)
open CobordismLow.Sites
  (pairProfile foldPatches foldTimes IsFoldModel faceGrid colour rotatedFrames)
open scoped ContDiff Topology unitInterval

noncomputable section

namespace CobordismProgram.Oriented

/-- The moving upper end of the upper interval of the last time. -/
def roundTop (u : I) : ℝ := (1 - firstShare u) / 16 + (1 / 4 + 7 / 4 * secondShare u) ^ 2

/-- The moving left ends of the intervals. -/
def roundLo (u : I) : ∀ r : Fin 2, Fin ((pairIndex r).len + 1) → ℝ
  | 0 => (![-4 - 2 * secondShare u, -5 / 8 - 27 / 8 * secondShare u,
      -1 / 32 - 15 / 32 * secondShare u, 3 - secondShare u] : Fin 4 → ℝ)
  | 1 => (![-3 - secondShare u, roundTop u / 2, 2 + 3 * secondShare u] : Fin 3 → ℝ)

/-- The moving right ends of the intervals. -/
def roundHi (u : I) : ∀ r : Fin 2, Fin ((pairIndex r).len + 1) → ℝ
  | 0 => (![-3 - 2 * secondShare u, -3 / 8 - 13 / 8 * secondShare u,
      -1 / 64 - 15 / 64 * secondShare u, 4] : Fin 4 → ℝ)
  | 1 => (![-2, roundTop u, 3 + 3 * secondShare u] : Fin 3 → ℝ)

/-- Bounds on the moving upper end. -/
theorem roundTop_bounds (u : I) : 1 / 16 ≤ roundTop u ∧ roundTop u ≤ 4 ∧
    roundTop u ≤ 3 + 3 * secondShare u ∧ roundTop u / 2 ≤ 2 + 3 * secondShare u := by
  obtain ⟨⟨ha₀, ha₁⟩, ⟨hc₀, hc₁⟩, hs⟩ := shares_mem u
  unfold roundTop
  generalize firstShare u = a at *
  generalize secondShare u = c at *
  rcases hs with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- The moving intervals of the configuration. -/
def roundGrid : MovingGrid I fun r ↦ (pairIndex r).len where
  lo r j := ⟨fun u ↦ roundLo u r j, by
    have h₁ := continuous_shares.1
    have h₂ := continuous_shares.2
    fin_cases r
    · change Fin 4 at j
      fin_cases j <;> simp [roundLo] <;> fun_prop
    · change Fin 3 at j
      fin_cases j <;> simp [roundLo, roundTop] <;> fun_prop⟩
  hi r j := ⟨fun u ↦ roundHi u r j, by
    have h₁ := continuous_shares.1
    have h₂ := continuous_shares.2
    fin_cases r
    · change Fin 4 at j
      fin_cases j <;> simp [roundHi] <;> fun_prop
    · change Fin 3 at j
      fin_cases j <;> simp [roundHi, roundTop] <;> fun_prop⟩
  lo_lt_hi r j u := by
    show roundLo u r j < roundHi u r j
    obtain ⟨-, ⟨hc₀, hc₁⟩, -⟩ := shares_mem u
    obtain ⟨ht, -⟩ := roundTop_bounds u
    fin_cases r
    · change Fin 4 at j
      fin_cases j <;> simp [roundLo, roundHi] <;> linarith
    · change Fin 3 at j
      fin_cases j <;> simp [roundLo, roundHi] <;> linarith
  monotone_lo r u := by
    obtain ⟨-, ⟨hc₀, hc₁⟩, -⟩ := shares_mem u
    obtain ⟨ht, ht₁, ht₂, ht₃⟩ := roundTop_bounds u
    fin_cases r
    · exact Sites.monotone_quad (by linarith) (by linarith) (by linarith)
    · exact Sites.Exchange.monotone_triple (by linarith) (by linarith)
  monotone_hi r u := by
    obtain ⟨-, ⟨hc₀, hc₁⟩, -⟩ := shares_mem u
    obtain ⟨ht, ht₁, ht₂, ht₃⟩ := roundTop_bounds u
    fin_cases r
    · exact Sites.monotone_quad (by linarith) (by linarith) (by linarith)
    · exact Sites.Exchange.monotone_triple (by linarith) (by linarith)

/-- The profile moving from the cubic to the parabola. -/
def roundProfile (q : ℝ × I) : ℝ :=
  (1 - firstShare q.2) * pairProfile 0 q.1 + firstShare q.2 * q.1 ^ 2

/-- The profile is smooth along fibres. -/
theorem isSmoothAlongFibres_roundProfile : IsSmoothAlongFibres roundProfile univ :=
  IsSmoothAlongFibres.of_contDiff_param
    (g := fun z : ℝ × ℝ ↦ (1 - z.2) * pairProfile 0 z.1 + z.2 * z.1 ^ 2)
    (by unfold pairProfile; fun_prop) (φ := firstShare) continuous_shares.1 univ

/-- The derivative of the moving profile. -/
theorem deriv_roundProfile (u : I) (X : ℝ) : deriv (fun x ↦ roundProfile (x, u)) X =
    (1 - firstShare u) * (3 * X ^ 2 / 2 - 3 / 2) + firstShare u * (2 * X) := by
  refine HasDerivAt.deriv ((((Sites.hasDerivAt_pairProfile 0 X).const_mul (1 - firstShare u)).add
      ((hasDerivAt_pow 2 X).const_mul (firstShare u))).congr_deriv ?_)
  norm_num

variable {d : CobordismLow.Local.Index 2} {z : CobordismLow.Local.Index.mk 1 pairIndex ⟶ d}

/-- The vertices of a face of the corner. -/
theorem vertices_of_mem_pairCorner (hz : CobordismLow.Local.face z ∈ pairCorner) :
    (∀ j, (1 : Fin 4) ≤ vertexMap z 0 j) ∧
      (∀ j, vertexMap z 1 j = (0 : Fin 3) ∨ vertexMap z 1 j = (1 : Fin 3)) ∧
      ((colour z).isSome → (∀ j, vertexMap z 0 j ≠ (2 : Fin 4)) ∨
        ∀ j, vertexMap z 1 j ≠ (0 : Fin 3)) := by
  obtain ⟨⟨ha, hb⟩, hno⟩ := hz
  have hm : ∀ r j, vertexMap (d := d) z r j ∈ (CobordismLow.Local.face (d := d) z).1 r :=
    fun r j ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  refine ⟨fun j ↦ (by decide : ∀ x ∈ ({1, 2, 3} : Finset (Fin 4)), 1 ≤ x) _ (ha (hm 0 j)),
    fun j ↦ (by decide : ∀ x ∈ ({0, 1} : Finset (Fin 3)), x = 0 ∨ x = 1) _ (hb (hm 1 j)),
    fun hs ↦ ?_⟩
  by_contra h
  simp only [not_or, not_forall, not_not] at h
  obtain ⟨⟨j, hj⟩, j', hj'⟩ := h
  exact hno ⟨(Sites.isSome_colour_iff (d := d) z).1 hs,
    Finset.singleton_subset_iff.2 (hj ▸ hm 0 j), Finset.singleton_subset_iff.2 (hj' ▸ hm 1 j')⟩

/-- **The critical points over the corner are minima**, with values between minus one and zero. -/
theorem roundProfile_critical (hz : CobordismLow.Local.face z ∈ pairCorner) {s : I} {X : ℝ}
    (ht : ![X, roundProfile (X, s)] ∈ (faceGrid roundGrid z).span s)
    (hd : deriv (fun x ↦ roundProfile (x, s)) X = 0) :
    -1 ≤ roundProfile (X, s) ∧ roundProfile (X, s) ≤ 0 ∧
      0 < iteratedDeriv 2 (fun x ↦ roundProfile (x, s)) X := by
  obtain ⟨h₀, -, -⟩ := vertices_of_mem_pairCorner hz
  have hlo : roundLo s 0 (1 : Fin 4) ≤ roundLo s 0 (vertexMap z 0 0) :=
    roundGrid.monotone_lo 0 s (h₀ 0)
  have hX : -5 / 8 - 27 / 8 * secondShare s < X :=
    (show roundLo s 0 (1 : Fin 4) < X from hlo.trans_lt (ht 0).1)
  have h₂ : iteratedDeriv 2 (fun x ↦ roundProfile (x, s)) X =
      (1 - firstShare s) * (3 * X) + firstShare s * 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun x ↦ deriv_roundProfile s x]
    refine HasDerivAt.deriv (((((((hasDerivAt_pow 2 X).const_mul 3).div_const 2).sub_const
      (3 / 2)).const_mul (1 - firstShare s)).add (((hasDerivAt_id X).const_mul 2).const_mul
        (firstShare s))).congr_deriv ?_)
    push_cast
    ring
  rw [h₂]
  rw [deriv_roundProfile] at hd
  obtain ⟨⟨ha₀, ha₁⟩, ⟨hb₀, hb₁⟩, hsh⟩ := shares_mem s
  simp only [roundProfile, pairProfile]
  generalize firstShare s = a at *
  generalize secondShare s = b at *
  rcases hsh with rfl | rfl
  · have e : (1 - a) * (X ^ 3 / 2 - 3 * (1 - 2 * 0) * X / 2) + a * X ^ 2 =
        -((1 - a) * X * (X ^ 2 / 4 + 3 / 4)) := by linear_combination (X / 2) * hd
    rw [e]
    have hX₀ : 0 ≤ X := by
      by_contra h
      have : X ^ 2 < 1 := by nlinarith
      rcases ha₁.eq_or_lt with rfl | ha
      · linarith
      · nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 this)]
    have hq : 0 ≤ X ^ 2 / 4 + 3 / 4 := by positivity
    have hn : 0 ≤ (1 - a) * X * (X ^ 2 / 4 + 3 / 4) :=
      mul_nonneg (mul_nonneg (sub_nonneg.2 ha₁) hX₀) hq
    refine ⟨?_, by linarith, ?_⟩
    · rcases le_or_gt X 1 with h | h
      · have h₂ : X * (X ^ 2 / 4 + 3 / 4) ≤ 1 := mul_le_one₀ h hq (by nlinarith)
        nlinarith [mul_le_mul (sub_le_self 1 ha₀) h₂ (mul_nonneg hX₀ hq) zero_le_one]
      · have : 0 < X ^ 2 - 1 := by nlinarith
        have h0 : 1 - a = 0 := by
          nlinarith [mul_nonneg (sub_nonneg.2 ha₁) this.le, mul_nonneg ha₀ hX₀]
        rw [h0]
        norm_num
    · rcases ha₀.eq_or_lt with rfl | ha
      · have h1 : 0 < X := hX₀.lt_of_ne fun h ↦ by subst h; norm_num at hd
        linarith
      · nlinarith [mul_nonneg (sub_nonneg.2 ha₁) hX₀]
  · obtain rfl : X = 0 := by linarith
    norm_num

variable (γ : C(I, Directions))

/-- The frames along a path of directions. -/
def roundFrame : C((Fin 2 → ℝ) × I, Fin 2 → Fin 2 → ℝ) :=
  rotatedFrames.frame.comp (γ.comp ⟨Prod.snd, continuous_snd⟩)

/-- The labels along a path of directions, moving to zero. -/
def roundLabel : C((Fin 2 → ℝ) × I, ℝ × ℝ) :=
  ⟨fun q ↦ (1 - (q.2 : ℝ)) • rotatedFrames.label (γ q.2),
    (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
      (rotatedFrames.label.continuous.comp (γ.continuous.comp continuous_snd))⟩

/-- **Over the faces of the corner the moving profile gives fold models.** -/
theorem isFoldModel_round (hz : CobordismLow.Local.face z ∈ pairCorner) :
    IsFoldModel (faceGrid roundGrid z) roundProfile 1 (roundFrame γ) (colour z) where
  ne_zero := one_ne_zero
  smooth := isSmoothAlongFibres_roundProfile
  continuousOn_frame := (roundFrame γ).continuous.continuousOn
  frame_indep q _ := Sites.linearIndependent_of_frameDet (rotatedFrames.aligned (γ q.2) 0).1
  first hs s X j ht hX := by
    obtain ⟨h₀, h₁, hno⟩ := vertices_of_mem_pairCorner hz
    have hμ : roundProfile (X, s) ∈
        Ioo (roundLo s 1 (vertexMap z 1 0)) (roundHi s 1 (vertexMap z 1 (Fin.last _))) := ht 1
    have hX' : X ∈ Icc (roundLo s 0 (vertexMap z 0 j)) (roundHi s 0 (vertexMap z 0 j)) := hX
    obtain ⟨htop, htop₁, -⟩ := roundTop_bounds s
    have hb : roundHi s 1 (vertexMap z 1 (Fin.last _)) ≤ roundTop s := by
      rcases h₁ (Fin.last _) with e | e <;> rw [e] <;> simp [roundHi]
      linarith
    have hc := h₀ j
    rcases (by decide : ∀ x : Fin 4, 1 ≤ x → x = 1 ∨ x = 2 ∨ x = 3) _ hc with e | e | e <;>
      rw [e] at hX'
    all_goals obtain ⟨⟨ha₀, ha₁⟩, ⟨hb₀, hb₁⟩, hsh⟩ := shares_mem s
    all_goals obtain ⟨hl, hh⟩ := hX'
    · simp [roundLo, roundHi] at hl hh
      suffices roundTop s ≤ roundProfile (X, s) by linarith [hμ.2]
      simp only [roundTop, roundProfile]
      generalize firstShare s = a at *
      generalize secondShare s = b at *
      rcases hsh with rfl | rfl
      · have hP := (Sites.pairProfile_cut_left (X := X) (by linarith) (by linarith)).1
        have hX2 : 1 / 16 ≤ X ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hP.le (sub_nonneg.2 ha₁),
          mul_le_mul_of_nonneg_left hX2 ha₀]
      · have : 1 / 4 + 7 / 4 * b ≤ -X := by linarith
        nlinarith [mul_le_mul this this (by linarith) (by linarith)]
    · have h' : vertexMap z 1 0 = (1 : Fin 3) :=
        (h₁ 0).resolve_left (((hno hs).resolve_left fun h ↦ h j e) 0)
      rw [h'] at hμ
      simp [roundLo, roundHi] at hl hh hμ
      suffices roundProfile (X, s) ≤ roundTop s / 2 by linarith [hμ.1]
      simp only [roundTop, roundProfile]
      generalize firstShare s = a at *
      generalize secondShare s = b at *
      rcases hsh with rfl | rfl
      · have hP := (Sites.pairProfile_cut_right (X := X) (by linarith) (by linarith)).2
        have hX2 : X ^ 2 ≤ 1 / 32 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hP.le (sub_nonneg.2 ha₁),
          mul_le_mul_of_nonneg_left hX2 ha₀]
      · have hx : -X ≤ 1 / 32 + 15 / 32 * b := by linarith
        nlinarith [mul_le_mul hx hx (by linarith) (by linarith)]
    · simp [roundLo, roundHi] at hl hh
      suffices roundTop s ≤ roundProfile (X, s) by linarith [hμ.2]
      simp only [roundTop, roundProfile]
      generalize firstShare s = a at *
      generalize secondShare s = b at *
      rcases hsh with rfl | rfl
      · have hP := Sites.pairProfile_right (t := 0) le_rfl (X := X) (by linarith)
        have hX2 : 1 ≤ X ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hP (sub_nonneg.2 ha₁),
          mul_le_mul_of_nonneg_left hX2 ha₀]
      · have : 1 / 4 + 7 / 4 * b ≤ X := by linarith
        nlinarith [mul_le_mul this this (by linarith) (by linarith)]
  last hs s X j ht hd hI := by
    obtain ⟨h₀, h₁, -⟩ := vertices_of_mem_pairCorner hz
    have hI' : roundProfile (X, s) ∈
        Icc (roundLo s 1 (vertexMap z 1 j)) (roundHi s 1 (vertexMap z 1 j)) := hI
    obtain ⟨htop, -⟩ := roundTop_bounds s
    have key := roundProfile_critical hz ht hd
    rcases h₁ j with e | e <;> rw [e] at hI' <;> simp [roundLo, roundHi] at hI' <;>
      linarith [hI'.1, hI'.2, key.1, key.2.1]

/-- A coordinate moving from its bounded copy to itself. -/
def spread (t x : ℝ) : ℝ := (1 - t) * Real.arctan x + t * x

/-- The derivative of the moving coordinate. -/
theorem hasDerivAt_spread (t x : ℝ) :
    HasDerivAt (spread t) ((1 - t) * (1 / (1 + x ^ 2)) + t) x := by
  have h := ((Real.hasDerivAt_arctan x).const_mul (1 - t)).add ((hasDerivAt_id' x).const_mul t)
  rw [mul_one] at h
  exact h

/-- The moving coordinate grows. -/
theorem spread_deriv_pos {t : ℝ} (ht : t ∈ I) (x : ℝ) :
    0 < (1 - t) * (1 / (1 + x ^ 2)) + t := by
  rcases ht.1.eq_or_lt with rfl | h
  · simp only [sub_zero, one_mul, add_zero]
    positivity
  · have : 0 ≤ (1 - t) * (1 / (1 + x ^ 2)) := mul_nonneg (sub_nonneg.2 ht.2) (by positivity)
    linarith

/-- The moving coordinate is injective. -/
theorem injective_spread {t : ℝ} (ht : t ∈ I) : Function.Injective (spread t) :=
  (strictMono_of_hasDerivAt_pos (fun x ↦ hasDerivAt_spread t x) (spread_deriv_pos ht)).injective

/-- The positions, moving from the marks to the coordinates. -/
def spreadPoint (q : (Fin 2 → ℝ) × I) : Fin 3 → ℝ :=
  Fin.cons 0 fun r ↦ spread q.2 (q.1 r)

/-- At first the positions are the marks. -/
theorem spreadPoint_zero (u : Fin 2 → ℝ) : spreadPoint (u, 0) = Patches.markPoint 0 u := by
  simp [spreadPoint, Patches.markPoint, spread]

/-- The positions determine the coordinates. -/
theorem spreadPoint_injective {t : I} {u u' : Fin 2 → ℝ}
    (h : spreadPoint (u, t) = spreadPoint (u', t)) : u = u' :=
  funext fun r ↦ injective_spread t.2 (by simpa [spreadPoint] using congrFun h r.succ)

/-- The positions are smooth along fibres. -/
theorem isSmoothAlongFibres_spreadPoint : IsSmoothAlongFibres spreadPoint univ := by
  refine IsSmoothAlongFibres.of_contDiff_param
    (g := fun z : (Fin 2 → ℝ) × ℝ ↦ (Fin.cons 0 fun r ↦ spread z.2 (z.1 r) : Fin 3 → ℝ)) ?_
    (φ := Subtype.val) continuous_subtype_val univ
  refine contDiff_pi.2 (Fin.cases (by simpa using contDiff_const) fun r ↦ ?_)
  simp only [Fin.cons_succ, spread]
  have h : ContDiff ℝ ∞ fun z : (Fin 2 → ℝ) × ℝ ↦ z.1 r :=
    (contDiff_apply ℝ ℝ r).comp contDiff_fst
  exact ((contDiff_const.sub contDiff_snd).mul (Real.contDiff_arctan.comp h)).add
    (contDiff_snd.mul h)

variable (z) in
/-- The patches of the moving configuration over a face. -/
abbrev roundPatches : Patches I 2 (Bridge.toCanonGamma.obj d.1).card :=
  { foldPatches (faceGrid roundGrid z) roundProfile 1 (roundFrame γ) (colour z) with
    coords := 3
    param := fun _ q ↦ (spreadPoint q, foldTimes 1 roundProfile q) }

/-- The moving parameters are smooth along fibres. -/
theorem isSmoothAlongFibres_roundParam :
    IsSmoothAlongFibres (fun q ↦ (spreadPoint q, foldTimes 1 roundProfile q)) univ :=
  isSmoothAlongFibres_spreadPoint.prodMk
    ((Sites.isSmoothAlongFibres_foldParam isSmoothAlongFibres_roundProfile).comp_left
      (ContinuousLinearMap.snd ℝ (Fin (2 + 1) → ℝ) (Fin 2 → ℝ)))

/-- The domains are bounded. -/
theorem abs_le_of_mem_span {q : (Fin 2 → ℝ) × I}
    (hq : foldTimes 1 roundProfile q ∈ (faceGrid roundGrid z).span q.2) (r : Fin 2) :
    |q.1 r| ≤ 12 := by
  have h := roundGrid.span_reindex_subset (fun r ↦ vertexMap z r) q.2 hq
  have h₀ : q.1 0 ∈ Ioo (roundLo q.2 0 (0 : Fin 4)) (roundHi q.2 0 (3 : Fin 4)) := h 0
  have h₁ : roundProfile (q.1 0, q.2) + 1 * q.1 1 ^ 2 ∈
      Ioo (roundLo q.2 1 (0 : Fin 3)) (roundHi q.2 1 (2 : Fin 3)) := h 1
  obtain ⟨⟨ha₀, ha₁⟩, ⟨hb₀, hb₁⟩, -⟩ := shares_mem q.2
  simp [roundLo, roundHi] at h₀ h₁
  have hX : q.1 0 ∈ Icc (-6 : ℝ) 4 := ⟨by linarith [h₀.1], h₀.2.le⟩
  have hP : -117 ≤ pairProfile 0 (q.1 0) := by
    rw [pairProfile]
    nlinarith [hX.1, hX.2, mul_nonneg (sub_nonneg.2 hX.1) (sq_nonneg (q.1 0)),
      sq_nonneg (q.1 0 + 6)]
  have hμ : -117 ≤ roundProfile (q.1 0, q.2) := by
    simp only [roundProfile]
    nlinarith [mul_le_mul_of_nonneg_left hP (sub_nonneg.2 ha₁),
      mul_nonneg ha₀ (sq_nonneg (q.1 0))]
  match r with
  | 0 => exact abs_le.2 ⟨by linarith [hX.1], by linarith [hX.2]⟩
  | 1 => exact abs_le_of_sq_le_sq (by nlinarith [h₁.2]) (by norm_num)

/-- **The moving patches are placed.** -/
theorem isPlaced_round (hz : CobordismLow.Local.face z ∈ pairCorner) :
    (roundPatches z γ).IsPlaced (faceGrid roundGrid z) := by
  have h := (isFoldModel_round γ hz).isPlaced
  have hd : ∀ (q : (Fin 2 → ℝ) × I) v,
      (fibreDeriv (fun q ↦ (spreadPoint q, foldTimes 1 roundProfile q)) q v).1 =
        fibreDeriv spreadPoint q v := fun q v ↦
    congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] Fin 3 → ℝ ↦ L v)
      ((((isSmoothAlongFibres_roundParam).hasFDerivAt (q := q) trivial).fst).unique
        (isSmoothAlongFibres_spreadPoint.hasFDerivAt (q := q) trivial))
  refine
    { isOpen := h.isOpen
      smooth := fun _ ↦ isSmoothAlongFibres_roundParam.mono (subset_univ _)
      continuousOn_frame := h.continuousOn_frame
      inj := fun {_ i i' _ _} _ _ e ↦ ⟨(Sites.subsingleton_toList _).elim i i',
        spreadPoint_injective (congrArg Prod.fst e :)⟩
      injective_deriv := fun {i q} _ ↦ (injective_iff_map_eq_zero _).2 fun v hv ↦ funext fun r ↦ ?_
      frame_indep := fun {i _} hq ↦ h.frame_indep (i := i) hq
      mem_span := fun hq ↦ hq
      proper := h.proper
      bounded := fun i ↦ (Metric.isBounded_closedBall (x := (0 : Fin 3 → ℝ))
        (r := 12 + Real.pi)).subset ?_
      regular := fun {i q} hq r j hj w ↦ ?_ }
  · have e : fibreDeriv spreadPoint q v r.succ = 0 := by
      rw [← hd q v]
      exact congrFun (congrArg Prod.fst hv :) r.succ
    have h₁ := hasFDerivAt_pi'.1 (isSmoothAlongFibres_spreadPoint.hasFDerivAt (q := q) trivial)
      r.succ
    have h₂ : HasFDerivAt (fun x ↦ spreadPoint (x, q.2) r.succ)
        (((1 - (q.2 : ℝ)) * (1 / (1 + q.1 r ^ 2)) + q.2) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) r) q.1 :=
      (hasDerivAt_spread q.2 (q.1 r)).comp_hasFDerivAt (f := fun x : Fin 2 → ℝ ↦ x r) q.1
        (hasFDerivAt_apply r q.1)
    have := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ L v) (h₁.unique h₂)
    exact (mul_eq_zero.1 (this.symm.trans e :)).resolve_left (spread_deriv_pos q.2.2 (q.1 r)).ne'
  · rintro _ ⟨q, hq, rfl⟩
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 (Fin.cases ?_ fun r ↦ ?_)
    · simp [spreadPoint]
      linarith [Real.pi_pos]
    have hb := abs_le_of_mem_span hq r
    have ha : |Real.arctan (q.1 r)| ≤ Real.pi := by
      refine abs_le.2 ⟨?_, ?_⟩ <;>
        linarith [Real.neg_pi_div_two_lt_arctan (q.1 r), Real.arctan_lt_pi_div_two (q.1 r),
          Real.pi_pos]
    show ‖spread q.2 (q.1 r)‖ ≤ _
    rw [Real.norm_eq_abs, spread]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 q.2.2.2), abs_of_nonneg q.2.2.1]
    nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.2 q.2.2.2),
      mul_le_mul_of_nonneg_left hb q.2.2.1, q.2.2.1, q.2.2.2, Real.pi_pos]
  · obtain ⟨v, hv⟩ := h.regular (i := i) hq r j hj w
    refine ⟨v, fun r' hr ↦ ?_⟩
    refine Eq.trans ?_ (hv r' hr)
    exact congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ ↦ L v r')
      ((((isSmoothAlongFibres_roundParam).hasFDerivAt (q := q) trivial).snd).unique
        (((Sites.isSmoothAlongFibres_foldParam (ε := 1)
          isSmoothAlongFibres_roundProfile).hasFDerivAt (q := q) trivial).snd))

/-- The moving configurations over a simplex of stages. -/
abbrev roundLabelled (hz : CobordismLow.Local.face z ∈ pairCorner) {a : SimplexCategory}
    (g : C(Canon.TopologicalSimplex a.len, I)) :
    StructuredFamily (fieldStructure labelType) (Bridge.toCanonGamma.obj d.1).card
      (fun r ↦ (d.2.unop r).len) a :=
  (isPlaced_round γ hz).labelled (tag := fun _ ↦ roundLabel γ)
    (fun _ ↦ (roundLabel γ).continuous.continuousOn) g

/-- **The moving configurations have minima only.** -/
theorem hasCriticalPointsIn_round (hz : CobordismLow.Local.face z ∈ pairCorner)
    {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, I)) :
    HasCriticalPointsIn CriticalData.IsMinimum (roundLabelled γ hz g) := by
  intro p C hC hcrit
  obtain ⟨i, u, hu, he⟩ := ((isPlaced_round γ hz).mem_total_family_iff g p).1 p.2
  let ha : ∀ i, ContinuousOn ((fun _ ↦ roundLabel γ : Fin (roundPatches z γ).num → _) i)
      ((roundPatches z γ).dom i) := fun _ ↦ (roundLabel γ).continuous.continuousOn
  have hP := (isPlaced_round γ hz).isPatchOf_labelled ha g i
    fun j ↦ (Sites.subsingleton_toList _).elim j i
  have hv := (isPlaced_round γ hz).value_labelled ha g p hu he
  have hp : p.1 = inclPoint 3 ((spreadPoint (u, g p.1.2),
      foldTimes 1 roundProfile (u, g p.1.2)), p.1.2) := by
    rw [inclPoint_eq]
    exact Prod.ext he.symm rfl
  obtain ⟨⟨hY, hdX⟩, hdata⟩ := hP.fold_criticalData (ε := (1 : ℝ)) one_ne_zero
    ((isSmoothAlongFibres_roundProfile.pullback g.continuous).mono fun _ _ ↦ trivial)
    (fun _ _ ↦ ⟨by simp [foldTimes], by simp [foldTimes]⟩) (q := (u, p.1.2)) hu hp
    (M := roundFrame γ (u, g p.1.2)) (fun j ↦ by rw [hv]; rfl)
    (rotatedFrames.aligned (γ (g p.1.2)) 0).1 hC hcrit
  refine hdata DimensionTwo.Framed.isKernelDetermined_isMinimum fun J hJ ↦ ?_
  refine Sites.IsAligned.isMinimum (rotatedFrames.aligned (γ (g p.1.2)) _) hJ.hessian ?_
  have ht : foldTimes 1 roundProfile (u, g p.1.2) = ![u 0, roundProfile (u 0, g p.1.2)] := by
    simp only [foldTimes]
    rw [show u 1 = 0 from hY]
    simp
  have hu' : ![u 0, roundProfile (u 0, g p.1.2)] ∈ (faceGrid roundGrid z).span (g p.1.2) := by
    rw [← ht]
    exact hu
  exact (roundProfile_critical hz hu' hdX).2.2

end CobordismProgram.Oriented

end
