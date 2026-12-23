/-
The faces of the two strands of a crossing of marked links.
-/
import Canon.Bridge.Proofs.Skein.Marked.CrossingPieces
import Canon.Bridge.Proofs.Skein.Marked.StrandTimes
import Canon.Bridge.Proofs.Skein.Marked.Windows

/-!
# Faces at a crossing

Let the bands of a good link with an axis cross in a ball, and let both smoothings be links.  The
face of a strand is the side to which the axis points at the middle of the strand, seen in the
ball.  When the two strands are on one component, or both on components with ends, they have the
same face: some part of the link outside the middle joins a tip of one strand to one of the other,
or joins each to an end, and together with a corner it lies in one band of a smoothing, where
sides cannot change, and at the ends all normals point upwards.  So the vertical direction of the
ball can be matched with both framings at once.

## Main result

* `Skein.MarkedBridge.faceVol_mul_pos`
-/

noncomputable section

open Set Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

/-! ### Strands in a ball -/

variable {F : Type*} {φ : EuclideanSpace ℝ (Fin 3) → F × ℝ}

/-- The points of the middles of the strands. -/
def crossingMiddle (φ : EuclideanSpace ℝ (Fin 3) → F × ℝ) : Set (F × ℝ) :=
  {x | ∃ X : ℝ, |X| < 5 / 2 ∧ ∃ s ∈ Icc (-1 : ℝ) 1,
    x = φ (overStrip (X, s)) ∨ x = φ (underStrip (X, s))}

/-- The upper strand within three is in the ball. -/
theorem overStrip_mem_standardBall {X s : ℝ} (hX : |X| ≤ 3) (hs : s ∈ Icc (-1 : ℝ) 1) :
    overStrip (X, s) ∈ standardBall := by
  intro i
  have := hill_nonneg X
  have := hill_le_one X
  fin_cases i
  · simpa [overStrip] using hX
  · show |overStrip (X, s) 1| ≤ 3
    rw [show overStrip (X, s) 1 = s / 4 by simp [overStrip]]
    exact abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · show |overStrip (X, s) 2| ≤ 3
    rw [show overStrip (X, s) 2 = hill X by simp [overStrip]]
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The lower strand within three is in the ball. -/
theorem underStrip_mem_standardBall {X s : ℝ} (hX : |X| ≤ 3) (hs : s ∈ Icc (-1 : ℝ) 1) :
    underStrip (X, s) ∈ standardBall := by
  intro i
  have := hill_nonneg X
  have := hill_le_one X
  fin_cases i
  · show |underStrip (X, s) 0| ≤ 3
    rw [show underStrip (X, s) 0 = s / 4 by simp [underStrip]]
    exact abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · simpa [underStrip] using hX
  · show |underStrip (X, s) 2| ≤ 3
    rw [show underStrip (X, s) 2 = -hill X by simp [underStrip]]
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Different strands have no common point. -/
theorem overStrip_ne_underStrip {X Y s s' : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1)
    (hs' : s' ∈ Icc (-1 : ℝ) 1) : overStrip (X, s) ≠ underStrip (Y, s') := fun e =>
  zero_ne_one (eq_of_crossStrip_eq (w := 0) (w' := 1) (p := (X, s)) (q := (Y, s'))
    (abs_le.2 hs) (abs_le.2 hs') (by simpa using e))

variable [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  (o : ManifoldOrientation (𝓡∂ 2) F) [T2Space F] {B : Set F} {n m n' m' : ℕ}
  {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
  {c' : Fin n' → ℝ × ℝ → F × ℝ} {a' : Fin m' → ℝ × ℝ → F × ℝ}

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- A part of a rectangle is a piece. -/
theorem isPiece_alongMap_arc (h : IsBandSystem thickeningModel c a) (j : Fin m) {r r' : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (hr' : r' ∈ Icc (0 : ℝ) 1) (hne : r ≠ r') :
    IsPiece (a j ∘ alongMap r r') := by
  have hm : MapsTo (alongMap r r') bandRect bandRect := fun p hp =>
    ⟨uIcc_subset_Icc hr hr' (mem_uIcc_alongMap r r' hp), hp.2⟩
  refine ⟨(h.2.1 j).comp (contDiff_alongMap r r').contMDiff.contMDiffOn hm, fun p hp v w hvw => ?_⟩
  have hd : DifferentiableAt ℝ (alongMap r r') p :=
    ((contDiff_alongMap r r').differentiable (by simp)) p
  rw [mfderivWithin_comp p (((h.2.1 j).mdifferentiableOn (by simp)) _ (hm hp))
      hd.mdifferentiableAt.mdifferentiableWithinAt hm (TangleStack.uniqueMDiffOn_bandRect p hp),
    mfderivWithin_eq_fderivWithin, hd.fderivWithin (uniqueDiffOn_rect p hp)] at hvw
  exact alongMap_fderiv_injective hne p (h.2.2.1 j _ (hm hp) hvw)

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- A part of an annulus is a piece. -/
theorem isPiece_alongMap_loop (h : IsBandSystem thickeningModel c a) (i : Fin n) {r r' : ℝ}
    (hne : r ≠ r') : IsPiece (c i ∘ alongMap r r') := by
  refine ⟨((h.1.1 i).comp (contDiff_alongMap r r').contMDiff).contMDiffOn,
    fun p hp v w hvw => ?_⟩
  have hd : DifferentiableAt ℝ (alongMap r r') p :=
    ((contDiff_alongMap r r').differentiable (by simp)) p
  rw [mfderiv_comp_mfderivWithin p ((h.1.1 i).mdifferentiableAt (by simp))
      hd.mdifferentiableAt.mdifferentiableWithinAt (TangleStack.uniqueMDiffOn_bandRect p hp),
    mfderivWithin_eq_fderivWithin, hd.fderivWithin (uniqueDiffOn_rect p hp)] at hvw
  exact alongMap_fderiv_injective hne p (h.1.2.2.1 i _ _ (abs_le.2 hp.2) hvw)

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [TopologicalSpace F] in
/-- Outside the middles of the strands a link lies in its smoothings. -/
theorem IsSmoothedAt.mem {L L' : Set (F × ℝ)} {σ τ : ℝ} (h : IsSmoothedAt φ L L' σ τ)
    (hL : L ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall)) {x : F × ℝ} (hx : x ∈ L)
    (hmid : x ∉ crossingMiddle φ) : x ∈ L' := by
  by_cases hb : x ∈ φ '' standardBall
  · obtain ⟨P, hP, rfl⟩ := hL.subset ⟨hx, hb⟩
    rcases isTip_or_middle hP with ht | ⟨X, hX, s, hs, e⟩
    · exact h.tips P ht
    · exact absurd ⟨X, hX, s, hs, e.imp (congrArg φ) (congrArg φ)⟩ hmid
  · exact h.outside ⟨hx, hb⟩

omit [T2Space F] in
/-- At a tip the factors between face, link and smoothing multiply. -/
theorem mul_eq_of_faceVol (hφd : ∀ p, Injective (mfderiv (𝓡 3) thickeningModel φ p))
    {P : EuclideanSpace ℝ (Fin 3)} {k d b : ℝ}
    (hk : ∀ w, faceVol o φ P w = k * frameVol o c a (φ P) w)
    (hd : ∀ w, frameVol o c a (φ P) w = d * frameVol o c' a' (φ P) w)
    (hb : ∀ w, faceVol o φ P w = b * frameVol o c' a' (φ P) w) : k * d = b := by
  set D : EuclideanSpace ℝ (Fin 3) →L[ℝ] Vec3 := mfderiv (𝓡 3) thickeningModel φ P
  have hi : LinearIndependent ℝ ![D (axisVec 0), D (axisVec 1)] := by
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    rw [← map_smul, ← map_smul, ← map_add] at hxy
    have h0 := hφd P (hxy.trans (map_zero D).symm)
    exact ⟨by simpa [axisVec] using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h0,
      by simpa [axisVec] using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h0⟩
  obtain ⟨w, hw⟩ := exists_vol_ne_zero o (φ P).1 hi
  have hw' : faceVol o φ P w ≠ 0 := hw
  refine mul_right_cancel₀ (b := frameVol o c' a' (φ P) w) (right_ne_zero_of_mul (hb w ▸ hw')) ?_
  rw [mul_assoc, ← hd, ← hk, ← hb]

omit [T2Space F] in
/-- The sign of the upward vector at an end and that of the axis along the rectangle agree. -/
theorem frameVol_end_mul_pos (h : IsGoodParam B c a) {j : Fin m} {v : ℝ → Vec3}
    (hv : IsNormal (a j) (fun _ => 0) v) {e : ℝ} (he : e = 0 ∨ e = 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < frameVol o c a (a j (e, 0)) (0, 1) * frameVol o c a (a j (t, 0)) (v t) := by
  have hR : IsRectBand (𝓡∂ 2) (a j) := ⟨h.1.1.2.1 j, h.1.1.2.2.1 j,
    fun p hp q hq e' => (h.1.1.2.2.2.1 j j p hp q hq e').2, h.1.1.2.2.2.2.1 j⟩
  have hmem : ∀ r ∈ Icc (0 : ℝ) 1, ((r, 0) : ℝ × ℝ) ∈ bandRect := fun r hr => ⟨hr, by norm_num⟩
  have he' : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
  have hpos := mul_vol_normal_pos o hR (h.1.2.1 j) (h.2 j) contDiffOn_const
    (fun _ _ => (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1)) hv
  obtain ⟨b, rfl⟩ : ∃ b, e = endTime b := by
    rcases he with rfl | rfl
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  obtain ⟨r, hr, hvr⟩ := hv.2.2 b
  have h1 := hpos _ he'
  rw [hvr, show ((0, r) : Vec3) = r • ((0, 1) : Vec3) by simp, vol_smul_right] at h1
  have h2 := hpos t ht
  rw [frameVol_arc o h.1.1 j (hmem _ he'), frameVol_arc o h.1.1 j (hmem _ ht)]
  set ε := vol o (a j (0, 0)).1 (bandVel (a j) (0, 0)) (bandAcross (a j) (0, 0)) (0, 1)
  rw [mul_left_comm] at h1
  have h3 := mul_pos (pos_of_mul_pos_right h1 hr.le) h2
  rw [mul_mul_mul_comm] at h3
  exact pos_of_mul_pos_right h3 (mul_self_nonneg ε)

omit [T2Space F] in
/-- Two ends in one band of a good link have upward vectors on one side. -/
theorem frameVol_ends_mul_pos (h : IsGoodParam B c a) {x y : F × ℝ} {k : Fin n ⊕ Fin m}
    (hx : x ∈ tangleBand c a k) (hy : y ∈ tangleBand c a k)
    (hxb : x ∈ thickeningModel.boundary (F × ℝ)) (hyb : y ∈ thickeningModel.boundary (F × ℝ)) :
    0 < frameVol o c a x (0, 1) * frameVol o c a y (0, 1) := by
  cases k with
  | inl i =>
    obtain ⟨p, hp, rfl⟩ := hx
    exact absurd hxb ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      (h.1.1.1.2.2.2.2 i p.1 p.2 (abs_le.2 hp.2)))
  | inr j =>
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨q, hq, rfl⟩ := hy
    have hR : IsRectBand (𝓡∂ 2) (a j) := ⟨h.1.1.2.1 j, h.1.1.2.2.1 j,
      fun p hp q hq e' => (h.1.1.2.2.2.1 j j p hp q hq e').2, h.1.1.2.2.2.2.1 j⟩
    rw [frameVol_arc o h.1.1 j hp, frameVol_arc o h.1.1 j hq]
    exact vol_up_mul_pos_of_isUntwistedBand o hR (h.1.2.1 j) (h.2 j) (h.1.2.2.2 j) hp
      ((h.1.1.2.2.2.2.1 j p hp).1 hxb) hq ((h.1.1.2.2.2.2.1 j q hq).1 hyb)

omit [T2Space F] in
/-- The axis of an annulus stays on one side. -/
theorem frameVol_loop_mul_pos (h : IsBandSystem thickeningModel c a) {i : Fin n}
    {l : ℝ → FramedPoint F} (hl : ContMDiff 𝓘(ℝ) thickeningModel.tangent ∞ l)
    (hp : ∀ t, (l t).proj = c i (t, 0))
    (hi : ∀ t, LinearIndependent ℝ
      ![loopVel (c i) (t, 0), loopAcross (c i) (t, 0), (l t).vector]) (t t' : ℝ) :
    0 < frameVol o c a (c i (t, 0)) (l t).vector *
      frameVol o c a (c i (t', 0)) (l t').vector := by
  have hγ : ContDiffOn ℝ ∞ (fun t : ℝ => ((t, 0) : ℝ × ℝ)) univ :=
    contDiffOn_id.prodMk contDiffOn_const
  have hfield : ∀ v : ℝ × ℝ, ContinuousOn (fun t => (⟨c i (t, 0),
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (c i) univ (t, 0) v⟩ : FramedPoint F)) univ :=
    fun v => (contMDiffOn_field (h.1.1 i).contMDiffOn uniqueDiffOn_univ hγ
      (contDiffOn_const (c := v)) fun _ _ => mem_univ _).continuousOn
  rw [frameVol_loop o h i (by simp), frameVol_loop o h i (by simp)]
  have := vol_mul_pos_of_isPreconnected o (s := (univ : Set ℝ)) isPreconnected_univ
    (hfield (1, 0)) (hfield (0, 1)) hl.continuous.continuousOn (fun _ _ => rfl)
    (fun q _ => congrArg Prod.fst (hp q))
    (fun q _ => by
      rw [mfderivWithin_univ]
      exact mul_ne_zero (chartSign_ne_zero o _) (det3_ne_zero_of_linearIndependent (hi q)))
    (mem_univ t) (mem_univ t')
  rw [mfderivWithin_univ] at this
  exact this

/-- The product of the signs along a chain. -/
theorem mul_pos_of_chain {k₀ k k₀' k' d d' b b' : ℝ} (h₁ : 0 < k₀ * k) (h₂ : 0 < k₀' * k')
    (hb : 0 < b * b') (e : k * d = b) (e' : k' * d' = b') : 0 < k₀ * k₀' * (d * d') := by
  subst e e'
  have hne : k ≠ 0 ∧ k' ≠ 0 := ⟨right_ne_zero_of_mul h₁.ne', right_ne_zero_of_mul h₂.ne'⟩
  have hq : 0 < (k * k') ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hne.1 hne.2)
  nlinarith [mul_pos (mul_pos h₁ h₂) hb]

/-- Two strands on one annulus have the same face. -/
theorem faceVol_mul_pos_of_loop (hφs : ContMDiff (𝓡 3) thickeningModel ∞ φ)
    (hφd : ∀ p, Injective (mfderiv (𝓡 3) thickeningModel φ p)) (hφi : InjOn φ standardBall)
    (h : IsBandSystem thickeningModel c a)
    (hcr : bandSystemSet c a ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (hpart : ∀ σ τ : ℝ, |σ| = 1 → |τ| = 1 → ∃ (n' m' : ℕ) (c' : Fin n' → ℝ × ℝ → F × ℝ)
      (a' : Fin m' → ℝ × ℝ → F × ℝ), IsBandSystem thickeningModel c' a' ∧
        IsSmoothedAt φ (bandSystemSet c a) (bandSystemSet c' a') σ τ)
    {i : Fin n} {l : ℝ → FramedPoint F} (hl : ContMDiff 𝓘(ℝ) thickeningModel.tangent ∞ l)
    (hlp : ∀ t, (l t).proj = c i (t, 0))
    (hli : ∀ t, LinearIndependent ℝ
      ![loopVel (c i) (t, 0), loopAcross (c i) (t, 0), (l t).vector])
    {t₀ v e t₁ v' e' : ℝ} (hv : v ≠ 0) (he : |e| = 1) (hv' : v' ≠ 0) (he' : |e'| = 1)
    (ho : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      c i (t₀ + v * t, e * s) = φ (overStrip (t, s)))
    (hu : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      c i (t₁ + v' * t, e' * s) = φ (underStrip (t, s)))
    {r r' : ℝ} (hr : (l r).proj = φ (overStrip (0, 0)))
    (hr' : (l r').proj = φ (underStrip (0, 0))) :
    0 < faceVol o φ (overStrip (0, 0)) (l r).vector *
      faceVol o φ (underStrip (0, 0)) (l r').vector := by
  have habs : ∀ {x s : ℝ}, |x| = 1 → s ∈ Icc (-1 : ℝ) 1 → |x * s| ≤ 1 := fun hx hs => by
    rw [abs_mul, hx, one_mul]; exact abs_le.2 hs
  have hmem : ∀ {x : ℝ}, |x| ≤ 3 → x ∈ Icc (-3 : ℝ) 3 := fun hx => abs_le.1 hx
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  obtain ⟨σ, τ, hσ, hτ, k, hfree⟩ := exists_free_segment (t := t₀) (t' := t₁) hv hv'
    (fun X Y hX hY k e₂ => overStrip_ne_underStrip h0 h0 (hφi
      (overStrip_mem_standardBall (X := X) (by linarith) h0)
      (underStrip_mem_standardBall (X := Y) (by linarith) h0)
      (by rw [← ho X (hmem (by linarith)) 0 h0, ← hu Y (hmem (by linarith)) 0 h0, mul_zero,
        mul_zero, e₂, apply_add_int_of_periodic (h.1.2.1 i)])))
    (fun X Y hX hY k hk e₂ => by
      have := hφi (overStrip_mem_standardBall (X := X) (by linarith) h0)
        (overStrip_mem_standardBall (X := Y) (by linarith) h0)
        (by rw [← ho X (hmem (by linarith)) 0 h0, ← ho Y (hmem (by linarith)) 0 h0, e₂,
          apply_add_int_of_periodic (h.1.2.1 i)])
      have hXY : X = Y := by
        simpa [overStrip] using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) this
      subst hXY
      exact hk (by exact_mod_cast (by linarith : (k : ℝ) = 0)))
  obtain ⟨n', m', c', a', h', hs⟩ := hpart σ τ hσ hτ
  set A := t₀ + v * (5 / 2 * σ)
  set Z := t₁ + v' * (5 / 2 * τ) + k
  have hX : |5 / 2 * σ| ≤ 3 := by rw [abs_mul, hσ]; norm_num
  have hY : |5 / 2 * τ| ≤ 3 := by rw [abs_mul, hτ]; norm_num
  have hA : c i (A, 0) = φ (overStrip (5 / 2 * σ, 0)) := by
    rw [← ho _ (hmem hX) 0 h0, mul_zero]
  have hZ : c i (Z, 0) = φ (underStrip (5 / 2 * τ, 0)) := by
    rw [← hu _ (hmem hY) 0 h0, mul_zero, apply_add_int_of_periodic (h.1.2.1 i)]
  have hAZ : A ≠ Z := fun e₂ => overStrip_ne_underStrip h0 h0
    (hφi (overStrip_mem_standardBall hX h0) (underStrip_mem_standardBall hY h0)
      (by rw [← hA, ← hZ, e₂]))
  -- the part of the annulus between the tips
  have himg : (c i ∘ alongMap A Z) '' bandRect ⊆ bandSystemSet c a := by
    rintro _ ⟨p, hp, rfl⟩
    exact .inl ⟨i, _, _, abs_le.2 hp.2, rfl⟩
  have himg' : (c i ∘ alongMap A Z) '' bandRect ⊆ bandSystemSet c' a' := by
    rintro _ ⟨p, hp, rfl⟩
    refine hs.mem hcr (himg ⟨p, hp, rfl⟩) ?_
    rintro ⟨X, hX, s, hs', e₂ | e₂⟩
    · rw [← ho X (hmem (by linarith)) s hs'] at e₂
      obtain ⟨-, -, k', hk'⟩ := h.1.2.2.2.1 i i _ _ _ _ (abs_le.2 hp.2) (habs he hs') e₂
      exact (hfree _ (mem_uIcc_alongMap A Z hp) X hX k').1 hk'
    · rw [← hu X (hmem (by linarith)) s hs'] at e₂
      obtain ⟨-, -, k', hk'⟩ := h.1.2.2.2.1 i i _ _ _ _ (abs_le.2 hp.2) (habs he' hs') e₂
      exact (hfree _ (mem_uIcc_alongMap A Z hp) X hX k').2 hk'
  obtain ⟨d, hd, hde⟩ :=
    exists_frameVol_common_piece o h h' (isPiece_alongMap_loop h i hAZ) himg himg'
  obtain ⟨ko, hko, hkoe⟩ := exists_faceVol_overStrip o hφs hφd h fun t ht s hs' =>
    .inl ⟨i, _, _, habs he hs', ho t ht s hs'⟩
  obtain ⟨ku, hku, hkue⟩ := exists_faceVol_underStrip o hφs hφd h fun t ht s hs' =>
    .inl ⟨i, _, _, habs he' hs', hu t ht s hs'⟩
  obtain ⟨b, b', hb, hbe, hbe', -⟩ := exists_faceVol_corner o hφs hφd h' hσ hτ hs.corner
  have h1X : 1 ≤ |5 / 2 * σ| ∧ 1 ≤ |5 / 2 * τ| := by
    rw [abs_mul, hσ, abs_mul, hτ]; norm_num
  have hp0 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := mem_bandRect_end (.inl rfl) h0
  have hp1 : ((1 : ℝ), (0 : ℝ)) ∈ bandRect := mem_bandRect_end (.inr rfl) h0
  have ea : (c i ∘ alongMap A Z) (0, 0) = φ (overStrip (5 / 2 * σ, 0)) := by
    simpa [alongMap] using hA
  have ez : (c i ∘ alongMap A Z) (1, 0) = φ (underStrip (5 / 2 * τ, 0)) := by
    simpa [alongMap] using hZ
  have hq : 0 < ko 0 * ku 0 * (d (0, 0) * d (1, 0)) := mul_pos_of_chain
    (hko 0 (by norm_num) _ (hmem hX)) (hku 0 (by norm_num) _ (hmem hY)) hb
    (mul_eq_of_faceVol o hφd (hkoe _ (hmem hX) (.inr h1X.1)) (ea ▸ hde _ hp0) hbe)
    (mul_eq_of_faceVol o hφd (hkue _ (hmem hY) (.inr h1X.2)) (ez ▸ hde _ hp1) hbe')
  have hl2 := frameVol_loop_mul_pos o h hl hlp hli r r'
  rw [← hlp r, ← hlp r', hr, hr'] at hl2
  rw [hkoe 0 (by norm_num) (.inl rfl), hkue 0 (by norm_num) (.inl rfl)]
  have := (pos_iff_pos_of_mul_pos hq).2 (hd _ hp0 _ hp1)
  nlinarith [mul_pos this hl2]

/-- Two strands on rectangles have the same face. -/
theorem faceVol_mul_pos_of_arcs (hφs : ContMDiff (𝓡 3) thickeningModel ∞ φ)
    (hφd : ∀ p, Injective (mfderiv (𝓡 3) thickeningModel φ p)) (hφi : InjOn φ standardBall)
    (h : IsGoodParam B c a)
    (hcr : bandSystemSet c a ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (hpart : ∀ σ τ : ℝ, |σ| = 1 → |τ| = 1 → ∃ (n' m' : ℕ) (c' : Fin n' → ℝ × ℝ → F × ℝ)
      (a' : Fin m' → ℝ × ℝ → F × ℝ), IsGoodParam B c' a' ∧
        IsSmoothedAt φ (bandSystemSet c a) (bandSystemSet c' a') σ τ)
    {j j' : Fin m} {w w' : ℝ → Vec3} (hw : IsNormal (a j) (fun _ => 0) w)
    (hw' : IsNormal (a j') (fun _ => 0) w')
    {t₀ v e t₁ v' e' : ℝ} (hv : v ≠ 0) (he : |e| = 1) (hv' : v' ≠ 0) (he' : |e'| = 1)
    (ho : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      0 ≤ t₀ + v * t ∧ t₀ + v * t ≤ 1 ∧ a j (t₀ + v * t, e * s) = φ (overStrip (t, s)))
    (hu : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      0 ≤ t₁ + v' * t ∧ t₁ + v' * t ≤ 1 ∧ a j' (t₁ + v' * t, e' * s) = φ (underStrip (t, s)))
    {r r' : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hr' : r' ∈ Icc (0 : ℝ) 1)
    (hro : a j (r, 0) = φ (overStrip (0, 0))) (hru : a j' (r', 0) = φ (underStrip (0, 0))) :
    0 < faceVol o φ (overStrip (0, 0)) (w r) * faceVol o φ (underStrip (0, 0)) (w' r') := by
  have habs : ∀ {x s : ℝ}, |x| = 1 → s ∈ Icc (-1 : ℝ) 1 → x * s ∈ Icc (-1 : ℝ) 1 :=
    fun hx hs => abs_le.1 (by rw [abs_mul, hx, one_mul]; exact abs_le.2 hs)
  have hmem : ∀ {x : ℝ}, |x| ≤ 3 → x ∈ Icc (-3 : ℝ) 3 := fun hx => abs_le.1 hx
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hO : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      (t₀ + v * x, e * s) ∈ bandRect ∧ a j (t₀ + v * x, e * s) = φ (overStrip (x, s)) :=
    fun x hx s hs => ⟨⟨⟨(ho x hx s hs).1, (ho x hx s hs).2.1⟩, habs he hs⟩, (ho x hx s hs).2.2⟩
  have hU : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      (t₁ + v' * x, e' * s) ∈ bandRect ∧ a j' (t₁ + v' * x, e' * s) = φ (underStrip (x, s)) :=
    fun x hx s hs => ⟨⟨⟨(hu x hx s hs).1, (hu x hx s hs).2.1⟩, habs he' hs⟩, (hu x hx s hs).2.2⟩
  obtain ⟨q, q', σ, τ, hq, hq', hσ, hτ, hne, hne', hfree, hfree'⟩ :=
    exists_free_ends (P := j = j') hv hv' (fun x hx => (hO x hx 0 h0).1.1)
      (fun x hx => (hU x hx 0 h0).1.1) fun hjj X Y hX hY e₂ => overStrip_ne_underStrip h0 h0
        (hφi (overStrip_mem_standardBall (X := X) (by linarith) h0)
          (underStrip_mem_standardBall (X := Y) (by linarith) h0)
          (by rw [← (hO X (hmem (by linarith)) 0 h0).2, ← (hU Y (hmem (by linarith)) 0 h0).2,
            mul_zero, mul_zero, e₂, hjj]))
  obtain ⟨n', m', c', a', h', hs⟩ := hpart σ τ hσ hτ
  have hX : |5 / 2 * σ| ≤ 3 := by rw [abs_mul, hσ]; norm_num
  have hY : |5 / 2 * τ| ≤ 3 := by rw [abs_mul, hτ]; norm_num
  set A := t₀ + v * (5 / 2 * σ)
  set Z := t₁ + v' * (5 / 2 * τ)
  have hA : a j (A, 0) = φ (overStrip (5 / 2 * σ, 0)) := by
    rw [← (hO _ (hmem hX) 0 h0).2, mul_zero]
  have hZ : a j' (Z, 0) = φ (underStrip (5 / 2 * τ, 0)) := by
    rw [← (hU _ (hmem hY) 0 h0).2, mul_zero]
  have hAm : A ∈ Icc (0 : ℝ) 1 := (hO _ (hmem hX) 0 h0).1.1
  have hZm : Z ∈ Icc (0 : ℝ) 1 := (hU _ (hmem hY) 0 h0).1.1
  have hqm : q ∈ Icc (0 : ℝ) 1 := by rcases hq with rfl | rfl <;> simp
  have hqm' : q' ∈ Icc (0 : ℝ) 1 := by rcases hq' with rfl | rfl <;> simp
  have hp0 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := mem_bandRect_end (.inl rfl) h0
  have hp1 : ((1 : ℝ), (0 : ℝ)) ∈ bandRect := mem_bandRect_end (.inr rfl) h0
  -- the parts from the ends to the tips
  have himg : ∀ (i : Fin m) (x y : ℝ), x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      (a i ∘ alongMap x y) '' bandRect ⊆ bandSystemSet c a := by
    rintro i x y hx hy _ ⟨p, hp, rfl⟩
    exact .inr (mem_iUnion.2
      ⟨i, _, ⟨uIcc_subset_Icc hx hy (mem_uIcc_alongMap x y hp), hp.2⟩, rfl⟩)
  have himg' : ∀ (i : Fin m) (x y : ℝ), x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      (∀ s ∈ uIcc x y, ∀ X : ℝ, |X| < 5 / 2 →
        (i = j → s ≠ t₀ + v * X) ∧ (i = j' → s ≠ t₁ + v' * X)) →
      (a i ∘ alongMap x y) '' bandRect ⊆ bandSystemSet c' a' := by
    rintro i x y hx hy hxy _ ⟨p, hp, rfl⟩
    refine hs.mem hcr (himg i x y hx hy ⟨p, hp, rfl⟩) ?_
    have hpm : alongMap x y p ∈ bandRect :=
      ⟨uIcc_subset_Icc hx hy (mem_uIcc_alongMap x y hp), hp.2⟩
    rintro ⟨X, hX, s, hs', e₂ | e₂⟩
    · obtain ⟨hm, he₃⟩ := hO X (hmem (by linarith)) s hs'
      obtain ⟨hij, hpe⟩ := h.1.1.2.2.2.1 i j _ hpm _ hm (e₂.trans he₃.symm)
      exact (hxy _ (mem_uIcc_alongMap x y hp) X hX).1 hij (congrArg Prod.fst hpe)
    · obtain ⟨hm, he₃⟩ := hU X (hmem (by linarith)) s hs'
      obtain ⟨hij, hpe⟩ := h.1.1.2.2.2.1 i j' _ hpm _ hm (e₂.trans he₃.symm)
      exact (hxy _ (mem_uIcc_alongMap x y hp) X hX).2 hij (congrArg Prod.fst hpe)
  have hso := himg' j q A hqm hAm fun s hsm X hX =>
    ⟨fun _ => (hfree s hsm X hX).1, fun hjj => (hfree s hsm X hX).2 hjj⟩
  have hsu := himg' j' q' Z hqm' hZm fun s hsm X hX =>
    ⟨fun hjj => (hfree' s hsm X hX).2 hjj.symm, fun _ => (hfree' s hsm X hX).1⟩
  have hfo := isPiece_alongMap_arc h.1.1 j hqm hAm hne.symm
  have hfu := isPiece_alongMap_arc h.1.1 j' hqm' hZm hne'.symm
  obtain ⟨d, hd, hde⟩ := exists_frameVol_common_piece o h.1.1 h'.1.1 hfo (himg j q A hqm hAm) hso
  obtain ⟨d', hd', hde'⟩ :=
    exists_frameVol_common_piece o h.1.1 h'.1.1 hfu (himg j' q' Z hqm' hZm) hsu
  obtain ⟨K, hK⟩ := exists_subset_tangleBand h'.1.1 hfo.smooth.continuousOn hso
  obtain ⟨K', hK'⟩ := exists_subset_tangleBand h'.1.1 hfu.smooth.continuousOn hsu
  obtain ⟨ko, hko, hkoe⟩ := exists_faceVol_overStrip o hφs hφd h.1.1 fun t ht s hs' =>
    .inr (mem_iUnion.2 ⟨j, _, (hO t ht s hs').1, (hO t ht s hs').2⟩)
  obtain ⟨ku, hku, hkue⟩ := exists_faceVol_underStrip o hφs hφd h.1.1 fun t ht s hs' =>
    .inr (mem_iUnion.2 ⟨j', _, (hU t ht s hs').1, (hU t ht s hs').2⟩)
  obtain ⟨b, b', hb, hbe, hbe', K₀, hK₀, hK₀'⟩ :=
    exists_faceVol_corner o hφs hφd h'.1.1 hσ hτ hs.corner
  have eo : (a j ∘ alongMap q A) (1, 0) = φ (overStrip (5 / 2 * σ, 0)) := by
    simpa [alongMap] using hA
  have eu : (a j' ∘ alongMap q' Z) (1, 0) = φ (underStrip (5 / 2 * τ, 0)) := by
    simpa [alongMap] using hZ
  have eq : (a j ∘ alongMap q A) (0, 0) = a j (q, 0) := by simp [alongMap]
  have eq' : (a j' ∘ alongMap q' Z) (0, 0) = a j' (q', 0) := by simp [alongMap]
  have h1X : 1 ≤ |5 / 2 * σ| ∧ 1 ≤ |5 / 2 * τ| := by
    rw [abs_mul, hσ, abs_mul, hτ]; norm_num
  have hchain : 0 < ko 0 * ku 0 * (d (1, 0) * d' (1, 0)) := mul_pos_of_chain
    (hko 0 (by norm_num) _ (hmem hX)) (hku 0 (by norm_num) _ (hmem hY)) hb
    (mul_eq_of_faceVol o hφd (hkoe _ (hmem hX) (.inr h1X.1)) (eo ▸ hde _ hp1) hbe)
    (mul_eq_of_faceVol o hφd (hkue _ (hmem hY) (.inr h1X.2)) (eu ▸ hde' _ hp1) hbe')
  -- both ends are in one band of the smoothing
  have e₁ : K = K₀ := tangleBand_unique h'.1.1 (eo ▸ hK (mem_image_of_mem _ hp1)) hK₀
  have e₂ : K' = K₀ := tangleBand_unique h'.1.1 (eu ▸ hK' (mem_image_of_mem _ hp1)) hK₀'
  subst e₁ e₂
  have hbd : ∀ (i : Fin m) (x : ℝ), x = 0 ∨ x = 1 →
      a i (x, 0) ∈ thickeningModel.boundary (F × ℝ) := fun i x hx =>
    (h.1.1.2.2.2.2.1 i (x, 0) (mem_bandRect_end hx h0)).2 hx
  have hup := frameVol_ends_mul_pos o h' (eq ▸ hK (mem_image_of_mem _ hp0))
    (eq' ▸ hK' (mem_image_of_mem _ hp0)) (hbd j q hq) (hbd j' q' hq')
  have h1 := frameVol_end_mul_pos o h hw hq hr
  have h2 := frameVol_end_mul_pos o h hw' hq' hr'
  rw [hro, ← eq, hde _ hp0, eq] at h1
  rw [hru, ← eq', hde' _ hp0, eq'] at h2
  rw [hkoe 0 (by norm_num) (.inl rfl), hkue 0 (by norm_num) (.inl rfl)]
  set U := frameVol o c' a' (a j (q, 0)) (0, 1)
  set U' := frameVol o c' a' (a j' (q', 0)) (0, 1)
  set S := frameVol o c a (φ (overStrip (0, 0))) (w r)
  set S' := frameVol o c a (φ (underStrip (0, 0))) (w' r')
  have hDD : 0 < d (1, 0) * d' (1, 0) * (d (0, 0) * d' (0, 0)) := by
    nlinarith [mul_pos (hd _ hp1 _ hp0) (hd' _ hp1 _ hp0)]
  have hSS : 0 < d (0, 0) * d' (0, 0) * (S * S') := by
    refine (pos_iff_pos_of_mul_pos (b := U * U') ?_).2 hup
    nlinarith [mul_pos h1 h2]
  have hpos := mul_pos (mul_pos hchain hDD) hSS
  nlinarith [mul_self_pos.2 (left_ne_zero_of_mul hDD.ne'),
    mul_self_pos.2 (left_ne_zero_of_mul hSS.ne')]

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- A band of the picture whose middle is a point of an annulus runs along that annulus. -/
theorem exists_loop_strip (h : IsBandSystem thickeningModel c a)
    {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hσ : IsCrossStrip c φ σ ∨ IsArcCrossStrip a φ σ)
    {i : Fin n} {r : ℝ} (hr : c i (r, 0) = φ (σ (0, 0))) :
    ∃ t₀ v e : ℝ, v ≠ 0 ∧ |e| = 1 ∧ ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      c i (t₀ + v * t, e * s) = φ (σ (t, s)) := by
  have h3 : (0 : ℝ) ∈ Icc (-3 : ℝ) 3 := by norm_num
  have h1 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  rcases hσ with ⟨i', t₀, v, e, hv, he, hs⟩ | ⟨j, t₀, v, e, hv, he, hs⟩
  · obtain ⟨rfl, -⟩ := h.1.2.2.2.1 i i' r 0 _ _ (by simp) (by simp)
      (hr.trans (hs 0 h3 0 h1).symm)
    exact ⟨t₀, v, e, hv, he, hs⟩
  · obtain ⟨h₀, h₁, e₂⟩ := hs 0 h3 0 h1
    have hx : φ (σ (0, 0)) ∈ bandSet c := ⟨i, r, 0, by simp, hr⟩
    exact (disjoint_left.1 h.2.2.2.2.2 hx
      (mem_iUnion.2 ⟨j, _, ⟨⟨h₀, h₁⟩, by simp⟩, e₂⟩)).elim

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- A band of the picture whose middle is a point of a rectangle runs along that rectangle. -/
theorem exists_arc_strip (h : IsBandSystem thickeningModel c a)
    {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hσ : IsCrossStrip c φ σ ∨ IsArcCrossStrip a φ σ)
    {j : Fin m} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hrσ : a j (r, 0) = φ (σ (0, 0))) :
    ∃ t₀ v e : ℝ, v ≠ 0 ∧ |e| = 1 ∧ ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      0 ≤ t₀ + v * t ∧ t₀ + v * t ≤ 1 ∧ a j (t₀ + v * t, e * s) = φ (σ (t, s)) := by
  have h3 : (0 : ℝ) ∈ Icc (-3 : ℝ) 3 := by norm_num
  have h1 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  rcases hσ with ⟨i, t₀, v, e, hv, he, hs⟩ | ⟨j', t₀, v, e, hv, he, hs⟩
  · have hx : φ (σ (0, 0)) ∈ bandSet c := ⟨i, _, _, by simp, hs 0 h3 0 h1⟩
    exact (disjoint_left.1 h.2.2.2.2.2 hx (mem_iUnion.2 ⟨j, (r, 0), ⟨hr, h1⟩, hrσ⟩)).elim
  · obtain ⟨h₀, h₁, e₂⟩ := hs 0 h3 0 h1
    obtain ⟨rfl, -⟩ := h.2.2.2.1 j' j _ ⟨⟨h₀, h₁⟩, by simp⟩ (r, 0) ⟨hr, h1⟩
      (e₂.trans hrσ.symm)
    exact ⟨t₀, v, e, hv, he, hs⟩

/-- **The two strands have the same face** when they are on one component or both on components
with ends: good parametrisations of a link with exact bands of a crossing in a ball and of both
smoothings are given, with an axis of the first along middle lines which end over marked
points. -/
theorem faceVol_mul_pos (hφs : ContMDiff (𝓡 3) thickeningModel ∞ φ)
    (hφd : ∀ p, Injective (mfderiv (𝓡 3) thickeningModel φ p)) (hφi : InjOn φ standardBall)
    (h : IsGoodParam B c a) (hmid : ∀ j b, (a j (endTime b, 0)).1 ∈ B)
    {loop : Fin n → ℝ → FramedPoint F} {arc : Fin m → ℝ → FramedPoint F}
    (hT : IsAxis B c a loop arc)
    (hover : IsCrossStrip c φ overStrip ∨ IsArcCrossStrip a φ overStrip)
    (hunder : IsCrossStrip c φ underStrip ∨ IsArcCrossStrip a φ underStrip)
    (hcr : bandSystemSet c a ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    {n₀ m₀ n₁ m₁ : ℕ} {c₀ : Fin n₀ → ℝ × ℝ → F × ℝ} {a₀ : Fin m₀ → ℝ × ℝ → F × ℝ}
    {c₁ : Fin n₁ → ℝ × ℝ → F × ℝ} {a₁ : Fin m₁ → ℝ × ℝ → F × ℝ}
    (h₀ : IsGoodParam B c₀ a₀) (h₁ : IsGoodParam B c₁ a₁)
    (hs₀ : bandSystemSet c₀ a₀ ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall))
    (hs₁ : bandSystemSet c₁ a₁ ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall))
    (hd₀ : bandSystemSet c a \ φ '' standardBall = bandSystemSet c₀ a₀ \ φ '' standardBall)
    (hd₁ : bandSystemSet c a \ φ '' standardBall = bandSystemSet c₁ a₁ \ φ '' standardBall)
    {z z' : FramedPoint F} (hz : z.proj = φ (overStrip (0, 0)))
    (hz' : z'.proj = φ (underStrip (0, 0)))
    (hsame : (∃ i, z ∈ range (loop i) ∧ z' ∈ range (loop i)) ∨
      ((∃ j, z ∈ arc j '' Icc 0 1) ∧ ∃ j, z' ∈ arc j '' Icc 0 1)) :
    0 < faceVol o φ (overStrip (0, 0)) z.vector * faceVol o φ (underStrip (0, 0)) z'.vector := by
  have hpart : ∀ σ τ : ℝ, |σ| = 1 → |τ| = 1 → ∃ (n' m' : ℕ) (c' : Fin n' → ℝ × ℝ → F × ℝ)
      (a' : Fin m' → ℝ × ℝ → F × ℝ), IsGoodParam B c' a' ∧
        IsSmoothedAt φ (bandSystemSet c a) (bandSystemSet c' a') σ τ := fun σ τ hσ hτ =>
    (exists_isSmoothedAt hs₀ hs₁ hd₀ hd₁ hσ hτ).elim (fun hs => ⟨_, _, _, _, h₀, hs⟩)
      fun hs => ⟨_, _, _, _, h₁, hs⟩
  rcases hsame with ⟨i, ⟨r, rfl⟩, ⟨r', rfl⟩⟩ | ⟨⟨j, r, hr, rfl⟩, j', r', hr', rfl⟩
  · obtain ⟨t₀, v, e, hv, he, ho⟩ :=
      exists_loop_strip h.1.1 hover ((hT.2.1 i r).symm.trans hz)
    obtain ⟨t₁, v', e', hv', he', hu⟩ :=
      exists_loop_strip h.1.1 hunder ((hT.2.1 i r').symm.trans hz')
    exact faceVol_mul_pos_of_loop o hφs hφd hφi h.1.1 hcr
      (fun σ τ hσ hτ => by
        obtain ⟨n', m', c', a', hg, hs⟩ := hpart σ τ hσ hτ
        exact ⟨n', m', c', a', hg.1.1, hs⟩)
      (hT.1.loops.smooth i) (hT.2.1 i) (hT.2.2.1 i) hv he hv' he' ho hu hz hz'
  · have hlev : ∀ j, coreLevel B (a j) = fun _ => (0 : ℝ) := by
      intro j
      have key : ∀ b, endLevel B (a j) (endTime b) = 0 := fun b => by
        have hb : endTime b ∈ ({0, 1} : Set ℝ) := by cases b <;> simp [endTime]
        have hb' : endTime b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [endTime]
        obtain ⟨hm, hB⟩ := Classical.epsilon_spec
          (p := fun s => s ∈ Icc (-1 : ℝ) 1 ∧ (a j (endTime b, s)).1 ∈ B)
          ⟨0, by norm_num, hmid j b⟩
        exact congrArg Prod.snd ((h.1.2.2.1 j _ hb).unique
          (y₁ := (endTime b, endLevel B (a j) (endTime b))) (y₂ := (endTime b, 0))
          ⟨⟨hb', hm⟩, rfl, hB⟩ ⟨⟨hb', by norm_num⟩, rfl, hmid j b⟩)
      funext t
      have e0 := key false
      have e1 := key true
      simp only [endTime, cond_false, cond_true] at e0 e1
      simp [coreLevel, levelLine, e0, e1]
    have hproj : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (arc j t).proj = a j (t, 0) := fun j t ht => by
      rw [hT.2.2.2.1 j t ht, hlev]
    obtain ⟨t₀, v, e, hv, he, ho⟩ :=
      exists_arc_strip h.1.1 hover hr ((hproj j r hr).symm.trans hz)
    obtain ⟨t₁, v', e', hv', he', hu⟩ :=
      exists_arc_strip h.1.1 hunder hr' ((hproj j' r' hr').symm.trans hz')
    have hn : ∀ j, IsNormal (a j) (fun _ => 0) fun t => (arc j t).vector := fun j => by
      have := hT.2.2.2.2 j
      rwa [hlev] at this
    exact faceVol_mul_pos_of_arcs o hφs hφd hφi h hcr hpart (hn j) (hn j') hv he hv' he' ho hu
      hr hr'
      ((hproj j r hr).symm.trans hz) ((hproj j' r' hr').symm.trans hz')

end Skein.MarkedBridge
