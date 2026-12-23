import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.CurveIso
import Canon.Lemmas.CobordismLow.Padding

/-!
# Composites with cylinders

A framed 1-bordism preceded or followed by a cylinder is isomorphic to it. On the right the
surface is the same. On the left it is moved in time: a change of time, increasing, the identity
near and beyond both ends and a translation in the middle, is the identity on the framing except
on the straight lines near the ends, where the change of frame has no negative real direction in
its first row and so has a continuous angle that vanishes at the ends.

## Main results

* `CobordismLow.FramedBordism.nonempty_comp_cylinder_iso`,
  `CobordismLow.FramedBordism.nonempty_cylinder_comp_iso`.
-/

open Set Filter Topology Real CategoryTheory
open scoped ContDiff

noncomputable section

namespace CobordismLow

open FramedSurface

/-- A smooth change of time with velocity nowhere zero which is positive at one time has positive
velocity. -/
theorem deriv_pos_of_ne_zero {α : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (hd : ∀ t, deriv α t ≠ 0)
    {t₀ : ℝ} (h₀ : 0 < deriv α t₀) (t : ℝ) : 0 < deriv α t := by
  rcases (hd t).lt_or_gt with h | h
  · obtain ⟨u, -, hu⟩ := isPreconnected_univ.intermediate_value (mem_univ t) (mem_univ t₀)
      (hα.continuous_deriv (by simp)).continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨h.le, h₀.le⟩)
    exact absurd hu (hd u)
  · exact h

/-- An increasing change of time which is the identity before `a` and after a late time and the
translation by `L` on a middle interval. -/
theorem exists_time_bump {a b c L K : ℝ} (hab : a < b) (hL : 0 ≤ L) (hbc : b ≤ c)
    (hK : c + L < K) :
    ∃ α β : ℝ → ℝ, ContDiff ℝ ∞ α ∧ ContDiff ℝ ∞ β ∧ Function.LeftInverse β α ∧
      Function.RightInverse β α ∧ Monotone α ∧ (∀ t, 0 < deriv β t) ∧
      (∀ t, t ≤ a → α t = t) ∧ (∀ t, b ≤ t → t ≤ c → α t = t + L) ∧ ∀ t, K ≤ t → α t = t := by
  obtain ⟨α₁, h₁, hd₁, hs₁, hl₁, hr₁⟩ :=
    exists_time_translations (D := L) (D' := 0) hab (by linarith)
  obtain ⟨α₂, h₂, hd₂, hs₂, hl₂, hr₂⟩ :=
    exists_time_translations (a := c + L) (b := K + L) (D := -L) (D' := 0) (by linarith)
      (by linarith)
  have hp₁ : ∀ t, 0 < deriv α₁ t := deriv_pos_of_ne_zero h₁ hd₁ (t₀ := a - 1) (by
    have he : α₁ =ᶠ[𝓝 (a - 1)] id :=
      eventuallyEq_of_mem (Iio_mem_nhds (show a - 1 < a by linarith)) fun t ht ↦ by
        simpa using hl₁ t (le_of_lt ht)
    rw [he.deriv_eq]
    simp)
  have hp₂ : ∀ t, 0 < deriv α₂ t := deriv_pos_of_ne_zero h₂ hd₂ (t₀ := c + L - 1) (by
    have he : α₂ =ᶠ[𝓝 (c + L - 1)] id :=
      eventuallyEq_of_mem (Iio_mem_nhds (show c + L - 1 < c + L by linarith)) fun t ht ↦ by
        simpa using hl₂ t (le_of_lt ht)
    rw [he.deriv_eq]
    simp)
  have hm₁ := strictMono_of_deriv_pos hp₁
  have hm₂ := strictMono_of_deriv_pos hp₂
  have hd : ∀ t, HasDerivAt (α₂ ∘ α₁) (deriv α₂ (α₁ t) * deriv α₁ t) t := fun t ↦
    (h₂.differentiable (by simp) _).hasDerivAt.comp t (h₁.differentiable (by simp) t).hasDerivAt
  obtain ⟨β, hβ, hβl, hβr, hβd⟩ := Canon.exists_inverse_time (h₂.comp h₁)
    (fun t ↦ by rw [(hd t).deriv]; exact (mul_pos (hp₂ _) (hp₁ t)).ne') (hs₂.comp hs₁)
  refine ⟨α₂ ∘ α₁, β, h₂.comp h₁, hβ, hβl, hβr, (hm₂.comp hm₁).monotone, fun t ↦ ?_,
    fun t ht ↦ ?_, fun t ht ht' ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨s, rfl⟩ := (hs₂.comp hs₁) t
    rw [hβd, (hd s).deriv]
    exact inv_pos.2 (mul_pos (hp₂ _) (hp₁ s))
  · change α₂ (α₁ t) = t
    rw [hl₁ t ht, add_zero, hl₂ t (by linarith), add_zero]
  · change α₂ (α₁ t) = t + L
    rw [hr₁ t ht, hl₂ _ (by linarith), add_zero]
  · change α₂ (α₁ t) = t
    rw [hr₁ t (by linarith), hr₂ _ (by linarith)]
    ring

/-- The linear map which keeps heights and positions and scales times by `c`. -/
def timeStretch (c : ℝ) : SurfaceSpace →L[ℝ] SurfaceSpace :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × Ambient)).prod
    ((c • (ContinuousLinearMap.fst ℝ ℝ Ambient).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × Ambient))).prod
      ((ContinuousLinearMap.snd ℝ ℝ Ambient).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Ambient))))

/-- The value of a scaling of times. -/
theorem timeStretch_apply (c : ℝ) (v : SurfaceSpace) :
    timeStretch c v = (v.1, (c * v.2.1, v.2.2)) :=
  rfl

/-- A change of time is differentiable with a scaling as differential. -/
theorem hasFDerivAt_changeTime {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (q : SurfaceSpace) :
    HasFDerivAt (fun p : SurfaceSpace ↦ ((p.1, (β p.2.1, p.2.2)) : SurfaceSpace))
      (timeStretch (deriv β q.2.1)) q :=
  hasFDerivAt_fst.prodMk
    ((((hβ.differentiable (by simp) q.2.1).hasDerivAt).comp_hasFDerivAt q
      (hasFDerivAt_fst.comp q hasFDerivAt_snd)).prodMk (hasFDerivAt_snd.comp q hasFDerivAt_snd))

/-- An array carrying a frame to its image under a scaling of times by a positive factor has no
negative first row on the real axis. -/
theorem mem_slitPlane_of_recombine_timeStretch {c : ℝ} (hc : 0 < c) {A : Fin 2 → Fin 2 → ℝ}
    {v : Fin 2 → SurfaceSpace} (hv : v 0 ≠ 0)
    (h : recombine A v 0 = timeStretch c (v 0)) :
    (⟨A 0 0, A 0 1⟩ : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases h1 : A 0 1 = 0
  · refine Or.inl ?_
    change 0 < A 0 0
    simp only [recombine, Fin.sum_univ_two, h1, zero_smul, add_zero, timeStretch_apply,
      Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h
    obtain ⟨e1, e2, e3⟩ := h
    by_cases ha : (v 0).1 = 0
    · by_cases hb : (v 0).2.1 = 0
      · have hw : (v 0).2.2 ≠ 0 := fun hw ↦ hv (Prod.ext ha (Prod.ext hb hw))
        have : (A 0 0 - 1) • (v 0).2.2 = 0 := by rw [sub_smul, e3, one_smul, sub_self]
        rw [sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right hw)]
        exact one_pos
      · rwa [mul_right_cancel₀ hb e2]
    · rw [mul_right_cancel₀ ha (e1.trans (one_mul _).symm)]
      exact one_pos
  · exact Or.inr h1

/-- On a straight line the array carrying a frame to its scaling of times has the factor as
determinant. -/
theorem det2_eq_of_recombine_timeStretch {c : ℝ} {A : Fin 2 → Fin 2 → ℝ} (Z : FramedPoints)
    {q : SurfaceSpace} (hq : q ∈ Z.sheet.carrier)
    (h : ∀ i, recombine A (Z.sheet.frame q) i = timeStretch c (Z.sheet.frame q i)) :
    det2 A = c := by
  have h0 := h 0
  have h1 := h 1
  simp only [recombine, Fin.sum_univ_two, timeStretch_apply, FramedPoints.sheet, Prod.ext_iff,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.snd_add] at h0 h1
  have hd : (Z.frame q.2.2 0).1 * (Z.frame q.2.2 1).2 - (Z.frame q.2.2 0).2 * (Z.frame q.2.2 1).1
      ≠ 0 := by
    simpa [FramedPoints.frameDet, FramedPoints.frameMatrix, Matrix.det_fin_two] using
      Z.frameDet_ne_zero hq
  refine mul_right_cancel₀ hd ?_
  simp only [det2]
  linear_combination
    (A 1 0 * (Z.frame q.2.2 0).2 + A 1 1 * (Z.frame q.2.2 1).2) * h0.1
      + (Z.frame q.2.2 0).1 * h1.2.1
      - (A 1 0 * (Z.frame q.2.2 0).1 + A 1 1 * (Z.frame q.2.2 1).1) * h0.2.1
      - c * (Z.frame q.2.2 0).2 * h1.1

/-- A function which is a translation near a time has derivative one there. -/
theorem deriv_eq_one_of_eventually_eq_add {β : ℝ → ℝ} {t k : ℝ}
    (h : ∀ᶠ s in 𝓝 t, β s = s + k) : deriv β t = 1 := by
  rw [(show β =ᶠ[𝓝 t] fun s ↦ s + k from h).deriv_eq]
  simp

/-- The inverse of a change of time has velocity one over the times where the change is a
translation. -/
theorem deriv_leftInverse_eq_one {α β : ℝ → ℝ} (hβα : Function.LeftInverse β α) {a b c L K : ℝ}
    (hlo : ∀ t, t ≤ a → α t = t) (hmid : ∀ t, b ≤ t → t ≤ c → α t = t + L)
    (hhi : ∀ t, K ≤ t → α t = t) :
    (∀ t, t < a ∨ K < t → deriv β (α t) = 1) ∧ ∀ t, b < t → t < c → deriv β (α t) = 1 := by
  refine ⟨fun t ht ↦ ht.elim (fun ht ↦ ?_) fun ht ↦ ?_, fun t ht ht' ↦ ?_⟩
  · refine deriv_eq_one_of_eventually_eq_add (k := 0)
      ((eventually_lt_nhds (show α t < a by rw [hlo t ht.le]; exact ht)).mono fun s hs ↦ ?_)
    have := hβα s
    rw [hlo s hs.le] at this
    simpa using this
  · refine deriv_eq_one_of_eventually_eq_add (k := 0)
      ((eventually_gt_nhds (show K < α t by rw [hhi t ht.le]; exact ht)).mono fun s hs ↦ ?_)
    have := hβα s
    rw [hhi s hs.le] at this
    simpa using this
  · refine deriv_eq_one_of_eventually_eq_add (k := -L) ?_
    rw [hmid t ht.le ht'.le]
    filter_upwards [Ioo_mem_nhds (show b + L < t + L by linarith)
      (show t + L < c + L by linarith)] with s hs
    have := hβα (s - L)
    rw [hmid _ (by linarith [hs.1]) (by linarith [hs.2]), sub_add_cancel] at this
    linarith


namespace FramedBordism

variable {X Y : FramedPoints}

/-- A bordism followed by a cylinder has the same surface. -/
theorem toSurface_comp_cylinder (M : FramedBordism X Y) {L : ℝ} (hL : 0 ≤ L) :
    (M.comp (cylinder Y L hL)).toSurface = M.toSurface := by
  refine eq_of_agreeOn_univ fun q _ ↦ ?_
  rcases le_or_gt q.2.1 M.length with h | h
  · exact agreeOn_comp_of_le M (cylinder Y L hL) q h
  · have h1 := agreeOn_comp_of_gt M (cylinder Y L hL) q h
    rw [show (cylinder Y L hL).toSurface = Y.sheet from rfl, Y.translate_sheet] at h1
    obtain ⟨δ, hδ, -, hY⟩ := M.exists_collar
    have h2 := hY q (show M.length - δ < q.2.1 by linarith)
    exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

/-- A bordism followed by a cylinder is isomorphic to it. -/
theorem nonempty_comp_cylinder_iso (M : FramedBordism X Y) {L : ℝ} (hL : 0 ≤ L) :
    Nonempty (M.comp (cylinder Y L hL) ≅ M) :=
  ⟨FramedTwoCell.shapeIso _ _ (M.toSurface_comp_cylinder hL)⟩

/-- A change of time which is the translation by `L` between the two ends carries a bordism onto
the cylinder of length `L` followed by it. -/
theorem mem_cylinder_comp_slide_iff (M : FramedBordism X Y) {L : ℝ} (hL : 0 ≤ L) {δc δ : ℝ}
    (hX : AgreeOn (beforeTime δc) M.toSurface X.sheet)
    (hY : AgreeOn (afterTime (M.length - δc)) M.toSurface Y.sheet) (hδ : 0 < δ) (hδc : δ ≤ δc)
    (hδle : δ ≤ M.length) {α : ℝ → ℝ} (hmono : Monotone α)
    (hmid : ∀ t, δ / 2 ≤ t → t ≤ M.length → α t = t + L) (q : SurfaceSpace) :
    ((q.1, (α q.2.1, q.2.2)) ∈ ((cylinder X L hL).comp M).toSurface.carrier ↔
        q ∈ M.toSurface.carrier) ∧
      ((cylinder X L hL).comp M).toSurface.frame (q.1, (α q.2.1, q.2.2)) =
        M.toSurface.frame q := by
  set M₂ := (cylinder X L hL).comp M
  set g : SurfaceSpace := (q.1, (α q.2.1, q.2.2))
  rcases le_or_gt (α q.2.1) L with h | h
  · have ht : q.2.1 < δ / 2 := by
      by_contra hge
      have := hmono (not_lt.1 hge)
      rw [hmid (δ / 2) le_rfl (by linarith)] at this
      linarith
    have h1 := agreeOn_comp_of_le (cylinder X L hL) M g h
    have h2 := hX q (show q.2.1 < δc by linarith)
    exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
  · have h1 := agreeOn_comp_of_gt (cylinder X L hL) M g h
    have e : g - ((0 : ℝ), (L, (0 : Ambient))) = (q.1, (α q.2.1 - L, q.2.2)) := by
      simp [g]
    have h3 : (g ∈ M₂.toSurface.carrier ↔ ((q.1, (α q.2.1 - L, q.2.2)) : SurfaceSpace) ∈
        M.toSurface.carrier) ∧
        M₂.toSurface.frame g = M.toSurface.frame (q.1, (α q.2.1 - L, q.2.2)) :=
      ⟨e ▸ h1.1, e ▸ h1.2⟩
    rcases lt_or_ge q.2.1 (δ / 2) with ht | ht
    · have hle : α q.2.1 ≤ δ / 2 + L :=
        (hmono ht.le).trans (le_of_eq (hmid _ le_rfl (by linarith)))
      have h2 := hX q (show q.2.1 < δc by linarith)
      have h4 := hX (q.1, (α q.2.1 - L, q.2.2)) (show α q.2.1 - L < δc by linarith)
      exact ⟨h3.1.trans (h4.1.trans h2.1.symm), h3.2.trans (h4.2.trans h2.2.symm)⟩
    rcases le_or_gt q.2.1 M.length with ht' | ht'
    · have e' : ((q.1, (α q.2.1 - L, q.2.2)) : SurfaceSpace) = q := by
        rw [hmid _ ht ht', add_sub_cancel_right]
      rwa [e'] at h3
    · have hge : M.length + L ≤ α q.2.1 :=
        (le_of_eq (hmid _ (by linarith) le_rfl).symm).trans (hmono ht'.le)
      have h2 := hY q (show M.length - δc < q.2.1 by linarith)
      have h4 := hY (q.1, (α q.2.1 - L, q.2.2)) (show M.length - δc < α q.2.1 - L by linarith)
      exact ⟨h3.1.trans (h4.1.trans h2.1.symm), h3.2.trans (h4.2.trans h2.2.symm)⟩

/-- When the change of frame scales times by positive factors, and by one near and beyond the ends,
the argument of its first row is a turning angle. -/
theorem isTurningAngle_arg_changeMatrix {M M' : FramedBordism X Y}
    (hc : M.toSurface.carrier = M'.toSurface.carrier)
    (hdet : ∀ q ∈ M.toSurface.carrier, 0 < det2 (changeMatrix M.toSurface M'.toSurface q))
    {c : SurfaceSpace → ℝ} (hpos : ∀ q, 0 < c q)
    (hA : ∀ q ∈ M.toSurface.carrier, recombine (changeMatrix M.toSurface M'.toSurface q)
      (M.toSurface.frame q) 0 = timeStretch (c q) (M.toSurface.frame q 0))
    {a b : ℝ} (ha : 0 < a) (hone : ∀ q ∈ M.toSurface.carrier, (q.2.1 < a ∨ b < q.2.1) →
      changeMatrix M.toSurface M'.toSurface q = one2) :
    IsTurningAngle M M' fun x ↦ Complex.arg
      ⟨changeMatrix M.toSurface M'.toSurface ((0 : ℝ), x) 0 0,
        changeMatrix M.toSurface M'.toSurface ((0 : ℝ), x) 0 1⟩ := by
  set A : ℝ × Ambient → Fin 2 → Fin 2 → ℝ :=
    fun x ↦ changeMatrix M.toSurface M'.toSurface ((0 : ℝ), x)
  have hAc : ContinuousOn A M.curve :=
    (contDiffOn_changeMatrix hc).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ hx
  have hentry : ∀ i j, ContinuousOn (fun x ↦ A x i j) M.curve := fun i j ↦
    continuousOn_pi.1 (continuousOn_pi.1 hAc i) j
  have hz : ContinuousOn (fun x ↦ (⟨A x 0 0, A x 0 1⟩ : ℂ)) M.curve := by
    have : (fun x ↦ (⟨A x 0 0, A x 0 1⟩ : ℂ)) =
        fun x ↦ (A x 0 0 : ℂ) + (A x 0 1 : ℂ) * Complex.I := by
      funext x
      apply Complex.ext <;> simp
    rw [this]
    exact (Complex.continuous_ofReal.comp_continuousOn (hentry 0 0)).add
      ((Complex.continuous_ofReal.comp_continuousOn (hentry 0 1)).mul continuousOn_const)
  refine ⟨hc, hdet, fun x hx ↦ ?_, fun q hq ↦ ?_, a, b, ha, fun x hx hxt ↦ ?_⟩
  · have key : ContinuousAt Complex.arg ((fun x ↦ (⟨A x 0 0, A x 0 1⟩ : ℂ)) x) :=
      Complex.continuousAt_arg (mem_slitPlane_of_recombine_timeStretch (hpos _)
        ((M.toSurface.isTangentFrame ((0 : ℝ), x) hx).2.1.ne_zero 0) (hA ((0 : ℝ), x) hx))
    exact key.comp_continuousWithinAt (f := fun x ↦ (⟨A x 0 0, A x 0 1⟩ : ℂ)) (hz x hx)
  · have he := changeMatrix_heightInvariant M.isHeightInvariant M'.isHeightInvariant hc
      ((0 : ℝ), q.2) q.1
    simp only [zero_add, Prod.mk.eta] at he
    rw [he]
    exact (isAngle_iff_exp_eq (rowNorm_pos_of_det_ne_zero
      (hdet _ ((M.mem_curve_iff q).2 hq)).ne')).2 rfl
  · simp only [hone ((0 : ℝ), x) hx hxt]
    simp [one2]
    exact Complex.arg_one

/-- A bordism of positive length preceded by a cylinder is isomorphic to it. -/
theorem nonempty_cylinder_comp_iso_of_pos (M : FramedBordism X Y) (hM : 0 < M.length) {L : ℝ}
    (hL : 0 ≤ L) : Nonempty ((cylinder X L hL).comp M ≅ M) := by
  obtain ⟨δc, hδc, hX, hY⟩ := M.exists_collar
  set δ := min δc M.length
  have hδ : 0 < δ := lt_min hδc hM
  have hδle : δ ≤ M.length := min_le_right _ _
  have hδc' : δ ≤ δc := min_le_left _ _
  set K := M.length + 2 * L + 2
  obtain ⟨α, β, hα, hβ, hβα, hαβ, hmono, hβpos, hlo, hmid, hhi⟩ :=
    exists_time_bump (a := δ / 4) (b := δ / 2) (c := M.length) (L := L) (K := K - 1)
      (by linarith) hL (by linarith) (by linarith)
  set M₂ := (cylinder X L hL).comp M with hM₂
  have hK : M.length ≤ K := by linarith
  have hK₂ : M₂.length ≤ K := by
    change L + M.length ≤ K
    linarith
  have hslide := fun q ↦ M.mem_cylinder_comp_slide_iff hL hX hY hδ hδc' hδle hmono hmid q
  set M₀ := M.withLength K hK
  set N₀ := M₂.withLength K hK₂
  obtain ⟨M', -, hc, hF, hd⟩ := exists_pullback_of_maps (M := M₀) (N := N₀)
    (φ := fun p ↦ (α p.1, p.2)) (ψ := fun p ↦ (β p.1, p.2)) rfl
    (fun p hp ↦ (hslide ((0 : ℝ), p)).1.2 hp)
    (fun p hp ↦ (hslide ((0 : ℝ), (β p.1, p.2))).1.1 (by
      change ((0 : ℝ), (α (β p.1), p.2)) ∈ M₂.toSurface.carrier
      rw [hαβ p.1]
      exact hp))
    (by fun_prop) (by fun_prop) (fun p _ ↦ by simp [hβα p.1]) (fun p _ ↦ by simp [hαβ p.1])
    (δ₀ := min (δ / 4) 1) (lt_min (by linarith) one_pos) fun p _ hpt ↦ by
      rcases hpt with h | h
      · exact Prod.ext (hlo p.1 (h.le.trans (min_le_left _ _))) rfl
      · exact Prod.ext (hhi p.1 (by
          have : K - min (δ / 4) 1 < p.1 := h
          linarith [min_le_right (δ / 4) 1])) rfl
  have hframe : ∀ q ∈ M.toSurface.carrier, ∀ i,
      M'.toSurface.frame q i = timeStretch (deriv β (α q.2.1)) (M.toSurface.frame q i) := by
    intro q hq i
    set g : SurfaceSpace := (q.1, (α q.2.1, q.2.2))
    have hgm : g ∈ N₀.toSurface.carrier := (hslide q).1.2 hq
    have he : Prod.map id (fun p : ℝ × Ambient ↦ (β p.1, p.2)) g = q :=
      Prod.ext rfl (Prod.ext (hβα q.2.1) rfl)
    have h1 := hF.fderivWithin_frame hgm i
    rw [he, show Prod.map id (fun p : ℝ × Ambient ↦ (β p.1, p.2)) =
        fun p : SurfaceSpace ↦ ((p.1, (β p.2.1, p.2.2)) : SurfaceSpace) from rfl,
      fderivWithin_apply_of_mem_span (hasFDerivAt_changeTime hβ g).hasFDerivWithinAt
      ((N₀.toSurface.isTangentFrame g hgm).2.2 i)] at h1
    rw [← h1, show N₀.toSurface.frame g = M.toSurface.frame q from (hslide q).2]
  have hA : ∀ q ∈ M.toSurface.carrier, ∀ i,
      recombine (changeMatrix M₀.toSurface M'.toSurface q) (M.toSurface.frame q) i =
        timeStretch (deriv β (α q.2.1)) (M.toSurface.frame q i) := fun q hq i ↦
    (congrFun (recombine_changeMatrix (S := M₀.toSurface) hc.symm q) i).trans (hframe q hq i)
  have hone : ∀ q ∈ M.toSurface.carrier, deriv β (α q.2.1) = 1 →
      changeMatrix M₀.toSurface M'.toSurface q = one2 := fun q hq h1 ↦
    changeMatrix_eq_one2 (funext fun i ↦ by
      rw [hframe q hq i, h1, timeStretch_apply, one_mul]
      rfl)
  obtain ⟨hout1, hmid1⟩ := deriv_leftInverse_eq_one hβα hlo hmid hhi
  have hdet : ∀ q ∈ M.toSurface.carrier,
      0 < det2 (changeMatrix M₀.toSurface M'.toSurface q) := by
    intro q hq
    by_cases h1 : deriv β (α q.2.1) = 1
    · simp [hone q hq h1]
    rcases le_or_gt q.2.1 (δ / 2) with ht | ht
    · have hsh := hX q (show q.2.1 < δc by linarith)
      rw [det2_eq_of_recombine_timeStretch X (hsh.1.1 hq) fun i ↦ hsh.2 ▸ hA q hq i]
      exact hβpos _
    · have ht' : M.length ≤ q.2.1 := by
        by_contra hlt
        exact h1 (hmid1 _ ht (not_le.1 hlt))
      have hsh := hY q (show M.length - δc < q.2.1 by linarith)
      rw [det2_eq_of_recombine_timeStretch Y (hsh.1.1 hq) fun i ↦ hsh.2 ▸ hA q hq i]
      exact hβpos _
  obtain ⟨e₁⟩ := (isTurningAngle_arg_changeMatrix (M := M₀) hc.symm hdet (fun q ↦ hβpos (α q.2.1))
    (fun q hq ↦ hA q hq 0) (a := δ / 4) (b := K - 1) (by linarith)
    fun q hq h ↦ hone q hq (hout1 _ h)).nonempty_iso
  obtain ⟨e₂⟩ := nonempty_iso_of_isExactDiffeo hd
  exact ⟨((FramedTwoCell.shapeIso M M₀ rfl) ≪≫ e₁ ≪≫ e₂ ≪≫
    (FramedTwoCell.shapeIso N₀ M₂ rfl)).symm⟩

/-- A bordism preceded by a cylinder is isomorphic to it. -/
theorem nonempty_cylinder_comp_iso (M : FramedBordism X Y) {L : ℝ} (hL : 0 ≤ L) :
    Nonempty ((cylinder X L hL).comp M ≅ M) := by
  have hle : M.length ≤ M.length + 1 := by linarith
  obtain ⟨e⟩ := nonempty_cylinder_comp_iso_of_pos (M.withLength _ hle)
    (show (0 : ℝ) < M.length + 1 by linarith [M.length_nonneg]) hL
  exact ⟨FramedTwoCell.shapeIso _ ((cylinder X L hL).comp (M.withLength _ hle)) rfl ≪≫ e ≪≫
    FramedTwoCell.shapeIso _ _ rfl⟩

end FramedBordism

end CobordismLow
