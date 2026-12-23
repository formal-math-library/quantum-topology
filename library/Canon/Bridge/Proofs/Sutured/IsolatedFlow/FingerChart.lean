/-
Charts at the rim of a sheet, and moves of crossings along the rim.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.FingerMove

/-!
# Moving crossings along the rim

In a chart at a point of the rim the height is the first coordinate, a multiple of `Im φ` the
second and the rim the axis of the third.  A shift along the third keeps the rim and carries
crossing signs to crossing signs, so crossings slide along the rim.

## Main definitions

* `Canon.Sutured.Piece.IsRimChart`

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_rimChart`
* `Canon.Sutured.Piece.IsRimChart.exists_move_slide`
-/

noncomputable section

open Set Filter Function Topology Metric Module
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ}

/-- A chart at a point of the rim in which the height is the first coordinate, `a * Im φ` the
second and the rim the axis of the third, with a ball about `(0, 0, c)` in its target. -/
structure IsRimChart (P : Piece N) (φ : N → ℂ) (a : ℝ)
    (e : OpenPartialHomeomorph N (ℝ × ℝ × ℝ)) (c R : ℝ) : Prop where
  pos : 0 < R
  ne_zero : a ≠ 0
  contMDiffOn : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ e e.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ e.symm e.target
  fst_eq : ∀ x ∈ e.source, (e x).1 = P.height x
  snd_eq : ∀ x ∈ e.source, (e x).2.1 = a * (φ x).im
  mem_rim_iff : ∀ x ∈ e.source, x ∈ P.rim φ ↔ (e x).1 = 0 ∧ (e x).2.1 = 0
  ball_subset : ball ((0 : ℝ), (0 : ℝ), c) R ⊆ e.target

/-- In a smooth chart a derivative of a function is that in the coordinates. -/
theorem fderiv_comp_symm {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {e : OpenPartialHomeomorph N E}
    (he : ContMDiffOn 𝓘(ℝ, E) (𝓡 3) ∞ e.symm e.target) {f : N → V} {x : N} (hx : x ∈ e.source)
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) f x) (u : E) :
    fderiv ℝ (f ∘ e.symm) (e x) u =
      mfderiv (𝓡 3) 𝓘(ℝ, V) f x (mfderiv 𝓘(ℝ, E) (𝓡 3) e.symm (e x) u) := by
  have hs : MDifferentiableAt 𝓘(ℝ, E) (𝓡 3) e.symm (e x) :=
    (he.contMDiffAt (e.open_target.mem_nhds (e.map_source hx))).mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply (e x) (by rwa [e.left_inv hx]) hs u (g := f)
  rw [mfderiv_eq_fderiv, e.left_inv hx] at h
  exact h

variable [IsManifold (𝓡 3) ∞ N]

/-- There is a rim chart in every neighbourhood of a point of the rim. -/
theorem IsSheet.exists_rimChart (hφ : P.IsSheet φ) {q : N} (hq : q ∈ P.rim φ) {a : ℝ} (ha : a ≠ 0)
    {U : Set N} (hU : U ∈ 𝓝 q) :
    ∃ (e : OpenPartialHomeomorph N (ℝ × ℝ × ℝ)) (c R : ℝ), P.IsRimChart φ a e c R ∧
      q ∈ e.source ∧ e q = ((0 : ℝ), (0 : ℝ), c) ∧ e.source ⊆ U := by
  set L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 a ha) : ℝ ≃L[ℝ] ℝ)
  set G : N → ℝ × ℝ := fun y => (P.height y, a * (φ y).im)
  have hG₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ fun y => (P.height y, (φ y).im) :=
    P.isCompactSide.contMDiff.prodMk_space hφ.contMDiff_im
  have hGL : G = L ∘ fun y => (P.height y, (φ y).im) := funext fun y => by
    simp [G, L, Units.smul_def]
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ G := hGL ▸ L.contDiff.contMDiff.comp hG₀
  have hsur : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) G q) := by
    rw [hGL, mfderiv_comp q L.differentiableAt.mdifferentiableAt
      ((hG₀ q).mdifferentiableAt (by simp)), mfderiv_eq_fderiv, L.fderiv]
    exact L.surjective.comp (hφ.transverse q hq.1 hq.2)
  obtain ⟨e₁, hqe, hfst, he, he'⟩ := exists_smoothLevelChart hG hsur (k := 1) (by simp)
  set A : ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ (EuclideanSpace ℝ (Fin 1))).trans
      ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
        ((EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ))))
  set G₀ := U ∩ {y | 0 < (φ y).re}
  have hG₀q : G₀ ∈ 𝓝 q := inter_mem hU ((isOpen_lt continuous_const
    (Complex.continuous_re.comp hφ.contMDiff.continuous)).mem_nhds (by simp [hq.2]))
  obtain ⟨V, hVG, hV, hqV⟩ := mem_nhds_iff.1 hG₀q
  set e := (e₁.transHomeomorph A.toHomeomorph).restrOpen V hV
  have hsrc : e.source = e₁.source ∩ V :=
    (e₁.transHomeomorph A.toHomeomorph).restrOpen_source V hV
  have hval : ∀ x ∈ e.source, (e x).1 = P.height x ∧ (e x).2.1 = a * (φ x).im := fun x hx => by
    have h := hfst x (hsrc ▸ hx :).1
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hqs : q ∈ e.source := hsrc ▸ ⟨hqe, hqV⟩
  have hq0 : e q = ((0 : ℝ), (0 : ℝ), (e q).2.2) := by
    refine Prod.ext ((hval q hqs).1.trans hq.1) (Prod.ext ?_ rfl)
    rw [(hval q hqs).2, hq.2]
    simp
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 (e.open_target.mem_nhds (e.map_source hqs))
  refine ⟨e, (e q).2.2, R, ⟨hR, ha, ?_, ?_, fun x hx => (hval x hx).1, fun x hx => (hval x hx).2,
    fun x hx => ?_, hq0 ▸ hball⟩, hqs, hq0, fun x hx => (hVG (hsrc ▸ hx :).2).1⟩
  · exact A.contDiff.contMDiff.comp_contMDiffOn (he.mono fun x hx => (hsrc ▸ hx :).1)
  · exact he'.comp A.symm.contDiff.contMDiff.contMDiffOn fun v hv => hv.1
  · rw [(hval x hx).1, (hval x hx).2, mul_eq_zero, or_iff_right ha]
    exact ⟨fun h => ⟨h.1, by simp [h.2]⟩, fun h => ⟨h.1, hφ.eq_one_of_im_eq_zero h.1.ge h.2
      (le_of_lt (hVG (hsrc ▸ hx :).2).2)⟩⟩

variable {a c R : ℝ} {e : OpenPartialHomeomorph N (ℝ × ℝ × ℝ)}

omit [IsManifold (𝓡 3) ∞ N] in
/-- In the ball two points of the edge with one sign of the second coordinate lie in one component
of the edge off the rim. -/
theorem IsRimChart.connectedComponentIn_eq (C : P.IsRimChart φ a e c R) {x y : N}
    (hx : x ∈ e.source) (hy : y ∈ e.source) (hxB : e x ∈ ball ((0 : ℝ), (0 : ℝ), c) R)
    (hyB : e y ∈ ball ((0 : ℝ), (0 : ℝ), c) R) (hxe : x ∈ P.edge) (hye : y ∈ P.edge)
    (hxy : 0 < (e x).2.1 * (e y).2.1) :
    connectedComponentIn (P.edge \ P.rim φ) x = connectedComponentIn (P.edge \ P.rim φ) y := by
  set B := ball ((0 : ℝ), (0 : ℝ), c) R ∩
    {v : ℝ × ℝ × ℝ | v.1 = 0 ∧ 0 < (e x).2.1 * v.2.1}
  have hB : IsPreconnected (e.symm '' B) := by
    refine IsPreconnected.image (Convex.isPreconnected ?_) _
      (e.continuousOn_symm.mono fun v hv => C.ball_subset hv.1)
    refine (convex_ball _ _).inter fun u hu v hv s t hs ht hst => ⟨by simp [hu.1, hv.1], ?_⟩
    show 0 < (e x).2.1 * (s * u.2.1 + t * v.2.1)
    rcases hs.eq_or_lt with rfl | hs'
    · simp only [zero_add] at hst
      simp [hst, hv.2]
    · linarith [mul_pos hs' hu.2, mul_nonneg ht hv.2.le]
  have hsub : e.symm '' B ⊆ P.edge \ P.rim φ := by
    rintro _ ⟨v, hv, rfl⟩
    have hvs := e.map_target (C.ball_subset hv.1)
    have h1 := C.fst_eq _ hvs
    rw [e.right_inv (C.ball_subset hv.1)] at h1
    refine ⟨h1.symm.trans hv.2.1, fun h => ?_⟩
    have h2 := ((C.mem_rim_iff _ hvs).1 h).2
    rw [e.right_inv (C.ball_subset hv.1)] at h2
    exact absurd hv.2.2 (by simp [h2])
  have hxx : 0 < (e x).2.1 * (e x).2.1 := mul_self_pos.2 fun h => by simp [h] at hxy
  exact _root_.connectedComponentIn_eq (hB.subset_connectedComponentIn
    ⟨e x, ⟨hxB, (C.fst_eq x hx).trans hxe, hxx⟩, e.left_inv hx⟩ hsub
    ⟨e y, ⟨hyB, (C.fst_eq y hy).trans hye, hxy⟩, e.left_inv hy⟩)

omit [IsManifold (𝓡 3) ∞ N] in
/-- The point of the rim over a place of the axis. -/
theorem IsRimChart.symm_mem_rim (C : P.IsRimChart φ a e c R) {η : ℝ} (hη : |η - c| < R) :
    ((0 : ℝ), (0 : ℝ), η) ∈ ball ((0 : ℝ), (0 : ℝ), c) R ∧
      e.symm ((0 : ℝ), (0 : ℝ), η) ∈ P.rim φ := by
  have hv : ((0 : ℝ), (0 : ℝ), η) ∈ ball ((0 : ℝ), (0 : ℝ), c) R := by
    simp [mem_ball, Prod.dist_eq, Real.dist_eq, hη]
  refine ⟨hv, (C.mem_rim_iff _ (e.map_target (C.ball_subset hv))).2 ?_⟩
  rw [e.right_inv (C.ball_subset hv)]
  exact ⟨rfl, rfl⟩

variable [T2Space N]

/-- **Sliding along the rim.** Two nearby places of the axis are exchanged by a move that keeps the
rim: the new sign along the axis is the old one after a strictly increasing map, fixed outside a
given neighbourhood, that carries the one to the other. -/
theorem IsRimChart.exists_move_slide (C : P.IsRimChart φ a e c R) (hφ : P.IsSheet φ) {u₀ r : ℝ}
    (hr : 0 < r) (hu₀ : |u₀ - c| + r < R) :
    ∃ δ > 0, ∀ u u', |u - u₀| < δ → |u' - u₀| < δ → ∀ s, P.IsCrossingSign φ s →
      ∃ (s' : N → ℝ) (ψ : ℝ → ℝ),
        P.IsFingerMove φ (e.source ∩ e ⁻¹' ball ((0 : ℝ), (0 : ℝ), c) R) s s' ∧
        StrictMono ψ ∧ ψ u' = u ∧ (∀ η, r ≤ |η - u₀| → ψ η = η) ∧
        ∀ η, |η - c| < R →
          s' (e.symm ((0 : ℝ), (0 : ℝ), η)) = s (e.symm ((0 : ℝ), (0 : ℝ), ψ η)) := by
  set p₀ : ℝ × ℝ × ℝ := (0, 0, u₀)
  let f : ContDiffBump p₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩
  obtain ⟨K, hK⟩ := (f.contDiff (n := 1).continuous_fderiv one_ne_zero
    ).bounded_above_of_compact_support (f.hasCompactSupport.fderiv ℝ)
  set δ := min (r / 8) (1 / (4 * (|K| + 1)))
  have hδ : 0 < δ := lt_min (by linarith) (by positivity)
  have hδK : 2 * δ * |K| < 1 := by
    have : δ * (4 * (|K| + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [abs_nonneg K]
  have hδr : δ ≤ r / 8 := min_le_left _ _
  refine ⟨δ, hδ, fun u u' hu hu' s hs => ?_⟩
  set d : ℝ × ℝ × ℝ := (0, 0, u - u')
  have hd : ‖d‖ ≤ 2 * δ := by
    simp only [d, Prod.norm_def, norm_zero, Real.norm_eq_abs]
    rw [max_le_iff, max_le_iff]
    have : |u - u'| ≤ |u - u₀| + |u' - u₀| := by
      rw [abs_sub_comm u' u₀]; exact abs_sub_le _ _ _
    exact ⟨by linarith, by linarith, by linarith⟩
  have hball : ∀ v : ℝ × ℝ × ℝ, dist v p₀ < r → v ∈ ball ((0 : ℝ), (0 : ℝ), c) R := fun v hv => by
    refine mem_ball.2 ((dist_triangle v p₀ _).trans_lt ?_)
    have h : dist p₀ ((0 : ℝ), (0 : ℝ), c) = |u₀ - c| := by
      simp [p₀, Prod.dist_eq, Real.dist_eq]
    linarith
  have hsupp : ∀ v ∈ tsupport f, dist v p₀ ≤ r / 2 := fun v hv =>
    mem_closedBall.1 (f.tsupport_eq.subset hv)
  have hstays : ∀ v ∈ tsupport f, ∀ t ∈ Icc (0 : ℝ) 1,
      v + t • d ∈ ball ((0 : ℝ), (0 : ℝ), c) R := fun v hv t ht => by
    refine hball _ ((dist_triangle (v + t • d) v p₀).trans_lt ?_)
    have : ‖t • d‖ ≤ 2 * δ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hd
    rw [dist_self_add_left]
    linarith [hsupp v hv]
  have H : IsChartShift e f d := by
    refine ⟨C.contMDiffOn, C.contMDiffOn_symm, f.contDiff, fun v => ⟨f.nonneg, f.le_one⟩,
      f.hasCompactSupport, fun v hv => C.ball_subset (hball v ((hsupp v hv).trans_lt (by linarith))),
      fun v hv t ht => C.ball_subset (hstays v hv t ht), fun v => ?_⟩
    have h1 := (fderiv ℝ f v).le_opNorm d
    have h2 : ‖fderiv ℝ f v‖ * ‖d‖ ≤ |K| * (2 * δ) :=
      mul_le_mul ((hK v).trans (le_abs_self K)) hd (norm_nonneg _) (abs_nonneg K)
    rw [Real.norm_eq_abs] at h1
    linarith [neg_abs_le (fderiv ℝ f v d)]
  have hsrc : ∀ x ∈ e.symm '' tsupport f,
      x ∈ e.source ∩ e ⁻¹' ball ((0 : ℝ), (0 : ℝ), c) R := by
    rintro _ ⟨v, hv, rfl⟩
    have hv' := hball v ((hsupp v hv).trans_lt (by linarith))
    exact ⟨e.map_target (C.ball_subset hv'), by rwa [mem_preimage, e.right_inv (C.ball_subset hv')]⟩
  have hh : ∀ t x, P.height (chartShift e f d t x) = P.height x := fun t x => by
    by_cases hx : x ∈ e.source
    · obtain ⟨hs', he⟩ := H.map_mem_source hx t
      rw [← C.fst_eq _ hs', he, ← C.fst_eq x hx]
      simp [d]
    · rw [chartShift, if_neg hx]
  have hI : ∀ t x, (φ (chartShift e f d t x)).im = (φ x).im := fun t x => by
    by_cases hx : x ∈ e.source
    · obtain ⟨hs', he⟩ := H.map_mem_source hx t
      refine mul_left_cancel₀ C.ne_zero ?_
      rw [← C.snd_eq _ hs', he, ← C.snd_eq x hx]
      simp [d]
    · rw [chartShift, if_neg hx]
  have hcross : ∀ t, ∀ x ∈ P.rim φ, s (chartShift e f d t x) = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, s (chartShift e f d t y), (φ y).im)) x) := fun t x hx h0 => by
    have hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ (chartShift e f d t) :=
      H.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
    rw [show (fun y => (P.height y, s (chartShift e f d t y), (φ y).im)) =
        (fun y => (P.height y, s y, (φ y).im)) ∘ chartShift e f d t from funext fun y => by
          simp only [comp_apply, hh, hI],
      mfderiv_comp x (((P.isCompactSide.contMDiff.prodMk_space
        (hs.contMDiff.prodMk_space hφ.contMDiff_im)) _).mdifferentiableAt (by simp))
        ((hsm x).mdifferentiableAt (by simp))]
    refine (hs.crossing _ ⟨(hh t x).trans hx.1, hφ.eq_one_of_im_eq_zero
      ((hh t x).trans hx.1).ge ?_ ?_⟩ h0).comp (H.surjective_mfderiv t x)
    · rw [hI, hx.2]; rfl
    · by_cases hxK : x ∈ e.symm '' tsupport f
      · obtain ⟨hs', he⟩ := H.map_mem_source (hsrc x hxK).1 t
        have h := (C.mem_rim_iff _ hs').2 ⟨?_, ?_⟩
        · simp [h.2]
        · rw [he, ← ((C.mem_rim_iff _ (hsrc x hxK).1).1 hx).1]; simp [d]
        · rw [he, ← ((C.mem_rim_iff _ (hsrc x hxK).1).1 hx).2]; simp [d]
      · simp [IsChartShift.apply_eq_self hxK, hx.2]
  have hallow : ∀ t, ∀ x ∈ P.rim φ, x ∈ e.symm '' tsupport f → s (chartShift e f d t x) = 0 →
      ∃ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x v = (0 : ℝ) ∧
        (0 : ℝ) < mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x v ∧
        (0 : ℝ) < mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => s (chartShift e f d t y)) x v := by
    intro t x hx _ h0
    have hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ (chartShift e f d t) :=
      H.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
    refine IsCrossingSign.exists_allowed (s := fun y => s (chartShift e f d t y))
      ⟨hs.contMDiff.comp hsm, fun z hz hz0 => ?_, hcross t⟩ hφ.contMDiff_im hx h0
    rw [show (fun y => (P.height y, s (chartShift e f d t y))) =
        (fun y => (P.height y, s y)) ∘ chartShift e f d t from funext fun y => by
          simp only [comp_apply, hh],
      mfderiv_comp z (((P.isCompactSide.contMDiff.prodMk_space hs.contMDiff) _).mdifferentiableAt
        (by simp)) ((hsm z).mdifferentiableAt (by simp))]
    exact (hs.transverse _ ((hh t z).trans hz) hz0).comp (H.surjective_mfderiv t z)
  set ψ : ℝ → ℝ := fun η => η + f ((0 : ℝ), (0 : ℝ), η) * (u - u') with hψ
  have hmono : StrictMono ψ := by
    refine strictMono_of_deriv_pos fun η => ?_
    have hγ : HasDerivAt (fun z : ℝ => ((0 : ℝ), (0 : ℝ), z)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) η :=
      (hasDerivAt_const η (0 : ℝ)).prodMk
        ((hasDerivAt_const η (0 : ℝ)).prodMk (hasDerivAt_id η))
    have hf := ((f.contDiff (n := 1)).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt η hγ
    have hD : HasDerivAt ψ _ η := (hasDerivAt_id' η).add (hf.mul_const (u - u'))
    rw [hD.deriv]
    have hlin : fderiv ℝ f ((0 : ℝ), (0 : ℝ), η) d =
        fderiv ℝ f ((0 : ℝ), (0 : ℝ), η) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) * (u - u') := by
      rw [show d = (u - u') • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by simp [d], map_smul, smul_eq_mul,
        mul_comm]
    linarith [H.slope ((0 : ℝ), (0 : ℝ), η)]
  refine ⟨fun y => s (chartShift e f d 1 y), ψ, hs.isFingerMove_shift hφ.contMDiff_im H hh
    (fun x hx => hsrc x hx.1) hallow (fun x hx _ h0 => hcross 1 x hx h0) ?_, hmono, ?_, ?_, ?_⟩
  · rintro y b ⟨w, hw, hwb⟩
    obtain ⟨x, hxw, hx⟩ := H.exists_preimage 1 w
    refine ⟨x, ?_, by rw [hxw]; exact hwb⟩
    rcases hx with rfl | ⟨hxs, hws, t, ht, hxsupp, hr'⟩
    · exact hw
    · have hwF := connectedComponentIn_subset _ _ hw
      have hxE : x ∈ P.edge := (hh 1 x).symm.trans ((congrArg P.height hxw).trans hwF.1)
      have hwne : (e w).2.1 ≠ 0 := fun h =>
        hwF.2 ((C.mem_rim_iff w hws).2 ⟨(C.fst_eq w hws).trans hwF.1, h⟩)
      have h21 : (e w).2.1 = (e x).2.1 := by rw [hr']; simp [d]
      have hxF : x ∈ P.edge \ P.rim φ :=
        ⟨hxE, fun h => hwne (h21.trans ((C.mem_rim_iff x hxs).1 h).2)⟩
      rw [_root_.connectedComponentIn_eq hw, C.connectedComponentIn_eq hws hxs
        (hr'.symm ▸ hstays _ hxsupp t ht) (hball _ ((hsupp _ hxsupp).trans_lt (by linarith)))
        hwF.1 hxE (by rw [← h21]; exact mul_self_pos.2 hwne)]
      exact mem_connectedComponentIn hxF
  · have h1 : f ((0 : ℝ), (0 : ℝ), u') = 1 := f.one_of_mem_closedBall (by
      rw [mem_closedBall]
      simp only [p₀, Prod.dist_eq, Real.dist_eq, sub_self, abs_zero]
      show max 0 (max 0 |u' - u₀|) ≤ r / 4
      simp only [max_le_iff]
      exact ⟨by linarith, by linarith, by linarith⟩)
    simp [hψ, h1]
  · intro η hη
    have h0 : f ((0 : ℝ), (0 : ℝ), η) = 0 := f.zero_of_le_dist (by
      simp only [p₀, Prod.dist_eq, Real.dist_eq, sub_self, abs_zero]
      exact le_max_of_le_right (le_max_of_le_right (by show r / 2 ≤ _; linarith)))
    simp [hψ, h0]
  · intro η hη
    have hv := C.ball_subset (C.symm_mem_rim hη).1
    show s (chartShift e f d 1 (e.symm ((0 : ℝ), (0 : ℝ), η))) = _
    rw [chartShift, if_pos (e.map_target hv), e.right_inv hv, Real.smoothTransition.one, one_mul]
    simp [hψ, d]

end Canon.Sutured.Piece
