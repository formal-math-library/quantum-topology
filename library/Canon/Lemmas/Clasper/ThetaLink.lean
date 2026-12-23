/-
The link along the edges of the theta clasper, in the 3-sphere.
-/
import Canon.Lemmas.Clasper.ThetaTorus
import Canon.Lemmas.Clasper.ThetaCurve
import Canon.Lemmas.Clasper.GraphTransport
import Canon.Lemmas.Knot.Longitude
import Canon.Knot.Sphere

/-!
# The link along the theta graph

Each of the three edges of the theta clasper carries the closed curve `Clasper.edgeCurve`, rotated
to the slot of the edge and folded onto the torus.  The three curves form a link; at each of the
two nodes they pass through the Borromean rings of the standard model.

## Main definitions and results

* `Clasper.thetaLink`: the link, in `ℝ³`; `Clasper.sphereTheta`, `Clasper.sphereThetaLink`: the
  theta clasper and its link in the 3-sphere.
* `Clasper.range_sphereThetaLink`: each component is the image of the half turn in the charts of
  the two nodes.
-/

open scoped Manifold ContDiff

open Set Real

noncomputable section

namespace Clasper

/-- The first node of the theta clasper for `v = false` and the second one for `v = true`. -/
def thetaNode (v : Bool) : Fin 0 ⊕ Fin 0 ⊕ Fin 2 := Sum.inr (Sum.inr (if v then 1 else 0))

/-- The closed curve along the edge `k` of the theta clasper. -/
def thetaKnot (k : Fin 3) (t : ℝ) : ℝ × ℂ := torusFold (slotRot k (edgeCurve (2 * t)))

/-- The chart of the second node on the half turn is the chart of the first node on its image
under the half turn of the band. -/
theorem thetaChart_true_slotRot (k : Fin 3) {q : ℝ × ℂ} (hq : |q.1| < 1) :
    thetaChart (thetaNode true) (slotRot k q) = torusFold (slotRot k (stdFlip false q)) := by
  refine (torusFold_eq_iff ?_ ?_).2 ⟨-thetaShift k, torusShift_rigidChart k q⟩
  · exact hq
  · simpa [slotRot, stdFlip] using hq

/-- The half turn lies in the chart domain of a node, at every slot. -/
theorem slotRot_halfTurn_mem (v : Bool) (k : Fin 3) {t : ℝ} (h : t ∈ Icc 0 (2 * π)) :
    slotRot k (halfTurn t) ∈ chartDomain (thetaNode v) := by
  show slotRot k (halfTurn t) ∈ nodeDomain
  have hh : |(halfTurn t).1| < 1 := lt_of_le_of_lt (abs_turnH_le t) (by norm_num)
  rcases halfTurn_core_or_band h with ⟨hc, hx⟩ | ⟨hx, hy⟩
  · refine Or.inl ⟨hh, ?_⟩
    show ‖slotDir k * (halfTurn t).2‖ < 3
    rw [norm_mul, show ‖slotDir k‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul,
      halfTurn_eq_stdTube hc]
    obtain ⟨-, a2, a3⟩ := stdTube_coords t 0
    have hcos : cos t ≤ 1 / 2 := by
      rw [halfTurn_eq_stdTube hc, a2] at hx
      simp at hx
      linarith
    refine (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
    rw [Complex.sq_norm, Complex.normSq_apply, a2, a3]
    simp
    nlinarith [Real.sin_sq_add_cos_sq t]
  · exact Or.inr (mem_iUnion.2 ⟨k, mem_image_of_mem _
      ⟨hh, by linarith, by linarith [(halfTurn_re_le h).1], hy⟩⟩)

/-- Two rotated slots meet only in points with equal first coordinate and turned second one. -/
private theorem slotRot_eq_iff {i j : Fin 3} {p q : ℝ × ℂ} :
    slotRot i p = slotRot j q → p.1 = q.1 ∧
      p.2 = (starRingEnd ℂ) (slotDir i) * slotDir j * q.2 := by
  intro h
  refine ⟨(congrArg Prod.fst h : (slotRot i p).1 = (slotRot j q).1), ?_⟩
  have h2 : slotDir i * p.2 = slotDir j * q.2 := congrArg Prod.snd h
  rw [mul_assoc, ← h2, ← mul_assoc, Complex.conj_mul',
    show ‖slotDir i‖ = 1 from Complex.norm_exp_ofReal_mul_I _]
  simp

/-- The turn between two different slots is by a third of a full turn either way. -/
private theorem conj_mul_cases {i j : Fin 3} (h : i ≠ j) :
    (starRingEnd ℂ) (slotDir i) * slotDir j = ⟨-1 / 2, sqrt 3 / 2⟩ ∨
      (starRingEnd ℂ) (slotDir i) * slotDir j = ⟨-1 / 2, -(sqrt 3 / 2)⟩ := by
  have e : ∀ w : ℂ, (starRingEnd ℂ) (slotDir i) * (slotDir i * w) = w := fun w => by
    rw [← mul_assoc, Complex.conj_mul',
      show ‖slotDir i‖ = 1 from Complex.norm_exp_ofReal_mul_I _]
    simp
  rcases slotDir_eq_mul_of_ne h with h | h
  · exact Or.inl (by rw [h, e])
  · exact Or.inr (by rw [h, e])

/-- A point of the ring at one slot lies in the half plane `Re ≤ 3/2` seen from another slot. -/
private theorem re_le_of_core {i j : Fin 3} (hij : i ≠ j) {t : ℝ}
    (ht : t ∈ Icc (π / 3) (5 * π / 3)) {p : ℝ × ℂ} (h : slotRot i p = slotRot j (halfTurn t)) :
    p.2.re ≤ 3 / 2 := by
  have h2 := (slotRot_eq_iff h).2
  rw [halfTurn_eq_stdTube ht] at h2
  obtain ⟨-, a2, a3⟩ := stdTube_coords t 0
  rw [h2, Complex.mul_re]
  have hs : sqrt 3 * sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hp := Real.sin_sq_add_cos_sq t
  rcases conj_mul_cases hij with e | e <;> rw [e, a2, a3] <;> simp
  · nlinarith [sq_nonneg (sqrt 3 * cos t - sin t)]
  · nlinarith [sq_nonneg (sqrt 3 * cos t + sin t)]

/-- A point over the band at one slot lies in the half plane `Re < 19/20` seen from another
slot. -/
private theorem re_lt_of_band {i j : Fin 3} (hij : i ≠ j) {p q : ℝ × ℂ} (hx : 2 ≤ q.2.re)
    (hy : |q.2.im| < 11 / 5) (h : slotRot i p = slotRot j q) : p.2.re < 19 / 20 := by
  rw [(slotRot_eq_iff h).2, Complex.mul_re]
  have hs : sqrt 3 * sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs0 := Real.sqrt_nonneg 3
  have hs' : sqrt 3 ≤ 7 / 4 := by nlinarith
  obtain ⟨h1, h2⟩ := abs_lt.1 hy
  rcases conj_mul_cases hij with e | e <;> rw [e] <;> simp <;> nlinarith

/-- A point of the rotated half turn determines the slot and the parameter. -/
theorem slotRot_halfTurn_inj {i j : Fin 3} {s t : ℝ} (hs : s ∈ Icc 0 (2 * π))
    (ht : t ∈ Icc 0 (2 * π)) (h : slotRot i (halfTurn s) = slotRot j (halfTurn t)) :
    i = j ∧ s = t := by
  by_cases hij : i = j
  · subst hij
    refine ⟨rfl, halfTurn_injOn hs ht ?_⟩
    obtain ⟨h1, h2⟩ := slotRot_eq_iff h
    rw [Complex.conj_mul', show ‖slotDir i‖ = 1 from Complex.norm_exp_ofReal_mul_I _] at h2
    exact Prod.ext h1 (by simpa using h2)
  exfalso
  rcases halfTurn_core_or_band hs with ⟨hsc, -⟩ | ⟨hsx, hsy⟩ <;>
    rcases halfTurn_core_or_band ht with ⟨htc, -⟩ | ⟨htx, hty⟩
  · rw [halfTurn_eq_stdTube hsc, halfTurn_eq_stdTube htc] at h
    exact slotRot_stdTube_ne_of_ne hij s t (by simp) (by simp) h
  · linarith [re_le_of_core (Ne.symm hij) hsc h.symm]
  · linarith [re_le_of_core hij htc h]
  · linarith [re_lt_of_band hij htx hty h]

/-- The half turn meets the rotated box around a band only at its own slot. -/
private theorem eq_of_halfTurn_eq_overlap {i m : Fin 3} {s : ℝ} (hs : s ∈ Icc 0 (2 * π))
    {q : ℝ × ℂ} (hq : q ∈ stdOverlap) (h : slotRot i (halfTurn s) = slotRot m q) :
    i = m ∧ halfTurn s = q := by
  by_cases him : i = m
  · subst him
    obtain ⟨h1, h2⟩ := slotRot_eq_iff h
    rw [Complex.conj_mul', show ‖slotDir i‖ = 1 from Complex.norm_exp_ofReal_mul_I _] at h2
    exact ⟨rfl, Prod.ext h1 (by simpa using h2)⟩
  exfalso
  obtain ⟨-, hq2, -, -⟩ := hq
  rcases halfTurn_core_or_band hs with ⟨hc, -⟩ | ⟨hx, hy⟩
  · linarith [re_le_of_core (Ne.symm him) hc h.symm]
  · linarith [re_lt_of_band (Ne.symm him) hx hy h.symm]

/-- A point of the half turns in the charts of the two nodes determines the node, the edge and
the parameter in `[0, 2π)`. -/
theorem thetaChart_halfTurn_inj {v v' : Bool} {i j : Fin 3} {s t : ℝ}
    (hs : s ∈ Ico 0 (2 * π)) (ht : t ∈ Ico 0 (2 * π))
    (h : thetaChart (thetaNode v) (slotRot i (halfTurn s)) =
      thetaChart (thetaNode v') (slotRot j (halfTurn t))) :
    v = v' ∧ i = j ∧ s = t := by
  have hs' := Ico_subset_Icc_self hs
  have ht' := Ico_subset_Icc_self ht
  rcases (isAtlas_theta.2.2.2.2.2.2.1 _ _ _ _ (slotRot_halfTurn_mem v i hs')
    (slotRot_halfTurn_mem v' j ht')).1 h with ⟨hv, he⟩ | ⟨x, y, hxy, he, -, -, q, hq, h1, h2⟩
  · refine ⟨?_, slotRot_halfTurn_inj hs' ht' he⟩
    revert hv
    cases v <;> cases v' <;> decide
  · exfalso
    obtain ⟨rfl, e1⟩ := eq_of_halfTurn_eq_overlap hs' hq h1
    obtain ⟨rfl, e2⟩ := eq_of_halfTurn_eq_overlap ht' (stdOverlap_stdFlip_mem _ hq) h2
    rw [← e1] at e2
    have hr := congrArg (fun p : ℝ × ℂ => p.2.re) e2
    have hi := congrArg (fun p : ℝ × ℂ => p.2.im) e2
    simp [stdFlip] at hr hi
    obtain ⟨a1, a2⟩ := halfTurn_re_le hs'
    obtain ⟨b1, b2⟩ := halfTurn_re_le ht'
    have s0 : s = 0 := (a2 (by linarith)).resolve_right hs.2.ne
    have t0 : t = 0 := (b2 (by linarith)).resolve_right ht.2.ne
    rw [s0, t0, halfTurn_zero] at hi
    simp at hi
    linarith [Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)]

/-- Every point of a curve along an edge is, for a node `v` and a parameter `s` in `[0, 2π)`,
the point of the half turn at `s` in the chart of `v`; the parameter of the curve is then
`(s + 2π v)/2` up to a period. -/
theorem thetaKnot_eq (k : Fin 3) (t : ℝ) :
    ∃ (v : Bool) (s : ℝ) (n : ℤ), s ∈ Ico 0 (2 * π) ∧
      2 * t = (if v then s + 2 * π else s) + n * (4 * π) ∧
      thetaKnot k t = thetaChart (thetaNode v) (slotRot k (halfTurn s)) := by
  have hπ := Real.pi_pos
  obtain ⟨u, n, hu, hn⟩ : ∃ (u : ℝ) (n : ℤ), u ∈ Ico 0 (4 * π) ∧ 2 * t = u + n * (4 * π) := by
    refine ⟨toIcoMod (by positivity : (0 : ℝ) < 4 * π) 0 (2 * t),
      toIcoDiv (by positivity : (0 : ℝ) < 4 * π) 0 (2 * t), ?_, ?_⟩
    · simpa using toIcoMod_mem_Ico (by positivity : (0 : ℝ) < 4 * π) 0 (2 * t)
    · rw [← zsmul_eq_mul]
      exact (toIcoMod_add_toIcoDiv_zsmul _ 0 (2 * t)).symm
  have hper : edgeCurve (2 * t) = edgeCurve u := by
    rw [hn]
    exact edgeCurve_periodic.int_mul n u
  rcases lt_or_ge u (2 * π) with h | h
  · refine ⟨false, u, n, ⟨hu.1, h⟩, hn, ?_⟩
    rw [thetaKnot, hper, edgeCurve_eq_halfTurn ⟨hu.1, h.le⟩]
    rfl
  · refine ⟨true, u - 2 * π, n, ⟨by linarith, by linarith [hu.2]⟩, by simp [hn], ?_⟩
    have e := edgeCurve_add_two_pi (t := u - 2 * π) ⟨by linarith, by linarith [hu.2]⟩
    rw [sub_add_cancel] at e
    rw [thetaKnot, hper, e,
      thetaChart_true_slotRot k (lt_of_le_of_lt (abs_turnH_le _) (by norm_num))]

/-- The values of the curve along an edge on its two halves. -/
theorem thetaKnot_half (k : Fin 3) (v : Bool) {s : ℝ} (h : s ∈ Icc 0 (2 * π)) :
    thetaKnot k ((if v then s + 2 * π else s) / 2) =
      thetaChart (thetaNode v) (slotRot k (halfTurn s)) := by
  unfold thetaKnot
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  cases v
  · simp only [Bool.false_eq_true, if_false]
    rw [edgeCurve_eq_halfTurn h]
    rfl
  · simp only [if_true]
    rw [edgeCurve_add_two_pi h,
      thetaChart_true_slotRot k (lt_of_le_of_lt (abs_turnH_le _) (by norm_num))]

/-- The linear map underlying a rotation to a slot. -/
private def slotRotLinear (k : Fin 3) : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℂ).prod (slotDir k • ContinuousLinearMap.snd ℝ ℝ ℂ)

/-- Each component of the theta link is smooth. -/
private theorem contDiff_thetaKnot (k : Fin 3) : ContDiff ℝ ∞ (thetaKnot k) :=
  contDiff_torusFold.comp ((contDiff_slotRot k).comp
    (contDiff_edgeCurve.comp (contDiff_const.mul contDiff_id)))

/-- The curve of an edge has non-vanishing velocity. -/
private theorem deriv_edgeCurve_ne_zero (t : ℝ) : deriv edgeCurve t ≠ 0 := by
  have hπ := Real.pi_pos
  obtain ⟨u, n, hu, hn⟩ : ∃ (u : ℝ) (n : ℤ), u ∈ Ico 0 (4 * π) ∧ t = u + n * (4 * π) := by
    refine ⟨toIcoMod (by positivity : (0 : ℝ) < 4 * π) 0 t,
      toIcoDiv (by positivity : (0 : ℝ) < 4 * π) 0 t, ?_, ?_⟩
    · simpa using toIcoMod_mem_Ico (by positivity : (0 : ℝ) < 4 * π) 0 t
    · rw [← zsmul_eq_mul]
      exact (toIcoMod_add_toIcoDiv_zsmul _ 0 t).symm
  have hd : deriv edgeCurve t = deriv edgeCurve u := by
    have e : (fun x => edgeCurve (x + n * (4 * π))) = edgeCurve :=
      funext fun x => edgeCurve_periodic.int_mul n x
    rw [hn]
    conv_rhs => rw [← e]
    rw [deriv_comp_add_const]
  rw [hd]
  have hec := (contDiff_edgeCurve.differentiable (by simp)) u
  have hht := fun x => (contDiff_halfTurn.differentiable (by simp)) x
  have hus : ∀ {a b : ℝ}, a < b → a ≤ u → u < b →
      UniqueDiffWithinAt ℝ (Icc a b) u := fun hab h1 h2 =>
    uniqueDiffOn_Icc hab u ⟨h1, h2.le⟩
  rcases lt_or_ge u (2 * π) with h | h
  · have hU := hus (show (0 : ℝ) < 2 * π by positivity) hu.1 h
    have e : deriv edgeCurve u = deriv halfTurn u := by
      rw [← hec.derivWithin hU, ← (hht u).derivWithin hU]
      exact derivWithin_congr (fun x hx => edgeCurve_eq_halfTurn hx)
        (edgeCurve_eq_halfTurn ⟨hu.1, h.le⟩)
    rw [e]
    exact deriv_halfTurn_ne_zero ⟨hu.1, h.le⟩
  · have hU := hus (show 2 * π < 4 * π by linarith) h hu.2
    set w := u - 2 * π with hw
    have hflip : HasDerivAt (fun x => stdFlip false (halfTurn (x - 2 * π)))
        ((deriv halfTurn w).1, -(deriv halfTurn w).2) u := by
      have h1 := ((hht w).hasDerivAt).scomp u ((hasDerivAt_id u).sub_const (2 * π))
      rw [one_smul] at h1
      have hf : HasFDerivAt (fun p : ℝ × ℂ => (p.1, (26 / 5 : ℂ) - p.2))
          ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (-ContinuousLinearMap.snd ℝ ℝ ℂ))
          (halfTurn w) := hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_sub _)
      have h2 := hf.comp_hasDerivAt u h1
      simpa [Function.comp_def, stdFlip] using h2
    have e : deriv edgeCurve u = ((deriv halfTurn w).1, -(deriv halfTurn w).2) := by
      rw [← hec.derivWithin hU, ← hflip.hasDerivWithinAt.derivWithin hU]
      have hcg : ∀ x ∈ Icc (2 * π) (4 * π),
          edgeCurve x = stdFlip false (halfTurn (x - 2 * π)) := fun x hx => by
        have := edgeCurve_add_two_pi (t := x - 2 * π) ⟨by linarith [hx.1], by linarith [hx.2]⟩
        rwa [sub_add_cancel] at this
      exact derivWithin_congr hcg (hcg u ⟨h, hu.2.le⟩)
    rw [e]
    intro h0
    refine deriv_halfTurn_ne_zero (t := w) ⟨by linarith, by linarith [hu.2]⟩ ?_
    simp [Prod.ext_iff] at h0
    exact Prod.ext h0.1 h0.2

/-- Each component of the theta link has non-vanishing velocity. -/
private theorem hasDerivAt_thetaKnot (k : Fin 3) (t : ℝ) :
    ∃ d ≠ 0, HasDerivAt (thetaKnot k) d t := by
  have h1 := ((contDiff_edgeCurve.differentiable (by simp)) (2 * t)).hasDerivAt.scomp t
    ((hasDerivAt_id t).const_mul 2)
  have h2 := (slotRotLinear k).hasFDerivAt.comp_hasDerivAt t h1
  have h3 := ((contDiff_torusFold.differentiable (by simp))
    (slotRot k (edgeCurve (2 * t)))).hasFDerivAt.comp_hasDerivAt t h2
  refine ⟨_, ?_, h3⟩
  have hdet : (fderiv ℝ torusFold (slotRot k (edgeCurve (2 * t)))).det ≠ 0 := by
    rw [det_fderiv_torusFold]
    have hh : |(slotRot k (edgeCurve (2 * t))).1| < 1 := by
      show |(edgeCurve (2 * t)).1| < 1
      unfold edgeCurve
      split_ifs
      · exact lt_of_le_of_lt (abs_turnH_le _) (by norm_num)
      · show |(if false then _ else _ : ℝ × ℂ).1| < 1
        exact lt_of_le_of_lt (abs_turnH_le _) (by norm_num)
    obtain ⟨a1, a2⟩ := abs_lt.1 hh
    have hc := Real.neg_one_le_cos (torusLatitude (slotRot k (edgeCurve (2 * t))))
    have hR : 0 < 6 + (2 + (slotRot k (edgeCurve (2 * t))).1) *
        cos (torusLatitude (slotRot k (edgeCurve (2 * t)))) := by nlinarith
    have hr : 0 < 2 + (slotRot k (edgeCurve (2 * t))).1 := by linarith
    have := Real.pi_pos
    have : (0 : ℝ) < sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    positivity
  have hinj : Function.Injective (fderiv ℝ torusFold (slotRot k (edgeCurve (2 * t)))) :=
    (LinearMap.equivOfDetNeZero _ hdet).injective
  intro h0
  have h4 := hinj (h0.trans (map_zero _).symm)
  have h5 : (2 : ℝ) • deriv edgeCurve (2 * t) = 0 := by
    simp [slotRotLinear, Prod.ext_iff] at h4
    obtain ⟨e1, e2⟩ := h4
    refine Prod.ext (by simpa using e1) ?_
    simpa [slotDir_ne_zero] using e2
  exact deriv_edgeCurve_ne_zero _ ((smul_eq_zero.1 h5).resolve_left two_ne_zero)

/-- The link along the edges of the theta clasper, read in `ℝ³`. -/
def thetaLink : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 3 where
  toFun k t := modelToEuclidean (thetaKnot k t)
  contMDiff' k := (modelToEuclidean.contDiff.comp (contDiff_thetaKnot k)).contMDiff
  periodic' k t := by
    show modelToEuclidean (thetaKnot k (t + 2 * π)) = modelToEuclidean (thetaKnot k t)
    unfold thetaKnot
    rw [show 2 * (t + 2 * π) = 2 * t + 4 * π by ring, edgeCurve_periodic]
  mfderiv_ne_zero' k t := by
    obtain ⟨d, hd0, hd⟩ := hasDerivAt_thetaKnot k t
    have h := modelToEuclidean.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd
    rw [mfderiv_eq_fderiv]
    intro h0
    have e : ContinuousLinearMap.toSpanSingleton ℝ (modelToEuclidean d) = 0 :=
      h.hasFDerivAt.fderiv.symm.trans h0
    have := DFunLike.congr_fun e (1 : ℝ)
    simp at this
    exact hd0 this
  injective' i j s t h := by
    obtain ⟨v, a, n, ha, hs, hsi⟩ := thetaKnot_eq i s
    obtain ⟨v', b, n', hb, ht, htj⟩ := thetaKnot_eq j t
    have h' : thetaKnot i s = thetaKnot j t := modelToEuclidean.injective h
    rw [hsi, htj] at h'
    obtain ⟨rfl, rfl, rfl⟩ := thetaChart_halfTurn_inj ha hb h'
    exact ⟨rfl, n - n', by push_cast; linarith⟩

/-- The theta clasper in the 3-sphere. -/
def sphereTheta : GraphClasper (Manifold.sphereOrientation 3)
    (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  thetaClasper.map (Manifold.sphereOrientation 3) ∅ modelToSphere
    contMDiff_modelToSphere injective_modelToSphere preserves_modelToSphere
    (fun x => by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _)
    (fun _ => Iff.rfl)

/-- The star charts of the theta clasper in the 3-sphere. -/
theorem isAtlas_sphereTheta :
    IsAtlas (Manifold.sphereOrientation 3) ∅ sphereTheta.leaf sphereTheta.diskLeaf
      sphereTheta.node sphereTheta.edge thetaEnds (fun _ => false)
      (fun c => modelToSphere ∘ thetaChart c) :=
  isAtlas_theta.map contMDiff_modelToSphere injective_modelToSphere preserves_modelToSphere
    (fun x => by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _)
    (fun _ => Iff.rfl)

/-- The link along the edges of the theta clasper in the 3-sphere. -/
def sphereThetaLink : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3 :=
  thetaLink.toSphere

/-- A component of the link along the theta graph consists of the half turns, rotated to the slot
of its edge, in the charts of the two nodes. -/
theorem range_sphereThetaLink (k : Fin 3) :
    range (sphereThetaLink k) =
      ⋃ v : Bool, (modelToSphere ∘ thetaChart (thetaNode v)) ''
        (slotRot k '' (halfTurn '' Icc 0 (2 * π))) := by
  ext x
  simp only [mem_iUnion, mem_range, mem_image]
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨v, s, n, hs, -, he⟩ := thetaKnot_eq k t
    exact ⟨v, _, ⟨_, ⟨s, Ico_subset_Icc_self hs, rfl⟩, rfl⟩, congrArg modelToSphere he.symm⟩
  · rintro ⟨v, _, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, congrArg modelToSphere (thetaKnot_half k v hs)⟩

end Clasper
