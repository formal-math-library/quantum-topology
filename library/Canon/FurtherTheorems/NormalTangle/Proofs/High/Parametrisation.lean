/-
Every framed tangle is given by parametrised curves.
-/
import Canon.HigherFusion.Ribbon.Proofs.CurveSlab
import Canon.Lemmas.FieldTheoryResults.FramedCurves.FramedSystem
import Canon.Lemmas.FieldTheoryResults.FramedCurves.Positions

/-!
# Parametrisations of framed tangles

Every framed tangle consists of finitely many parametrised arcs and circles.  The arcs are parts of
curves of constant speed, which run vertically outside the cube.

## Main results

* `FieldTheoryResults.FramedCurves.exists_isSteady`
* `FieldTheoryResults.FramedCurves.isFramedSystem_curve`
* `FieldTheoryResults.FramedCurves.isTracedBy_curve`
-/

open Set Filter Topology Function Module HigherBord HigherFusion.Ribbon
open FurtherTheorems FurtherTheorems.FramedCurves
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FieldTheoryResults.FramedCurves

/-- A curve that leaves a half-space, and can only run in one line there, is a ray from then on. -/
theorem eq_ray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ → E}
    (hγ : ContDiff ℝ 1 γ) {l : E →L[ℝ] ℝ} {w : E} (hw : l w = 1) {c : ℝ}
    (h : ∀ s, c ≤ l (γ s) → deriv γ s = w ∨ deriv γ s = -w) {s₀ : ℝ} (h0 : l (γ s₀) = c)
    (h1 : 0 < l (deriv γ s₀)) {s : ℝ} (hs : s₀ ≤ s) : γ s = γ s₀ + (s - s₀) • w := by
  have hd : ∀ s, HasDerivAt (fun s => l (γ s)) (l (deriv γ s)) s := fun s =>
    l.hasFDerivAt.comp_hasDerivAt s (hγ.differentiable one_ne_zero s).hasDerivAt
  have hc : Continuous fun s => l (γ s) := l.continuous.comp hγ.continuous
  have hl : ∀ s, c ≤ l (γ s) → l (deriv γ s) ≠ 0 := fun s hs => by
    rcases h s hs with h | h <;> simp [h, hw]
  -- the curve does not return
  have hout : ∀ s, s₀ ≤ s → c ≤ l (γ s) := fun s₁ hs₁ => by
    rcases hs₁.eq_or_lt with rfl | hs₁
    · exact h0.ge
    obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hs₁.le) hc.continuousOn
    have hm' : c < l (γ m) := by
      have h2 := (hd s₀).hasDerivWithinAt (s := Ici s₀)
      have h3 := (hasDerivWithinAt_iff_tendsto_slope' (notMem_Ioi.2 le_rfl)).1
        ((hd s₀).hasDerivWithinAt (s := Ioi s₀))
      obtain ⟨r, hr, hr'⟩ := ((h3.eventually (lt_mem_nhds h1)).and
        (Ioo_mem_nhdsGT hs₁)).exists
      refine lt_of_lt_of_le ?_ (hmax (Ioo_subset_Icc_self hr'))
      have h4 := mul_pos (sub_pos.2 hr'.1) hr
      rw [← smul_eq_mul, sub_smul_slope, vsub_eq_sub, h0] at h4
      linarith
    rcases hm.2.eq_or_lt with rfl | hm2
    · exact hm'.le
    · have hm1 : s₀ < m := lt_of_le_of_ne hm.1 fun h => by
        subst h
        exact hm'.ne' h0
      exact absurd ((hmax.isLocalMax (Icc_mem_nhds hm1 hm2)).hasDerivAt_eq_zero (hd m))
        (hl m hm'.le)
  have hw' : ∀ s, s₀ ≤ s → deriv γ s = w := fun s hs => by
    refine (h s (hout s hs)).resolve_right fun hn => ?_
    have hcont : Continuous fun s => l (deriv γ s) := l.continuous.comp (hγ.continuous_deriv le_rfl)
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hs hcont.continuousOn
      (show (0 : ℝ) ∈ _ from ⟨by simp [hn, hw], h1.le⟩)
    exact hl r (hout r hr.1) hr0
  have := constant_of_has_deriv_right_zero (f := fun s => γ s - (s - s₀) • w) (a := s₀) (b := s)
    (hγ.continuous.sub (by fun_prop)).continuousOn (fun r hr => by
      have h2 := (hγ.differentiable one_ne_zero r).hasDerivAt.sub
        (((hasDerivAt_id r).sub_const s₀).smul_const w)
      rw [hw' r hr.1, one_smul, sub_self] at h2
      exact h2.hasDerivWithinAt) s ⟨hs, le_rfl⟩
  simp only [sub_self, zero_smul, sub_zero] at this
  rw [← this, sub_add_cancel]

variable {k : ℕ} {a b : List Bool} (M : FramedCurves k a b)

section Tangent

variable {M}

/-- The cross product of the bases is a tangent field. -/
theorem isTangentField_cross : IsTangentField M.carrier fun x => cross (M.frameAt x) := by
  refine ⟨continuous_cross.comp_continuousOn continuousOn_frameAt, fun x hx =>
    ⟨cross_ne_zero (linearIndependent_frameAt hx), ?_⟩⟩
  obtain ⟨F, hF⟩ := M.framing.isSubmanifold x hx
  refine ⟨_, F, by simp, hF, ?_⟩
  have h := cross_mem_tangentSpace hx
  rw [tangentSpace_eq_ker hF hx] at h
  exact h

end Tangent

namespace HasPositions

variable {M} {p : Fin a.length → ℝ} {q : Fin b.length → ℝ} (h : HasPositions M p q)
include h

/-- Outside the cube a curve of unit speed runs upwards or downwards. -/
theorem deriv_eq_or {γ : ℝ → EuclideanSpace ℝ (Fin (k + 2))}
    (hγ : Canon.IsUnitCurve M.carrier γ univ) {t : ℝ} (ht : γ t height ∉ Ioo (0 : ℝ) 1) :
    deriv γ t = up k ∨ deriv γ t = -up k := by
  have hm : ∀ t, γ t ∈ M.carrier := fun t => hγ.mapsTo (mem_univ t)
  obtain ⟨s, hs⟩ := h.exists_signFrame (hm t) ht
  have h1 := eq_smul_up (e := deriv γ t) (s := s) fun j => by
    rw [← hs, real_inner_comm]
    exact inner_deriv_frameAt (fun t => hγ.differentiableAt isOpen_univ (mem_univ t)) hm t j
  have h2 := hγ.norm_deriv t (mem_univ t)
  rw [h1, norm_smul, up, PiLp.norm_single, norm_one, mul_one,
    Real.norm_eq_abs] at h2
  rw [h1]
  rcases (abs_eq zero_le_one).1 h2 with h3 | h3 <;> simp [h3]

/-- The height is regular outside the open cube. -/
theorem isSubmersiveOnAt {x : EuclideanSpace ℝ (Fin (k + 2))} (hx : x ∈ M.carrier)
    (hx' : x height ∉ Ioo (0 : ℝ) 1) :
    IsSubmersiveOnAt 1 M.carrier (heightCLM (k := k)).toLinearMap ⊤ x := by
  obtain ⟨F, hF⟩ := M.framing.isSubmanifold x hx
  refine ⟨hx, _, F, by simp, hF, fun _ _ => trivial, fun t _ => ⟨t • up k, ?_, ?_⟩⟩
  · obtain ⟨s, hs⟩ := h.exists_signFrame hx hx'
    have h1 := M.isFamily_still.framed (x, 0) hx
    have h2 := h1.mem_tangentSpace_iff.2 (isTangent_up h1 hs)
    have h3 : up k ∈ tangentSpace M.carrier x := h2
    rw [tangentSpace_eq_ker hF hx] at h3
    rw [map_smul, show fderiv ℝ F x (up k) = 0 from h3, smul_zero]
  · simp [up]

end HasPositions

/-- Beyond an end a curve of unit speed that comes from inside the cube is vertical. -/
theorem HasPositions.eq_ray {M : FramedCurves k a b} {p : Fin a.length → ℝ} {q : Fin b.length → ℝ}
    (h : HasPositions M p q) {γ : ℝ → EuclideanSpace ℝ (Fin (k + 2))}
    (hγ : Canon.IsUnitCurve M.carrier γ univ) {z : Fin a.length ⊕ Fin b.length} {s₀ : ℝ}
    (h0 : γ s₀ = endPoint p q z) (hin : ∃ᶠ s in 𝓝[<] s₀, γ s height ∈ Ioo (0 : ℝ) 1) {s : ℝ}
    (hs : s₀ ≤ s) : γ s = endPoint p q z + (s - s₀) • outward z := by
  have hγ' : ContDiff ℝ ∞ γ := contDiffOn_univ.1 hγ.contDiffOn
  have key : ∀ (l : EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] ℝ) (c : ℝ), l (outward z) = 1 →
      l (endPoint p q z) = c → (∀ x : EuclideanSpace ℝ (Fin (k + 2)), c ≤ l x →
        x height ∉ Ioo (0 : ℝ) 1) → γ s = endPoint p q z + (s - s₀) • outward z := by
    intro l c hl hc hx
    have hd : ∀ s, c ≤ l (γ s) → deriv γ s = outward z ∨ deriv γ s = -outward z := fun s hs => by
      have h1 := h.deriv_eq_or hγ (hx _ hs)
      rcases z with r | r
      · simpa [outward, or_comm] using h1
      · simpa [outward] using h1
    have hc' : l (γ s₀) = c := by rw [h0, hc]
    rw [← h0]
    refine FramedCurves.eq_ray (hγ'.of_le (by simp)) hl hd hc' ?_ hs
    rcases hd s₀ hc'.ge with h1 | h1
    · rw [h1, hl]
      exact one_pos
    · exfalso
      have h2 : HasDerivAt (fun s => l (γ s)) (-1) s₀ := by
        have := l.hasFDerivAt.comp_hasDerivAt s₀ (hγ'.differentiable (by simp) s₀).hasDerivAt
        rwa [h1, map_neg, hl] at this
      have h3 := (hasDerivWithinAt_iff_tendsto_slope' (notMem_Iio.2 le_rfl)).1
        (h2.hasDerivWithinAt (s := Iio s₀))
      obtain ⟨r, hr, hr1, hr2⟩ := (hin.and_eventually ((h3.eventually
        (gt_mem_nhds neg_one_lt_zero)).and eventually_mem_nhdsWithin)).exists
      refine hx _ (le_of_lt ?_) hr
      have h4 := mul_pos_of_neg_of_neg (sub_neg.2 (mem_Iio.1 hr2)) hr1
      rw [← smul_eq_mul, sub_smul_slope, vsub_eq_sub, hc'] at h4
      linarith
  rcases z with r | r
  · exact key (-heightCLM) 0 (by simp [outward, up]) (by simp [endPoint]) fun x hx h =>
      absurd h.1 (by simpa using hx)
  · exact key heightCLM 1 (by simp [outward, up]) (by simp [endPoint]) fun x hx h =>
      absurd h.2 (not_lt.2 hx)

namespace HasPositions

variable {M} {p : Fin a.length → ℝ} {q : Fin b.length → ℝ} (h : HasPositions M p q)
include h

/-- The bases are constant beyond the ends. -/
theorem frameAt_beyond (z : Fin a.length ⊕ Fin b.length) {v : ℝ} (hv : 0 ≤ v) :
    M.frameAt (endPoint p q z + v • outward z) = endFrame z := by
  rcases z with r | r
  · refine (h.bottom _ (by simpa [endPoint, outward, up] using hv)).2 r
      (ext_coords (by simp) ?_ fun j => ?_)
    · simp [endPoint, outward, up, Fin.castSucc_ne_last]
    · simp [endPoint, outward, up, Fin.castSucc_ne_last]
  · refine (h.top _ (by simpa [endPoint, outward, up] using hv)).2 r
      (ext_coords (by simp) ?_ fun j => ?_)
    · simp [endPoint, outward, up, Fin.castSucc_ne_last]
    · simp [endPoint, outward, up, Fin.castSucc_ne_last]

end HasPositions

/-- A parametrisation of the part of a framed tangle in the cube, in the direction of the framing.
-/
abbrev Curves := SlabCurves M.carrier heightCLM 0 1 fun x => cross (M.frameAt x)

section Ends

variable {M} {p : Fin a.length → ℝ} {q : Fin b.length → ℝ} (h : HasPositions M p q)
include h

/-- The ends of the arcs are those of the tangle. -/
theorem exists_ends {m n : ℕ} {T : Set (EuclideanSpace ℝ (Fin (k + 2)))}
    {arc : Fin m → ℝ → EuclideanSpace ℝ (Fin (k + 2))}
    {circle : Fin n → ℝ → EuclideanSpace ℝ (Fin (k + 2))}
    {v : EuclideanSpace ℝ (Fin (k + 2)) → EuclideanSpace ℝ (Fin (k + 2))} (hT : T ⊆ M.carrier)
    (hT' : M.carrier ∩ heightCLM ⁻¹' Icc (0 : ℝ) 1 ⊆ T)
    (hP : IsSlabParam T heightCLM 0 1 v arc circle) :
    ∃ e : Fin m × Bool ≃ Fin a.length ⊕ Fin b.length,
      ∀ i ε, arc i (beyond ε 0) = endPoint p q (e (i, ε)) := by
  have hends : ∀ z : Fin m × Bool, ∃ w, endPoint p q w = arc z.1 (beyond z.2 0) := by
    rintro ⟨i, ε⟩
    refine h.exists_endPoint (hT (hP.arc_mem i _)) ?_
    cases ε
    · simpa using hP.arc_zero i
    · simpa using hP.arc_one i
  choose e he using hends
  have h01 : ∀ ε, beyond ε 0 ∈ Icc (0 : ℝ) 1 := by rintro (_ | _) <;> simp
  refine ⟨Equiv.ofBijective e ⟨fun z z' hz => ?_, fun w => ?_⟩, fun i ε => (he (i, ε)).symm⟩
  · obtain ⟨h1, h2⟩ := hP.arc_injective _ _ _ (h01 z.2) _ (h01 z'.2)
      ((he z).symm.trans ((congrArg _ hz).trans (he z')))
    exact Prod.ext h1 (injective_beyond_zero h2)
  · have hw : (endPoint p q w : EuclideanSpace ℝ (Fin (k + 2))) height ∉ Ioo (0 : ℝ) 1 ∧
        (endPoint p q w : EuclideanSpace ℝ (Fin (k + 2))) height ∈ Icc (0 : ℝ) 1 := by
      rcases w with r | r <;> simp [endPoint]
    have hw' : endPoint p q w ∈ T ∩ heightCLM ⁻¹' Icc (0 : ℝ) 1 :=
      ⟨hT' ⟨(h.endPoint_mem w).1, hw.2⟩, hw.2⟩
    rw [← hP.union_eq] at hw'
    rcases hw' with hw' | hw'
    · obtain ⟨i, t, ht, hit⟩ := mem_iUnion.1 hw'
      obtain ⟨ε, u, hu, rfl⟩ := exists_beyond_eq (t := t) fun ht' =>
        hw.1 (hit ▸ hP.arc_inside i t ht')
      refine ⟨(i, ε), h.injective_endPoint ?_⟩
      have hu' : u = 0 := by cases ε <;> simp at ht <;> linarith
      rw [he, ← hit, hu']
    · obtain ⟨j, t, hjt⟩ := mem_iUnion.1 hw'
      exact absurd (hjt ▸ hP.circle_inside j t) hw.1

variable {P : Curves M} {e : Fin P.numArcs × Bool ≃ Fin a.length ⊕ Fin b.length}

/-- The arcs are vertical beyond the ends. -/
theorem exists_arc_beyond (hP : P.IsSteady)
    (he : ∀ i ε, P.arc i (beyond ε 0) = endPoint p q (e (i, ε))) (i : Fin P.numArcs) (ε : Bool) :
    ∃ c > 0, ∀ u, 0 ≤ u →
      P.arc i (beyond ε u) = endPoint p q (e (i, ε)) + (c * u) • outward (e (i, ε)) := by
  obtain ⟨γ, p₀, T, hγ, hT, hPγ⟩ := hP.exists_isUnitCurve i
  have hin : ∀ s, 0 < s → s < T → γ (p₀ + s) height ∈ Ioo (0 : ℝ) 1 := fun s hs hs' => by
    have h1 := P.isParam.arc_inside i (s / T) ⟨div_pos hs hT, (div_lt_one hT).2 hs'⟩
    simp only [hPγ, mul_div_cancel₀ _ hT.ne'] at h1
    exact h1
  have h0 := he i ε
  refine ⟨T, hT, fun u hu => ?_⟩
  have hu' : 0 ≤ T * u := mul_nonneg hT.le hu
  cases ε
  · have hn := hγ.comp_neg isOpen_univ
    rw [preimage_univ] at hn
    have h1 := h.eq_ray hn (z := e (i, false)) (s₀ := -p₀) (by rw [← h0, hPγ]; simp) (by
      refine Eventually.frequently ?_
      filter_upwards [Ioo_mem_nhdsLT (show -p₀ - T < -p₀ by linarith)] with s hs
      have := hin (-s - p₀) (by linarith [hs.2]) (by linarith [hs.1])
      rwa [add_sub_cancel] at this) (show -p₀ ≤ -p₀ + T * u by linarith)
    rw [add_sub_cancel_left] at h1
    rw [← h1, hPγ, beyond_false]
    exact congrArg γ (by ring)
  · have h1 := h.eq_ray hγ (z := e (i, true)) (s₀ := p₀ + T) (by rw [← h0, hPγ]; simp) (by
      refine Eventually.frequently ?_
      filter_upwards [Ioo_mem_nhdsLT (show p₀ < p₀ + T by linarith)] with s hs
      have := hin (s - p₀) (by linarith [hs.1]) (by linarith [hs.2])
      rwa [add_sub_cancel] at this) (show p₀ + T ≤ p₀ + T + T * u by linarith)
    rw [add_sub_cancel_left] at h1
    rw [← h1, hPγ, beyond_true]
    exact congrArg γ (by ring)

omit h in
theorem curve_mem (P : Curves M) (i : Fin P.numArcs ⊕ Fin P.numCircles) (t : ℝ) :
    P.curve i t ∈ M.carrier := by
  rcases i with i | j
  · exact P.isParam.arc_mem i t
  · exact ((Set.ext_iff.1 P.isParam.union_eq _).1 (.inr (mem_iUnion.2 ⟨j, mem_range_self t⟩))).1

theorem hasEnds_curve (hP : P.IsSteady)
    (he : ∀ i ε, P.arc i (beyond ε 0) = endPoint p q (e (i, ε))) :
    HasEnds e (endPoint p q) P.curve where
  bottom r := by simp [endPoint]
  top r := by norm_num [endPoint]
  depth_eq z j := by rcases z with r | r <;> simp [endPoint]
  strictMono_bottom := by simpa [endPoint] using h.strictMono_bottom
  strictMono_top := by simpa [endPoint] using h.strictMono_top
  beyond_eq := exists_arc_beyond h hP he
  arc_inside := P.isParam.arc_inside
  circle_inside := P.isParam.circle_inside
  mem_Ioo i t := M.mem_Ioo _ (curve_mem P i t)

/-- **Every framed tangle is given by parametrised curves.** -/
theorem isFramedSystem_curve (hP : P.IsSteady)
    (he : ∀ i ε, P.arc i (beyond ε 0) = endPoint p q (e (i, ε))) :
    IsFramedSystem e P.curve fun i t => M.frameAt (P.curve i t) := by
  have hE := hasEnds_curve h hP he
  have hsm : ∀ i, ContDiff ℝ ∞ (P.curve i) := by
    rintro (i | j)
    · exact P.isParam.arc_contDiff i
    · exact P.isParam.circle_contDiff j
  have hper : ∀ i, Periodic (P.curve i) (period i) := by
    rintro (i | j) t
    · simp
    · exact P.isParam.circle_periodic j t
  have hfw : ∀ i t, 0 < ⟪cross (M.frameAt (P.curve i t)), deriv (P.curve i) t⟫ := by
    rintro (i | j) t
    · exact real_inner_comm (F := EuclideanSpace ℝ (Fin (k + 2))) _ _ ▸ hP.arc_forward i t
    · exact real_inner_comm (F := EuclideanSpace ℝ (Fin (k + 2))) _ _ ▸ P.isParam.circle_forward j t
  refine ⟨⟨⟨fun i => (hsm i).comp contDiff_snd, fun i _ t => hper i t, fun i _ t h0 => ?_,
    fun i j _ t t' heq => ?_, fun R => ?_⟩, fun i => ?_, fun i _ t => ?_, fun i x => ?_,
    fun i _ t j => ?_⟩, ⟨_, hE⟩, fun i ε u hu => ?_, hfw⟩
  · have := hfw i t
    rw [show deriv (P.curve i) t = 0 from h0, inner_zero_right] at this
    exact lt_irrefl _ this
  · have hfr : ∀ j t, P.circle j (Int.fract t) = P.circle j t := fun j t => by
      have := (P.isParam.circle_periodic j).int_mul (-⌊t⌋) t
      rwa [mul_one, Int.cast_neg, ← sub_eq_add_neg] at this
    rcases i with i | i <;> rcases j with j | j
    · obtain ⟨rfl, rfl⟩ := hP.arc_injective _ _ _ _ heq
      exact ⟨rfl, 0, by simp⟩
    · exact absurd heq (hP.arc_ne_circle i j t t')
    · exact absurd heq.symm (hP.arc_ne_circle j i t' t)
    · obtain ⟨rfl, h1⟩ := P.isParam.circle_injective i j _
        ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ _ ⟨Int.fract_nonneg t', Int.fract_lt_one t'⟩
        ((hfr _ _).trans (heq.trans (hfr _ _).symm))
      refine ⟨rfl, ⌊t'⌋ - ⌊t⌋, ?_⟩
      rw [Int.fract, Int.fract] at h1
      push_cast
      simp only [Sum.elim_inr]
      linarith
  · obtain ⟨r, hr⟩ := hE.exists_bound hE R
    refine ⟨max r 1, fun i _ t _ ht => ?_⟩
    rcases i with i | j
    · exact ⟨0, by simpa using .inl (hr i t 0 (by simp) (by simpa using ht))⟩
    · refine ⟨-⌊t⌋, le_max_of_le_right ?_⟩
      have h1 := Int.floor_le t
      have h2 := Int.lt_floor_add_one t
      rw [abs_le]
      push_cast
      simp only [Sum.elim_inr, mul_one]
      constructor <;> linarith
  · exact continuousOn_frameAt.comp_continuous ((hsm i).continuous.comp continuous_snd)
      fun x => curve_mem P i _
  · exact congrArg M.frameAt (hper i t)
  · exact linearIndependent_frameAt (curve_mem P i _)
  · exact inner_deriv_frameAt ((hsm i).differentiable (by simp)) (curve_mem P i) t j
  · obtain ⟨c, hc, h1⟩ := hE.beyond_eq i ε
    show M.frameAt (P.curve (.inl i) _) = _
    rw [h1 u hu]
    exact h.frameAt_beyond _ (mul_nonneg hc.le hu)

theorem isTracedBy_curve (hP : P.IsSteady)
    (he : ∀ i ε, P.arc i (beyond ε 0) = endPoint p q (e (i, ε))) :
    IsTracedBy M P.curve fun i t => M.frameAt (P.curve i t) := by
  refine ⟨fun x => ⟨fun hx => ?_, ?_⟩, fun i t hx => (M.frameAt_eq hx).symm⟩
  · by_cases hx' : x height ∈ Icc (0 : ℝ) 1
    · have h1 : x ∈ M.carrier ∩ heightCLM ⁻¹' Icc (0 : ℝ) 1 := ⟨hx, hx'⟩
      rw [← P.isParam.union_eq] at h1
      rcases h1 with h1 | h1
      · obtain ⟨i, t, -, hit⟩ := mem_iUnion.1 h1
        exact ⟨.inl i, t, hit⟩
      · obtain ⟨j, t, hjt⟩ := mem_iUnion.1 h1
        exact ⟨.inr j, t, hjt⟩
    · have hE := hasEnds_curve h hP he
      have hV := (isFramedSystem_curve h hP he).hasEndFrames
      by_cases h0 : x height ≤ 0
      · obtain ⟨r, hr⟩ := (h.bottom x h0).1.1 hx
        obtain ⟨u, hu, -⟩ := hE.exists_eq_mapCoord hV (.inl r) (t := x height)
          (by simpa [endPoint] using h0)
        refine ⟨_, u, hu.trans ?_⟩
        conv_rhs => rw [hr]
        exact ext_coords (by simp) (by simp [endPoint, mapCoord_of_ne, Fin.castSucc_ne_last])
          fun j => by simp [endPoint, mapCoord_of_ne, Fin.castSucc_ne_last]
      · have h1 : 1 ≤ x height := not_lt.1 fun h1 => hx' ⟨(not_le.1 h0).le, h1.le⟩
        obtain ⟨r, hr⟩ := (h.top x h1).1.1 hx
        obtain ⟨u, hu, -⟩ := hE.exists_eq_mapCoord hV (.inr r) (t := x height)
          (by simpa [endPoint] using h1)
        refine ⟨_, u, hu.trans ?_⟩
        conv_rhs => rw [hr]
        exact ext_coords (by simp) (by simp [endPoint, mapCoord_of_ne, Fin.castSucc_ne_last])
          fun j => by simp [endPoint, mapCoord_of_ne, Fin.castSucc_ne_last]
  · rintro ⟨i, t, rfl⟩
    exact curve_mem P i t

end Ends

/-- The part of a framed tangle in the cube has a parametrisation of constant speed. -/
theorem exists_isSteady : ∃ P : Curves M, P.IsSteady := by
  obtain ⟨p, q, h⟩ := exists_hasPositions M
  exact exists_slabCurves isSubmanifold_carrier M.isClosed_carrier one_pos (isCompact_slab M)
    (fun x hx hx' => h.isSubmersiveOnAt hx hx') isTangentField_cross

end FieldTheoryResults.FramedCurves
