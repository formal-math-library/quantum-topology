import Canon.Lemmas.Bordism.Higher.CircleLoop
import Canon.Lemmas.Bordism.Higher.StrStabilize
import Canon.Lemmas.Bordism.Higher.FramedAction
import Canon.Lemmas.Bordism.Higher.TiltedLine
import Canon.Lemmas.HigherCat.GammaMonoid

/-!
# The bend: a framed bordism from the empty set to two opposite points

A one-dimensional framed bordism with straight ends, embedded in `ℝ × (-1, 1)` with the
intervals `[-1, -1/2] ≤ [0, 1]`: its manifold is cut out by `(2 v - 1)^2 = g t` for a smooth
function `g` of the height `t` that is constant `1` for `t ≥ 0`, is negative for `t ≤ -1/2` and
is strictly increasing in between.  Over the first interval it is empty.  Over the last one it
consists of the framed point, on the line `v = 0`, and of the line `v = 1` with the opposite
framing.  It exhibits the point with the opposite framing as the dual of the framed point.

## Main definitions

* `HigherBord.bendProfile`: the function `g`.
* `HigherBord.PBordFrGamma.bend`: the bend, a cell of multi-index `(1)`.
* `HigherBord.PBordFrGamma.oppositeStrand`: the line `v = 1` over `(0, 1)` with the opposite
  framing, an object.
* `HigherBord.PBordFrGamma.bendEnds`: the pair of the point and the opposite strand.
* `HigherBord.PBordFrGamma.slide`: the path that moves the opposite strand from `v = 0` to
  `v = 1`.

## Main results

* `HigherBord.PBordFrGamma.bend_reindex_zero`: the source of the bend is empty.
* `HigherBord.PBordFrGamma.bend_reindex_one`: the target of the bend is the union of the pair.
* `HigherBord.PBordFrGamma.slide_δ_zero`, `HigherBord.PBordFrGamma.slide_δ_one`: the path joins
  the point with the reversed framing to the opposite strand.
-/

open CategoryTheory Opposite Bundle Simplicial

open scoped ContDiff Topology

namespace HigherBord

/-! ### The profile -/

/-- The profile of the bend: `1` for `t ≥ 0`, and `1 - exp (3 + 1/t)` for `t < 0`. -/
noncomputable def bendProfile (t : ℝ) : ℝ := 1 - Real.exp 3 * expNegInvGlue (-t)

/-- The derivative of the profile of the bend. -/
noncomputable def bendSlope (t : ℝ) : ℝ := deriv bendProfile t

/-- The profile is smooth. -/
theorem contDiff_bendProfile : ContDiff ℝ ∞ bendProfile :=
  contDiff_const.sub (contDiff_const.mul (expNegInvGlue.contDiff.comp contDiff_neg))

/-- The derivative of the profile is continuous. -/
theorem continuous_bendSlope : Continuous bendSlope :=
  contDiff_bendProfile.continuous_deriv (by simp)

/-- The profile is `1` for `t ≥ 0`. -/
theorem bendProfile_of_nonneg {t : ℝ} (h : 0 ≤ t) : bendProfile t = 1 := by
  simp [bendProfile, expNegInvGlue.zero_of_nonpos (neg_nonpos.2 h)]

/-- The profile has derivative `0` for `t ≥ 0`. -/
theorem bendSlope_of_nonneg {t : ℝ} (h : 0 ≤ t) : bendSlope t = 0 := by
  have h1 : HasDerivWithinAt bendProfile (bendSlope t) (Set.Ici t) t :=
    (contDiff_bendProfile.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt bendProfile 0 (Set.Ici t) t :=
    (hasDerivWithinAt_const t (Set.Ici t) (1 : ℝ)).congr
      (fun s hs => bendProfile_of_nonneg (h.trans hs)) (bendProfile_of_nonneg h)
  exact (uniqueDiffWithinAt_Ici t).eq_deriv _ h1 h2

/-- The profile never exceeds `1`. -/
theorem bendProfile_le_one (t : ℝ) : bendProfile t ≤ 1 := by
  have := mul_nonneg (Real.exp_pos 3).le (expNegInvGlue.nonneg (-t))
  simp only [bendProfile]
  linarith

/-- The profile on the negative half-line. -/
theorem bendProfile_of_neg {t : ℝ} (h : t < 0) :
    bendProfile t = 1 - Real.exp 3 * Real.exp t⁻¹ := by
  simp [bendProfile, expNegInvGlue, not_le.2 (neg_pos.2 h), inv_neg]

/-- The profile is negative for `t ≤ -1/2`. -/
theorem bendProfile_neg {t : ℝ} (h : t ≤ -1 / 2) : bendProfile t < 0 := by
  have h0 : t < 0 := by linarith
  rw [bendProfile_of_neg h0, ← Real.exp_add, sub_neg, Real.one_lt_exp_iff]
  have h1 : -2 ≤ t⁻¹ := by
    rw [← one_div, le_div_iff_of_neg h0]
    linarith
  linarith

/-- The profile increases strictly on the negative half-line. -/
theorem bendSlope_pos {t : ℝ} (h : t < 0) : 0 < bendSlope t := by
  have h1 : HasDerivAt (fun s => 1 - Real.exp 3 * Real.exp s⁻¹)
      (0 - Real.exp 3 * (Real.exp t⁻¹ * -(t ^ 2)⁻¹)) t :=
    (hasDerivAt_const t (1 : ℝ)).sub (((hasDerivAt_inv h.ne).exp).const_mul _)
  have h2 : HasDerivAt bendProfile (0 - Real.exp 3 * (Real.exp t⁻¹ * -(t ^ 2)⁻¹)) t :=
    h1.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Iio_mem_nhds h)
      fun s hs => bendProfile_of_neg hs)
  have h0 : t ≠ 0 := h.ne
  rw [bendSlope, h2.deriv, zero_sub, mul_neg, mul_neg, neg_neg]
  positivity

/-! ### The manifold -/

/-- The intervals `[-1, -1/2] ≤ [0, 1]` of the bend. -/
noncomputable def bendIntervals : IntSimplex 1 0 :=
  IntSimplex.constPair 0 (-1) (-1 / 2) 0 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- The bend: the points `(v, t)` with `(2 v - 1)^2 = g t` and `-1 < t < 1`. -/
def bendSet : Set (Total 1 1 0) :=
  {x | (2 * x.1 0 - 1) ^ 2 = bendProfile (x.2.1 0) ∧ -1 < x.2.1 0 ∧ x.2.1 0 < 1}

/-- The two equations of the bend in the ambient vector space. -/
noncomputable def bendEquation (e : Ambient 1 1 0) : Fin 2 → ℝ :=
  ![(2 * e.1 0 - 1) ^ 2 - bendProfile (e.2.1 0), e.2.2 0 - 1]

/-- The box spanned by the intervals of the bend is the interval `(-1, 1)`. -/
theorem mem_boxFamily_bendIntervals (q : (Fin 1 → ℝ) × ExtSimplex 0) :
    q ∈ boxFamily (fun _ : Fin 1 => bendIntervals) ↔ -1 < q.1 0 ∧ q.1 0 < 1 := by
  constructor
  · intro h
    exact h 0
  · intro h i
    rw [Fin.fin_one_eq_zero i]
    exact h

/-- At every point of the bend the horizontal or the vertical derivative of the equation is not
zero. -/
theorem bend_norm_pos {x : Total 1 1 0} (hx : x ∈ bendSet) :
    0 < bendSlope (x.2.1 0) ^ 2 + 4 * (2 * x.1 0 - 1) ^ 2 := by
  rcases lt_or_ge (x.2.1 0) 0 with h | h
  · have := bendSlope_pos h
    positivity
  · rw [hx.1, bendProfile_of_nonneg h]
    positivity

/-- The bend is bounded in the direction of `v`. -/
theorem isBounded_fst_bendSet : Bornology.IsBounded (Prod.fst '' bendSet) := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin 1 → ℝ)) (r := 1)).subset ?_
  rintro v ⟨x, ⟨h1, -, -⟩, rfl⟩
  have := bendProfile_le_one (x.2.1 0)
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Fin.fin_one_eq_zero i, Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith

/-- The bend is closed in the plane over the interval `(-1, 1)`. -/
theorem mem_bendSet_of_mem_closure {x : Total 1 1 0} (hx : x ∈ closure bendSet)
    (hbox : x.2 ∈ boxFamily (fun _ : Fin 1 => bendIntervals)) : x ∈ bendSet := by
  have hcl : IsClosed {y : Total 1 1 0 | (2 * y.1 0 - 1) ^ 2 = bendProfile (y.2.1 0)} :=
    isClosed_eq (by unfold Total; fun_prop)
      (contDiff_bendProfile.continuous.comp (by unfold Total; fun_prop))
  exact ⟨closure_minimal (fun y hy => hy.1) hcl hx, (mem_boxFamily_bendIntervals x.2).1 hbox⟩

/-- The image of the bend in the ambient vector space. -/
theorem image_bendSet :
    Total.toAmbient '' bendSet =
      {e : Ambient 1 1 0 | ((2 * e.1 0 - 1) ^ 2 = bendProfile (e.2.1 0) ∧ -1 < e.2.1 0 ∧
        e.2.1 0 < 1) ∧ e.2.2 0 = 1} := by
  ext e
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨hx, ?_⟩
    have h := x.2.2.2
    rwa [Fin.sum_univ_one] at h
  · rintro ⟨h1, h3⟩
    exact ⟨(e.1, e.2.1, ⟨e.2.2, by rw [Fin.sum_univ_one]; exact h3⟩), h1, rfl⟩

/-- The equations of the bend are smooth. -/
theorem contDiff_bendEquation : ContDiff ℝ ∞ bendEquation := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact ContDiff.sub (f := fun e : Ambient 1 1 0 => (2 * e.1 0 - 1) ^ 2) (by fun_prop)
      (contDiff_bendProfile.comp (by fun_prop))
  · show ContDiff ℝ ∞ fun e : Ambient 1 1 0 => e.2.2 0 - 1
    fun_prop

/-- The derivative of the equations of the bend. -/
theorem fderiv_bendEquation (x e : Ambient 1 1 0) :
    fderiv ℝ bendEquation x e =
      ![4 * (2 * x.1 0 - 1) * e.1 0 - bendSlope (x.2.1 0) * e.2.1 0, e.2.2 0] := by
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    (contDiff_bendEquation.differentiable (by simp) x) fun i => ?_
  have hv : HasDerivAt (fun s : ℝ => x.1 0 + s * e.1 0) (e.1 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e.1 0)).const_add (x.1 0)
  have ht : HasDerivAt (fun s : ℝ => x.2.1 0 + s * e.2.1 0) (e.2.1 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e.2.1 0)).const_add (x.2.1 0)
  have hs : HasDerivAt (fun s : ℝ => x.2.2 0 + s * e.2.2 0) (e.2.2 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e.2.2 0)).const_add (x.2.2 0)
  fin_cases i
  · have hg : HasDerivAt bendProfile (bendSlope (x.2.1 0)) (x.2.1 0 + 0 * e.2.1 0) := by
      rw [zero_mul, add_zero]
      exact (contDiff_bendProfile.differentiable (by simp) _).hasDerivAt
    have h : HasDerivAt
        (fun s : ℝ => (2 * (x.1 0 + s * e.1 0) - 1) ^ 2 - bendProfile (x.2.1 0 + s * e.2.1 0))
        (4 * (2 * x.1 0 - 1) * e.1 0 - bendSlope (x.2.1 0) * e.2.1 0) 0 :=
      ((((hv.const_mul 2).sub_const 1).pow 2).sub
        (show HasDerivAt (fun s : ℝ => bendProfile (x.2.1 0 + s * e.2.1 0))
          (bendSlope (x.2.1 0) * e.2.1 0) 0 from hg.comp (h₂ := bendProfile) (0 : ℝ)
              ht)).congr_deriv
        (by norm_num; ring)
    simpa [bendEquation] using h
  · have h : HasDerivAt (fun s : ℝ => x.2.2 0 + s * e.2.2 0 - 1) (e.2.2 0) 0 := hs.sub_const 1
    simpa [bendEquation] using h

/-- The equations of the bend are a local equation of the bend at each of its points. -/
theorem isLocalEquation_bend {x : Total 1 1 0} (hx : x ∈ bendSet) :
    IsLocalEquation (Total.toAmbient '' bendSet) x.toAmbient bendEquation := by
  refine ⟨contDiff_bendEquation, ?_,
    {e : Ambient 1 1 0 | -1 < e.2.1 0 ∧ e.2.1 0 < 1}, ?_, hx.2, ?_⟩
  · intro y
    have h := bend_norm_pos hx
    have hD : 0 < 16 * (2 * x.1 0 - 1) ^ 2 + bendSlope (x.2.1 0) ^ 2 := by
      nlinarith [sq_nonneg (2 * x.1 0 - 1)]
    refine ⟨(fun _ => 4 * (2 * x.1 0 - 1) * y 0 /
        (16 * (2 * x.1 0 - 1) ^ 2 + bendSlope (x.2.1 0) ^ 2),
      fun _ => -(bendSlope (x.2.1 0) * y 0 /
        (16 * (2 * x.1 0 - 1) ^ 2 + bendSlope (x.2.1 0) ^ 2)), fun _ => y 1), ?_⟩
    rw [fderiv_bendEquation]
    funext i
    fin_cases i
    · show 4 * (2 * x.1 0 - 1) * (4 * (2 * x.1 0 - 1) * y 0 / _) -
        bendSlope (x.2.1 0) * -(bendSlope (x.2.1 0) * y 0 / _) = y 0
      rw [mul_neg, sub_neg_eq_add, ← mul_div_assoc, ← mul_div_assoc, ← add_div,
        div_eq_iff hD.ne']
      ring
    · rfl
  · exact (isOpen_lt (by fun_prop) (by fun_prop)).and (isOpen_lt (by fun_prop) (by fun_prop))
  · rw [image_bendSet]
    ext e
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨⟨h1, -⟩, h3⟩, h2⟩
      refine ⟨?_, h2⟩
      funext i
      fin_cases i
      · show (2 * e.1 0 - 1) ^ 2 - bendProfile (e.2.1 0) = 0
        linarith
      · show e.2.2 0 - 1 = 0
        linarith
    · rintro ⟨h, h2⟩
      have h0 : (2 * e.1 0 - 1) ^ 2 - bendProfile (e.2.1 0) = 0 := congrFun h 0
      have h1 : e.2.2 0 - 1 = 0 := congrFun h 1
      exact ⟨⟨⟨by linarith, h2⟩, by linarith⟩, h2⟩

/-- The bend, a bordism from the empty set to two points. -/
noncomputable def PBordSimplex.bend : PBordSimplex 1 1 1 (fun _ => 1) 0 where
  I := fun _ => bendIntervals
  M := bendSet
  subset_box x hx := (mem_boxFamily_bendIntervals x.2).2 hx.2
  isBounded := isBounded_fst_bendSet
  isClosed _ hx hbox := mem_bendSet_of_mem_closure hx hbox
  proper _ hK hKc :=
    isCompact_inter_preimage_of_isBounded isBounded_fst_bendSet
      (fun _ hx hbox => mem_bendSet_of_mem_closure hx hbox) hK hKc
  submersion x hx := by
    refine ⟨⟨x, hx, rfl⟩, 2, bendEquation, ?_, isLocalEquation_bend hx,
      fun e he => (isLocalEquation_bend hx).simplexProj_mem hx he,
      fun w hw => ⟨0, by simp, ?_⟩⟩
    · rw [finrank_ambient]
    · rw [eq_zero_of_mem_simplexDirection_zero hw, map_zero]
  cut_submersive i j x hx h1 h2 := by
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst hi
    have ht : (0 : ℝ) ≤ x.2.1 0 := by
      fin_cases j
      · have h2' : x.2.1 0 ≤ -1 / 2 := h2
        have := bendProfile_neg h2'
        nlinarith [hx.1, sq_nonneg (2 * x.1 0 - 1)]
      · exact h1
    have hs : bendSlope (x.2.1 0) = 0 := bendSlope_of_nonneg ht
    refine ⟨⟨x, hx, rfl⟩, 2, bendEquation, ?_, isLocalEquation_bend hx,
      fun e he => (isLocalEquation_bend hx).cutProj_mem hx 0 he, fun w hw => ?_⟩
    · rw [finrank_ambient]
    · refine ⟨(0, fun _ => w.1 ⟨0, le_rfl⟩, 0), ?_, ?_⟩
      · rw [fderiv_bendEquation, show x.toAmbient.2.1 0 = x.2.1 0 from rfl, hs]
        funext m
        fin_cases m <;> simp
      · refine Prod.ext (funext fun m => ?_) ?_
        · exact congrArg w.1 (Subtype.ext (Subsingleton.elim (α := Fin 1) _ _))
        · exact (eq_zero_of_mem_simplexDirection_zero hw.2).symm

/-- A vector is vertical at a point of the bend exactly when it is killed by the derivative of
the equation. -/
theorem mem_verticalSpace_bendSet {x : Total 1 1 0} (hx : x ∈ bendSet)
    (u : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    u ∈ verticalSpace bendSet x ↔
      4 * (2 * x.1 0 - 1) * u.1 0 = bendSlope (x.2.1 0) * u.2 0 := by
  have hmem : x.toAmbient ∈ Total.toAmbient '' bendSet := ⟨x, hx, rfl⟩
  change (u.1, u.2, (0 : Fin 1 → ℝ)) ∈ tangentSpace (Total.toAmbient '' bendSet) x.toAmbient ↔ _
  rw [tangentSpace_eq_ker (isLocalEquation_bend hx) hmem, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, fderiv_bendEquation]
  constructor
  · intro h
    have h0 : 4 * (2 * x.1 0 - 1) * u.1 0 - bendSlope (x.2.1 0) * u.2 0 = 0 := congrFun h 0
    linarith
  · intro h
    funext i
    fin_cases i
    · show 4 * (2 * x.1 0 - 1) * u.1 0 - bendSlope (x.2.1 0) * u.2 0 = 0
      linarith
    · rfl

/-! ### The framing -/

/-- The framing form of the bend at `(v, t)`: it sends `(a, b)` to `-g' t a - (2 v - 1) b`, the
height of the vector on the straight end `v = 0` and its opposite on the straight end
`v = 1`. -/
noncomputable def bendFraming (x : Total 1 1 0) :
    ((Fin 1 → ℝ) × (Fin 1 → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun u := WithLp.toLp 2 fun _ => -(bendSlope (x.2.1 0) * u.1 0) - (2 * x.1 0 - 1) * u.2 0
  map_add' u w := by
    ext i
    simp
    ring
  map_smul' c u := by
    ext i
    simp
    ring

/-- The framing of the bend at one of its points. -/
noncomputable def bendTriv (x : bendSet) :
    verticalSpace bendSet (x : Total 1 1 0) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun u := bendFraming x u.1
  map_add' u w := (bendFraming x).map_add u.1 w.1
  map_smul' c u := (bendFraming x).map_smul c u.1
  invFun c :=
    ⟨(fun _ => -(c 0 * bendSlope (x.1.2.1 0) /
        (bendSlope (x.1.2.1 0) ^ 2 + 4 * (2 * x.1.1 0 - 1) ^ 2)),
      fun _ => -(c 0 * (4 * (2 * x.1.1 0 - 1)) /
        (bendSlope (x.1.2.1 0) ^ 2 + 4 * (2 * x.1.1 0 - 1) ^ 2))),
      (mem_verticalSpace_bendSet x.2 _).2 (by ring)⟩
  left_inv u := by
    have hu := (mem_verticalSpace_bendSet x.2 u.1).1 u.2
    have hQ := bend_norm_pos x.2
    refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · rw [Fin.fin_one_eq_zero i]
      show -((-(bendSlope (x.1.2.1 0) * u.1.1 0) - (2 * x.1.1 0 - 1) * u.1.2 0) *
        bendSlope (x.1.2.1 0) / _) = u.1.1 0
      rw [← neg_div, div_eq_iff hQ.ne']
      linear_combination (-(2 * x.1.1 0 - 1)) * hu
    · rw [Fin.fin_one_eq_zero i]
      show -((-(bendSlope (x.1.2.1 0) * u.1.1 0) - (2 * x.1.1 0 - 1) * u.1.2 0) *
        (4 * (2 * x.1.1 0 - 1)) / _) = u.1.2 0
      rw [← neg_div, div_eq_iff hQ.ne']
      linear_combination (bendSlope (x.1.2.1 0)) * hu
  right_inv c := by
    have hQ := bend_norm_pos x.2
    ext i
    rw [Fin.fin_one_eq_zero i]
    show -(bendSlope (x.1.2.1 0) * -(c 0 * bendSlope (x.1.2.1 0) / _)) -
      (2 * x.1.1 0 - 1) * -(c 0 * (4 * (2 * x.1.1 0 - 1)) / _) = c 0
    rw [mul_neg, neg_neg, mul_neg, sub_neg_eq_add, ← mul_div_assoc, ← mul_div_assoc, ← add_div,
      div_eq_iff hQ.ne']
    ring

/-- The bend with its framing, as a family of framed bordisms over the extended `0`-simplex. -/
noncomputable def StrSimplex.bend :
    StrSimplex (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
      1 1 1 (fun _ => 1) 0 :=
  StrSimplex.ofContinuous PBordSimplex.bend (fun _ => PUnit.unit) continuous_const
    (fun x => bendTriv x) (by
      have h0 : Continuous fun p : Total 1 1 0 × ((Fin 1 → ℝ) × (Fin 1 → ℝ)) =>
          bendSlope (p.1.2.1 0) := continuous_bendSlope.comp (by unfold Total; fun_prop)
      have h1 : Continuous fun p : Total 1 1 0 × ((Fin 1 → ℝ) × (Fin 1 → ℝ)) =>
          bendFraming p.1 p.2 :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ =>
          (h0.mul (by unfold Total; fun_prop)).neg.sub (by unfold Total; fun_prop))
      exact (Bundle.Trivial.isInducing_toProd PUnit.{1}
        (EuclideanSpace ℝ (Fin 1))).continuous_iff.2
          (continuous_const.prodMk (h1.comp continuous_subtype_val)))

/-- The triples of the graph of the bend. -/
theorem StrSimplex.mem_graphInf_bend
    (z : GraphInf (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
      1 0) :
    z ∈ StrSimplex.bend.graphInf ↔
      ∃ (x : Total 1 1 0) (u : (Fin 1 → ℝ) × (Fin 1 → ℝ)), x ∈ bendSet ∧
        4 * (2 * x.1 0 - 1) * u.1 0 = bendSlope (x.2.1 0) * u.2 0 ∧
          z = ((x.toInf, (extendZero 1 u.1, u.2)), ⟨PUnit.unit, bendFraming x u⟩) := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.1.1, q.1.2, q.2.1, (mem_verticalSpace_bendSet q.2.1 q.1.2).1 q.2.2, rfl⟩
  · rintro ⟨x, u, hx, hu, rfl⟩
    exact ⟨⟨(x, u), hx, (mem_verticalSpace_bendSet hx u).2 hu⟩, rfl⟩

/-! ### The line with the opposite framing -/

/-- The line `v = 1` over the open unit interval of heights. -/
def strandSet : Set (Total 1 1 0) :=
  {x | x.1 0 = 1 ∧ 0 < x.2.1 0 ∧ x.2.1 0 < 1}

/-- The two coordinates whose levels cut out the line in the ambient vector space. -/
noncomputable def strandLinear : Ambient 1 1 0 →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi ![coordV 1 1 0 0, coordS 1 1 0 0]

/-- The values of the two coordinates. -/
theorem strandLinear_apply (e : Ambient 1 1 0) : strandLinear e = ![e.1 0, e.2.2 0] := by
  ext i
  fin_cases i <;> simp [strandLinear]

/-- The two coordinates are onto. -/
theorem surjective_strandLinear : Function.Surjective strandLinear := fun y =>
  ⟨(fun _ => y 0, 0, fun _ => y 1), by
    rw [strandLinear_apply]
    ext i
    fin_cases i <;> simp⟩

/-- Over the open unit interval of heights, the image of the line in the ambient space is a level
set of the two coordinates. -/
theorem image_strandSet_inter :
    Total.toAmbient '' strandSet ∩ {e : Ambient 1 1 0 | 0 < e.2.1 0 ∧ e.2.1 0 < 1} =
      {e | strandLinear e = ![1, 1]} ∩ {e : Ambient 1 1 0 | 0 < e.2.1 0 ∧ e.2.1 0 < 1} := by
  have himage : Total.toAmbient '' strandSet =
      {e | (e.1 0 = 1 ∧ 0 < e.2.1 0 ∧ e.2.1 0 < 1) ∧ ∑ i, e.2.2 i = 1} :=
    image_coords_setOf fun e => e.1 0 = 1 ∧ 0 < e.2.1 0 ∧ e.2.1 0 < 1
  rw [himage]
  ext e
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, strandLinear_apply, funext_iff,
    Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsum : ∑ i, e.2.2 i = e.2.2 0 := Fin.sum_univ_one _
  rw [hsum]
  tauto

/-- The line is bounded in the direction of `v`. -/
theorem isBounded_fst_strandSet : Bornology.IsBounded (Prod.fst '' strandSet) := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin 1 → ℝ)) (r := 1)).subset ?_
  rintro v ⟨x, ⟨h1, -, -⟩, rfl⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Fin.fin_one_eq_zero i, h1, norm_one]

/-- The line is closed in the plane over the open unit interval of heights. -/
theorem mem_strandSet_of_mem_closure {x : Total 1 1 0} (hx : x ∈ closure strandSet)
    (hbox : x.2 ∈ boxFamily (fun _ : Fin 1 => IntSimplex.unitFamily 0 0)) : x ∈ strandSet := by
  have hC : IsClosed {x : Total 1 1 0 | x.1 0 = 1} :=
    isClosed_eq (by unfold Total; fun_prop) continuous_const
  exact ⟨closure_minimal (fun y hy => hy.1) hC hx, hbox 0⟩

/-- The line `v = 1` over the unit interval, a bordism of dimension one with one interval. -/
noncomputable def PBordSimplex.strand : PBordSimplex 1 1 1 (fun _ => 0) 0 where
  I := fun _ => IntSimplex.unitFamily 0 0
  M := strandSet
  subset_box x hx i := by
    rw [Fin.fin_one_eq_zero i]
    exact hx.2
  isBounded := isBounded_fst_strandSet
  isClosed _ hx hbox := mem_strandSet_of_mem_closure hx hbox
  proper _ hK hKc :=
    isCompact_inter_preimage_of_isBounded isBounded_fst_strandSet
      (fun _ hx hbox => mem_strandSet_of_mem_closure hx hbox) hK hKc
  submersion x hx := by
    refine isSubmersiveOnAt_affine strandLinear ![1, 1] surjective_strandLinear
      (by rw [finrank_coords]) isOpen_tiltedDomain hx.2 image_strandSet_inter _ _
      ((Set.ext_iff.1 image_strandSet_inter _).1 ⟨⟨x, hx, rfl⟩, hx.2⟩).1
      (fun e he => (mem_simplexDirection _).2 (by
        rw [strandLinear_apply] at he
        simpa [simplexProj, Fin.sum_univ_one] using congrFun he 1))
      fun w hw => ⟨0, map_zero _, ?_⟩
    rw [eq_zero_of_mem_simplexDirection_zero hw, map_zero]
  cut_submersive i j x hx _ _ := by
    refine isSubmersiveOnAt_affine strandLinear ![1, 1] surjective_strandLinear
      (by rw [finrank_coords]) isOpen_tiltedDomain hx.2 image_strandSet_inter _ _
      ((Set.ext_iff.1 image_strandSet_inter _).1 ⟨⟨x, hx, rfl⟩, hx.2⟩).1
      (fun e he => ⟨trivial, (mem_simplexDirection _).2 (by
        rw [strandLinear_apply] at he
        simpa [cutProj, Fin.sum_univ_one] using congrFun he 1)⟩)
      fun w hw => ⟨(0, fun _ => w.1 ⟨i, le_rfl⟩, 0), ?_, ?_⟩
    · rw [strandLinear_apply]
      ext m
      fin_cases m <;> simp
    · have hw0 : w.2 = 0 := eq_zero_of_mem_simplexDirection_zero hw.2
      refine Prod.ext (funext fun m => ?_) hw0.symm
      exact congrArg w.1 (Subtype.ext (Subsingleton.elim (α := Fin 1) _ _))

/-- A vector is vertical at a point of the line exactly when it has no component along `v`. -/
theorem mem_verticalSpace_strandSet {x : Total 1 1 0} (hx : x ∈ strandSet)
    (u : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : u ∈ verticalSpace strandSet x ↔ u.1 = 0 := by
  have hmem : x.toAmbient ∈ Total.toAmbient '' strandSet := ⟨x, hx, rfl⟩
  have hF := isLocalEquation_affine strandLinear ![1, 1] surjective_strandLinear
    isOpen_tiltedDomain (x := x.toAmbient) hx.2 image_strandSet_inter
  change (u.1, u.2, (0 : Fin 1 → ℝ)) ∈ tangentSpace (Total.toAmbient '' strandSet) x.toAmbient ↔ _
  rw [tangentSpace_eq_ker hF hmem, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    fderiv_clm_sub_const, strandLinear_apply]
  constructor
  · intro h
    exact funext fun i => by rw [Fin.fin_one_eq_zero i]; exact congrFun h 0
  · intro h
    funext i
    fin_cases i
    · exact congrFun h 0
    · rfl

/-- The linear form on the plane that sends a vector to its negated height. -/
noncomputable def strandFraming :
    ((Fin 1 → ℝ) × (Fin 1 → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun u := WithLp.toLp 2 fun _ => -u.2 0
  map_add' u w := by
    ext i
    simp
    ring
  map_smul' c u := by
    ext i
    simp

/-- The opposite framing of the line at one of its points: a tangent vector goes to its negated
height. -/
noncomputable def strandTriv (x : strandSet) :
    verticalSpace strandSet (x : Total 1 1 0) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun u := strandFraming u.1
  map_add' u w := strandFraming.map_add u.1 w.1
  map_smul' c u := strandFraming.map_smul c u.1
  invFun c := ⟨(0, fun _ => -c 0), (mem_verticalSpace_strandSet x.2 _).2 rfl⟩
  left_inv u := by
    have hu := (mem_verticalSpace_strandSet x.2 u.1).1 u.2
    refine Subtype.ext (Prod.ext hu.symm (funext fun i => ?_))
    rw [Fin.fin_one_eq_zero i]
    exact neg_neg (u.1.2 0)
  right_inv c := by
    ext i
    rw [Fin.fin_one_eq_zero i]
    exact neg_neg (c 0)

/-- The line `v = 1` with the opposite framing. -/
noncomputable def StrSimplex.strand :
    StrSimplex (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
      1 1 1 (fun _ => 0) 0 :=
  StrSimplex.ofContinuous PBordSimplex.strand (fun _ => PUnit.unit) continuous_const
    (fun x => strandTriv x) (by
      have h1 : Continuous fun p : Total 1 1 0 × ((Fin 1 → ℝ) × (Fin 1 → ℝ)) =>
          strandFraming p.2 :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => by fun_prop)
      exact (Bundle.Trivial.isInducing_toProd PUnit.{1}
        (EuclideanSpace ℝ (Fin 1))).continuous_iff.2
          (continuous_const.prodMk (h1.comp continuous_subtype_val)))

/-- The triples of the graph of the line with the opposite framing. -/
theorem StrSimplex.mem_graphInf_strand
    (z : GraphInf (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
      1 0) :
    z ∈ StrSimplex.strand.graphInf ↔
      z.1.1.1 = extendZero 1 1 ∧ (0 < z.1.1.2.1 0 ∧ z.1.1.2.1 0 < 1) ∧ z.1.2.1 = 0 ∧
        z.2 = ⟨PUnit.unit, WithLp.toLp 2 fun _ => -z.1.2.2 0⟩ := by
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨congrArg (extendZero 1) (funext fun i => ?_), q.2.1.2, ?_, rfl⟩
    · rw [Fin.fin_one_eq_zero i]
      exact q.2.1.1
    · show extendZero 1 q.1.2.1 = 0
      rw [(mem_verticalSpace_strandSet q.2.1 q.1.2).1 q.2.2]
      exact funext fun i => by simp [extendZero]
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨⟨⟨v, t, s⟩, ⟨a, w⟩⟩, e⟩ := z
    dsimp only at h1 h2 h3 h4
    subst h1 h3 h4
    refine ⟨⟨(((1 : Fin 1 → ℝ), t, s), (0, w)), ⟨rfl, h2⟩,
      (mem_verticalSpace_strandSet ⟨rfl, h2⟩ _).2 rfl⟩, ?_⟩
    refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) rfl
    exact funext fun i => by simp [extendZero]

/-! ### The bend and its two ends -/

/-- The point with the opposite framing: the line `v = 1` over the unit interval, framed by the
negated height, an object. -/
noncomputable def PBordFrGamma.oppositeStrand :
    HigherCat.NUpleSimplicialSpace.Obj ((PBordFrGamma 1 1).obj (1 : ℕ)) :=
  ⟨(fun _ => IntSimplex.unitFamily 0 0, fun _ => StrSimplex.strand.graphInf),
    ⟨1, fun _ => ⟨StrSimplex.strand, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- The pair of the framed point and the point with the opposite framing, an object of the value
at `⟨2⟩`. -/
noncomputable def PBordFrGamma.bendEnds :
    HigherCat.NUpleSimplicialSpace.Obj ((PBordFrGamma 1 1).obj (2 : ℕ)) :=
  ⟨(fun _ => IntSimplex.unitFamily 0 0,
      ![(PBordFrGamma.point 1).1.2 0, PBordFrGamma.oppositeStrand.1.2 0]), by
    obtain ⟨τ, hI, hG⟩ := StrSimplex.exists_graphInf_eq (Nat.zero_le 1)
      (StrSimplex.box (fun _ : Fin 1 => IntSimplex.unitFamily 0 0) PUnit.unit
        (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm :
          StrSimplex (EuclideanSpace ℝ (Fin 1))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 0 1 1 (fun _ => 0) 0)
    exact ⟨1, Fin.forall_fin_two.2 ⟨⟨τ, hI, hG⟩, StrSimplex.strand, rfl, rfl⟩⟩, by
    have hd : Disjoint
        (GraphInf.support _ _ ((PBordFrGamma.point 1).1.2 0))
        (GraphInf.support _ _ (PBordFrGamma.oppositeStrand.1.2 0)) := by
      rw [Set.disjoint_left]
      rintro y ⟨z, hz, rfl⟩ ⟨z', hz', h⟩
      have h0 := ((PBordFrGamma.mem_point_graph 1 z).1 hz).1
      have h1 := ((StrSimplex.mem_graphInf_strand z').1 hz').1
      have h2 : z'.1.1.1 0 = z.1.1.1 0 := congrArg (fun y => y.1 0) h
      simp [h0, h1, extendZero] at h2
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hd
    · exact hd.symm
    · exact absurd rfl hij⟩

/-- The bend, a cell of multi-index `(1)`. -/
noncomputable def PBordFrGamma.bend :
    (((PBordFrGamma 1 1).obj (1 : ℕ)).obj (op fun _ : Fin 1 => SimplexCategory.mk 1)) _⦋0⦌ :=
  ⟨(fun _ => bendIntervals, fun _ => StrSimplex.bend.graphInf),
    ⟨1, fun _ => ⟨StrSimplex.bend, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- The vertex `j` of the segment, as a map of multi-indices. -/
def bendVertex (j : Fin 2) :
    (op fun _ : Fin 1 => SimplexCategory.mk 1) ⟶
      (op (HigherCat.zeroIndex 1) : (Fin 1 → SimplexCategory)ᵒᵖ) :=
  Quiver.Hom.op fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ j

/-- The source of the bend is empty. -/
theorem PBordFrGamma.bend_reindex_zero :
    (((PBordFrGamma 1 1).obj (1 : ℕ)).map (bendVertex 0)).app (op ⦋0⦌) PBordFrGamma.bend =
      StableStrTuple.empty (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1
        (fun _ => IntSimplex.const 0 0 (-1) (-1 / 2) (by norm_num)) := by
  refine Subtype.ext (Prod.ext (funext fun _ => IntSimplex.ext ?_ ?_) (funext fun _ => ?_))
  · exact funext fun _ => funext fun _ => rfl
  · exact funext fun _ => funext fun _ => rfl
  · refine Set.eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨hz, hbox⟩ := hz
    obtain ⟨x, u, hx, -, rfl⟩ := (StrSimplex.mem_graphInf_bend z).1 hz
    have h : x.2.1 0 < -1 / 2 := (hbox 0).2
    have := bendProfile_neg h.le
    nlinarith [hx.1, sq_nonneg (2 * x.1 0 - 1)]

/-- The target of the bend is the union of the framed point and the point with the opposite
framing. -/
theorem PBordFrGamma.bend_reindex_one :
    (((PBordFrGamma 1 1).obj (1 : ℕ)).map (bendVertex 1)).app (op ⦋0⦌) PBordFrGamma.bend =
      (((PBordFrGamma 1 1).map HigherCat.SegalGamma.fold).app (op (HigherCat.zeroIndex 1))).app
        (op ⦋0⦌) PBordFrGamma.bendEnds := by
  refine Subtype.ext (Prod.ext (funext fun _ => IntSimplex.ext ?_ ?_) (funext fun j => ?_))
  · exact funext fun _ => funext fun _ => rfl
  · exact funext fun _ => funext fun _ => rfl
  · ext z
    obtain rfl : j = 0 := Subsingleton.elim _ _
    show z ∈ StrSimplex.bend.graphInf ∩ _ ↔
      z ∈ ⋃ β : Fin 2, ⋃ (_ : _), (![(PBordFrGamma.point 1).1.2 0,
        PBordFrGamma.oppositeStrand.1.2 0] β)
    simp only [Set.mem_iUnion, exists_prop, Set.mem_inter_iff]
    constructor
    · rintro ⟨hz, hbox⟩
      obtain ⟨x, u, hx, hu, rfl⟩ := (StrSimplex.mem_graphInf_bend z).1 hz
      have h0 : 0 < x.2.1 0 := (hbox 0).1
      have hg := hx.1
      rw [bendProfile_of_nonneg h0.le] at hg
      rw [bendSlope_of_nonneg h0.le] at hu
      have hv : x.1 0 = 0 ∨ x.1 0 = 1 := by
        have : x.1 0 * (x.1 0 - 1) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact Or.inl h
        · exact Or.inr (by linarith)
      have hu0 : u.1 = 0 := funext fun i => by
        rw [Fin.fin_one_eq_zero i]
        rcases hv with h | h <;> rw [h] at hu <;>
          (show u.1 0 = 0; linarith)
      have hw : bendFraming x u = WithLp.toLp 2 fun _ => -(2 * x.1 0 - 1) * u.2 0 := by
        refine congrArg (WithLp.toLp 2) (funext fun _ => ?_)
        rw [bendSlope_of_nonneg h0.le]
        ring
      rcases hv with h | h
      · refine ⟨0, rfl, (PBordFrGamma.mem_point_graph 1 _).2 ⟨?_, ?_, ?_, ?_⟩⟩
        · have hx1 : x.1 = 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]; exact h
          exact funext fun i => by simp [Total.toInf, extendZero, hx1]
        · intro i
          rw [Fin.fin_one_eq_zero i]
          exact ⟨h0, hx.2.2⟩
        · exact funext fun i => by simp [extendZero, hu0]
        · rw [hw]
          refine congrArg (TotalSpace.mk PUnit.unit)
            (congrArg (WithLp.toLp 2) (funext fun i => ?_))
          rw [h, Fin.fin_one_eq_zero i]
          ring
      · refine ⟨1, rfl, (StrSimplex.mem_graphInf_strand _).2 ⟨?_, ⟨h0, hx.2.2⟩, ?_, ?_⟩⟩
        · exact congrArg (extendZero 1) (funext fun i => by rw [Fin.fin_one_eq_zero i]; exact h)
        · exact funext fun i => by simp [extendZero, hu0]
        · rw [hw]
          refine congrArg (TotalSpace.mk PUnit.unit)
            (congrArg (WithLp.toLp 2) (funext fun i => ?_))
          rw [h]
          ring
    · rintro ⟨β, -, hz⟩
      fin_cases β
      · obtain ⟨h1, h2, h3, h4⟩ := (PBordFrGamma.mem_point_graph 1 z).1 hz
        refine ⟨(StrSimplex.mem_graphInf_bend z).2
          ⟨(0, z.1.1.2), (0, z.1.2.2), ⟨?_, ?_, (h2 0).2⟩, ?_, ?_⟩, fun i => ?_⟩
        · show (2 * (0 : ℝ) - 1) ^ 2 = _
          rw [bendProfile_of_nonneg (h2 0).1.le]
          norm_num
        · linarith [(h2 0).1]
        · show 4 * (2 * (0 : ℝ) - 1) * (0 : ℝ) = bendSlope (z.1.1.2.1 0) * _
          rw [bendSlope_of_nonneg (h2 0).1.le]
          ring
        · refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) (h4.trans ?_)
          · rw [h1]
            exact funext fun i => by simp [Total.toInf, extendZero]
          · rw [h3]
            exact funext fun i => by simp [extendZero]
          · refine congrArg (TotalSpace.mk PUnit.unit)
              (congrArg (WithLp.toLp 2) (funext fun i => ?_))
            rw [Fin.fin_one_eq_zero i]
            show z.1.2.2 0 = -(bendSlope _ * (0 : ℝ)) - (2 * (0 : ℝ) - 1) * z.1.2.2 0
            ring
        · rw [Fin.fin_one_eq_zero i]
          exact h2 0
      · obtain ⟨h1, h2, h3, h4⟩ := (StrSimplex.mem_graphInf_strand z).1 hz
        refine ⟨(StrSimplex.mem_graphInf_bend z).2
          ⟨(1, z.1.1.2), (0, z.1.2.2), ⟨?_, ?_, h2.2⟩, ?_, ?_⟩, fun i => ?_⟩
        · show (2 * (1 : ℝ) - 1) ^ 2 = _
          rw [bendProfile_of_nonneg h2.1.le]
          norm_num
        · linarith [h2.1]
        · show 4 * (2 * (1 : ℝ) - 1) * (0 : ℝ) = bendSlope (z.1.1.2.1 0) * _
          rw [bendSlope_of_nonneg h2.1.le]
          ring
        · refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) (h4.trans ?_)
          · exact h1
          · rw [h3]
            exact funext fun i => by simp [extendZero]
          · refine congrArg (TotalSpace.mk PUnit.unit)
              (congrArg (WithLp.toLp 2) (funext fun i => ?_))
            show -z.1.2.2 0 = -(bendSlope _ * (0 : ℝ)) - (2 * (1 : ℝ) - 1) * z.1.2.2 0
            ring
        · rw [Fin.fin_one_eq_zero i]
          exact h2

/-! ### The path from the reversed point to the line with the opposite framing -/

/-- The line over the open unit interval moving from `v = 0` at the vertex `0` of the extended
`1`-simplex to `v = 1` at the vertex `1`. -/
def slideSet : Set (Total 1 1 1) :=
  {x | x.1 0 = Real.smoothTransition (x.2.2.1 1) ∧ 0 < x.2.1 0 ∧ x.2.1 0 < 1}

/-- The equations of the moving line. -/
noncomputable def slideEquation (e : Ambient 1 1 1) : Fin 2 → ℝ :=
  ![e.1 0 - Real.smoothTransition (e.2.2 1), e.2.2 0 + e.2.2 1 - 1]

/-- The equations of the moving line are smooth. -/
theorem contDiff_slideEquation : ContDiff ℝ ∞ slideEquation := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact ContDiff.sub (f := fun e : Ambient 1 1 1 => e.1 0) (by fun_prop)
      (Real.smoothTransition.contDiff.comp (by fun_prop))
  · show ContDiff ℝ ∞ fun e : Ambient 1 1 1 => e.2.2 0 + e.2.2 1 - 1
    fun_prop

/-- The derivative of the equations of the moving line. -/
theorem fderiv_slideEquation (x e : Ambient 1 1 1) :
    fderiv ℝ slideEquation x e =
      ![e.1 0 - deriv Real.smoothTransition (x.2.2 1) * e.2.2 1, e.2.2 0 + e.2.2 1] := by
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    (contDiff_slideEquation.differentiable (by simp) x) fun i => ?_
  have hv : HasDerivAt (fun s : ℝ => x.1 0 + s * e.1 0) (e.1 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e.1 0)).const_add (x.1 0)
  have hs : ∀ j, HasDerivAt (fun s : ℝ => x.2.2 j + s * e.2.2 j) (e.2.2 j) 0 := fun j => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e.2.2 j)).const_add (x.2.2 j)
  fin_cases i
  · have hg : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (x.2.2 1))
        (x.2.2 1 + 0 * e.2.2 1) := by
      rw [zero_mul, add_zero]
      exact (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞)).differentiable (by simp) _).hasDerivAt
    have h : HasDerivAt
        (fun s : ℝ => x.1 0 + s * e.1 0 - Real.smoothTransition (x.2.2 1 + s * e.2.2 1))
        (e.1 0 - deriv Real.smoothTransition (x.2.2 1) * e.2.2 1) 0 :=
      hv.sub (hg.comp (h₂ := Real.smoothTransition) (0 : ℝ) (hs 1))
    simpa [slideEquation] using h
  · have h : HasDerivAt (fun s : ℝ => x.2.2 0 + s * e.2.2 0 + (x.2.2 1 + s * e.2.2 1) - 1)
        (e.2.2 0 + e.2.2 1) 0 := ((hs 0).add (hs 1)).sub_const 1
    simpa [slideEquation] using h

/-- The equations of the moving line are a local equation at each of its points. -/
theorem isLocalEquation_slide {x : Total 1 1 1} (hx : x ∈ slideSet) :
    IsLocalEquation (Total.toAmbient '' slideSet) x.toAmbient slideEquation := by
  refine ⟨contDiff_slideEquation, ?_,
    {e : Ambient 1 1 1 | 0 < e.2.1 0 ∧ e.2.1 0 < 1}, ?_, hx.2, ?_⟩
  · intro y
    refine ⟨(fun _ => y 0, 0, ![y 1, 0]), ?_⟩
    rw [fderiv_slideEquation]
    funext i
    fin_cases i <;> simp
  · exact (isOpen_lt (by fun_prop) (by fun_prop)).and (isOpen_lt (by fun_prop) (by fun_prop))
  · ext e
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, h2⟩
      refine ⟨?_, h2⟩
      have hsum := y.2.2.2
      rw [Fin.sum_univ_two] at hsum
      funext i
      fin_cases i
      · show y.1 0 - Real.smoothTransition (y.2.2.1 1) = 0
        rw [hy.1, sub_self]
      · show y.2.2.1 0 + y.2.2.1 1 - 1 = 0
        linarith
    · rintro ⟨h, h2⟩
      have h0 : e.1 0 - Real.smoothTransition (e.2.2 1) = 0 := congrFun h 0
      have h1 : e.2.2 0 + e.2.2 1 - 1 = 0 := congrFun h 1
      exact ⟨⟨(e.1, e.2.1, ⟨e.2.2, by rw [Fin.sum_univ_two]; linarith⟩),
        ⟨by show e.1 0 = _; linarith, h2⟩, rfl⟩, h2⟩

/-- The moving line is bounded in the direction of `v`. -/
theorem isBounded_fst_slideSet : Bornology.IsBounded (Prod.fst '' slideSet) := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin 1 → ℝ)) (r := 1)).subset ?_
  rintro v ⟨x, ⟨h1, -, -⟩, rfl⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Fin.fin_one_eq_zero i, h1, Real.norm_eq_abs,
    abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

/-- The moving line is closed over the open unit interval of heights. -/
theorem mem_slideSet_of_mem_closure {x : Total 1 1 1} (hx : x ∈ closure slideSet)
    (hbox : x.2 ∈ boxFamily (fun _ : Fin 1 => IntSimplex.unitFamily 0 1)) : x ∈ slideSet := by
  have hC : IsClosed {x : Total 1 1 1 | x.1 0 = Real.smoothTransition (x.2.2.1 1)} :=
    isClosed_eq (by unfold Total; fun_prop)
      (Real.smoothTransition.continuous.comp ((continuous_apply 1).comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))
  exact ⟨closure_minimal (fun y hy => hy.1) hC hx, hbox 0⟩

/-- The moving line, a family of bordisms over the extended `1`-simplex. -/
noncomputable def PBordSimplex.slide : PBordSimplex 1 1 1 (fun _ => 0) 1 where
  I := fun _ => IntSimplex.unitFamily 0 1
  M := slideSet
  subset_box x hx i := by
    rw [Fin.fin_one_eq_zero i]
    exact hx.2
  isBounded := isBounded_fst_slideSet
  isClosed _ hx hbox := mem_slideSet_of_mem_closure hx hbox
  proper _ hK hKc :=
    isCompact_inter_preimage_of_isBounded isBounded_fst_slideSet
      (fun _ hx hbox => mem_slideSet_of_mem_closure hx hbox) hK hKc
  submersion x hx := by
    refine ⟨⟨x, hx, rfl⟩, 2, slideEquation, ?_, isLocalEquation_slide hx,
      fun e he => (isLocalEquation_slide hx).simplexProj_mem hx he, fun w hw =>
      ⟨(fun _ => deriv Real.smoothTransition (x.2.2.1 1) * w 1, 0, w), ?_, rfl⟩⟩
    · rw [finrank_ambient]
    · rw [mem_simplexDirection, Fin.sum_univ_two] at hw
      rw [fderiv_slideEquation]
      funext i
      fin_cases i
      · exact sub_self _
      · exact hw
  cut_submersive i j x hx _ _ := by
    refine ⟨⟨x, hx, rfl⟩, 2, slideEquation, ?_, isLocalEquation_slide hx,
      fun e he => (isLocalEquation_slide hx).cutProj_mem hx i he, fun w hw =>
      ⟨(fun _ => deriv Real.smoothTransition (x.2.2.1 1) * w.2 1, fun _ => w.1 ⟨i, le_rfl⟩, w.2),
        ?_, ?_⟩⟩
    · rw [finrank_ambient]
    · have hw2 := hw.2
      rw [SetLike.mem_coe, mem_simplexDirection, Fin.sum_univ_two] at hw2
      rw [fderiv_slideEquation]
      funext m
      fin_cases m
      · exact sub_self _
      · exact hw2
    · exact Prod.ext (funext fun m =>
        congrArg w.1 (Subtype.ext (Subsingleton.elim (α := Fin 1) _ _))) rfl

/-- A vector is vertical at a point of the moving line exactly when it has no component along
`v`. -/
theorem mem_verticalSpace_slideSet {x : Total 1 1 1} (hx : x ∈ slideSet)
    (u : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : u ∈ verticalSpace slideSet x ↔ u.1 = 0 := by
  have hmem : x.toAmbient ∈ Total.toAmbient '' slideSet := ⟨x, hx, rfl⟩
  change (u.1, u.2, (0 : Fin 2 → ℝ)) ∈ tangentSpace (Total.toAmbient '' slideSet) x.toAmbient ↔ _
  rw [tangentSpace_eq_ker (isLocalEquation_slide hx) hmem, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, fderiv_slideEquation]
  constructor
  · intro h
    have h0 : u.1 0 - deriv Real.smoothTransition (x.2.2.1 1) * (0 : ℝ) = 0 := congrFun h 0
    funext i
    rw [Fin.fin_one_eq_zero i]
    show u.1 0 = 0
    linarith
  · intro h
    funext i
    fin_cases i
    · show u.1 0 - deriv Real.smoothTransition (x.2.2.1 1) * (0 : ℝ) = 0
      rw [h]
      simp
    · exact add_zero 0

/-- The opposite framing of the moving line at one of its points. -/
noncomputable def slideTriv (x : slideSet) :
    verticalSpace slideSet (x : Total 1 1 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun u := strandFraming u.1
  map_add' u w := strandFraming.map_add u.1 w.1
  map_smul' c u := strandFraming.map_smul c u.1
  invFun c := ⟨(0, fun _ => -c 0), (mem_verticalSpace_slideSet x.2 _).2 rfl⟩
  left_inv u := by
    have hu := (mem_verticalSpace_slideSet x.2 u.1).1 u.2
    refine Subtype.ext (Prod.ext hu.symm (funext fun i => ?_))
    rw [Fin.fin_one_eq_zero i]
    exact neg_neg (u.1.2 0)
  right_inv c := by
    ext i
    rw [Fin.fin_one_eq_zero i]
    exact neg_neg (c 0)

/-- The moving line with the opposite framing. -/
noncomputable def StrSimplex.slide :
    StrSimplex (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
      1 1 1 (fun _ => 0) 1 :=
  StrSimplex.ofContinuous PBordSimplex.slide (fun _ => PUnit.unit) continuous_const
    (fun x => slideTriv x) (by
      have h1 : Continuous fun p : Total 1 1 1 × ((Fin 1 → ℝ) × (Fin 1 → ℝ)) =>
          strandFraming p.2 :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => by fun_prop)
      exact (Bundle.Trivial.isInducing_toProd PUnit.{1}
        (EuclideanSpace ℝ (Fin 1))).continuous_iff.2
          (continuous_const.prodMk (h1.comp continuous_subtype_val)))

/-- The triples of the graph of the moving line. -/
theorem StrSimplex.mem_graphInf_slide
    (z : GraphInf (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
      1 1) :
    z ∈ StrSimplex.slide.graphInf ↔
      z.1.1.1 = extendZero 1 (fun _ => Real.smoothTransition (z.1.1.2.2.1 1)) ∧
        (0 < z.1.1.2.1 0 ∧ z.1.1.2.1 0 < 1) ∧ z.1.2.1 = 0 ∧
        z.2 = ⟨PUnit.unit, WithLp.toLp 2 fun _ => -z.1.2.2 0⟩ := by
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨congrArg (extendZero 1) (funext fun i => ?_), q.2.1.2, ?_, rfl⟩
    · rw [Fin.fin_one_eq_zero i]
      exact q.2.1.1
    · show extendZero 1 q.1.2.1 = 0
      rw [(mem_verticalSpace_slideSet q.2.1 q.1.2).1 q.2.2]
      exact funext fun i => by simp [extendZero]
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨⟨⟨v, t, s⟩, ⟨a, w⟩⟩, e⟩ := z
    dsimp only at h1 h2 h3 h4
    subst h1 h3 h4
    refine ⟨⟨(((fun _ => Real.smoothTransition (s.1 1) : Fin 1 → ℝ), t, s), (0, w)), ⟨rfl, h2⟩,
      (mem_verticalSpace_slideSet ⟨rfl, h2⟩ _).2 rfl⟩, ?_⟩
    refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) rfl
    exact funext fun i => by simp [extendZero]

/-- The moving line, an edge of the space of objects. -/
noncomputable def PBordFrGamma.slide :
    (((PBordFrGamma 1 1).obj (1 : ℕ)).obj (op (HigherCat.zeroIndex 1))) _⦋1⦌ :=
  ⟨(fun _ => IntSimplex.unitFamily 0 1, fun _ => StrSimplex.slide.graphInf),
    ⟨1, fun _ => ⟨StrSimplex.slide, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- A triple lies in the face of the edge over the vertex `j` exactly when the moving line has it
there. -/
theorem mem_slide_face (f : Fin 1 → Fin 2) (j : Fin 2) (hf : f 0 = j)
    (z : GraphInf (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
      1 0) :
    GraphInf.map f z ∈ StrSimplex.slide.graphInf ↔
      z.1.1.1 = extendZero 1 (fun _ => if j = 1 then 1 else 0) ∧
        (0 < z.1.1.2.1 0 ∧ z.1.1.2.1 0 < 1) ∧ z.1.2.1 = 0 ∧
        z.2 = ⟨PUnit.unit, WithLp.toLp 2 fun _ => -z.1.2.2 0⟩ := by
  have hv : Real.smoothTransition ((ExtSimplex.map f z.1.1.2.2).1 1) = if j = 1 then 1 else 0 := by
    rw [ExtSimplex.eq_vertex_zero z.1.1.2.2, ExtSimplex.map_vertex, hf]
    fin_cases j <;> simp [ExtSimplex.vertex]
  rw [StrSimplex.mem_graphInf_slide, ← hv]
  rfl

/-- At the vertex `0` the moving line is the point with the reversed framing. -/
theorem PBordFrGamma.slide_δ_one :
    (((PBordFrGamma 1 1).obj (1 : ℕ)).obj (op (HigherCat.zeroIndex 1))).δ 1
        PBordFrGamma.slide =
      StableStrTuple.rotate (ContinuousMap.const (ExtSimplex 0) (-1)) (PBordFrGamma.point 1) := by
  refine Subtype.ext (Prod.ext rfl (funext fun j => ?_))
  obtain rfl : j = 0 := Subsingleton.elim _ _
  ext z
  refine (mem_slide_face _ 0 rfl z).trans (Iff.trans ?_
    (PBordFrGamma.mem_rotate_point_graph 1 (-1) z).symm)
  have he : ∀ w : Fin 1 → ℝ, (fun _ : Fin 1 => -w 0) =
      ((-1 : Matrix.orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ).mulVec w := by
    intro w
    funext i
    rw [Fin.fin_one_eq_zero i, Unitary.coe_neg, OneMemClass.coe_one, Matrix.neg_mulVec,
      Matrix.one_mulVec, Pi.neg_apply]
  have h0 : extendZero 1 (fun _ => if (0 : Fin 2) = 1 then (1 : ℝ) else 0) = 0 :=
    funext fun i => by simp [extendZero]
  rw [h0, he]
  simp only [Fin.forall_fin_one]

/-- At the vertex `1` the moving line is the line with the opposite framing. -/
theorem PBordFrGamma.slide_δ_zero :
    (((PBordFrGamma 1 1).obj (1 : ℕ)).obj (op (HigherCat.zeroIndex 1))).δ 0
        PBordFrGamma.slide = PBordFrGamma.oppositeStrand := by
  refine Subtype.ext (Prod.ext rfl (funext fun j => ?_))
  obtain rfl : j = 0 := Subsingleton.elim _ _
  ext z
  exact (mem_slide_face _ 1 rfl z).trans (StrSimplex.mem_graphInf_strand z).symm

end HigherBord
