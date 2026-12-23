/-
Long knots and their closures in the 3-sphere.
-/
import Canon.Lemmas.Checks.Knot.Proofs.LongKnotClosure
import Canon.Lemmas.Knot.SphereRotation
import Canon.Lemmas.Knot.StereographicEquivalence
import Canon.Lemmas.Knot.SphereStraighten
import Canon.Lemmas.Links3.Proofs.Knot.LongKnotClosure

/-!
# Long knots and their closures in the 3-sphere

The closure of a long knot passes through the pole of the 3-sphere along a great circle.  Every knot
that does so near the pole is the closure of a long knot, and closing a long knot loses nothing: two
long knots are isotopic exactly when their closures are.

## Main results

* `Checks.LongKnots.exists_closure_eq`: knots that are closures.
* `Checks.LongKnots.isotopic_iff_closure`: isotopy of long knots and of their closures.
-/

open Function Knot Metric Real Set
open scoped ContDiff Manifold

noncomputable section

namespace Checks.LongKnots

open Published3

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev S3 := sphere (0 : E4) 1

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- A knot of the 3-sphere that runs along the great circle `(sin θ, 0, 0, -cos θ)` near the pole
is the closure of a long knot. -/
theorem exists_closure_eq {K : Link (𝓡 3) S3 1} {c : ℝ} (hc : -1 < c)
    (h : ∀ θ, cos θ < c → (K 0 θ : E4) = !₂[sin θ, 0, 0, -cos θ]) :
    ∃ J : Knot.LongKnot, LongKnot.closure J = K := by
  have hπ : K 0 π = spherePole :=
    (eq_spherePole_iff _).2 (by rw [h π (by simpa using hc)]; simp)
  have hpole (θ : ℝ) (hθ : K 0 θ = spherePole) : cos (θ / 2) = 0 := by
    obtain ⟨k, hk⟩ := (K.injective (hθ.trans hπ.symm)).2
    rw [show θ / 2 = π / 2 + k * π by linarith, cos_add_int_mul_pi, cos_pi_div_two, mul_zero]
  set k : ℝ → E4 := fun s => K 0 (2 * arctan s) with hk
  have hks : ContDiff ℝ ∞ k := (K.contDiff_coe_sphere 0).comp (contDiff_const.mul contDiff_arctan)
  have hne (s : ℝ) : K 0 (2 * arctan s) ≠ spherePole := fun h' => by
    have := hpole _ h'
    rw [mul_div_cancel_left₀ _ two_ne_zero] at this
    exact (cos_arctan_pos s).ne' this
  set J : ℝ → E3 := fun s => stereoProj (k s) with hJ
  have hJk (s : ℝ) : stereoInv (J s) = K 0 (2 * arctan s) :=
    stereoInv_stereoProj_of_ne_spherePole (hne s)
  have hJs : ContDiff ℝ ∞ J := contDiffOn_stereoProj.comp_contDiff hks fun s =>
    apply_three_ne_one_of_ne_spherePole (hne s)
  have hJd (s : ℝ) : deriv J s ≠ 0 := fun h0 => by
    have h1 : HasDerivAt J 0 s := h0 ▸ (hJs.differentiable (by simp) s).hasDerivAt
    have h2 := ((contDiff_coe_stereoInv.differentiable (by simp) (J s)).hasFDerivAt).comp_hasDerivAt
      s h1
    have h3 : ((fun x : E3 => (stereoInv x : E4)) ∘ J) = k :=
      funext fun s => congrArg Subtype.val (hJk s)
    have h4 : HasDerivAt k _ s := HasDerivAt.scomp (g₁ := fun t => (K 0 t : E4)) s
      ((K.contDiff_coe_sphere 0).differentiable (by simp) _).hasDerivAt
      ((hasDerivAt_arctan s).const_mul 2)
    rw [h3, map_zero] at h2
    exact smul_ne_zero (by positivity) (Manifold.deriv_coe_ne_zero_of_mfderiv_sphere_ne_zero
      ((K.contMDiff 0).mdifferentiableAt (by simp)) (K.mfderiv_ne_zero 0 _)) (h4.unique h2)
  have hJi : Injective J := fun s t hst => by
    obtain ⟨n, hn⟩ := (K.injective ((hJk s).symm.trans ((congrArg stereoInv hst).trans (hJk t)))).2
    have h1 := arctan_lt_pi_div_two s
    have h2 := neg_pi_div_two_lt_arctan s
    have h3 := arctan_lt_pi_div_two t
    have h4 := neg_pi_div_two_lt_arctan t
    have h5 : (n : ℝ) < 1 := by nlinarith [pi_pos]
    have h6 : (-1 : ℝ) < n := by nlinarith [pi_pos]
    have h7 : n = 0 := by
      have : n < 1 := by exact_mod_cast h5
      have : -1 < n := by exact_mod_cast h6
      omega
    rw [h7, Int.cast_zero, zero_mul] at hn
    exact arctan_injective (by linarith)
  have hJl : ∃ R : ℝ, ∀ t, R ≤ |t| → J t = Knot.LongKnot.line t := by
    refine ⟨2 / (1 + c) + 1, fun t ht => ?_⟩
    have hc' : 0 < 1 + c := by linarith
    have h1 : 1 ≤ |t| := le_trans (by linarith [div_pos two_pos hc']) ht
    have h2 : 2 / (1 + c) + 1 ≤ t ^ 2 := by nlinarith [sq_abs t]
    have h3 : cos (2 * arctan t) < c := by
      rw [cos_two_mul, cos_sq_arctan, sub_lt_iff_lt_add, mul_one_div, div_lt_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left h2 hc'.le
      rw [mul_add, mul_div_cancel₀ _ hc'.ne'] at this
      linarith
    have h4 := LongKnot.stereoInv_line_tan (θ := 2 * arctan t)
    rw [mul_div_cancel_left₀ _ two_ne_zero, tan_arctan] at h4
    exact stereoInv_injective ((hJk t).trans (Subtype.ext ((h _ h3).trans
      (h4 (cos_arctan_pos t).ne').symm)))
  let L : Knot.LongKnot := ⟨J, hJs, hJd, hJi, hJl⟩
  refine ⟨L, Link.ext fun i θ => Subtype.ext ?_⟩
  rw [Subsingleton.elim i 0]
  change LongKnot.closedCurve L θ = (K 0 θ : E4)
  have hp : Periodic (fun θ => (LongKnot.closedCurve L θ, K 0 θ)) (2 * π) := fun θ =>
    Prod.ext (LongKnot.periodic_closedCurve L θ) (K.periodic 0 θ)
  obtain ⟨θ', hθ', e⟩ := hp.exists_mem_Ioc two_pi_pos θ (-π)
  rw [Prod.mk.injEq] at e
  rw [e.1, e.2, LongKnot.closedCurve]
  rw [show -π + 2 * π = π by ring] at hθ'
  rcases hθ'.2.eq_or_lt with rfl | hlt
  · rw [if_pos cos_pi_div_two, hπ]
    ext i
    fin_cases i <;> simp [spherePole]
  · have h1 : 0 < cos (θ' / 2) := cos_pos_of_mem_Ioo ⟨by linarith [hθ'.1], by linarith⟩
    rw [if_neg h1.ne']
    refine (congrArg Subtype.val (hJk _)).trans ?_
    rw [arctan_tan (by linarith [hθ'.1]) (by linarith), mul_div_cancel₀ _ two_ne_zero]

/-- Isotopic long knots have isotopic closures. -/
theorem closure_isotopicB {J J' : Knot.LongKnot} (h : J.Isotopic J') :
    (LongKnot.closure J).IsotopicB (LongKnot.closure J') := by
  obtain ⟨F, hF, ⟨R, hR⟩, rfl, rfl⟩ := h
  exact ⟨fun u => LongKnot.closure (F u), fun _ => Manifold.contMDiff_sphere_prod_of_contDiff
    (LongKnot.contDiff_closedCurve_family hF hR) fun _ => LongKnot.closedCurve_mem_sphere _ _,
    rfl, rfl⟩

/-- Every long knot is isotopic to one whose closure misses the pole after an inversion. -/
private theorem exists_inverted (J : Knot.LongKnot) :
    ∃ (J₁ : Knot.LongKnot) (M : Link (𝓡 3) E3 1), J.Isotopic J₁ ∧
      (∀ s, M.toPeriodOneKnot.curve (Canon.Tie.turn s) = Canon.Tie.inversion (J₁ s)) ∧
      M.toSphere.IsotopicB (LongKnot.closure J) := by
  obtain ⟨R, hJ⟩ := exists_isLongKnot J
  obtain ⟨ℓ, e, h0⟩ := hJ.exists_avoiding
  obtain ⟨R', -, hR'⟩ := e.exists_isLongKnot
  have e' : J.Isotopic (ofIsLongKnot hR') := (isotopic_iff _ _).2 e
  obtain ⟨M, hM, hc⟩ := Links.LongKnotClosure.exists_link_isotopicB_closure (ofIsLongKnot hR') h0
  refine ⟨_, M, e', fun s => ?_, hc.trans (closure_isotopicB e').symm⟩
  have h1 := Canon.Tie.isTurn_turn.mem_Ioo s
  rw [Link.toPeriodOneKnot_curve, hM, Canon.Tie.closureFun, Int.fract_eq_self.2 ⟨h1.1.le, h1.2⟩,
    if_neg h1.1.ne', MonotoneInterpolation.invFun_apply Canon.Tie.isTurn_turn.deriv_pos]

/-- **Closing a long knot loses nothing.**  Two long knots are isotopic exactly when their closures
in the 3-sphere are. -/
theorem isotopic_iff_closure {J J' : Knot.LongKnot} :
    J.Isotopic J' ↔ (LongKnot.closure J).IsotopicB (LongKnot.closure J') := by
  refine ⟨closure_isotopicB, fun h => ?_⟩
  obtain ⟨J₁, M, h1, hM, e⟩ := exists_inverted J
  obtain ⟨J₁', M', h1', hM', e'⟩ := exists_inverted J'
  have h2 : J₁.Isotopic J₁' := (isotopic_iff_isIsotopic hM hM').2 <|
    Link.type_toPeriodOneKnot_eq_iff.2 <|
      Link.isotopic_of_isotopic_toSphere ((e.trans h).trans e'.symm)
  rw [isotopic_iff] at h1 h2 h1' ⊢
  exact (h1.trans h2).trans h1'.symm

/-- The points of the closure of a long knot other than the pole are those of the long knot. -/
theorem stereoInv_mem_range_closure_iff (J : Knot.LongKnot) (x : E3) :
    stereoInv x ∈ range (LongKnot.closure J 0) ↔ x ∈ range J := by
  constructor
  · rintro ⟨θ, hθ⟩
    have h : LongKnot.closedCurve J θ = stereoInv x := congrArg Subtype.val hθ
    rw [LongKnot.closedCurve] at h
    split_ifs at h with h0
    · exact absurd (by rw [← h]; simp) (stereoInv_apply_three_ne_one x)
    · exact ⟨_, stereoInv_injective (Subtype.ext h)⟩
  · rintro ⟨s, rfl⟩
    refine ⟨2 * arctan s, Subtype.ext ?_⟩
    change LongKnot.closedCurve J (2 * arctan s) = _
    rw [LongKnot.closedCurve, mul_div_cancel_left₀ _ two_ne_zero, if_neg (cos_arctan_pos s).ne',
      tan_arctan]

end Checks.LongKnots
