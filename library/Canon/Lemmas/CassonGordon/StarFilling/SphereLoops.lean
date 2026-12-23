/-
The loops round the three centres on the sphere.
-/
import Canon.Lemmas.CassonGordon.StarFilling.Loops
import Canon.Lemmas.Knot.PretzelCover.Stereographic
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# The loops round the three centres on the sphere

The sphere without the centres of the three discs of a pretzel cover is the union of an upper and
a lower half, both contractible, which meet in three arcs of the equator.  So a closed cochain has
values of sum zero on the three positive circles round the centres.

## Main results

* `CassonGordon.sum_loopValue_discLoop_eq_zero`: the sum of the three values.
* `CassonGordon.joined_discLoop`: the three circles lie in one path component.
-/

open Set Metric Real AlgebraicTopology Knot.PretzelCover
open scoped ComplexConjugate

noncomputable section

namespace CassonGordon

/-- The sphere without the three centres. -/
abbrev TripleSphere (σ : ℝ) : Type := {q : ℂ × ℝ // q ∈ sphereTwo ∧ ∀ i, q ≠ disc σ i 0}

/-- The closed disc without the three directions. -/
def halfDomain : Set ℂ := {z | ‖z‖ ≤ 1 ∧ ∀ i, z ≠ (bandDirection i : ℂ)}

/-- It is convex. -/
theorem convex_halfDomain : Convex ℝ halfDomain := fun x hx y hy a b ha hb hab => by
  refine ⟨mem_closedBall_zero_iff.1 (convex_closedBall (0 : ℂ) 1
    (mem_closedBall_zero_iff.2 hx.1) (mem_closedBall_zero_iff.2 hy.1) ha hb hab), fun i hi => ?_⟩
  rcases eq_or_ne x y with rfl | hxy
  · rw [← add_smul, hab, one_smul] at hi
    exact hx.2 i hi
  rcases ha.lt_or_eq with ha' | rfl
  · rcases hb.lt_or_eq with hb' | rfl
    · have := (strictConvex_closedBall ℝ (0 : ℂ) 1) (mem_closedBall_zero_iff.2 hx.1)
        (mem_closedBall_zero_iff.2 hy.1) hxy ha' hb' hab
      rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff, hi, Circle.norm_coe] at this
      exact lt_irrefl _ this
    · rw [add_zero] at hab
      rw [hab, one_smul, zero_smul, add_zero] at hi
      exact hx.2 i hi
  · rw [zero_add] at hab
    rw [hab, one_smul, zero_smul, zero_add] at hi
    exact hy.2 i hi

/-- A point of the equator in a disc. -/
theorem disc_ofReal (σ : ℝ) (i : Fin 3) (x : ℝ) :
    disc σ i (x : ℂ) = ((Circle.exp (bandAngle i + x) : ℂ), 0) := by
  simp [disc, discLongitude]

variable {σ : ℝ}

/-- The upper (`ε = 1`) and lower (`ε = -1`) halves. -/
def half (σ : ℝ) (ε : ℝ) (hε : ε ^ 2 = 1) : C(halfDomain, TripleSphere σ) :=
  ⟨fun z => ⟨((z : ℂ), ε * √(1 - ‖(z : ℂ)‖ ^ 2)), by
    show _ ^ 2 + _ ^ 2 = 1
    rw [mul_pow, hε, one_mul, sq_sqrt (by nlinarith [z.2.1, norm_nonneg (z : ℂ)])]
    ring, fun i e => by
    rw [disc_zero] at e
    exact z.2.2 i (Prod.mk.inj e).1⟩, by fun_prop⟩

/-- A point of the sphere projects to the domain. -/
theorem fst_mem_halfDomain (q : TripleSphere σ) : q.1.1 ∈ halfDomain := by
  have h : ‖q.1.1‖ ^ 2 + q.1.2 ^ 2 = 1 := q.2.1
  refine ⟨by nlinarith [norm_nonneg q.1.1, sq_nonneg q.1.2], fun i e => q.2.2 i ?_⟩
  rw [e, Circle.norm_coe] at h
  exact Prod.ext (by rw [disc_zero, e])
    (by rw [disc_zero]; exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith))

/-- A point of a half is the lift of its projection. -/
theorem half_fst {ε : ℝ} (hε : ε ^ 2 = 1) {q : TripleSphere σ} (hq : 0 ≤ ε * q.1.2) :
    half σ ε hε ⟨q.1.1, fst_mem_halfDomain q⟩ = q := by
  have h : ‖q.1.1‖ ^ 2 + q.1.2 ^ 2 = 1 := q.2.1
  refine Subtype.ext (Prod.ext rfl ?_)
  show ε * √(1 - ‖q.1.1‖ ^ 2) = q.1.2
  rw [show 1 - ‖q.1.1‖ ^ 2 = (ε * q.1.2) ^ 2 by rw [mul_pow, hε]; linarith, sqrt_sq hq,
    ← mul_assoc, ← sq, hε, one_mul]

/-- **The potential of a closed cochain on a half.** -/
theorem exists_potential {ω : singularCochain (TripleSphere σ) ℚ 1}
    (hω : ω ∈ SingularCochain.oneCocycles (TripleSphere σ) ℚ) {ε : ℝ} (hε : ε ^ 2 = 1) :
    ∃ u : TripleSphere σ → ℚ, ∀ {a b : TripleSphere σ} (p : Path a b),
      (∀ s, 0 ≤ ε * (p s).1.2) → ω (SingularSimplex.ofPath p) = u b - u a := by
  have hne : (halfDomain).Nonempty := ⟨0, by simp, fun i => (Circle.coe_ne_zero _).symm⟩
  have := convex_halfDomain.contractibleSpace hne
  let z₀ : halfDomain := ⟨_, hne.choose_spec⟩
  let c : ∀ z : halfDomain, Path z₀ z := fun z => (PathConnectedSpace.joined z₀ z).somePath
  refine ⟨fun q => ω (SingularSimplex.ofPath
    ((c ⟨q.1.1, fst_mem_halfDomain q⟩).map (half σ ε hε).continuous)), fun {a b} p hp => ?_⟩
  let q : Path (⟨a.1.1, fst_mem_halfDomain a⟩ : halfDomain) ⟨b.1.1, fst_mem_halfDomain b⟩ :=
    { toFun := fun s => ⟨(p s).1.1, fst_mem_halfDomain _⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (congrArg (fun x : TripleSphere σ => x.1.1) p.source)
      target' := Subtype.ext (congrArg (fun x : TripleSphere σ => x.1.1) p.target) }
  have h := SingularCochain.map_ofPath_eq_of_homotopic hω
    ((SimplyConnectedSpace.paths_homotopic ((c _).trans q) (c _)).map (half σ ε hε))
  rw [Path.map_trans, SingularCochain.map_ofPath_trans hω] at h
  rw [show SingularSimplex.ofPath p = SingularSimplex.ofPath (q.map (half σ ε hε).continuous) from
    SingularSimplex.ext_toMap fun s => by
      rw [SingularSimplex.toMap_ofPath, SingularSimplex.toMap_ofPath]
      exact (half_fst hε (hp _)).symm]
  linarith

variable {r : ℝ}

/-- The positive circle of radius `r` round a centre. -/
def discLoop (hσ : 0 < σ) (hσ1 : σ < 1) (hr : 0 < r) (hr1 : r < 1) (i : Fin 3) :
    C(Circle, TripleSphere σ) :=
  ⟨fun z => ⟨disc σ i (r * z), disc_mem_sphereTwo hσ hσ1 i (by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr.le]
    exact hr1.le), fun j e => by
    have hn : ‖(r : ℂ) * z‖ = r := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr.le]
    have h1 := discRadius_disc hσ hσ1 i (w := (r : ℂ) * z) (hn.le.trans hr1.le)
    rw [hn] at h1
    rcases eq_or_ne i j with rfl | hij
    · rw [e, discRadius_disc hσ hσ1 i (by simp), norm_zero] at h1
      exact hr.ne h1
    · have h2 := discRadius_eq_one_of_lt hσ hσ1 hij
        (disc_mem_sphereTwo hσ hσ1 i (w := (r : ℂ) * z) (hn.le.trans hr1.le)) (h1.trans_lt hr1)
      rw [e, discRadius_disc hσ hσ1 j (by simp), norm_zero] at h2
      exact zero_ne_one h2⟩, by unfold disc discLongitude; fun_prop⟩

variable (hσ : 0 < σ) (hσ1 : σ < 1) (hr : 0 < r) (hr1 : r < 1)

/-- The third coordinate of a point of a circle. -/
theorem snd_discLoop_exp (i : Fin 3) (θ : ℝ) :
    (discLoop hσ hσ1 hr hr1 i (Circle.exp θ)).1.2 = σ * (r * Real.sin θ) := by
  show σ * ((r : ℂ) * (Circle.exp θ : ℂ)).im = _
  rw [Complex.im_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- Half a circle, from the angle `a` to the angle `b`. -/
def discArc (i : Fin 3) (a b : ℝ) : Path (discLoop hσ hσ1 hr hr1 i (Circle.exp a))
    (discLoop hσ hσ1 hr hr1 i (Circle.exp b)) where
  toFun s := discLoop hσ hσ1 hr hr1 i (Circle.exp ((1 - (s : ℝ)) * a + s * b))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- **The sum of the values on the three circles is zero.** -/
theorem sum_loopValue_discLoop_eq_zero {X : Type} [TopologicalSpace X] {S : Set X}
    (G : C(TripleSphere σ, X)) (hG : ∀ q, G q ∈ S) {η : singularCochain X ℚ 1}
    (hη : η ∈ cocyclesOn S 1) :
    ∑ i, loopValue (G.comp (discLoop hσ hσ1 hr hr1 i)) η = 0 := by
  set ω := singularCochainMap ℚ ℚ 1 G η with hωdef
  have hω : ω ∈ SingularCochain.oneCocycles (TripleSphere σ) ℚ :=
    (SingularCochain.mem_oneCocyclesSubmodule ℚ).1
      ((singularCocycles_one_eq ℚ (TripleSphere σ) ℚ).le (singularCochainMap_mem_cocyclesB G hG hη))
  obtain ⟨u, hu⟩ := exists_potential hω (one_pow 2 : (1 : ℝ) ^ 2 = 1)
  obtain ⟨v, hv⟩ := exists_potential hω (neg_one_sq : (-1 : ℝ) ^ 2 = 1)
  let a : Fin 3 → TripleSphere σ := fun i => discLoop hσ hσ1 hr hr1 i (Circle.exp 0)
  let b : Fin 3 → TripleSphere σ := fun i => discLoop hσ hσ1 hr hr1 i (Circle.exp π)
  have hval : ∀ i, loopValue (G.comp (discLoop hσ hσ1 hr hr1 i)) η =
      u (b i) - u (a i) + (v (a i) - v (b i)) := fun i => by
    have hback : discLoop hσ hσ1 hr hr1 i (Circle.exp (π + π)) = a i := by
      rw [← two_mul, Circle.exp_two_pi]
      simp [a]
    have hup := hu (discArc hσ hσ1 hr hr1 i 0 π) fun s => by
      show 0 ≤ 1 * (discLoop hσ hσ1 hr hr1 i _).1.2
      rw [one_mul, snd_discLoop_exp]
      refine mul_nonneg hσ.le (mul_nonneg hr.le (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_))
      · nlinarith [s.2.1, pi_pos]
      · nlinarith [s.2.2, pi_pos]
    have hdown := hv (discArc hσ hσ1 hr hr1 i π (π + π)) fun s => by
      show 0 ≤ -1 * (discLoop hσ hσ1 hr hr1 i _).1.2
      rw [snd_discLoop_exp, show (1 - (s : ℝ)) * π + s * (π + π) = s * π + π by ring,
        Real.sin_add_pi]
      have hs : 0 ≤ Real.sin (s * π) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [s.2.1, pi_pos])
          (by nlinarith [s.2.2, pi_pos])
      have : 0 ≤ σ * (r * Real.sin (s * π)) := mul_nonneg hσ.le (mul_nonneg hr.le hs)
      linarith
    replace hdown : ω (SingularSimplex.ofPath (discArc hσ hσ1 hr hr1 i π (π + π))) =
        v (a i) - v (b i) := hdown.trans (by rw [hback])
    have htrans := SingularCochain.map_ofPath_trans hω (discArc hσ hσ1 hr hr1 i 0 π)
      (discArc hσ hσ1 hr hr1 i π (π + π))
    rw [loopValue_apply, singularCochainMap_comp, LinearMap.comp_apply, ← hωdef]
    show ω (singularSimplexMap 1 (discLoop hσ hσ1 hr hr1 i)
      (SingularSimplex.ofPath (Circle.loop 0 1))) = _
    rw [show singularSimplexMap 1 (discLoop hσ hσ1 hr hr1 i)
        (SingularSimplex.ofPath (Circle.loop 0 1)) = SingularSimplex.ofPath
          ((discArc hσ hσ1 hr hr1 i 0 π).trans (discArc hσ hσ1 hr hr1 i π (π + π))) from
      SingularSimplex.ext_toMap fun t => by
        rw [toMap_singularSimplexMap, ContinuousMap.comp_apply, SingularSimplex.toMap_ofPath,
          SingularSimplex.toMap_ofPath, Path.trans_apply]
        show discLoop hσ hσ1 hr hr1 i (Circle.exp _) = _
        split_ifs <;>
        · refine congrArg (fun θ => discLoop hσ hσ1 hr hr1 i (Circle.exp θ)) ?_
          push_cast
          ring, htrans, hup, hdown]
  -- the equator from one circle to the next
  have harc : ∀ i j : Fin 3, (bandDirection j : Circle) = Circle.exp (bandAngle i + 2 * π / 3) →
      u (b j) - u (a i) = v (b j) - v (a i) := fun i j hij => by
    have hθ : ∀ s : unitInterval,
        bandAngle i < bandAngle i + r + s * (2 * π / 3 - 2 * r) ∧
          bandAngle i + r + s * (2 * π / 3 - 2 * r) < bandAngle i + 2 * π / 3 := fun s =>
      ⟨by nlinarith [s.2.1, pi_gt_three], by nlinarith [s.2.1, s.2.2, pi_gt_three]⟩
    have hmem : ∀ s : unitInterval, ((Circle.exp (bandAngle i + r + s * (2 * π / 3 - 2 * r)) : ℂ),
        (0 : ℝ)) ∈ sphereTwo ∧ ∀ k, ((Circle.exp (bandAngle i + r + s * (2 * π / 3 - 2 * r)) : ℂ),
        (0 : ℝ)) ≠ disc σ k 0 := fun s => by
      refine ⟨by show _ ^ 2 + _ ^ 2 = 1; rw [Circle.norm_coe]; norm_num, fun k e => ?_⟩
      rw [disc_zero] at e
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.ext (Prod.mk.inj e).1 : _ = Circle.exp (bandAngle k))
      obtain ⟨h1, h2⟩ := hθ s
      simp only [bandAngle] at h1 h2 hm
      have h3 : ((i : ℕ) : ℝ) < (((k : ℕ) : ℤ) + 3 * m : ℤ) := by
        push_cast
        nlinarith [pi_pos]
      have h4 : ((((k : ℕ) : ℤ) + 3 * m : ℤ) : ℝ) < ((i : ℕ) : ℝ) + 1 := by
        push_cast
        nlinarith [pi_pos]
      have h3' : ((i : ℕ) : ℤ) < ((k : ℕ) : ℤ) + 3 * m := by exact_mod_cast h3
      have h4' : ((k : ℕ) : ℤ) + 3 * m < ((i : ℕ) : ℤ) + 1 := by exact_mod_cast h4
      omega
    let E : Path (a i) (b j) :=
      { toFun := fun s => ⟨_, hmem s⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext (by
          show ((Circle.exp (bandAngle i + r + ((0 : unitInterval) : ℝ) * _) : ℂ), (0 : ℝ)) =
            disc σ i ((r : ℂ) * (Circle.exp 0 : ℂ))
          rw [Set.Icc.coe_zero, zero_mul, add_zero, Circle.exp_zero, Circle.coe_one, mul_one,
            disc_ofReal])
        target' := Subtype.ext (by
          show ((Circle.exp (bandAngle i + r + ((1 : unitInterval) : ℝ) * _) : ℂ), (0 : ℝ)) =
            disc σ j ((r : ℂ) * (Circle.exp π : ℂ))
          rw [Set.Icc.coe_one, one_mul,
            show bandAngle i + r + (2 * π / 3 - 2 * r) = bandAngle i + 2 * π / 3 + -r by ring,
            Circle.exp_add, ← hij, Circle.coe_exp π, Complex.exp_pi_mul_I, mul_neg_one,
            ← Complex.ofReal_neg, disc_ofReal, Circle.exp_add, bandDirection]) }
    exact (hu E fun s => by simp [E]).symm.trans (hv E fun s => by simp [E])
  have h01 := harc 0 1 (congrArg Circle.exp (by simp [bandAngle]))
  have h12 := harc 1 2 (congrArg Circle.exp (by simp [bandAngle]; ring))
  have h20 := harc 2 0 (by
    rw [show bandAngle 2 + 2 * π / 3 = 2 * π by simp [bandAngle]; ring, Circle.exp_two_pi,
      bandDirection, show bandAngle 0 = 0 by simp [bandAngle], Circle.exp_zero])
  rw [Fin.sum_univ_three, hval, hval, hval]
  linarith

/-- The three circles lie in one path component. -/
theorem joined_discLoop (i j : Fin 3) :
    Joined (discLoop hσ hσ1 hr hr1 i (Circle.exp 0)) (discLoop hσ hσ1 hr hr1 j (Circle.exp 0)) := by
  have := convex_halfDomain.contractibleSpace ⟨0, by simp, fun i => (Circle.coe_ne_zero _).symm⟩
  have hmap : ∀ k, half σ 1 (one_pow 2) ⟨_, fst_mem_halfDomain (discLoop hσ hσ1 hr hr1 k (Circle.exp 0))⟩ =
      discLoop hσ hσ1 hr hr1 k (Circle.exp 0) := fun k => half_fst _ (by rw [one_mul, snd_discLoop_exp]; simp)
  rw [← hmap i, ← hmap j]
  exact (PathConnectedSpace.joined _ _).map (half σ 1 (one_pow 2)).continuous

end CassonGordon
