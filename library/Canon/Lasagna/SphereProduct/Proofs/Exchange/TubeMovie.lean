/-
Surfaces in the tubes of a link, cut out at each time by equations.
-/
import Canon.Lasagna.SphereProduct.Proofs.Exchange.TubeFunction
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Cobordism

/-!
# Movies of equations in a tube

A function of the time and of the coordinates of each tube of a link of space, whose zeros are
regular and stay in a compact set of discs, cuts out a family of levels over the time.  At a time
around which it is at rest the level is a link, directed so that (direction, real axis, imaginary
axis) is positive in the coordinates.

## Main definitions

* `Knot.Tube.zeroSet T f`: the points of the tubes at which the function of their component is
  zero.
* `Knot.IsTubeMovie F`: the functions of the time.
* `Knot.Tube.IsZeroLink T f M`: the link runs along the zeros.
* `Knot.IsTubeMovie.family`: the family of levels.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function
open Lasagna.GlTwo

noncomputable section

namespace Knot

/-- The determinant of three vectors of the product of the line and the plane. -/
def discDet (v a b : ℝ × ℂ) : ℝ :=
  v.1 * (a.2.re * b.2.im - a.2.im * b.2.re) - a.1 * (v.2.re * b.2.im - v.2.im * b.2.re) +
    b.1 * (v.2.re * a.2.im - v.2.im * a.2.re)

/-- The determinant of the images of three vectors. -/
theorem planeDet_map (M : ℝ × ℂ →L[ℝ] R3) (v a b : ℝ × ℂ) : planeDet (M v) (M a) (M b) =
    planeDet (M (1, 0)) (M (0, 1)) (M (0, Complex.I)) * discDet v a b := by
  have h : ∀ u : ℝ × ℂ, M u = u.1 • M (1, 0) + u.2.re • M (0, 1) + u.2.im • M (0, Complex.I) :=
    fun u => by
      rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
      congr 1
      refine Prod.ext (by simp) ?_
      simp
  rw [h v, h a, h b]
  simp only [planeDet, discDet, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

namespace Tube

variable {n m : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The points of the tubes at which the function of their component is zero. -/
def zeroSet (T : Tube L) (f : Fin n → ℝ × ℂ → ℂ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∃ j p, f j p = 0 ∧ T j p = x}

/-- The link runs along the zeros of the functions, directed so that (direction, real axis,
imaginary axis) is positive in the coordinates of the tubes. -/
def IsZeroLink (T : Tube L) (f : Fin n → ℝ × ℂ → ℂ)
    (M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) : Prop :=
  M.carrier = T.zeroSet f ∧ ∀ i s j p, T j p = M i s → ∀ v a b : ℝ × ℂ,
    fderiv ℝ (T j) p v = deriv (M i) s → fderiv ℝ (f j) p a = 1 →
      fderiv ℝ (f j) p b = Complex.I → 0 < discDet v a b

/-- The determinant of a tube in the coordinates. -/
def jacobian (T : Tube L) (j : Fin n) (p : ℝ × ℂ) : ℝ :=
  planeDet (fderiv ℝ (T j) p (1, 0)) (fderiv ℝ (T j) p (0, 1)) (fderiv ℝ (T j) p (0, Complex.I))

/-- A tube has an orientation. -/
theorem jacobian_mul_pos (T : Tube L) (j : Fin n) (p : ℝ × ℂ) :
    0 < T.jacobian j p * T.jacobian j 0 := by
  have hne : ∀ p, T.jacobian j p ≠ 0 := fun p h => by
    have hs : ∀ v a b : R3, planeDet v a b = 0 := fun v a b => by
      obtain ⟨v, rfl⟩ := (T.bijective_fderiv j p).2 v
      obtain ⟨a, rfl⟩ := (T.bijective_fderiv j p).2 a
      obtain ⟨b, rfl⟩ := (T.bijective_fderiv j p).2 b
      rw [planeDet_map, show planeDet _ _ _ = 0 from h, zero_mul]
    have := hs (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1)
    simp [planeDet] at this
  have hc : Continuous (T.jacobian j) := by
    have hd : ∀ v : ℝ × ℂ, Continuous fun p => fderiv ℝ (T j) p v := fun v =>
      ((T.contDiff_apply j).continuous_fderiv (by simp)).clm_apply continuous_const
    have hi : ∀ (v : ℝ × ℂ) (k : Fin 3), Continuous fun p => (fderiv ℝ (T j) p v) k := fun v k =>
      (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).continuous.comp (hd v)
    unfold jacobian planeDet
    fun_prop
  by_contra hn
  obtain ⟨q, -, hq⟩ := (isPreconnected_univ (α := ℝ × ℂ)).intermediate_value (mem_univ p)
    (mem_univ 0) (f := fun p => T.jacobian j p * T.jacobian j 0)
    (hc.mul continuous_const).continuousOn ⟨not_lt.1 hn, (mul_self_pos.2 (hne 0)).le⟩
  exact mul_ne_zero (hne q) (hne 0) hq

end Tube

/-- **A movie of equations**: smooth functions of the time and of the coordinates of the tubes,
with regular zeros over a compact set of the discs, at rest near and beyond the times `0` and
`1`. -/
structure IsTubeMovie {n : ℕ} (F : Fin n → ℝ × ℝ × ℂ → ℂ) : Prop where
  /-- The functions are smooth. -/
  contDiff : ∀ j, ContDiff ℝ ∞ (F j)
  /-- They are periodic in the circle coordinate. -/
  periodic : ∀ j t θ z, F j (t, θ + 2 * Real.pi, z) = F j (t, θ, z)
  /-- The zeros stay in a compact set of the discs. -/
  bounded : ∃ R : ℝ, ∀ j t θ z, F j (t, θ, z) = 0 → ‖z‖ ≤ R
  /-- The zeros are regular. -/
  regular : ∀ j p, F j p = 0 → Surjective (fderiv ℝ (F j) p)
  /-- They are at rest near and beyond the ends. -/
  rest : ∃ δ > 0, ∀ j p t, (t ≤ δ → F j (t, p) = F j (0, p)) ∧
    (1 - δ ≤ t → F j (t, p) = F j (1, p))

namespace IsTubeMovie

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Fin n → ℝ × ℝ × ℂ → ℂ}

/-- The equation on the image of a tube, oriented like space. -/
def equation (T : Tube L) (F : Fin n → ℝ × ℝ × ℂ → ℂ) (j : Fin n) (y : ℝ × R3) : ℝ × ℝ :=
  ((T.onImage j (F j) y).re, T.jacobian j 0 * (T.onImage j (F j) y).im)

/-- The equation in the coordinates. -/
theorem equation_apply (hF : IsTubeMovie F) (T : Tube L) (j : Fin n) (t : ℝ) (p : ℝ × ℂ) :
    equation T F j (t, T j p) = ((F j (t, p)).re, T.jacobian j 0 * (F j (t, p)).im) := by
  rw [equation, Tube.onImage_apply (hF.periodic j)]

/-- The differential of the equation in the coordinates. -/
theorem fderiv_equation (hF : IsTubeMovie F) (T : Tube L) (j : Fin n) (t u : ℝ) (p v : ℝ × ℂ) :
    ContDiffAt ℝ ∞ (equation T F j) (t, T j p) ∧
      fderiv ℝ (equation T F j) (t, T j p) (u, fderiv ℝ (T j) p v) =
        ((fderiv ℝ (F j) (t, p) (u, v)).re,
          T.jacobian j 0 * (fderiv ℝ (F j) (t, p) (u, v)).im) := by
  have h := Tube.contDiffAt_onImage (T := T) (j := j) (hF.periodic j)
    ((hF.contDiff j).contDiffAt (x := (t, p)))
  have h1 := (h.differentiableAt (by simp)).hasFDerivAt
  have h2 := (Complex.reCLM.hasFDerivAt.comp (t, T j p) h1).prodMk
    ((Complex.imCLM.hasFDerivAt.comp (t, T j p) h1).const_mul (T.jacobian j 0))
  refine ⟨(Complex.reCLM.contDiff.contDiffAt.comp _ h).prodMk
    (contDiffAt_const.mul (Complex.imCLM.contDiff.contDiffAt.comp _ h)), ?_⟩
  have h3 := Tube.fderiv_onImage (T := T) (j := j) (hF.periodic j)
    ((hF.contDiff j).contDiffAt (x := (t, p))) u v
  refine (DFunLike.congr_fun h2.fderiv _).trans ?_
  simp [h3]

/-- A link among the zeros runs along them. -/
theorem fderiv_eq_zero (hF : IsTubeMovie F) (T : Tube L) {m : ℕ}
    {M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {t : ℝ}
    (hM : M.carrier ⊆ T.zeroSet fun j p => F j (t, p)) {i : Fin m} {s : ℝ} {j : Fin n}
    {p v : ℝ × ℂ} (hp : T j p = M i s) (hv : fderiv ℝ (T j) p v = deriv (M i) s) :
    fderiv ℝ (F j) (t, p) (0, v) = 0 := by
  have hg := Tube.contDiffAt_onImage (T := T) (j := j) (hF.periodic j)
    ((hF.contDiff j).contDiffAt (x := (t, p)))
  have hd : HasDerivAt (M i) (deriv (M i) s) s :=
    ((M.contDiff i).differentiable (by simp) s).hasDerivAt
  have h1 := (hp ▸ hg.differentiableAt (by simp) : DifferentiableAt ℝ (T.onImage j (F j))
    (t, M i s)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s t).prodMk hd)
  have hev : (fun r => T.onImage j (F j) (t, M i r)) =ᶠ[𝓝 s] fun _ => (0 : ℂ) := by
    filter_upwards [hd.continuousAt.preimage_mem_nhds
      ((T.isOpen_range j).mem_nhds ⟨p, hp⟩)] with r ⟨p', hp'⟩
    obtain ⟨j', p'', h0, hp''⟩ := hM (M.mem_carrier.2 ⟨i, r, rfl⟩)
    obtain ⟨rfl, -⟩ := T.injective
      (show T j' (p''.1, p''.2) = T j (p'.1, p'.2) from hp''.trans hp'.symm)
    rw [← hp'', Tube.onImage_apply (hF.periodic j')]
    exact h0
  have h2 := h1.deriv.symm.trans (hev.deriv_eq.trans (deriv_const s (0 : ℂ)))
  rw [← Tube.fderiv_onImage (T := T) (j := j) (hF.periodic j)
    ((hF.contDiff j).contDiffAt (x := (t, p))), hp, hv]
  exact h2

/-- **The family of levels** cut out by a movie. -/
def family (hF : IsTubeMovie F) (T : Tube L) : LevelFamily ℝ where
  dom := univ
  isOpen_dom' := isOpen_univ
  carrier := {y | y.2 ∈ T.zeroSet fun j p => F j (y.1, p)}
  proper' K _ hK := by
    obtain ⟨R, hR⟩ := hF.bounded
    have hC : ∀ j, IsCompact ((fun y : ℝ × ℝ × ℂ => (y.1, T j y.2)) ''
        (K ×ˢ Icc 0 (2 * Real.pi) ×ˢ Metric.closedBall (0 : ℂ) R ∩ {y | F j y = 0})) := fun j =>
      ((hK.prod (isCompact_Icc.prod (isCompact_closedBall _ _))).inter_right
        (isClosed_eq (hF.contDiff j).continuous continuous_const)).image
        (continuous_fst.prodMk ((T.contDiff_apply j).continuous.comp continuous_snd))
    convert isCompact_iUnion hC using 1
    ext ⟨t, x⟩
    simp only [mem_inter_iff, mem_ofPred_eq, mem_prod, mem_univ, and_true, mem_iUnion, mem_image]
    constructor
    · rintro ⟨⟨j, ⟨θ, z⟩, h0, rfl⟩, ht⟩
      obtain ⟨θ', hθ', e⟩ := (show Periodic (fun θ => T j (θ, z)) (2 * Real.pi) from
        fun θ => T.periodic j θ z).exists_mem_Ico₀ Real.two_pi_pos θ
      refine ⟨j, (t, θ', z), ⟨⟨ht, ⟨hθ'.1, hθ'.2.le⟩, ?_⟩, ?_⟩, ?_⟩
      · exact mem_closedBall_zero_iff.2 (hR j t θ z h0)
      · exact (T.apply_eq_of_apply_eq (f := fun p => F j (t, p)) (hF.periodic j t) e).symm.trans h0
      · exact congrArg (fun x => (t, x)) e.symm
    · rintro ⟨j, ⟨t', p⟩, ⟨⟨ht, -⟩, h0⟩, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨⟨j, p, h0, rfl⟩, ht⟩
  IsEquation U g := ∃ j, U = {y | y.2 ∈ range (T j)} ∧ g = equation T F j
  isEquation' := by
    rintro _ _ ⟨j, rfl, rfl⟩
    refine ⟨(T.isOpen_range j).preimage continuous_snd, ?_, ?_, ?_⟩
    · rintro ⟨t, _⟩ ⟨p, rfl⟩
      exact (hF.fderiv_equation T j t 0 p 0).1.contDiffWithinAt
    · rintro ⟨t, _⟩ ⟨p, rfl⟩
      rw [hF.equation_apply]
      have hJ : T.jacobian j 0 ≠ 0 := right_ne_zero_of_mul (T.jacobian_mul_pos j 0).ne'
      constructor
      · rintro ⟨j', p', h0, e⟩
        obtain ⟨rfl, -⟩ := T.injective (show T j' (p'.1, p'.2) = T j (p.1, p.2) from e)
        have h := (T.apply_eq_of_apply_eq (f := fun p => F j' (t, p)) (hF.periodic j' t)
          e).symm.trans h0
        simp [h]
      · intro h
        have h' := Prod.mk.inj h
        exact ⟨j, p, Complex.ext h'.1 ((mul_eq_zero.1 h'.2).resolve_left hJ), rfl⟩
    · rintro ⟨t, _⟩ ⟨⟨p, rfl⟩, j', p', h0, e⟩ ⟨a, b⟩
      obtain ⟨rfl, -⟩ := T.injective (show T j' (p'.1, p'.2) = T j (p.1, p.2) from e)
      have hJ : T.jacobian j' 0 ≠ 0 := right_ne_zero_of_mul (T.jacobian_mul_pos j' 0).ne'
      have h := (T.apply_eq_of_apply_eq (f := fun p => F j' (t, p)) (hF.periodic j' t)
        e).symm.trans h0
      obtain ⟨⟨u, v⟩, huv⟩ := hF.regular j' (t, p) h ⟨a, b / T.jacobian j' 0⟩
      refine ⟨(u, fderiv ℝ (T j') p v), ?_⟩
      rw [(hF.fderiv_equation T j' t u p v).2, huv]
      exact Prod.ext rfl (mul_div_cancel₀ b hJ)
  exists_equation' := by
    rintro ⟨t, _⟩ ⟨j, p, -, rfl⟩ -
    exact ⟨_, _, ⟨j, rfl, rfl⟩, p, rfl⟩
  compatible' := by
    rintro _ _ _ _ ⟨j, rfl, rfl⟩ ⟨j', rfl, rfl⟩ ⟨t, _⟩ - ⟨p, rfl⟩ ⟨p', e⟩ a b ha hb
    obtain ⟨rfl, -⟩ := T.injective (show T j' (p'.1, p'.2) = T j (p.1, p.2) from e)
    rw [ha, hb]
    simp [pairDet]

end IsTubeMovie

end Knot

end
