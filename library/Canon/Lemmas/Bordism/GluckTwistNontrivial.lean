/-
A finite homotopy theory in which the Gluck twist acts non-trivially.
-/
import Canon.Bordism.GluckTwist
import Canon.Lemmas.AlgebraicTopology.CubeCochain
import Canon.Lemmas.Bordism.GluckTwistDiffeomorph
import Canon.Lemmas.Bordism.Unoriented.ForgetMonoidal
import Canon.Lemmas.HandleCalculus.SquareFree.Target
import Canon.Lemmas.HomotopyFinite.NeighbourhoodExtension
import Canon.Lemmas.HomotopyFinite.RetractFinite
import Canon.Lemmas.HomotopyFinite.Theory

/-!
# A theory in which the Gluck twist acts non-trivially

Let `T` be a π-finite space with a class `x` of degree two over `ℤ/2` whose square vanishes, and
let `a` be a map of the sphere to `T` on which `x` does not vanish.  Then the map `(v, θ) ↦ a v` of
`S² × S¹` is not homotopic to its composite with the Gluck twist.  So the twist moves a component
of the mapping space, and acts non-trivially in Quinn's theory of `T`.

## Main definition

* `BordismB.polar`: polar coordinates of the sphere, as a map of the plane.

## Main results

* `BordismB.exists_squareValue_ne_zero`: such a space and such a map exist.
* `BordismB.exists_tqft_inducedMap_ne_id`: a theory over `ℂ` in which the twist induces another map
  than the identity, under every identification of a manifold with `S² × S¹`.
* `BordismB.exists_tqft_not_gluckTwistActsTrivially`: a theory failing the property exists.
-/

open AlgebraicTopology CategoryTheory HomotopyFinite Set Simplicial
open scoped Manifold ContDiff Real unitInterval

noncomputable section

namespace BordismB

/-! ### Polar coordinates -/

/-- The point of the sphere at the angle `π t` from the third axis and `2 π a` round it. -/
def polar : C(ℝ × ℝ, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  toFun p := ⟨!₂[Real.sin (π * p.1) * Real.cos (2 * π * p.2),
      Real.sin (π * p.1) * Real.sin (2 * π * p.2), Real.cos (π * p.1)], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_one]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val]
    linear_combination Real.sin (π * p.1) ^ 2 * Real.sin_sq_add_cos_sq (2 * π * p.2) +
      Real.sin_sq_add_cos_sq (π * p.1)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> simp <;> fun_prop

/-- At the first pole the second coordinate does not matter. -/
theorem polar_zero (a : ℝ) : polar (0, a) = polar (0, 0) :=
  Subtype.ext (PiLp.ext fun i => by fin_cases i <;> simp [polar])

/-- At the second pole the second coordinate does not matter. -/
theorem polar_one (a : ℝ) : polar (1, a) = polar (1, 0) :=
  Subtype.ext (PiLp.ext fun i => by fin_cases i <;> simp [polar])

/-- The second coordinate has period one. -/
theorem polar_right_one (t : ℝ) : polar (t, 1) = polar (t, 0) :=
  Subtype.ext (PiLp.ext fun i => by fin_cases i <;> simp [polar])

/-- The Gluck twist adds the coordinate of the circle to the second one of the sphere. -/
theorem gluckTwist_polar (t a b : ℝ) :
    (gluckTwist (polar (t, a), Circle.exp (2 * π * b))).1 = polar (t, a + b) := by
  have hre : (Circle.exp (2 * π * b) : ℂ).re = Real.cos (2 * π * b) := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have him : (Circle.exp (2 * π * b) : ℂ).im = Real.sin (2 * π * b) := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  refine Subtype.ext (PiLp.ext fun i => ?_)
  simp only [gluckTwist, axialRotation, hre, him, polar, ContinuousMap.coe_mk, mul_add,
    Real.cos_add, Real.sin_add]
  fin_cases i <;> simp <;> ring

/-- The unit square covers the sphere. -/
theorem exists_polar_eq (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ p : I × I, polar (p.1, p.2) = x := by
  have hx : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
    have := norm_eq_of_mem_sphere x
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_one] at this
    simpa only [Real.norm_eq_abs, sq_abs] using this
  have h1 : -1 ≤ x.1 2 ∧ x.1 2 ≤ 1 := abs_le.1 (by
    rw [← sq_le_one_iff_abs_le_one]
    nlinarith)
  set t := Real.arccos (x.1 2) / π with ht
  set z : ℂ := ⟨x.1 0, x.1 1⟩ with hz
  have hπt : π * t = Real.arccos (x.1 2) := by
    rw [ht]
    field_simp
  have hs : Real.sin (Real.arccos (x.1 2)) = ‖z‖ := by
    rw [Real.sin_arccos, Complex.norm_eq_sqrt_sq_add_sq]
    congr 1
    linear_combination -hx
  have ha : 2 * π * Int.fract (z.arg / (2 * π)) = z.arg - ⌊z.arg / (2 * π)⌋ * (2 * π) := by
    rw [Int.fract]
    field_simp
  refine ⟨(⟨t, div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
    (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩,
    ⟨Int.fract (z.arg / (2 * π)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩),
    Subtype.ext (PiLp.ext fun i => ?_)⟩
  simp only [polar, ContinuousMap.coe_mk, ha, hπt, hs, Real.cos_sub_int_mul_two_pi,
    Real.sin_sub_int_mul_two_pi, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg,
    Real.cos_arccos h1.1 h1.2]
  fin_cases i <;> simp [hz]

/-- Points of the unit square with one image are equal or both on the boundary. -/
theorem eq_or_of_polar_eq {p q : I × I} (h : polar (p.1, p.2) = polar (q.1, q.2)) :
    p = q ∨ (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1) ∧
      (q.1 = 0 ∨ q.1 = 1 ∨ q.2 = 0 ∨ q.2 = 1) := by
  have h0 := congrArg (fun x => x.1 0) h
  have h1 := congrArg (fun x => x.1 1) h
  have h2 := congrArg (fun x => x.1 2) h
  simp only [polar, ContinuousMap.coe_mk, Matrix.cons_val] at h0 h1 h2
  have hI : ∀ r : I, π * r ∈ Icc 0 π := fun r =>
    ⟨mul_nonneg Real.pi_pos.le r.2.1, mul_le_of_le_one_right Real.pi_pos.le r.2.2⟩
  have ht : p.1 = q.1 := Subtype.ext (mul_left_cancel₀ Real.pi_ne_zero
    (Real.injOn_cos (hI p.1) (hI q.1) h2))
  rw [ht] at h0 h1 ⊢
  by_cases hs : Real.sin (π * q.1) = 0
  · have hq : q.1 = 0 ∨ q.1 = 1 := by
      by_contra! hne
      exact (Real.sin_pos_of_pos_of_lt_pi
        (mul_pos Real.pi_pos (unitInterval.pos_iff_ne_zero.2 hne.1))
        (mul_lt_of_lt_one_right Real.pi_pos (unitInterval.lt_one_iff_ne_one.2 hne.2))).ne' hs
    exact Or.inr ⟨hq.imp_right Or.inl, hq.imp_right Or.inl⟩
  · have ha := Real.Angle.cos_sin_inj (mul_left_cancel₀ hs h0) (mul_left_cancel₀ hs h1)
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 ha
    have hk' : (p.2 : ℝ) - q.2 = k := by
      have := Real.pi_pos
      field_simp at hk
      linarith
    have h1 : k < 2 := by exact_mod_cast (by linarith [p.2.2.2, q.2.2.1] : (k : ℝ) < 2)
    have h2 : -2 < k := by exact_mod_cast (by linarith [p.2.2.1, q.2.2.2] : (-2 : ℝ) < k)
    obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    · have hp : p.2 = 0 := Subtype.ext (by push_cast at hk' ⊢; linarith [p.2.2.1, q.2.2.2])
      have hq : q.2 = 1 := Subtype.ext (by push_cast at hk' ⊢; linarith [p.2.2.1, q.2.2.2])
      exact Or.inr ⟨by simp [hp], by simp [hq]⟩
    · exact Or.inl (Prod.ext ht (Subtype.ext (by push_cast at hk'; linarith)))
    · have hp : p.2 = 1 := Subtype.ext (by push_cast at hk' ⊢; linarith [p.2.2.2, q.2.2.1])
      have hq : q.2 = 0 := Subtype.ext (by push_cast at hk' ⊢; linarith [p.2.2.2, q.2.2.1])
      exact Or.inr ⟨by simp [hp], by simp [hq]⟩

/-! ### The target -/

/-- **A class with vanishing square which is seen by a sphere.**  There are a π-finite space, a
2-cocycle over `ℤ/2` on it whose square is a coboundary, and a map of the sphere with one value at
the two poles on which the cocycle does not vanish. -/
theorem exists_squareValue_ne_zero :
    ∃ (T : Type) (_ : TopologicalSpace T), Topology.HasFiniteTotalHomotopy T ∧
      ∃ (x : singularCochain T (ZMod 2) 2) (u : singularCochain T (ZMod 2) 3),
        singularCoboundary (ZMod 2) T (ZMod 2) 2 x = 0 ∧
        singularCoboundary (ZMod 2) T (ZMod 2) 3 u =
          cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 2 x x ∧
        ∃ a : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, T),
          a (polar (1, 0)) = a (polar (0, 0)) ∧
            squareValue x (a.comp polar) 0 (1, 0) (0, 1) ≠ 0 := by
  obtain ⟨x, u, hx, hu, hval⟩ := HandleCalculus.SquareFree.exists_cocycle
  obtain ⟨v, s, hs, hv, h1⟩ := HandleCalculus.SquareFree.exists_sphere
  refine ⟨_, inferInstance, HandleCalculus.SquareFree.hasFiniteTotalHomotopy, x, u, hx, hu, ?_⟩
  -- one triangle of the square goes to the simplex `s`, the other to the boundary
  let c : C(I × I, stdSimplex ℝ (Fin 3)) :=
    ⟨fun p => ⟨![1 - p.1, p.1 - min (p.1 : ℝ) p.2, min (p.1 : ℝ) p.2], by
      refine ⟨fun i => ?_, by simp [Fin.sum_univ_three]⟩
      fin_cases i
      · exact sub_nonneg.2 p.1.2.2
      · exact sub_nonneg.2 (min_le_left _ _)
      · exact le_min p.1.2.1 p.2.2.1⟩, by
      refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
      fin_cases i <;> simp <;> fun_prop⟩
  have hc : ∀ p : I × I, (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1) →
      SSet.simplexMap s (c p) = SSet.realizationPoint v := fun p hp => hs.simplexMap_eq (by
    rcases hp with h | h | h | h
    · exact ⟨2, (congrArg (fun r : I => min (r : ℝ) p.2) h).trans (min_eq_left p.2.2.1)⟩
    · exact ⟨0, (congrArg (fun r : I => 1 - (r : ℝ)) h).trans (sub_self 1)⟩
    · exact ⟨2, (congrArg (fun r : I => min (p.1 : ℝ) r) h).trans (min_eq_right p.1.2.1)⟩
    · exact ⟨1, (congrArg (fun r : I => p.1 - min (p.1 : ℝ) r) h).trans
        (sub_eq_zero.2 (min_eq_left p.1.2.2).symm)⟩)
  obtain ⟨a, ha⟩ := SSet.exists_factor
    (polar.comp ⟨fun p : I × I => ((p.1 : ℝ), (p.2 : ℝ)), by fun_prop⟩) exists_polar_eq
    ((SSet.simplexMap s).comp c) fun p q h =>
      (eq_or_of_polar_eq h).elim (congrArg _) fun h => (hc p h.1).trans (hc q h.2).symm
  have e₁ : SingularSimplex.affineSimplex (a.comp polar) ![0, 0 + (1, 0), 0 + (1, 0) + (0, 1)] =
      SingularSimplex.ofMap (SSet.simplexMap s) := by
    refine congrArg SingularSimplex.ofMap (ContinuousMap.ext fun r => ?_)
    have hr : r 0 + r 1 + r 2 = 1 := (Fin.sum_univ_three _).symm.trans r.2.2
    have h₀ : 0 ≤ r 0 := r.2.1 0
    have h₁ : 0 ≤ r 1 := r.2.1 1
    have h₂ : 0 ≤ r 2 := r.2.1 2
    refine Eq.trans ?_ ((ha (⟨r 1 + r 2, by linarith, by linarith⟩, ⟨r 2, h₂, by linarith⟩)).trans
      (congrArg (SSet.simplexMap s) (Subtype.ext ?_)))
    · exact congrArg (a.comp polar) (by
        rw [SingularSimplex.affine_apply, Fin.sum_univ_three]
        simp)
    · have h : min (r 1 + r 2) (r 2) = r 2 := min_eq_right (by linarith)
      funext i
      fin_cases i
      · exact (by linarith : 1 - (r 1 + r 2) = r 0)
      · exact (by linarith : r 1 + r 2 - min (r 1 + r 2) (r 2) = r 1)
      · exact h
  have e₂ : SingularSimplex.affineSimplex (a.comp polar) ![0, 0 + (0, 1), 0 + (0, 1) + (1, 0)] =
      SingularSimplex.ofMap (SSet.simplexMap (SSet.constSimplex v 2)) := by
    refine congrArg SingularSimplex.ofMap (ContinuousMap.ext fun r => ?_)
    have hr : r 0 + r 1 + r 2 = 1 := (Fin.sum_univ_three _).symm.trans r.2.2
    have h₀ : 0 ≤ r 0 := r.2.1 0
    have h₁ : 0 ≤ r 1 := r.2.1 1
    have h₂ : 0 ≤ r 2 := r.2.1 2
    refine Eq.trans ?_ ((ha (⟨r 2, h₂, by linarith⟩, ⟨r 1 + r 2, by linarith, by linarith⟩)).trans
      ((hs.simplexMap_eq ⟨1, ?_⟩).trans (SSet.simplexMap_constSimplex v r).symm))
    · exact congrArg (a.comp polar) (by
        rw [SingularSimplex.affine_apply, Fin.sum_univ_three]
        simp)
    · exact sub_eq_zero.2 (min_eq_left (le_add_of_nonneg_left h₁)).symm
  refine ⟨a, ((ha (1, 0)).trans (hc _ (by simp))).trans ((ha (0, 0)).trans (hc _ (by simp))).symm,
    ?_⟩
  rw [squareValue, e₁, e₂, show x (SingularSimplex.ofMap _) = 1 from (hval s).trans h1,
    show x (SingularSimplex.ofMap _) = 0 from (hval _).trans hv, sub_zero]
  exact one_ne_zero

/-! ### The theory -/

/-- **The Gluck twist acts non-trivially in some theory.**  In Quinn's theory of a space as above
the twist induces another map than the identity, under every identification with `S² × S¹`. -/
theorem exists_tqft_inducedMap_ne_id :
    ∃ Z : TQFT 3 (ModuleCat.{0} ℂ), ∀ (Y : ClosedOrientedManifold 3)
      (e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
      (τ : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.carrier) (hτ : Y.orientation.Preserves Y.orientation τ),
      (∀ y, e (τ y) = gluckTwist (e y)) → Z.inducedMap τ hτ ≠ LinearMap.id := by
  obtain ⟨T, _, hT, x, u, hx, hu, a, ha, hne⟩ := exists_squareValue_ne_zero
  have hM : MappingFinite T 3 :=
    ⟨fun M => by
      obtain ⟨N, K, hK, i, r, hr⟩ := exists_retract_gridComplex_euclidean M.carrier 3
      exact hasFiniteTotalHomotopy_of_retract hK i r hr hT,
    fun M N W => by
      obtain ⟨l, K, hK, i, r, hr⟩ := exists_retract_gridComplex_halfSpace W.carrier (3 + 1)
      exact hasFiniteTotalHomotopy_of_retract hK i r hr hT⟩
  let _ := theoryBraided (m := 3) ℂ hM
  refine ⟨TQFT.ofBraided (forgetFunctor 3 ⋙ theoryFunctor ℂ hM) inferInstance,
    fun Y e τ hτ h hid => hne ?_⟩
  -- a map of the sphere, read on `S² × S¹`, is homotopic to its composite with the twist
  let y : C(Y.carrier, T) := a.comp ⟨fun q => (e q).1, continuous_fst.comp e.continuous⟩
  have hf : ∀ f : ZerothHomotopy C(Y.carrier, T) → ℂ,
      f (ZerothHomotopy.mk (y.comp ⟨τ, τ.continuous⟩)) = f (ZerothHomotopy.mk y) := fun f =>
    congrFun (LinearMap.congr_fun ((theoryMap_ofDiffeo (K := ℂ) hM (M := Y.forget) (N := Y.forget)
      τ).symm.trans hid) f) (ZerothHomotopy.mk y)
  classical
  have hy : ZerothHomotopy.mk (y.comp ⟨τ, τ.continuous⟩) = ZerothHomotopy.mk y := by
    simpa using hf fun C => if C = ZerothHomotopy.mk y then 1 else 0
  obtain ⟨p⟩ : Joined y (y.comp ⟨τ, τ.continuous⟩) := Quotient.exact hy.symm
  -- the homotopy as a map of the cube of dimension four
  let H : C(I × Y.carrier, T) := ContinuousMap.uncurry ⟨p, p.continuous⟩
  let g : C(ℝ × ℝ × ℝ × ℝ, T) := H.comp ⟨fun q => (projIcc 0 1 zero_le_one q.2.2.1,
    e.symm (polar (q.1, q.2.1), Circle.exp (2 * π * q.2.2.2))),
      (continuous_projIcc.comp (by fun_prop)).prodMk (e.symm.continuous.comp
        ((polar.continuous.comp (by fun_prop)).prodMk (Circle.exp.continuous.comp (by fun_prop))))⟩
  have hg : ∀ t a r b, g (t, a, r, b) = p (projIcc 0 1 zero_le_one r)
    (e.symm (polar (t, a), Circle.exp (2 * π * b))) := fun _ _ _ _ => rfl
  refine squareValue_eq_zero_of_twist (g := g) hx hu ha (fun t a b => ?_) (fun t a b => ?_)
    (fun a r b => by rw [hg, hg, polar_zero]) (fun a r b => by rw [hg, hg, polar_one])
    (fun t r b => by rw [hg, hg, polar_right_one]) fun t a r => by simp [hg]
  · rw [hg, projIcc_left]
    simp [y]
  · rw [hg, projIcc_right]
    simp [y, h, gluckTwist_polar]

/-- A theory in which the Gluck twist does not act trivially exists. -/
theorem exists_tqft_not_gluckTwistActsTrivially :
    ∃ Z : TQFT 3 (ModuleCat.{0} ℂ), ¬ Z.GluckTwistActsTrivially := by
  obtain ⟨Z, hZ⟩ := exists_tqft_inducedMap_ne_id
  obtain ⟨Y, e, τ, hτ, he, h⟩ := exists_gluckTwist_datum
  exact ⟨Z, fun hid => hZ Y e τ hτ h (hid Y e τ hτ he h)⟩

end BordismB
