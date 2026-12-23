import Canon.Geometry.Manifold.RiemannSurface.Basic
import Canon.Topology.VectorBundle.Constructions
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Topology.Algebra.Group.Quotient

open scoped LinearAlgebra.Projectivization Real

/-- The Riemann sphere: the unit sphere `x² + y² + z² = 1` in `ℝ³`, a type synonym so that it
carries the complex charts of `RiemannSphere.stereographicChart` rather than Mathlib's real ones.
Original citation: Milne, Modular Functions and Modular Forms, Example 1.5.
See more: Eynard, Lectures on compact Riemann surfaces, arXiv:1805.06405; Nicolaescu, Lectures on the
Geometry of Manifolds.
Catalogue: nt-con-riemann-sphere. -/
def RiemannSphere : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

namespace RiemannSphere

/-- The Riemann sphere has the subspace topology of `ℝ³`.
Original citation: Milne, Modular Functions and Modular Forms, Example 1.5.
See more: Eynard, Lectures on compact Riemann surfaces, arXiv:1805.06405; Nicolaescu, Lectures on the
Geometry of Manifolds.
Catalogue: nt-con-riemann-sphere. -/
instance : TopologicalSpace RiemannSphere :=
  inferInstanceAs (TopologicalSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))

/-- Stereographic projection from the pole `(0, 0, s)`, `s = ±1`, as a complex chart:
`(x, y, z) ↦ (x + i s y)/(1 - s z)` on the complement of the pole, with inverse
`w ↦ (2 Re w, 2 s Im w, s (|w|² - 1))/(|w|² + 1)`. For `s = 1` this is Milne's chart from the north
pole; for `s = -1` it is `(x - iy)/(1 + z)`, the conjugated projection from the south pole, the one
holomorphically compatible with it.
Original citation: Milne, Modular Functions and Modular Forms, Example 1.5.
See more: Eynard, Lectures on compact Riemann surfaces, arXiv:1805.06405; Nicolaescu, Lectures on the
Geometry of Manifolds.
Catalogue: nt-con-riemann-sphere. -/
noncomputable def stereographicChart (s : ℝ) (hs : s ^ 2 = 1) :
    OpenPartialHomeomorph RiemannSphere ℂ where
  toFun p := ⟨p.1 0 * (1 - s * p.1 2)⁻¹, s * p.1 1 * (1 - s * p.1 2)⁻¹⟩
  invFun w := (⟨!₂[2 * w.re * (w.re ^ 2 + w.im ^ 2 + 1)⁻¹,
      2 * s * w.im * (w.re ^ 2 + w.im ^ 2 + 1)⁻¹,
      s * (w.re ^ 2 + w.im ^ 2 - 1) * (w.re ^ 2 + w.im ^ 2 + 1)⁻¹], by
    have key : ∀ a b D : ℝ, (a ^ 2 + b ^ 2 + 1) * D = 1 →
        (2 * a * D) ^ 2 + (2 * s * b * D) ^ 2 + (s * (a ^ 2 + b ^ 2 - 1) * D) ^ 2 = 1 :=
      fun a b D hD => by
        linear_combination ((a ^ 2 + b ^ 2 + 1) * D + 1) * hD +
          D ^ 2 * (4 * b ^ 2 + (a ^ 2 + b ^ 2 - 1) ^ 2) * hs
    have h := key w.re w.im _ (mul_inv_cancel₀ (a := w.re ^ 2 + w.im ^ 2 + 1) (by positivity))
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    exact h⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  source := {p | p.1 2 ≠ s}
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' w _ := by
    have hD : (w.re ^ 2 + w.im ^ 2 + 1) * (w.re ^ 2 + w.im ^ 2 + 1)⁻¹ = 1 :=
      mul_inv_cancel₀ (by positivity)
    intro h
    change s * (w.re ^ 2 + w.im ^ 2 - 1) * (w.re ^ 2 + w.im ^ 2 + 1)⁻¹ = s at h
    apply right_ne_zero_of_mul_eq_one hD
    generalize (w.re ^ 2 + w.im ^ 2 + 1)⁻¹ = D at hD h ⊢
    linear_combination (1 / 2) * hD - (s / 2) * h + ((w.re ^ 2 + w.im ^ 2 - 1) * D - 1) / 2 * hs
  left_inv' p hp := by
    have hsph : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 = 1 := by
      have := EuclideanSpace.real_norm_sq_eq p.1
      rw [mem_sphere_zero_iff_norm.mp p.2, Fin.sum_univ_three] at this
      linarith
    have ht : 1 - s * p.1 2 ≠ 0 := fun h => hp (by linear_combination (-s) * h - p.1 2 * hs)
    have key : ∀ x y z u D : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 1 → (1 - s * z) * u = 1 →
        ((x * u) ^ 2 + (s * y * u) ^ 2 + 1) * D = 1 → 2 * (x * u) * D = x ∧
          2 * s * (s * y * u) * D = y ∧ s * ((x * u) ^ 2 + (s * y * u) ^ 2 - 1) * D = z := by
      intro x y z u D hsph hu hD
      refine ⟨?_, ?_, ?_⟩
      · linear_combination (-(x * D)) * ((u ^ 2 * y ^ 2 + u ^ 2 * z ^ 2) * hs + u ^ 2 * hsph +
          (u * (1 + s * z) - 1) * hu) + x * hD
      · linear_combination (-(y * D)) * ((u ^ 2 * y ^ 2 + u ^ 2 * z ^ 2) * hs + u ^ 2 * hsph +
          (u * (1 + s * z) - 1) * hu) + y * hD + 2 * y * u * D * hs
      · linear_combination s * hD - s * (1 - s * z) *
          (hD - D * ((u ^ 2 * y ^ 2 + u ^ 2 * z ^ 2) * hs + u ^ 2 * hsph +
            (u * (1 + s * z) - 1) * hu)) + 2 * s * D * hu + z * hs
    have h := key (p.1 0) (p.1 1) (p.1 2) _ _ hsph (mul_inv_cancel₀ ht)
      (mul_inv_cancel₀ (by positivity))
    apply Subtype.ext
    ext i
    fin_cases i
    exacts [h.1, h.2.1, h.2.2]
  right_inv' w _ := by
    have key : ∀ a b D u : ℝ, (a ^ 2 + b ^ 2 + 1) * D = 1 →
        (1 - s * (s * (a ^ 2 + b ^ 2 - 1) * D)) * u = 1 →
          2 * a * D * u = a ∧ s * (2 * s * b * D) * u = b := fun a b D u hD hu =>
      ⟨by linear_combination a * u * hD + a * u * (a ^ 2 + b ^ 2 - 1) * D * hs + a * hu,
        by linear_combination b * u * hD + b * u * (a ^ 2 + b ^ 2 - 1) * D * hs + b * hu +
          2 * b * D * u * hs⟩
    have ht : ∀ a b D : ℝ, (a ^ 2 + b ^ 2 + 1) * D = 1 →
        1 - s * (s * (a ^ 2 + b ^ 2 - 1) * D) ≠ 0 := fun a b D hD h =>
      right_ne_zero_of_mul_eq_one hD (by
        linear_combination (1 / 2) * h + (1 / 2) * hD + (1 / 2) * (a ^ 2 + b ^ 2 - 1) * D * hs)
    have hD := mul_inv_cancel₀ (a := w.re ^ 2 + w.im ^ 2 + 1) (by positivity)
    have h := key _ _ _ _ hD (mul_inv_cancel₀ (ht _ _ _ hD))
    exact Complex.ext h.1 h.2
  open_source := isOpen_ne_fun (show Continuous fun p : RiemannSphere => p.1 2 from
    (PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val) continuous_const
  open_target := isOpen_univ
  continuousOn_toFun := by
    have hc : ∀ i : Fin 3, Continuous fun p : RiemannSphere => p.1 i := fun i =>
      (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    have hu : ContinuousOn (fun p : RiemannSphere => (1 - s * p.1 2)⁻¹) {p | p.1 2 ≠ s} :=
      (continuous_const.sub (continuous_const.mul (hc 2))).continuousOn.inv₀ fun p hp h =>
        hp (by
          have h' : 1 - s * p.1 2 = 0 := h
          linear_combination (-s) * h' - p.1 2 * hs)
    exact (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      (((hc 0).continuousOn.mul hu).prodMk
        ((continuous_const.mul (hc 1)).continuousOn.mul hu))).congr
      fun p _ => rfl
  continuousOn_invFun := by
    have hD : Continuous fun w : ℂ => (w.re ^ 2 + w.im ^ 2 + 1)⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun w => by positivity
    exact (Continuous.subtype_mk (by fun_prop) _).continuousOn

/-- Milne's chart from the north pole `P = (0, 0, 1)`: `(x, y, z) ↦ (x + iy)/(1 - z)` on `X ∖ {P}`.
Original citation: Milne, Modular Functions and Modular Forms, Example 1.5.
See more: Eynard, Lectures on compact Riemann surfaces, arXiv:1805.06405; Nicolaescu, Lectures on the
Geometry of Manifolds.
Catalogue: nt-con-riemann-sphere. -/
noncomputable def northChart : OpenPartialHomeomorph RiemannSphere ℂ :=
  stereographicChart 1 (by norm_num)

/-- The chart from the south pole `S = (0, 0, -1)`: `(x, y, z) ↦ (x - iy)/(1 + z)` on `X ∖ {S}`.
Original citation: Milne, Modular Functions and Modular Forms, Example 1.5.
See more: Eynard, Lectures on compact Riemann surfaces, arXiv:1805.06405; Nicolaescu, Lectures on the
Geometry of Manifolds.
Catalogue: nt-con-riemann-sphere. -/
noncomputable def southChart : OpenPartialHomeomorph RiemannSphere ℂ :=
  stereographicChart (-1) (by norm_num)

/-- The Riemann sphere as a space charted over `ℂ` by the two stereographic charts; the chart at a
point is `southChart` at the north pole and `northChart` elsewhere.
Original citation: Milne, Modular Functions and Modular Forms, Example 1.5.
See more: Eynard, Lectures on compact Riemann surfaces, arXiv:1805.06405; Nicolaescu, Lectures on the
Geometry of Manifolds.
Catalogue: nt-con-riemann-sphere. -/
noncomputable instance : ChartedSpace ℂ RiemannSphere where
  atlas := {northChart, southChart}
  chartAt p := if p.1 2 = 1 then southChart else northChart
  mem_chart_source p := by
    show p ∈ (if p.1 2 = 1 then southChart else northChart).source
    split_ifs with h
    · show p.1 2 ≠ -1
      rw [h]
      norm_num
    · exact h
  chart_mem_atlas p := by
    show (if p.1 2 = 1 then southChart else northChart) ∈ ({northChart, southChart} : Set _)
    split_ifs <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]

end RiemannSphere

namespace Projectivization

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [TopologicalSpace V]

/-- The affine chart `z_i` of `P¹(ℂ)`: on `U_i = {x_i ≠ 0}`, `(x₀ : x₁) ↦ x_{1-i}/x_i` (so
`z₀ = x₁/x₀` and `z₁ = x₀/x₁`), with inverse `t ↦` the point with `x_i = 1`, `x_{1-i} = t`.
Original citation: Milne, Modular Functions and Modular Forms, Example 1.11.
See more: Eynard, Lectures on compact Riemann surfaces, arXiv:1805.06405, Chapter 1, §2.1; Lebl, Guide
to Cultivating Complex Analysis.
Catalogue: nt-con-complex-projective-line-p-1-c. -/
noncomputable def projectiveLineChart (i : Fin 2) : OpenPartialHomeomorph (ℙ ℂ (Fin 2 → ℂ)) ℂ where
  toFun := Projectivization.lift (fun v : {v : Fin 2 → ℂ // v ≠ 0} => v.1 i.rev / v.1 i)
    fun a b t h => by
    show a.1 i.rev / a.1 i = b.1 i.rev / b.1 i
    rw [h, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    rcases eq_or_ne t 0 with rfl | ht
    · exact absurd (h.trans (zero_smul ℂ _)) a.2
    · exact mul_div_mul_left _ _ ht
  invFun t := mk ℂ (fun k => if k = i then 1 else t) fun h => by
    simpa only [↓reduceIte, Pi.zero_apply, one_ne_zero] using congrFun h i
  source := {p | Projectivization.lift (fun v : {v : Fin 2 → ℂ // v ≠ 0} => v.1 i ≠ 0)
    (fun a b t h => by
    show (a.1 i ≠ 0) = (b.1 i ≠ 0)
    rw [h, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne t 0 with rfl | ht
    · exact absurd (h.trans (zero_smul ℂ _)) a.2
    · exact propext ⟨right_ne_zero_of_mul, mul_ne_zero ht⟩) p}
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' t _ := by
    show (if i = i then (1 : ℂ) else t) ≠ 0
    simp only [↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
  left_inv' := by
    have hr : i.rev ≠ i := by fin_cases i <;> decide
    have hk : ∀ k : Fin 2, k = i ∨ k = i.rev := by fin_cases i <;> decide
    intro p
    induction p using Projectivization.ind with
    | h v hv =>
      intro (hp : v i ≠ 0)
      show mk ℂ _ _ = mk ℂ v hv
      rw [mk_eq_mk_iff']
      refine ⟨(v i)⁻¹, funext fun k => ?_⟩
      rcases hk k with rfl | rfl
      · simp only [Pi.smul_apply, smul_eq_mul, ne_eq, hp, not_false_eq_true, inv_mul_cancel₀,
          ↓reduceIte]
      · rw [if_neg hr]
        simp only [Pi.smul_apply, smul_eq_mul, ne_eq, div_eq_inv_mul, Projectivization.lift_mk]
  right_inv' t _ := by
    have hr : i.rev ≠ i := by fin_cases i <;> decide
    show (if i.rev = i then (1 : ℂ) else t) / (if i = i then 1 else t) = t
    rw [if_neg hr, if_pos rfl, div_one]
  open_source := isOpen_coinduced.mpr <|
    isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const
  open_target := isOpen_univ
  continuousOn_toFun := by
    have hc : ∀ j : Fin 2, Continuous fun v : {v : Fin 2 → ℂ // v ≠ 0} => v.1 j :=
      fun j => (continuous_apply j).comp continuous_subtype_val
    have hs : IsOpen {v : {v : Fin 2 → ℂ // v ≠ 0} | v.1 i ≠ 0} :=
      isOpen_ne_fun (hc i) continuous_const
    refine (continuousOn_open_iff ?_).mpr fun t ht => isOpen_coinduced.mpr ?_
    · exact isOpen_coinduced.mpr hs
    · exact ((hc i.rev).continuousOn.div (hc i).continuousOn fun v hv => hv).isOpen_inter_preimage
        hs ht
  continuousOn_invFun := by
    have hW : Continuous fun t : ℂ => fun k : Fin 2 => if k = i then (1 : ℂ) else t :=
      continuous_pi fun k => by
        by_cases h : k = i <;> simp only [h, ↓reduceIte, continuous_const, continuous_id']
    exact (continuous_coinduced_rng.comp (hW.subtype_mk fun t h => by
      simpa only [↓reduceIte, Pi.zero_apply, one_ne_zero] using congrFun h i)).continuousOn

open Classical in
/-- `P¹(ℂ)` as a space charted over `ℂ` by the coordinate covering `{(U₀, z₀), (U₁, z₁)}`; the
chart at a point is `z₀` on `U₀` and `z₁` elsewhere.
Original citation: Milne, Modular Functions and Modular Forms, Example 1.11.
See more: Eynard, Lectures on compact Riemann surfaces, arXiv:1805.06405, Chapter 1, §2.1; Lebl, Guide
to Cultivating Complex Analysis.
Catalogue: nt-con-complex-projective-line-p-1-c. -/
noncomputable instance : ChartedSpace ℂ (ℙ ℂ (Fin 2 → ℂ)) where
  atlas := {projectiveLineChart 0, projectiveLineChart 1}
  chartAt p := if p ∈ (projectiveLineChart 0).source then projectiveLineChart 0 else projectiveLineChart 1
  mem_chart_source p := by
    show p ∈ (if p ∈ (projectiveLineChart 0).source then projectiveLineChart 0 else projectiveLineChart 1).source
    split_ifs with h
    · exact h
    · induction p using Projectivization.ind with
      | h v hv =>
        have h0 : v 0 = 0 := not_not.mp (show ¬(v 0 ≠ 0) from h)
        show v 1 ≠ 0
        intro h1
        apply hv
        funext k
        fin_cases k
        exacts [h0, h1]
  chart_mem_atlas p := by
    show (if p ∈ (projectiveLineChart 0).source then projectiveLineChart 0 else projectiveLineChart 1) ∈
      ({projectiveLineChart 0, projectiveLineChart 1} : Set _)
    split_ifs <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]

end Projectivization

namespace Complex

/-- The coordinate neighbourhoods of the cylinder `ℂ/ℤ` (`n ∈ ℤ` acting by `z ↦ z + n`): the charts
`(U, p⁻¹ : U → V)` where `p : ℂ → ℂ/ℤ` restricts to a homeomorphism `V → U`, i.e. the charts whose
inverse is the quotient map on their target.
Original citation: Milne, Modular Functions and Modular Forms, Example 1.10.
See more: Ribet and Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003).
Catalogue: nt-con-c-z-is-isomorphic-to-the-punctured-plane-via-q-e-2-pi-i-z. -/
def cylinderCharts : Set (OpenPartialHomeomorph (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) ℂ) :=
  {e | ∀ w ∈ e.target, e.symm w = (w : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))}

/-- The isomorphism `q : ℂ/ℤ → ℂ^×`, `z ↦ e^{2πiz}`, of groups (`ℂ^×` written additively), with
inverse `(2πi)⁻¹ log`.
Original citation: Milne, Modular Functions and Modular Forms, Example 1.10.
See more: Ribet and Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties (2003).
Catalogue: nt-con-c-z-is-isomorphic-to-the-punctured-plane-via-q-e-2-pi-i-z. -/
noncomputable def cylinderExpEquiv : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ) ≃+ Additive ℂˣ := by
  let φ : ℂ →+ Additive ℂˣ := AddMonoidHom.mk'
    (fun z => Additive.ofMul (Units.mk0 (exp (2 * π * I * z)) (exp_ne_zero _))) fun a b => by
      apply Additive.toMul.injective
      ext
      show exp (2 * π * I * (a + b)) = exp (2 * π * I * a) * exp (2 * π * I * b)
      rw [mul_add, exp_add]
  have hφ : AddSubgroup.zmultiples (1 : ℂ) ≤ φ.ker := by
    intro x hx
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    rw [AddMonoidHom.mem_ker]
    apply Additive.toMul.injective
    ext
    show exp (2 * π * I * (n • (1 : ℂ))) = 1
    exact exp_eq_one_iff.mpr ⟨n, by rw [zsmul_one]; ring⟩
  refine AddEquiv.ofBijective (QuotientAddGroup.lift _ φ hφ) ⟨?_, fun u => ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    have h1 : exp (2 * π * I * z) = 1 :=
      congrArg (fun u : Additive ℂˣ => ((Additive.toMul u : ℂˣ) : ℂ)) hx
    obtain ⟨n, hn⟩ := exp_eq_one_iff.mp h1
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
    exact ⟨n, by
      rw [zsmul_one]
      exact (mul_left_cancel₀ two_pi_I_ne_zero (hn.trans (mul_comm _ _))).symm⟩
  · refine ⟨((log ((Additive.toMul u : ℂˣ) : ℂ) / (2 * π * I) : ℂ) :
      ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)), ?_⟩
    apply Additive.toMul.injective
    ext
    show exp (2 * π * I * (log ((Additive.toMul u : ℂˣ) : ℂ) / (2 * π * I))) =
      ((Additive.toMul u : ℂˣ) : ℂ)
    rw [mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log (Units.ne_zero _)]

end Complex

namespace RiemannSurface

variable {X E : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace E]

/-- For `p : X̃ → X` into a space charted over `ℂ` (a Riemann surface; `p` its universal covering
map in the usual setting), the coordinate neighbourhoods on `X̃` for which `p` is a local isomorphism: the
charts `e` of `X̃` with `e = z ∘ p` on their source for a chart `z` of `X` whose source contains
`p(e.source)`. Defined for any `p`; the universal covering Riemann surface is `X̃` with these
charts.
Original citation: Milne, Modular Functions and Modular Forms, p. 5.
See more: Wilton, Riemann Surfaces (Michaelmas 2020), Lemma 4.1; Lyubich, Conformal Geometry and
Dynamics of Quadratic Polynomials, vol I-II.
Catalogue: nt-con-universal-cover-of-a-riemann-surface. -/
def coveringCharts (p : E → X) : Set (OpenPartialHomeomorph E ℂ) :=
  {e | ∃ c ∈ atlas ℂ X, e.source ⊆ p ⁻¹' c.source ∧ ∀ y ∈ e.source, e y = c (p y)}

end RiemannSurface
