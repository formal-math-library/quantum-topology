import Canon.Geometry.Manifold.RiemannSurface.PeriodMatrix
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

open Complex Set TopologicalRecursion RiemannSurface
open scoped Real Manifold

noncomputable section

/-- The pairing `ω(v, w) = v₀ w₁ - v₁ w₀` on `ℤ^{k+2}`. -/
def pairing01 (k : ℕ) : (Fin (k + 2) → ℤ) →+ (Fin (k + 2) → ℤ) →+ ℤ :=
  AddMonoidHom.mk' (fun v => AddMonoidHom.mk' (fun w => v 0 * w 1 - v 1 * w 0)
    (fun w w' => by simp only [Pi.add_apply]; ring))
    (fun v v' => AddMonoidHom.ext fun w => by
      simp only [Pi.add_apply, AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]; ring)

/-- For `g = 1` (the torus) the standard pair `A = e₀`, `B = e₁` of `ℤ²`, meeting once with
`A · B = 1`, is a canonical homology basis. -/
theorem isSymplecticBasis_std :
    IsSymplecticBasis (pairing01 0) (fun _ : Fin 1 => (Pi.single 0 1 : Fin 2 → ℤ))
      (fun _ => Pi.single 1 1) := by
  have he : Sum.elim (fun _ : Fin 1 => (Pi.single 0 1 : Fin 2 → ℤ))
      (fun _ : Fin 1 => (Pi.single 1 1 : Fin 2 → ℤ)) =
      ⇑((Pi.basisFun ℤ (Fin 2)).reindex
        ((finSumFinEquiv (m := 1) (n := 1)).symm : Fin 2 ≃ Fin 1 ⊕ Fin 1)) := by
    rw [Module.Basis.coe_reindex, Equiv.symm_symm]
    funext x
    rcases x with i | i <;> fin_cases i <;>
      simp only [Fin.isValue, Fin.zero_eta, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
        Pi.basisFun_apply] <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [he]
    exact Module.Basis.linearIndependent _
  · rw [he]
    exact Module.Basis.span_eq _
  all_goals intro i j; fin_cases i; fin_cases j
  all_goals simp only [Nat.reduceAdd, pairing01, Fin.isValue, AddMonoidHom.mk'_apply,
    Pi.single_eq_same, one_mul, ne_eq, one_ne_zero, zero_ne_one, not_false_eq_true,
    Pi.single_eq_of_ne, zero_mul, sub_zero, zero_sub, neg_zero, Fin.zero_eta, ↓reduceIte]

/-- Orientation matters: the swapped pair `A = e₁`, `B = e₀` has `A · B = -1` and is not a
canonical homology basis. -/
theorem not_isSymplecticBasis_swap :
    ¬ IsSymplecticBasis (pairing01 0) (fun _ : Fin 1 => (Pi.single 1 1 : Fin 2 → ℤ))
      (fun _ => Pi.single 0 1) := by
  intro h
  have := h.pairing_A_B 0 0
  simp only [Nat.reduceAdd, pairing01, Fin.isValue, AddMonoidHom.mk'_apply, ne_eq, zero_ne_one,
    not_false_eq_true, Pi.single_eq_of_ne, zero_mul, Pi.single_eq_same, one_mul, zero_sub,
    Int.reduceNeg, ↓reduceIte, reduceCtorEq] at this

/-- The pairing relations alone do not make a basis: in `ℤ³`, `e₀, e₁` satisfy them but do not
span, so they are not a canonical homology basis. -/
theorem not_isSymplecticBasis_of_not_span :
    ¬ IsSymplecticBasis (pairing01 1) (fun _ : Fin 1 => (Pi.single 0 1 : Fin 3 → ℤ))
      (fun _ => Pi.single 1 1) := by
  intro h
  have hle : Submodule.span ℤ (range (Sum.elim (fun _ : Fin 1 => (Pi.single 0 1 : Fin 3 → ℤ))
      (fun _ : Fin 1 => (Pi.single 1 1 : Fin 3 → ℤ)))) ≤
        LinearMap.ker (LinearMap.proj (R := ℤ) (φ := fun _ : Fin 3 => ℤ) 2) := by
    rw [Submodule.span_le]
    rintro _ ⟨x | x, rfl⟩ <;>
      simp only [Fin.isValue, Sum.elim_inl, Sum.elim_inr, SetLike.mem_coe, LinearMap.mem_ker,
        LinearMap.coe_proj, Function.eval, ne_eq, Fin.reduceEq, not_false_eq_true,
        Pi.single_eq_of_ne]
  rw [h.span_eq_top] at hle
  have := hle (Submodule.mem_top (x := (Pi.single 2 1 : Fin 3 → ℤ)))
  simp only [Fin.isValue, LinearMap.mem_ker, LinearMap.coe_proj, Function.eval, Pi.single_eq_same,
    one_ne_zero] at this

/-- In genus zero the empty family is a canonical homology basis exactly when `H = 0`. -/
theorem isSymplecticBasis_zero_iff {H : Type*} [AddCommGroup H] (ω : H →+ H →+ ℤ) :
    IsSymplecticBasis ω (Fin.elim0 : Fin 0 → H) Fin.elim0 ↔ Subsingleton H := by
  constructor
  · intro h
    have hs := h.span_eq_top
    rw [Set.range_eq_empty, Submodule.span_empty] at hs
    exact (Submodule.subsingleton_iff ℤ).1 (subsingleton_iff_bot_eq_top.1 hs)
  · intro hH
    exact ⟨linearIndependent_empty_type, Subsingleton.elim _ _, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0⟩

/-- With zero characteristics it is Mathlib's `jacobiTheta₂`. -/
theorem jacobiThetaChar_zero_zero (z τ : ℂ) : jacobiThetaChar 0 0 z τ = jacobiTheta₂ z τ := by
  simp only [jacobiThetaChar, jacobiTheta₂, jacobiTheta₂_term, ofReal_zero, add_zero]
  refine tsum_congr fun n => ?_
  congr 1
  ring

/-- The sum runs over the coset `ℤ + α`, so `α` matters only modulo `ℤ`. -/
theorem jacobiThetaChar_add_one_left (α β : ℝ) (z τ : ℂ) :
    jacobiThetaChar (α + 1) β z τ = jacobiThetaChar α β z τ := by
  unfold jacobiThetaChar
  conv_rhs => rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [Equiv.coe_addRight]
  push_cast
  ring_nf

/-- `ϑ[½; ½]` is odd in `z`. -/
theorem jacobiThetaChar_half_half_neg (z τ : ℂ) :
    jacobiThetaChar (1 / 2) (1 / 2) (-z) τ = -jacobiThetaChar (1 / 2) (1 / 2) z τ := by
  unfold jacobiThetaChar
  rw [← tsum_neg]
  conv_lhs => rw [← ((Equiv.neg ℤ).trans (Equiv.subRight (1 : ℤ))).tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.subRight_apply]
  have key : ∀ a b : ℂ, a = b + ((-n - 1 : ℤ) : ℂ) * (2 * π * I) + π * I → cexp a = -cexp b := by
    intro a b h
    rw [h, Complex.exp_add, Complex.exp_add, exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
    ring
  exact key _ _ (by push_cast; ring)

/-- The odd characteristic `[½; ½]` gives a theta function vanishing at `z = 0`. -/
theorem jacobiThetaChar_half_half_zero (τ : ℂ) : jacobiThetaChar (1 / 2) (1 / 2) 0 τ = 0 := by
  have := jacobiThetaChar_half_half_neg 0 τ
  rw [neg_zero] at this
  linear_combination (1 / 2 : ℂ) * this

/-- In genus one, `ϑ[b/2; a/2](z | τ)` is the upstream `θ_{(a + τ b)/2}(z)`. -/
theorem jacobiThetaChar_eq_riemannThetaChar (τ z : ℂ) (a b : ℤ) :
    jacobiThetaChar ((b : ℝ) / 2) ((a : ℝ) / 2) z τ =
      riemannThetaChar (Matrix.of fun _ _ : Fin 1 => τ) (fun _ => a) (fun _ => b) (fun _ => z) := by
  unfold jacobiThetaChar riemannThetaChar
  rw [← (Equiv.funUnique (Fin 1) ℤ).tsum_eq]
  refine tsum_congr fun k => ?_
  simp only [Equiv.funUnique_apply, Fin.default_eq_zero, Fin.sum_univ_one, Matrix.of_apply]
  congr 1
  push_cast
  ring

/-- On the plane, the period of `c dz` along the segment `t ↦ t v` is `c v`. -/
theorem integralAlong_segment (c v : ℂ) :
    integralAlong (fun _ : ℂ => c) (fun t : ℝ => (t : ℂ) * v) = c * v := by
  have hd : ∀ t : ℝ, deriv (fun t : ℝ => (t : ℂ) * v) t = v := fun t => by
    simpa only [id_eq, ofReal_one, one_mul] using
      (((hasDerivAt_id t).ofReal_comp).mul_const v).deriv
  simp only [integralAlong, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.id_comp, hd, intervalIntegral.integral_const, sub_zero, one_smul]

/-- For `g = 1`, the torus `ℂ/(ℤ + τℤ)` with its standard cycles (lifted to `t ↦ t`, `t ↦ t τ`)
has period matrix `(τ)`, computed from the non-normalized form `2 dz`. -/
theorem periodMatrix_torus (τ : ℂ) :
    periodMatrix (fun _ : Fin 1 => fun t : ℝ => (t : ℂ) * 1) (fun _ => fun t : ℝ => (t : ℂ) * τ)
      (fun _ (_ : ℂ) => (2 : ℂ)) = Matrix.of fun _ _ => τ := by
  simp only [periodMatrix, integralAlong_segment]
  rw [Matrix.inv_eq_left_inv (B := Matrix.of fun _ _ => (1 / 2 : ℂ))]
  · ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_one]
    ring
  · ext i j
    obtain rfl := Subsingleton.elim i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_one, Matrix.one_apply_eq]
    norm_num

/-- For the `A`-normalized forms, `τ_ij = ∮_{B_i} ω_j`. -/
theorem periodMatrix_of_normalized {g : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (A B : Fin g → ℝ → X) (ω : Fin g → X → ℂ)
    (h : ∀ i j, integralAlong (ω j) (A i) = if i = j then 1 else 0) (i j : Fin g) :
    periodMatrix A B ω i j = integralAlong (ω j) (B i) := by
  have hA : (Matrix.of fun i j => integralAlong (ω j) (A i)) = 1 := by
    ext i j
    rw [Matrix.of_apply, h, Matrix.one_apply]
  rw [periodMatrix, hA, inv_one, Matrix.mul_one, Matrix.of_apply]

/-- `τ Π_A = Π_B` whenever the `A`-periods are non-degenerate. -/
theorem periodMatrix_mul_periods {g : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (A B : Fin g → ℝ → X) (ω : Fin g → X → ℂ)
    (h : IsUnit (Matrix.of fun i j => integralAlong (ω j) (A i)).det) :
    periodMatrix A B ω * Matrix.of (fun i j => integralAlong (ω j) (A i)) =
      Matrix.of fun i j => integralAlong (ω j) (B i) := by
  rw [periodMatrix, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h, Matrix.mul_one]

/-- If the `A`-period matrix `Π_A` is singular, `Π_A⁻¹` is Mathlib's junk value `0` and so is the
period matrix. -/
theorem periodMatrix_of_not_isUnit {g : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (A B : Fin g → ℝ → X) (ω : Fin g → X → ℂ)
    (h : ¬ IsUnit (Matrix.of fun i j => integralAlong (ω j) (A i)).det) :
    periodMatrix A B ω = 0 := by
  rw [periodMatrix, Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.mul_zero]

/-- A product over the two branch points of `n = 1`. -/
theorem prod_fin_two_mul_one (f : Fin (2 * 1) → ℂ) :
    ∏ i, f i = f ⟨0, by decide⟩ * f ⟨1, by decide⟩ :=
  Fin.prod_univ_two f

/-- The conic `w² = (z - a)(z - b)`, `a ≠ b`, is parametrised by `ℂˣ`. -/
theorem conic_param (a b z w : ℂ) (hab : a ≠ b) :
    w ^ 2 = (z - a) * (z - b) ↔ ∃ t : ℂ, t ≠ 0 ∧
      (a + b) / 2 + (a - b) / 4 * (t + t⁻¹) = z ∧ (a - b) / 4 * (t - t⁻¹) = w := by
  have hab' : a - b ≠ 0 := sub_ne_zero.2 hab
  constructor
  · intro h
    have key : (2 * z - a - b + 2 * w) * (2 * z - a - b - 2 * w) = (a - b) ^ 2 := by
      linear_combination (-4 : ℂ) * h
    have hne : 2 * z - a - b + 2 * w ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at key
      exact hab' (pow_eq_zero_iff two_ne_zero |>.1 key.symm)
    have hinv : ((2 * z - a - b + 2 * w) / (a - b))⁻¹ = (2 * z - a - b - 2 * w) / (a - b) := by
      rw [inv_div, div_eq_div_iff hne hab']
      linear_combination (-1 : ℂ) * key
    refine ⟨(2 * z - a - b + 2 * w) / (a - b), div_ne_zero hne hab', ?_, ?_⟩ <;>
    · rw [hinv]
      field_simp
      ring
  · rintro ⟨t, ht, rfl, rfl⟩
    field_simp
    ring

/-- For `n = 1` the curve is a sphere with its two points over `z = ∞` removed: it is the image of
`ℂˣ` under `t ↦ (c + d (t + t⁻¹), d (t - t⁻¹))`, `c = (z₁ + z₂)/2`, `d = (z₁ - z₂)/4`. -/
theorem mem_hyperellipticCurve_one (zs : Fin (2 * 1) ↪ ℂ) (z w : ℂ) :
    (z, w) ∈ hyperellipticCurve zs ↔ ∃ t : ℂ, t ≠ 0 ∧
      (zs ⟨0, by decide⟩ + zs ⟨1, by decide⟩) / 2 +
        (zs ⟨0, by decide⟩ - zs ⟨1, by decide⟩) / 4 * (t + t⁻¹) = z ∧
      (zs ⟨0, by decide⟩ - zs ⟨1, by decide⟩) / 4 * (t - t⁻¹) = w := by
  simp only [hyperellipticCurve, mem_ofPred_eq, prod_fin_two_mul_one]
  refine conic_param _ _ _ _ fun h => ?_
  have := congrArg Fin.val (zs.injective h)
  simp only [zero_ne_one] at this

/-- The fixed points of the sheet involution are exactly the points over the branch points. -/
theorem hyperellipticInvolution_eq_self_iff {n : ℕ} (zs : Fin (2 * n) ↪ ℂ)
    (p : hyperellipticCurve zs) : hyperellipticInvolution zs p = p ↔ ∃ i, p.1.1 = zs i := by
  obtain ⟨⟨z, w⟩, hp⟩ := p
  have hp' : w ^ 2 = ∏ i, (z - zs i) := hp
  rw [Subtype.ext_iff]
  simp only [hyperellipticInvolution, Prod.mk.injEq, true_and]
  rw [CharZero.neg_eq_self_iff, ← pow_eq_zero_iff two_ne_zero, hp', Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, sub_eq_zero]

/-- For `n = 0` there are no branch points and the affine curve is `w² = 1`, two disjoint copies of
`ℂ` (the unbranched trivial double cover). -/
theorem hyperellipticCurve_zero (zs : Fin (2 * 0) ↪ ℂ) :
    hyperellipticCurve zs = {p | p.2 ^ 2 = 1} := by
  have : IsEmpty (Fin (2 * 0)) := inferInstanceAs (IsEmpty (Fin 0))
  ext p
  simp only [hyperellipticCurve, mem_ofPred_eq, Finset.univ_eq_empty, Finset.prod_empty]

section Compact

open Filter Topology OnePoint

namespace HyperellipticOne

variable (zs : Fin (2 * 1) ↪ ℂ)

/-- The midpoint `c = (z₁ + z₂) / 2` of the two branch points. -/
def c : ℂ := (zs ⟨0, by decide⟩ + zs ⟨1, by decide⟩) / 2

/-- The scale `d = (z₁ - z₂) / 4`. -/
def d : ℂ := (zs ⟨0, by decide⟩ - zs ⟨1, by decide⟩) / 4

/-- The two branch points are distinct, so `d ≠ 0`. -/
theorem d_ne_zero : d zs ≠ 0 :=
  div_ne_zero (sub_ne_zero.2 fun h => absurd (zs.injective h) (by decide)) (by norm_num)

/-- The affine chart for `n = 1`: `w² = (z - c)² - 4d²`. -/
theorem mem_aff {x : ℂ × ℂ} :
    x ∈ hyperellipticCurve zs ↔ x.2 ^ 2 = (x.1 - c zs) ^ 2 - 4 * d zs ^ 2 := by
  simp only [hyperellipticCurve, mem_ofPred_eq, prod_fin_two_mul_one, c, d]
  constructor <;> intro h <;> linear_combination h

/-- The chart at infinity for `n = 1`: `v² = (1 - cu)² - 4d²u²`. -/
theorem mem_inf {x : ℂ × ℂ} :
    x ∈ hyperellipticCurveAtInfinity zs ↔
      x.2 ^ 2 = (1 - c zs * x.1) ^ 2 - 4 * d zs ^ 2 * x.1 ^ 2 := by
  simp only [hyperellipticCurveAtInfinity, mem_ofPred_eq, prod_fin_two_mul_one, c, d]
  constructor <;> intro h <;> linear_combination h

/-- `(0, 1)` lies in the chart at infinity. -/
theorem inf_one : ((0 : ℂ), (1 : ℂ)) ∈ hyperellipticCurveAtInfinity zs := by
  rw [mem_inf]; ring

open Classical in
/-- A point of `ℂ²` read in the affine chart (junk value off the curve). -/
def mkAff (x : ℂ × ℂ) : CompactHyperellipticCurve zs :=
  if h : x ∈ hyperellipticCurve zs then .ofAffine zs ⟨x, h⟩ else .ofInfinity zs ⟨_, inf_one zs⟩

open Classical in
/-- A point of `ℂ²` read in the chart at infinity (junk value off the curve). -/
def mkInf (x : ℂ × ℂ) : CompactHyperellipticCurve zs :=
  if h : x ∈ hyperellipticCurveAtInfinity zs then .ofInfinity zs ⟨x, h⟩
  else .ofInfinity zs ⟨_, inf_one zs⟩

/-- Reading a continuous curve of points of the affine chart in `Σ̃` is continuous. -/
theorem continuousAt_mkAff {f : ℂ → ℂ × ℂ} {t : ℂ} (hf : ContinuousAt f t)
    (hmem : ∀ᶠ s in 𝓝 t, f s ∈ hyperellipticCurve zs) :
    ContinuousAt (fun s => mkAff zs (f s)) t := by
  have hc : ContinuousOn (mkAff zs) (hyperellipticCurve zs) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (hyperellipticCurve zs).domRestrict (mkAff zs) =
        fun x => CompactHyperellipticCurve.ofAffine zs x := funext fun x => by
      change mkAff zs x.1 = _
      unfold mkAff
      exact dif_pos x.2
    rw [this]
    exact continuous_quot_mk.comp continuous_inl
  exact (hc.continuousWithinAt hmem.self_of_nhds).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hf, hmem⟩)

/-- Reading a continuous curve of points of the chart at infinity in `Σ̃` is continuous. -/
theorem continuousAt_mkInf {f : ℂ → ℂ × ℂ} {t : ℂ} (hf : ContinuousAt f t)
    (hmem : ∀ᶠ s in 𝓝 t, f s ∈ hyperellipticCurveAtInfinity zs) :
    ContinuousAt (fun s => mkInf zs (f s)) t := by
  have hc : ContinuousOn (mkInf zs) (hyperellipticCurveAtInfinity zs) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (hyperellipticCurveAtInfinity zs).domRestrict (mkInf zs) =
        fun x => CompactHyperellipticCurve.ofInfinity zs x := funext fun x => by
      change mkInf zs x.1 = _
      unfold mkInf
      exact dif_pos x.2
    rw [this]
    exact continuous_quot_mk.comp continuous_inr
  exact (hc.continuousWithinAt hmem.self_of_nhds).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hf, hmem⟩)

/-- The gluing: `(z, w) ∼ (u, w u)` when `z u = 1`. -/
theorem mkAff_eq_mkInf {z w u : ℂ} (h : (z, w) ∈ hyperellipticCurve zs) (hu : z * u = 1) :
    mkAff zs (z, w) = mkInf zs (u, w * u) := by
  have h' : (u, w * u) ∈ hyperellipticCurveAtInfinity zs := by
    rw [mem_aff] at h
    rw [mem_inf]
    linear_combination u ^ 2 * h + (u * z - 2 * c zs * u + 1) * hu
  rw [mkAff, mkInf, dif_pos h, dif_pos h']
  exact Quot.sound (show z * u = 1 ∧ w * u = w * u ^ 1 from ⟨hu, by rw [pow_one]⟩)

/-- `D(t) = c t + d (t² + 1)`. -/
def D (t : ℂ) : ℂ := c zs * t + d zs * (t ^ 2 + 1)

/-- The chart-at-infinity coordinates `(u, v) = (t / D, d (t² - 1) / D)` of the parameter `t`. -/
def UV (t : ℂ) : ℂ × ℂ := (t / D zs t, d zs * (t ^ 2 - 1) / D zs t)

/-- The affine point `(c + d (t + t⁻¹), d (t - t⁻¹))` of the parameter `t`. -/
def zw (t : ℂ) : ℂ × ℂ := (c zs + d zs * (t + t⁻¹), d zs * (t - t⁻¹))

/-- `(c + d (t + t⁻¹), d (t - t⁻¹))` lies on the affine chart for `t ≠ 0`. -/
theorem zw_mem {t : ℂ} (ht : t ≠ 0) : zw zs t ∈ hyperellipticCurve zs := by
  rw [mem_aff, zw]
  field_simp
  ring

/-- `(t / D, d (t² - 1) / D)` lies on the chart at infinity when `D(t) ≠ 0`. -/
theorem UV_mem {t : ℂ} (hD : D zs t ≠ 0) : UV zs t ∈ hyperellipticCurveAtInfinity zs := by
  rw [mem_inf, UV]
  dsimp only
  field_simp
  unfold D
  ring

/-- `D(t⁻¹) = D(t) / t²`. -/
theorem D_inv {t : ℂ} (ht : t ≠ 0) : D zs t⁻¹ = D zs t / t ^ 2 := by
  unfold D
  field_simp
  ring

/-- Near `t = 0` the parametrisation is read in the chart at infinity. -/
theorem mkAff_zw {t : ℂ} (ht : t ≠ 0) (hD : D zs t ≠ 0) :
    mkAff zs (zw zs t) = mkInf zs (UV zs t) := by
  have hu : (zw zs t).1 * (t / D zs t) = 1 := by
    simp only [zw]
    field_simp
    unfold D
    ring
  rw [show zw zs t = ((zw zs t).1, (zw zs t).2) from rfl,
    mkAff_eq_mkInf zs (z := (zw zs t).1) (w := (zw zs t).2) (zw_mem zs ht) hu]
  simp only [UV, zw]
  field_simp

/-- Near `t = ∞` the parametrisation is read in the chart at infinity. -/
theorem mkAff_zw_inv {t : ℂ} (ht : t ≠ 0) (hD : D zs t⁻¹ ≠ 0) :
    mkAff zs (zw zs t) = mkInf zs ((UV zs t⁻¹).1, -(UV zs t⁻¹).2) := by
  rw [D_inv zs ht] at hD
  have hD' : D zs t ≠ 0 := fun h => hD (by rw [h, zero_div])
  have hu : (zw zs t).1 * (t⁻¹ / D zs t⁻¹) = 1 := by
    rw [D_inv zs ht]
    simp only [zw]
    field_simp
    unfold D
    ring
  rw [show zw zs t = ((zw zs t).1, (zw zs t).2) from rfl,
    mkAff_eq_mkInf zs (z := (zw zs t).1) (w := (zw zs t).2) (zw_mem zs ht) hu]
  simp only [UV, zw, D_inv zs ht]
  field_simp
  ring_nf

/-- The parametrisation of `Σ̃` by the Riemann sphere: `t ↦ (c + d (t + t⁻¹), d (t - t⁻¹))` on
`ℂˣ`, with `0` and `∞` sent to the two points `(0, -1)` and `(0, 1)` over `z = ∞`. -/
def phi (x : OnePoint ℂ) : CompactHyperellipticCurve zs :=
  x.elim (mkInf zs (0, 1)) fun t => if t = 0 then mkInf zs (0, -1) else mkAff zs (zw zs t)

/-- `D(0) = d`. -/
theorem D_zero : D zs 0 = d zs := by
  unfold D
  ring

/-- The parameter `t = 0` goes to `(0, -1)`. -/
theorem UV_zero : UV zs 0 = (0, -1) := by
  rw [UV, D_zero]
  field_simp [d_ne_zero zs]
  simp only [zero_div, Prod.mk.injEq, true_and]
  ring

/-- The chart-at-infinity coordinates are continuous where `D ≠ 0`. -/
theorem continuousAt_UV {t : ℂ} (hD : D zs t ≠ 0) : ContinuousAt (UV zs) t := by
  have hc : Continuous (D zs) := by unfold D; fun_prop
  unfold UV
  exact (continuousAt_id.div hc.continuousAt hD).prodMk
    ((continuousAt_const.mul ((continuousAt_id.pow 2).sub continuousAt_const)).div
      hc.continuousAt hD)

/-- `D ≠ 0` near `0`. -/
theorem eventually_D_ne_zero : ∀ᶠ s in 𝓝 (0 : ℂ), D zs s ≠ 0 := by
  have hc : Continuous (D zs) := by unfold D; fun_prop
  exact hc.continuousAt.eventually_ne (by rw [D_zero]; exact d_ne_zero zs)

/-- `phi` is continuous on `ℂ`. -/
theorem continuous_phi_coe : Continuous fun t : ℂ => phi zs t := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    have h1 : ContinuousAt (fun s => mkInf zs (UV zs s)) 0 :=
      continuousAt_mkInf zs (continuousAt_UV zs (by rw [D_zero]; exact d_ne_zero zs))
        ((eventually_D_ne_zero zs).mono fun s hs => UV_mem zs hs)
    refine h1.congr ?_
    filter_upwards [eventually_D_ne_zero zs] with s hs
    change mkInf zs (UV zs s) = if s = 0 then mkInf zs (0, -1) else mkAff zs (zw zs s)
    split_ifs with h0
    · rw [h0, UV_zero]
    · exact (mkAff_zw zs h0 hs).symm
  · have hzw : ContinuousAt (zw zs) t := by
      unfold zw
      exact (continuousAt_const.add (continuousAt_const.mul
        (continuousAt_id.add (continuousAt_inv₀ ht)))).prodMk
        (continuousAt_const.mul (continuousAt_id.sub (continuousAt_inv₀ ht)))
    have hne : ∀ᶠ s in 𝓝 t, s ≠ 0 := eventually_ne_nhds ht
    refine (continuousAt_mkAff zs hzw (hne.mono fun s hs => zw_mem zs hs)).congr ?_
    filter_upwards [hne] with s hs
    change mkAff zs (zw zs s) = if s = 0 then mkInf zs (0, -1) else mkAff zs (zw zs s)
    rw [if_neg hs]

/-- `phi` is continuous at `∞`. -/
theorem tendsto_phi_infty :
    Tendsto (fun t : ℂ => phi zs t) (coclosedCompact ℂ) (𝓝 (phi zs ∞)) := by
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
  have hG : ContinuousAt (fun s => mkInf zs ((UV zs s).1, -(UV zs s).2)) 0 := by
    refine continuousAt_mkInf zs ?_ ((eventually_D_ne_zero zs).mono fun s hs => ?_)
    · have := continuousAt_UV zs (t := 0) (by rw [D_zero]; exact d_ne_zero zs)
      exact this.fst.prodMk this.snd.neg
    · have h := UV_mem zs hs
      rw [mem_inf] at h ⊢
      rw [neg_sq]
      exact h
  have hG0 : mkInf zs ((UV zs 0).1, -(UV zs 0).2) = phi zs ∞ := by
    rw [UV_zero, neg_neg]
    rfl
  rw [← hG0]
  refine (hG.tendsto.comp tendsto_inv₀_cobounded).congr' ?_
  filter_upwards [tendsto_inv₀_cobounded.eventually (eventually_D_ne_zero zs),
    Bornology.eventually_ne_cobounded 0] with t hD ht
  change mkInf zs ((UV zs t⁻¹).1, -(UV zs t⁻¹).2) =
    if t = 0 then mkInf zs (0, -1) else mkAff zs (zw zs t)
  rw [if_neg ht, mkAff_zw_inv zs ht hD]

/-- `phi` is continuous. -/
theorem continuous_phi : Continuous (phi zs) :=
  (OnePoint.continuous_iff _).2 ⟨tendsto_phi_infty zs, continuous_phi_coe zs⟩

/-- On the affine chart `(z - c - w)(z - c + w) = 4d²`. -/
theorem aff_key (p : hyperellipticCurve zs) :
    (p.1.1 - c zs - p.1.2) * (p.1.1 - c zs + p.1.2) = 4 * d zs ^ 2 := by
  have h := (mem_aff zs).1 p.2
  linear_combination (-1 : ℂ) * h

/-- On the chart at infinity `(1 - cu + v)(1 - cu - v) = 4d²u²`. -/
theorem inf_key (q : hyperellipticCurveAtInfinity zs) :
    (1 - c zs * q.1.1 + q.1.2) * (1 - c zs * q.1.1 - q.1.2) = 4 * d zs ^ 2 * q.1.1 ^ 2 := by
  have h := (mem_inf zs).1 q.2
  linear_combination (-1 : ℂ) * h

/-- The parameter `t = (z - c + w) / (2d)` of a point of the affine chart. -/
def psiA (p : hyperellipticCurve zs) : OnePoint ℂ :=
  ((p.1.1 - c zs + p.1.2) / (2 * d zs) : ℂ)

/-- The parameter `t = 2du / (1 - cu - v)` of a point of the chart at infinity (`∞` at `(0, 1)`). -/
def psiV (q : hyperellipticCurveAtInfinity zs) : OnePoint ℂ :=
  if 1 - c zs * q.1.1 - q.1.2 = 0 then ∞ else ((2 * d zs * q.1.1 / (1 - c zs * q.1.1 - q.1.2) : ℂ))

/-- The inverse of `phi`. -/
def psi : CompactHyperellipticCurve zs → OnePoint ℂ :=
  Quot.lift (Sum.elim (psiA zs) (psiV zs)) (by
    rintro (p | q) (p' | q') h
    · exact h.elim
    · obtain ⟨h1, h2⟩ : p.1.1 * q'.1.1 = 1 ∧ q'.1.2 = p.1.2 * q'.1.1 ^ 1 := h
      rw [pow_one] at h2
      have hk := aff_key zs p
      have hu : q'.1.1 ≠ 0 := right_ne_zero_of_mul_eq_one h1
      have hm : p.1.1 - c zs - p.1.2 ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at hk
        exact pow_ne_zero 2 (d_ne_zero zs) (by linear_combination (-1 / 4 : ℂ) * hk)
      have hN : 1 - c zs * q'.1.1 - q'.1.2 ≠ 0 := by
        rw [h2, show 1 - c zs * q'.1.1 - p.1.2 * q'.1.1 = q'.1.1 * (p.1.1 - c zs - p.1.2) by
          linear_combination (-1 : ℂ) * h1]
        exact mul_ne_zero hu hm
      simp only [Sum.elim_inl, Sum.elim_inr, psiA, psiV, if_neg hN]
      congr 1
      rw [div_eq_div_iff (mul_ne_zero two_ne_zero (d_ne_zero zs)) hN, h2]
      linear_combination q'.1.1 * hk - (p.1.1 - c zs + p.1.2) * h1
    · exact h.elim
    · exact h.elim)

/-- `s ↦ s⁻¹` (with `0 ↦ ∞`) is continuous at `0` into the Riemann sphere. -/
theorem tendsto_J :
    Tendsto (fun s : ℂ => if s = 0 then (∞ : OnePoint ℂ) else ((s⁻¹ : ℂ) : OnePoint ℂ))
      (𝓝 0) (𝓝 ∞) := by
  rw [← nhdsNE_sup_pure (0 : ℂ), tendsto_sup]
  refine ⟨?_, by rw [tendsto_pure_left]; intro u hu; rw [if_pos rfl]; exact mem_of_mem_nhds hu⟩
  have h : Tendsto (fun s : ℂ => ((s⁻¹ : ℂ) : OnePoint ℂ)) (𝓝[≠] 0) (𝓝 ∞) := by
    refine (tendsto_coe_infty).comp ?_
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_nhdsNE_zero
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [if_neg (show s ≠ 0 from hs)]

/-- `psiV` is continuous. -/
theorem continuous_psiV : Continuous (psiV zs) := by
  rw [continuous_iff_continuousAt]
  intro q
  have hu : Continuous fun q : hyperellipticCurveAtInfinity zs => q.1.1 := by fun_prop
  have hv : Continuous fun q : hyperellipticCurveAtInfinity zs => q.1.2 := by fun_prop
  by_cases hN : 1 - c zs * q.1.1 - q.1.2 = 0
  · have hk := inf_key zs q
    rw [hN, mul_zero] at hk
    have hq1 : q.1.1 = 0 := by
      have := pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 hk.symm).resolve_left
        (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) (pow_ne_zero 2 (d_ne_zero zs))))
      exact this
    have hq2 : q.1.2 = 1 := by rw [hq1] at hN; linear_combination (-1 : ℂ) * hN
    have hP : 1 - c zs * q.1.1 + q.1.2 ≠ 0 := by rw [hq1, hq2]; norm_num
    have hh : ContinuousAt (fun q : hyperellipticCurveAtInfinity zs =>
        2 * d zs * q.1.1 / (1 - c zs * q.1.1 + q.1.2)) q :=
      ((continuous_const.mul hu).continuousAt).div
        ((continuous_const.sub (continuous_const.mul hu)).add hv).continuousAt hP
    have h0 : 2 * d zs * q.1.1 / (1 - c zs * q.1.1 + q.1.2) = 0 := by rw [hq1]; ring
    have hT := tendsto_J.comp (h0 ▸ hh.tendsto)
    change Tendsto (psiV zs) (𝓝 q) (𝓝 (psiV zs q))
    rw [show psiV zs q = ∞ from if_pos hN]
    refine hT.congr' ?_
    have hP' : ∀ᶠ q' in 𝓝 q, 1 - c zs * q'.1.1 + q'.1.2 ≠ 0 :=
      ((continuous_const.sub (continuous_const.mul hu)).add hv).continuousAt.eventually_ne hP
    have hv' : ∀ᶠ q' in 𝓝 q, q'.1.2 ≠ -1 :=
      hv.continuousAt.eventually_ne (by rw [hq2]; norm_num)
    filter_upwards [hP', hv'] with q' hP' hv'
    have hk' := inf_key zs q'
    simp only [Function.comp_apply, psiV]
    by_cases hu' : q'.1.1 = 0
    · have h1 : q'.1.2 = 1 := by
        have h := (mem_inf zs).1 q'.2
        rw [hu'] at h
        have : (q'.1.2 - 1) * (q'.1.2 + 1) = 0 := by linear_combination h
        rcases mul_eq_zero.1 this with h | h
        · linear_combination h
        · exact absurd (by linear_combination h) hv'
      rw [hu', h1]
      simp only [mul_zero, zero_div, sub_zero, sub_self, if_true]
    · have hN' : 1 - c zs * q'.1.1 - q'.1.2 ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hk'
        exact mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) (pow_ne_zero 2 (d_ne_zero zs)))
          (pow_ne_zero 2 hu') hk'.symm
      have h2du : 2 * d zs * q'.1.1 ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (d_ne_zero zs)) hu'
      have hne : 2 * d zs * q'.1.1 / (1 - c zs * q'.1.1 + q'.1.2) ≠ 0 := div_ne_zero h2du hP'
      rw [if_neg hne, if_neg hN', inv_div]
      congr 1
      rw [div_eq_div_iff h2du hN']
      linear_combination hk'
  · have hN' : ∀ᶠ q' in 𝓝 q, 1 - c zs * q'.1.1 - q'.1.2 ≠ 0 :=
      ((continuous_const.sub (continuous_const.mul hu)).sub hv).continuousAt.eventually_ne hN
    have hc : ContinuousAt (fun q' : hyperellipticCurveAtInfinity zs =>
        (((2 * d zs * q'.1.1 / (1 - c zs * q'.1.1 - q'.1.2)) : ℂ) : OnePoint ℂ)) q :=
      continuous_coe.continuousAt.comp (((continuous_const.mul hu).continuousAt).div
        ((continuous_const.sub (continuous_const.mul hu)).sub hv).continuousAt hN)
    refine hc.congr ?_
    filter_upwards [hN'] with q' hq'
    simp only [psiV, if_neg hq']

/-- `psi` is continuous. -/
theorem continuous_psi : Continuous (psi zs) := by
  refine continuous_quot_lift _ (Continuous.sumElim ?_ (continuous_psiV zs))
  unfold psiA
  exact continuous_coe.comp (by fun_prop)

/-- `mkInf` on the chart at infinity. -/
theorem mkInf_of_mem {x : ℂ × ℂ} (h : x ∈ hyperellipticCurveAtInfinity zs) :
    mkInf zs x = .ofInfinity zs ⟨x, h⟩ :=
  dif_pos h

/-- `mkAff` on the affine chart. -/
theorem mkAff_of_mem {x : ℂ × ℂ} (h : x ∈ hyperellipticCurve zs) :
    mkAff zs x = .ofAffine zs ⟨x, h⟩ :=
  dif_pos h

/-- `(0, -1)` lies in the chart at infinity. -/
theorem inf_neg_one : ((0 : ℂ), (-1 : ℂ)) ∈ hyperellipticCurveAtInfinity zs := by
  rw [mem_inf]; ring

/-- `psi` is a left inverse of `phi`. -/
theorem psi_phi (x : OnePoint ℂ) : psi zs (phi zs x) = x := by
  induction x using OnePoint.rec with
  | infty =>
    change psi zs (mkInf zs (0, 1)) = ∞
    rw [mkInf_of_mem zs (inf_one zs)]
    exact if_pos (by ring)
  | coe t =>
    change psi zs (if t = 0 then mkInf zs (0, -1) else mkAff zs (zw zs t)) = t
    split_ifs with ht
    · rw [mkInf_of_mem zs (inf_neg_one zs), ht]
      change (if 1 - c zs * 0 - -1 = (0 : ℂ) then ∞ else
        (((2 * d zs * 0 / (1 - c zs * 0 - -1)) : ℂ) : OnePoint ℂ)) = ((0 : ℂ) : OnePoint ℂ)
      rw [if_neg (by norm_num), mul_zero, zero_div]
    · rw [mkAff_of_mem zs (zw_mem zs ht)]
      change (((zw zs t).1 - c zs + (zw zs t).2) / (2 * d zs) : ℂ) = (t : OnePoint ℂ)
      congr 1
      have hd := d_ne_zero zs
      simp only [zw]
      field_simp
      ring

/-- `phi` is a left inverse of `psi` on the affine chart. -/
theorem phi_psi_ofAffine (p : hyperellipticCurve zs) :
    phi zs (psi zs (.ofAffine zs p)) = .ofAffine zs p := by
  have hk := aff_key zs p
  have hd := d_ne_zero zs
  have h2d : 2 * d zs ≠ 0 := mul_ne_zero two_ne_zero hd
  have hP : p.1.1 - c zs + p.1.2 ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hk
    exact pow_ne_zero 2 hd (by linear_combination (-1 / 4 : ℂ) * hk)
  have ht : (p.1.1 - c zs + p.1.2) / (2 * d zs) ≠ 0 := div_ne_zero hP h2d
  change (if (p.1.1 - c zs + p.1.2) / (2 * d zs) = 0 then mkInf zs (0, -1)
    else mkAff zs (zw zs ((p.1.1 - c zs + p.1.2) / (2 * d zs)))) = _
  rw [if_neg ht]
  have hinv : ((p.1.1 - c zs + p.1.2) / (2 * d zs))⁻¹ = (p.1.1 - c zs - p.1.2) / (2 * d zs) := by
    rw [inv_div, div_eq_div_iff hP h2d]
    linear_combination (-1 : ℂ) * hk
  have hzw : zw zs ((p.1.1 - c zs + p.1.2) / (2 * d zs)) = p.1 := by
    rw [zw, hinv]
    refine Prod.ext ?_ ?_
    · change c zs + d zs * _ = p.1.1
      field_simp
      ring
    · change d zs * _ = p.1.2
      field_simp
      ring
  rw [hzw, mkAff_of_mem zs p.2]

/-- `phi` is a left inverse of `psi`. -/
theorem phi_psi (y : CompactHyperellipticCurve zs) : phi zs (psi zs y) = y := by
  induction y using Quot.ind with | mk a => ?_
  rcases a with p | q
  · exact phi_psi_ofAffine zs p
  · by_cases hu : q.1.1 = 0
    · have h := (mem_inf zs).1 q.2
      rw [hu] at h
      have h' : (q.1.2 - 1) * (q.1.2 + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.1 h' with h1 | h1
      · have hq : q = ⟨(0, 1), inf_one zs⟩ := Subtype.ext (Prod.ext hu (by linear_combination h1))
        subst hq
        change phi zs (psiV zs ⟨(0, 1), inf_one zs⟩) = _
        rw [show psiV zs ⟨(0, 1), inf_one zs⟩ = ∞ from if_pos (by ring)]
        exact mkInf_of_mem zs _
      · have hq : q = ⟨(0, -1), inf_neg_one zs⟩ :=
          Subtype.ext (Prod.ext hu (by linear_combination h1))
        subst hq
        change phi zs (psiV zs ⟨(0, -1), inf_neg_one zs⟩) = _
        rw [show psiV zs ⟨(0, -1), inf_neg_one zs⟩ = ((0 : ℂ) : OnePoint ℂ) by
          change (if 1 - c zs * 0 - -1 = (0 : ℂ) then ∞ else
            (((2 * d zs * 0 / (1 - c zs * 0 - -1)) : ℂ) : OnePoint ℂ)) = _
          rw [if_neg (by norm_num), mul_zero, zero_div]]
        change (if (0 : ℂ) = 0 then mkInf zs (0, -1) else mkAff zs (zw zs 0)) = _
        rw [if_pos rfl]
        exact mkInf_of_mem zs _
    · have hm : (q.1.1⁻¹, q.1.2 * q.1.1⁻¹) ∈ hyperellipticCurve zs := by
        have h := (mem_inf zs).1 q.2
        rw [mem_aff]
        field_simp
        linear_combination h
      have hglue : Quot.mk (HyperellipticGlue zs) (.inr q) =
          CompactHyperellipticCurve.ofAffine zs ⟨_, hm⟩ :=
        (Quot.sound (r := HyperellipticGlue zs) (a := .inl ⟨_, hm⟩) (b := .inr q)
          (show q.1.1⁻¹ * q.1.1 = 1 ∧ q.1.2 = q.1.2 * q.1.1⁻¹ * q.1.1 ^ 1 from
            ⟨inv_mul_cancel₀ hu, by field_simp⟩)).symm
      rw [hglue]
      exact phi_psi_ofAffine zs _

/-- The homeomorphism of the Riemann sphere onto `Σ̃` for two branch points. -/
def sphereHomeomorph : OnePoint ℂ ≃ₜ CompactHyperellipticCurve zs where
  toFun := phi zs
  invFun := psi zs
  left_inv := psi_phi zs
  right_inv := phi_psi zs
  continuous_toFun := continuous_phi zs
  continuous_invFun := continuous_psi zs

end HyperellipticOne

/-- For `n = 1` (two branch points) `Σ̃` is itself a sphere: it is homeomorphic to the Riemann
sphere `ℂ ∪ {∞}`. -/
theorem compactHyperellipticCurve_one_homeomorph (zs : Fin (2 * 1) ↪ ℂ) :
    Nonempty (CompactHyperellipticCurve zs ≃ₜ OnePoint ℂ) :=
  ⟨(HyperellipticOne.sphereHomeomorph zs).symm⟩

/-- The sheet involution exchanges the two points `(0, ±1)` of `Σ̃` over `z = ∞`. -/
theorem compactHyperellipticInvolution_ofInfinity_one {n : ℕ} (zs : Fin (2 * n) ↪ ℂ)
    (h : ((0 : ℂ), (1 : ℂ)) ∈ hyperellipticCurveAtInfinity zs)
    (h' : ((0 : ℂ), (-1 : ℂ)) ∈ hyperellipticCurveAtInfinity zs) :
    compactHyperellipticInvolution zs (.ofInfinity zs ⟨(0, 1), h⟩) =
      .ofInfinity zs ⟨(0, -1), h'⟩ := by
  refine dif_neg ?_
  rintro ⟨p, h1, -⟩
  exact zero_ne_one ((mul_zero p.1.1).symm.trans h1)

/-- A branch point `(z_i, 0)` lies on the affine chart. -/
theorem branchPoint_mem_hyperellipticCurve {n : ℕ} (zs : Fin (2 * n) ↪ ℂ) (i : Fin (2 * n)) :
    (zs i, (0 : ℂ)) ∈ hyperellipticCurve zs := by
  change (0 : ℂ) ^ 2 = ∏ j, (zs i - zs j)
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), zero_pow two_ne_zero]

/-- The projection `Σ̃ → ℂ ∪ {∞}` is invariant under the sheet involution: `t` exchanges the two
sheets over each point of the sphere. -/
theorem compactHyperellipticProjection_involution {n : ℕ} (zs : Fin (2 * n) ↪ ℂ)
    (x : CompactHyperellipticCurve zs) :
    compactHyperellipticProjection zs (compactHyperellipticInvolution zs x) =
      compactHyperellipticProjection zs x := by
  induction x using Quot.ind with | mk a => ?_
  rcases a with p | q
  · rfl
  · by_cases h : ∃ p, HyperellipticGlue zs (.inl p) (.inr q)
    · have hx : compactHyperellipticInvolution zs (Quot.mk _ (.inr q)) =
          .ofAffine zs (hyperellipticInvolution zs h.choose) := dif_pos h
      obtain ⟨h1, -⟩ : h.choose.1.1 * q.1.1 = 1 ∧ q.1.2 = h.choose.1.2 * q.1.1 ^ n :=
        h.choose_spec
      have hu : q.1.1 ≠ 0 := right_ne_zero_of_mul_eq_one h1
      rw [hx]
      change (h.choose.1.1 : OnePoint ℂ) =
        if q.1.1 = 0 then ∞ else ((q.1.1⁻¹ : ℂ) : OnePoint ℂ)
      rw [if_neg hu, eq_inv_of_mul_eq_one_left h1]
    · have hx : compactHyperellipticInvolution zs (Quot.mk _ (.inr q)) =
          .ofInfinity zs ⟨(q.1.1, -q.1.2), (neg_sq q.1.2).trans q.2⟩ := dif_neg h
      rw [hx]
      rfl

/-- The fibre of the projection `Σ̃ → ℂ ∪ {∞}` over a branch point `z_i` is the single point
`(z_i, 0)`: the double cover is branched there. -/
theorem compactHyperellipticProjection_eq_branchPoint_iff {n : ℕ} (zs : Fin (2 * n) ↪ ℂ)
    (i : Fin (2 * n)) (x : CompactHyperellipticCurve zs) :
    compactHyperellipticProjection zs x = (zs i : OnePoint ℂ) ↔
      x = .ofAffine zs ⟨(zs i, 0), branchPoint_mem_hyperellipticCurve zs i⟩ := by
  constructor
  · induction x using Quot.ind with | mk a => ?_
    rcases a with p | q
    · intro h
      have hz : p.1.1 = zs i := OnePoint.coe_injective h
      have hw : p.1.2 = 0 := by
        have hp : p.1.2 ^ 2 = ∏ j, (p.1.1 - zs j) := p.2
        rw [hz, Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)] at hp
        exact pow_eq_zero_iff two_ne_zero |>.1 hp
      change CompactHyperellipticCurve.ofAffine zs p = _
      congr 1
      exact Subtype.ext (Prod.ext hz hw)
    · intro h
      change (if q.1.1 = 0 then ∞ else ((q.1.1⁻¹ : ℂ) : OnePoint ℂ)) = _ at h
      by_cases hu : q.1.1 = 0
      · rw [if_pos hu] at h
        exact absurd h (OnePoint.infty_ne_coe _)
      · rw [if_neg hu] at h
        have hz : q.1.1⁻¹ = zs i := OnePoint.coe_injective h
        have hzu : zs i * q.1.1 = 1 := by rw [← hz]; exact inv_mul_cancel₀ hu
        have hv : q.1.2 = 0 := by
          have hq : q.1.2 ^ 2 = ∏ j, (1 - zs j * q.1.1) := q.2
          rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hzu, sub_self])] at hq
          exact pow_eq_zero_iff two_ne_zero |>.1 hq
        refine (Quot.sound (r := HyperellipticGlue zs)
          (a := .inl ⟨(zs i, 0), branchPoint_mem_hyperellipticCurve zs i⟩) (b := .inr q) ?_).symm
        exact ⟨hzu, by rw [hv, zero_mul]⟩
  · rintro rfl
    rfl

end Compact

/-- The forms `ω_i = Σ_j M_ij z^j dz / y` are normalized: `∮_{A_k} ω_i = Σ_j M_ij P_kj = δ_ki`. -/
theorem sum_hyperellipticNormalizingMatrix_mul {n : ℕ} (zs : Fin (2 * n) ↪ ℂ)
    (A : Fin (n - 1) → ℝ → hyperellipticCurve zs)
    (h : IsUnit (Matrix.of fun k j : Fin (n - 1) => hyperellipticMonomialPeriod zs j (A k)).det)
    (k i : Fin (n - 1)) :
    ∑ j, hyperellipticNormalizingMatrix zs A i j * hyperellipticMonomialPeriod zs j (A k) =
      if k = i then 1 else 0 := by
  have := congrFun (congrFun (Matrix.mul_nonsing_inv _ h) k) i
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  rw [← this]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hyperellipticNormalizingMatrix, Matrix.transpose_apply, Matrix.of_apply]
  ring

/-- The branch points `1, -1`. -/
def pmOne : Fin (2 * 1) ↪ ℂ :=
  ⟨fun i => if (i : ℕ) = 0 then 1 else -1, fun i j h => by
    have := i.isLt
    have := j.isLt
    apply Fin.ext
    dsimp only at h
    split_ifs at h with hi hj hj <;> norm_num at h <;> omega⟩

/-- The path `s ↦ (cosh (s + 1), sinh (s + 1))` on `w² = (z - 1)(z + 1)`. -/
def coshPath : ℝ → hyperellipticCurve pmOne := fun s =>
  ⟨(Complex.cosh (s + 1), Complex.sinh (s + 1)), by
    simp only [hyperellipticCurve, mem_ofPred_eq, prod_fin_two_mul_one, pmOne]
    norm_num
    linear_combination (-1 : ℂ) * Complex.cosh_sq_sub_sinh_sq ((s : ℂ) + 1)⟩

/-- Along `coshPath`, `∫ dz / w = ∫_0^1 1 ds = 1`. -/
theorem hyperellipticMonomialPeriod_coshPath :
    hyperellipticMonomialPeriod pmOne 0 coshPath = 1 := by
  have hd : ∀ t : ℝ, deriv (fun s : ℝ => (coshPath s).1.1) t = Complex.sinh ((t : ℂ) + 1) :=
    fun t => by
      have := (((hasDerivAt_id (t : ℂ)).add_const (1 : ℂ)).ccosh).comp_ofReal
      simpa only [coshPath, id_eq, mul_one] using this.deriv
  have hs : ∀ t ∈ uIcc (0 : ℝ) 1, Complex.sinh ((t : ℂ) + 1) ≠ 0 := fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    have : Complex.sinh ((t : ℂ) + 1) = (Real.sinh (t + 1) : ℂ) := by
      rw [Complex.ofReal_sinh, Complex.ofReal_add, Complex.ofReal_one]
    rw [this, ofReal_ne_zero]
    exact (Real.sinh_pos_iff.2 (by linarith [ht.1])).ne'
  rw [hyperellipticMonomialPeriod, intervalIntegral.integral_congr (g := fun _ => (1 : ℂ)) ?_]
  · simp only [intervalIntegral.integral_const, sub_zero, one_smul]
  · intro t ht
    dsimp only
    rw [hd]
    simp only [coshPath, pow_zero, one_div]
    exact inv_mul_cancel₀ (hs t ht)

/-- A constant path has zero monomial periods. -/
theorem hyperellipticMonomialPeriod_const {n : ℕ} (zs : Fin (2 * n) ↪ ℂ) (j : ℕ)
    (p : hyperellipticCurve zs) : hyperellipticMonomialPeriod zs j (fun _ => p) = 0 := by
  simp only [hyperellipticMonomialPeriod, deriv_const', mul_zero, intervalIntegral.integral_zero]

/-- For `n = 2` (genus one) and constant `A`-paths, `P = 0` is singular and `M` is Mathlib's junk
value `0`. -/
theorem hyperellipticNormalizingMatrix_const (zs : Fin (2 * 2) ↪ ℂ) (p : hyperellipticCurve zs) :
    hyperellipticNormalizingMatrix zs (fun _ _ => p) = 0 := by
  have h0 : (Matrix.of fun k j : Fin (2 - 1) =>
      hyperellipticMonomialPeriod zs j ((fun _ _ => p : Fin (2 - 1) → ℝ → _) k)) = 0 := by
    ext k j
    simp only [Matrix.of_apply, hyperellipticMonomialPeriod_const, Matrix.zero_apply]
  rw [hyperellipticNormalizingMatrix, h0, Matrix.inv_zero, Matrix.transpose_zero]

/-- In genus one (`n = 2`) `M` is the `1 × 1` matrix `(∮_A dz / y)⁻¹`, so `ω = M dz / y` has
`A`-period `1`. -/
theorem hyperellipticNormalizingMatrix_genus_one (zs : Fin (2 * 2) ↪ ℂ)
    (A : Fin (2 - 1) → ℝ → hyperellipticCurve zs) :
    hyperellipticNormalizingMatrix zs A 0 0 = (hyperellipticMonomialPeriod zs 0 (A 0))⁻¹ := by
  have : Subsingleton (Fin (2 - 1)) := inferInstanceAs (Subsingleton (Fin 1))
  rw [hyperellipticNormalizingMatrix, Matrix.transpose_apply, Matrix.inv_subsingleton,
    Matrix.diagonal_apply_eq, Ring.inverse_eq_inv', Matrix.of_apply]
  rfl

namespace PeriodMatrixSanity

/-- The intersection matrix `J = [[0, I₂], [-I₂, 0]]` of the genus-two surface in the canonical
homology basis `A₁, A₂, B₁, B₂`. -/
def genusTwoJ : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0]

/-- The intersection form `ω(v, w) = vᵀ J w = v₀ w₂ + v₁ w₃ - v₂ w₀ - v₃ w₁` of the genus-two
surface on `H₁(Σ₂; ℤ) = ℤ⁴`. -/
def genusTwoForm : (Fin 4 → ℤ) →+ (Fin 4 → ℤ) →+ ℤ :=
  AddMonoidHom.mk'
    (fun v => AddMonoidHom.mk' (fun w => v 0 * w 2 + v 1 * w 3 - v 2 * w 0 - v 3 * w 1)
      (fun w w' => by simp only [Pi.add_apply]; ring))
    (fun v v' => AddMonoidHom.ext fun w => by
      simp only [Pi.add_apply, AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]; ring)

/-- The `A`-cycles `A₁ = e₀`, `A₂ = e₁` of the genus-two surface. -/
def genusTwoA : Fin 2 → Fin 4 → ℤ := fun i => Pi.single (Fin.castAdd 2 i) 1

/-- The `B`-cycles `B₁ = e₂`, `B₂ = e₃` of the genus-two surface. -/
def genusTwoB : Fin 2 → Fin 4 → ℤ := fun i => Pi.single (Fin.natAdd 2 i) 1

/-- The family `A₁, A₂, B₁, B₂` is the standard basis `e₀, …, e₃` of `ℤ⁴`, reindexed along
`Fin 2 ⊕ Fin 2 ≃ Fin 4`. -/
theorem genusTwo_sumElim :
    Sum.elim genusTwoA genusTwoB =
      ⇑((Pi.basisFun ℤ (Fin 4)).reindex
        ((finSumFinEquiv (m := 2) (n := 2)).symm : Fin 4 ≃ Fin 2 ⊕ Fin 2)) := by
  rw [Module.Basis.coe_reindex, Equiv.symm_symm]
  funext x
  rcases x with i | i <;>
    simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Pi.basisFun_apply,
      genusTwoA, genusTwoB] <;> rfl

/-- The intersection form is `ω(v, w) = vᵀ J w`: its matrix in the standard basis is `J`. -/
theorem genusTwoForm_eq_mulVec (v w : Fin 4 → ℤ) :
    genusTwoForm v w = dotProduct v (Matrix.mulVec genusTwoJ w) := by
  simp [genusTwoForm, genusTwoJ, dotProduct, Matrix.mulVec, Fin.sum_univ_four] <;> ring

/-- The intersection form is skew-symmetric: `ω(v, w) = -ω(w, v)`. -/
theorem genusTwoForm_skew (v w : Fin 4 → ℤ) : genusTwoForm v w = -genusTwoForm w v := by
  simp only [genusTwoForm, AddMonoidHom.mk'_apply]
  ring

/-- The canonical homology basis `A₁, A₂, B₁, B₂` of the genus-two surface
(Dijkgraaf, Figure 11): `H₁(Σ₂; ℤ) = ℤ⁴` with the intersection form `vᵀ J w`,
`J = [[0, I₂], [-I₂, 0]]`, and `A_i · A_j = B_i · B_j = 0`, `A_i · B_j = δ_ij`. -/
theorem isSymplecticBasis_genusTwo : IsSymplecticBasis genusTwoForm genusTwoA genusTwoB := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [genusTwo_sumElim]
    exact Module.Basis.linearIndependent _
  · rw [genusTwo_sumElim]
    exact Module.Basis.span_eq _
  all_goals decide

/-- The intersection form `ω(v, w) = v₀ w₁ - v₁ w₀` of the torus on `H₁(T²; ℤ) = ℤ²`, the matrix
`J = [[0, 1], [-1, 0]]`. -/
def torusForm : (Fin 2 → ℤ) →+ (Fin 2 → ℤ) →+ ℤ :=
  AddMonoidHom.mk'
    (fun v => AddMonoidHom.mk' (fun w => v 0 * w 1 - v 1 * w 0)
      (fun w w' => by simp only [Pi.add_apply]; ring))
    (fun v v' => AddMonoidHom.ext fun w => by
      simp only [Pi.add_apply, AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]; ring)

/-- The `A`-cycle `A = e₀` of the torus. -/
def torusA : Fin 1 → Fin 2 → ℤ := fun i => Pi.single (Fin.castAdd 1 i) 1

/-- The `B`-cycle `B = e₁` of the torus. -/
def torusB : Fin 1 → Fin 2 → ℤ := fun i => Pi.single (Fin.natAdd 1 i) 1

/-- The family `A, B` is the standard basis `e₀, e₁` of `ℤ²`, reindexed along
`Fin 1 ⊕ Fin 1 ≃ Fin 2`. -/
theorem torus_sumElim :
    Sum.elim torusA torusB =
      ⇑((Pi.basisFun ℤ (Fin 2)).reindex
        ((finSumFinEquiv (m := 1) (n := 1)).symm : Fin 2 ≃ Fin 1 ⊕ Fin 1)) := by
  rw [Module.Basis.coe_reindex, Equiv.symm_symm]
  funext x
  rcases x with i | i <;>
    simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Pi.basisFun_apply,
      torusA, torusB] <;> rfl

/-- **Model** (second row, genus one). The canonical homology basis `A, B` of the torus
(Eynard–Orantin, Figure 2): `H₁(T²; ℤ) = ℤ²` with `A · B = 1`, `A · A = B · B = 0`. -/
theorem isSymplecticBasis_torus : IsSymplecticBasis torusForm torusA torusB := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [torus_sumElim]
    exact Module.Basis.linearIndependent _
  · rw [torus_sumElim]
    exact Module.Basis.span_eq _
  all_goals decide

end PeriodMatrixSanity

namespace PeriodMatrixSanity

/-- `riemannThetaChar τ a b z` is the source's theta function with characteristics
`ϑ[α; β](z | τ)`, `α = b/2`, `β = a/2`: the sum over the coset `ℤ^g + α ⊆ ℂ^g` of
`exp(iπ n·τ·n + 2πi n·(z + β))`.
Catalogue: qt-def-riemann-theta-function-with-characteristics. -/
theorem riemannThetaChar_agreement {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (a b : Fin g → ℤ)
    (z : Fin g → ℂ) :
    riemannThetaChar τ a b z =
      ∑' n : Set.range (fun m : Fin g → ℤ => fun i => (m i : ℂ) + (b i : ℂ) / 2),
        cexp (π * I * dotProduct (n : Fin g → ℂ) (τ.mulVec n) +
          2 * π * I * dotProduct (n : Fin g → ℂ) (z + fun i => (a i : ℂ) / 2)) := by
  have hinj : Function.Injective fun m : Fin g → ℤ => fun i => (m i : ℂ) + (b i : ℂ) / 2 := by
    intro m m' h
    funext i
    exact_mod_cast add_right_cancel (congrFun h i)
  rw [tsum_range (fun n : Fin g → ℂ => cexp (π * I * dotProduct n (τ.mulVec n) +
    2 * π * I * dotProduct n (z + fun i => (a i : ℂ) / 2))) hinj]
  unfold riemannThetaChar
  refine tsum_congr fun m => ?_
  congr 1
  simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Finset.mul_sum, mul_assoc]

end PeriodMatrixSanity
