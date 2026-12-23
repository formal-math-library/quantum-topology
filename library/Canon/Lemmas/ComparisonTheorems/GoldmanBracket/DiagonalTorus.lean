/-
Cocycles of the fundamental group of the flat torus twisted by diagonal matrices.
-/
import Canon.CharacterVariety.GoldmanBracket.TangentSpace
import Canon.LinearAlgebra.BilinearForm.PoissonBracket
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.Differential
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.TraceForm
import Canon.Lemmas.CharacterVariety.TorusCrossing
import Canon.Lemmas.StatementNotions.PairingForm.FlatTorus
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Diagonal cocycles on the flat torus

The representation of the fundamental group of the flat torus that sends the meridian and the
longitude to `diag (2, 1/2)` acts on `sl₂(ℂ)` by conjugation.  The first cohomology consists of the
classes of diagonal cocycles, which are velocities of curves of diagonal representations.  Their cup
product on the fundamental class is a determinant.

## Main results

* `ComparisonTheorems.GoldmanBracket.DiagonalTorus.sum_mul`: the fundamental class of the torus on the
  product of two additive functions.
* `ComparisonTheorems.GoldmanBracket.DiagonalTorus.exists_H1π_eq`: the first cohomology.
* `ComparisonTheorems.GoldmanBracket.DiagonalTorus.exists_tangent`: the tangent vectors.
* `ComparisonTheorems.GoldmanBracket.DiagonalTorus.sum_diagCocycle`: the cup product.
* `ComparisonTheorems.GoldmanBracket.DiagonalTorus.isPoissonBracket_iff`: Poisson brackets.
-/

open CharacterVariety Goldman LieAlgebra.SpecialLinear Manifold Matrix groupCohomology
open Manifold.FlatTorus StatementNotions.FlatTorusQuotient TorusCrossing
open scoped Matrix.Norms.Operator

noncomputable section

namespace ComparisonTheorems.GoldmanBracket

namespace DiagonalTorus

attribute [local instance 100] LieRing.ofAssociativeRing

section Winding

/-- The winding number of a loop in the direction `i`. -/
def turns (i : Fin 2) (γ : FundamentalGroup (FlatTorus 2) 0) : ℂ :=
  ((windingEquiv 2 γ i).toAdd : ℤ)

/-- Winding numbers are additive. -/
theorem turns_mul (i : Fin 2) (γ δ : FundamentalGroup (FlatTorus 2) 0) :
    turns i (γ * δ) = turns i γ + turns i δ := by
  rw [turns, map_mul, Pi.mul_apply, toAdd_mul, Int.cast_add]
  rfl

/-- The winding numbers of a line through the origin. -/
theorem windingEquiv_line (m n : ℤ) (i : Fin 2) :
    windingEquiv 2 (based ⟨(Torus.line m n 0).curve, (Torus.line m n 0).curve.contMDiff.continuous⟩
      (line_one m n)) i = Multiplicative.ofAdd (![m, n] i) := by
  refine windingEquiv_based _ _ ⟨fun u => (u : ℝ) • Torus.vec m n, by fun_prop⟩ (fun u => ?_) m n
    (by simp) i
  refine ((Torus.line m n 0).curve_exp _).trans ?_
  simp [Torus.line, Real.pi_ne_zero]

/-- The winding numbers of the meridian and the longitude. -/
theorem turns_meridian_longitude : (turns 0 meridianElt = 1 ∧ turns 1 meridianElt = 0) ∧
    turns 0 longitudeElt = 0 ∧ turns 1 longitudeElt = 1 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [turns, windingEquiv_line] <;> simp

/-- An additive function on the loops by its values at the meridian and the longitude. -/
theorem eq_turns {f : FundamentalGroup (FlatTorus 2) 0 → ℂ} (hf : ∀ γ δ, f (γ * δ) = f γ + f δ)
    (γ : FundamentalGroup (FlatTorus 2) 0) :
    f γ = turns 0 γ * f meridianElt + turns 1 γ * f longitudeElt := by
  let F : Additive (FundamentalGroup (FlatTorus 2) 0) →+ ℂ :=
    AddMonoidHom.mk' (fun a => f a.toMul) fun a b => hf _ _
  have h : γ = meridianElt ^ (windingEquiv 2 γ 0).toAdd *
      longitudeElt ^ (windingEquiv 2 γ 1).toAdd :=
    (windingEquiv 2).injective (funext fun i => by
      rw [map_mul, map_zpow, map_zpow, Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, windingEquiv_line,
        windingEquiv_line]
      refine Multiplicative.toAdd.injective ?_
      fin_cases i <;> simp)
  have h1 : F (Additive.ofMul γ) = _ := congrArg (fun δ => F (Additive.ofMul δ)) h
  rw [ofMul_mul, ofMul_zpow, ofMul_zpow, map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
    at h1
  exact h1

variable {z : (FundamentalGroup (FlatTorus 2) 0)ᵐᵒᵖ × (FundamentalGroup (FlatTorus 2) 0)ᵐᵒᵖ →₀ ℤ}
  (hz : IsFundamentalGroupCycle (FlatTorus.orientation 2) 0 z)

include hz in
/-- **The fundamental class of the torus** takes on the product of two additive functions the value
of their determinant at the meridian and the longitude. -/
theorem sum_mul {f h : FundamentalGroup (FlatTorus 2) 0 → ℂ} (hf : ∀ γ δ, f (γ * δ) = f γ + f δ)
    (hh : ∀ γ δ, h (γ * δ) = h γ + h δ) :
    (z.sum fun ab n => n • (f ab.1.unop⁻¹ * h ab.2.unop⁻¹)) =
      f meridianElt * h longitudeElt - f longitudeElt * h meridianElt := by
  set a := f meridianElt
  set b := f longitudeElt
  set a' := h meridianElt
  set b' := h longitudeElt
  let k (γ : FundamentalGroup (FlatTorus 2) 0) : ℂ := -(a * a' / 2 * turns 0 γ ^ 2 +
    b * b' / 2 * turns 1 γ ^ 2 + b * a' * turns 0 γ * turns 1 γ)
  have h0 := hz.linearCombination_coboundary (FlatTorus.orientation 2)
    Surface.flatTorusClosedOriented.isOfType fun γ => k γ.unop
  have h1 := congrArg (fun q : ℝ => (q : ℂ)) (linearCombination_winding hz)
  have hinv : ∀ i γ, turns i γ⁻¹ = -turns i γ := fun i γ => by
    rw [turns, map_inv, Pi.inv_apply, toAdd_inv, Int.cast_neg]
    rfl
  have hk : ∀ ab : (FundamentalGroup (FlatTorus 2) 0)ᵐᵒᵖ × (FundamentalGroup (FlatTorus 2) 0)ᵐᵒᵖ,
      f ab.1.unop⁻¹ * h ab.2.unop⁻¹ = (a * b' - b * a') * (turns 0 ab.1.unop * turns 1 ab.2.unop) +
        (k ab.1.unop + k ab.2.unop - k (ab.1 * ab.2).unop) := fun ab => by
    rw [eq_turns hf, eq_turns hh]
    simp only [k, hinv, MulOpposite.unop_mul, turns_mul]
    ring
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, winding, zsmul_eq_mul] at h0 h1
  push_cast at h1
  simp only [Finsupp.sum, hk, zsmul_eq_mul, mul_add, Finset.sum_add_distrib, h0, add_zero,
    mul_left_comm _ (a * b' - b * a'), ← Finset.mul_sum]
  exact (congrArg ((a * b' - b * a') * ·) h1).trans (mul_one _)

end Winding

section Diagonal

/-- The first diagonal entry of the diagonal representation. -/
def scale : FundamentalGroup (FlatTorus 2) 0 →* ℂˣ :=
  (zpowersHom ℂˣ (Units.mk0 2 two_ne_zero)).comp
    ((Pi.evalMonoidHom (fun _ : Fin 2 => Multiplicative ℤ) 0 *
      Pi.evalMonoidHom (fun _ : Fin 2 => Multiplicative ℤ) 1).comp (windingEquiv 2).toMonoidHom)

/-- The matrix of the diagonal representation. -/
theorem coe_sumRep (γ : FundamentalGroup (FlatTorus 2) 0) :
    (sumRep γ).1 = !![(scale γ : ℂ), 0; 0, (scale γ : ℂ)⁻¹] := by
  show !![(scale γ : ℂ), 0; 0, ((scale γ)⁻¹ : ℂˣ)] = _
  rw [Units.val_inv_eq_inv_val]

/-- Conjugation by the diagonal representation, entry by entry. -/
theorem coe_adjoint_sumRep (γ : FundamentalGroup (FlatTorus 2) 0) (X : sl (Fin 2) ℂ) :
    (adjoint (sumRep γ) X).1 = !![X.1 0 0, (scale γ : ℂ) ^ 2 * X.1 0 1;
      (scale γ : ℂ)⁻¹ ^ 2 * X.1 1 0, X.1 1 1] := by
  have h : (sumRep γ)⁻¹.1 = !![(scale γ : ℂ)⁻¹, 0; 0, (scale γ : ℂ)] := by
    refine (Matrix.SpecialLinearGroup.coe_inv (sumRep γ)).trans ?_
    rw [coe_sumRep, adjugate_fin_two]
    simp
  show (sumRep γ).1 * X.1 * (sumRep γ)⁻¹.1 = _
  rw [coe_sumRep, h, eta_fin_two X.1]
  have h0 := (scale γ).ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp

/-- The first diagonal entry is `2` at the meridian and at the longitude. -/
theorem scale_meridian_longitude :
    (scale meridianElt : ℂ) = 2 ∧ (scale longitudeElt : ℂ) = 2 := by
  constructor <;>
  · simp only [scale, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.mul_apply,
      Pi.evalMonoidHom_apply, windingEquiv_line]
    simp [zpowersHom_apply]

/-- The matrix `diag (1, -1)`. -/
def weight : sl (Fin 2) ℂ := ⟨!![1, 0; 0, -1], by
  show Matrix.trace !![(1 : ℂ), 0; 0, -1] = 0
  simp [trace_fin_two]⟩

/-- The matrix `diag (1, -1)` is invariant under the adjoint representation. -/
theorem adjoint_sumRep_weight (γ : FundamentalGroup (FlatTorus 2) 0) :
    adjoint (sumRep γ) weight = weight := by
  refine Subtype.ext ((coe_adjoint_sumRep γ weight).trans ?_)
  simp [weight]

/-- The diagonal cocycle with the values `a` and `b` at the meridian and the longitude. -/
def diagCocycle (a b : ℂ) : cocycles₁ (Rep.of (adjoint.comp sumRep)) :=
  ⟨fun γ => (turns 0 γ * a + turns 1 γ * b) • weight, (mem_cocycles₁_iff _).2 fun γ δ => by
    show (turns 0 (γ * δ) * a + turns 1 (γ * δ) * b) • weight =
      adjoint (sumRep γ) ((turns 0 δ * a + turns 1 δ * b) • weight) +
        (turns 0 γ * a + turns 1 γ * b) • weight
    rw [map_smul, adjoint_sumRep_weight, ← add_smul, turns_mul, turns_mul]
    congr 1
    ring⟩

/-- **The first cohomology** consists of the classes of diagonal cocycles. -/
theorem exists_H1π_eq (y : H1 (Rep.of (adjoint.comp sumRep))) :
    ∃ a b, y = H1π _ (diagCocycle a b) := by
  refine H1_induction_on y fun v => ?_
  have hv : ∀ γ δ, (v (γ * δ)).1 = (adjoint (sumRep γ) (v δ)).1 + (v γ).1 := fun γ δ =>
    congrArg Subtype.val ((mem_cocycles₁_iff _).1 v.2 γ δ)
  simp only [coe_adjoint_sumRep] at hv
  have hent : ∀ i j γ δ, (v (γ * δ)).1 i j = !![(v δ).1 0 0, (scale γ : ℂ) ^ 2 * (v δ).1 0 1;
      (scale γ : ℂ)⁻¹ ^ 2 * (v δ).1 1 0, (v δ).1 1 1] i j + (v γ).1 i j := fun i j γ δ =>
    congrFun (congrFun (hv γ δ) i) j
  have hcomm : ∀ γ δ : FundamentalGroup (FlatTorus 2) 0, γ * δ = δ * γ := fun γ δ =>
    (windingEquiv 2).injective (by rw [map_mul, map_mul, mul_comm])
  obtain ⟨hs, -⟩ := scale_meridian_longitude
  let X : sl (Fin 2) ℂ := ⟨!![0, (v meridianElt).1 0 1 / 3; -4 / 3 * (v meridianElt).1 1 0, 0], by
    simp [LieAlgebra.SpecialLinear.sl]⟩
  refine ⟨(v meridianElt).1 0 0, (v longitudeElt).1 0 0, ?_⟩
  rw [← sub_eq_zero, ← map_sub, H1π_eq_zero_iff]
  refine ⟨X, funext fun γ => Subtype.ext ?_⟩
  have h0 := eq_turns (f := fun γ => (v γ).1 0 0) (fun γ δ => (hent 0 0 γ δ).trans (add_comm _ _)) γ
  have h1 := (hent 0 1 γ meridianElt).symm.trans
    ((congrArg (fun δ => (v δ).1 0 1) (hcomm γ meridianElt)).trans (hent 0 1 meridianElt γ))
  have h2 := (hent 1 0 γ meridianElt).symm.trans
    ((congrArg (fun δ => (v δ).1 1 0) (hcomm γ meridianElt)).trans (hent 1 0 meridianElt γ))
  have h3 : (v γ).1 0 0 + (v γ).1 1 1 = 0 := (trace_fin_two _).symm.trans (v γ).2
  rw [hs] at h1 h2
  show (adjoint (sumRep γ) X).1 - X.1 = (v γ).1 -
    (turns 0 γ * (v meridianElt).1 0 0 + turns 1 γ * (v longitudeElt).1 0 0) • !![1, 0; 0, -1]
  rw [coe_adjoint_sumRep, ← h0, eta_fin_two (v γ).1]
  simp only [X]
  ext i j
  fin_cases i <;> fin_cases j <;> simp at h1 h2 ⊢
  · linear_combination h1 / 3
  · linear_combination -4 / 3 * h2
  · linear_combination -h3

/-- **Diagonal cocycles are velocities** of curves of diagonal representations: every one belongs to
a tangent vector of the space of representations. -/
theorem exists_tangent (a b : ℂ) :
    ∃ D : tangentSpace (coordinateRing (FundamentalGroup (FlatTorus 2) 0)) Set.univ sumRep,
      ∀ γ i j (f : coordinateRing _), (∀ σ, f.1 σ = (σ γ).1 i j) →
        D.1 f = ((diagCocycle a b γ).1 * (sumRep γ).1) i j := by
  let l : FundamentalGroup (FlatTorus 2) 0 → ℂ := fun γ => turns 0 γ * a + turns 1 γ * b
  have hl : ∀ γ δ, l (γ * δ) = l γ + l δ := fun γ δ => by
    simp only [l, turns_mul]
    ring
  have hl1 : l 1 = 0 := by
    have h := hl 1 1
    rw [mul_one] at h
    exact left_eq_add.1 h
  let e : ℂ → FundamentalGroup (FlatTorus 2) 0 →* ℂˣ := fun t => MonoidHom.toHomUnits
    { toFun := fun γ => Complex.exp (t * l γ)
      map_one' := by rw [hl1, mul_zero, Complex.exp_zero]
      map_mul' := fun γ δ => by rw [← Complex.exp_add, hl, mul_add] }
  have hcoe : ∀ t γ, (sl2DiagHom.comp (scale * e t) γ).1 =
      !![(scale γ : ℂ) * Complex.exp (t * l γ), 0;
        0, (scale γ : ℂ)⁻¹ * Complex.exp (-(t * l γ))] := fun t γ => by
    show !![((scale γ * e t γ : ℂˣ) : ℂ), 0; 0, ((scale γ * e t γ)⁻¹ : ℂˣ)] = _
    rw [Units.val_inv_eq_inv_val, Units.val_mul, _root_.mul_inv, Complex.exp_neg]
    rfl
  have h0 : sl2DiagHom.comp (scale * e 0) = sumRep := MonoidHom.ext fun γ => Subtype.ext <| by
    rw [hcoe, coe_sumRep]
    simp
  have hd : ∀ γ, HasDerivAt (fun t => (sl2DiagHom.comp (scale * e t) γ).1)
      ((diagCocycle a b γ).1 * (sumRep γ).1) 0 := fun γ => by
    have h1 : HasDerivAt (fun t : ℂ => t * l γ) (l γ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const (l γ)
    have h2 := ((h1.cexp.const_mul (scale γ : ℂ)).smul_const !![(1 : ℂ), 0; 0, 0]).add
      ((h1.neg.cexp.const_mul (scale γ : ℂ)⁻¹).smul_const !![(0 : ℂ), 0; 0, 1])
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
    · show _ = (l γ • !![(1 : ℂ), 0; 0, -1]) * (sumRep γ).1
      rw [coe_sumRep]
      simp [mul_comm]
    · refine (hcoe t γ).trans ?_
      simp
  obtain ⟨D, hD⟩ := exists_tangent_of_curve h0 hd
  refine ⟨D, fun γ i j f hf => (hD f).unique ?_⟩
  simp only [hf]
  exact (entryLinearMap ℂ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℂ) (hd γ)

/-- **The cup product of diagonal cocycles** for the form `c tr (X Y)`. -/
theorem sum_diagCocycle
    {z : (FundamentalGroup (FlatTorus 2) 0)ᵐᵒᵖ × (FundamentalGroup (FlatTorus 2) 0)ᵐᵒᵖ →₀ ℤ}
    (hz : IsFundamentalGroupCycle (FlatTorus.orientation 2) 0 z) (c a b a' b' : ℂ) :
    (z.sum fun ab n => n • (c • LieModule.traceForm ℂ (sl (Fin 2) ℂ) (Fin 2 → ℂ))
      (diagCocycle a b ab.1.unop⁻¹)
        (adjoint (sumRep ab.1.unop⁻¹) (diagCocycle a' b' ab.2.unop⁻¹))) =
      2 * c * (a * b' - b * a') := by
  have h := sum_mul hz (f := fun γ => turns 0 γ * a + turns 1 γ * b)
    (h := fun γ => turns 0 γ * a' + turns 1 γ * b') (fun γ δ => by simp only [turns_mul]; ring)
    fun γ δ => by simp only [turns_mul]; ring
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := turns_meridian_longitude
  simp only [h1, h2, h3, h4, one_mul, zero_mul, zero_add, add_zero] at h
  rw [← h, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun ab _ => ?_
  have hW : Matrix.trace (weight.1 * weight.1) = 2 := by
    show Matrix.trace (!![(1 : ℂ), 0; 0, -1] * !![1, 0; 0, -1]) = 2
    norm_num [trace_fin_two]
  have key : ∀ x y : ℂ, (c • LieModule.traceForm ℂ (sl (Fin 2) ℂ) (Fin 2 → ℂ)) (x • weight)
      (adjoint (sumRep ab.1.unop⁻¹) (y • weight)) = 2 * c * (x * y) := fun x y => by
    rw [map_smul (adjoint _), adjoint_sumRep_weight, smul_traceForm_apply]
    show c * Matrix.trace ((x • weight.1) * (y • weight.1)) = _
    rw [smul_mul_smul_comm, trace_smul, hW, smul_eq_mul]
    ring
  rw [mul_smul_comm]
  exact congrArg (z ab • ·) (key _ _)

end Diagonal

/-- **Poisson brackets on the first cohomology**, for a multiple of the determinant. -/
theorem isPoissonBracket_iff {Ω : LinearMap.BilinForm ℂ (H1 (Rep.of (adjoint.comp sumRep)))}
    {df dh : H1 (Rep.of (adjoint.comp sumRep)) →ₗ[ℂ] ℂ} {κ p p' q q' : ℂ} (hκ : κ ≠ 0)
    (hΩ : ∀ a b a' b', Ω (H1π _ (diagCocycle a b)) (H1π _ (diagCocycle a' b')) =
      κ * (a * b' - b * a'))
    (hf : ∀ a b, df (H1π _ (diagCocycle a b)) = p * a + p' * b)
    (hh : ∀ a b, dh (H1π _ (diagCocycle a b)) = q * a + q' * b) (r : ℂ) :
    Ω.IsPoissonBracket df dh r ↔ r = κ⁻¹ * (p * q' - p' * q) := by
  have hX : ∀ Y, Ω (H1π _ (diagCocycle (κ⁻¹ * q') (-(κ⁻¹ * q)))) Y = dh Y := fun Y => by
    obtain ⟨a, b, rfl⟩ := exists_H1π_eq Y
    rw [hΩ, hh]
    field_simp
    ring
  have hn : ∀ y, (∀ Y, Ω y Y = 0) → y = 0 := fun y hy => by
    obtain ⟨a, b, rfl⟩ := exists_H1π_eq y
    have h1 := hy (H1π _ (diagCocycle 0 1))
    have h2 := hy (H1π _ (diagCocycle 1 0))
    rw [hΩ] at h1 h2
    obtain rfl : a = 0 := by simpa [hκ] using h1
    obtain rfl : b = 0 := by simpa [hκ] using h2
    refine (congrArg (H1π _) (Subtype.ext (funext fun γ => ?_))).trans (map_zero _)
    show (turns 0 γ * 0 + turns 1 γ * 0) • weight = 0
    rw [mul_zero, mul_zero, add_zero, zero_smul]
  have halt : Ω.IsAlt := fun y => by
    obtain ⟨a, b, rfl⟩ := exists_H1π_eq y
    rw [hΩ]
    ring
  have hr : df (H1π _ (diagCocycle (κ⁻¹ * q') (-(κ⁻¹ * q)))) = κ⁻¹ * (p * q' - p' * q) := by
    rw [hf]
    ring
  constructor
  · rintro ⟨-, -, X, hX', rfl⟩
    rw [← hr, sub_eq_zero.1 (hn (X - H1π _ (diagCocycle (κ⁻¹ * q') (-(κ⁻¹ * q)))) fun Y => by
      rw [map_sub, LinearMap.sub_apply, hX', hX, sub_self])]
  · rintro rfl
    exact ⟨halt, ⟨hn, fun y hy => hn y fun Y => by rw [← halt.neg_eq, hy, neg_zero]⟩, _, hX, hr⟩

end DiagonalTorus

end ComparisonTheorems.GoldmanBracket

end
