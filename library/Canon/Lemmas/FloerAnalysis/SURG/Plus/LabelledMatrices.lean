/-
The operators of the loops and the products of labelled sums.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.WeightedValues
import Mathlib.Algebra.Group.Int.Even
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Operators and labels of weighted sums

The derivatives of the disc sums along functionals of the points are operators on the complexes.
By the square of the disc sums they commute with the differential, and with one another when the
differential vanishes; by the chain map identity they pass through triangle sums.  Labelled sums
are elements of a monoid algebra over the pairs of integers, whose products have simple
coefficients when the labels of the factors lie on lines.

## Main definitions

* `FloerAnalysis.Weighted.loopOperator`: the derivative of the disc sums along a functional.
* `FloerAnalysis.Weighted.labelledTriangles`: the labelled triangle sums.

## Main results

* `FloerAnalysis.Weighted.loopOperator_comm_discSum`, `FloerAnalysis.Weighted.loopOperator_comm`:
  the commutations.
* `FloerAnalysis.Weighted.coeff_mul_of_lines`, `FloerAnalysis.Weighted.coeff_mul_of_axes`: the
  coefficients of products.
-/

open scoped Manifold ContDiff
open Function HeegaardFloer HeegaardFloer.CurveFamily Set

noncomputable section

namespace FloerAnalysis.Weighted

/-! ### Products with labels on lines -/

section Labels

variable {R : Type*} [CommRing R] {x y : AddMonoidAlgebra R (ℤ × ℤ)}

/-- Labels on two transversal lines give one product for each label of the right parity. -/
theorem coeff_mul_of_lines {a b : ℤ} (hx : ∀ p, x.coeff p ≠ 0 → p.1 - p.2 = a)
    (hy : ∀ p, y.coeff p ≠ 0 → p.1 + p.2 = b) (k l : ℤ) :
    (x * y).coeff (k, l) = if Even (k + l - a - b) then
      x.coeff ((k + l + a - b) / 2, (k + l - a - b) / 2) *
        y.coeff ((k - l - a + b) / 2, (l - k + a + b) / 2) else 0 := by
  classical
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  simp only [Finsupp.sum]
  split_ifs with he
  · obtain ⟨r, hr⟩ := he
    rw [show (k + l + a - b) / 2 = r + a by omega, show (k + l - a - b) / 2 = r by omega,
      show (k - l - a + b) / 2 = k - r - a by omega, show (l - k + a + b) / 2 = l - r by omega]
    rw [Finset.sum_eq_single (r + a, r)]
    · rw [Finset.sum_eq_single (k - r - a, l - r)]
      · rw [if_pos (Prod.ext (show r + a + (k - r - a) = k by ring) (show r + (l - r) = l by ring))]
      · intro q _ hne
        exact if_neg fun e => hne (Prod.ext (by
          have := congrArg Prod.fst e
          simp only [Prod.fst_add] at this
          omega) (by
          have := congrArg Prod.snd e
          simp only [Prod.snd_add] at this
          omega))
      · intro h
        simp [Finsupp.notMem_support_iff.1 h]
    · intro p hp hne
      refine Finset.sum_eq_zero fun q hq => if_neg fun e => hne ?_
      have h₁ := hx p (Finsupp.mem_support_iff.1 hp)
      have h₂ := hy q (Finsupp.mem_support_iff.1 hq)
      have e₁ := congrArg Prod.fst e
      have e₂ := congrArg Prod.snd e
      simp only [Prod.fst_add, Prod.snd_add] at e₁ e₂
      exact Prod.ext (show p.1 = r + a by omega) (show p.2 = r by omega)
    · intro h
      simp [Finsupp.notMem_support_iff.1 h]
  · refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => if_neg fun e => he ?_
    have h₁ := hx p (Finsupp.mem_support_iff.1 hp)
    have h₂ := hy q (Finsupp.mem_support_iff.1 hq)
    have e₁ := congrArg Prod.fst e
    have e₂ := congrArg Prod.snd e
    simp only [Prod.fst_add, Prod.snd_add] at e₁ e₂
    exact ⟨p.2, by omega⟩

/-- Labels on the two axes give one product for each label. -/
theorem coeff_mul_of_axes (hx : ∀ p, x.coeff p ≠ 0 → p.2 = 0)
    (hy : ∀ p, y.coeff p ≠ 0 → p.1 = 0) (k l : ℤ) :
    (x * y).coeff (k, l) = x.coeff (k, 0) * y.coeff (0, l) := by
  classical
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  simp only [Finsupp.sum]
  rw [Finset.sum_eq_single (k, 0)]
  · rw [Finset.sum_eq_single (0, l)]
    · rw [if_pos (by simp)]
    · intro q _ hne
      exact if_neg fun e => hne (by simpa [Prod.ext_iff] using e)
    · intro h
      simp [Finsupp.notMem_support_iff.1 h]
  · intro p hp hne
    refine Finset.sum_eq_zero fun q hq => if_neg fun e => hne ?_
    have h₁ := hx p (Finsupp.mem_support_iff.1 hp)
    have h₂ := hy q (Finsupp.mem_support_iff.1 hq)
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, h₁, h₂, add_zero] at e ⊢
    exact ⟨e.1, trivial⟩
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]

/-- Multiplying by a scalar of label zero keeps the labels. -/
theorem coeff_mul_single_zero (r : R) (p : ℤ × ℤ) :
    (x * AddMonoidAlgebra.single 0 r).coeff p = x.coeff p * r :=
  AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul p fun _ _ => by simp

/-- A coefficient of a sum of finite support. -/
theorem coeff_finsum {T M : Type*} {f : T → AddMonoidAlgebra R M} (hf : (support f).Finite)
    (p : M) : (∑ᶠ t, f t).coeff p = ∑ᶠ t, (f t).coeff p :=
  (AddMonoidHom.comp (Finsupp.applyAddHom p) (AddMonoidHomClass.toAddMonoidHom
    (AddMonoidAlgebra.coeffAddEquiv : AddMonoidAlgebra R M ≃+ (M →₀ R)))).map_finsum hf

end Labels

/-! ### Sums of derived weights -/

variable {Λ : Type*} [CommRing Λ] {l : ℕ} {u : Fin l → Λ}

/-- The two components of a sum of derived values. -/
theorem fst_snd_finsum {T : Type*} {g : T → Fin l →₀ ℕ} (a : Fin l → Λ)
    (h : (support fun t => weight u (g t)).Finite) :
    (∑ᶠ t, weight (derivedValue u a) (g t)).fst = ∑ᶠ t, weight u (g t) ∧
      (∑ᶠ t, weight (derivedValue u a) (g t)).snd = ∑ᶠ t, derivedWeight u a (g t) := by
  have hf : (support fun t => weight (derivedValue u a) (g t)).Finite :=
    finite_support_of_values (fun _ => weight_derivedValue_eq_zero u a) h
  constructor
  · refine ((TrivSqZeroExt.fstHom Λ Λ Λ).toLinearMap.toAddMonoidHom.map_finsum hf).trans ?_
    exact finsum_congr fun t => by simp [weight_derivedValue]
  · refine ((TrivSqZeroExt.sndHom Λ Λ).toAddMonoidHom.map_finsum hf).trans ?_
    exact finsum_congr fun t => by simp [weight_derivedValue]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β γ : Fin d → Circle → S} {w : Fin l → S}
  {J Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

variable (u α β w J) in
/-- The derivative of the disc sums along a functional: the operator of a loop. -/
def loopOperator (a : Fin l → Λ) : Matrix (Degeneration.Gen α β) (Degeneration.Gen α β) Λ :=
  Matrix.of fun x y => ∑ᶠ t : Degeneration.Disc α β J x y,
    derivedWeight u a (Degeneration.exponent α β w t.1.1)

/-- The disc sums of derived values. -/
theorem discSum_derivedValue (a : Fin l → Λ) (x y : Degeneration.Gen α β)
    (h : (support (discWeight u α β w J (x := x) (y := y))).Finite) :
    (discSum (derivedValue u a) α β w J x y).fst = discSum u α β w J x y ∧
      (discSum (derivedValue u a) α β w J x y).snd = loopOperator u α β w J a x y :=
  fst_snd_finsum a h

variable (u α β γ w K) in
/-- The derivative of the triangle sums along a functional. -/
def derivedTriangleSum (a : Fin l → Λ) (x : Degeneration.Gen α β) (y : Degeneration.Gen β γ)
    (v : Degeneration.Gen α γ) : Λ :=
  ∑ᶠ t : Triangle α β γ K x y v, derivedWeight u a (triangleExponent α β γ w t.1.1)

/-- The triangle sums of derived values. -/
theorem triangleSum_derivedValue (a : Fin l → Λ) (x : Degeneration.Gen α β)
    (y : Degeneration.Gen β γ) (v : Degeneration.Gen α γ)
    (h : (support (triangleWeight u α β γ w K (x := x) (y := y) (v := v))).Finite) :
    (triangleSum (derivedValue u a) α β γ w K x y v).fst = triangleSum u α β γ w K x y v ∧
      (triangleSum (derivedValue u a) α β γ w K x y v).snd =
        derivedTriangleSum u α β γ w K a x y v :=
  fst_snd_finsum a h

variable [Algebra (ZMod 2) Λ]

/-- **The loop operators commute with the differential.** -/
theorem loopOperator_comm_discSum (hα : IsCurveFamily α) (hβ : IsCurveFamily β)
    (hαβ : Crosses α β) [Fintype (Degeneration.Gen α β)] (h : DiscEnds u α β w J) (a : Fin l → Λ) :
    Matrix.of (discSum u α β w J) * loopOperator u α β w J a =
      loopOperator u α β w J a * Matrix.of (discSum u α β w J) := by
  rcases subsingleton_or_nontrivial Λ with hΛ | hΛ
  · exact Subsingleton.elim _ _
  have : CharP Λ 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) Λ).injective 2
  ext x z
  have key := congrArg TrivSqZeroExt.snd (sum_discSum_mul_discSum hα hβ hαβ
    (h.of_values fun _ => weight_derivedValue_eq_zero u a) x z)
  have hxy := fun y => discSum_derivedValue (J := J) a x y (h.finite x y)
  have hyz := fun y => discSum_derivedValue (J := J) a y z (h.finite y z)
  simp only [TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_zero, TrivSqZeroExt.snd_mul, hxy, hyz,
    smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, Finset.sum_add_distrib] at key
  simpa [Matrix.mul_apply] using CharTwo.add_eq_zero.1 key

/-- **The loop operators of two functionals commute** when the differential vanishes. -/
theorem loopOperator_comm (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hαβ : Crosses α β)
    [Fintype (Degeneration.Gen α β)] (h : DiscEnds u α β w J)
    (hD : ∀ x y, discSum u α β w J x y = 0) (a b : Fin l → Λ) :
    loopOperator u α β w J a * loopOperator u α β w J b =
      loopOperator u α β w J b * loopOperator u α β w J a := by
  set b' : Fin l → DualNumber Λ := fun i => TrivSqZeroExt.inl (b i)
  set u' := derivedValue u a
  have h' := h.of_values fun _ => weight_derivedValue_eq_zero u a
  have key := loopOperator_comm_discSum hα hβ hαβ h' b'
  ext x z
  have e := congrArg TrivSqZeroExt.snd (congrFun₂ key x z)
  have hfst : ∀ x y, (loopOperator u' α β w J b' x y).fst = loopOperator u α β w J b x y := by
    intro x y
    have hf : (support fun t : Degeneration.Disc α β J x y =>
        derivedWeight u' b' (Degeneration.exponent α β w t.1.1)).Finite :=
      (h.finite x y).subset fun t ht h0 => ht (by
        simp only [derivedWeight, u', weight_derivedValue_eq_zero u a h0, zero_mul])
    refine ((TrivSqZeroExt.fstHom Λ Λ Λ).toLinearMap.toAddMonoidHom.map_finsum hf).trans ?_
    exact finsum_congr fun t => by
      simp [derivedWeight, u', b', weight_derivedValue, TrivSqZeroExt.fst_sum]
  have hd := fun x y => discSum_derivedValue (J := J) a x y (h.finite x y)
  simp only [Matrix.mul_apply, Matrix.of_apply, TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_mul,
    hfst, u', hd, hD, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, zero_mul,
    mul_zero, zero_add, add_zero] at e
  simpa [Matrix.mul_apply] using e

/-- **The derived chain map identity.** -/
theorem derived_leibniz (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hγ : IsCurveFamily γ)
    (hαβ : Crosses α β) (hβγ : Crosses β γ) (hαγ : Crosses α γ)
    [Fintype (Degeneration.Gen α β)] [Fintype (Degeneration.Gen β γ)]
    [Fintype (Degeneration.Gen α γ)] (h : TriangleEnds u α β γ w Jab Jbc Jac K) (a : Fin l → Λ)
    (x : Degeneration.Gen α β) (y : Degeneration.Gen β γ) (v : Degeneration.Gen α γ) :
    ∑ v', (triangleSum u α β γ w K x y v' * loopOperator u α γ w Jac a v' v +
        derivedTriangleSum u α β γ w K a x y v' * discSum u α γ w Jac v' v) =
      ∑ x', (discSum u α β w Jab x x' * derivedTriangleSum u α β γ w K a x' y v +
          loopOperator u α β w Jab a x x' * triangleSum u α β γ w K x' y v) +
        ∑ y', (discSum u β γ w Jbc y y' * derivedTriangleSum u α β γ w K a x y' v +
          loopOperator u β γ w Jbc a y y' * triangleSum u α β γ w K x y' v) := by
  have key := congrArg TrivSqZeroExt.snd (triangleSum_leibniz hα hβ hγ hαβ hβγ hαγ
    (h.of_values fun _ => weight_derivedValue_eq_zero u a) x y v)
  have h₁ := fun x' => discSum_derivedValue (J := Jab) a x x' (h.finite_ab x x')
  have h₂ := fun y' => discSum_derivedValue (J := Jbc) a y y' (h.finite_bc y y')
  have h₃ := fun v' => discSum_derivedValue (J := Jac) a v' v (h.finite_ac v' v)
  have h₄ := fun x' y' v' => triangleSum_derivedValue (K := K) a x' y' v' (h.finite x' y' v')
  simpa only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_mul, h₁, h₂, h₃, h₄,
    smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] using key

/-! ### Labelled triangle sums -/

variable (u α β γ w K) in
/-- The triangle sums with the labels given by the steps `m`. -/
def labelledTriangles (m : Fin l → ℤ × ℤ) (x : Degeneration.Gen α β) (y : Degeneration.Gen β γ)
    (v : Degeneration.Gen α γ) : AddMonoidAlgebra Λ (ℤ × ℤ) :=
  triangleSum (labelledValue u m) α β γ w K x y v

omit [Algebra (ZMod 2) Λ] in
/-- A property of the labels of the triangles holds of the labels of their sum. -/
theorem labelledTriangles_support (m : Fin l → ℤ × ℤ) {x : Degeneration.Gen α β}
    {y : Degeneration.Gen β γ} {v : Degeneration.Gen α γ}
    (h : (support (triangleWeight u α β γ w K (x := x) (y := y) (v := v))).Finite)
    {P : ℤ × ℤ → Prop}
    (hP : ∀ t : Triangle α β γ K x y v, triangleWeight u α β γ w K t ≠ 0 →
      P (∑ i, triangleExponent α β γ w t.1.1 i • m i))
    {p : ℤ × ℤ} (hp : (labelledTriangles u α β γ w K m x y v).coeff p ≠ 0) : P p := by
  classical
  have hf : (support fun t : Triangle α β γ K x y v =>
      triangleWeight (labelledValue u m) α β γ w K t).Finite :=
    finite_support_of_values (fun _ => weight_labelledValue_eq_zero u m) h
  rw [labelledTriangles, triangleSum, coeff_finsum hf] at hp
  obtain ⟨t, ht⟩ : ∃ t : Triangle α β γ K x y v,
      (triangleWeight (labelledValue u m) α β γ w K t).coeff p ≠ 0 := by
    by_contra! h0
    exact hp (finsum_eq_zero_of_forall_eq_zero h0)
  rw [triangleWeight, weight_labelledValue, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at ht
  split_ifs at ht with he
  · exact he ▸ hP t ht
  · exact absurd rfl ht

omit [Algebra (ZMod 2) Λ] in
/-- The labels add up to the sum of the weights. -/
theorem sum_coeff_labelledTriangles (m : Fin l → ℤ × ℤ) {x : Degeneration.Gen α β}
    {y : Degeneration.Gen β γ} {v : Degeneration.Gen α γ}
    (h : (support (triangleWeight u α β γ w K (x := x) (y := y) (v := v))).Finite) :
    (labelledTriangles u α β γ w K m x y v).coeff.sum (fun _ r => r) =
      triangleSum u α β γ w K x y v := by
  refine ((AddMonoidHom.comp (Finsupp.liftAddHom fun _ : ℤ × ℤ => AddMonoidHom.id Λ)
    (AddMonoidHomClass.toAddMonoidHom (AddMonoidAlgebra.coeffAddEquiv :
      AddMonoidAlgebra Λ (ℤ × ℤ) ≃+ (ℤ × ℤ →₀ Λ)))).map_finsum
    (finite_support_of_values (fun _ => weight_labelledValue_eq_zero u m) h)).trans ?_
  exact finsum_congr fun t => by simp [triangleWeight, weight_labelledValue]

end FloerAnalysis.Weighted
