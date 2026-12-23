/-
The stationary phase series of a perturbed quadratic exponent converges.
-/
import Canon.Lemmas.FieldTheory.BVBFV.FormalIntegral.Stokes
import Canon.Lemmas.FieldTheory.BVBFV.FormalIntegral.Weight

/-!
# The integral of a perturbed quadratic exponent in one frame

Let `s` be the root of Planck's constant, and let `A` be an action whose quadratic part on a
Lagrangian subspace is `Q` up to terms of positive order.  In a frame the cofactor of the weight
`exp (i Q / s²)` in `exp (i A / s²)` is bounded by the weight `2` for the lines and `6` for the
parameters.  So the terms of the stationary phase series have growing orders, and the series has a
sum.

## Main definitions

* `IsOrderFiltration F s`: a filtration in which series of growing order converge.
* `IsPerturbation F L Q A`: the quadratic part of the action `A` on `L` is `Q` up to positive order.

## Main results

* `IsPerturbation.exists_cofactor`: the cofactor of the weight.
* `IsPerturbation.exists_isFrameValue`: the integral in one frame exists.
* `IsPerturbation.isFrameValue_laplacian`: the integral of the Laplacian in one frame.
-/

open Module Matrix
open BVBFV
open FurtherNotions.FibreStokes (isotropic)

noncomputable section

namespace Supplements.FibreIntegral

variable {K : Type*} [Field K] [Algebra ℂ K]

/-- A filtration of the field `K` by subspaces in which the index `-3` is that of the order one in
`s`, and in which series whose terms have sinking indices converge. -/
structure IsOrderFiltration [TopologicalSpace K] (F : ℤ → Submodule ℂ K) (s : K) : Prop where
  /-- Products add the indices. -/
  gradedMonoid : SetLike.GradedMonoid F
  /-- The subspaces grow. -/
  monotone : Monotone F
  /-- The root of Planck's constant is not zero. -/
  ne_zero : s ≠ 0
  /-- It has order one. -/
  mem : s ∈ F (-3)
  /-- Its inverse has order minus one. -/
  inv_mem : s⁻¹ ∈ F 3
  /-- Series with terms of sinking indices converge. -/
  summable : ∀ (a : ℤ) (f : ℕ → K), (∀ k : ℕ, f k ∈ F (a - 2 * k)) → Summable f

/-- The powers of the root of Planck's constant. -/
theorem IsOrderFiltration.zpow_mem [TopologicalSpace K] {F : ℤ → Submodule ℂ K} {s : K}
    (hF : IsOrderFiltration F s) (n : ℤ) : s ^ n ∈ F (-3 * n) := by
  have := hF.gradedMonoid
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast]
    convert SetLike.pow_mem_graded k hF.mem using 2
    rw [nsmul_eq_mul]
    ring
  · rw [_root_.zpow_neg, zpow_natCast, ← inv_pow]
    convert SetLike.pow_mem_graded k hF.inv_mem using 2
    rw [nsmul_eq_mul]
    ring

variable {F : ℤ → Submodule ℂ K}

/-- The weight of the lines is two, that of the parameters six. -/
def fibreWeight {W W' : GradedSpace.{0}} : (W.prod W').Index → ℤ :=
  Sum.elim (fun _ => 6) fun _ => 2

/-- Weights of lists are not negative. -/
theorem weight_fibreWeight_nonneg {W W' : GradedSpace.{0}} (l : List (W.prod W').Point) :
    0 ≤ weight fibreWeight l :=
  List.sum_nonneg fun n hn => by
    obtain ⟨⟨i | i, x⟩, -, rfl⟩ := List.mem_map.1 hn <;> simp [fibreWeight]

/-- A substitution keeps a uniform bound. -/
theorem comap_mem_of_forall_mem {W W' : GradedSpace.{0}} (M : GradedMap W' W 0) {a : ℤ}
    {f : List W.Point → K} (hf : ∀ l, f l ∈ F a) (l : List W'.Point) : comap M f l ∈ F a :=
  list_sum_mem fun x hx => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
    exact hf k

variable {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {V₀ : ℤ → Type} [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)] {B : GradedSpace.{0}}
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {Φ : ∀ g, V₀ g →ₗ[ℝ] V g} {L : ∀ g, Submodule ℝ (V g)}
  {m : ℕ} {u : GradedBasis V₀} {e f : Fin m → Σ g, V g} {v : GradedBasis V} {s : K}
  {Q : ∀ g h, V g → V h → ℝ} {A P : List ((GradedSpace.ofDegrees V).prod B).Point → K}

/-- An action `A` without linear term on `L` below the order two, whose quadratic term there is `Q`
up to positive orders.  The indices of the filtration `F` are those of `IsOrderFiltration`. -/
structure IsPerturbation (F : ℤ → Submodule ℂ K) (L : ∀ g, Submodule ℝ (V g))
    (Q : ∀ g h, V g → V h → ℝ) (A : List ((GradedSpace.ofDegrees V).prod B).Point → K) : Prop where
  /-- The action is a formal function. -/
  mem : A ∈ formalFunctions _ K
  /-- It is even. -/
  twist_eq : ∀ n, twist n A = A
  /-- It has no constant term. -/
  nil : A [] = 0
  /-- Its terms have no negative orders. -/
  bounded : ∀ l, A l ∈ F 0
  /-- The linear term on `L`. -/
  linear : ∀ g, ∀ x ∈ L g, A [leftPoint B x] ∈ F (-4)
  /-- The quadratic term on `L`. -/
  quadratic : ∀ g h, ∀ x ∈ L g, ∀ y ∈ L h,
    A [leftPoint B x, leftPoint B y] - algebraMap ℝ K (Q g h x y) ∈ F (-2)

variable [TopologicalSpace K]

/-- **The remainder of the exponent** beside the quadratic weight is bounded by the weights. -/
theorem IsPerturbation.isWeighted_sub (hA : IsPerturbation F L Q A) (hF : IsOrderFiltration F s)
    (hQ : IsEvenForm Q) (hmem : ∀ r, (e r).2 ∈ L (e r).1) {q : Matrix (Fin m) (Fin m) ℝ}
    (hq : ∀ r t, q r t = Q (e r).1 (e t).1 (e r).2 (e t).2) :
    IsWeighted F fibreWeight 0 ((algebraMap ℂ K Complex.I * (s ^ 2)⁻¹) •
      comap (fibreInclusion Φ e) A - fun l =>
        lineQuadratic (fun r => (e r).1) q Complex.I ((GradedSpace.ofDegrees V₀).prod B) l •
          (s ^ 2)⁻¹) := fun l => by
  have := hF.gradedMonoid
  obtain ⟨Q, hQ', hQ⟩ := hQ
  obtain rfl := funext fun g => funext fun k => funext fun x => funext fun y => hQ' g k x y
  have hc {a : ℤ} {x : K} (hx : x ∈ F a) :
      algebraMap ℂ K Complex.I * (s ^ 2)⁻¹ * x ∈ F (6 + a) := by
    rw [mul_assoc, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (SetLike.mul_mem_graded (by simpa using hF.zpow_mem (-2)) hx)
  have hbig (l) (hl : 6 ≤ weight fibreWeight l)
      (hE : lineQuadratic (fun r => (e r).1) q Complex.I
        ((GradedSpace.ofDegrees V₀).prod B) l = 0) :
      ((algebraMap ℂ K Complex.I * (s ^ 2)⁻¹) • comap (fibreInclusion Φ e) A - fun l =>
        lineQuadratic (fun r => (e r).1) q Complex.I ((GradedSpace.ofDegrees V₀).prod B) l •
          (s ^ 2)⁻¹) l ∈ F (0 + weight fibreWeight l) := by
    rw [Pi.sub_apply, hE, zero_smul, sub_zero]
    exact hF.monotone (by omega) (hc (comap_mem_of_forall_mem _ hA.bounded l))
  have hpos (x : (((GradedSpace.ofDegrees V₀).prod B).prod (lineSpace fun r => (e r).1)).Point) :
      2 ≤ fibreWeight x.1 := by
    obtain ⟨i | i, x⟩ := x <;> simp [fibreWeight]
  have key (x y : ℝ) (r t : Fin m) {z : K} {a : ℤ}
      (h : algebraMap ℂ K Complex.I * (s ^ 2)⁻¹ *
        (z - algebraMap ℝ K (Q _ _ (x • (e r).2) (y • (e t).2))) ∈ F a) :
      algebraMap ℂ K Complex.I * (s ^ 2)⁻¹ * z -
        (Complex.I * (x * y * q r t : ℝ)) • (s ^ 2)⁻¹ ∈ F a := by
    have h1 : Q _ _ (x • (e r).2) (y • (e t).2) = x * y * q r t := by
      rw [hq, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    rw [h1, IsScalarTower.algebraMap_apply ℝ ℂ K, Complex.coe_algebraMap] at h
    rw [Algebra.smul_def, map_mul]
    convert h using 1
    ring
  match l with
  | [] =>
    show _ * comap (fibreInclusion Φ e) A [] - (0 : ℂ) • _ ∈ _
    rw [comap_nil, hA.nil, mul_zero, zero_smul, sub_zero]
    exact Submodule.zero_mem _
  | ⟨Sum.inl i, x⟩ :: l =>
    refine hbig _ (le_add_of_nonneg_right (weight_fibreWeight_nonneg l)) ?_
    rcases l with _ | ⟨y, _ | ⟨z, l⟩⟩ <;> simp [lineQuadratic]
  | [⟨Sum.inr r, x⟩] =>
    have h1 : comap (fibreInclusion Φ e) A [⟨Sum.inr r, x⟩] =
      A [leftPoint B ((show ℝ from x) • (e r).2)] := add_zero _
    have h2 := hc (hA.linear _ _ (Submodule.smul_mem _ (show ℝ from x) (hmem r)))
    rw [← h1] at h2
    show _ * comap (fibreInclusion Φ e) A _ - (0 : ℂ) • _ ∈ _
    rw [zero_smul, sub_zero]
    exact h2
  | [⟨Sum.inr r, x⟩, ⟨Sum.inl i, y⟩] => exact hbig _ (by simp [weight, fibreWeight]) rfl
  | [⟨Sum.inr r, x⟩, ⟨Sum.inr t, y⟩] =>
    have h1 : comap (fibreInclusion Φ e) A [⟨Sum.inr r, x⟩, ⟨Sum.inr t, y⟩] =
      A [leftPoint B ((show ℝ from x) • (e r).2), leftPoint B ((show ℝ from y) • (e t).2)] :=
      add_zero _
    have h2 := hc (hA.quadratic _ _ _ (Submodule.smul_mem _ (show ℝ from x) (hmem r)) _
      (Submodule.smul_mem _ (show ℝ from y) (hmem t)))
    rw [← h1] at h2
    exact key x y r t h2
  | x :: y :: z :: l =>
    refine hbig _ ?_ (lineQuadratic_of_length_ne _ _ (by simp))
    have := weight_fibreWeight_nonneg l
    have := hpos x
    have := hpos y
    have := hpos z
    simp only [weight, List.map_cons, List.sum_cons] at *
    omega

/-- **The stationary phase series converges** for a function bounded by the weights. -/
theorem summable_phaseTerm {W : GradedSpace.{0}} {deg : Fin m → ℤ} {q : GL (Fin m) ℝ}
    (hF : IsOrderFiltration F s) {g : List (W.prod (lineSpace deg)).Point → K} {a : ℤ}
    (hg : IsWeighted F fibreWeight a g) (l : List W.Point) : Summable (phaseTerm deg q s g l) := by
  have := hF.gradedMonoid
  refine hF.summable (a + weight (fibreWeight (W' := lineSpace deg))
    (l.map fun x => ⟨Sum.inl x.1, x.2⟩) - 3 * ∑ r, ((deg r).negOnePow : ℤ)) _ fun k =>
      Submodule.smul_mem _ _ ?_
  have h1 := SetLike.mul_mem_graded (hF.zpow_mem (2 * k + ∑ r, ((deg r).negOnePow : ℤ)))
    (Submodule.smul_mem _ ((Complex.I / 2) ^ k / (k.factorial : ℂ))
      (hg.iterate_wickContraction (q := q) (d := 2) (fun _ => rfl) k
        (l.map fun x => ⟨Sum.inl x.1, x.2⟩)))
  rw [expectationValue, PowerSeries.coeff_mk]
  exact hF.monotone (le_of_eq (by ring)) h1

variable (hA : IsPerturbation F L Q A) (hF : IsOrderFiltration F s) (hQ : IsEvenForm Q)
  (hPm : P ∈ formalFunctions _ K) {a : ℤ} (hP : ∀ l, P l ∈ F a)

include hA hF hQ hPm hP

/-- **The cofactor of the weight** in the exponential of a perturbed quadratic action, times a
function whose coefficients are uniformly bounded, is bounded by the weights. -/
theorem IsPerturbation.exists_cofactor (hmem : ∀ r, (e r).2 ∈ L (e r).1)
    {q : Matrix (Fin m) (Fin m) ℝ} (hq : ∀ r t, q r t = Q (e r).1 (e t).1 (e r).2 (e t).2) :
    ∃ g ∈ formalFunctions _ K, IsWeighted F fibreWeight a g ∧
      comap (fibreInclusion Φ e) (mul (exp ((algebraMap ℂ K Complex.I * (s ^ 2)⁻¹) • A)) P) =
        mul (exp fun l => lineQuadratic (fun r => (e r).1) q Complex.I
          ((GradedSpace.ofDegrees V₀).prod B) l • (s ^ 2)⁻¹) g := by
  have := hF.gradedMonoid
  have hpar (r t : Fin m) (h : q r t ≠ 0) : Even ((e r).1 + (e t).1) := by
    obtain ⟨Q', hQ', hQ⟩ := hQ
    exact (hQ _ _ _ _).2 (by rwa [← hQ', ← hq])
  have hsymm (r t : Fin m) : q r t = koszulSign ℝ (e r).1 (e t).1 * q t r := by
    obtain ⟨Q', hQ', hQ⟩ := hQ
    rw [hq, hq, hQ', hQ']
    exact (hQ _ _ _ _).1
  set c : K := algebraMap ℂ K Complex.I * (s ^ 2)⁻¹
  set E : List (((GradedSpace.ofDegrees V₀).prod B).prod (lineSpace fun r => (e r).1)).Point → K :=
    fun l => lineQuadratic (fun r => (e r).1) q Complex.I _ l • (s ^ 2)⁻¹
  set R := c • comap (fibreInclusion Φ e) A - E
  have hR : IsWeighted F fibreWeight 0 R := hA.isWeighted_sub hF hQ hmem hq
  refine ⟨mul (exp R) (comap (fibreInclusion Φ e) P), ?_, zero_add a ▸ hR.exp.mul fun l =>
    hF.monotone (le_add_of_nonneg_right (weight_fibreWeight_nonneg l))
      (comap_mem_of_forall_mem _ hP l), ?_⟩
  · exact mul_mem (exp_mem (Submodule.sub_mem _ (Submodule.smul_mem _ _ (comap_mem _ hA.mem))
      (smul_const_mem (lineQuadratic_mem hsymm _) _))) (comap_mem _ hPm)
  · have hS (n : ℤ) : twist n (c • A) = c • A := by rw [twist_smul, hA.twist_eq]
    have hE (n : ℤ) : twist n E = E := twist_lineQuadratic_smul hpar _ n
    have hR (n : ℤ) : twist n R = R := by
      rw [show R = c • comap (fibreInclusion Φ e) A + (-1 : K) • E by
        rw [neg_one_smul, ← sub_eq_add_neg], twist_add, twist_smul, twist_smul, hE, ← comap_twist,
        hA.twist_eq]
    rw [comap_mul, comap_exp _ hS, comap_smul,
      ← add_sub_cancel E (c • comap (fibreInclusion Φ e) A), exp_add hE hR, mul_assoc']

/-- **The integral in one frame exists** for a perturbed quadratic exponent and a cofactor whose
coefficients are uniformly bounded. -/
theorem IsPerturbation.exists_isFrameValue (hmem : ∀ r, (e r).2 ∈ L (e r).1)
    (hdet : (of fun r t => Q (e r).1 (e t).1 (e r).2 (e t).2).det ≠ 0) :
    ∃ F₀ : List ((GradedSpace.ofDegrees V₀).prod B).Point → K, IsFrameValue Q s e
      ((fibreMap Φ e).comap (mul (exp ((algebraMap ℂ K Complex.I * (s ^ 2)⁻¹) • A)) P)) F₀ := by
  obtain ⟨g, hg, hgF, h⟩ := hA.exists_cofactor (Φ := Φ) hF hQ hPm hP hmem fun _ _ => rfl
  exact ⟨fun l => _, GeneralLinearGroup.mkOfDetNeZero _ hdet, fun _ _ => rfl, g, hg,
    (comap_fibreMap e (mul_mem (exp_mem (Submodule.smul_mem _ _ hA.mem)) hPm)).trans
      (h.trans (congrArg (mul · g) (exponential_eq_exp _).symm)),
    fun l => (summable_phaseTerm hF hgF l).hasSum⟩

/-- **The integral of the Laplacian in one frame** is the Laplacian of the integral. -/
theorem IsPerturbation.isFrameValue_laplacian [IsTopologicalRing K] [T2Space K]
    (hb : IsOddSymplectic b) (hb₀ : IsOddSymplectic fun g h => (b g h).compl₁₂ (Φ g) (Φ h))
    (hL : IsLagrangianIn b L (orthogonal b fun k => LinearMap.range (Φ k)))
    (had : IsAdapted b Φ L u e f v) {F₀ : List ((GradedSpace.ofDegrees V₀).prod B).Point → K}
    (h : IsFrameValue Q s e
      ((fibreMap Φ e).comap (mul (exp ((algebraMap ℂ K Complex.I * (s ^ 2)⁻¹) • A)) P)) F₀) :
    IsFrameValue Q s e ((fibreMap Φ e).comap
        (laplacian b (mul (exp ((algebraMap ℂ K Complex.I * (s ^ 2)⁻¹) • A)) P)))
      (laplacian (fun g h => (b g h).compl₁₂ (Φ g) (Φ h)) F₀) := by
  have := hF.gradedMonoid
  obtain ⟨q, hq, g, hg, hgF, hsum⟩ := h
  set c : K := algebraMap ℂ K Complex.I * (s ^ 2)⁻¹
  have hcA : c • A ∈ formalFunctions _ K := Submodule.smul_mem _ _ hA.mem
  have hder (r : Fin m) := hA.exists_cofactor (Φ := Φ) (a := 6 + a)
    (P := mul (insertion (leftPoint B (isotropic b e f r)) (c • A)) P +
      insertion (leftPoint B (isotropic b e f r)) P) hF hQ
    (Submodule.add_mem _ (mul_mem (insertion_mem hcA _) hPm) (insertion_mem hPm _))
    (fun l => Submodule.add_mem _ (by
      have h1 : IsWeighted F (fun _ => 0) 6
          (insertion (leftPoint B (isotropic b e f r)) (c • A)) := fun l => by
        show algebraMap ℂ K Complex.I * (s ^ 2)⁻¹ * A _ ∈ _
        rw [mul_assoc, ← Algebra.smul_def]
        refine Submodule.smul_mem _ _ ?_
        simpa [weight] using SetLike.mul_mem_graded (hF.zpow_mem (-2)) (hA.bounded (_ :: l))
      simpa [weight] using h1.mul (fun l => by simpa [weight] using hP l : IsWeighted F _ a P) l)
      (hF.monotone (by omega) (hP _))) had.mem hq
  choose p hp hpw hpF using hder
  refine FibreIntegral.isFrameValue_laplacian hF.ne_zero hQ hb hb₀ hL had hq
    (mul_mem (exp_mem hcA) hPm) hg ((comap_fibreMap e (mul_mem (exp_mem hcA) hPm)).symm.trans
      (hgF.trans (congrArg (mul · _) (exponential_eq_exp _)))) hsum hp (fun r => ?_)
    fun r l => summable_phaseTerm hF ((hpw r).insertion _) l
  rw [← hpF r, insertion_exp_mul fun n => by rw [twist_smul, hA.twist_eq]]

end Supplements.FibreIntegral
