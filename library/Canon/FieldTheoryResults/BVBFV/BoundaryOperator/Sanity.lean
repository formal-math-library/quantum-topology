/-
Tests for the boundary operator of BF-like theories.
-/
import Canon.FieldTheoryResults.BVBFV.BoundaryOperator
import Canon.FieldTheoryResults.BVBFV.CollapsingGraph.Sanity
import Canon.Lemmas.FurtherNotions.BVBFV.ResidualLaplacian
import Canon.Lemmas.FieldTheoryResults.BVBFV.Collapse.Value
import Canon.Lemmas.FieldTheoryResults.BVBFV.DeRhamField
import Canon.Lemmas.FieldTheoryResults.BVBFV.HeisenbergVertex
import Canon.Lemmas.FieldTheoryResults.BVBFV.DeRhamSquare
import Canon.Lemmas.FieldTheory.BVBFV.BoundarySquare

/-!
# Tests for the boundary operator
-/

namespace FieldTheoryResults.BVBFV.BoundaryOperatorSanity

noncomputable section

open scoped Manifold ContDiff
open _root_.BVBFV BFLikeTheory

set_option maxSynthPendingDepth 3

variable {n : ℕ} {ι : Type} {P : PolarisedManifold n} {ρ : Type} {deg : ρ → ℕ}

section Free

variable (W : ResidualSpace P) (V : BFLikeTheory n P.M (1 : ι → ℤ))
  (F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing)

/-- **Without interaction there is no perturbation.** -/
theorem perturbationOperator_free [IsEmpty V.Monomial] : W.perturbationOperator V F = 0 := by
  have h : ∀ k l, W.collapseTerm V k F l = 0 := fun k l => by
    refine Finset.sum_eq_zero fun inA _ => List.sum_eq_zero fun x hx => ?_
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
    split_ifs
    · exact Finset.sum_eq_zero fun Γ _ => isEmptyElim (Γ.monomial 0)
    · rfl
  funext l
  refine PowerSeries.ext fun K => ?_
  simp [ResidualSpace.perturbationOperator, h]

/-- **The boundary operator of abelian BF theory** is `(-1) ^ d i ħ` times the derivation by the de
Rham differential. -/
theorem boundaryOperator_free [IsEmpty V.Monomial] (l) :
    W.boundaryOperator V F l =
      hbarPower ((-1) ^ (n + 1) * Complex.I) 1 * (deRhamField P ι ρ deg).derivation F l := by
  rw [ResidualSpace.boundaryOperator, perturbationOperator_free, add_zero]

/-- **It squares to zero.** -/
theorem boundaryOperator_boundaryOperator_free [IsEmpty V.Monomial]
    (hF : F ∈ formalFunctions (compositeSpace n P.N ι ρ P.aPart deg) StateRing) :
    W.boundaryOperator V (W.boundaryOperator V F) = 0 := by
  have h : W.boundaryOperator V F = hbarPower ((-1) ^ (n + 1) * Complex.I) 1 •
      (deRhamField P ι ρ deg).derivation F := funext (boundaryOperator_free W V F)
  funext l
  rw [boundaryOperator_free, h, derivation_const_smul, derivation_deRhamField_derivation
    fun l i l' => by simpa using hF.2.1 l l' i 0 0, smul_zero, Pi.zero_apply, mul_zero]

end Free

section Square

variable (ι P ρ deg) in
/-- The de Rham differential of the composite fields by its components. -/
def deRhamMap : GradedMap (compositeSpace n P.N ι ρ P.aPart deg)
    (compositeSpace n P.N ι ρ P.aPart deg) (-1) where
  components
    | Sum.inl _ => []
    | Sum.inr (inA, I, q) => [⟨Sum.inr (inA, I, q + 1),
        signedDeriv (isClosed_side P inA) (compositeDegree n inA I.1.length - q) q⟩]
  degree_eq
    | Sum.inl _, _, h => absurd h List.not_mem_nil
    | Sum.inr (inA, I, q), c, h => by
      rw [List.mem_singleton.1 h]
      simp only [compositeSpace]
      push_cast
      ring

/-- The linear map with these components. -/
theorem linear_deRhamMap : (deRhamMap ι P ρ deg).linear = deRhamField P ι ρ deg := by
  refine congrArg GradedLinearMap.mk (funext fun i => ?_)
  rcases i with _ | ⟨inA, I, q⟩
  · rfl
  · exact List.sum_singleton

/-- The square of the signed derivative of forms is zero. -/
theorem signedDeriv_signedDeriv (inA : Bool) (r r' : ℤ) {q : ℕ}
    (α : sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) q) :
    signedDeriv (isClosed_side P inA) r' (q + 1) (signedDeriv (isClosed_side P inA) r q α) = 0 :=
  Subtype.ext (by
    rw [coe_signedDeriv, coe_signedDeriv, Manifold.extDeriv_smul, Manifold.extDeriv_extDeriv α.2.1,
      smul_zero, smul_zero]
    rfl)

variable (ι P ρ deg) in
/-- The derivation by the de Rham differential as a linear map. -/
def deRhamDerivation :
    (List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing) →ₗ[StateRing]
      (List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing) where
  toFun := (deRhamField P ι ρ deg).derivation
  map_add' F G := by simpa using (deRhamField P ι ρ deg).derivation_smul_add 1 F G
  map_smul' c F := by
    simpa [sub_smul] using (deRhamField P ι ρ deg).derivation_smul_add (c - 1) F F

variable {F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}

/-- **The square of the de Rham differential of the composite fields is zero.** -/
theorem deRhamDerivation_deRhamDerivation
    (hF : F ∈ formalFunctions (compositeSpace n P.N ι ρ P.aPart deg) StateRing) :
    deRhamDerivation ι P ρ deg (deRhamDerivation ι P ρ deg F) = 0 := by
  have h : (deRhamField P ι ρ deg).derivation F = derivation (deRhamMap ι P ρ deg) F := by
    rw [← linear_deRhamMap, GradedMap.derivation_linear _ hF]
  have h' := GradedMap.derivation_linear (deRhamMap ι P ρ deg)
    (derivation_mem (deRhamMap ι P ρ deg) hF)
  rw [linear_deRhamMap, ← h] at h'
  refine h'.trans (h ▸ derivation_derivation odd_neg_one _ (fun i c hc c' hc' => ?_) hF)
  rcases i with _ | ⟨inA, I, q⟩
  · exact absurd hc List.not_mem_nil
  · obtain rfl := List.mem_singleton.1 hc
    obtain rfl := List.mem_singleton.1 hc'
    exact DFunLike.ext _ _ fun α => signedDeriv_signedDeriv inA _ _ α

/-- Residual fields are constants for the de Rham differential. -/
theorem insertion_deRhamDerivation (z : Bool × ι × ρ) (v : ℝ) :
    insertion ⟨Sum.inl z, v⟩ (deRhamDerivation ι P ρ deg F) =
      koszulSign StateRing (-1) (if z.1 then 1 - deg z.2.2 else deg z.2.2 - 2) •
        deRhamDerivation ι P ρ deg (insertion ⟨Sum.inl z, v⟩ F) := by
  classical
  exact funext fun l => (congrArg (· + _) DFinsupp.sum_zero_index).trans (zero_add _)

variable [Fintype ι] [Fintype ρ]

/-- The Laplacian as a sum over the pairs of dual coordinates. -/
theorem coordinateLaplacian_eq_sum
    (F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing) :
    coordinateLaplacian F = ∑ a : ι × ρ, koszulSign StateRing 1 (1 + n * (1 - deg a.2)) •
      insertion ⟨Sum.inl (true, a), (1 : ℝ)⟩ (insertion ⟨Sum.inl (false, a), (1 : ℝ)⟩ F) := by
  funext l
  rw [Finset.sum_apply]
  exact (Fintype.sum_prod_type' _).symm

/-- **The Laplacian and the de Rham differential anticommute.** -/
theorem coordinateLaplacian_deRhamDerivation :
    coordinateLaplacian (deRhamDerivation ι P ρ deg F) =
      -deRhamDerivation ι P ρ deg (coordinateLaplacian F) := by
  rw [coordinateLaplacian_eq_sum, coordinateLaplacian_eq_sum, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, ← smul_neg, insertion_deRhamDerivation]
  refine congrArg _ ?_
  show koszulSign StateRing (-1) (deg a.2 - 2) • insertion _ (deRhamDerivation ι P ρ deg _) = _
  rw [insertion_deRhamDerivation, smul_smul]
  show (koszulSign StateRing (-1) (deg a.2 - 2) * koszulSign StateRing (-1) (1 - deg a.2)) • _ = _
  rw [← koszulSign_add_right, show (deg a.2 - 2 + (1 - deg a.2) : ℤ) = -1 by ring,
    show koszulSign StateRing (-1) (-1) = -1 by simp [koszulSign], neg_one_smul]

/-- **The square of the Laplacian is zero.** -/
theorem coordinateLaplacian_coordinateLaplacian
    (hF : F ∈ formalFunctions (compositeSpace n P.N ι ρ P.aPart deg) StateRing) :
    coordinateLaplacian (coordinateLaplacian F) = 0 := by
  funext l
  let p (a : ι × ρ) : (compositeSpace n P.N ι ρ P.aPart deg).Point := ⟨Sum.inl (false, a), (1 : ℝ)⟩
  let q (a : ι × ρ) : (compositeSpace n P.N ι ρ P.aPart deg).Point := ⟨Sum.inl (true, a), (1 : ℝ)⟩
  let s (a : ι × ρ) : StateRing := koszulSign StateRing 1 (1 + n * (1 - deg a.2))
  have hpq (a) : (compositeSpace n P.N ι ρ P.aPart deg).degree (p a).1 +
      (compositeSpace n P.N ι ρ P.aPart deg).degree (q a).1 = -1 := by
    show (deg a.2 - 2 + (1 - deg a.2) : ℤ) = -1
    ring
  have h (a b) : F (p a :: q a :: p b :: q b :: l) = -F (p b :: q b :: p a :: q a :: l) :=
    FurtherNotions.OddSymplectic.apply_pairs_comm hF (hpq a) (hpq b) l
  have hs : coordinateLaplacian (coordinateLaplacian F) l =
      ∑ a, ∑ b, s a * (s b * F (p b :: q b :: p a :: q a :: l)) := by
    rw [coordinateLaplacian_eq_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [coordinateLaplacian_eq_sum, ← Finset.mul_sum]
    exact congrArg (s a * ·) (Finset.sum_apply _ _ _)
  have h2 : (2 : ℝ) • coordinateLaplacian (coordinateLaplacian F) l = 0 := by
    rw [two_smul, hs]
    nth_rw 2 [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    rw [h a b]
    ring
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- The Laplacian is linear. -/
theorem coordinateLaplacian_linear (c c' : StateRing)
    (F G : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing) :
    coordinateLaplacian (c • F + c' • G) =
      c • coordinateLaplacian F + c' • coordinateLaplacian G := by
  funext l
  simp [coordinateLaplacian, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]

end Square

section Nilpotent

variable (W : ResidualSpace P) (V : BFLikeTheory n P.M (1 : ι → ℤ)) [IsEmpty V.Monomial]

/-- The operator of the modified quantum master equation of abelian BF theory. -/
theorem masterOperator_free [Fintype ι]
    (F : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → StateRing) :
    W.masterOperator V F = hbarPower 1 2 • coordinateLaplacian F +
      hbarPower ((-1) ^ (n + 1) * Complex.I) 1 • deRhamDerivation ι P W.Res W.deg F := by
  rw [ResidualSpace.masterOperator, ResidualSpace.boundaryOperator, perturbationOperator_free,
    add_zero]
  rfl

/-- **The square of the boundary operator of abelian BF theory is zero.** -/
theorem boundaryOperator_boundaryOperator
    {F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}
    (hF : F ∈ formalFunctions (compositeSpace n P.N ι ρ P.aPart deg) StateRing) :
    W.boundaryOperator V (W.boundaryOperator V F) = 0 := by
  have h (G : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing) :
      W.boundaryOperator V G =
        hbarPower ((-1) ^ (n + 1) * Complex.I) 1 • deRhamDerivation ι P ρ deg G :=
    funext (boundaryOperator_free W V G)
  rw [h, h, map_smul, deRhamDerivation_deRhamDerivation hF, smul_zero, smul_zero]

/-- **The square of the operator `ħ² Δ + Ω` of abelian BF theory is zero.** -/
theorem masterOperator_masterOperator [Fintype ι]
    {F : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → StateRing}
    (hF : F ∈ formalFunctions (compositeSpace n P.N ι W.Res P.aPart W.deg) StateRing) :
    W.masterOperator V (W.masterOperator V F) = 0 := by
  rw [masterOperator_free, masterOperator_free, coordinateLaplacian_linear, map_add, map_smul,
    map_smul, deRhamDerivation_deRhamDerivation hF, coordinateLaplacian_coordinateLaplacian hF,
    coordinateLaplacian_deRhamDerivation, smul_zero, smul_zero, zero_add, add_zero, smul_neg,
    smul_neg, smul_comm (hbarPower 1 2), neg_add_cancel]

end Nilpotent

/-- The opposite multiple of a power of `ħ`. -/
theorem hbarPower_neg (c : ℂ) (e : ℤ) : hbarPower (-c) e = -hbarPower c e := by
  simp [hbarPower, hbarMonomial]

/-- **Without interaction `Ω ∫ λ ∧ 𝔸ⁱ = i ħ ∫ dλ ∧ 𝔸ⁱ`**, with the sign `(-1) ^ (d - 1)` for
`𝔹ᵢ`. -/
theorem boundaryOperator_integralAgainst (W : ResidualSpace P) (V : BFLikeTheory n P.M (1 : ι → ℤ))
    [IsEmpty V.Monomial] (inA : Bool) (i : ι) {p : ℕ}
    {lam : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ}
    (hl : Manifold.IsSmoothForm (𝓡 n) lam) (l) :
    W.boundaryOperator V (integralAgainst StateRing ρ deg inA i lam) l =
      hbarPower ((if inA then 1 else (-1) ^ n) * Complex.I) 1 *
        integralAgainst StateRing ρ deg inA i (Manifold.extDeriv (𝓡 n) lam) l := by
  rw [boundaryOperator_free, derivation_integralAgainst inA i hl, ← mul_assoc]
  refine congrArg (· * _) ?_
  rcases n.even_or_odd with h | h <;> cases inA <;>
    simp [pow_succ, h.neg_one_pow, hbarPower_neg]

/-- If only single vertices collapse, their number is one. -/
theorem perturbationOperator_eq_X_mul (W : ResidualSpace P) (V : BFLikeTheory n P.M (1 : ι → ℤ))
    {F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}
    {l : List (compositeSpace n P.N ι ρ P.aPart deg).Point}
    (h : ∀ k, W.collapseTerm V (k + 1) F l = 0) :
    W.perturbationOperator V F l = PowerSeries.X * W.collapseTerm V 0 F l := by
  refine PowerSeries.ext fun K => ?_
  rw [ResidualSpace.perturbationOperator, PowerSeries.coeff_mk]
  cases K with
  | zero => simp
  | succ K =>
    rw [PowerSeries.coeff_succ_X_mul, Finset.sum_range_succ', Finset.sum_eq_zero fun k _ => by
      rw [h, map_zero], zero_add]
    rfl

section Weight

/-- **One vertex with `p` derivatives has the factor `((-1) ^ d i ħ) ^ p`.** -/
theorem weight_one {V : BFLikeTheory n P.M (1 : ι → ℤ)} {inA : Bool} {m : ℕ} {I : Fin m → List ι}
    (Γ : CollapsingGraph V inA 0 I) :
    Γ.weight = hbarPower (((-1) ^ (n + 1) * Complex.I) ^ Γ.derivatives) Γ.derivatives := by
  rw [CollapsingGraph.weight, CollapsingGraphSanity.loops_one]
  simp

/-- **A closed chain of `k` vertices has the factor `-i ħ / k!`.** -/
theorem weight_quadratic {k : ℕ} (Γ : CollapsingGraph (FeynmanGraph.quadratic n P.M) true k
    (![] : Fin 0 → List Unit)) : Γ.weight = hbarPower (-Complex.I / (k + 1).factorial) 1 := by
  have h : Γ.derivatives = 0 := by
    rw [CollapsingGraph.derivatives, CollapsingGraphSanity.leaves_quadratic]
    rfl
  rw [CollapsingGraph.weight, CollapsingGraphSanity.loops_quadratic, h]
  simp [div_eq_inv_mul]

end Weight

section Heisenberg

variable (deg) in
/-- The composite field `[𝔸^I]` with the form `α`. -/
abbrev aField (I : List ι) {p : ℕ} (α : sideForms n P.N P.aPart p)
    (hI : I ≠ [] := by exact List.cons_ne_nil _ _) : (compositeSpace n P.N ι ρ P.aPart deg).Point :=
  ⟨Sum.inr (true, ⟨I, hI⟩, p), α⟩

variable (deg) in
/-- The composite field `[𝔹_I]` with the form `α`. -/
abbrev bField (I : List ι) {p : ℕ} (α : sideForms n P.N P.aPartᶜ p)
    (hI : I ≠ [] := by exact List.cons_ne_nil _ _) : (compositeSpace n P.N ι ρ P.aPart deg).Point :=
  ⟨Sum.inr (false, ⟨I, hI⟩, p), α⟩

variable (W : ResidualSpace P)
  (F : List (compositeSpace n P.N (Fin 3) ρ P.aPart deg).Point → StateRing) {p q : ℕ}

/-- **For the term `A⁰ A¹ B₂` the operator `Ω_pert` takes `𝔸⁰` and `𝔸¹` to `(-1) ^ d i ħ` times the
derivative by `𝔸²` at `𝔸⁰ ∧ 𝔸¹`**, as the standard quantisation of the boundary action does. -/
theorem perturbationOperator_heisenberg_A (hn : n ≠ 0) (α : sideForms n P.N P.aPart p)
    (β : sideForms n P.N P.aPart q) :
    W.perturbationOperator (heisenberg n P.M) F [aField deg [0] α, aField deg [1] β] =
      PowerSeries.X * (hbarPower ((-1) ^ (n + 1) * Complex.I) 1 * (koszulSign StateRing p (1 - q) *
        F [aField deg [2] ⟨_, wedgeForms_mem_sideForms α β.2.1⟩])) := by
  have hI : (fun b : Fin 2 => fieldWord ([aField (ι := Fin 3) deg [0] α,
      aField deg [1] β].get b)) = ![[0], [1]] := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have h0 : ∀ k, IsEmpty (CollapsingGraph (heisenberg n P.M) true k fun b : Fin 1 =>
      fieldWord ([aField (ι := Fin 3) deg [0] α].get b)) := fun k =>
    Heisenberg.isEmpty_of_forall_notMem (p := 1) (by decide) fun b => by
      rw [Subsingleton.elim b 0]
      exact (by decide : (1 : Fin 3) ∉ ([0] : List (Fin 3)))
  have h1 : ∀ k, IsEmpty (CollapsingGraph (heisenberg n P.M) true k fun b : Fin 1 =>
      fieldWord ([aField (ι := Fin 3) deg [1] β].get b)) := fun k =>
    Heisenberg.isEmpty_of_forall_notMem (p := 0) (by decide) fun b => by
      rw [Subsingleton.elim b 0]
      exact (by decide : (0 : Fin 3) ∉ ([1] : List (Fin 3)))
  have h2 : ∀ k, IsEmpty (CollapsingGraph (heisenberg n P.M) true (k + 1) fun b : Fin 2 =>
      fieldWord ([aField (ι := Fin 3) deg [0] α, aField deg [1] β].get b)) := fun k =>
    Heisenberg.isEmpty_succ_A hI
  rw [perturbationOperator_eq_X_mul]
  · refine congrArg (_ * ·) ?_
    simp only [ResidualSpace.collapseTerm, Fintype.sum_bool, splits]
    simp [-List.get_eq_getElem]
    refine (Heisenberg.sum_vertexA hI fun I Γ => Γ.weight * valueAtField P.boundaryOrientation true
      Γ.word (timesField (timesField (1, W.sideForm Γ) (aField deg [0] α)) (aField deg [1] β))
        F []).trans ?_
    have hσ : timesField (1, W.sideForm (Heisenberg.vertexA n P.M)) (aField deg [0] α) =
        ((1 : StateRing), ⟨p, α⟩) := (timesField_of_const (inA := true)
      Heisenberg.formDegree_vertexA (fun y hy => Heisenberg.collapseForm_vertexA W hn hy) _ _
      α).trans (by rw [one_smul])
    refine congrArg₂ (· * ·) ((weight_one _).trans (congrArg₂ hbarPower (pow_one _) Nat.cast_one))
      ((congrArg (fun σ => valueAtField P.boundaryOrientation true _ (timesField σ
        (aField deg [1] β)) F []) hσ).trans ?_)
    refine (congrArg (_ * ·) (dif_neg (List.cons_ne_nil _ _))).trans (congrArg (· * _) ?_)
    refine (one_mul _).trans ?_
    simp [compositeDegree]
  · intro k
    simp only [ResidualSpace.collapseTerm, Fintype.sum_bool, splits]
    simp [-List.get_eq_getElem]

/-- The value with the field `𝔹₂` at the vertex. -/
theorem valueAtField_vertexB (β : sideForms n P.N P.aPartᶜ q) (rest) :
    valueAtField P.boundaryOrientation false (Heisenberg.vertexB n P.M).word
      (timesField (1, W.sideForm (Heisenberg.vertexB n P.M)) (bField deg [2] β)) F rest =
      F (bField deg [0, 1] (-β) :: rest) := by
  have hσ : timesField (1, W.sideForm (Heisenberg.vertexB n P.M)) (bField deg [2] β) =
      ((1 : StateRing), ⟨q, -β⟩) := (timesField_of_const (inA := false)
    Heisenberg.formDegree_vertexB (fun y hy => Heisenberg.collapseForm_vertexB W hy) _ _
    β).trans (by rw [neg_one_smul])
  exact (congrArg (fun σ => valueAtField P.boundaryOrientation false _ σ F rest) hσ).trans
    ((one_mul _).trans (dif_neg (List.cons_ne_nil _ _)))

/-- **It takes `𝔹₂` to `(i ħ)²` times the derivative by the composite field `[𝔹₀ 𝔹₁]`** at `-𝔹₂`. -/
theorem perturbationOperator_heisenberg_B (β : sideForms n P.N P.aPartᶜ q) :
    W.perturbationOperator (heisenberg n P.M) F [bField deg [2] β] =
      PowerSeries.X * (hbarPower (((-1) ^ (n + 1) * Complex.I) ^ 2) 2 *
        F [bField deg [0, 1] (-β)]) := by
  have hI : (fun b : Fin 1 => fieldWord ([bField (ι := Fin 3) deg [2] β].get b)) = fun _ => [2] :=
    funext fun b => by rw [Subsingleton.elim b 0]; rfl
  have h1 : ∀ k, IsEmpty (CollapsingGraph (heisenberg n P.M) false (k + 1) fun b : Fin 1 =>
      fieldWord ([bField (ι := Fin 3) deg [2] β].get b)) := fun k => Heisenberg.isEmpty_succ_B hI
  rw [perturbationOperator_eq_X_mul]
  · refine congrArg (_ * ·) ?_
    simp only [ResidualSpace.collapseTerm, Fintype.sum_bool, splits]
    simp [-List.get_eq_getElem]
    exact (Heisenberg.sum_vertexB hI fun I Γ => Γ.weight * valueAtField P.boundaryOrientation false
      Γ.word (timesField (1, W.sideForm Γ) (bField deg [2] β)) F []).trans
        (congrArg₂ (· * ·) (weight_one _) (valueAtField_vertexB W F β _))
  · intro k
    simp only [ResidualSpace.collapseTerm, Fintype.sum_bool, splits]
    simp [-List.get_eq_getElem]

/-- **Residual fields are constants**: the operator moves past them with the Koszul sign. -/
theorem perturbationOperator_heisenberg_residual (r : Bool × Fin 3 × ρ) (x : ℝ)
    (β : sideForms n P.N P.aPartᶜ q) :
    W.perturbationOperator (heisenberg n P.M) F [⟨Sum.inl r, x⟩, bField deg [2] β] =
      PowerSeries.X * (hbarPower (((-1) ^ (n + 1) * Complex.I) ^ 2) 2 *
        (koszulSign StateRing (if r.1 then 1 - deg r.2.2 else deg r.2.2 - 2) (n - 1 - q) *
          F [bField deg [0, 1] (-β), ⟨Sum.inl r, x⟩])) := by
  have hI : (fun b : Fin 1 => fieldWord ([bField (ι := Fin 3) deg [2] β].get b)) = fun _ => [2] :=
    funext fun b => by rw [Subsingleton.elim b 0]; rfl
  have h1 : ∀ k, IsEmpty (CollapsingGraph (heisenberg n P.M) false (k + 1) fun b : Fin 1 =>
      fieldWord ([bField (ι := Fin 3) deg [2] β].get b)) := fun k => Heisenberg.isEmpty_succ_B hI
  rw [perturbationOperator_eq_X_mul]
  · refine congrArg (_ * ·) ?_
    simp only [ResidualSpace.collapseTerm, Fintype.sum_bool, splits]
    simp [-List.get_eq_getElem]
    refine (Heisenberg.sum_vertexB hI fun I Γ => Γ.weight * (_ * valueAtField
      P.boundaryOrientation false Γ.word (timesField (1, W.sideForm Γ) (bField deg [2] β)) F
        [⟨Sum.inl r, x⟩])).trans ?_
    refine congrArg₂ (· * ·) (weight_one _) (congrArg₂ (· * ·) (congrArg₂ (koszulSign StateRing)
      rfl ?_) (valueAtField_vertexB W F β _))
    refine (add_zero (compositeDegree n false 1 - q)).trans ?_
    simp [compositeDegree]
  · intro k
    simp only [ResidualSpace.collapseTerm, Fintype.sum_bool, splits]
    simp [-List.get_eq_getElem]

/-- **For a linear functional `F` of one boundary field `Ω F(𝔸²)` is `(-1) ^ d i ħ` times
`F(d𝔸² + 𝔸⁰ ∧ 𝔸¹)`**, the parameters of the fields on the left. -/
theorem boundaryOperator_heisenberg (hn : n ≠ 0) (hF : ∀ l, l.length ≠ 1 → F l = 0)
    (h0 : ∀ i, F [⟨i, 0⟩] = 0) :
    (∀ {q : ℕ} (α : sideForms n P.N P.aPart q),
      W.boundaryOperator (heisenberg n P.M) F [aField deg [2] α] =
        hbarPower ((-1) ^ (n + 1) * Complex.I) 1 *
          F [aField deg [2] (signedDeriv P.isClopen_aPart.1 (1 - q) q α)]) ∧
    ∀ {p q : ℕ} (α : sideForms n P.N P.aPart p) (β : sideForms n P.N P.aPart q),
      W.boundaryOperator (heisenberg n P.M) F [aField deg [0] α, aField deg [1] β] =
        PowerSeries.X * (hbarPower ((-1) ^ (n + 1) * Complex.I) 1 *
          (koszulSign StateRing p (1 - q) *
            F [aField deg [2] ⟨_, wedgeForms_mem_sideForms α β.2.1⟩])) := by
  refine ⟨fun {q} α => ?_, fun α β => ?_⟩
  · have h1 : ∀ k, IsEmpty (CollapsingGraph (heisenberg n P.M) true k fun b : Fin 1 =>
        fieldWord ([aField (ι := Fin 3) deg [2] α].get b)) := fun k =>
      Heisenberg.isEmpty_of_forall_notMem (p := 0) (by decide) fun b => by
        rw [Subsingleton.elim b 0]
        exact (by decide : (0 : Fin 3) ∉ ([2] : List (Fin 3)))
    have h2 : ∀ k, W.collapseTerm (heisenberg n P.M) k F [aField deg [2] α] = 0 := fun k => by
      simp only [ResidualSpace.collapseTerm, Fintype.sum_bool, splits]
      simp [-List.get_eq_getElem]
    have h3 : W.perturbationOperator (heisenberg n P.M) F [aField deg [2] α] = 0 :=
      PowerSeries.ext fun K => by simp [ResidualSpace.perturbationOperator, h2]
    rw [ResidualSpace.boundaryOperator, Pi.add_apply, h3, add_zero]
    exact congrArg (_ * ·) ((derivation_singleton true (h0 _) α).trans (congrArg (fun r : ℤ =>
      F [aField deg [2] (signedDeriv P.isClopen_aPart.1 (r - q) q α)])
        (by simp [compositeDegree] : compositeDegree n true 1 = 1)))
  · rw [ResidualSpace.boundaryOperator, Pi.add_apply, perturbationOperator_heisenberg_A W F hn,
      derivation_of_length _ 1 hF _ (by simp), mul_zero, zero_add]

end Heisenberg

section Top

/-- The product of the form zero with fields is zero. -/
theorem foldl_timesField_zero {s : Set P.N} (l : List (compositeSpace n P.N ι ρ P.aPart deg).Point)
    (a : StateRing) (q : ℕ) : ∃ (b : StateRing) (p : ℕ),
      l.foldl timesField (a, (⟨q, 0⟩ : SideForm n P.N s)) = (b, ⟨p, 0⟩) := by
  induction l generalizing a q with
  | nil => exact ⟨a, q, rfl⟩
  | cons x l ih =>
    obtain ⟨_ | ⟨b, I, p⟩, α⟩ := x
    · exact ih a q
    · rw [List.foldl_cons, show timesField (a, (⟨q, 0⟩ : SideForm n P.N s)) ⟨Sum.inr (b, I, p), α⟩ =
        (a * koszulSign StateRing q (compositeDegree n b I.1.length - p), ⟨q + p, 0⟩) from
          Prod.ext rfl (congrArg (Sigma.mk (q + p)) (Subtype.ext (funext fun y => ?_)))]
      · exact ih _ _
      · exact (wedgeForms_mem_sideForms (0 : sideForms n P.N ∅ q)
          (show sideForms n P.N (bif b then P.aPart else P.aPartᶜ) p from α).2.1).2 y
          (Set.notMem_empty y)

/-- **Top forms do not change the boundary operator**, such as the term `v f(B)` of Yang–Mills
theory on a surface. -/
theorem perturbationOperator_of_top (W : ResidualSpace P) {V : BFLikeTheory n P.M (1 : ι → ℤ)}
    (h : ∀ t, V.coeffDegree t = n + 1)
    {F : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → StateRing}
    (hF : F ∈ formalFunctions (compositeSpace n P.N ι W.Res P.aPart W.deg) StateRing) :
    W.perturbationOperator V F = 0 := by
  have h : ∀ k l, W.collapseTerm V k F l = 0 := fun k l => by
    refine Finset.sum_eq_zero fun inA _ => List.sum_eq_zero fun x hx => ?_
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
    split_ifs
    · refine Finset.sum_eq_zero fun Γ _ => ?_
      have hΓ : W.sideForm Γ = ⟨Γ.formDegree, 0⟩ := congrArg (Sigma.mk _)
        (Subtype.ext (CollapsingGraphSanity.collapseForm_of_top W Γ (v := 0) (h _)))
      obtain ⟨b, p, hb⟩ := foldl_timesField_zero s.1 1 Γ.formDegree
      rw [hΓ, hb, valueAtField_zero_of_smul (G := W.gaugeData) (fun i c v => hF.2.1 [] _ i c v),
        mul_zero, mul_zero]
    · rfl
  funext l
  refine PowerSeries.ext fun K => ?_
  simp [ResidualSpace.perturbationOperator, h]

/-- A vector with image zero in a part has image zero among the vectors of its degree. -/
theorem toDegreePart_eq_zero {W : GradedSpace.{0}} {m : ℤ} {X : Type} [AddCommGroup X] [Module ℝ X]
    (i : W.Index) (h : W.degree i = m) (φ : X →ₗ[ℝ] W.space i) {x : X} (hx : φ x = 0) :
    toDegreePart i h φ x = 0 := by
  rw [toDegreePart, LinearMap.comp_apply, hx, map_zero]

open Classical in
/-- In dimension one the boundary fields have no differential. -/
theorem derivation_of_dimension_one {P : PolarisedManifold 0}
    (F : List (compositeSpace 0 P.N ι ρ P.aPart deg).Point → StateRing) (l) :
    (deRhamField P ι ρ deg).derivation F l = 0 := by
  have h0 : ∀ x : (compositeSpace 0 P.N ι ρ P.aPart deg).Point,
      (deRhamField P ι ρ deg).toFun x.1 x.2 = 0 := by
    rintro ⟨_ | ⟨b, I, q⟩, α⟩
    · rfl
    · have hq : Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) < q + 1 :=
        finrank_euclideanSpace_fin.trans_lt q.succ_pos
      have h : signedDeriv (isClosed_side P b) (compositeDegree 0 b I.1.length - q) q
          (show sideForms 0 P.N (bif b then P.aPart else P.aPartᶜ) q from α) = 0 :=
        Subtype.ext (funext fun y => ContinuousAlternatingMap.eq_zero_of_finrank_lt hq _)
      exact toDegreePart_eq_zero (W := compositeSpace 0 P.N ι ρ P.aPart deg)
        (Sum.inr (b, I, q + 1)) _ _ h
  induction l generalizing F with
  | nil => rfl
  | cons x l ih =>
    rw [GradedLinearMap.derivation, ih, mul_zero, add_zero, GradedLinearMap.sumImage, h0]
    exact DFinsupp.sum_zero_index

/-- **In quantum mechanics the boundary operator is zero.** -/
theorem boundaryOperator_quantumMechanics {P : PolarisedManifold 0} (W : ResidualSpace P)
    {V : BFLikeTheory 0 P.M (1 : ι → ℤ)} (h : ∀ t, V.coeffDegree t = 1)
    {F : List (compositeSpace 0 P.N ι W.Res P.aPart W.deg).Point → StateRing}
    (hF : F ∈ formalFunctions (compositeSpace 0 P.N ι W.Res P.aPart W.deg) StateRing) :
    W.boundaryOperator V F = 0 := by
  rw [ResidualSpace.boundaryOperator, perturbationOperator_of_top W h hF, add_zero]
  exact funext fun l => by rw [derivation_of_dimension_one, mul_zero]; rfl

end Top

section Master

/-- **In quantum mechanics `Δ = -Σ ∂/∂z ∂/∂z⁺`.** -/
theorem coordinateLaplacian_quantumMechanics {P : PolarisedManifold 0} [Fintype ι] [Fintype ρ]
    (F : List (compositeSpace 0 P.N ι ρ P.aPart deg).Point → StateRing) (l) :
    coordinateLaplacian F l = -∑ i : ι, ∑ r : ρ,
      F (⟨Sum.inl (false, i, r), (1 : ℝ)⟩ :: ⟨Sum.inl (true, i, r), (1 : ℝ)⟩ :: l) := by
  simp [coordinateLaplacian, koszulSign]

variable [Fintype ι] (W : ResidualSpace P) (V : BFLikeTheory n P.M (1 : ι → ℤ)) [IsEmpty V.Monomial]

/-- **On constants for the boundary fields the operator of abelian BF theory is `ħ² Δ`.** -/
theorem masterOperator_nil
    (F : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → StateRing) :
    W.masterOperator V F [] = hbarPower 1 2 * coordinateLaplacian F [] := by
  rw [ResidualSpace.masterOperator, Pi.add_apply, boundaryOperator_free,
    show (deRhamField P ι W.Res W.deg).derivation F [] = 0 from rfl, mul_zero, add_zero]

open Classical in
/-- The product of the residual coordinates `z` and `z⁺` of one component and one basis element. -/
def coordinateProduct (i : ι) (r : ρ) :
    List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing
  | [⟨Sum.inl x, u⟩, ⟨Sum.inl y, v⟩] =>
    if x.2 = (i, r) ∧ y.2 = (i, r) ∧ x.1 ≠ y.1 then
      algebraMap ℝ StateRing ((show ℝ from u) * (show ℝ from v)) else 0
  | _ => 0

/-- **The product `z z⁺` of two dual residual coordinates of `W` is not closed**: its value is `ħ²`
up to the sign of the Laplacian. -/
theorem masterOperator_coordinateProduct (i : ι) (r : W.Res) :
    W.masterOperator V (coordinateProduct i r) [] =
      hbarPower ((1 + n * (1 - (W.deg r : ℤ))).negOnePow : ℤ) 2 := by
  classical
  have h : ∀ (i' : ι) (r' : W.Res), coordinateProduct (P := P) (deg := W.deg) i r
      [⟨Sum.inl (false, i', r'), (1 : ℝ)⟩, ⟨Sum.inl (true, i', r'), (1 : ℝ)⟩] =
        if (i', r') = (i, r) then 1 else 0 := fun i' r' => by
    simp [coordinateProduct]
  rw [masterOperator_nil, coordinateLaplacian, Finset.sum_eq_single i (fun i' _ hi =>
    Finset.sum_eq_zero fun r' _ => by rw [h, if_neg fun e => hi (Prod.ext_iff.1 e).1, mul_zero])
    (fun hi => absurd (Finset.mem_univ i) hi), Finset.sum_eq_single r (fun r' _ hr => by
      rw [h, if_neg fun e => hr (Prod.ext_iff.1 e).2, mul_zero])
    (fun hr => absurd (Finset.mem_univ r) hr), h, if_pos rfl, mul_one, koszulSign, one_mul]
  rcases Int.units_eq_one_or (1 + n * (1 - (W.deg r : ℤ))).negOnePow with e | e <;>
    simp [e, hbarPower_neg]

/-- **On `∫ λ ∧ 𝔸ⁱ`, which has no residual fields, it is `Ω`**: the value is `i ħ ∫ dλ ∧ 𝔸ⁱ`, with
the sign `(-1) ^ (d - 1)` for `𝔹ᵢ`. -/
theorem masterOperator_integralAgainst (inA : Bool) (i : ι) {p : ℕ}
    {lam : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ}
    (hl : Manifold.IsSmoothForm (𝓡 n) lam) (l) :
    W.masterOperator V (integralAgainst StateRing W.Res W.deg inA i lam) l =
      hbarPower ((if inA then 1 else (-1) ^ n) * Complex.I) 1 *
        integralAgainst StateRing W.Res W.deg inA i (Manifold.extDeriv (𝓡 n) lam) l := by
  have h : coordinateLaplacian (integralAgainst StateRing W.Res W.deg inA i lam) l = 0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => mul_zero _
  rw [ResidualSpace.masterOperator, Pi.add_apply, h, mul_zero, zero_add,
    boundaryOperator_integralAgainst W V inA i hl]

/-- The sign of a pair of residual coordinates, with an exponent in the natural numbers. -/
theorem koszulSign_residual (n r : ℕ) :
    koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (r : ℤ))) = (-1) ^ (1 + n * (1 + r)) := by
  rw [koszulSign, one_mul, show (1 + (n : ℤ) * (1 - (r : ℤ))) =
    ((1 + n * (1 + r) : ℕ) : ℤ) - 2 * (n * r : ℤ) by push_cast; ring, Int.negOnePow_sub,
    Int.negOnePow_two_mul, mul_one, Int.negOnePow_def, zpow_natCast]
  simp

variable (deg) in
open Classical in
/-- The residual coordinate `z` (for `true`) or `z⁺` (for `false`) of a component and a class. -/
def coordinate (b : Bool) (i : ι) (r : ρ) :
    List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing
  | [⟨Sum.inl c, x⟩] => if c = (b, i, r) then algebraMap ℝ StateRing x else 0
  | _ => 0

/-- **`ħ² Δ (z z⁺) = (-1) ^ {1 + (d - 1) deg z} ħ²`**, where `z` has degree `1 - r` for a class of
form degree `r`. -/
theorem masterOperator_coordinate_mul (i : ι) (r : W.Res) :
    W.masterOperator V (mul (coordinate W.deg true i r) (coordinate W.deg false i r)) [] =
      hbarPower ((-1) ^ (1 + n * (1 + W.deg r))) 2 := by
  have h : mul (coordinate (P := P) W.deg true i r) (coordinate W.deg false i r)
      [⟨Sum.inl (false, i, r), (1 : ℝ)⟩, ⟨Sum.inl (true, i, r), (1 : ℝ)⟩] = 1 := by
    have h : Even (((W.deg r : ℤ) - 2) * (1 - W.deg r)) := by
      rcases Int.even_or_odd (W.deg r : ℤ) with h | h
      · exact (h.sub even_two).mul_right _
      · exact (odd_one.sub_odd h).mul_left _
    have h' : koszulSign StateRing ((W.deg r : ℤ) - 2) (1 - W.deg r + 0) = 1 := by
      rw [add_zero, koszulSign, Int.negOnePow_even _ h]
      simp
    simp only [mul, splits, coordinate]
    simp
    exact h'
  rw [masterOperator_nil, coordinateLaplacian, Finset.sum_eq_single i, Finset.sum_eq_single r, h,
    mul_one, koszulSign_residual]
  · rcases (1 + n * (1 + W.deg r)).even_or_odd with h | h
    · rw [h.neg_one_pow, h.neg_one_pow, mul_one]
    · rw [h.neg_one_pow, h.neg_one_pow, mul_neg_one, hbarPower_neg]
  · intro b _ hb
    simp [mul, splits, coordinate, hb]
  · simp
  · intro b _ hb
    simp [mul, splits, coordinate, hb]
  · simp

open Classical in
/-- On functions of the residual fields the operator of abelian BF theory is `ħ² Δ`. -/
theorem masterOperator_of_residual
    {F : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → StateRing}
    (hF : ∀ l, (∃ x ∈ l, x.1.isRight) → F l = 0) (l) :
    W.masterOperator V F l = hbarPower 1 2 * coordinateLaplacian F l := by
  have h : (deRhamField P ι W.Res W.deg).derivation F l = 0 := by
    induction l generalizing F with
    | nil => rfl
    | cons x l ih =>
      rw [GradedLinearMap.derivation, ih fun l h => hF _ (by
        obtain ⟨y, hy, h⟩ := h
        exact ⟨y, List.mem_cons_of_mem _ hy, h⟩), mul_zero, add_zero]
      obtain ⟨_ | ⟨b, I, q⟩, α⟩ := x
      · exact DFinsupp.sum_zero_index
      · exact (sumImage_single (deRhamField P ι W.Res W.deg) (i := Sum.inr (b, I, q)) rfl α
          (hF _ ⟨_, List.mem_cons_self, rfl⟩)).trans (hF _ ⟨_, List.mem_cons_self, rfl⟩)
  rw [ResidualSpace.masterOperator, Pi.add_apply, boundaryOperator_free, h, mul_zero, add_zero]

/-- **For the term `A⁰ A¹ B₂` the value at `𝔹₂` has all three parts `ħ² Δ`, `Ω₀` and `Ω_pert`**:
`Ω₀` takes the derivative by `𝔹₂` at `d𝔹₂`, and `Ω_pert` that by `[𝔹₀ 𝔹₁]` at `-𝔹₂`. -/
theorem masterOperator_heisenberg
    {F : List (compositeSpace n P.N (Fin 3) W.Res P.aPart W.deg).Point → StateRing}
    (hF : ∀ i, F [⟨i, 0⟩] = 0) {q : ℕ} (β : sideForms n P.N P.aPartᶜ q) :
    W.masterOperator (heisenberg n P.M) F [bField W.deg [2] β] =
      hbarPower 1 2 * coordinateLaplacian F [bField W.deg [2] β] +
        (hbarPower ((-1) ^ (n + 1) * Complex.I) 1 *
          F [bField W.deg [2] (signedDeriv P.isClopen_aPart.compl.1 (n - 1 - q) q β)] +
        PowerSeries.X * (hbarPower (((-1) ^ (n + 1) * Complex.I) ^ 2) 2 *
          F [bField W.deg [0, 1] (-β)])) := by
  have h := derivation_singleton (ρ := W.Res) (deg := W.deg)
    (I := ⟨[(2 : Fin 3)], List.cons_ne_nil _ _⟩) false (hF _) β
  rw [show compositeDegree n false [(2 : Fin 3)].length = n - 1 by simp [compositeDegree]] at h
  rw [ResidualSpace.masterOperator, Pi.add_apply, ResidualSpace.boundaryOperator, Pi.add_apply,
    perturbationOperator_heisenberg_B, h]

end Master

section Residual

variable {gf : GaugeFixing P} (B : GradedSpace.{0})

/-- A residual coordinate as the multiple of its class, boundary fields going to zero. -/
def toClass (c : ResidualBases gf) :
    (compositeSpace n P.N Unit c.gaugeData.Res P.aPart c.gaugeData.deg).Point →
      ((GradedSpace.ofDegrees (ResidualFields P)).prod B).Point
  | ⟨Sum.inl (true, _, r), x⟩ => leftPoint B ((show ℝ from x) • residualA P r.1 (c.basisA r.1 r.2))
  | ⟨Sum.inl (false, _, r), x⟩ =>
    leftPoint B ((show ℝ from x) • residualB P (n + 1 - r.1) (c.basisB r.1 r.2))
  | ⟨Sum.inr _, _⟩ => leftPoint B (0 : ResidualFields P 0)

/-- **In the coordinates of dual bases of classes `Δ` is the BV Laplacian of the pairing of the
residual fields.** -/
theorem coordinateLaplacian_eq_laplacian
    {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
    (hb : IsResidualPairing P b) (c : ResidualBases gf)
    {f : List ((GradedSpace.ofDegrees (ResidualFields P)).prod B).Point → StateRing}
    (hf : f ∈ formalFunctionals ((GradedSpace.ofDegrees (ResidualFields P)).prod B) StateRing)
    (l : List (compositeSpace n P.N Unit c.gaugeData.Res P.aPart c.gaugeData.deg).Point) :
    coordinateLaplacian (fun l => f (l.map (toClass B c))) l =
      laplacian b f (l.map (toClass B c)) := by
  rw [FurtherNotions.OddSymplectic.laplacian_residualFields hb c hf, coordinateLaplacian,
    Fintype.sum_unique]
  refine (Fintype.sum_sigma _).trans
    (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => ?_)
  have h₁ : toClass B c ⟨Sum.inl (false, (), ⟨p, i⟩), (1 : ℝ)⟩ =
      leftPoint B (residualB P (n + 1 - p) (c.basisB p i)) :=
    congrArg (leftPoint B) (one_smul ℝ _)
  have h₂ : toClass B c ⟨Sum.inl (true, (), ⟨p, i⟩), (1 : ℝ)⟩ =
      leftPoint B (residualA P p (c.basisA p i)) :=
    congrArg (leftPoint B) (one_smul ℝ _)
  rw [List.map_cons, List.map_cons, h₁, h₂]
  exact congrArg (· * _) (koszulSign_residual n p)

/-- **On functions of the residual fields the operator of abelian BF theory is `ħ² Δ`**, with the BV
Laplacian of the pairing. -/
theorem masterOperator_eq_laplacian
    {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
    (hb : IsResidualPairing P b) (c : ResidualBases gf)
    {f : List ((GradedSpace.ofDegrees (ResidualFields P)).prod B).Point → StateRing}
    (hf : f ∈ formalFunctionals ((GradedSpace.ofDegrees (ResidualFields P)).prod B) StateRing)
    (V : BFLikeTheory n P.M (1 : Unit → ℤ)) [IsEmpty V.Monomial]
    (l : List (compositeSpace n P.N Unit c.gaugeData.Res P.aPart c.gaugeData.deg).Point) :
    (ResidualSpace.ofBases c).masterOperator V (fun l => f (l.map (toClass B c))) l =
      hbarPower 1 2 * laplacian b f (l.map (toClass B c)) := by
  have hF : ∀ l : List (compositeSpace n P.N Unit c.gaugeData.Res P.aPart c.gaugeData.deg).Point,
      (∃ x ∈ l, x.1.isRight) → f (l.map (toClass B c)) = 0 := by
    rintro l ⟨⟨_ | x, α⟩, hx, h⟩
    · simp at h
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
    rw [List.map_append, List.map_cons]
    exact (congrArg (fun v : ResidualFields P 0 =>
      f (l₁.map (toClass B c) ++ leftPoint B v :: l₂.map (toClass B c))) (zero_smul ℝ _).symm).trans
        ((hf.2.1 _ _ (Sum.inl ⟨0⟩) 0 (0 : ResidualFields P 0)).trans (zero_smul ℝ _))
  exact (masterOperator_of_residual (ResidualSpace.ofBases c) V
    (F := fun l => f (l.map (toClass B c))) hF l).trans
      (congrArg (hbarPower 1 2 * ·) (coordinateLaplacian_eq_laplacian B hb c hf l))

/-- **On the minimal residual fields, the two relative cohomologies, the operator of abelian BF
theory is `ħ²` times the BV Laplacian of their pairing**, on constants for the boundary fields. -/
theorem masterOperator_ofBases
    {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
    (hb : IsResidualPairing P b) (c : ResidualBases gf) (V : BFLikeTheory n P.M (1 : Unit → ℤ))
    [IsEmpty V.Monomial]
    {f : List ((GradedSpace.ofDegrees (ResidualFields P)).prod B).Point → StateRing}
    (hf : f ∈ formalFunctionals ((GradedSpace.ofDegrees (ResidualFields P)).prod B) StateRing) :
    (ResidualSpace.ofBases c).masterOperator V (fun l => f (l.map (toClass B c))) [] =
      hbarPower 1 2 * laplacian b f [] :=
  (masterOperator_nil _ V _).trans
    (congrArg (hbarPower 1 2 * ·) (coordinateLaplacian_eq_laplacian B hb c hf []))

end Residual

end

end FieldTheoryResults.BVBFV.BoundaryOperatorSanity
