/-
Fibre integrals of solutions of the master equation.
-/
import Canon.FieldTheory.BVBFV.AbelianBFState
import Canon.Lemmas.SharedLemmasB.AbelianVariables
import Canon.Lemmas.FieldTheory.BVBFV.ClosureDerivation
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Transfer
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.ExactChange
import Canon.Lemmas.FieldTheory.BVBFV.GaugeChange
import Canon.Lemmas.FurtherNotions.BVBFV.FibreStokes

/-!
# Fibre integrals and the master equation

The boundary operator `Ω` acts on the boundary fields, which are parameters of a fibre integral over
residual fields, so it passes the integral.  With Stokes's theorem for the BV Laplacian the fibre
integral of `(ħ²Δ + Ω) Ψ` is `(ħ²Δ + Ω)` of the fibre integral of `Ψ`.

## Main results

* `BVBFV.derivation_gaussianExpectation`: a vector field of the parameters passes the average.
* `BVBFV.isPushforward_quantumOperator`: the fibre integral commutes with `ħ²Δ + Ω`.
* `BVBFV.SolvesMasterEquation.of_isPushforward`: the fibre integral of a solution is a solution.
-/

open FurtherNotions.FibreStokes FurtherNotions.WickParts

noncomputable section

namespace BVBFV

section Parameters

variable {m : ℕ} {deg : Fin m → ℤ} {q : Matrix (Fin m) (Fin m) ℝ} {ħ : ℝ} {W : GradedSpace.{0}}
  {g : List (W.prod (lineSpace deg)).Point → ℂ} {N : ℤ} {s : ℤ} (D : GradedMap W W s)

/-- A vector field of the parameters, zero on the lines. -/
def GradedMap.onParameters (deg : Fin m → ℤ) :
    GradedMap (W.prod (lineSpace deg)) (W.prod (lineSpace deg)) s :=
  D.prodMap ⟨fun _ => [], fun _ _ h => absurd h List.not_mem_nil⟩

/-- Only parameters have images, and these are parameters. -/
theorem GradedMap.exists_of_mem_apply_onParameters {x y : (W.prod (lineSpace deg)).Point}
    (hy : y ∈ (D.onParameters deg).apply x) :
    ∃ z z' : W.Point, x = parameterPoint deg W z ∧ y = parameterPoint deg W z' := by
  obtain ⟨i | r, v⟩ := x
  · have h : y ∈ (D.apply ⟨i, v⟩).map (parameterPoint deg W) :=
      (GradedMap.prodMap_apply_left D _ ⟨i, v⟩) ▸ hy
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 h
    exact ⟨⟨i, v⟩, z, rfl, rfl⟩
  · exact absurd hy List.not_mem_nil

/-- Along a line the derivation of a vector field of the parameters changes sign. -/
theorem insertion_derivation_onParameters (r : Fin m) :
    insertion (linePoint deg W r) (derivation (D.onParameters deg) g) =
      koszulSign ℂ s (deg r) •
        derivation (D.onParameters deg) (insertion (linePoint deg W r) g) :=
  funext fun l => (derivation_cons _ _ _ l).trans (zero_add _)

/-- **A vector field of the parameters passes a contraction.** -/
theorem contraction_derivation_onParameters
    (hpar : ∀ r s, q⁻¹ r s ≠ 0 → Even (deg r + deg s)) :
    contraction deg q W (derivation (D.onParameters deg) g) =
      derivation (D.onParameters deg) (contraction deg q W g) := by
  let δ : (List (W.prod (lineSpace deg)).Point → ℂ) →ₗ[ℂ]
      (List (W.prod (lineSpace deg)).Point → ℂ) :=
    { toFun := derivation (D.onParameters deg)
      map_add' := derivation_add _
      map_smul' := derivation_smul _ }
  show contraction deg q W (δ g) = δ (contraction deg q W g)
  rw [contraction_eq_sum, contraction_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul]
  by_cases hrt : q⁻¹ r t = 0
  · rw [hrt, Complex.ofReal_zero, zero_smul, zero_smul]
  refine congrArg _ ?_
  show insertion _ (insertion _ (derivation _ g)) = _
  rw [insertion_derivation_onParameters]
  show koszulSign ℂ s (deg r) • insertion _ (derivation _ _) = _
  rw [insertion_derivation_onParameters, smul_smul, ← koszulSign_add_right,
    koszulSign_of_even s (hpar r t hrt), one_smul]
  rfl

/-- On parameters the derivation is that of the vector field. -/
theorem derivation_onParameters_map (l : List W.Point) :
    derivation (D.onParameters deg) g (l.map (parameterPoint deg W)) =
      derivation D (fun k => g (k.map (parameterPoint deg W))) l := by
  induction l generalizing g with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, derivation_cons, derivation_cons, ih]
    refine congrArg (· + _) ?_
    have h : (D.onParameters deg).apply (parameterPoint deg W x) =
        (D.apply x).map (parameterPoint deg W) :=
      GradedMap.prodMap_apply_left _ _ x
    rw [h, List.map_map]
    rfl

/-- The derivation of a vector field of the parameters keeps bounds. -/
theorem isBounded_derivation_onParameters (hg : IsBounded N g) :
    IsBounded N (derivation (D.onParameters deg) g) := by
  intro l hl
  induction l generalizing g N with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons] at hl
    rw [derivation_cons, ih (hg.insertion x) (by omega), mul_zero, add_zero]
    refine List.sum_eq_zero fun z hz => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    refine hg _ ?_
    rw [List.map_cons, List.sum_cons]
    obtain ⟨z, z', rfl, rfl⟩ := D.exists_of_mem_apply_onParameters hy
    exact hl

/-- **A vector field of the parameters passes the Gaussian average.** -/
theorem derivation_gaussianExpectation (hpar : ∀ r s, q⁻¹ r s ≠ 0 → Even (deg r + deg s))
    (hg : IsBounded N g) :
    derivation D (gaussianExpectation deg q ħ W g) =
      gaussianExpectation deg q ħ W (derivation (D.onParameters deg) g) := by
  have hiter : ∀ k, (contraction deg q W)^[k] (derivation (D.onParameters deg) g) =
      derivation (D.onParameters deg) ((contraction deg q W)^[k] g) := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, contraction_derivation_onParameters D hpar,
        Function.iterate_succ_apply']
  let δ : (List W.Point → ℂ) →ₗ[ℂ] (List W.Point → ℂ) :=
    { toFun := derivation D
      map_add' := derivation_add _
      map_smul' := derivation_smul _ }
  funext l
  obtain ⟨K, hK⟩ : ∃ K : ℕ, N + l.length < K := ⟨(N + l.length + 1).toNat, by omega⟩
  rw [(isBounded_derivation_onParameters D hg).gaussianExpectation_apply l hK,
    derivation_congr D (f' := ∑ k ∈ Finset.range K, ((Complex.I * ħ / 2) ^ k / (k.factorial : ℂ)) •
      fun k' : List W.Point => (contraction deg q W)^[k] g (k'.map (parameterPoint deg W))) l
      fun k' hk' => by
        rw [hg.gaussianExpectation_apply k' (K := K) (by omega), Finset.sum_apply]
        rfl]
  refine (congrFun (map_sum δ _ _) l).trans ?_
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, hiter, derivation_onParameters_map]
  rfl

/-- The weight of the lines does not depend on the parameters. -/
theorem derivation_onParameters_lineQuadratic (c : ℂ) :
    derivation (D.onParameters deg) (lineQuadratic deg q c W) = 0 := by
  have h : ∀ (l : List (W.prod (lineSpace deg)).Point)
      (f : List (W.prod (lineSpace deg)).Point → ℂ),
      (∀ k, ∀ x : W.Point, parameterPoint deg W x ∈ k → f k = 0) →
        derivation (D.onParameters deg) f l = 0 := by
    intro l
    induction l with
    | nil => exact fun _ _ => rfl
    | cons x l ih =>
      intro f hf
      rw [derivation_cons, ih (insertion x f) fun k y hy => hf _ y (List.mem_cons_of_mem _ hy),
        mul_zero, add_zero]
      refine List.sum_eq_zero fun z hz => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
      obtain ⟨-, z, -, rfl⟩ := D.exists_of_mem_apply_onParameters hy
      exact hf _ z List.mem_cons_self
  funext l
  refine h l _ fun k x hx => ?_
  by_cases hk : k.length = 2
  · obtain ⟨⟨i, y⟩, ⟨j, z⟩, rfl⟩ := List.length_eq_two.1 hk
    rcases i with i | i
    · rfl
    · rcases j with j | j
      · rfl
      · rcases List.mem_cons.1 hx with h | h
        · exact absurd (congrArg Sigma.fst h) Sum.inl_ne_inr
        · exact absurd (congrArg Sigma.fst (List.mem_singleton.1 h)) Sum.inl_ne_inr
  · exact lineQuadratic_of_length_ne _ _ hk

end Parameters

variable {d : ℕ} {M : PolarisedManifold d} {V V₀ : ℤ → Type} [∀ g, AddCommGroup (V g)]
  [∀ g, Module ℝ (V g)] [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)]
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {b₀ : ∀ g h, V₀ g →ₗ[ℝ] V₀ h →ₗ[ℝ] ℝ}
  {Φ : ∀ g, V₀ g →ₗ[ℝ] V g} {L : ∀ g, Submodule ℝ (V g)} {m : ℕ} {u : GradedBasis V₀}
  {e f : Fin m → Σ g, V g} {v : GradedBasis V}

/-- **The derivative of the boundary fields on a fibre** is that along the parameters. -/
theorem comap_derivation_boundaryDerivative
    (F : List ((GradedSpace.ofDegrees V).prod (boundaryFields M)).Point → ℂ) :
    comap (fibreInclusion Φ e) (derivation (boundaryDerivative M) F) =
      derivation ((boundaryDerivative M).onParameters fun r => (e r).1)
        (comap (fibreInclusion Φ e) F) := by
  refine (SharedLemmasB.derivation_comap _ _ _ (fun x => ?_) F).symm
  obtain ⟨(⟨g⟩ | (i | i)) | r, w⟩ := x <;> rfl

variable {Q : ∀ g h, V g → V h → ℝ} {T : GradedBasis V → ℂ} {n : ℕ} {ħ : ℝ}
  {S P : List ((GradedSpace.ofDegrees V).prod (boundaryFields M)).Point → ℂ}
  {Ψ₀ : GradedBasis V₀ → List ((GradedSpace.ofDegrees V₀).prod (boundaryFields M)).Point → ℂ}
  (hb : IsOddSymplectic b) (hb₀ : IsOddSymplectic b₀)
  (hΦ : ∀ g h x y, b g h (Φ g x) (Φ h y) = b₀ g h x y)
  (hL : IsLagrangianIn b L (orthogonal b fun k => LinearMap.range (Φ k))) (hħ : ħ ≠ 0)
  (hS : S ∈ formalFunctionals _ ℂ) (hdeg : HasDegree 0 S) (h2 : ∀ l, l.length ≠ 2 → S l = 0)
  (hQS : ∀ g h, ∀ x ∈ L g, ∀ y ∈ L h,
    S [leftPoint _ x, leftPoint _ y] = Complex.I / ħ * (Q g h x y : ℂ))
  (hP : P ∈ formalFunctionals _ ℂ) (hn : ∀ l, n < l.length → P l = 0)

include hb hb₀ hΦ hL hħ hS hdeg h2 hQS hP hn

/-- **The fibre integral commutes with `ħ²Δ + Ω`.** -/
theorem isPushforward_quantumOperator
    (h : IsPushforward b Φ L Q ħ (fun v => T v • mul (exp S) P) Ψ₀) :
    IsPushforward b Φ L Q ħ (fun v => quantumOperator b ħ (T v • mul (exp S) P))
      fun u => quantumOperator b₀ ħ (Ψ₀ u) := by
  refine isPushforward_of_forall_cofactor hħ hS hdeg hQS (quantumOperator_smul hb ħ)
    (quantumOperator_smul hb₀ ħ) (fun F hF => ?_) (fun {m u e f v q} had hq hdet => ?_) h
  · rw [quantumOperator_eq hF]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _
      (FurtherNotions.OddSymplectic.laplacian_mem hb hF))
      (Submodule.smul_mem _ _ (derivation_mem _ hF))
  obtain ⟨G, hG, hGN, h₁, h₂⟩ :=
    exists_cofactor_laplacian hb hb₀ hΦ hL hħ hS hdeg h2 hQS hP hn had hq hdet
  have hSe : ∀ r s, S [leftPoint _ (e r).2, leftPoint _ (e s).2] = Complex.I / ħ * (q r s : ℂ) :=
    fun r s => (hQS _ _ _ (had.mem r) _ (had.mem s)).trans (by rw [hq])
  have hpar := fun r s => even_and_symm hS hdeg
    (div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hħ)) hSe r s
  set g := cofactor Φ e q (Complex.I / ħ) S P
  have hg : IsBounded n g := isBounded_cofactor hS h2 hSe hn
  have hk := twist_lineQuadratic (W := (GradedSpace.ofDegrees V₀).prod (boundaryFields M))
    (fun r s => (hpar r s).1) (Complex.I / ħ)
  set D := (boundaryDerivative M (V := V₀)).onParameters fun r => (e r).1
  have hD := isBounded_derivation_onParameters (boundaryDerivative M (V := V₀)) hg
  refine ⟨((ħ : ℂ) ^ 2) • G + boundaryCoeff d ħ • derivation D g,
    Submodule.add_mem _ (Submodule.smul_mem _ _ hG) (Submodule.smul_mem _ _ (derivation_mem D
      (cofactor_mem hS (fun r s => (hpar r s).2) hP))),
    ⟨_, (hGN.smul _).add ((hD.mono (by omega)).smul _)⟩, ?_, ?_⟩
  · rw [quantumOperator_eq (mul_mem (exp_mem hS) hP), comap_add, comap_smul, comap_smul, h₁,
      comap_derivation_boundaryDerivative,
      comap_exp_mul (twist_of_hasDegree_zero hdeg) fun r s => (hpar r s).1, derivation_mul,
      derivation_exp _ hk, derivation_onParameters_lineQuadratic, zero_mul', zero_mul', zero_add,
      twist_exp hk, mul_add', BVBFV.mul_smul', BVBFV.mul_smul']
  · rw [gaussianExpectation_add (hGN.smul _) (hD.smul _), gaussianExpectation_smul,
      gaussianExpectation_smul, h₂, quantumOperator_eq (FurtherNotions.WickParts.gaussianExpectation_mem hg
        (cofactor_mem hS (fun r s => (hpar r s).2) hP)), derivation_gaussianExpectation _
        (fun r s => even_of_inv_apply_ne_zero hdet fun r s => (hpar r s).1) hg]

/-- **The fibre integral of a solution of the master equation is a solution.** -/
theorem SolvesMasterEquation.of_isPushforward
    (h : IsPushforward b Φ L Q ħ (fun v => T v • mul (exp S) P) Ψ₀)
    (hΨ : SolvesMasterEquation b ħ fun v => T v • mul (exp S) P) :
    SolvesMasterEquation b₀ ħ Ψ₀ := by
  intro u
  obtain ⟨m, e, f, v, G, hmem, -, -, -, -, -, -, hG, -, hval⟩ :=
    (isPushforward_quantumOperator hb hb₀ hΦ hL hħ hS hdeg h2 hQS hP hn h).2.2.2.2.2.2 u
  have hG0 : G = 0 := eq_of_exp_mul_eq (twist_lineQuadratic (fun r s => (even_and_symm hS hdeg
    (div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hħ))
    (fun r s => hQS _ _ _ (hmem r) _ (hmem s)) r s).1) (Complex.I / ħ)) (by
      refine hG.symm.trans ((congrArg (comap (fibreInclusion Φ e)) (hΨ v)).trans ?_)
      rw [mul_zero']
      exact map_zero (AddMonoidHom.mk' (comap (fibreInclusion Φ e)) (comap_add _)))
  refine hval.trans ?_
  rw [hG0]
  refine (congrArg _ ?_).trans (smul_zero _)
  simpa using gaussianExpectation_smul (ħ := ħ) (0 : ℂ)
    (0 : List (((GradedSpace.ofDegrees V₀).prod (boundaryFields M)).prod
      (lineSpace fun r => (e r).1)).Point → ℂ)

end BVBFV
