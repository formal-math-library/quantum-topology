/-
The glued state solves the modified quantum master equation.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Existence
import Canon.Lemmas.FieldTheory.BVBFV.Glued.SeamMaster
import Canon.Lemmas.FieldTheory.BVBFV.SeamComplex

/-!
# The master equation for the glued state

The exponent of the glued state is the glued functional on restricted fields; restriction
commutes with the exterior derivative, and the residual fields of the pieces split the bracket,
so the equation across the seam gives that of the glued state.

## Main results

* `BVBFV.BoundaryGluing.outerExtension_formsOnDeriv`: extension commutes with the derivative.
* `BVBFV.BoundaryGluing.solvesMasterEquation_gluedState`: the master equation.
-/

open scoped Manifold ContDiff
open Manifold Module Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- A substitution on two entries. -/
theorem comap_pair {W' W : GradedSpace} (L : GradedMap W' W 0) (f : List W.Point → ℂ)
    (x y : W'.Point) :
    comap L f [x, y] =
      ((L.apply x).map fun z => ((L.apply y).map fun z' => f [z, z']).sum).sum := by
  simp only [comap_cons, comap_nil, insertion]

namespace BoundaryGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

/-- The extension to the pieces commutes with the exterior derivative. -/
theorem outerExtension_formsOnDeriv {s : Set P.N} (hs : IsClopen s) {q : ℕ}
    (α : formsOn P s q) :
    G.outerExtension s (q + 1) (formsOnDeriv P s hs q α) =
      Manifold.extDeriv (𝓡 n) (G.outerExtension s q α) := by
  obtain ⟨hη, h0, h⟩ := G.outerExtension_spec α
  obtain ⟨-, k0, k⟩ := G.outerExtension_spec (formsOnDeriv P s hs q α)
  refine eq_of_pullback_eq_of_eq_zero (fun z => (G.bijective_mfderiv_outer z).2) k0
    (fun y hy => ?_) ?_
  · rw [Manifold.extDeriv_congr_of_eqOn (η' := 0) G.isClosed_range_outer.isOpen_compl
      (fun z hz => h0 z hz) hy]
    exact congrFun ((Manifold.extDerivLinear (𝓡 n) (P₁.N ⊕ P₂.N) q).map_zero) _
  · rw [k, ← extDeriv_pullback hη G.outer_spec.1, h]
    rfl

/-- The restriction to the first piece commutes with the exterior derivative. -/
theorem restrictLeft_formsOnDeriv {s : Set P.N} {s₁ : Set P₁.N}
    (h : ∀ w y, G.outer w = Sum.inl y → w ∈ s → y ∈ s₁) (hs : IsClopen s) (hs₁ : IsClopen s₁)
    {q : ℕ} (α : formsOn P s q) :
    G.restrictLeft h (q + 1) (formsOnDeriv P s hs q α) =
      formsOnDeriv P₁ s₁ hs₁ q (G.restrictLeft h q α) := by
  refine Subtype.ext ?_
  show pullback _ _ _ (G.outerExtension s (q + 1) _) =
    Manifold.extDeriv _ (pullback _ _ _ (G.outerExtension s q α))
  rw [G.outerExtension_formsOnDeriv hs,
    extDeriv_pullback (G.outerExtension_spec α).1 ContMDiff.inl]

/-- The restriction to the second piece commutes with the exterior derivative. -/
theorem restrictRight_formsOnDeriv {s : Set P.N} {s₂ : Set P₂.N}
    (h : ∀ w y, G.outer w = Sum.inr y → w ∈ s → y ∈ s₂) (hs : IsClopen s) (hs₂ : IsClopen s₂)
    {q : ℕ} (α : formsOn P s q) :
    G.restrictRight h (q + 1) (formsOnDeriv P s hs q α) =
      formsOnDeriv P₂ s₂ hs₂ q (G.restrictRight h q α) := by
  refine Subtype.ext ?_
  show pullback _ _ _ (G.outerExtension s (q + 1) _) =
    Manifold.extDeriv _ (pullback _ _ _ (G.outerExtension s q α))
  rw [G.outerExtension_formsOnDeriv hs,
    extDeriv_pullback (G.outerExtension_spec α).1 ContMDiff.inr]

/-- The boundary derivative commutes with the restriction to the first piece. -/
theorem map_leftRestriction_apply : ∀ x : (gluedFields G).Point,
    ((boundaryDerivative P).apply x).map G.leftRestriction =
      (boundaryDerivative P₁).apply (G.leftRestriction x)
  | ⟨Sum.inl ⟨_⟩, _⟩ => rfl
  | ⟨Sum.inr (Sum.inl q), α⟩ => by
    simp only [GradedMap.apply, boundaryDerivative, leftRestriction, List.map_cons, List.map_nil]
    erw [map_zsmul, G.restrictLeft_formsOnDeriv G.outer_aPart_left P.isClopen_aPart
      P₁.isClopen_aPart]
    rfl
  | ⟨Sum.inr (Sum.inr q), β⟩ => by
    simp only [GradedMap.apply, boundaryDerivative, leftRestriction, List.map_cons, List.map_nil]
    erw [map_zsmul, G.restrictLeft_formsOnDeriv G.outer_bPart_left P.isClopen_aPart.compl
      P₁.isClopen_aPart.compl]
    rfl

/-- The boundary derivative commutes with the restriction to the second piece. -/
theorem map_rightRestriction_apply : ∀ x : (gluedFields G).Point,
    ((boundaryDerivative P).apply x).map G.rightRestriction =
      (boundaryDerivative P₂).apply (G.rightRestriction x)
  | ⟨Sum.inl ⟨_⟩, _⟩ => rfl
  | ⟨Sum.inr (Sum.inl q), α⟩ => by
    simp only [GradedMap.apply, boundaryDerivative, rightRestriction, List.map_cons, List.map_nil]
    erw [map_zsmul, G.restrictRight_formsOnDeriv G.outer_aPart_right P.isClopen_aPart
      P₂.isClopen_aPart]
    rfl
  | ⟨Sum.inr (Sum.inr q), β⟩ => by
    simp only [GradedMap.apply, boundaryDerivative, rightRestriction, List.map_cons, List.map_nil]
    erw [map_zsmul, G.restrictRight_formsOnDeriv G.outer_bPart_right P.isClopen_aPart.compl
      P₂.isClopen_aPart.compl]
    rfl

variable {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
  {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}

/-- The dual vector of a form of the first factor. -/
theorem dualVector_pairForm_fst (h₁ : IsOddSymplectic b₁) (h₂ : IsOddSymplectic b₂) (g : ℤ)
    (φ : ResidualFields P₁ g →ₗ[ℝ] ℝ) :
    dualVector (pairForm b₁ b₂) g
        (φ ∘ₗ LinearMap.fst ℝ (ResidualFields P₁ g) (ResidualFields P₂ g)) =
      (dualVector b₁ g φ, 0) := by
  have h := isOddSymplectic_pairForm h₁ h₂
  refine sub_eq_zero.1 (h.eq_zero_of_pairing (g := g) (by ring) fun v => ?_)
  rw [map_sub, h.pairing_dualVector, pairForm_apply, map_zero, add_zero, h₁.pairing_dualVector]
  simp

/-- The dual vector of a form of the second factor. -/
theorem dualVector_pairForm_snd (h₁ : IsOddSymplectic b₁) (h₂ : IsOddSymplectic b₂) (g : ℤ)
    (φ : ResidualFields P₂ g →ₗ[ℝ] ℝ) :
    dualVector (pairForm b₁ b₂) g
        (φ ∘ₗ LinearMap.snd ℝ (ResidualFields P₁ g) (ResidualFields P₂ g)) =
      (0, dualVector b₂ g φ) := by
  have h := isOddSymplectic_pairForm h₁ h₂
  refine sub_eq_zero.1 (h.eq_zero_of_pairing (g := g) (by ring) fun v => ?_)
  rw [map_sub, h.pairing_dualVector, pairForm_apply, map_zero, zero_add, h₂.pairing_dualVector]
  simp

variable (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂) {ħ : ℝ} (hħ : ħ ≠ 0)

/-- The exponent on two entries. -/
theorem gluedExponent_pair_entries (x y : (gluedFields G).Point) :
    G.gluedExponent G₁ G₂ hħ [x, y] =
      (G.seamData G₁ G₂ ħ hħ).glued
          [leftEntry _ (G.leftRestriction x), leftEntry _ (G.leftRestriction y)] +
        (G.seamData G₁ G₂ ħ hħ).glued
          [leftEntry _ (G.leftRestriction x), rightEntry _ (G.rightRestriction y)] +
        ((G.seamData G₁ G₂ ħ hħ).glued
            [rightEntry _ (G.rightRestriction x), leftEntry _ (G.leftRestriction y)] +
          (G.seamData G₁ G₂ ħ hħ).glued
            [rightEntry _ (G.rightRestriction x), rightEntry _ (G.rightRestriction y)]) := by
  simp only [gluedExponent, comap_pair, restrictionMap_apply, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]

/-- The exponent against a residual vector of the first piece. -/
theorem gluedExponent_residual_fst {g : ℤ} (u : ResidualFields P₁ g) (x : (gluedFields G).Point) :
    G.gluedExponent G₁ G₂ hħ [leftPoint _ ((u, 0) : PairResidual P₁ P₂ g), x] =
      (G.seamData G₁ G₂ ħ hħ).glued
          [leftEntry _ (leftPoint _ u), leftEntry _ (G.leftRestriction x)] +
        (G.seamData G₁ G₂ ħ hħ).glued
          [leftEntry _ (leftPoint _ u), rightEntry _ (G.rightRestriction x)] := by
  have h0 : ∀ z, (G.seamData G₁ G₂ ħ hħ).glued
      [rightEntry _ (leftPoint _ (0 : ResidualFields P₂ g)), z] = 0 := fun z => by
    rw [← zero_smul ℝ (0 : ResidualFields P₂ g)]
    exact ((G.seamData G₁ G₂ ħ hħ).isQuadratic_glued.1.2.1 [] [z] _ 0 _).trans (zero_smul ℝ _)
  rw [gluedExponent_pair_entries]
  exact (congrArg₂ (· + ·) rfl ((congrArg₂ (· + ·) (h0 _) (h0 _)).trans (add_zero 0))).trans
    (add_zero _)

/-- The exponent against a residual vector of the second piece. -/
theorem gluedExponent_residual_snd {g : ℤ} (u : ResidualFields P₂ g) (x : (gluedFields G).Point) :
    G.gluedExponent G₁ G₂ hħ [leftPoint _ ((0, u) : PairResidual P₁ P₂ g), x] =
      (G.seamData G₁ G₂ ħ hħ).glued
          [rightEntry _ (leftPoint _ u), leftEntry _ (G.leftRestriction x)] +
        (G.seamData G₁ G₂ ħ hħ).glued
          [rightEntry _ (leftPoint _ u), rightEntry _ (G.rightRestriction x)] := by
  have h0 : ∀ z, (G.seamData G₁ G₂ ħ hħ).glued
      [leftEntry _ (leftPoint _ (0 : ResidualFields P₁ g)), z] = 0 := fun z => by
    rw [← zero_smul ℝ (0 : ResidualFields P₁ g)]
    exact ((G.seamData G₁ G₂ ħ hħ).isQuadratic_glued.1.2.1 [] [z] _ 0 _).trans (zero_smul ℝ _)
  rw [gluedExponent_pair_entries]
  exact (congrArg₂ (· + ·) ((congrArg₂ (· + ·) (h0 _) (h0 _)).trans (add_zero 0)) rfl).trans
    (zero_add _)

/-- The bracket of the exponent is that across the seam, summed over restrictions. -/
theorem pairBracket_gluedExponent (h₁ : IsOddSymplectic b₁) (h₂ : IsOddSymplectic b₂) (g : ℤ)
    (x y : (gluedFields G).Point) :
    pairBracket (pairForm b₁ b₂) (G.gluedExponent G₁ G₂ hħ) g x y =
      G.seamBracket G₁ G₂ hħ b₁ b₂ g (leftEntry _ (G.leftRestriction x))
          (leftEntry _ (G.leftRestriction y)) +
        G.seamBracket G₁ G₂ hħ b₁ b₂ g (leftEntry _ (G.leftRestriction x))
          (rightEntry _ (G.rightRestriction y)) +
        (G.seamBracket G₁ G₂ hħ b₁ b₂ g (rightEntry _ (G.rightRestriction x))
            (leftEntry _ (G.leftRestriction y)) +
          G.seamBracket G₁ G₂ hħ b₁ b₂ g (rightEntry _ (G.rightRestriction x))
            (rightEntry _ (G.rightRestriction y))) := by
  have := h₁.1 g
  have := h₂.1 g
  set e₁ := Basis.ofVectorSpace ℝ (ResidualFields P₁ g)
  set e₂ := Basis.ofVectorSpace ℝ (ResidualFields P₂ g)
  rw [pairBracket_eq_sum (isOddSymplectic_pairForm h₁ h₂) (G.isQuadratic_gluedExponent G₁ G₂ hħ).1
    (e₁.prod e₂), Fintype.sum_sum_type]
  have c₁ : ∀ i, (e₁.prod e₂).coord (Sum.inl i) =
      e₁.coord i ∘ₗ LinearMap.fst ℝ (ResidualFields P₁ g) (ResidualFields P₂ g) := fun i =>
    LinearMap.ext fun v => by simp
  have c₂ : ∀ i, (e₁.prod e₂).coord (Sum.inr i) =
      e₂.coord i ∘ₗ LinearMap.snd ℝ (ResidualFields P₁ g) (ResidualFields P₂ g) := fun i =>
    LinearMap.ext fun v => by simp
  have a₁ : ∀ i, (e₁.prod e₂) (Sum.inl i) = ((e₁ i, 0) : PairResidual P₁ P₂ g) := fun i =>
    Prod.ext (Basis.prod_apply_inl_fst e₁ e₂ i) (Basis.prod_apply_inl_snd e₁ e₂ i)
  have a₂ : ∀ i, (e₁.prod e₂) (Sum.inr i) = ((0, e₂ i) : PairResidual P₁ P₂ g) := fun i =>
    Prod.ext (Basis.prod_apply_inr_fst e₁ e₂ i) (Basis.prod_apply_inr_snd e₁ e₂ i)
  simp only [c₁, c₂, a₁, a₂, dualVector_pairForm_fst h₁ h₂, dualVector_pairForm_snd h₁ h₂,
    gluedExponent_residual_fst, gluedExponent_residual_snd, seamBracket, finsum_eq_sum_of_fintype,
    conjugatePair]
  simp only [Finset.sum_add_distrib, mul_add, add_mul]
  abel

/-- The derivative of the exponent is that across the seam, summed over restrictions. -/
theorem derivation_gluedExponent (x y : (gluedFields G).Point) :
    derivation (boundaryDerivative P) (G.gluedExponent G₁ G₂ hħ) [x, y] =
      derivation ((boundaryDerivative P₁).prodMap (boundaryDerivative P₂))
          (G.seamData G₁ G₂ ħ hħ).glued
          [leftEntry _ (G.leftRestriction x), leftEntry _ (G.leftRestriction y)] +
        derivation ((boundaryDerivative P₁).prodMap (boundaryDerivative P₂))
          (G.seamData G₁ G₂ ħ hħ).glued
          [leftEntry _ (G.leftRestriction x), rightEntry _ (G.rightRestriction y)] +
        (derivation ((boundaryDerivative P₁).prodMap (boundaryDerivative P₂))
            (G.seamData G₁ G₂ ħ hħ).glued
            [rightEntry _ (G.rightRestriction x), leftEntry _ (G.leftRestriction y)] +
          derivation ((boundaryDerivative P₁).prodMap (boundaryDerivative P₂))
            (G.seamData G₁ G₂ ħ hħ).glued
            [rightEntry _ (G.rightRestriction x), rightEntry _ (G.rightRestriction y)]) := by
  simp only [derivation_pair, gluedExponent_pair_entries, GradedMap.prodMap_apply_left,
    GradedMap.prodMap_apply_right, ← G.map_leftRestriction_apply, ← G.map_rightRestriction_apply,
    List.map_map, List.sum_map_add, Function.comp_def]
  have hl : ((stateFields P₁).prod (stateFields P₂)).degree
      (leftEntry (stateFields P₂) (G.leftRestriction x)).1 = (gluedFields G).degree x.1 :=
    G.degree_leftRestriction x
  have hr : ((stateFields P₁).prod (stateFields P₂)).degree
      (rightEntry (stateFields P₁) (G.rightRestriction x)).1 = (gluedFields G).degree x.1 :=
    G.degree_rightRestriction x
  rw [hl, hr]
  ring

/-- **The glued exponential is killed by the quantum operator.** -/
theorem quantumOperator_exp_gluedExponent (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) :
    quantumOperator (pairForm b₁ b₂) ħ (exp (G.gluedExponent G₁ G₂ hħ)) = 0 := by
  have h₁ := hb₁.isOddSymplectic P₁
  have h₂ := hb₂.isOddSymplectic P₂
  have hb := isOddSymplectic_pairForm h₁ h₂
  refine quantumOperator_exp_eq_zero_of_pair hb (G.isQuadratic_gluedExponent G₁ G₂ hħ) fun x y => ?_
  have hs₁ : h₁.2.1.toFinset ⊆ hb.2.1.toFinset := fun g hg => hb.2.1.mem_toFinset.2 (by
    have : Nontrivial (ResidualFields P₁ g) := h₁.2.1.mem_toFinset.1 hg
    exact inferInstanceAs (Nontrivial (ResidualFields P₁ g × ResidualFields P₂ g)))
  have hs₂ : h₂.2.1.toFinset ⊆ hb.2.1.toFinset := fun g hg => hb.2.1.mem_toFinset.2 (by
    have : Nontrivial (ResidualFields P₂ g) := h₂.2.1.mem_toFinset.1 hg
    exact inferInstanceAs (Nontrivial (ResidualFields P₁ g × ResidualFields P₂ g)))
  simp only [G.pairBracket_gluedExponent G₁ G₂ hħ h₁ h₂, G.derivation_gluedExponent G₁ G₂ hħ,
    Finset.sum_add_distrib]
  linear_combination
    G.seam_master G₁ G₂ hħ hb₁ hb₂ hs₁ hs₂ (leftEntry _ (G.leftRestriction x))
        (leftEntry _ (G.leftRestriction y)) +
      G.seam_master G₁ G₂ hħ hb₁ hb₂ hs₁ hs₂ (leftEntry _ (G.leftRestriction x))
        (rightEntry _ (G.rightRestriction y)) +
      G.seam_master G₁ G₂ hħ hb₁ hb₂ hs₁ hs₂ (rightEntry _ (G.rightRestriction x))
        (leftEntry _ (G.leftRestriction y)) +
      G.seam_master G₁ G₂ hħ hb₁ hb₂ hs₁ hs₂ (rightEntry _ (G.rightRestriction x))
        (rightEntry _ (G.rightRestriction y))

include hħ in
/-- **The glued state solves the modified quantum master equation.** -/
theorem solvesMasterEquation_gluedState (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) {T₁ : GradedBasis (ResidualFields P₁) → ℂ}
    {T₂ : GradedBasis (ResidualFields P₂) → ℂ}
    {Ψ : GradedBasis (PairResidual P₁ P₂) → List (gluedFields G).Point → ℂ}
    (hΨ : IsGluedState G ħ (perturbativeState G₁ ħ T₁) (perturbativeState G₂ ħ T₂) Ψ) :
    SolvesMasterEquation (pairForm b₁ b₂) ħ Ψ := by
  intro e
  obtain ⟨c, hc⟩ := G.exists_gluedState_eq_exp G₁ G₂ hħ hΨ
  have h := G.quantumOperator_exp_gluedExponent G₁ G₂ hħ hb₁ hb₂
  rw [hc e, quantumOperator_smul (isOddSymplectic_pairForm (hb₁.isOddSymplectic P₁)
    (hb₂.isOddSymplectic P₂)), h, smul_zero]

end BoundaryGluing

end BVBFV
