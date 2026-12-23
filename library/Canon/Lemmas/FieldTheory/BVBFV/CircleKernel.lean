/-
An integral over the circle as a regular functional, and the quantum operator on conjugate points.
-/
import Canon.Lemmas.FieldTheory.BVBFV.BoundarySquare
import Canon.Lemmas.FieldTheory.BVBFV.CircleSolution
import Canon.Lemmas.FieldTheory.BVBFV.ClosureDerivation
import Canon.Lemmas.FieldTheory.BVBFV.ConjugatePair
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.Degree
import Canon.Lemmas.FieldTheory.BVBFV.Laplacian
import Canon.Lemmas.FieldTheory.BVBFV.State.ChartBridge
import Canon.Lemmas.FieldTheory.BVBFV.State.Regular
import Canon.Lemmas.FieldTheory.BVBFV.WedgeIntegralLinear
import Canon.Lemmas.Manifold.Integral.WedgeNondegenerate

/-!
# Regular functionals on the circle

For one conjugate pair of residual coordinates the quantum operator on a few arguments is read
off from the values at one list.  On a planar surface in the `A`-representation the integral of a function
against the one-form part of `𝔸` is regular, and for some function it does not vanish on exact
forms.

## Main results

* `BVBFV.CircleKernel.quantumOperator_unitPoints`, `BVBFV.CircleKernel.quantumOperator_dPoint`
* `BVBFV.CircleKernel.isRegular_integralWith`
* `BVBFV.CircleKernel.exists_integral_dPoint_ne_zero`
-/

open Module Manifold BVBFV.ConjugatePair
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.CircleKernel

section

variable {n : ℕ} {P : PolarisedManifold n}

/-- The residual vector of degree `g` with all entries one. -/
def unitPoint (P : PolarisedManifold n) (g : ℤ) : (fields P (pair 0)).Point :=
  leftPoint (boundaryFields P) (g := g) (fun _ => 1 : pair 0 g)

/-- The degree of a residual coordinate. -/
theorem degree_residual (g : ℤ) : (fields P (pair 0)).degree (Sum.inl ⟨g⟩) = g :=
  rfl

/-- The degree of a field of the `A`-representation. -/
theorem degree_aField (q : ℕ) :
    (fields P (pair 0)).degree (Sum.inr (Sum.inl q)) = 1 - (q : ℤ) :=
  rfl

/-- A vector of a line is its entry times the unit vector. -/
theorem eq_entrySum_smul {d g : ℤ} (h : dim d g = 1) (v : pair d g) :
    v = entrySum d g v • (fun _ => 1 : pair d g) := by
  funext i
  simp [entrySum_apply h v i]

/-- The value at two residual vectors scales with them. -/
theorem apply_leftPoint_leftPoint {f : List (fields P (pair 0)).Point → ℂ}
    (hf : f ∈ formalFunctionals (fields P (pair 0)) ℂ) {g h : ℤ} (hg : dim 0 g = 1)
    (hh : dim 0 h = 1) (v : pair 0 g) (w : pair 0 h) (l : List (fields P (pair 0)).Point) :
    f (leftPoint (boundaryFields P) w :: leftPoint (boundaryFields P) v :: l) =
      ((entrySum 0 g v * entrySum 0 h w : ℝ) : ℂ) * f (unitPoint P h :: unitPoint P g :: l) := by
  have h1 := hf.2.1 [] (leftPoint (boundaryFields P) v :: l) (Sum.inl ⟨h⟩) (entrySum 0 h w)
    (fun _ => 1 : pair 0 h)
  have h2 := hf.2.1 [unitPoint P h] l (Sum.inl ⟨g⟩) (entrySum 0 g v) (fun _ => 1 : pair 0 g)
  simp only [List.nil_append, List.cons_append, Complex.real_smul] at h1 h2
  conv_lhs => rw [eq_entrySum_smul hh w]
  refine h1.trans ?_
  conv_lhs => rw [eq_entrySum_smul hg v]
  refine (congrArg _ h2).trans ?_
  push_cast
  ring_nf
  rfl

/-- **The Laplacian of the pair** is the value at the two unit vectors. -/
theorem laplacian_pair {f : List (fields P (pair 0)).Point → ℂ}
    (hf : f ∈ formalFunctionals (fields P (pair 0)) ℂ) (l : List (fields P (pair 0)).Point) :
    laplacian (form 0) f l = f (unitPoint P (-1) :: unitPoint P 0 :: l) := by
  have hterm : ∀ g : ℤ, g = 0 ∨ g = -1 →
      (∑ᶠ i : Basis.ofVectorSpaceIndex ℝ (pair 0 g),
        f (leftPoint (boundaryFields P)
            (dualVector (form 0) g ((Basis.ofVectorSpace ℝ (pair 0 g)).coord i)) ::
          leftPoint (boundaryFields P) (Basis.ofVectorSpace ℝ (pair 0 g) i) :: l)) =
        f (unitPoint P (-1) :: unitPoint P 0 :: l) := by
    intro g hg
    have h1 : dim 0 g = 1 := if_pos (by omega)
    have h2 : dim 0 (-1 - g) = 1 := if_pos (by omega)
    rw [finsum_eq_sum_of_fintype]
    simp only [apply_leftPoint_leftPoint hf h1 h2, entrySum_dualVector, Complex.ofReal_one,
      one_mul, Finset.sum_const, Finset.card_univ]
    rw [← finrank_eq_card_basis (Basis.ofVectorSpace ℝ (pair 0 g)), finrank_fin_fun, h1, one_smul]
    rcases hg with rfl | rfl
    · rfl
    · rw [show (-1 - -1 : ℤ) = 0 by norm_num]
      exact (hf.2.2 [] l (unitPoint P 0) (unitPoint P (-1))).trans (by
        simp [koszulSign, unitPoint, leftPoint, degree_residual])
  rw [laplacian, finsum_eq_sum_of_support_subset (s := {0, -1}) _ ?_]
  · rw [Finset.sum_pair (by norm_num), hterm 0 (Or.inl rfl), hterm (-1) (Or.inr rfl),
      Complex.real_smul]
    push_cast
    ring
  · intro g hg
    by_contra hne
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hne
    have : IsEmpty (Fin (dim 0 g)) := by rw [dim, if_neg (by omega)]; infer_instance
    refine hg ?_
    have hz : ∀ i, Basis.ofVectorSpace ℝ (pair 0 g) i = 0 := fun i => Subsingleton.elim _ _
    exact finsum_eq_zero_of_forall_eq_zero fun i => absurd (hz i) (Basis.ne_zero _ i)

end

variable {P : PolarisedManifold 1}

/-- The exterior derivative of a function on the part in the `A`-representation, as a field. -/
def dPoint (α : formsOn P P.aPart 0) : (fields P (pair 0)).Point :=
  ⟨Sum.inr (Sum.inl 1), formsOnDeriv P P.aPart P.isClopen_aPart 0 α⟩

/-- The quantum operator on two unit vectors and a function sees only the boundary operator. -/
theorem quantumOperator_unitPoints {f : List (fields P (pair 0)).Point → ℂ}
    (hf : f ∈ formalFunctionals (fields P (pair 0)) ℂ) (ħ : ℝ) (α : formsOn P P.aPart 0) :
    quantumOperator (form 0) ħ f
        [unitPoint P (-1), unitPoint P 0, ⟨Sum.inr (Sum.inl 0), α⟩] =
      Complex.I * ħ * f [unitPoint P (-1), unitPoint P 0, dPoint α] := by
  have hΔ : laplacian (form 0) f
      [unitPoint P (-1), unitPoint P 0, ⟨Sum.inr (Sum.inl 0), α⟩] = 0 := by
    rw [laplacian_pair hf]
    have h1 := hf.2.2 [unitPoint P (-1)] [unitPoint P 0, ⟨Sum.inr (Sum.inl 0), α⟩]
      (unitPoint P 0) (unitPoint P (-1))
    have h2 := hf.2.2 [] [unitPoint P 0, unitPoint P 0, ⟨Sum.inr (Sum.inl 0), α⟩]
      (unitPoint P (-1)) (unitPoint P (-1))
    simp [koszulSign, unitPoint, leftPoint, degree_residual] at h1 h2 ⊢
    linear_combination h1 + h2 / 2
  have h3 := hf.2.1 [unitPoint P (-1), unitPoint P 0] [] (Sum.inr (Sum.inl 1)) (-1)
    (formsOnDeriv P P.aPart P.isClopen_aPart 0 α)
  have hD : derivation (boundaryDerivative P) f
      [unitPoint P (-1), unitPoint P 0, ⟨Sum.inr (Sum.inl 0), α⟩] =
        f [unitPoint P (-1), unitPoint P 0, dPoint α] := by
    have h0 : ∀ g, (boundaryDerivative P).apply (unitPoint P g) = [] := fun _ => rfl
    simp only [derivation, derivationAux, h0, List.map_nil, List.sum_nil, mul_zero, zero_add,
      add_zero, show (boundaryDerivative P).apply
        (⟨Sum.inr (Sum.inl 0), α⟩ : (fields P (pair 0)).Point) =
        [(⟨Sum.inr (Sum.inl 1), (-1 : ℝ) • formsOnDeriv P P.aPart P.isClopen_aPart 0 α⟩ :
          (fields P (pair 0)).Point)] from by
        simp [GradedMap.apply, boundaryDerivative]; rfl,
      List.map_cons, List.sum_cons, List.nil_append, List.cons_append]
    simp only [List.cons_append, List.nil_append] at h3
    refine (congrArg _ h3).trans ?_
    simp [koszulSign, GradedSpace.listDegree, unitPoint, leftPoint, degree_residual, dPoint]
  simp [quantumOperator, hΔ, abelianBoundaryOperator_eq P ħ hf, hD]

/-- The quantum operator on an exact one-form sees only the Laplacian. -/
theorem quantumOperator_dPoint {f : List (fields P (pair 0)).Point → ℂ}
    (hf : f ∈ formalFunctionals (fields P (pair 0)) ℂ) (ħ : ℝ) (α : formsOn P P.aPart 0) :
    quantumOperator (form 0) ħ f [dPoint α] =
      (ħ : ℂ) ^ 2 * f [unitPoint P (-1), unitPoint P 0, dPoint α] := by
  have hz : formsOnDeriv P P.aPart P.isClopen_aPart 1
      (formsOnDeriv P P.aPart P.isClopen_aPart 0 α) = 0 :=
    Subtype.ext (Manifold.extDeriv_extDeriv α.2.1)
  have h3 := apply_zero_cons hf (Sum.inr (Sum.inl 2)) []
  have hD : derivation (boundaryDerivative P) f [dPoint α] = 0 := by
    show _ * _ + _ = (0 : ℂ)
    rw [show (boundaryDerivative P).apply (dPoint α) = [(⟨Sum.inr (Sum.inl 2),
      ((((1 : ℤ) - 1).negOnePow : ℤˣ) : ℤ) • formsOnDeriv P P.aPart P.isClopen_aPart 1
        (formsOnDeriv P P.aPart P.isClopen_aPart 0 α)⟩ : (fields P (pair 0)).Point)] from rfl, hz,
      smul_zero]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.nil_append,
      derivationAux, add_zero]
    exact mul_eq_zero_of_right _ h3
  simp [quantumOperator, laplacian_pair hf, abelianBoundaryOperator_eq P ħ hf, hD,
    Complex.real_smul]

/-! ### The circle -/

/-- The surface with its boundary in the `A`-representation. -/
def surface : PolarisedManifold 1 :=
  { CircleSolution.surface with aPart := Set.univ, isClopen_aPart := isClopen_univ }

/-- The integral of `g` against a one-form, at a point of the fields. -/
def integralAt (g : formsOn surface surface.aPart 0) : (fields surface (pair 0)).Point → ℝ
  | ⟨Sum.inr (Sum.inl 1), α⟩ => boundaryWedgeIntegral g.1 α.1
  | _ => 0

/-- The linear functional `∫ g 𝔸`. -/
def integralWith (g : formsOn surface surface.aPart 0) : List (fields surface (pair 0)).Point → ℂ
  | [x] => integralAt g x
  | _ => 0

/-- The integral is a formal functional. -/
theorem integralWith_mem (g : formsOn surface surface.aPart 0) :
    integralWith g ∈ formalFunctionals (fields surface (pair 0)) ℂ := by
  refine ⟨?_, ?_, ?_⟩
  · intro pre post i v v'
    rcases pre with _ | ⟨x, _ | ⟨y, pre⟩⟩ <;> rcases post with _ | ⟨z, post⟩ <;>
      simp [integralWith]
    rcases i with i | (_ | _ | q) | q <;> simp [integralAt]
    exact_mod_cast integral_wedgeForms_add_right surface.boundaryOrientation g.2.1 v.2.1 v'.2.1
  · intro pre post i r v
    rcases pre with _ | ⟨x, _ | ⟨y, pre⟩⟩ <;> rcases post with _ | ⟨z, post⟩ <;>
      simp [integralWith]
    rcases i with i | (_ | _ | q) | q <;> simp [integralAt]
    exact_mod_cast integral_wedgeForms_smul_right surface.boundaryOrientation r g.1 v.1
  · intro pre post x y
    rcases pre with _ | ⟨p, _ | ⟨q, pre⟩⟩ <;> simp [integralWith]

/-- The integral has degree zero. -/
theorem hasDegree_integralWith (g : formsOn surface surface.aPart 0) :
    HasDegree 0 (integralWith g) := by
  intro l hl
  rcases l with _ | ⟨⟨i, v⟩, _ | ⟨y, l⟩⟩ <;> try rfl
  rcases i with i | (_ | _ | q) | q <;> simp [integralWith, integralAt]
  exact absurd (by simp [GradedSpace.listDegree, degree_aField]) hl

/-- **The integral is a regular functional.** -/
theorem isRegular_integralWith (g : formsOn surface surface.aPart 0) :
    IsRegular (integralWith g) := by
  refine (isRegular_iff _).2 ⟨integralWith_mem g, fun r m i => ?_⟩
  rcases m with _ | _ | m
  · exact mem_kernelFunctions_zero i _
  · rcases r with _ | ⟨x, r⟩
    · by_cases hi : i 0 = Sum.inl 1
      · convert kernelValue_mem_kernelFunctions i (isSmoothKernel_singleKernel g.2.1) using 1
        funext β
        rw [kernelValue_singleKernel]
        simp only [boundaryValue, residualList, List.map_nil, List.nil_append, List.ofFn_succ,
          List.ofFn_zero, boundaryPoint]
        generalize β 0 = b
        revert b
        rw [hi]
        intro b
        rfl
      · convert (kernelFunctions i).zero_mem using 1
        funext β
        simp only [boundaryValue, residualList, List.map_nil, List.nil_append, List.ofFn_succ,
          List.ofFn_zero, boundaryPoint, integralWith, Pi.zero_apply]
        generalize β 0 = b
        revert b
        generalize hj : i 0 = j at hi
        intro b
        rcases j with (_ | _ | q) | q <;> first | exact absurd rfl hi | simp [integralAt]
    · convert (kernelFunctions i).zero_mem using 1
      funext β
      simp [boundaryValue, residualList, integralWith]
  · convert (kernelFunctions i).zero_mem using 1
    funext β
    simp only [boundaryValue, Pi.zero_apply, List.ofFn_succ]
    rcases residualList r with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> simp [integralWith]

/-- The functional `(∫ g 𝔸) x ξ`. -/
def pairTimesIntegral (g : formsOn surface surface.aPart 0) : List (fields surface (pair 0)).Point → ℂ :=
  mul (integralWith g) (dualPair (P := surface) 0 1)

/-- It is regular. -/
theorem isRegular_pairTimesIntegral (g : formsOn surface surface.aPart 0) :
    IsRegular (pairTimesIntegral g) :=
  (isRegular_integralWith g).mul
    (isRegular_of_isResidual (dualPair_mem 0 1) (isResidual_dualPair 0 1))

/-- It has degree minus one. -/
theorem hasDegree_pairTimesIntegral (g : formsOn surface surface.aPart 0) :
    HasDegree (-1) (pairTimesIntegral g) := by
  simpa [pairTimesIntegral] using (hasDegree_integralWith g).mul (hasDegree_dualPair 0 1)

/-- Its value on the unit vectors and an exact form. -/
theorem pairTimesIntegral_apply (g α : formsOn surface surface.aPart 0) :
    pairTimesIntegral g [unitPoint surface (-1), unitPoint surface 0, dPoint α] =
      integralWith g [dPoint α] := by
  simp [pairTimesIntegral, mul, splits, integralWith, integralAt, dualPair, coordAt, unitPoint,
    leftPoint, dPoint, koszulSign, GradedSpace.listDegree, degree_residual, degree_aField,
    entrySum_apply (show dim 0 0 = 1 from rfl) _ (0 : Fin 1),
    entrySum_apply (show dim 0 (-1) = 1 from rfl) _ (0 : Fin 1)]

/-- The height of the circle, in the `A`-representation. -/
def height : formsOn surface surface.aPart 0 :=
  ⟨CircleSolution.height.1, CircleSolution.height.2.1, fun _ hz => absurd (Set.mem_univ _) hz⟩

/-- **Some such integral does not vanish on an exact form.** -/
theorem exists_integral_dPoint_ne_zero :
    ∃ g : formsOn surface surface.aPart 0, integralWith g [dPoint height] ≠ 0 := by
  by_contra h
  push Not at h
  have hθ : Manifold.extDeriv (𝓡 1) CircleSolution.height.1 = 0 :=
    eq_zero_of_forall_integral_wedge_eq_zero (M := surface.N) surface.boundaryOrientation (p := 0)
      (q := 1) rfl CircleSolution.height.2.1.extDeriv fun κ hκ => by
        have := h ⟨κ, hκ, fun _ hz => absurd (Set.mem_univ _) hz⟩
        exact Complex.ofReal_eq_zero.1 this
  refine CircleSolution.exists_derivAt_ne_zero ?_
  show ((CircleSolution.tilt CircleSolution.height : ℝ) : ℂ) = 0
  rw [Complex.ofReal_eq_zero]
  show Manifold.extDeriv (𝓡 1) CircleSolution.height.1 CircleSolution.top _ = 0
  rw [hθ]
  rfl

end BVBFV.CircleKernel

end
