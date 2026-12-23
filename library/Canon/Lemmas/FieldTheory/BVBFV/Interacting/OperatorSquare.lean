/-
The square of the boundary operator is given by nested collapses.
-/
import Canon.Lemmas.FieldTheory.BVBFV.DerivationSquare
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.OperatorDegree
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.BoundaryField

/-!
# The square of the boundary operator

`Ω₀` is the derivation of the linear field of the de Rham differential and `Ω_pert`, to every order
of the vertex variable, the operator of an odd collapsing field.  So `Ω ∘ Ω` is at each order a sum
over divisions of the list: on the first part it has the nested collapses and the differentials
inside them, the second part is left alone.

## Main definitions

* `BVBFV.boundaryMap`: the linear field of the differential.
* `BVBFV.squareValue`: the kernel of `Ω ∘ Ω`.

## Main results

* `BVBFV.coeff_boundaryOperator_boundaryOperator`: `Ω ∘ Ω` through this kernel.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type}

/-- The signed differential of the forms on a closed part, as a linear map. -/
def signedDerivativeLinear {s : Set N} (hs : IsClosed s) (r : ℤ) (q : ℕ) :
    sideForms n N s q →ₗ[ℝ] sideForms n N s (q + 1) where
  toFun := signedDerivative s r q
  map_add' α β := by
    refine Subtype.ext (funext fun y => ?_)
    show _ = (signedDerivative s r q α).1 y + (signedDerivative s r q β).1 y
    rw [signedDerivative_apply hs, signedDerivative_apply hs, signedDerivative_apply hs, ← smul_add]
    refine congrArg ((((r.negOnePow : ℤˣ) : ℤ) : ℝ) • ·) ?_
    exact congrFun (map_add (Manifold.extDerivLinear (𝓡 n) N q) ⟨α.1, α.2.1⟩ ⟨β.1, β.2.1⟩) y
  map_smul' c α := by
    refine Subtype.ext (funext fun y => ?_)
    show _ = c • (signedDerivative s r q α).1 y
    rw [signedDerivative_apply hs, signedDerivative_apply hs, smul_comm]
    exact congrArg ((((r.negOnePow : ℤˣ) : ℤ) : ℝ) • ·) (congrFun (Manifold.extDeriv_smul c α.1) y)

/-- The signed differential squares to zero. -/
theorem signedDerivativeLinear_comp {s : Set N} (hs : IsClosed s) (r r' : ℤ) (q : ℕ) :
    signedDerivativeLinear (n := n) hs r (q + 1) ∘ₗ signedDerivativeLinear (n := n) hs r' q = 0 := by
  refine LinearMap.ext fun α => Subtype.ext (funext fun y => ?_)
  show (signedDerivative s r (q + 1) (signedDerivative s r' q α)).1 y = 0
  rw [signedDerivative_apply hs]
  have e : (signedDerivative s r' q α).1 =
      (((r'.negOnePow : ℤˣ) : ℤ) : ℝ) • Manifold.extDeriv (𝓡 n) α.1 :=
    funext (signedDerivative_apply hs r' α)
  rw [e, Manifold.extDeriv_smul, Manifold.extDeriv_extDeriv α.2.1, smul_zero]
  simp

variable (G : GaugeData n M N) (hA : IsClopen G.aPart)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] in
include hA in
/-- Both parts are closed. -/
theorem isClosed_part (inA : Bool) : IsClosed (bif inA then G.aPart else G.aPartᶜ) := by
  cases inA
  · exact hA.2.isClosed_compl
  · exact hA.1

/-- The linear field of the de Rham differential of the composite fields. -/
def boundaryMap : GradedMap (G.variables ι) (G.variables ι) (-1) where
  components
    | Sum.inl _ => []
    | Sum.inr (inA, I, q) => [⟨Sum.inr (inA, I, q + 1),
        signedDerivativeLinear (isClosed_part G hA inA) (compositeDegree n inA I.1.length - q) q⟩]
  degree_eq
    | Sum.inl _, _, h => absurd h List.not_mem_nil
    | Sum.inr (inA, I, q), _, h => by
      obtain rfl := List.mem_singleton.1 h
      show compositeDegree n inA I.1.length - ((q + 1 : ℕ) : ℤ) = _ - (q : ℤ) + -1
      push_cast
      ring

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The images under the field are the differential. -/
theorem apply_boundaryMap (x : (G.variables ι).Point) :
    (boundaryMap G hA).apply x = boundaryDifferential G x := by
  rcases x with ⟨_ | ⟨inA, I, q⟩, v⟩ <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **`Ω₀` is a constant times the derivation of the differential.** -/
theorem boundaryDeRhamOperator_eq (F : List (G.variables ι).Point → StateRing) :
    boundaryDeRhamOperator G F = constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 •
      derivation (boundaryMap G hA) F := by
  suffices h : ∀ pre l, boundaryDeRhamAux G F pre l = derivationAux (boundaryMap G hA) F pre l from
    funext fun l => congrArg (_ * ·) (h [] l)
  intro pre l
  induction l generalizing pre with
  | nil => rfl
  | cons x l ih => rw [boundaryDeRhamAux, derivationAux, ih, apply_boundaryMap]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The differential squares to zero. -/
theorem derivation_boundaryMap_boundaryMap {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing) :
    derivation (boundaryMap G hA) (derivation (boundaryMap G hA) F) = 0 := by
  refine derivation_derivation odd_neg_one _ (fun i c hc c' hc' => ?_) hF
  rcases i with i | ⟨inA, I, q⟩
  · exact absurd hc List.not_mem_nil
  obtain rfl := List.mem_singleton.1 hc
  obtain rfl := List.mem_singleton.1 hc'
  exact signedDerivativeLinear_comp (isClosed_part G hA inA) _ _ q

/-- The coefficients up to the order `K` agree. -/
def AgreeUpTo (K : ℕ) (a b : StateRing) : Prop :=
  ∀ j ≤ K, PowerSeries.coeff j a = PowerSeries.coeff j b

/-- Agreement is kept by factors. -/
theorem AgreeUpTo.mul_left {K : ℕ} {a b : StateRing} (h : AgreeUpTo K a b) (c : StateRing) :
    AgreeUpTo K (c * a) (c * b) := fun j hj => by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  exact Finset.sum_congr rfl fun p hp => by
    rw [h p.2 (by have := Finset.mem_antidiagonal.1 hp; omega)]

/-- Agreement is kept by sums. -/
theorem AgreeUpTo.list_sum {α : Type*} {K : ℕ} (L : List α) {f g : α → StateRing}
    (h : ∀ a ∈ L, AgreeUpTo K (f a) (g a)) : AgreeUpTo K (L.map f).sum (L.map g).sum := by
  intro j hj
  simp only [map_list_sum, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun a ha => h a ha j hj)

/-- Agreement is kept by the operator of a collapsing field. -/
theorem AgreeUpTo.collapseField {W : GradedSpace.{0}} {K : ℕ}
    (κ : List W.Point → List (StateRing × List W.Point)) {F F' : List W.Point → StateRing}
    (h : ∀ l, AgreeUpTo K (F l) (F' l)) (l : List W.Point) :
    AgreeUpTo K (BVBFV.collapseField κ F l) (BVBFV.collapseField κ F' l) :=
  AgreeUpTo.list_sum _ fun _ _ => (AgreeUpTo.list_sum _ fun c _ => (h _).mul_left c.1).mul_left _

/-- Agreement is kept by derivations. -/
theorem AgreeUpTo.derivation {W : GradedSpace.{0}} {d : ℤ} (L : GradedMap W W d) {K : ℕ}
    {F F' : List W.Point → StateRing} (h : ∀ l, AgreeUpTo K (F l) (F' l)) (l : List W.Point) :
    AgreeUpTo K (BVBFV.derivation L F l) (BVBFV.derivation L F' l) := by
  induction l generalizing F F' with
  | nil => exact fun _ _ => rfl
  | cons x l ih =>
    intro j hj
    rw [derivation_cons, derivation_cons, map_add, map_add,
      AgreeUpTo.list_sum (L.apply x) (fun y _ => h (y :: l)) j hj,
      (ih (F := insertion x F) (F' := insertion x F') fun m => h (x :: m)).mul_left _ j hj]

/-- A collapsing field's operator is additive. -/
theorem collapseField_add {W : GradedSpace.{0}} {R : Type*} [CommRing R]
    (κ : List W.Point → List (R × List W.Point)) (f g : List W.Point → R) :
    collapseField κ (f + g) = collapseField κ f + collapseField κ g := by
  funext l
  simp only [collapseField, Pi.add_apply, listKernelValue_add, splitSum_add]

/-- A collapsing field's operator commutes with scalars. -/
theorem collapseField_smul {W : GradedSpace.{0}} {R : Type*} [CommRing R]
    (κ : List W.Point → List (R × List W.Point)) (c : R) (f : List W.Point → R) :
    collapseField κ (c • f) = c • collapseField κ f := by
  funext l
  simp only [collapseField, Pi.smul_apply, smul_eq_mul, listKernelValue_const_mul,
    splitSum_const_mul]

variable (V : Interaction n M ι) [T2Space N] [CompactSpace N]

/-- **The kernel of `Ω ∘ Ω`** up to the order `K`: the differentials inside a collapse and the
nested collapses. -/
def squareValue (oN : Manifold.Orientation (𝓡 n) N) (K : ℕ) (U : List (G.variables ι).Point)
    (g : List (G.variables ι).Point → StateRing) : StateRing :=
  constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
      (derivation (boundaryMap G hA) (fun S => listKernelValue (operatorKernel V G oN K S) g) U +
        listKernelValue (operatorKernel V G oN K U) fun m =>
          match m with
          | [y] => (((boundaryMap G hA).apply y).map fun z => g [z]).sum
          | _ => 0) +
    nestedValue (operatorKernel V G oN K) U g


omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- `Ω` up to the order `K`. -/
theorem agreeUpTo_boundaryOperator (hn : n ≠ 0) (oN : Manifold.Orientation (𝓡 n) N) (K : ℕ)
    (F : List (G.variables ι).Point → StateRing) (l : List (G.variables ι).Point) :
    AgreeUpTo K (boundaryOperator V G oN F l)
      (constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 * derivation (boundaryMap G hA) F l +
        collapseField (operatorKernel V G oN K) F l) := fun j hj => by
  rw [boundaryOperator, Pi.add_apply, map_add, map_add, boundaryDeRhamOperator_eq G hA,
    Pi.smul_apply, smul_eq_mul, coeff_perturbativeBoundaryOperator V G hn oN hj]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The square of the boundary operator** at each order is given by its kernel. -/
theorem coeff_boundaryOperator_boundaryOperator (hn : n ≠ 0)
    (oN : Manifold.Orientation (𝓡 n) N) {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing) {j K : ℕ} (hjK : j ≤ K)
    (l : List (G.variables ι).Point) :
    PowerSeries.coeff j (boundaryOperator V G oN (boundaryOperator V G oN F) l) =
      PowerSeries.coeff j
        (splitSum (fun U T => squareValue G hA V oN K U fun m => F (m ++ T)) l) := by
  set c := constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1
  set D := boundaryMap (ι := ι) G hA
  set κ := operatorKernel V G oN K
  set Ω' : (List (G.variables ι).Point → StateRing) → List (G.variables ι).Point → StateRing :=
    fun f => c • derivation D f + collapseField κ f
  have hΩ : ∀ f m, AgreeUpTo K (boundaryOperator V G oN f m) (Ω' f m) :=
    agreeUpTo_boundaryOperator G hA V hn oN K
  have h₂ : AgreeUpTo K (Ω' (boundaryOperator V G oN F) l) (Ω' (Ω' F) l) := fun i hi => by
    simp only [Ω', Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add]
    exact congrArg₂ (· + ·) ((AgreeUpTo.derivation D (hΩ F) l).mul_left c i hi)
      (AgreeUpTo.collapseField κ (hΩ F) l i hi)
  rw [hΩ _ l j hjK, h₂ j hjK]
  refine congrArg (PowerSeries.coeff j) ?_
  have hκ := isOddKernel_operatorKernel (F := F) V G hn oN K hF
  have h₃ : derivation D (collapseField κ F) l + collapseField κ (derivation D F) l = _ :=
    derivation_add_collapseField odd_neg_one D hκ l
  have h₄ : collapseField κ (collapseField κ F) l = _ := collapseField_collapseField hF hκ l
  have hDD : derivation D (derivation D F) l = 0 :=
    congrFun (derivation_boundaryMap_boundaryMap G hA hF) l
  simp only [Ω', Pi.add_apply, Pi.smul_apply, smul_eq_mul, derivation_add, derivation_smul,
    collapseField_add, collapseField_smul]
  rw [hDD, mul_zero, zero_add]
  rw [← add_assoc, ← mul_add]
  rw [h₃, h₄]
  rw [← splitSum_const_mul, ← splitSum_add]
  refine splitSum_congr fun U T _ => ?_
  simp only [squareValue]
  refine congrArg (fun v => c * (_ + v) + _) (listKernelValue_congr fun e _ => ?_)
  obtain ⟨r, _ | ⟨y, _ | ⟨z, m⟩⟩⟩ := e <;> rfl

end BVBFV
