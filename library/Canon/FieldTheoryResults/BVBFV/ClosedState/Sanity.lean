/-
Tests for closed states.
-/
import Canon.FieldTheoryResults.BVBFV.BoundaryOperator.Sanity
import Canon.FieldTheoryResults.BVBFV.ClosedState
import Canon.FieldTheoryResults.BVBFV.StateSpace.Sanity
import Canon.FieldTheoryResults.BVBFV.VertexSum.Sanity
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualTensor
import Canon.Lemmas.FieldTheoryResults.BVBFV.DeRhamField
import Canon.Lemmas.FieldTheoryResults.BVBFV.OperatorExamples
import Canon.Lemmas.FieldTheoryResults.BVBFV.ResidualStates
import Canon.Lemmas.FieldTheoryResults.BVBFV.SideForm
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.MasterImage
import Canon.Lemmas.QuantisationTheory.BVBFV.DiscSpace.ActionSign
import Canon.Lemmas.QuantisationTheory.BVBFV.LinearFunctional
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularPrimitive.MasterImage
import Canon.Lemmas.QuantisationTheory.BVBFV.StateRegular.StateSpace
import Canon.Lemmas.FieldTheoryResults.BVBFV.Collapse.Operator
import Canon.Lemmas.FieldTheoryResults.BVBFV.State

/-!
# Tests for closed states

The states of BF theory are closed, sums of closed states are, and `ħ² Δ + Ω` maps states to closed
states.  On a closed manifold the closed states of every theory are the states that the BV Laplacian
maps to zero.

Without interaction a constant is a closed state, a state that is linear in one field is closed if
and only if it vanishes on exact boundary fields, and the product of a residual coordinate with its
conjugate is a state that is not closed.  On the disc there is a closed state `ψ` for which `ħ² Δ ψ`
and `Ω ψ` cancel and are not zero.  The value of a field at a point of a circle solves the equation,
but is no state.  The integral of a field over the boundary of a disc is closed without interaction,
and not closed for a theory with a cubic term.
-/

noncomputable section

namespace FieldTheoryResults.BVBFV.ClosedStateSanity

open scoped Manifold ContDiff
open _root_.BVBFV QuantisationTheory.BVBFV StateSpaceSanity

set_option maxSynthPendingDepth 3

/-! ### Operators on series -/

/-- A derivation commutes with additive maps of the values that respect signs. -/
theorem derivation_comp {G : GradedSpace.{0}} {s : ℤ} (L : GradedLinearMap G G s) {R R' : Type}
    [CommRing R] [CommRing R'] (f : R →+ R')
    (hf : ∀ (u v : ℤ) (x : R), f (koszulSign R u v * x) = koszulSign R' u v * f x)
    (F : List G.Point → R) (l : List G.Point) :
    L.derivation (fun m => f (F m)) l = f (L.derivation F l) := by
  classical
  induction l generalizing F with
  | nil => exact (map_zero f).symm
  | cons x l ih =>
    refine Eq.trans ?_ (map_add f _ _).symm
    rw [hf, ← ih fun k => F (x :: k)]
    exact congrArg (· + _) (map_dfinsuppSum f _ _).symm

/-- The coefficient of `ħ ^ e`, as a monomial. -/
def orderHom (e : ℤ) : LaurentSeries ℂ →+ StateRing :=
  AddMonoidHom.mk' (fun x => hbarPower (x.coeff e) e) fun x y => by
    simp [hbarPower, hbarMonomial, add_mul]

/-- It respects signs. -/
theorem orderHom_koszulSign (e u v : ℤ) (x : LaurentSeries ℂ) :
    orderHom e (koszulSign (LaurentSeries ℂ) u v * x) =
      koszulSign StateRing u v * orderHom e x := by
  rcases Int.units_eq_one_or (u * v).negOnePow with h | h <;> simp [koszulSign, h]

/-- The coefficients of a monomial in `ħ`. -/
theorem coeff_hbarPower (a : ℂ) (m e : ℤ) (j : ℕ) :
    (PowerSeries.coeff j (hbarPower a m)).coeff e = if (m, j) = (e, 0) then a else 0 := by
  rw [hbarPower, PowerSeries.coeff_C]
  by_cases hj : j = 0
  · rw [if_pos hj, VertexSumSanity.coeff_hbarMonomial]
    exact if_congr (by simp [hj]) rfl rfl
  · rw [if_neg hj, if_neg fun h => hj (Prod.ext_iff.1 h).2]
    rfl

/-- Monomials in `ħ` multiply. -/
theorem hbarPower_mul (a b : ℂ) (k e : ℤ) :
    hbarPower a k * hbarPower b e = hbarPower (a * b) (e + k) :=
  (map_mul PowerSeries.C _ _).symm.trans
    (congrArg _ ((hbarMonomial_mul _ _ _ _).trans (by rw [add_comm])))

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] (W : ResidualSpace P)
  (V : BFLikeTheory n P.M (1 : ι → ℤ))

/-- If the operator is `ħ² Δ + c ħ D` with the derivation `D` by the differential of the boundary
fields, then so it is on series in `ħ`. -/
theorem isFormalImage_iff_of_masterOperator
    {φ ψ : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ} {c : ℂ}
    (h : ∀ e l, W.masterOperator V (orderPart φ e) l =
      hbarPower 1 2 * coordinateLaplacian (orderPart φ e) l +
        hbarPower c 1 * (deRhamField P ι W.Res W.deg).derivation (orderPart φ e) l) :
    IsFormalImage (W.masterOperator V) φ ψ ↔ ∀ l, ψ l =
      HahnSeries.single 2 1 * coordinateLaplacian φ l +
        HahnSeries.single 1 c * (deRhamField P ι W.Res W.deg).derivation φ l := by
  set A := coordinateLaplacian φ with hA
  set B := (deRhamField P ι W.Res W.deg).derivation φ with hB
  have hΔ : ∀ p l, coordinateLaplacian (orderPart φ p) l = orderHom p (A l) := fun p l =>
    (Finset.sum_congr rfl fun i _ => (Finset.sum_congr rfl fun r _ =>
      (orderHom_koszulSign p _ _ _).symm).trans (map_sum (orderHom p) _ _).symm).trans
        (map_sum (orderHom p) _ _).symm
  have hT : ∀ l e (p : ℤ × ℕ),
      (PowerSeries.coeff p.2 (W.masterOperator V (orderPart φ p.1) l)).coeff e =
        (if p = (e - 2, 0) then (A l).coeff (e - 2) else 0) +
          if p = (e - 1, 0) then c * (B l).coeff (e - 1) else 0 := fun l e ⟨p, j⟩ => by
    rw [h, hΔ, show orderPart φ p = fun m => orderHom p (φ m) from rfl,
      derivation_comp _ _ (orderHom_koszulSign p), ← hB]
    simp only [orderHom, AddMonoidHom.mk'_apply, hbarPower_mul, one_mul, map_add,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_hbarPower]
    refine congrArg₂ (· + ·) ?_ ?_
    · by_cases h : (p, j) = (e - 2, 0)
      · obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 h
        simp
      · rw [if_neg h, if_neg fun h' => h (by simp at h' ⊢; omega)]
    · by_cases h : (p, j) = (e - 1, 0)
      · obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 h
        simp
      · rw [if_neg h, if_neg fun h' => h (by simp at h' ⊢; omega)]
  have hS : ∀ l e, (Function.support fun p : ℤ × ℕ =>
      (PowerSeries.coeff p.2 (W.masterOperator V (orderPart φ p.1) l)).coeff e) ⊆
        ({(e - 2, 0), (e - 1, 0)} : Finset (ℤ × ℕ)) := fun l e p hp => by
    by_contra h
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
      not_or] at h
    exact hp ((hT l e p).trans (by rw [if_neg h.1, if_neg h.2, add_zero]))
  have hsum : ∀ l e, ∑ᶠ p : ℤ × ℕ,
      (PowerSeries.coeff p.2 (W.masterOperator V (orderPart φ p.1) l)).coeff e =
        (HahnSeries.single 2 1 * A l + HahnSeries.single 1 c * B l).coeff e := fun l e => by
    rw [finsum_eq_sum_of_support_subset _ (hS l e), Finset.sum_pair (by simp), hT, hT,
      if_pos rfl, if_neg (by simp), if_neg (by simp), if_pos rfl, add_zero, zero_add,
      HahnSeries.coeff_add, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, one_mul]
  exact forall_congr' fun l => ⟨fun h => HahnSeries.ext (funext fun e => (h e).2.trans (hsum l e)),
    fun h e => ⟨(Finset.finite_toSet _).subset (hS l e), h ▸ (hsum l e).symm⟩⟩

/-! ### All theories -/

/-- **A closed state is zero if one of its fields is zero.** -/
theorem eq_zero_of_isClosedState
    {ψ : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}
    (h : W.IsClosedState V ψ)
    (pre post : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point) (i) :
    ψ (pre ++ ⟨i, 0⟩ :: post) = 0 :=
  ResidualStates.map_zero_vector h.1.1 pre post i

/-- **On a closed manifold a state is closed if and only if the BV Laplacian maps it to zero**, for
every interaction. -/
theorem isClosedState_iff_of_isEmpty [IsEmpty P.N]
    {ψ : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}
    (hψ : ψ ∈ stateSpace ι P.aPart W.Res W.deg P.boundaryOrientation) :
    W.IsClosedState V ψ ↔ coordinateLaplacian ψ = 0 := by
  refine (and_iff_right hψ).trans
    ((isFormalImage_iff_of_masterOperator W V (c := 0) fun e l => ?_).trans ?_)
  · rw [ResidualSpace.masterOperator, ResidualSpace.boundaryOperator_of_isEmpty V W
      (ResidualStates.orderPart_mem hψ.1 e), add_zero]
    simp [hbarPower, hbarMonomial]
  · refine Iff.trans (forall_congr' fun l => ?_) funext_iff.symm
    rw [HahnSeries.single_eq_zero, zero_mul, add_zero, eq_comm]
    exact mul_eq_zero_iff_left (HahnSeries.single_ne_zero one_ne_zero)

section Images

variable {V} {φ ψ : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}

/-- The images of a state under `ħ² Δ + Ω` are those under the operator of the collapsed graphs. -/
theorem isFormalImage_masterOperator_iff_master [DecidableEq ι]
    (hφ : φ ∈ formalFunctionals _ (LaurentSeries ℂ)) :
    IsFormalImage (W.masterOperator V) φ ψ ↔ IsFormalImage (W.master V.toInteraction) φ ψ := by
  refine forall₂_congr fun l e => ?_
  simp only [fun p => W.masterOperator_eq (V := V) (chi := fun r => (W.chi r).1)
    (chiDual := fun r => (W.chiDual r).1) (F := orderPart φ p)
    (ResidualStates.orderPart_mem hφ p).2.1]
  rfl

open Classical in
/-- **The sum of two closed states is closed.** -/
theorem isClosedState_add (hn : n ≠ 0) (hφ : W.IsClosedState V φ) (hψ : W.IsClosedState V ψ) :
    W.IsClosedState V (φ + ψ) := by
  have h := add_mem hφ.1 hψ.1
  refine ⟨h, (isFormalImage_masterOperator_iff_master W h.1).2 ?_⟩
  rw [← add_zero (0 : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ)]
  exact QuantisationTheory.BVBFV.isFormalImage_add
    (hasCombinations_masterOperator (G := W.gaugeData) P.boundaryOrientation hn P.isClopen_aPart)
    ((isFormalImage_masterOperator_iff_master W hφ.1.1).1 hφ.2)
    ((isFormalImage_masterOperator_iff_master W hψ.1.1).1 hψ.2)

open Classical in
/-- **The image of a state under `ħ² Δ + Ω` is a closed state**, for a unimodular theory without
hidden faces. -/
theorem isClosedState_of_isFormalImage (hn : n ≠ 0) (hV : V.toInteraction.IsUnimodular)
    (hface : HiddenFacesVanish V.toInteraction W.gaugeData) (h3 : ∀ t, 3 ≤ V.arity t)
    (hφ : φ ∈ boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation)
    (h : IsFormalImage (W.masterOperator V) φ ψ) : W.IsClosedState V ψ := by
  have h' := (isFormalImage_masterOperator_iff_master W hφ.1.1).1 h
  have hψ := RegularPrimitive.mem_boundedOrderStates_master W hn V.satisfiesCME_toInteraction hV
    hface h3 hφ h'
  exact ⟨hψ.1, (isFormalImage_masterOperator_iff_master W hψ.1.1).2
    (RegularPrimitive.isFormalImage_master_zero W hn V.satisfiesCME_toInteraction hV hface h3
      (mem_boundedSymmetric_of_mem_boundedOrderStates hφ) h')⟩

open Classical in
/-- **The state of BF theory is closed**, for a unimodular Lie algebra. -/
theorem isClosedState_of_isSummedState_bf {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (hn : 1 ≤ n)
    (b : Module.Basis ι ℝ 𝔤) (h : ∀ x : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 x) = 0)
    (hψ : W.IsSummedState (BFLikeTheory.bf n P.M b) ψ) :
    W.IsClosedState (BFLikeTheory.bf n P.M b) ψ := by
  have hm : IsBFOrSplitChernSimons (fun Q : PolarisedManifold n =>
    (BFLikeTheory.bf n Q.M b).toInteraction) _ _ := .bf hn b h
  have hface : HiddenFacesVanish (BFLikeTheory.bf n P.M b).toInteraction W.gaugeData :=
    hiddenFacesVanish_bf W.smooth_propagator b
  have hψ' := isSummedState_iff.1 hψ
  have hmem := mem_stateSpace_normalisedState hn (three_le_arity_of_isBFOrSplitChernSimons hm P)
    (fun _ hf => isLogSum_orderCoefficient_fieldDerivation_state hm W hface hf) hψ'
  exact ⟨hmem, (isFormalImage_masterOperator_iff_master W hmem.1).2
    (isFormalImage_master_normalisedState hm W hface hψ')⟩

end Images

omit [Fintype ι] in
/-- A functional of the residual fields alone is a state, on every boundary. -/
theorem mem_stateSpace_of_residual
    {F : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}
    (hF : F ∈ formalFunctionals _ (LaurentSeries ℂ))
    (h0 : ∀ pre post c α, F (pre ++ ⟨Sum.inr c, α⟩ :: post) = 0) :
    F ∈ stateSpace ι P.aPart W.Res W.deg P.boundaryOrientation := by
  refine ⟨hF, fun pre post b u v i j q α =>
    (h0 pre post (b, ⟨u ++ i :: j :: v, by simp⟩, q) α).trans
      (mul_eq_zero_of_right _ (h0 pre post (b, ⟨u ++ j :: i :: v, by simp⟩, q) α)).symm,
    fun r k c => ?_⟩
  rcases k with _ | k
  · have h : ∀ e, orderCoefficient F r c e =
        fun _ _ => (F (r.map residualVariable)).coeff e * 1 := fun e => by
      funext q β
      simp [orderCoefficient, variableList]
    refine ⟨⟨(F (r.map residualVariable)).order, fun e he q β => ?_⟩, fun e => ?_⟩
    · rw [h, HahnSeries.coeff_eq_zero_of_lt_order he, zero_mul]
    · have h1 := ((StateSpaceSanity.one_mem_stateSpace (aPart := P.aPart) (ρ := W.Res)
        (deg := W.deg) P.boundaryOrientation).2.2 [] 0 c).2 0
      rw [show orderCoefficient one [] c 0 = fun _ _ => 1 by
        funext q β
        simp [orderCoefficient, variableList, one]] at h1
      rw [h]
      exact h1.const_mul _
  · have h : ∀ e, orderCoefficient F r c e = fun _ _ => 0 := fun e => by
      funext q β
      rw [orderCoefficient, variableList, List.ofFn_succ]
      exact congrArg (HahnSeries.coeff · e) (h0 _ _ _ (β 0))
    exact ⟨⟨0, fun e _ q β => by rw [h]⟩, fun e => h e ▸ isConfigurationSum_zero _ c⟩

/-! ### Theories without interaction -/

section Free

variable [IsEmpty V.Monomial]

/-- **Without interaction the operator is `ħ² Δ + (-1) ^ d i ħ D`** with the derivation `D` by the
differential of the boundary fields. -/
theorem isFormalImage_free_iff
    {φ ψ : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ} :
    IsFormalImage (W.masterOperator V) φ ψ ↔ ∀ l, ψ l = HahnSeries.single 2 1 *
      coordinateLaplacian φ l + HahnSeries.single 1 ((-1) ^ (n + 1) * Complex.I) *
        (deRhamField P ι W.Res W.deg).derivation φ l :=
  isFormalImage_iff_of_masterOperator W V fun e l => by
    rw [ResidualSpace.masterOperator, Pi.add_apply, ResidualSpace.boundaryOperator_free]

open Classical in
/-- Without interaction the image of a state under the operator is a closed state. -/
theorem isClosedState_of_isFormalImage_free (hn : n ≠ 0)
    {φ ψ : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}
    (hφ : φ ∈ boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation)
    (h : IsFormalImage (W.masterOperator V) φ ψ) : W.IsClosedState V ψ :=
  have : IsEmpty V.toInteraction.Monomial := ‹IsEmpty V.Monomial›
  isClosedState_of_isFormalImage W hn (MasterEquationFree.isUnimodular _)
    (FreeModel.hiddenFacesVanish _ _) (fun t => isEmptyElim t) hφ h

omit [Fintype ι] in
/-- The differential of the boundary fields does not act on functionals of the residual fields. -/
theorem derivation_of_residual
    {F : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}
    (h0 : ∀ pre post c α, F (pre ++ ⟨Sum.inr c, α⟩ :: post) = 0) (l) :
    (deRhamField P ι W.Res W.deg).derivation F l = 0 := by
  classical
  induction l generalizing F with
  | nil => rfl
  | cons x l ih =>
    refine (congrArg₂ (· + ·) ?_ (mul_eq_zero_of_right _
      (ih fun pre post => h0 (x :: pre) post))).trans (add_zero _)
    obtain ⟨i | ⟨b, I, q⟩, v⟩ := x
    · exact DFinsupp.sum_zero_index
    · exact (sumImage_single (deRhamField P ι W.Res W.deg) (i := Sum.inr (b, I, q)) rfl v
        (h0 [] l _ _)).trans (h0 [] l _ _)

/-- **A functional of the residual fields alone is a closed state if and only if the BV Laplacian
maps it to zero.** -/
theorem isClosedState_iff_of_residual
    {ψ : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}
    (hψ : ψ ∈ formalFunctionals _ (LaurentSeries ℂ))
    (h0 : ∀ pre post c α, ψ (pre ++ ⟨Sum.inr c, α⟩ :: post) = 0) :
    W.IsClosedState V ψ ↔ coordinateLaplacian ψ = 0 := by
  refine ((and_iff_right (mem_stateSpace_of_residual W hψ h0)).trans
    (isFormalImage_free_iff W V)).trans (Iff.trans (forall_congr' fun l => ?_) funext_iff.symm)
  rw [derivation_of_residual W h0, mul_zero, add_zero, eq_comm]
  exact mul_eq_zero_iff_left (HahnSeries.single_ne_zero one_ne_zero)

/-- **A constant is a closed state.** -/
theorem isClosedState_one : W.IsClosedState V one :=
  (isClosedState_iff_of_residual W V one_mem fun pre post c α => by simp [one]).2
    (funext fun l => Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => by simp [one])

open ResidualStates in
/-- **The product of a residual coordinate and its conjugate is not closed:** its Laplacian is not
zero. -/
theorem isClosedState_pairing_iff [DecidableEq ι] [DecidableEq W.Res] (i : ι) {r : W.Res}
    (hr : W.deg r = 1) (a : LaurentSeries ℂ) :
    W.IsClosedState V (pairing (true, i, r) (false, i, r) a) ↔ a = 0 := by
  rw [isClosedState_iff_of_residual W V (pairing_mem _ _ a (by simp [compositeSpace, hr]))
    (pairing_field _ _ a)]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := congrFun h []
    have hp : ∀ i' r', ¬ (i' = i ∧ r' = r) → pairing (true, i, r) (false, i, r) a
        [(⟨Sum.inl (false, i', r'), (1 : ℝ)⟩ :
          (compositeSpace n P.N ι W.Res P.aPart W.deg).Point), ⟨Sum.inl (true, i', r'), (1 : ℝ)⟩] =
        0 := fun i' r' h' => by simp [pairing, ResidualStates.coordinate, h']
    rw [coordinateLaplacian, Finset.sum_eq_single i (fun i' _ hi =>
      Finset.sum_eq_zero fun r' _ => by rw [hp i' r' fun h => hi h.1, mul_zero]) (by simp),
      Finset.sum_eq_single r (fun r' _ hr => by rw [hp i r' fun h => hr h.2, mul_zero]) (by simp)]
      at h1
    simpa [koszulSign, hr, pairing, ResidualStates.coordinate] using h1
  · refine funext fun l => Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun r' _ => ?_
    rw [h]
    cases l <;> simp [pairing]

/-- A functional that is linear in one field solves the equation if and only if it vanishes on exact
boundary fields. -/
theorem isFormalImage_iff_of_linear
    {ψ : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}
    (hψ : ψ ∈ formalFunctionals _ (LaurentSeries ℂ)) (h1 : ∀ l, l.length ≠ 1 → ψ l = 0) :
    IsFormalImage (W.masterOperator V) ψ 0 ↔ ∀ (b : Bool) (I : {I : List ι // I ≠ []}) (q : ℕ)
      (α : sideForms n P.N (bif b then P.aPart else P.aPartᶜ) q)
      (β : sideForms n P.N (bif b then P.aPart else P.aPartᶜ) (q + 1)),
      β.1 = Manifold.extDeriv (𝓡 n) α.1 → ψ [⟨Sum.inr (b, I, q + 1), β⟩] = 0 := by
  classical
  have hΔ : ∀ l, coordinateLaplacian ψ l = 0 := fun l =>
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => by rw [h1 _ (by simp), mul_zero]
  have h0 : IsFormalImage (W.masterOperator V) ψ 0 ↔
      ∀ l, (deRhamField P ι W.Res W.deg).derivation ψ l = 0 :=
    (isFormalImage_free_iff W V).trans (forall_congr' fun l => by
      rw [hΔ, mul_zero, zero_add, eq_comm]
      exact mul_eq_zero_iff_left (HahnSeries.single_ne_zero (by simp)))
  have hd : ∀ (b : Bool) (I : {I : List ι // I ≠ []}) (q : ℕ)
      (α : sideForms n P.N (bif b then P.aPart else P.aPartᶜ) q),
      (deRhamField P ι W.Res W.deg).derivation ψ [⟨Sum.inr (b, I, q), α⟩] =
        ψ [⟨Sum.inr (b, I, q + 1),
          signedDeriv (isClosed_side P b) (compositeDegree n b I.1.length - q) q α⟩] :=
    fun b I q α => derivation_singleton b (ResidualStates.map_zero_vector hψ [] [] _) α
  -- the sign of the differential is moved to the field
  have hs : ∀ (b : Bool) (r : ℤ) (q : ℕ) (α : sideForms n P.N (bif b then P.aPart else P.aPartᶜ) q),
      (signedDeriv (isClosed_side P b) r q α).1 =
        Manifold.extDeriv (𝓡 n) ((((r.negOnePow : ℤˣ) : ℤ) : ℝ) • α).1 := fun b r q α =>
    (coe_signedDeriv b r α).trans (Manifold.extDeriv_smul _ α.1).symm
  refine h0.trans ⟨fun h b I q α β hβ => ?_, fun h l => ?_⟩
  · set c : ℝ := ((((compositeDegree n b I.1.length - q).negOnePow : ℤˣ) : ℤ) : ℝ) with hc
    have hcc : c * c = 1 := by
      rw [hc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
      simp
    have hβ' : signedDeriv (isClosed_side P b) (compositeDegree n b I.1.length - q) q (c • α) = β :=
      Subtype.ext ((hs b _ q (c • α)).trans (by rw [smul_smul, ← hc, hcc, one_smul, hβ]))
    exact (congrArg (fun β => ψ [⟨Sum.inr (b, I, q + 1), β⟩]) hβ').symm.trans
      ((hd b I q (c • α)).symm.trans (h _))
  · by_cases hl : l.length = 1
    · obtain ⟨⟨x | ⟨b, I, q⟩, α⟩, rfl⟩ := List.length_eq_one_iff.1 hl
      · exact (congrArg₂ (· + ·) DFinsupp.sum_zero_index (mul_zero _)).trans (add_zero _)
      · exact (hd b I q α).trans (h b I q _ _ (hs b _ q α))
    · exact derivation_of_length _ 1 h1 l hl

/-- **A state that is linear in one field is closed if and only if it vanishes on exact boundary
fields.** -/
theorem isClosedState_iff_of_linear
    {ψ : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}
    (hψ : ψ ∈ stateSpace ι P.aPart W.Res W.deg P.boundaryOrientation)
    (h1 : ∀ l, l.length ≠ 1 → ψ l = 0) :
    W.IsClosedState V ψ ↔ ∀ (b : Bool) (I : {I : List ι // I ≠ []}) (q : ℕ)
      (α : sideForms n P.N (bif b then P.aPart else P.aPartᶜ) q)
      (β : sideForms n P.N (bif b then P.aPart else P.aPartᶜ) (q + 1)),
      β.1 = Manifold.extDeriv (𝓡 n) α.1 → ψ [⟨Sum.inr (b, I, q + 1), β⟩] = 0 :=
  (and_iff_right hψ).trans (isFormalImage_iff_of_linear W V hψ.1 h1)

end Free

/-! ### A closed state on the disc -/

section Cancelling

/-- A product of functionals with values in a subring has values in it. -/
theorem mul_mem_subring {G : GradedSpace.{0}} {R : Type} [CommRing R] (S : Subring R)
    {f g : List G.Point → R} (hf : ∀ l, f l ∈ S) (hg : ∀ l, g l ∈ S) (l : List G.Point) :
    mul f g l ∈ S := by
  induction l generalizing f g with
  | nil => exact mul_nil f g ▸ S.mul_mem (hf _) (hg _)
  | cons x l ih =>
    rw [mul_cons]
    exact S.add_mem (ih (fun l => hf _) hg)
      (ih (fun l => S.mul_mem (intCast_mem S _) (hf _)) fun l => hg _)

omit [Fintype ι] in
/-- The product of two coordinates vanishes on boundary fields. -/
theorem pairing_eq_zero [DecidableEq ι] [DecidableEq W.Res] (j j' : Bool × ι × W.Res)
    (a : LaurentSeries ℂ) (l : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point)
    (h : ∃ x ∈ l, CompositeIndex.block? x.1 ≠ none) : ResidualStates.pairing j j' a l = 0 := by
  obtain ⟨⟨x | c, α⟩, hx, h⟩ := h
  · exact absurd rfl h
  · obtain ⟨pre, post, rfl⟩ := List.append_of_mem hx
    exact ResidualStates.pairing_field j j' a pre post c α

variable [DecidableEq ι] [DecidableEq W.Res] (i : ι) (r : W.Res) {p : ℕ}
  {γ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ}

/-- The functional `z z⁺ ∫ γ ∧ 𝔸` of a residual coordinate, its conjugate and a boundary field. -/
def cubic (γ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ) :
    List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ :=
  withResidual (ResidualStates.pairing (true, i, r) (false, i, r) 1)
    (singleFunctional P.boundaryOrientation (fun c => if c.2.1.length = 1 then 1 else 0) γ)

omit [Fintype ι] in
/-- Its values on residual coordinates followed by boundary fields. -/
theorem cubic_append (l : List ((Bool × ι × W.Res) × ℝ))
    (m : List (boundarySpace n P.N ι P.aPart).Point) :
    cubic W i r γ (l.map residualVariable ++ m.map QuantisationTheory.BVBFV.fieldPoint) =
      ResidualStates.pairing (true, i, r) (false, i, r) 1
        (l.map residualVariable : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point) *
      singleFunctional P.boundaryOrientation (fun c => if c.2.1.length = 1 then 1 else 0) γ m :=
  withResidual_append (pairing_eq_zero W _ _ _) l m

variable {r}

omit [Fintype ι] in
/-- It is a state. -/
theorem cubic_mem (hr : W.deg r = 1) (hγ : Manifold.IsSmoothForm (𝓡 n) γ) :
    cubic W i r γ ∈ boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation := by
  refine ⟨withResidual_mem_stateSpace
    (ResidualStates.pairing_mem _ _ 1 (by simp [compositeSpace, hr])) (pairing_eq_zero W _ _ _)
    (singleFunctional_mem_stateSpace (fun inA u v a b => ?_) hγ), 0, fun l e he => ?_⟩
  · have h : ∀ a b : ι, (u ++ a :: b :: v).length ≠ 1 := fun a b => by simp; omega
    rw [if_neg (h a b), if_neg (h b a), mul_zero]
  · have hw : 0 ≤ listWeight l := List.sum_nonneg fun x hx => by
      obtain ⟨⟨y | c, α⟩, -, rfl⟩ := List.mem_map.1 hx
      exacts [zero_le_one, Int.natCast_nonneg _]
    obtain ⟨c, hc⟩ : cubic W i r γ l ∈ (HahnSeries.C : ℂ →+* LaurentSeries ℂ).range := by
      refine mul_mem_subring _ (fun l => ?_) (fun l => ?_) l
      · by_cases hl : l.length = 2
        · obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hl
          exact ⟨_, (mul_one _).symm.trans HahnSeries.C_mul_eq_smul⟩
        · exact ResidualStates.pairing_of_length _ _ 1 l hl ▸ zero_mem _
      · refine Subring.list_sum_mem _ fun x hx => ?_
        obtain ⟨m, -, rfl⟩ := List.mem_map.1 hx
        by_cases hm : m.length = 1
        · obtain ⟨⟨y | c, α⟩, rfl⟩ := List.length_eq_one_iff.1 hm
          exacts [y.2.2.elim, ⟨_, rfl⟩]
        · exact singleFunctional_of_length_ne _ _ hm ▸ zero_mem _
    rw [← hc]
    exact HahnSeries.coeff_single_of_ne (by omega)

omit [Fintype ι] [DecidableEq ι] [DecidableEq W.Res] in
/-- The derivation by the differential of the boundary fields passes residual coordinates. -/
theorem derivation_residualVariable
    (F : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ)
    (j : Bool × ι × W.Res) (v : ℝ) (l) :
    (deRhamField P ι W.Res W.deg).derivation F (residualVariable (j, v) :: l) =
      koszulSign (LaurentSeries ℂ) (-1)
          ((compositeSpace n P.N ι W.Res P.aPart W.deg).degree (Sum.inl j)) *
        (deRhamField P ι W.Res W.deg).derivation (fun k => F (residualVariable (j, v) :: k)) l := by
  classical
  exact (congrArg (· + _) DFinsupp.sum_zero_index).trans (zero_add _)

omit [Fintype ι] in
/-- The derivation of `z z⁺ ∫ γ ∧ 𝔸` on two residual coordinates and a field. -/
theorem derivation_cubic (hr : W.deg r = 1) (hγ : Manifold.IsSmoothForm (𝓡 n) γ)
    (j k : Bool × ι × W.Res) (inA : Bool) (a : ι) {q : ℕ}
    (α : sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) q) :
    ∃ z : ℤˣ, (deRhamField P ι W.Res W.deg).derivation (cubic W i r γ)
      [residualVariable (j, 1), residualVariable (k, 1),
        ⟨Sum.inr (inA, ⟨[a], List.cons_ne_nil _ _⟩, q), α⟩] =
      ((z : ℤ) : LaurentSeries ℂ) * (ResidualStates.pairing (true, i, r) (false, i, r) 1
        [residualVariable (j, 1), (residualVariable (k, 1) :
          (compositeSpace n P.N ι W.Res P.aPart W.deg).Point)] *
        HahnSeries.C (formPairing P.boundaryOrientation γ (signedDeriv (isClosed_side P inA)
          (compositeDegree n inA 1 - q) q α).1 : ℂ)) := by
  refine ⟨(-1 * (compositeSpace n P.N ι W.Res P.aPart W.deg).degree (Sum.inl j)).negOnePow *
    (-1 * (compositeSpace n P.N ι W.Res P.aPart W.deg).degree (Sum.inl k)).negOnePow, ?_⟩
  rw [derivation_residualVariable, derivation_residualVariable, derivation_singleton, ← mul_assoc]
  · refine congrArg₂ (· * ·) ?_ ?_
    · simp [koszulSign]
    · refine (cubic_append W i r [(j, 1), (k, 1)] [⟨Sum.inr (inA, ⟨[a], _⟩, q + 1), _⟩]).trans ?_
      refine congrArg (_ * ·)
        (show HahnSeries.C ((if [a].length = 1 then 1 else 0) * _) = _ from ?_)
      rw [if_pos List.length_singleton, one_mul]
      rfl
  · exact ResidualStates.map_zero_vector (cubic_mem W i hr hγ).1.1 [_, _] [] _

end Cancelling

section Disc

open DiscModel

/-- The differential of a function on the circle, with the sign that it has on fields. -/
abbrev circleDeriv (α : sideForms 1 disc.N disc.aPart 0) : sideForms 1 disc.N disc.aPart (0 + 1) :=
  signedDeriv (isClosed_side disc true) (compositeDegree 1 true 1 - (0 : ℕ)) 0 α

/-- On the circle there are functions `α` and `γ` with `∫ γ dα ≠ 0`. -/
theorem exists_formPairing_circleDeriv_ne_zero :
    ∃ (α : _) (γ : (y : disc.N) → TangentSpace (𝓡 1) y [⋀^Fin 0]→L[ℝ] ℝ),
      Manifold.IsSmoothForm (𝓡 1) γ ∧
        formPairing disc.boundaryOrientation γ (circleDeriv α).1 ≠ 0 := by
  obtain ⟨f, α, hf⟩ := LinearFunctional.exists_derivative_ne_zero
  refine ⟨α, ?_⟩
  by_contra! h
  refine hf ((congrArg f (Subtype.ext ?_)).trans (map_zero f))
  have := eq_zero_of_forall_formPairing_eq_zero _ (p := 0) (q := 1) (zero_add 1)
    (circleDeriv α).2.1 h
  rw [coe_signedDeriv] at this
  exact (smul_eq_zero.1 this).resolve_left (by simp)

/-- **A closed state `ψ` on the disc for which `ħ² Δ ψ` and `Ω ψ` cancel and are not zero**: the
image of `z z⁺ ∫ γ ∧ 𝔸`. -/
theorem exists_isClosedState_laplacian_ne_zero (V : BFLikeTheory 1 disc.M (1 : Unit → ℤ))
    [IsEmpty V.Monomial] : ∃ (W : ResidualSpace disc) (ψ : _),
      W.IsClosedState V ψ ∧ coordinateLaplacian ψ ≠ 0 := by
  classical
  obtain ⟨W, r, -, hr, -⟩ := AcyclicPair.exists_residualAction_disc le_rfl ()
  obtain ⟨α, γ, hγ, h0⟩ := exists_formPairing_circleDeriv_ne_zero
  set F := cubic W () r γ with hF
  set c : ℂ := (-1) ^ (1 + 1) * Complex.I with hc
  obtain ⟨ψ, hψ⟩ : ∃ ψ : List (compositeSpace 1 disc.N Unit W.Res disc.aPart W.deg).Point →
      LaurentSeries ℂ, ∀ l, ψ l = HahnSeries.single 2 1 * coordinateLaplacian F l +
        HahnSeries.single 1 c * (deRhamField disc Unit W.Res W.deg).derivation F l :=
    ⟨_, fun _ => rfl⟩
  refine ⟨W, ψ, isClosedState_of_isFormalImage_free W V one_ne_zero (cubic_mem W () hr hγ)
    ((isFormalImage_free_iff W V).2 hψ), fun h => h0 ?_⟩
  let z : (compositeSpace 1 disc.N Unit W.Res disc.aPart W.deg).Point :=
    ⟨Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, 0), α⟩
  have hL : ∀ j k : Bool × Unit × W.Res,
      coordinateLaplacian F [residualVariable (j, 1), residualVariable (k, 1), z] = 0 := fun j k =>
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun t _ => mul_eq_zero_of_right _
      ((cubic_append W () r [((false, i, t), 1), ((true, i, t), 1), (j, 1), (k, 1)]
        [⟨Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, 0), α⟩]).trans (zero_mul _))
  have hv : ∀ t, ∃ s : ℤˣ,
      ψ [residualVariable ((false, (), t), 1), residualVariable ((true, (), t), 1), z] =
        HahnSeries.single 1 c * (((s : ℤ) : LaurentSeries ℂ) * ((if t = r then 1 else 0) *
          HahnSeries.C (formPairing disc.boundaryOrientation γ (circleDeriv α).1 : ℂ))) := by
    intro t
    obtain ⟨s, hs⟩ := derivation_cubic W () hr hγ (false, (), t) (true, (), t) true () α
    refine ⟨s, ?_⟩
    rw [hψ, hL, mul_zero, zero_add]
    refine congrArg _ (hs.trans (congrArg _ (congrArg (· * _) ?_)))
    by_cases ht : t = r <;>
      simp [ResidualStates.pairing, ResidualStates.coordinate, residualVariable, ht]
  have h1 : koszulSign (LaurentSeries ℂ) 1 (1 + (1 : ℕ) * (1 - W.deg r)) *
      ψ [residualVariable ((false, (), r), 1), residualVariable ((true, (), r), 1), z] = 0 := by
    have h1 := congrFun h [z]
    rw [coordinateLaplacian, Fintype.sum_unique, Finset.sum_eq_single r (fun t _ ht => ?_)
      fun h => absurd (Finset.mem_univ _) h] at h1
    · exact h1
    obtain ⟨s, hs⟩ := hv t
    exact mul_eq_zero_of_right _ (hs.trans (by rw [if_neg ht, zero_mul, mul_zero, mul_zero]))
  obtain ⟨s, hs⟩ := hv r
  rw [hs, if_pos rfl, one_mul] at h1
  have h2 := (mul_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left ?_)).resolve_left
    ?_)).resolve_left ?_
  · exact Complex.ofReal_eq_zero.1 (HahnSeries.C_injective (h2.trans (map_zero _).symm))
  · exact ((Units.isUnit _).map (Int.castRingHom (LaurentSeries ℂ))).ne_zero
  · exact HahnSeries.single_ne_zero (by simp [hc])
  · exact (s.isUnit.map (Int.castRingHom (LaurentSeries ℂ))).ne_zero

end Disc

/-! ### A point of a circle -/

open RegularFunctionalSanity DiscModel

/-- The value of an `𝔸`-field of one letter at a point of the circle, as a functional. -/
def pointValue (W : ResidualSpace disc) :
    List (compositeSpace 1 disc.N Unit W.Res disc.aPart W.deg).Point → LaurentSeries ℂ :=
  oneField (aLetter.inDegree 0) (show KindForms 1 disc.N disc.aPart _ →ₗ[ℝ] ℂ from circleValue)

/-- **The value of a field at a point of a circle solves the equation, but is no closed state**, as
it is not regular. -/
theorem not_isClosedState_pointValue (W : ResidualSpace disc)
    (V : BFLikeTheory 1 disc.M (1 : Unit → ℤ)) [IsEmpty V.Monomial] :
    IsFormalImage (W.masterOperator V) (pointValue W) 0 ∧ ¬ W.IsClosedState V (pointValue W) := by
  refine ⟨(isFormalImage_iff_of_linear W V oneField_mem fun l => oneField_of_length).2
    fun b I q α β _ => oneField_of_ne (fun h => ?_) _,
    fun h => not_isConfigurationSum_pointEvaluation ?_⟩
  · simp [WordKind.inDegree] at h
  · refine (congrArg (IsConfigurationSum _ _) (funext fun q => funext fun β => ?_)).mp
      ((h.1.2.2 [] 1 fun _ => aLetter).2 0)
    obtain ⟨m, rfl⟩ : ∃ m, q = fun _ => m := ⟨q 0, funext fun a => by rw [Subsingleton.elim a 0]⟩
    rcases m with _ | m
    · refine (congrArg (HahnSeries.coeff · 0) (oneField_self (β 0))).trans ?_
      rw [HahnSeries.coeff_single_same]
      exact congrArg (fun v => (((β 0).1 basePoint v : ℝ) : ℂ)) (Subsingleton.elim _ _)
    · refine (congrArg (HahnSeries.coeff · 0) (oneField_of_ne (fun h => ?_) (β 0))).trans ?_
      · simp [WordKind.inDegree] at h
      · exact (Complex.ofReal_eq_zero.2
          (((β 0).1 basePoint).map_coord_zero (m := fun _ => 0) 0 rfl)).symm

/-! ### The interaction -/

open BoundaryOperatorSanity BFLikeTheory

section Order

variable {G : GradedSpace.{0}} {T : (List G.Point → StateRing) → List G.Point → StateRing}
  {F : List G.Point → LaurentSeries ℂ}

/-- If an operator multiplies a coefficient of every order by a number, a power of `ħ` and the
vertex variable, and maps the functional to zero, the coefficient is zero. -/
theorem eq_zero_of_isFormalImage_zero_X (h : IsFormalImage T F 0) {l : List G.Point}
    {a : LaurentSeries ℂ} {c : ℂ} (hc : c ≠ 0) {k : ℤ}
    (hT : ∀ e, T (orderPart F e) l = PowerSeries.X * hbarPower (c * a.coeff e) (e + k)) :
    a = 0 := by
  ext e
  have h1 := (h l (e + k)).2
  rw [finsum_eq_single _ (e, 1) fun p hp => ?_, hT, hbarPower,
    show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_C,
    VertexSumSanity.coeff_hbarMonomial, if_pos rfl] at h1
  · exact (mul_eq_zero.1 h1.symm).resolve_left hc
  · rw [hT, hbarPower]
    obtain ⟨e', j⟩ := p
    rcases j with _ | j
    · simp
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C]
      split_ifs with hp2
      · rw [VertexSumSanity.coeff_hbarMonomial,
          if_neg fun hp1 => hp (Prod.ext (add_right_cancel hp1) (congrArg (· + 1) hp2))]
      · rfl

/-- The orders of a functional vanish where it does. -/
theorem orderPart_eq_zero {l : List G.Point} (h : F l = 0) (e : ℤ) : orderPart F e l = 0 := by
  rw [orderPart, h]
  simp [constantCoefficient, hbarMonomial]

end Order

/-- **The equation depends on the interaction.** On the boundary of a disc the integral of the field
`𝔸²` against a suitable 1-form is closed without interaction, but not for the theory with the term
`A⁰ A¹ B₂`, whose boundary operator puts the product of `𝔸⁰` and `𝔸¹` in its place. -/
theorem exists_isClosedState_freeTheory : ∃ (P : PolarisedManifold 1) (W : ResidualSpace P)
    (ψ : List (compositeSpace 1 P.N (Fin 3) W.Res P.aPart W.deg).Point → LaurentSeries ℂ),
    W.IsClosedState (freeTheory P (Fin 3)) ψ ∧ ¬ W.IsClosedState (heisenberg 1 P.M) ψ := by
  obtain ⟨W⟩ := nonempty_residualSpace disc
  let oN := disc.boundaryOrientation
  let f : sideForms 1 disc.N disc.aPart 0 :=
    ⟨fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) 1,
      Manifold.isSmoothForm_constOfIsEmpty_const 1, fun y hy => absurd (Set.mem_univ y) hy⟩
  have hf : Manifold.wedgeForms f.1 f.1 ≠ 0 := fun h => by
    have h1 := DFunLike.congr_fun (congrFun h (1 : Circle)) ![]
    have h2 := wedgeAt_const_left (E := EuclideanSpace ℝ (Fin 1)) 1
      (ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 1)) (Fin 0) (1 : ℝ)) ![]
    exact one_ne_zero ((one_mul (1 : ℝ)).symm.trans (h2.symm.trans h1))
  obtain ⟨γ, hγ, hne⟩ : ∃ γ, Manifold.IsSmoothForm (𝓡 1) γ ∧
      formPairing oN (p := 1) γ (Manifold.wedgeForms f.1 f.1) ≠ 0 := by
    by_contra! H
    exact hf (eq_zero_of_forall_formPairing_eq_zero oN (q := 0 + 0) rfl
      (Manifold.WedgeAlgebra.isSmoothForm_wedgeForms f.2.1 f.2.1) H)
  let z : WordKind (Fin 3) → ℂ := fun c => if c.1 = true ∧ c.2.1 = [2] then 1 else 0
  have hz : ∀ (b : Bool) (u v : List (Fin 3)) (i j : Fin 3) (h), z (b, ⟨u ++ i :: j :: v, h⟩) = 0 :=
    fun b u v i j _ => if_neg fun h => by
      have h1 := congrArg List.length h.2
      simp at h1
      omega
  let F := singleFunctional (aPart := disc.aPart) oN z γ
  let ψ : List (compositeSpace 1 disc.N (Fin 3) W.Res disc.aPart W.deg).Point →
      LaurentSeries ℂ := withResidual one F
  have hψ : ψ = comap fieldProjection F := one_mul' _
  have h1 : ∀ l, l.length ≠ 1 → ψ l = 0 := fun l hl => by
    rw [hψ]
    by_cases hr : ∃ x ∈ l, CompositeIndex.block? x.1 = none
    · exact comap_fieldProjection_eq_zero F hr
    · push Not at hr
      obtain ⟨l, rfl⟩ := exists_map_fieldPoint hr
      rw [comap_fieldProjection_map]
      exact singleFunctional_of_length_ne z γ (by simpa using hl)
  have h2 : ψ ∈ stateSpace (Fin 3) disc.aPart W.Res W.deg oN :=
    withResidual_mem_stateSpace one_mem
      (fun l ⟨x, hx, _⟩ => if_neg (List.length_pos_of_mem hx).ne')
      (singleFunctional_mem_stateSpace (fun _ u v a b => by rw [hz, hz, mul_zero]) hγ)
  have h3 : ∀ (b : Bool) (I : {I : List (Fin 3) // I ≠ []}) (q : ℕ)
      (α : sideForms 1 disc.N (bif b then disc.aPart else disc.aPartᶜ) q),
      ψ [⟨Sum.inr (b, I, q), α⟩] = HahnSeries.C (z (b, I) * (formPairing oN γ α.1 : ℂ)) :=
    fun b I q α => by
      rw [hψ]
      exact comap_fieldProjection_map F [⟨Sum.inr (b, I, q), α⟩]
  refine ⟨disc, W, ψ, (isClosedState_iff_of_linear W _ h2 h1).2 fun b I q α β _ => ?_, fun h => ?_⟩
  · rw [h3, formPairing_of_degree_ne oN (by omega)]
    simp
  · have h4 : ψ [aField W.deg [2] ⟨_, wedgeForms_mem_sideForms f f.2.1⟩] = 0 := by
      refine eq_zero_of_isFormalImage_zero_X h.2 (l := [aField W.deg [0] f, aField W.deg [1] f])
        (c := Complex.I) Complex.I_ne_zero (k := 1) fun e => ?_
      rw [ResidualSpace.masterOperator, Pi.add_apply,
        (boundaryOperator_heisenberg W (orderPart ψ e) one_ne_zero
          (fun l hl => orderPart_eq_zero (h1 l hl) e)
          fun i => orderPart_eq_zero (ResidualStates.map_zero_vector h2.1 [] [] i) e).2 f f]
      have h5 : coordinateLaplacian (orderPart ψ e) [aField W.deg [0] f, aField W.deg [1] f] = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => by
          rw [orderPart_eq_zero (h1 _ (by simp)) e, mul_zero]
      have h6 : koszulSign StateRing ((0 : ℕ) : ℤ) (1 - (0 : ℕ)) = 1 := by simp [koszulSign]
      rw [h5, h6, mul_zero, zero_add, one_mul, neg_one_sq, one_mul]
      exact congrArg _ (hbarPower_mul _ _ _ _)
    rw [h3] at h4
    exact hne (by simpa [z] using h4)

end FieldTheoryResults.BVBFV.ClosedStateSanity

end

