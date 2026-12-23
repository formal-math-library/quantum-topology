import Canon.Lemmas.DerivedGeometry.DG.MultilinearBaseChange
import Canon.Lemmas.DerivedGeometry.DeRhamLine.ConnectionTransport
import Canon.Lemmas.DerivedGeometry.DeRhamLine.TaylorSum

/-!
# Horizontal multilinear maps commute with transport

If the connection of a value of a multilinear map is the sum of the values with the connection
applied to one input, the Taylor series of the value is the value of the base change on the
Taylor series of the inputs: the exponential of a sum of commuting operators is the product.

## Main result

* `DerivedGeometry.DeRhamLine.transportGen_multilinear`
-/

noncomputable section

universe u

open CategoryTheory MvPolynomial DerivedGeometry.Koszul Finset

namespace DerivedGeometry.DeRhamLine

variable {k : Type u} [CommRing k] {p : ℕ} (X : Fin p → ConnectionModule (lineDerivation k))
  (N : ConnectionModule (lineDerivation k))

/-- The tuples of homogeneous elements of modules with connection. -/
abbrev Inputs : Type u := ∀ a, ((X a).toSemifree.toDGModule).Homog

/-- The values of maps on the inputs, with their module structure over the ground ring. -/
abbrev Outputs : Type u := Inputs X → (N.toSemifree.basis →₀ MvPolynomial (Fin 1) k)

/-- The operator that applies the connection to one input. -/
def inputOperator (a : Fin p) : Module.End k (Outputs X N) :=
  LinearMap.funLeft k _ fun x => DGModule.slot x a ((X a).derive (x a))

/-- Applying the connection to two inputs does not depend on the order. -/
theorem commute_inputOperator (a c : Fin p) :
    Commute (inputOperator X N a) (inputOperator X N c) := by
  rcases eq_or_ne a c with rfl | h
  · exact Commute.refl _
  refine LinearMap.ext fun Φ => funext fun x => ?_
  show Φ (DGModule.slot (DGModule.slot x a _) c ((X c).derive (DGModule.slot x a _ c))) =
    Φ (DGModule.slot (DGModule.slot x c _) a ((X a).derive (DGModule.slot x c _ a)))
  simp only [DGModule.slot, Function.update_of_ne h.symm, Function.update_of_ne h,
    Function.update_comm h]

/-- Powers of the operator of one input apply the connection repeatedly. -/
theorem pow_inputOperator_apply (a : Fin p) (i : ℕ) (Φ : Outputs X N) (x : Inputs X) :
    (inputOperator X N a ^ i) Φ x = Φ (DGModule.slot x a ⟨(x a).degree,
      (delLin (X a) ^ i) (x a).val, delLin_pow_mem (X a) (x a).mem i⟩) := by
  induction i generalizing x with
  | zero =>
    refine congrArg Φ (funext fun c => ?_)
    rcases eq_or_ne c a with rfl | h <;> simp [*]
    exact DGModule.Homog.ext rfl rfl
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply]
    refine (ih _).trans (congrArg Φ (funext fun c => ?_))
    rcases eq_or_ne c a with rfl | h
    · simp only [DGModule.slot, Function.update_self]
      refine DGModule.Homog.ext rfl ?_
      exact (LinearMap.congr_fun (pow_succ (delLin (X c)) i)
        ((x c).val : (X c).toSemifree.basis →₀ MvPolynomial (Fin 1) k)).symm
    · simp only [DGModule.slot, Function.update_of_ne h]

variable {B : Type u} [CommRing B] [Algebra k B] [Algebra ℚ B] (b e : B)

/-- The inputs with some of them transported and the others base changed. -/
def partialTransport (he : IsNilpotent e) (U : Finset (Fin p)) (x : Inputs X) (a : Fin p) :
    (fibreAt (X a) b).toDGModule.Homog :=
  if a ∈ U then ⟨(x a).degree, transportGen (X a) b e (x a).val, transportGen_mem _ he (x a).mem⟩
  else baseChangeElements (fun a => (X a).toSemifree) (coordHom b) x a

/-- The transported value, on all the inputs at once. -/
def transportOutput : Outputs X N →ₗ[k] (Inputs X → (N.toSemifree.basis →₀ B)) :=
  LinearMap.compLeft (evalLin N b) (Inputs X)

variable {X N b e} {S : Finset (Fin p)}

/-- **Horizontal multilinear maps commute with transport.** -/
theorem transportGen_multilinear (he : IsNilpotent e) (F : Outputs X N)
    (hF : ∀ x, delLin N (F x) = ∑ a ∈ S, F (DGModule.slot x a ((X a).derive (x a))))
    (G : MultilinearMap (𝟙 (CommDGAlgCat.ofAlgebra k B).obj)
      (fun a => (fibreAt (X a) b).toDGModule) S (fibreAt N b).toDGModule)
    (hG : ∀ x, G.toFun (baseChangeElements (fun a => (X a).toSemifree) (coordHom b) x) =
      evalLin N b (F x)) (x : Inputs X) :
    transportGen N b e (F x) = G.toFun (partialTransport X b e he S x) := by
  classical
  obtain ⟨n, hn⟩ := id he
  let D : Finset (Fin p) → Module.End k (Outputs X N) := fun U => ∑ a ∈ U, inputOperator X N a
  let C : Module.End k (Outputs X N) := LinearMap.compLeft (delLin N) (Inputs X)
  -- the Taylor series of the value is that of the sum of the operators of the inputs
  have hval : taylor (D S) e (transportOutput X N b) F x = transportGen N b e (F x) := by
    have hC : ∀ i : ℕ, (C ^ i) F = (D S ^ i) F := by
      have hc : Commute C (D S) := Commute.sum_right _ _ _ fun a _ => rfl
      intro i
      induction i with
      | zero => rfl
      | succ i ih =>
        have h₁ : C F = D S F := funext fun y => by
          simp only [D, LinearMap.sum_apply, Finset.sum_apply]
          exact hF y
        rw [pow_succ, Module.End.mul_apply, h₁, ← Module.End.mul_apply,
          (hc.pow_left i).eq, Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]
    rw [transportGen, taylor_apply _ hn, taylor_apply _ hn, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hC i]
    refine congrArg (dividedPow e i • evalLin N b ·) ?_
    suffices h : ∀ (j : ℕ) (y : Inputs X), (C ^ j) F y = (delLin N ^ j) (F y) from h i x
    intro j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro y
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      exact congrArg (delLin N) (ih y)
  -- one input at a time
  have key : ∀ U ⊆ S, ∀ y, taylor (D U) e (transportOutput X N b) F y =
      G.toFun (partialTransport X b e he U y) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _ y
      have h0 : taylor (D ∅) e (transportOutput X N b) F = transportOutput X N b F := by
        rw [taylor_apply _ (pow_eq_zero_of_le n.le_succ hn), Finset.sum_range_succ',
          Finset.sum_eq_zero fun i _ => by simp [D]]
        simp
      rw [h0]
      refine (hG y).symm.trans (congrArg G.toFun (funext fun a => ?_))
      rw [partialTransport, if_neg (Finset.notMem_empty a)]
    | insert a U ha ih =>
      intro hU y
      have haS : a ∈ S := hU (Finset.mem_insert_self a U)
      have hUS : U ⊆ S := (Finset.subset_insert a U).trans hU
      have hsum : D (insert a U) = D U + inputOperator X N a := by
        simp only [D, Finset.sum_insert ha]
        exact add_comm _ _
      have hc : Commute (D U) (inputOperator X N a) :=
        Commute.sum_left _ _ _ fun c _ => commute_inputOperator X N c a
      let v : ℕ → (fibreAt (X a) b).toDGModule.carrier := fun i =>
        dividedPow e i • evalLin (X a) b ((delLin (X a) ^ i) (y a).val)
      have hι : ∀ i : ℕ, evalLin (X a) b ((delLin (X a) ^ i) (y a).val) ∈
          (fibreAt (X a) b).degSubgroup (y a).degree := fun i => by
        rw [evalLin_eq]
        exact (X a).toSemifree.toBaseChange_mem (coordHom b)
          (delLin_pow_mem (X a) (y a).mem i)
      have hv : ∀ i, v i ∈ (fibreAt (X a) b).toDGModule.deg (y a).degree := fun i => by
        have h := (fibreAt (X a) b).toDGModule.smul_mem
          (CommDGAlgCat.mem_degreeZeroDeg_zero (dividedPow e i)) (hι i)
        rwa [zero_add] at h
      rw [hsum, taylor_add_operator hc hn, Finset.sum_apply]
      refine Eq.trans (b := ∑ i ∈ range n, G.toFun (DGModule.slot
        (partialTransport X b e he U y) a ⟨(y a).degree, v i, hv i⟩)) ?_ ?_
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.smul_apply]
        have hslot : taylor (D U) e (transportOutput X N b) ((inputOperator X N a ^ i) F) y =
            taylor (D U) e (transportOutput X N b) F (DGModule.slot y a ⟨(y a).degree,
              (delLin (X a) ^ i) (y a).val, delLin_pow_mem (X a) (y a).mem i⟩) := by
          rw [taylor_apply _ hn, taylor_apply _ hn, Finset.sum_apply, Finset.sum_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          refine congrArg (dividedPow e j • evalLin N b ·) ?_
          rw [← Module.End.mul_apply, ((hc.pow_pow j i)).eq, Module.End.mul_apply]
          exact pow_inputOperator_apply X N a i _ y
        rw [hslot, ih hUS]
        let z : (fibreAt (X a) b).toDGModule.Homog :=
          ⟨(y a).degree, evalLin (X a) b ((delLin (X a) ^ i) (y a).val), hι i⟩
        have hinput : partialTransport X b e he U (DGModule.slot y a ⟨(y a).degree,
              (delLin (X a) ^ i) (y a).val, delLin_pow_mem (X a) (y a).mem i⟩) =
            DGModule.slot (partialTransport X b e he U y) a z := funext fun c => by
          rcases eq_or_ne c a with rfl | h
          · simp only [DGModule.slot, Function.update_self, partialTransport, if_neg ha]
            refine DGModule.Homog.ext ?_ ?_
            · show (Function.update y c _ c).degree = _
              rw [Function.update_self]
            · show (X c).toSemifree.toBaseChange (coordHom b) (Function.update y c _ c).val = _
              rw [Function.update_self]
              exact (evalLin_eq (X c) b _).symm
          · simp only [DGModule.slot, Function.update_of_ne h, partialTransport]
            split
            · rfl
            · refine DGModule.Homog.ext ?_ ?_
              · show (Function.update y a _ c).degree = _
                rw [Function.update_of_ne h]
                rfl
              · show (X c).toSemifree.toBaseChange (coordHom b) (Function.update y a _ c).val = _
                rw [Function.update_of_ne h]
                rfl
        rw [hinput]
        have hs := G.map_smul' haS (DGModule.slot (partialTransport X b e he U y) a z)
          (dividedPow e i) (CommDGAlgCat.mem_degreeZeroDeg_zero _)
        rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul] at hs
        refine hs.symm.trans (congrArg G.toFun (funext fun c => ?_))
        rcases eq_or_ne c a with rfl | h
        · simp only [DGModule.slot, Function.update_self]
          exact DGModule.Homog.ext (zero_add _) rfl
        · simp only [DGModule.slot, Function.update_of_ne h]
      · rw [← G.map_sum haS _ _ v hv]
        refine congrArg G.toFun (funext fun c => ?_)
        rcases eq_or_ne c a with rfl | h
        · simp only [DGModule.slot, Function.update_self, partialTransport,
            Finset.mem_insert_self, if_true]
          exact DGModule.Homog.ext rfl (taylor_apply (delLin (X c)) hn (evalLin (X c) b) _).symm
        · simp only [DGModule.slot, Function.update_of_ne h, partialTransport,
            Finset.mem_insert, h, false_or]
  rw [← hval]
  exact key S (Finset.Subset.refl S) x

end DerivedGeometry.DeRhamLine

end
