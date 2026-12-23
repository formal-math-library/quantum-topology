/-
Matrices invariant under a Hopf algebra, and those of the loops on transparent objects.
-/
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.LoopCommutation

/-!
# Invariant matrices

A matrix `X` on a representation `ρ` with entries in a module algebra is invariant when
`h · X = ∑ S(h₁) X h₂`.  Invariant matrices multiply, and an entry of one is invariant when the
functional that reads it is invariant under the coadjoint action.

* `ChainFactorization.isInvariantMatrix_loopMatrix`: the matrices of the loops are invariant.
* `ChainFactorization.IsInvariantMatrix.act_entriesOf`: an entry of an invariant matrix at an
  invariant functional is invariant.
-/

open CategoryTheory TensorProduct QuantumGroup Coalgebra

noncomputable section

namespace ChainFactorization

section Generic

variable {k H V A : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [AddCommGroup V] [Module k V]
  [Ring A] [Algebra k A] (ρ : H →ₐ[k] Module.End k V)

/-- `∑ (S(h₁₁) e h₁₂) S(h₂) = S(h) e`. -/
theorem sum_conjMap_mul_antipode (h : H) (e : Module.End k V) :
    ∑ i ∈ (ℛ k h).index,
        conjMap ρ ((ℛ k h).left i) e * ρ (HopfAlgebra.antipode k ((ℛ k h).right i)) =
      ρ (HopfAlgebra.antipode k h) * e := by
  let Φ : H ⊗[k] (H ⊗[k] H) →ₗ[k] Module.End k V := TensorProduct.lift <| LinearMap.mk₂ k
    (fun x t => ρ (HopfAlgebra.antipode k x) * e *
      TensorProduct.lift (LinearMap.mk₂ k (fun y z => ρ y * ρ (HopfAlgebra.antipode k z))
        (fun _ _ _ => by simp [add_mul]) (fun _ _ _ => by simp)
        (fun _ _ _ => by simp [mul_add]) (fun _ _ _ => by simp)) t)
    (fun _ _ _ => by simp [add_mul]) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp [mul_add]) (fun _ _ _ => by simp)
  let r := ℛ k h
  have hc := congrArg Φ (sum_tmul_tmul_eq r (fun i => ℛ k (r.left i)) fun i => ℛ k (r.right i))
  simp only [Φ, map_sum, TensorProduct.lift.tmul, LinearMap.mk₂_apply] at hc
  calc ∑ i ∈ r.index, conjMap ρ (r.left i) e * ρ (HopfAlgebra.antipode k (r.right i))
      = ∑ i ∈ r.index, ρ (HopfAlgebra.antipode k (r.left i)) * e *
          ρ (algebraMap k H (Coalgebra.counit (r.right i))) := by
        rw [Finset.sum_congr rfl fun i _ => by
          rw [conjMap_apply ρ _ _ _ (ℛ k (r.left i)).eq, Finset.sum_mul]]
        simp only [mul_assoc] at hc ⊢
        rw [hc]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← HopfAlgebra.sum_mul_antipode_eq_algebraMap_counit (ℛ k (r.right i)), map_sum,
          Finset.mul_sum, Finset.mul_sum]
        simp only [map_mul]
    _ = ρ (HopfAlgebra.antipode k h) * e := by
        have hh : ∑ i ∈ r.index, Coalgebra.counit (R := k) (r.right i) • r.left i = h := by
          have := congr(TensorProduct.rid k H $(Coalgebra.sum_tmul_counit_eq (R := k) r))
          simpa [-Coalgebra.sum_tmul_counit_eq, map_sum] using this
        conv_rhs => rw [← hh, map_sum, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Algebra.algebraMap_eq_smul_one]

/-- `M ↦ ∑ S(h₁) M h₂` makes the endomorphisms a module algebra. -/
theorem conjMap_apply_mul (h : H) (e f : Module.End k V) :
    conjMap ρ h (e * f) = ∑ i ∈ (ℛ k h).index,
      conjMap ρ ((ℛ k h).left i) e * conjMap ρ ((ℛ k h).right i) f := by
  let Φ : H ⊗[k] (H ⊗[k] H) →ₗ[k] Module.End k V := TensorProduct.lift <| LinearMap.mk₂ k
    (fun x t => conjMap ρ x e *
      TensorProduct.lift (LinearMap.mk₂ k (fun y z => ρ (HopfAlgebra.antipode k y) * (f * ρ z))
        (fun _ _ _ => by simp [add_mul]) (fun _ _ _ => by simp)
        (fun _ _ _ => by simp [mul_add]) (fun _ _ _ => by simp)) t)
    (fun _ _ _ => by simp [add_mul]) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp [mul_add]) (fun _ _ _ => by simp)
  let r := ℛ k h
  have hc := congrArg Φ (sum_tmul_tmul_eq r (fun i => ℛ k (r.left i)) fun i => ℛ k (r.right i))
  simp only [Φ, map_sum, TensorProduct.lift.tmul, LinearMap.mk₂_apply] at hc
  symm
  calc ∑ i ∈ r.index, conjMap ρ (r.left i) e * conjMap ρ (r.right i) f
      = ∑ i ∈ r.index, ρ (HopfAlgebra.antipode k (r.left i)) * e * (f * ρ (r.right i)) := by
        rw [Finset.sum_congr rfl fun i _ => by
          rw [conjMap_apply ρ _ _ _ (ℛ k (r.right i)).eq f, Finset.mul_sum]]
        simp only [mul_assoc] at hc ⊢
        rw [← hc]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc (ρ (HopfAlgebra.antipode k (r.left i))) e,
          ← sum_conjMap_mul_antipode ρ (r.left i) e, Finset.sum_mul]
        simp only [mul_assoc]
    _ = conjMap ρ h (e * f) := by
        rw [conjMap_apply ρ _ _ _ r.eq]
        simp only [mul_assoc]

variable (act : Bialgebra.ModuleAlgebra k H A)

/-- The matrix `X` is invariant: `h · X = ∑ S(h₁) X h₂`. -/
def IsInvariantMatrix (X : Module.End k V ⊗[k] A) : Prop :=
  ∀ h, (act.act h).lTensor _ X = (conjMap ρ h).rTensor A X

/-- The identity matrix is invariant. -/
theorem isInvariantMatrix_one : IsInvariantMatrix ρ act 1 := fun h => by
  have h1 : conjMap ρ h 1 = Coalgebra.counit (R := k) h • 1 := by
    rw [conjMap_apply ρ _ _ _ (ℛ k h).eq]
    simp only [mul_one, ← map_mul, ← map_sum, HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit,
      Algebra.algebraMap_eq_smul_one]
    rw [map_smul, map_one]
  rw [Algebra.TensorProduct.one_def, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, act.act_one,
    h1, TensorProduct.tmul_smul, TensorProduct.smul_tmul']

/-- A product of invariant matrices is invariant. -/
theorem IsInvariantMatrix.mul {X Y : Module.End k V ⊗[k] A} (hX : IsInvariantMatrix ρ act X)
    (hY : IsInvariantMatrix ρ act Y) : IsInvariantMatrix ρ act (X * Y) := fun h => by
  let r := ℛ k h
  have hact : ∀ a b, act.act h (a * b) =
      ∑ i ∈ r.index, act.act (r.left i) a * act.act (r.right i) b := fun a b => by
    rw [act.act_mul, ← r.eq]
    simp [TensorProduct.sum_tmul]
  have hL : ∀ s t : Module.End k V ⊗[k] A, (act.act h).lTensor _ (s * t) = ∑ i ∈ r.index,
      (act.act (r.left i)).lTensor _ s * (act.act (r.right i)).lTensor _ t := fun s t => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s s' hs hs' => simp only [add_mul, map_add, hs, hs', Finset.sum_add_distrib]
    | tmul e a =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t t' ht ht' => simp only [mul_add, map_add, ht, ht', Finset.sum_add_distrib]
      | tmul f b => simp [hact, TensorProduct.tmul_sum]
  have hR : ∀ s t : Module.End k V ⊗[k] A, (conjMap ρ h).rTensor A (s * t) = ∑ i ∈ r.index,
      (conjMap ρ (r.left i)).rTensor A s * (conjMap ρ (r.right i)).rTensor A t := fun s t => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s s' hs hs' => simp only [add_mul, map_add, hs, hs', Finset.sum_add_distrib]
    | tmul e a =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t t' ht ht' => simp only [mul_add, map_add, ht, ht', Finset.sum_add_distrib]
      | tmul f b =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul, conjMap_apply_mul,
          TensorProduct.sum_tmul]
        simp [r]
  rw [hL, hR]
  exact Finset.sum_congr rfl fun i _ => by rw [hX, hY]

/-- An entry of an invariant matrix at an invariant functional is invariant. -/
theorem IsInvariantMatrix.act_entriesOf {X : Module.End k V ⊗[k] A}
    (hX : IsInvariantMatrix ρ act X) {ξ : Module.Dual k (Module.End k V)}
    (hξ : ∀ h M, ξ (conjMap ρ h M) = Coalgebra.counit (R := k) h * ξ M) (h : H) :
    act.act h (entriesOf X ξ) = Coalgebra.counit (R := k) h • entriesOf X ξ := by
  have e1 : ∀ t : Module.End k V ⊗[k] A,
      entriesOf ((act.act h).lTensor _ t) ξ = act.act h (entriesOf t ξ) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul e a => simp [entriesOf_tmul]
    | add s t hs ht => simp [hs, ht]
  have e2 : ∀ t : Module.End k V ⊗[k] A, entriesOf ((conjMap ρ h).rTensor A t) ξ =
      Coalgebra.counit (R := k) h • entriesOf t ξ := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul e a => simp [entriesOf_tmul, hξ, mul_smul]
    | add s t hs ht => simp [hs, ht]
  rw [← e1, hX, e2]

end Generic

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}

/-- The quantum group acts on an entry of the matrix of a loop by the coadjoint action. -/
theorem act_entriesOf_loopMatrix (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q)
    (ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)) (h : RestrictedUq G.latticeDatum ℂ q) :
    (moduliAlgebra.action D g).act h (entriesOf (loopMatrix D g l V) ξ) =
      entriesOf (loopMatrix D g l V) (coadjointAction V.obj.ρ h ξ) := by
  classical
  let _ : DecidableEq (SurfaceLoop g × FreeLusztigRep G ℂ q) := fun a b =>
    Classical.propDecidable (a = b)
  have hgen : ∀ η, entriesOf (loopMatrix D g l V) η =
      moduliAlgebra.mk D g (TensorAlgebra.ι ℂ (DFinsupp.single (l, V) η)) := fun η => by
    rw [loopMatrix, entriesOf_map, ModuliGenerators.matrix, universalMatrix, entriesOf_ofEntries,
      LinearMap.comp_apply, DFinsupp.lsingle_apply]
  rw [hgen, hgen]
  show PresentedAlgebra.actLinear _ _ h (PresentedAlgebra.mk _ _ _) = _
  rw [PresentedAlgebra.actLinear_mk, tensorAct_ι]
  erw [entryAction_single (fun j : SurfaceLoop g × FreeLusztigRep G ℂ q => j.2.obj.ρ) h (l, V) ξ]
  rfl

/-- **The matrices of the loops are invariant.** -/
theorem isInvariantMatrix_loopMatrix (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q) :
    IsInvariantMatrix V.obj.ρ (moduliAlgebra.action D g) (loopMatrix D g l V) := fun h => by
  have : Module.Finite ℂ V.obj.V := V.property.1
  refine eq_of_entriesOf fun ξ => ?_
  have e1 : ∀ t : Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g,
      entriesOf (((moduliAlgebra.action D g).act h).lTensor _ t) ξ =
        (moduliAlgebra.action D g).act h (entriesOf t ξ) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul e a => simp [entriesOf_tmul]
    | add s t hs ht => simp [hs, ht]
  have e2 : ∀ t : Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g,
      entriesOf ((conjMap V.obj.ρ h).rTensor _ t) ξ =
        entriesOf t (coadjointAction V.obj.ρ h ξ) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul e a => simp [entriesOf_tmul, coadjointAction_apply]
    | add s t hs ht => simp [hs, ht]
  rw [e1, e2, act_entriesOf_loopMatrix]

end ChainFactorization

end
