/-
The braiding given by the universal R-matrix for the opposite coproduct.
-/
import Canon.QuantumGroup.CoOpposite
import Canon.QuantumGroup.RMatrixBraiding

/-!
# The braiding for the opposite coproduct

`QuantumGroup.IsRMatrixBraiding` belongs to the coproduct `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`. For the
opposite coproduct `E_i ⊗ 1 + K_i ⊗ E_i` one conjugates by the exchange of the factors: if `c` is
the braiding of `W` and `V`, then `flip ∘ c ∘ flip` goes from `V ⊗ W` to `W ⊗ V`. This file shows
that it is a homomorphism for the opposite coproduct and that in its values the two vectors have
changed roles: the second one is the highest weight vector.

## Main results

* `Checks.OppositeBraiding.isRepHom_conj_comm`: the conjugate is a homomorphism of representations.
* `Checks.OppositeBraiding.conj_comm_tmul`: its value on `v ⊗ w` for a highest weight vector `w`.
-/

open scoped TensorProduct

namespace Checks.OppositeBraiding

open QuantumGroup

section Tensor

variable {I Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}
  {R : LatticeDatum C Λ} {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The tensor product of two representations for the opposite coproduct. -/
noncomputable abbrev tensorRepCop (ρ : Uq k q R →ₐ[k] Module.End k V)
    (σ : Uq k q R →ₐ[k] Module.End k W) : Uq k q R →ₐ[k] Module.End k (V ⊗[k] W) :=
  @Hopf.tensorRep k (Uq k q R) V W _ _ (Uq.bialgebraCop k q R) _ _ _ _ ρ σ

/-- The exchange of the factors carries one tensor product of representations to the other. -/
theorem comm_comp_tensorRep (ρ : Uq k q R →ₐ[k] Module.End k V)
    (σ : Uq k q R →ₐ[k] Module.End k W) (u : Uq k q R) :
    (TensorProduct.comm k V W).toLinearMap ∘ₗ Hopf.tensorRep ρ σ u =
      tensorRepCop σ ρ u ∘ₗ (TensorProduct.comm k V W).toLinearMap := by
  have hflip : Uq.comulOp k q R u = TensorProduct.comm k _ _ (Coalgebra.comul (R := k) u) :=
    DFunLike.congr_fun (Uq.comulOp_eq (k := k) (q := q) (R := R)) u
  have h : tensorRepCop σ ρ u = Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (Algebra.TensorProduct.map σ ρ (Uq.comulOp k q R u)) := rfl
  rw [h, hflip]
  refine TensorProduct.ext' fun v w => ?_
  rw [Hopf.tensorRep, AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
    LinearMap.comp_apply]
  induction Coalgebra.comul (R := k) u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, ha, hb, LinearMap.add_comp]
  | tmul a b => simp [Module.endTensorEndAlgHom_apply]

end Tensor

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : CartanDatum ι} {k : Type*} [Field k] {s : kˣ}
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]
  {c : W ⊗[k] V →ₗ[k] V ⊗[k] W}

/-- The braiding of `W` and `V`, conjugated by the exchange of the factors, is a homomorphism of
representations for the opposite coproduct. -/
theorem isRepHom_conj_comm (hc : IsRMatrixBraiding C s c) :
    Hopf.IsRepHom
      (tensorRepCop (IsRMatrixBraiding.action k (s ^ C.index) (RootDatum.rootLattice C) V)
        (IsRMatrixBraiding.action k (s ^ C.index) (RootDatum.rootLattice C) W))
      (tensorRepCop (IsRMatrixBraiding.action k (s ^ C.index) (RootDatum.rootLattice C) W)
        (IsRMatrixBraiding.action k (s ^ C.index) (RootDatum.rootLattice C) V))
      ((TensorProduct.comm k V W).toLinearMap ∘ₗ c ∘ₗ (TensorProduct.comm k V W).toLinearMap) := by
  intro u
  have h1 := comm_comp_tensorRep
    (IsRMatrixBraiding.action k (s ^ C.index) (RootDatum.rootLattice C) V)
    (IsRMatrixBraiding.action k (s ^ C.index) (RootDatum.rootLattice C) W) u
  have h2 := comm_comp_tensorRep
    (IsRMatrixBraiding.action k (s ^ C.index) (RootDatum.rootLattice C) W)
    (IsRMatrixBraiding.action k (s ^ C.index) (RootDatum.rootLattice C) V) u
  refine LinearMap.ext fun t => ?_
  obtain ⟨t, rfl⟩ := (TensorProduct.comm k W V).surjective t
  have e2 := LinearMap.congr_fun h2 t
  have e := LinearMap.congr_fun (hc.2.2.2.2.1 u) t
  have e1 := LinearMap.congr_fun h1 (c t)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at e e1 e2 ⊢
  rw [← e2]
  simp only [TensorProduct.comm_comm]
  rw [e, e1]

/-- The two vectors have changed roles: for the opposite coproduct the value on `v ⊗ w` is
`q ^ (x, y) • w ⊗ v` where the second vector `w`, of weight `y`, is killed by every `E_i` and `v` is
any vector of weight `x`. -/
theorem conj_comm_tmul (hc : IsRMatrixBraiding C s c) {x y : ι → ℤ} {v : V} {w : W}
    (hv : v ∈ weightSpace (s ^ C.index) (RootDatum.rootLattice C) V (C.weight x))
    (hw : w ∈ weightSpace (s ^ C.index) (RootDatum.rootLattice C) W (C.weight y))
    (h : ∀ i, Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i • w = 0) :
    ((TensorProduct.comm k V W).toLinearMap ∘ₗ c ∘ₗ (TensorProduct.comm k V W).toLinearMap)
        (v ⊗ₜ[k] w) = ((s ^ C.scaledWeightForm y x : kˣ) : k) • w ⊗ₜ[k] v := by
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul]
  rw [hc.2.2.2.2.2.1 y x w v hw h hv, map_smul, TensorProduct.comm_tmul]

end Checks.OppositeBraiding
