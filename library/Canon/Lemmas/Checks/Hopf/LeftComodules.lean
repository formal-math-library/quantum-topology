/-
Left comodules as modules over the dual algebra.
-/
import Canon.Lemmas.Hopf.Dual
import Canon.RingTheory.Coalgebra.ComoduleCategory.Monoidal
import Mathlib.RingTheory.Coalgebra.Convolution

/-!
# Left comodules and the dual algebra

The linear forms on a coalgebra act on its left comodules.  Over a finite-dimensional coalgebra a
left comodule is the same as a right module over the algebra of linear forms, and over a
finite-dimensional bialgebra the tensor product of comodules is the one that the coproduct of this
algebra gives (Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, 1.9 and 5.2).

## Main statements

* `Checks.LeftComodules.mem_hom_iff`: comodule maps are the maps that commute with the linear forms.
* `Checks.LeftComodules.existsUnique_leftComodule`: right modules over the dual algebra come from
  exactly one comodule.
* `Checks.LeftComodules.act_tensor`: the tensor product of comodules.
-/

open TensorProduct Coalgebra

noncomputable section

namespace Checks.LeftComodules

universe u

section Coalgebra

variable {k C M N : Type*} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

omit [Coalgebra k C] in
/-- A tensor is determined by its contractions with the linear forms on the first factor. -/
theorem tensor_ext {t t' : C ⊗[k] M} (h : ∀ φ : C →ₗ[k] k,
    TensorProduct.lid k M (φ.rTensor M t) = TensorProduct.lid k M (φ.rTensor M t')) : t = t' := by
  classical
  let b := Module.Free.chooseBasis k C
  refine (TensorProduct.equivFinsuppOfBasisLeft b).injective (Finsupp.ext fun i => ?_)
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply, TensorProduct.equivFinsuppOfBasisLeft_apply, h]

/-- Two contractions after the comultiplication are the contraction with the convolution product. -/
theorem contract_comul (φ ψ : C →ₗ[k] k) (t : C ⊗[k] M) :
    TensorProduct.lid k M (ψ.rTensor M (TensorProduct.lid k (C ⊗[k] M) (φ.rTensor (C ⊗[k] M)
      (TensorProduct.assoc k C C M ((comul (R := k) (A := C)).rTensor M t))))) =
      TensorProduct.lid k M
        ((WithConv.toConv φ * WithConv.toConv ψ).ofConv.rTensor M t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c m =>
    rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.convMul_apply]
    induction comul (R := k) c using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
    | tmul a b => simp [smul_smul]

/-- A linear form `φ` on the coalgebra acts on a left comodule by `m ↦ ∑ φ(m₋₁) m₀`. -/
def act (P : LeftComodule k C M) (φ : C →ₗ[k] k) : M →ₗ[k] M :=
  (TensorProduct.lid k M).toLinearMap ∘ₗ φ.rTensor M ∘ₗ P.coact

/-- A linear map is a comodule map exactly when it commutes with the action of all linear forms. -/
theorem mem_hom_iff (P : LeftComodule k C M) (Q : LeftComodule k C N) (f : M →ₗ[k] N) :
    f ∈ P.hom Q ↔ ∀ φ m, f (act P φ m) = act Q φ (f m) := by
  have h1 : ∀ (φ : C →ₗ[k] k) (t : C ⊗[k] M), f (TensorProduct.lid k M (φ.rTensor M t)) =
      TensorProduct.lid k N (φ.rTensor N (f.lTensor C t)) := by
    intro φ t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul c m => simp
  have h2 : f ∈ P.hom Q ↔ ∀ m, f.lTensor C (P.coact m) = Q.coact (f m) :=
    ⟨fun h m => (LinearMap.congr_fun h m).symm, fun h => LinearMap.ext fun m => (h m).symm⟩
  rw [h2]
  exact ⟨fun h φ m => (h1 φ _).trans (congrArg _ (congrArg _ (h m))),
    fun h m => tensor_ext fun φ => (h1 φ _).symm.trans (h φ m)⟩

/-- Over a finite-dimensional coalgebra a right module over the algebra of linear forms comes from
exactly one left comodule. -/
theorem existsUnique_leftComodule [Module.Finite k C]
    (ρ : (WithConv (C →ₗ[k] k))ᵐᵒᵖ →ₐ[k] Module.End k M) :
    ∃! P : LeftComodule k C M, ∀ φ : C →ₗ[k] k,
      act P φ = ρ (MulOpposite.op (WithConv.toConv φ)) := by
  let b := Module.finBasis k C
  let c : M →ₗ[k] C ⊗[k] M :=
    ∑ i, TensorProduct.mk k C M (b i) ∘ₗ ρ (MulOpposite.op (WithConv.toConv (b.coord i)))
  have hc : ∀ (φ : C →ₗ[k] k) (m : M), TensorProduct.lid k M (φ.rTensor M (c m)) =
      ρ (MulOpposite.op (WithConv.toConv φ)) m := by
    intro φ m
    have h1 : WithConv.toConv φ = ∑ i, φ (b i) • WithConv.toConv (b.coord i) := by
      apply WithConv.ofConv_injective
      rw [WithConv.ofConv_sum]
      exact (b.sum_dual_apply_smul_coord φ).symm
    rw [h1]
    simp [c]
  have hassoc : TensorProduct.assoc k C C M ∘ₗ (comul (R := k) (A := C)).rTensor M ∘ₗ c =
      c.lTensor C ∘ₗ c := by
    refine LinearMap.ext fun m => tensor_ext fun φ => tensor_ext fun ψ => ?_
    refine (contract_comul φ ψ (c m)).trans ((hc _ m).trans ?_)
    have h1 : ∀ t : C ⊗[k] M,
        TensorProduct.lid k (C ⊗[k] M) (φ.rTensor (C ⊗[k] M) (c.lTensor C t)) =
          c (TensorProduct.lid k M (φ.rTensor M t)) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a m => simp
    rw [LinearMap.comp_apply, h1, hc, hc, ← Module.End.mul_apply, ← map_mul]
    rfl
  have hcounit : TensorProduct.lid k M ∘ₗ (counit (R := k) (A := C)).rTensor M ∘ₗ c =
      LinearMap.id := by
    refine LinearMap.ext fun m => (hc counit m).trans ?_
    have h1 : WithConv.toConv (counit (R := k) (A := C)) = 1 := rfl
    rw [h1, MulOpposite.op_one, map_one]
    rfl
  refine ⟨⟨c, hassoc, hcounit⟩, fun φ => LinearMap.ext (hc φ), fun P hP => ?_⟩
  have h1 : P.coact = c := LinearMap.ext fun m => tensor_ext fun φ =>
    (LinearMap.congr_fun (hP φ) m).trans (hc φ m).symm
  cases P
  subst h1
  rfl

end Coalgebra

section Bialgebra

variable {k H : Type u} [Field k] [Ring H] [Bialgebra k H] [Module.Finite k H]

open CategoryTheory MonoidalCategory

/-- On the tensor product of comodules over a finite-dimensional bialgebra a linear form acts
through its coproduct in the dual. -/
theorem act_tensor (P Q : ComodCat.{u} k H) {ι : Type*} (f : Hopf.Dual k H) (s : Finset ι)
    (a b : ι → Hopf.Dual k H) (hf : Hopf.Dual.comul k H f = ∑ i ∈ s, a i ⊗ₜ[k] b i)
    (x : P.carrier) (y : Q.carrier) :
    act (P ⊗ Q).comodule (Hopf.Dual.linearEquiv k H f) (x ⊗ₜ[k] y) =
      ∑ i ∈ s, act P.comodule (Hopf.Dual.linearEquiv k H (a i)) x ⊗ₜ[k]
        act Q.comodule (Hopf.Dual.linearEquiv k H (b i)) y := by
  have h1 : ∀ c d : H, f (c * d) = ∑ i ∈ s, a i c * b i d := fun c d => by
    rw [← Hopf.Dual.dualDistrib_comul_tmul, hf, map_sum, LinearMap.sum_apply]
    rfl
  have h2 : ∀ (u : H ⊗[k] P.carrier) (v : H ⊗[k] Q.carrier),
      TensorProduct.lid k (P.carrier ⊗[k] Q.carrier)
          ((Hopf.Dual.linearEquiv k H f).rTensor (P.carrier ⊗[k] Q.carrier)
            (ComoduleBraiding.mulTensor (u ⊗ₜ[k] v))) =
        ∑ i ∈ s, TensorProduct.lid k P.carrier ((Hopf.Dual.linearEquiv k H (a i)).rTensor _ u) ⊗ₜ[k]
          TensorProduct.lid k Q.carrier ((Hopf.Dual.linearEquiv k H (b i)).rTensor _ v) := by
    intro u v
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u u' hu hu' => simp only [add_tmul, map_add, hu, hu', Finset.sum_add_distrib]
    | tmul c x =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v v' hv hv' => simp only [tmul_add, map_add, hv, hv', Finset.sum_add_distrib]
      | tmul d y =>
        have h3 := congrArg (· • (x ⊗ₜ[k] y)) (h1 c d)
        simp only [Finset.sum_smul] at h3
        simp only [ComoduleBraiding.mulTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
          TensorProduct.smul_tmul_smul]
        exact h3
  exact h2 (P.comodule.coact x) (Q.comodule.coact y)

end Bialgebra

end Checks.LeftComodules
