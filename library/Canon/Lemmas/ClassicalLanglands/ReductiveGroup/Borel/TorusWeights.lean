/-
The characters of a torus in the Lie algebra of the ambient group.
-/
import Canon.ClassicalLanglands.AdjointRepresentation
import Canon.ClassicalLanglands.BorelTorus
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Adjoint
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.TorusAction

/-!
# Torus weights in the Lie algebra

For `φ : H → k[X]` the Lie algebra of the torus is the space of the vectors `torusLie φ l`.  The
weight space of a character `α` in `Lie G`, read on points, is the joint eigenspace of the brackets
with these vectors for the eigenvalues `l α`, and these spaces span.

## Main results

* `HopfAlgebra.torusLieHom`: `l ↦ torusLie φ l` as a linear map.
* `HopfAlgebra.range_torusLieHom`: the Lie algebra of the torus.
* `HopfAlgebra.BorelTorus.mem_weightSpace_iff_forall_lie`: weight spaces as eigenspaces.
-/

noncomputable section

open Coalgebra TensorProduct WithConv

universe u

namespace HopfAlgebra

section General

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H] {X : Type*}
  [AddCommGroup X] (φ : H →ₐc[k] AddMonoidAlgebra k X)

/-- The vectors of the additive maps `X → k`, as a linear map. -/
def torusLieHom : (X →+ k) →ₗ[k] PointDerivation k H where
  toFun := torusLie φ
  map_add' l m := PointDerivation.ext fun a => by
    rw [map_add, LinearMap.add_apply, toForm_torusLie, toForm_torusLie, toForm_torusLie]
    induction φ a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, hf, hg]; ring
    | single x c => simp [characterForm_single, mul_add]
  map_smul' r l := PointDerivation.ext fun a => by
    rw [RingHom.id_apply, map_smul, LinearMap.smul_apply, toForm_torusLie, toForm_torusLie]
    induction φ a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, hf, hg, smul_add]
    | single x c => simp [characterForm_single, mul_left_comm]

/-- The value of `torusLieHom`. -/
theorem torusLieHom_apply (l : X →+ k) : torusLieHom φ l = torusLie φ l :=
  rfl

/-- Distinct additive maps give distinct vectors on a closed torus. -/
theorem torusLieHom_injective (hφ : Function.Surjective φ) :
    Function.Injective (torusLieHom φ) := fun l m h => AddMonoidHom.ext fun x => by
  obtain ⟨a, ha⟩ := hφ (AddMonoidAlgebra.single x 1)
  simpa [torusLieHom_apply, toForm_torusLie, ha, characterForm_single] using
    LinearMap.congr_fun (congrArg (PointDerivation.toForm k H) h) a

/-- The vectors `torusLie φ l` form the Lie algebra of the torus. -/
theorem range_torusLieHom :
    LinearMap.range (torusLieHom φ) = LinearMap.range (PointDerivation.map φ).toLinearMap := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨l, rfl⟩
    exact ⟨PointDerivation.mk (characterForm l) fun f g => characterForm_mul l f g,
      PointDerivation.ext fun _ => rfl⟩
  · rintro _ ⟨x, rfl⟩
    let l : X →+ k := AddMonoidHom.mk'
      (fun χ => PointDerivation.toForm k _ x (AddMonoidAlgebra.single χ 1)) fun χ ψ => by
        rw [← mul_one (1 : k), ← AddMonoidAlgebra.single_mul_single, PointDerivation.toForm_mul]
        simp [add_comm]
    refine ⟨l, PointDerivation.ext fun a => ?_⟩
    rw [torusLieHom_apply, toForm_torusLie]
    change _ = PointDerivation.toForm k _ x (φ a)
    induction φ a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, hf, hg]
    | single χ c =>
      rw [characterForm_single, show AddMonoidAlgebra.single χ c =
        c • AddMonoidAlgebra.single χ (1 : k) by simp, map_smul]
      rfl

end General

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]

variable {φ : H →ₐc[k] AddMonoidAlgebra k X}

omit [IsAlgClosed k] in
/-- The weight spaces of the adjoint representation as joint eigenspaces. -/
theorem mem_weightSpace_adjointComodule_iff {α : X} {ξ : PointDerivation k H} :
    ξ ∈ FDComod.weightSpace φ (adjointComodule k H) α ↔
      ∀ l : X →+ k, ⁅torusLie φ l, ξ⁆ = l α • ξ :=
  ⟨fun h l => lieAction_adjointComodule (torusLie φ l) ξ ▸
      FDComod.lieAction_torusLie_of_mem (adjointComodule k H) h l,
    fun h => FDComod.mem_weightSpace_of_forall_torusLie (adjointComodule k H) fun l =>
      (lieAction_adjointComodule (torusLie φ l) ξ).trans (h l)⟩

omit [IsAlgClosed k] in
/-- The joint eigenspaces of the Lie algebra of the torus span the Lie algebra. -/
theorem exists_finsupp_torusWeight (φ : H →ₐc[k] AddMonoidAlgebra k X)
    (ξ : PointDerivation k H) : ∃ f : X →₀ PointDerivation k H,
      (∀ χ, ∀ l : X →+ k, ⁅torusLie φ l, f χ⁆ = l χ • f χ) ∧ (f.sum fun _ m => m) = ξ := by
  obtain ⟨f, hf, hsum⟩ := FDComod.exists_finsupp_weight φ (adjointComodule k H) ξ
  exact ⟨f, fun χ => mem_weightSpace_adjointComodule_iff.1 (hf χ), hsum⟩

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [Module.Free ℤ X] in
/-- The Lie algebra of a torus is commutative. -/
theorem lie_torusLie_torusLie (l m : X →+ k) : ⁅torusLie φ l, torusLie φ m⁆ = 0 := by
  have hm : torusLie φ m ∈ LinearMap.range (PointDerivation.map φ).toLinearMap :=
    range_torusLieHom φ ▸ ⟨m, rfl⟩
  have hl : torusLie φ l ∈ LinearMap.range (PointDerivation.map φ).toLinearMap :=
    range_torusLieHom φ ▸ ⟨l, rfl⟩
  obtain ⟨x, hx⟩ := hl
  obtain ⟨y, hy⟩ := hm
  rw [← hx, ← hy, LieHom.coe_toLinearMap, ← LieHom.map_lie]
  refine (congrArg _ (PointDerivation.ext fun a => ?_)).trans (map_zero _)
  rw [map_zero, LinearMap.zero_apply, PointDerivation.toForm_lie, LinearMap.convMul_apply,
    LinearMap.convMul_apply]
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add] at *; linear_combination hf + hg
  | single χ c =>
    rw [show AddMonoidAlgebra.single χ c = c • AddMonoidAlgebra.single χ (1 : k) by simp]
    simp only [map_smul, smul_eq_mul]
    simp [mul_comm]

namespace BorelTorus

variable [Module.Finite ℤ X] (P : BorelTorus k H X)

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- A point of the torus acts on a weight vector by the value of the character. -/
theorem act_torusPoint {s : Multiplicative X →* k} {M : FDComod k H} {ψ : X} {v : M}
    {φ : H →ₐc[k] AddMonoidAlgebra k X} (hv : v ∈ FDComod.weightSpace φ M ψ) :
    FDComod.act ((AddMonoidAlgebra.lift k k X s).comp
      (φ : H →ₐ[k] AddMonoidAlgebra k X)).toLinearMap M v = s (Multiplicative.ofAdd ψ) • v := by
  rw [FDComod.act_apply]
  have h : ∀ t : M ⊗[k] H, TensorProduct.rid k M (((AddMonoidAlgebra.lift k k X s).comp
      (φ : H →ₐ[k] AddMonoidAlgebra k X)).toLinearMap.lTensor M t) =
      TensorProduct.rid k M ((AddMonoidAlgebra.lift k k X s).toLinearMap.lTensor M
        (φ.toCoalgHom.toLinearMap.lTensor M t)) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m a => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [h, FDComod.mem_weightSpace.1 hv, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
    AlgHom.toLinearMap_apply, AddMonoidAlgebra.lift_single, one_smul]

/-- The root space of a character is the joint eigenspace of the Lie algebra of the torus. -/
theorem mem_weightSpace_iff_forall_lie {α : X} {ξ : PointDerivation k H} :
    ξ ∈ P.weightSpace α ↔ ∀ l : X →+ k, ⁅torusLie P.torus l, ξ⁆ = l α • ξ := by
  rw [← mem_weightSpace_adjointComodule_iff, P.mem_weightSpace]
  refine ⟨fun h => ?_, fun h s => ?_⟩
  · classical
    obtain ⟨f, hf, hsum⟩ := FDComod.exists_finsupp_weight P.torus (adjointComodule k H) ξ
    suffices ∀ ψ ∈ f.support, ψ = α by
      rw [← hsum]
      exact Submodule.sum_mem _ fun ψ hψ => this ψ hψ ▸ hf ψ
    intro ψ hψ
    refine eq_of_forall_character (k := k) fun s => ?_
    have h2 : FDComod.act (P.torusPoint s).toLinearMap (adjointComodule k H)
        (f.sum fun _ m => m) = s (Multiplicative.ofAdd α) • f.sum fun _ m => m := by
      rw [hsum]
      exact (convAction_adjointComodule_point _ ξ).trans (h s)
    have h1 := congrArg (FDComod.act (FDComod.weightFunctional P.torus ψ) (adjointComodule k H))
      h2
    simp only [Finsupp.sum, map_sum, map_smul, Finset.smul_sum, torusPoint,
      act_torusPoint (hf _), FDComod.act_weightFunctional_eq P.torus _ (hf _), smul_ite,
      smul_zero, Finset.sum_ite_eq', if_pos hψ] at h1
    exact sub_eq_zero.1 ((smul_eq_zero.1 ((sub_smul _ _ _).trans (sub_eq_zero.2 h1))).resolve_right
      (Finsupp.mem_support_iff.1 hψ))
  · exact (convAction_adjointComodule_point _ ξ).symm.trans (act_torusPoint h)

end BorelTorus

end HopfAlgebra
