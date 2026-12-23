import Canon.RingTheory.Frobenius.Comultiplication
import Canon.RingTheory.Frobenius.Trace
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.Topology.Connected.TotallyDisconnected


open TensorProduct PiTensorProduct

noncomputable section

/-- The **difference permutation** `σ(φ, φ')` of two labellings `φ` and `φ'` of the components of
a space by `k` labels: the permutation `φ'⁻¹ ∘ φ` of the labels, which sends the label that `φ`
gives a component to the label that `φ'` gives it.  The space need not be a `1`-manifold.

See more: juhasz-tqft-via-surgery p.31
Convention: a class in `MCG(C_k, M)` is given as the labelling of the components of `M` that it induces, the bijection sending `i` to the component of the image of `S¹ × {i}`, with the labels `1, …, k` the elements of `Fin k`. -/
def ComponentLabeling.diffPerm {X : Type*} [TopologicalSpace X] {k : ℕ}
    (φ φ' : Fin k ≃ ConnectedComponents X) : Equiv.Perm (Fin k) :=
  φ.trans φ'.symm

def Homeomorph.connectedComponentsCongr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (d : X ≃ₜ Y) : ConnectedComponents X ≃ ConnectedComponents Y :=
  (d.isQuotientMap.isCoinducing.connectedComponentsHomeomorph fun y => by
    have h : (d : X → Y) ⁻¹' {y} = {d.symm y} := Set.ext fun x => by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Homeomorph.eq_symm_apply]
    exact h ▸ isConnected_singleton).toEquiv

def ConnectedComponents.sumEquiv (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    ConnectedComponents (X ⊕ Y) ≃ ConnectedComponents X ⊕ ConnectedComponents Y :=
  (ConnectedComponents.equivOfIsClopen
      (U := fun b : Bool => cond b (Set.range (Sum.inr : Y → X ⊕ Y)) (Set.range Sum.inl))
      (fun b => by cases b; exacts [isClopen_range_inl, isClopen_range_inr])
      (by
        intro b c hbc
        cases b <;> cases c
        · exact absurd rfl hbc
        · exact Set.isCompl_range_inl_range_inr.disjoint
        · exact Set.isCompl_range_inl_range_inr.disjoint.symm
        · exact absurd rfl hbc)
      (by rw [← Set.union_eq_iUnion, Set.union_comm, Set.range_inl_union_range_inr])).trans
    { toFun := fun
        | ⟨false, c⟩ => .inl (Topology.IsEmbedding.inl.toHomeomorph.connectedComponentsCongr.symm c)
        | ⟨true, c⟩ => .inr (Topology.IsEmbedding.inr.toHomeomorph.connectedComponentsCongr.symm c)
      invFun := fun
        | .inl c => ⟨false, Topology.IsEmbedding.inl.toHomeomorph.connectedComponentsCongr c⟩
        | .inr c => ⟨true, Topology.IsEmbedding.inr.toHomeomorph.connectedComponentsCongr c⟩
      left_inv := by rintro ⟨_ | _, c⟩ <;> simp only [Equiv.apply_symm_apply]
      right_inv := by rintro (c | c) <;> simp only [Equiv.symm_apply_apply] }

def ComponentLabeling.sum {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k l : ℕ}
    (φ : Fin k ≃ ConnectedComponents X) (ψ : Fin l ≃ ConnectedComponents Y) :
    Fin (k + l) ≃ ConnectedComponents (X ⊕ Y) :=
  finSumFinEquiv.symm.trans ((φ.sumCongr ψ).trans (ConnectedComponents.sumEquiv X Y).symm)

namespace FrobeniusTQFT

variable (K : Type*) [Field K] (A : Type*) [Ring A] [Algebra K A]
variable {X : Type*} [TopologicalSpace X] {k : ℕ}

set_option hygiene false in
local notation "e₁" => (PiTensorProduct.subsingletonEquiv 0 : ⨂[K]^1 A ≃ₗ[K] A)
set_option hygiene false in
local notation "e₀" => (PiTensorProduct.isEmptyEquiv (Fin 0) : ⨂[K]^0 A ≃ₗ[K] K)

def space (X : Type*) [TopologicalSpace X] (k : ℕ) :
    Submodule K ((Fin k ≃ ConnectedComponents X) → ⨂[K]^k A) where
  carrier := {a | ∀ φ φ', a φ' = reindex K (fun _ => A) (ComponentLabeling.diffPerm φ φ') (a φ)}
  add_mem' ha hb φ φ' := by simp only [Pi.add_apply, map_add, ha φ φ', hb φ φ']
  zero_mem' φ φ' := by simp only [Pi.zero_apply, map_zero]
  smul_mem' c a ha φ φ' := by simp only [Pi.smul_apply, map_smul, ha φ φ']

def obj (X : Type*) [TopologicalSpace X] :
    Submodule K ((Fin (Nat.card (ConnectedComponents X)) ≃ ConnectedComponents X) →
      ⨂[K]^(Nat.card (ConnectedComponents X)) A) :=
  space K A X (Nat.card (ConnectedComponents X))

def ofLabeling (φ : Fin k ≃ ConnectedComponents X) : ⨂[K]^k A →ₗ[K] space K A X k where
  toFun x := ⟨fun φ' => reindex K (fun _ => A) (ComponentLabeling.diffPerm φ φ') x, fun ψ ψ' => by
    have h : (ComponentLabeling.diffPerm φ ψ).trans (ComponentLabeling.diffPerm ψ ψ') =
        ComponentLabeling.diffPerm φ ψ' :=
      Equiv.ext fun i => by
        simp only [ComponentLabeling.diffPerm, Equiv.trans_apply, Equiv.apply_symm_apply]
    have := LinearEquiv.congr_fun
      (reindex_trans (R := K) (s := fun _ : Fin k => A) (ComponentLabeling.diffPerm φ ψ)
        (ComponentLabeling.diffPerm ψ ψ')) x
    rw [h] at this
    exact this.symm⟩
  map_add' x y := Subtype.ext (funext fun _ => map_add _ _ _)
  map_smul' c x := Subtype.ext (funext fun _ => map_smul _ _ _)

def map {Y : Type*} [TopologicalSpace Y] (d : X ≃ₜ Y) : space K A X k →ₗ[K] space K A Y k where
  toFun a := ⟨fun ψ => a.1 (ψ.trans d.connectedComponentsCongr.symm), fun ψ ψ' => by
    have h : ComponentLabeling.diffPerm (ψ.trans d.connectedComponentsCongr.symm)
        (ψ'.trans d.connectedComponentsCongr.symm) = ComponentLabeling.diffPerm ψ ψ' :=
      Equiv.ext fun i => by
        simp only [ComponentLabeling.diffPerm, Equiv.trans_apply, Equiv.symm_trans_apply,
          Equiv.symm_symm, Equiv.apply_symm_apply]
    have := a.2 (ψ.trans d.connectedComponentsCongr.symm) (ψ'.trans d.connectedComponentsCongr.symm)
    rwa [h] at this⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def unitTensor : ⨂[K]^0 A →ₗ[K] ⨂[K]^1 A :=
  (e₁).symm.toLinearMap ∘ₗ Algebra.linearMap K A ∘ₗ (e₀).toLinearMap

def mulTensor : ⨂[K]^2 A →ₗ[K] ⨂[K]^1 A :=
  (e₁).symm.toLinearMap ∘ₗ PiTensorProduct.lift (MultilinearMap.mkPiAlgebraFin K 2 A)

def comulTensor (θ : A →ₗ[K] K) : ⨂[K]^1 A →ₗ[K] ⨂[K]^2 A :=
  (TensorPower.mulEquiv (n := 1) (m := 1)).toLinearMap ∘ₗ
    TensorProduct.map (e₁).symm.toLinearMap (e₁).symm.toLinearMap ∘ₗ
      LinearMap.frobeniusComul θ ∘ₗ (e₁).toLinearMap

def traceTensor (θ : A →ₗ[K] K) : ⨂[K]^1 A →ₗ[K] ⨂[K]^0 A :=
  (e₀).symm.toLinearMap ∘ₗ θ ∘ₗ (e₁).toLinearMap

def surgeryMap {Y : Type*} [TopologicalSpace Y] {m p q : ℕ}
    (φ : Fin (m + p) ≃ ConnectedComponents X) (ψ : Fin (m + q) ≃ ConnectedComponents Y)
    (f : ⨂[K]^p A →ₗ[K] ⨂[K]^q A) :
    space K A X (m + p) →ₗ[K] space K A Y (m + q) :=
  ofLabeling K A ψ ∘ₗ TensorPower.juxtapose LinearMap.id f ∘ₗ LinearMap.proj φ ∘ₗ
    (space K A X (m + p)).subtype

end FrobeniusTQFT
