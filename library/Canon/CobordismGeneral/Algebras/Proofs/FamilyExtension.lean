import Canon.CobordismGeneral.Algebras.Proofs.Small
import Canon.CobordismGeneral.Algebras.Proofs.TensorModel

/-!
# A family with prescribed chains at the single labels

Every tuple of chains of bimodules, one for each label, extends to a family over the sets of
labels: the chain of a set is the tensor product over `k` of the chains of its labels, moved into
the space of countable dimension.

## Main definitions and results

* `CobordismGeneral.Algebras.familyOfChains C`: the family.
* `CobordismGeneral.Algebras.familyOfChainsSingle C β`: its chain at a single label is the given
  one.
* `CobordismGeneral.Algebras.exists_family_of_chains`: every tuple of chains comes from a family.
-/

open CategoryTheory
open scoped TensorProduct

noncomputable section

namespace CobordismGeneral.Algebras

open Labels

variable {k : Type} [Field k] {m p : ℕ} (C : Fin m → Chain k p)

namespace LabelTensor

/-- Tensor products of carriers of chains have countable dimension. -/
theorem rank_carrier_toModel_le (S : Labels m) {i j : Fin (p + 1)} (h : i ≤ j) :
    Module.rank k (Carrier (fun β => (C β).toModel) S i j) ≤ Cardinal.aleph0 :=
  rank_piTensorProduct_le_aleph0 (M := fun β : S.Index => (C β.1).toModel.V i j) fun β =>
    rank_le_aleph0_of_linearEquiv (X := ↥((C β.1).car i j h)) (Y := (C β.1).toModel.V i j)
      (rank_carrier_le ((C β.1).car i j h)) ((C β.1).toModelEquiv h).symm

/-- The chosen carrier in the space of countable dimension. -/
def place (S : Labels m) (i j : Fin (p + 1)) (h : i ≤ j) :
    Carrier (fun β => (C β).toModel) S i j ≃ₗ[k]
      carrierOf k (Carrier (fun β => (C β).toModel) S i j) (rank_carrier_toModel_le C S h) :=
  carrierEquiv k _ (rank_carrier_toModel_le C S h)

variable (N : Fin m → ChainModel k p)

/-- The product is commutative. -/
theorem mul_comm {S T U : Labels m} (h : IsPartition S T U) {i j : Fin (p + 1)}
    (x : Carrier N S i j) (y : Carrier N T i j) :
    mul N h i j x y = mul N h.symm i j y x := by
  have e : mul N h i j = (mul N h.symm i j).flip :=
    hom_ext _ fun a => hom_ext _ fun b => by
      obtain ⟨w, ha, hb, hw⟩ := exists_mul_arrows N h a b
      change mul N h i j (arrows N S a) (arrows N T b) =
        mul N h.symm i j (arrows N T b) (arrows N S a)
      rw [hw, ha, hb, mul_arrows]
  exact LinearMap.congr_fun₂ e x y

/-- The product is associative. -/
theorem mul_assoc {S T R ST TR U : Labels m} (hST : IsPartition S T ST) (hTR : IsPartition T R TR)
    (h₁ : IsPartition ST R U) (h₂ : IsPartition S TR U) {i j : Fin (p + 1)}
    (x : Carrier N S i j) (y : Carrier N T i j) (z : Carrier N R i j) :
    mul N h₁ i j (mul N hST i j x y) z = mul N h₂ i j x (mul N hTR i j y z) := by
  have e : (mul N hST i j).compr₂ (mul N h₁ i j) =
      (LinearMap.llcomp k _ _ _).flip (mul N hTR i j) ∘ₗ
        (LinearMap.llcomp k _ _ _) ∘ₗ mul N h₂ i j :=
    hom_ext _ fun a => hom_ext _ fun b => hom_ext _ fun c => by
      change mul N h₁ i j (mul N hST i j (arrows N S a) (arrows N T b)) (arrows N R c) =
        mul N h₂ i j (arrows N S a) (mul N hTR i j (arrows N T b) (arrows N R c))
      obtain ⟨v, hva, hvb⟩ := exists_merge (fun β => (N β).V i j) hST a b
      obtain ⟨w, hwv, hwc⟩ := exists_merge (fun β => (N β).V i j) h₁ v c
      have ha : arrows N S a = arrows N S w :=
        pure_congr _ fun β hβ => (hva β hβ).trans (hwv β (hST.left_mem hβ))
      have hb : arrows N T b = arrows N T w :=
        pure_congr _ fun β hβ => (hvb β hβ).trans (hwv β (hST.right_mem hβ))
      have hc : arrows N R c = arrows N R w := pure_congr _ hwc
      rw [ha, hb, hc, mul_arrows, mul_arrows, mul_arrows, mul_arrows]
  exact LinearMap.congr_fun (LinearMap.congr_fun₂ e x y) z

/-- The product of the units is the unit. -/
theorem mul_one {S T U : Labels m} (h : IsPartition S T U) (i : Fin (p + 1)) :
    mul N h i i (one N S i) (one N T i) = one N U i :=
  mul_arrows N h _

/-- A product with the empty tensor changes nothing. -/
theorem mul_empty {S : Labels m} {i j : Fin (p + 1)} (g : ∀ β, (N β).V i j)
    (x : Carrier N S i j) :
    mul N (isPartition_empty S) i j x (arrows N (Labels.empty m) g) = x := by
  have e : (mul N (isPartition_empty S) i j).flip (arrows N (Labels.empty m) g) = LinearMap.id :=
    hom_ext _ fun a => by
      change mul N (isPartition_empty S) i j (arrows N S a) (arrows N _ g) = arrows N S a
      rw [show arrows N (Labels.empty m) g = arrows N (Labels.empty m) a from
        pure_congr _ fun _ hβ => hβ.elim, mul_arrows]
  exact LinearMap.congr_fun e x

/-- The chain of a set of labels on the chosen carriers. -/
def placedChain (S : Labels m) : Chain k p :=
  (tensorModel (fun β => (C β).toModel) S).toChain
    (fun i j h => carrierOf k (Carrier (fun β => (C β).toModel) S i j)
      (rank_carrier_toModel_le C S h))
    (place C S)

/-- The isomorphism of the tensor product with the carrier of the chain of a set of labels. -/
def placed (S : Labels m) {i j : Fin (p + 1)} (h : i ≤ j) :
    Carrier (fun β => (C β).toModel) S i j ≃ₗ[k] (placedChain C S).car i j h :=
  place C S i j h

/-- Composition in the chain of a set of labels. -/
theorem placedChain_comp (S : Labels m) {i j l : Fin (p + 1)} (hij : i ≤ j) (hjl : j ≤ l)
    (x : Carrier (fun β => (C β).toModel) S i j) (y : Carrier (fun β => (C β).toModel) S j l) :
    (placedChain C S).comp hij hjl (placed C S hij x) (placed C S hjl y) =
      placed C S (hij.trans hjl) (comp (fun β => (C β).toModel) S hij hjl x y) :=
  show (place C S i l (hij.trans hjl)) (comp (fun β => (C β).toModel) S hij hjl
      ((place C S i j hij).symm (place C S i j hij x))
      ((place C S j l hjl).symm (place C S j l hjl y))) = _ by
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    rfl

/-- The units of the chain of a set of labels. -/
theorem placedChain_one (S : Labels m) (i : Fin (p + 1)) :
    (placedChain C S).one i = placed C S le_rfl (one (fun β => (C β).toModel) S i) :=
  rfl

/-- The product of the chains along a partition. -/
def placedMul {S T U : Labels m} (h : IsPartition S T U) {i j : Fin (p + 1)} (hij : i ≤ j) :
    (placedChain C S).car i j hij →ₗ[k] (placedChain C T).car i j hij →ₗ[k]
      (placedChain C U).car i j hij :=
  ((mul (fun β => (C β).toModel) h i j).compl₁₂ (placed C S hij).symm.toLinearMap
    (placed C T hij).symm.toLinearMap).compr₂ (placed C U hij).toLinearMap

/-- The product of the chains on placed tensors. -/
theorem placedMul_apply {S T U : Labels m} (h : IsPartition S T U) {i j : Fin (p + 1)}
    (hij : i ≤ j) (x : Carrier (fun β => (C β).toModel) S i j)
    (y : Carrier (fun β => (C β).toModel) T i j) :
    placedMul C h hij (placed C S hij x) (placed C T hij y) =
      placed C U hij (mul (fun β => (C β).toModel) h i j x y) := by
  simp [placedMul]

end LabelTensor

open LabelTensor

/-- The family of the tensor products of a tuple of chains over the sets of labels. -/
def familyOfChains : Family k m p where
  chain := placedChain C
  mul h _ _ hij := placedMul C h hij
  mul_comm {S T U} h {i j} hij x y := by
    obtain ⟨x, rfl⟩ := (placed C S hij).surjective x
    obtain ⟨y, rfl⟩ := (placed C T hij).surjective y
    rw [placedMul_apply, placedMul_apply, LabelTensor.mul_comm]
  mul_assoc {S T R ST TR U} hST hTR h₁ h₂ {i j} hij x y z := by
    obtain ⟨x, rfl⟩ := (placed C S hij).surjective x
    obtain ⟨y, rfl⟩ := (placed C T hij).surjective y
    obtain ⟨z, rfl⟩ := (placed C R hij).surjective z
    rw [placedMul_apply, placedMul_apply, placedMul_apply, placedMul_apply,
      LabelTensor.mul_assoc _ hST hTR h₁ h₂]
  interchange {S T U} h {i j l} hij hjl x y x' y' := by
    obtain ⟨x, rfl⟩ := (placed C S hij).surjective x
    obtain ⟨y, rfl⟩ := (placed C T hij).surjective y
    obtain ⟨x', rfl⟩ := (placed C S hjl).surjective x'
    obtain ⟨y', rfl⟩ := (placed C T hjl).surjective y'
    rw [placedMul_apply, placedMul_apply, placedChain_comp, placedChain_comp, placedChain_comp,
      placedMul_apply, LabelTensor.interchange]
  mul_one h i := by
    rw [placedChain_one, placedChain_one, placedChain_one, placedMul_apply, LabelTensor.mul_one]
  bijective {S T U} h {i j} hij := by
    have e : TensorProduct.lift (placedMul C h hij) =
        ((TensorProduct.congr (placed C S hij).symm (placed C T hij).symm).trans
          ((mulEquiv (k := k) (fun β => (C β).toModel.V i j) h).trans
            (placed C U hij))).toLinearMap :=
      TensorProduct.ext' fun _ _ => rfl
    exact e ▸ LinearEquiv.bijective _
  gen hij := placed C (Labels.empty m) hij (arrows _ _ 0)
  mul_gen {S i j} hij x := by
    obtain ⟨x, rfl⟩ := (placed C S hij).surjective x
    rw [placedMul_apply, mul_empty]
  comp_gen {i j l} hij hjl := by
    rw [placedChain_comp, comp_arrows]
    exact congrArg (placed C _ _) (pure_congr _ fun _ hβ => False.elim hβ)
  gen_self i := by
    rw [placedChain_one]
    exact congrArg (placed C _ _) (pure_congr _ fun _ hβ => False.elim hβ)
  gen_bijective {i j} hij := by
    let e := (emptyEquiv (fun β => (C β).toModel) i j).symm.trans (placed C (Labels.empty m) hij)
    suffices h : (fun c : k => c • placed C (Labels.empty m) hij (arrows _ _ 0)) = e from
      h.symm ▸ e.bijective
    refine funext fun c => e.symm.injective ?_
    simp [e, emptyEquiv_arrows]

/-- At a single label the family is the given chain. -/
def familyOfChainsSingle (β : Fin m) : (familyOfChains C).chain (single β) ≅ C β :=
  Chain.isoMk (C := placedChain C (single β))
    (fun {i j} hij => (placed C (single β) hij).symm.trans
      ((singleEquiv (fun γ => (C γ).toModel) β i j).trans ((C β).toModelEquiv hij)))
    (fun i => by
      rw [placedChain_one, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
        LinearEquiv.trans_apply, LabelTensor.one, singleEquiv_arrows]
      rfl)
    (fun {i j l} hij hjl x y => by
      obtain ⟨x, rfl⟩ := (placed C (single β) hij).surjective x
      obtain ⟨y, rfl⟩ := (placed C (single β) hjl).surjective y
      rw [placedChain_comp]
      simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, singleEquiv_comp]
      rfl)

/-- Every tuple of chains comes, up to isomorphism, from a family. -/
theorem exists_family_of_chains :
    ∃ F : Family k m p, ∀ β, Nonempty (F.chain (single β) ≅ C β) :=
  ⟨familyOfChains C, fun β => ⟨familyOfChainsSingle C β⟩⟩

end CobordismGeneral.Algebras
