/-
The first-order value of the crossings of a graph algebra in a deformation quantisation.
-/
import Mathlib.LinearAlgebra.Contraction
import Canon.FockRosly.GraphAlgebra
import Canon.Lemmas.DefectTQFT.FockRosly.FirstOrder
import Canon.Lemmas.Poisson.InducedBracket

/-!
# Crossings to first order

Let a deformation quantisation be given on the completed graph algebra, with a character `χ` of
its reduction.  The entry `φ ⊗ v` of an edge then has a value, and a vector `v'` (a form `φ'`)
with `φ v' mod ħ` (with `φ' v mod ħ`) equal to this value for all `φ` (all `v`) is a shift of `v`
(of `φ`).  If the R-matrix is `1 + ħ r` modulo `ħ²`, the crossing of two legs contributes the
contraction of `r` with the derivatives of the two entries along these legs.

## Main results

* `DefectTQFT.FockRosly.exists_reorder_value`: the first-order value of a reordering operator.
* `DefectTQFT.FockRosly.crossingList_sum`: the crossings as pairs of ends.
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct Combinatorics
open Combinatorics.CiliatedGraph QuantumGroup QuantumGroup.HadicWeightRep

noncomputable section

namespace DefectTQFT.FockRosly

section Contraction

variable {L : Type*} [AddCommGroup L] [Module ℂ L]

/-- The contraction of a tensor with two linear forms. -/
abbrev contraction (f g : L →ₗ[ℂ] ℂ) : L ⊗[ℂ] L →ₗ[ℂ] ℂ :=
  TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ f g)

/-- Exchanging the two legs of a tensor exchanges the forms contracted with them. -/
theorem contraction_comm (f g : L →ₗ[ℂ] ℂ) (t : L ⊗[ℂ] L) :
    contraction f g (TensorProduct.comm ℂ L L t) = contraction g f t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [contraction, mul_comm]
  | add t t' h h' => simp only [map_add, h, h']

/-- Two sign changes cancel in a contraction. -/
theorem contraction_neg_neg (f g : L →ₗ[ℂ] ℂ) (t : L ⊗[ℂ] L) :
    contraction (-f) (-g) t = contraction f g t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [contraction]
  | add t t' h h' => simp only [map_add, h, h']

end Contraction

section Conjugation

variable {k : Type*} [CommRing k] {M N K : Type*} [AddCommGroup M] [Module k⟦X⟧ M]
  [AddCommGroup N] [Module k⟦X⟧ N] [AddCommGroup K] [Module k⟦X⟧ K]

/-- A conjugate of a first factor that is the identity modulo `X` is the identity modulo `X`. -/
theorem conj_map_left (E : M ≃ₗ[k⟦X⟧] N ⊗[k⟦X⟧] K) {T D : Module.End k⟦X⟧ N}
    (h : ∀ y, T y = y + (X : k⟦X⟧) • D y) (z : M) :
    E.symm (TensorProduct.map T LinearMap.id (E z)) =
      z + (X : k⟦X⟧) • E.symm (TensorProduct.map D LinearMap.id (E z)) := by
  have hT : T = LinearMap.id + (X : k⟦X⟧) • D := LinearMap.ext h
  rw [hT, TensorProduct.map_add_left, TensorProduct.map_smul_left, TensorProduct.map_id,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul,
    LinearEquiv.symm_apply_apply]

/-- A conjugate of a second factor that is the identity modulo `X` is the identity modulo `X`. -/
theorem conj_map_right (E : M ≃ₗ[k⟦X⟧] K ⊗[k⟦X⟧] N) {T D : Module.End k⟦X⟧ N}
    (h : ∀ y, T y = y + (X : k⟦X⟧) • D y) (z : M) :
    E.symm (TensorProduct.map LinearMap.id T (E z)) =
      z + (X : k⟦X⟧) • E.symm (TensorProduct.map LinearMap.id D (E z)) := by
  have hT : T = LinearMap.id + (X : k⟦X⟧) • D := LinearMap.ext h
  rw [hT, TensorProduct.map_add_right, TensorProduct.map_smul_right, TensorProduct.map_id,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul,
    LinearEquiv.symm_apply_apply]

end Conjugation

variable {V H : Type*} [Finite V] [Finite H] (Γ : CiliatedGraph V H)
  {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  [BraidedCategory (HadicWeightRep Λ B α)] (S : Set H)

/-- The completed graph algebra. -/
abbrev completedAlgebra : Subalgebra ℂ⟦X⟧ (∀ m : ℕ,
    RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S ⧸
      Hadic.powIdeal ℂ (RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S) m) :=
  Hadic.completion ℂ (RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S)

/-- The map from the free algebra on the entries to the completed graph algebra. -/
abbrev toCompleted : TensorAlgebra ℂ⟦X⟧ (EntryModule (Λ := Λ) (B := B) (α := α) S) →ₐ[ℂ⟦X⟧]
    completedAlgebra (Λ := Λ) (B := B) (α := α) Γ S :=
  (Hadic.toCompletion ℂ (RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S)).comp
    (RelationAlgebra.mk (Λ := Λ) (B := B) (α := α) Γ S)

/-- Related elements of the free algebra are equal in the completed graph algebra. -/
theorem toCompleted_eq_of_rel
    {x y : TensorAlgebra ℂ⟦X⟧ (EntryModule (Λ := Λ) (B := B) (α := α) S)}
    (h : GraphRel Γ S x y) : toCompleted Γ S x = toCompleted Γ S y :=
  congrArg (Hadic.toCompletion ℂ (RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S))
    (RingQuot.mkAlgHom_rel ℂ⟦X⟧ h)

/-- The entries of an edge in a representation, in the completed graph algebra. -/
def entryMap (e : S) (W : HadicWeightRep Λ B α) :
    EntrySpace W →ₗ[ℂ⟦X⟧] completedAlgebra (Λ := Λ) (B := B) (α := α) Γ S :=
  (toCompleted Γ S).toLinearMap ∘ₗ freeEntry S e W

/-- The products of entries of two edges, in the completed graph algebra. -/
def entryProd (e f : S) (W W' : HadicWeightRep Λ B α) :
    EntrySpace W ⊗[ℂ⟦X⟧] EntrySpace W' →ₗ[ℂ⟦X⟧]
      completedAlgebra (Λ := Λ) (B := B) (α := α) Γ S :=
  (toCompleted Γ S).toLinearMap ∘ₗ freeProduct S e f W W'

/-- The product of two entries. -/
theorem entryProd_tmul (e f : S) (W W' : HadicWeightRep Λ B α) (z : EntrySpace W)
    (z' : EntrySpace W') :
    entryProd Γ S e f W W' (z ⊗ₜ[ℂ⟦X⟧] z') = entryMap Γ S e W z * entryMap Γ S f W' z' := by
  simp [entryProd, entryMap, freeProduct]

/-- The entries are natural in the representation. -/
theorem entryMap_natural (e : S) {W W' : HadicWeightRep Λ B α} (g : W ⟶ W')
    (φ : Module.Dual ℂ⟦X⟧ W'.M) (v : W.M) :
    entryMap Γ S e W (LinearMap.dualMap g.hom φ ⊗ₜ[ℂ⟦X⟧] v) =
      entryMap Γ S e W' (φ ⊗ₜ[ℂ⟦X⟧] g.hom v) :=
  toCompleted_eq_of_rel Γ S (Or.inl ⟨e, W, W', g, φ, v, rfl, rfl⟩)

/-- The fusion relation of the entries of one edge. -/
theorem entryProd_fusion (e : S) (W W' : HadicWeightRep Λ B α) (φ : Module.Dual ℂ⟦X⟧ W.M)
    (v : W.M) (ψ : Module.Dual ℂ⟦X⟧ W'.M) (w : W'.M) :
    entryProd Γ S e e W W'
        (Γ.reorder e.1 e.1 W W' ((φ ⊗ₜ[ℂ⟦X⟧] v) ⊗ₜ[ℂ⟦X⟧] (ψ ⊗ₜ[ℂ⟦X⟧] w))) =
      entryMap Γ S e (W ⊗ W')
        (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M (φ ⊗ₜ[ℂ⟦X⟧] ψ) ⊗ₜ[ℂ⟦X⟧] (v ⊗ₜ[ℂ⟦X⟧] w)) :=
  toCompleted_eq_of_rel Γ S (Or.inr (Or.inr (Or.inl ⟨e, W, W', φ, v, ψ, w, rfl, rfl⟩)))

/-- The exchange relation of two edges. -/
theorem entryProd_exchange {e f : S} (hef : e ≠ f) (W W' : HadicWeightRep Λ B α)
    (z : EntrySpace W) (z' : EntrySpace W') :
    entryProd Γ S e f W W' (Γ.reorder e.1 f.1 W W' (z ⊗ₜ[ℂ⟦X⟧] z')) =
      entryProd Γ S f e W' W (Γ.reorder f.1 e.1 W' W (z' ⊗ₜ[ℂ⟦X⟧] z)) :=
  toCompleted_eq_of_rel Γ S (Or.inr (Or.inr (Or.inr ⟨e, f, hef, W, W', z, z', rfl, rfl⟩)))

variable {A₀ : Type*} [CommRing A₀] [Algebra ℂ A₀]
  (Q : DeformationQuantization ℂ A₀ (completedAlgebra (Λ := Λ) (B := B) (α := α) Γ S))
  (χ : A₀ →ₐ[ℂ] ℂ)

/-- The value of an element of the quantisation at a character of its reduction. -/
def evalAt : completedAlgebra (Λ := Λ) (B := B) (α := α) Γ S
    →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] ℂ where
  toFun a := χ (Q.reduction a)
  map_add' a b := by rw [map_add, map_add]
  map_smul' s a := by rw [Q.reduction_smul, map_smul]

/-- The value is multiplicative. -/
theorem evalAt_mul (a b : completedAlgebra (Λ := Λ) (B := B) (α := α) Γ S) :
    evalAt Γ S Q χ (a * b) = evalAt Γ S Q χ a * evalAt Γ S Q χ b := by
  simp [evalAt]

/-- The value of the entries of an edge. -/
def evalEntry (e : S) (W : HadicWeightRep Λ B α) :
    EntrySpace W →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] ℂ :=
  (evalAt Γ S Q χ).comp (entryMap Γ S e W)

/-- The value of the products of entries. -/
def evalProd (e f : S) (W W' : HadicWeightRep Λ B α) :
    EntrySpace W ⊗[ℂ⟦X⟧] EntrySpace W' →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] ℂ :=
  (evalAt Γ S Q χ).comp (entryProd Γ S e f W W')

/-- The value of a product of two entries. -/
theorem evalProd_tmul (e f : S) (W W' : HadicWeightRep Λ B α) (z : EntrySpace W)
    (z' : EntrySpace W') :
    evalProd Γ S Q χ e f W W' (z ⊗ₜ[ℂ⟦X⟧] z') =
      evalEntry Γ S Q χ e W z * evalEntry Γ S Q χ f W' z' := by
  simp [evalProd, evalEntry, entryProd_tmul, evalAt_mul]

/-- The vector `v'` stands for the image of `v` under the holonomy of `e` at the character: its
coordinates modulo `ħ` are the values of the entries at `v`. -/
def IsShift (e : S) {W : HadicWeightRep Λ B α} (v v' : W.M) : Prop :=
  ∀ φ : Module.Dual ℂ⟦X⟧ W.M, constantCoeff (φ v') = evalEntry Γ S Q χ e W (φ ⊗ₜ[ℂ⟦X⟧] v)

/-- The form `φ'` stands for the composite of `φ` with the holonomy of `e` at the character. -/
def IsCoshift (e : S) {W : HadicWeightRep Λ B α} (φ φ' : Module.Dual ℂ⟦X⟧ W.M) : Prop :=
  ∀ v : W.M, constantCoeff (φ' v) = evalEntry Γ S Q χ e W (φ ⊗ₜ[ℂ⟦X⟧] v)

variable {L : Type*} [AddCommGroup L] [Module ℂ L] (r : L ⊗[ℂ] L)
  (δ : ∀ W : HadicWeightRep Λ B α, Module.Dual ℂ⟦X⟧ W.M → W.M → (L →ₗ[ℂ] ℂ))

/-- The R-matrix is `1 + ħ r` modulo `ħ²` for the derivatives `δ`, on every crossing. -/
def IsFirstOrderCrossing : Prop :=
  ∀ X' Y : HadicWeightRep Λ B α, ∃ D : Module.End ℂ⟦X⟧ (Y.M ⊗[ℂ⟦X⟧] X'.M),
    (∀ z, crossingOp X' Y z = z + (PowerSeries.X : ℂ⟦X⟧) • D z) ∧
      ∀ (φY : Module.Dual ℂ⟦X⟧ Y.M) (φX : Module.Dual ℂ⟦X⟧ X'.M) (y : Y.M) (x : X'.M),
        constantCoeff (TensorProduct.dualDistrib ℂ⟦X⟧ Y.M X'.M (φY ⊗ₜ[ℂ⟦X⟧] φX)
            (D (y ⊗ₜ[ℂ⟦X⟧] x))) =
          contraction (δ X' φX x) (δ Y φY y) r

/-- The derivative on a dual representation is minus the transpose. -/
def IsDualDerivative : Prop :=
  ∀ (W : HadicWeightRep Λ B α) (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M),
    δ (dual W) (Module.Dual.eval ℂ⟦X⟧ W.M v) φ = -δ W φ v

/-- The derivative of the entry `φ ⊗ v` along one of the legs of its edge, with shifts `φ'` and
`v'`: at the source for `false` and at the target for `true`. -/
def endPart (W : HadicWeightRep Λ B α) (φ φ' : Module.Dual ℂ⟦X⟧ W.M) (v v' : W.M) :
    Bool → (L →ₗ[ℂ] ℂ)
  | false => δ W φ' v
  | true => -δ W φ v'

variable {r δ}

/-- The crossing of two legs is the identity modulo `ħ` and its first-order part has as value the
contraction of `r₂₁` with the derivatives of the two entries along these legs. -/
theorem exists_legCrossing_value (hR : IsFirstOrderCrossing r δ) (hδ : IsDualDerivative δ)
    (W W' : HadicWeightRep Λ B α) (a b : Bool) :
    ∃ D : Module.End ℂ⟦X⟧ (EntrySpace W ⊗[ℂ⟦X⟧] EntrySpace W'),
      (∀ z, legCrossing W W' a b z = z + (PowerSeries.X : ℂ⟦X⟧) • D z) ∧
        ∀ (e f : S) (φ φ' : Module.Dual ℂ⟦X⟧ W.M) (v v' : W.M)
          (ψ ψ' : Module.Dual ℂ⟦X⟧ W'.M) (w w' : W'.M),
          IsShift Γ S Q χ e v v' → IsCoshift Γ S Q χ e φ φ' →
          IsShift Γ S Q χ f w w' → IsCoshift Γ S Q χ f ψ ψ' →
          evalProd Γ S Q χ e f W W' (D ((φ ⊗ₜ[ℂ⟦X⟧] v) ⊗ₜ[ℂ⟦X⟧] (ψ ⊗ₜ[ℂ⟦X⟧] w))) =
            contraction (endPart δ W φ φ' v v' a) (endPart δ W' ψ ψ' w w' b)
              (TensorProduct.comm ℂ L L r) := by
  cases a <;> cases b
  · -- two source legs
    obtain ⟨D, hD, hv⟩ := hR W' W
    let E := TensorProduct.tensorTensorTensorComm ℂ⟦X⟧ (dual W).M W.M (dual W').M W'.M
    refine ⟨E.symm.toLinearMap ∘ₗ TensorProduct.map LinearMap.id D ∘ₗ E.toLinearMap,
      fun z => conj_map_right E hD z, fun e f φ φ' v v' ψ ψ' w w' h1 h2 h3 h4 => ?_⟩
    have key : ∀ y : W.M ⊗[ℂ⟦X⟧] W'.M,
        evalProd Γ S Q χ e f W W' (E.symm ((φ ⊗ₜ[ℂ⟦X⟧] ψ) ⊗ₜ[ℂ⟦X⟧] y)) =
          constantCoeff (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M (φ' ⊗ₜ[ℂ⟦X⟧] ψ') y) := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul v₁ w₁ =>
        exact (evalProd_tmul Γ S Q χ e f W W' (φ ⊗ₜ[ℂ⟦X⟧] v₁) (ψ ⊗ₜ[ℂ⟦X⟧] w₁)).trans
          ((congrArg₂ (· * ·) (h2 v₁).symm (h4 w₁).symm).trans
            (map_mul constantCoeff (φ' v₁) (ψ' w₁)).symm)
      | add y y' hy hy' => rw [TensorProduct.tmul_add, map_add, map_add, hy, hy', map_add, map_add]
    refine (key (D (v ⊗ₜ[ℂ⟦X⟧] w))).trans ?_
    exact (hv φ' ψ' v w).trans (contraction_comm _ _ r).symm
  · -- a source leg and a target leg
    obtain ⟨D, hD, hv⟩ := hR (dual W') W
    let E := TensorProduct.congr (TensorProduct.comm ℂ⟦X⟧ (dual W).M W.M)
        (LinearEquiv.refl ℂ⟦X⟧ (EntrySpace W')) ≪≫ₗ
      TensorProduct.tensorTensorTensorComm ℂ⟦X⟧ W.M (dual W).M (dual W').M W'.M
    refine ⟨E.symm.toLinearMap ∘ₗ TensorProduct.map D LinearMap.id ∘ₗ E.toLinearMap,
      fun z => conj_map_left E hD z, fun e f φ φ' v v' ψ ψ' w w' h1 h2 h3 h4 => ?_⟩
    have key : ∀ y : W.M ⊗[ℂ⟦X⟧] (dual W').M,
        evalProd Γ S Q χ e f W W' (E.symm (y ⊗ₜ[ℂ⟦X⟧] (φ ⊗ₜ[ℂ⟦X⟧] w))) =
          constantCoeff (TensorProduct.dualDistrib ℂ⟦X⟧ W.M (dual W').M
            (φ' ⊗ₜ[ℂ⟦X⟧] Module.Dual.eval ℂ⟦X⟧ W'.M w') y) := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul v₁ ψ₁ =>
        exact (evalProd_tmul Γ S Q χ e f W W' (φ ⊗ₜ[ℂ⟦X⟧] v₁) (ψ₁ ⊗ₜ[ℂ⟦X⟧] w)).trans
          ((congrArg₂ (· * ·) (h2 v₁).symm (h3 ψ₁).symm).trans
            (map_mul constantCoeff (φ' v₁) (Module.Dual.eval ℂ⟦X⟧ W'.M w' ψ₁)).symm)
      | add y y' hy hy' => rw [TensorProduct.add_tmul, map_add, map_add, hy, hy', map_add, map_add]
    refine (key (D (v ⊗ₜ[ℂ⟦X⟧] ψ))).trans ((hv φ' _ v ψ).trans ?_)
    exact (congrArg (fun x => contraction x (δ W φ' v) r) (hδ W' ψ w')).trans
      (contraction_comm _ _ r).symm
  · -- a target leg and a source leg
    obtain ⟨D, hD, hv⟩ := hR W' (dual W)
    let E := TensorProduct.congr (LinearEquiv.refl ℂ⟦X⟧ (EntrySpace W))
        (TensorProduct.comm ℂ⟦X⟧ (dual W').M W'.M) ≪≫ₗ
      TensorProduct.tensorTensorTensorComm ℂ⟦X⟧ (dual W).M W.M W'.M (dual W').M
    refine ⟨E.symm.toLinearMap ∘ₗ TensorProduct.map D LinearMap.id ∘ₗ E.toLinearMap,
      fun z => conj_map_left E hD z, fun e f φ φ' v v' ψ ψ' w w' h1 h2 h3 h4 => ?_⟩
    have key : ∀ y : (dual W).M ⊗[ℂ⟦X⟧] W'.M,
        evalProd Γ S Q χ e f W W' (E.symm (y ⊗ₜ[ℂ⟦X⟧] (v ⊗ₜ[ℂ⟦X⟧] ψ))) =
          constantCoeff (TensorProduct.dualDistrib ℂ⟦X⟧ (dual W).M W'.M
            (Module.Dual.eval ℂ⟦X⟧ W.M v' ⊗ₜ[ℂ⟦X⟧] ψ') y) := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul φ₁ w₁ =>
        exact (evalProd_tmul Γ S Q χ e f W W' (φ₁ ⊗ₜ[ℂ⟦X⟧] v) (ψ ⊗ₜ[ℂ⟦X⟧] w₁)).trans
          ((congrArg₂ (· * ·) (h1 φ₁).symm (h4 w₁).symm).trans
            (map_mul constantCoeff (Module.Dual.eval ℂ⟦X⟧ W.M v' φ₁) (ψ' w₁)).symm)
      | add y y' hy hy' => rw [TensorProduct.add_tmul, map_add, map_add, hy, hy', map_add, map_add]
    refine (key (D (φ ⊗ₜ[ℂ⟦X⟧] w))).trans ((hv _ ψ' φ w).trans ?_)
    exact (congrArg (fun x => contraction (δ W' ψ' w) x r) (hδ W φ v')).trans
      (contraction_comm _ _ r).symm
  · -- two target legs
    obtain ⟨D, hD, hv⟩ := hR (dual W') (dual W)
    let E := TensorProduct.tensorTensorTensorComm ℂ⟦X⟧ (dual W).M W.M (dual W').M W'.M
    refine ⟨E.symm.toLinearMap ∘ₗ TensorProduct.map D LinearMap.id ∘ₗ E.toLinearMap,
      fun z => conj_map_left E hD z, fun e f φ φ' v v' ψ ψ' w w' h1 h2 h3 h4 => ?_⟩
    have key : ∀ y : (dual W).M ⊗[ℂ⟦X⟧] (dual W').M,
        evalProd Γ S Q χ e f W W' (E.symm (y ⊗ₜ[ℂ⟦X⟧] (v ⊗ₜ[ℂ⟦X⟧] w))) =
          constantCoeff (TensorProduct.dualDistrib ℂ⟦X⟧ (dual W).M (dual W').M
            (Module.Dual.eval ℂ⟦X⟧ W.M v' ⊗ₜ[ℂ⟦X⟧] Module.Dual.eval ℂ⟦X⟧ W'.M w') y) := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul φ₁ ψ₁ =>
        exact (evalProd_tmul Γ S Q χ e f W W' (φ₁ ⊗ₜ[ℂ⟦X⟧] v) (ψ₁ ⊗ₜ[ℂ⟦X⟧] w)).trans
          ((congrArg₂ (· * ·) (h1 φ₁).symm (h3 ψ₁).symm).trans
            (map_mul constantCoeff (Module.Dual.eval ℂ⟦X⟧ W.M v' φ₁) (Module.Dual.eval ℂ⟦X⟧ W'.M w' ψ₁)).symm)
      | add y y' hy hy' => rw [TensorProduct.add_tmul, map_add, map_add, hy, hy', map_add, map_add]
    refine (key (D (φ ⊗ₜ[ℂ⟦X⟧] ψ))).trans ((hv _ _ φ ψ).trans ?_)
    exact (congrArg₂ (fun x y => contraction x y r) (hδ W' ψ w') (hδ W φ v')).trans
      (contraction_comm _ _ r).symm

/-- A reordering operator is the identity modulo `ħ` and its first-order part has as value the
sum over its crossings. -/
theorem exists_reorder_value (hR : IsFirstOrderCrossing r δ) (hδ : IsDualDerivative δ)
    (e₁ f₁ : H) (W W' : HadicWeightRep Λ B α) :
    ∃ D : Module.End ℂ⟦X⟧ (EntrySpace W ⊗[ℂ⟦X⟧] EntrySpace W'),
      (∀ z, Γ.reorder e₁ f₁ W W' z = z + (PowerSeries.X : ℂ⟦X⟧) • D z) ∧
        ∀ (e f : S) (φ φ' : Module.Dual ℂ⟦X⟧ W.M) (v v' : W.M)
          (ψ ψ' : Module.Dual ℂ⟦X⟧ W'.M) (w w' : W'.M),
          IsShift Γ S Q χ e v v' → IsCoshift Γ S Q χ e φ φ' →
          IsShift Γ S Q χ f w w' → IsCoshift Γ S Q χ f ψ ψ' →
          evalProd Γ S Q χ e f W W' (D ((φ ⊗ₜ[ℂ⟦X⟧] v) ⊗ₜ[ℂ⟦X⟧] (ψ ⊗ₜ[ℂ⟦X⟧] w))) =
            ((Γ.crossingList e₁ f₁).map fun p =>
              contraction (endPart δ W φ φ' v v' p.1) (endPart δ W' ψ ψ' w w' p.2)
                (TensorProduct.comm ℂ L L r)).sum := by
  choose D hD hv using fun p : Bool × Bool =>
    exists_legCrossing_value Γ S Q χ hR hδ W W' p.1 p.2
  obtain ⟨E, hE, hL⟩ := exists_firstOrder_prod (N := ℂ) (Γ.crossingList e₁ f₁).reverse
    (fun p => legCrossing W W' p.1 p.2) D fun p _ => hD p
  refine ⟨E, fun z => ?_, fun e f φ φ' v v' ψ ψ' w w' h1 h2 h3 h4 => ?_⟩
  · rw [← hE z, CiliatedGraph.reorder, List.map_reverse]
  · rw [hL, List.map_reverse, List.sum_reverse]
    exact congrArg List.sum
      (List.map_congr_left fun p _ => hv p e f φ φ' v v' ψ ψ' w w' h1 h2 h3 h4)

/-- A sum over a filtered list of two elements. -/
theorem sum_map_filter_pair {P M : Type*} [AddCommMonoid M] (p : P → Bool) (F : P → M)
    (x y : P) :
    (([x, y].filter p).map F).sum = (if p x then F x else 0) + if p y then F y else 0 := by
  rw [List.filter_cons, List.filter_cons, List.filter_nil]
  split_ifs <;> simp

open Classical in
/-- The crossings of two edges are the pairs of their ends with the leg of the second first. -/
theorem crossingList_sum (e f : H) (F : Bool × Bool → ℂ) :
    ((Γ.crossingList e f).map F).sum = ∑ a : Bool, ∑ b : Bool,
      if Γ.Before (Γ.edgeEnd f b) (Γ.edgeEnd e a) ∨
        (b = true ∧ Γ.edgeEnd f b = Γ.edgeEnd e a) then F (a, b) else 0 := by
  simp only [CiliatedGraph.crossingList, List.map_flatMap, List.map_map, Fintype.sum_bool]
  by_cases h₁ : Γ.Before (Γ.edgeEnd f false) (Γ.edgeEnd f true) <;>
    by_cases h₂ : Γ.Before (Γ.edgeEnd e false) (Γ.edgeEnd e true) <;>
    simp [h₁, h₂, sum_map_filter_pair, -Bool.if_false_left, -Bool.if_true_left] <;>
    abel

end DefectTQFT.FockRosly

end
