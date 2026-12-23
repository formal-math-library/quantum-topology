/-
The matrices of the morphisms of products in a state model.
-/
import Canon.Bridge.Proofs.TQFT.Reconstruction.FamilyCup
import Canon.Bridge.Proofs.TQFT.Reconstruction.Gram
import Canon.Bridge.Proofs.TQFT.Reconstruction.StateModel
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The matrices of morphisms in a state model

Bent along the cup of its source, a morphism between products of families becomes a state, whose
tensor in a state model is a matrix.  These matrices compose, the identity has the identity
matrix, morphisms side by side have the products of their matrices, bijections permute the
coordinates and scalars act by their values.

## Main definitions

* `TensorReconstruction.Seed.StateModel.matrix`.

## Main results

* `TensorReconstruction.Seed.StateModel.matrix_comp`,
  `TensorReconstruction.Seed.StateModel.matrix_id`,
  `TensorReconstruction.Seed.StateModel.matrix_box`.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace TensorReconstruction

universe v u

variable {G : Type}

section Index

variable {n : G → ℕ} {L M : Type} {c : L → G} {d : M → G}

/-- An index of a disjoint union is joined from its two restrictions. -/
theorem joinIndex_eta (K : Index n (Sum.elim c d)) :
    joinIndex (fun l => K (Sum.inl l)) (fun m => K (Sum.inr m)) = K := by
  funext l
  cases l <;> rfl

variable (n c d) in
/-- An index of a disjoint union is a pair of indices. -/
def joinIndexEquiv : Index n c × Index n d ≃ Index n (Sum.elim c d) where
  toFun p := joinIndex p.1 p.2
  invFun K := (fun l => K (Sum.inl l), fun m => K (Sum.inr m))
  left_inv _ := rfl
  right_inv := joinIndex_eta

variable (n) in
/-- The index of the source of a bijection from one of its target. -/
def pullIndex (σ : L ≃ M) (h : ∀ l, d (σ l) = c l) (J : Index n d) : Index n c :=
  fun l => Fin.cast (congrArg n (h l)) (J (σ l))

/-- Relabelling the second part of a joined index relabels that part. -/
theorem joinIndex_pull (σ : L ≃ M) (h : ∀ l, d (σ l) = c l) {N : Type} {e : N → G}
    (hs : ∀ l, Sum.elim e d ((Equiv.refl N).sumCongr σ l) = Sum.elim e c l) (I : Index n e)
    (J : Index n d) :
    (fun l => Fin.cast (congrArg n (hs l)) (joinIndex I J ((Equiv.refl N).sumCongr σ l))) =
      joinIndex I (pullIndex n σ h J) := by
  funext l
  cases l <;> rfl

variable [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]

/-- The sum against the diagonal. -/
theorem sum_matchTensor_swap (φ : Index n (Sum.elim c c) → ℂ) :
    ∑ J, matchTensor n (Sum.elim c c) Sum.swap J * φ J = ∑ K : Index n c, φ (joinIndex K K) := by
  classical
  refine (Fintype.sum_of_injective (fun K : Index n c => joinIndex K K)
    (fun K K' e => funext fun l => congrFun e (Sum.inl l)) _ _ (fun J hJ => ?_) fun K => ?_).symm
  · refine mul_eq_zero_of_left (if_neg fun hc => hJ ⟨fun l => J (Sum.inl l), funext ?_⟩) _
    rintro (l | l)
    · rfl
    · exact Fin.ext (hc (Sum.inl l)).symm
  · have h : matchTensor n (Sum.elim c c) Sum.swap (joinIndex K K) = 1 :=
      if_pos (by rintro (l | l) <;> rfl)
    rw [h, one_mul]

end Index

/-- An idempotent matrix whose trace is its size is the identity. -/
theorem eq_one_of_isIdempotentElem {m : Type*} [Fintype m] [DecidableEq m] {P : Matrix m m ℂ}
    (hP : IsIdempotentElem P) (ht : P.trace = Fintype.card m) : P = 1 := by
  have hf : IsIdempotentElem (Matrix.toLin' (1 - P)) := hP.one_sub.map Matrix.toLinAlgEquiv'
  have h0 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hf
    (by rw [Matrix.trace_toLin'_eq, Matrix.trace_sub, Matrix.trace_one, ht, sub_self])
  rw [map_eq_zero_iff _ Matrix.toLin'.injective, sub_eq_zero] at h0
  exact h0.symm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {X : G → C}

namespace Seed.StateModel

variable {S : Seed X} (T : S.StateModel)

/-- The tensor of a product of states is the product of their tensors. -/
theorem tensor_mulState {L M : Type} [Fintype L] [Fintype M] {c : L → G} {d : M → G}
    (x : State X c) (y : State X d) (K : Index S.dim (Sum.elim c d)) :
    T.tensor (Sum.elim c d) (mulState x y) K =
      T.tensor c x (fun l => K (Sum.inl l)) * T.tensor d y fun m => K (Sum.inr m) := by
  conv_lhs => rw [← joinIndex_eta K]
  exact T.tensor_mul _ _ _ _

/-- The tensor of the state of no colours is `1`. -/
theorem tensor_emptyState {L : Type} [Fintype L] [IsEmpty L] (c : L → G) (I : Index S.dim c) :
    T.tensor c (emptyState c) I = 1 := by
  have h := T.tensor_scalar c (𝟙 _) I
  rwa [Category.id_comp, S.value_id] at h

/-- The matrix of a morphism between products of families. -/
def matrix {L M : Type} [Fintype L] [Fintype M] {c : L → G} {d : M → G}
    (f : prodObj X c ⟶ prodObj X d) : Matrix (Index S.dim c) (Index S.dim d) ℂ :=
  Matrix.of fun I J => T.tensor (Sum.elim c d) (bend (S.familyCup c) f) (joinIndex I J)

variable {L M : Type} [Fintype L] [Fintype M] {c : L → G} {d : M → G}

/-- The matrix of a composite is the product of the matrices. -/
theorem matrix_comp [DecidableEq M] {N : Type} [Fintype N] {e : N → G}
    (f : prodObj X c ⟶ prodObj X d) (g : prodObj X d ⟶ prodObj X e) :
    T.matrix (f ≫ g) = T.matrix f * T.matrix g := by
  ext I K
  rw [Matrix.mul_apply, matrix, Matrix.of_apply, ← bend_box, ← bend_splice (S.isCup_familyCup d),
    T.tensor_cut (S.isPairing_familyCup d), sum_matchTensor_swap]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [T.tensor_relabel, T.tensor_mulState]
  refine congrArg₂ (· * ·) (congrArg _ (funext ?_)) (congrArg _ (funext ?_)) <;>
    rintro (l | l) <;> rfl

/-- The trace of the matrix of the identity. -/
theorem trace_matrix_id [DecidableEq L] :
    (T.matrix (𝟙 (prodObj X c))).trace = Fintype.card (Index S.dim c) := by
  have h : S.pair (cupState (S.familyCup c)) (cupState (S.familyCup c)) =
      (T.matrix (𝟙 (prodObj X c))).trace := by
    let e : Empty → G := fun i => i.elim
    have hcut : mulState (cupState (S.familyCup c)) (emptyState e) ≫
        cutLeft (S.dag (cupState (S.familyCup c))) =
        (cupState (S.familyCup c) ≫ S.dag (cupState (S.familyCup c))) ≫ emptyState e :=
      mulState_cutLeft _ _ _
    have h₁ := T.tensor_scalar e
      (cupState (S.familyCup c) ≫ S.dag (cupState (S.familyCup c))) fun i => i.elim
    rw [← hcut, T.tensor_cut (S.isPairing_familyCup c), sum_matchTensor_swap] at h₁
    rw [pair, ← h₁, Matrix.trace]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [T.tensor_mul, T.tensor_emptyState, mul_one, Matrix.diag_apply, matrix, Matrix.of_apply,
      bend_id]
  rw [← h, S.pair_eq_pairing (S.isPairing_familyCup c) (S.isPairing_familyCup c), pairing_apply,
    sum_matchTensor_swap]
  refine Eq.trans (Finset.sum_congr rfl fun K _ => show _ = (1 : ℂ) from
    if_pos (by rintro (l | l) <;> rfl)) ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- The identity has the identity matrix. -/
theorem matrix_id [DecidableEq L] : T.matrix (𝟙 (prodObj X c)) = 1 := by
  refine eq_one_of_isIdempotentElem ?_ T.trace_matrix_id
  rw [IsIdempotentElem, ← T.matrix_comp, Category.comp_id]

/-- A bijection permutes the coordinates. -/
theorem matrix_relabel [DecidableEq L] (σ : L ≃ M) (h : ∀ l, d (σ l) = c l) (I : Index S.dim c)
    (J : Index S.dim d) :
    T.matrix (relabel σ h).hom I J =
      (1 : Matrix (Index S.dim c) (Index S.dim c) ℂ) I (pullIndex S.dim σ h J) := by
  have hs : ∀ l, Sum.elim c d ((Equiv.refl L).sumCongr σ l) = Sum.elim c c l := by
    rintro (l | l)
    · rfl
    · exact h l
  have hbox : box (𝟙 (prodObj X c)) (relabel σ h).hom =
      (relabel ((Equiv.refl L).sumCongr σ) hs).hom := by
    exact (congrArg (box · _) (relabel_hom_eq_id (X := X) (c := c) (σ := Equiv.refl L)
      (fun _ => rfl) fun _ => rfl).symm).trans (box_relabel (Equiv.refl L) σ _ h hs)
  rw [← T.matrix_id, matrix, Matrix.of_apply, matrix, Matrix.of_apply, bend_id, bend, hbox,
    T.tensor_relabel, joinIndex_pull σ h hs]

/-- Morphisms side by side have the products of their matrices. -/
theorem matrix_box {L' M' : Type} [Fintype L'] [Fintype M'] {c' : L' → G} {d' : M' → G}
    (f : prodObj X c ⟶ prodObj X d) (g : prodObj X c' ⟶ prodObj X d') (I : Index S.dim c)
    (I' : Index S.dim c') (J : Index S.dim d) (J' : Index S.dim d') :
    T.matrix (box f g) (joinIndex I I') (joinIndex J J') = T.matrix f I J * T.matrix g I' J' := by
  have hb : bend (S.familyCup (Sum.elim c c')) (box f g) =
      mulState (bend (S.familyCup c) f) (bend (S.familyCup c') g) ≫
        (relabel (Equiv.sumSumSumComm L M L' M') (exchange_colour c d c' d')).hom := by
    rw [bend, S.cupState_familyCup_sum, ← box_id c c', Category.assoc, ← box_exchange,
      ← Category.assoc, mulState_box]
    rfl
  simp only [matrix, Matrix.of_apply]
  rw [hb, T.tensor_relabel, T.tensor_mulState]
  refine congrArg₂ (· * ·) (congrArg _ (funext ?_)) (congrArg _ (funext ?_)) <;>
    rintro (l | l) <;> rfl

/-- Scalars act by their values. -/
theorem matrix_scalar [IsEmpty L] (s : 𝟙_ C ⟶ 𝟙_ C) (I J : Index S.dim c) :
    T.matrix ((emptyIso c).hom ≫ s ≫ (emptyIso c).inv) I J = S.value s := by
  have hb : bend (S.familyCup c) ((emptyIso c).hom ≫ s ≫ (emptyIso c).inv) =
      mulState (emptyState c) (s ≫ emptyState c) := by
    rw [bend, S.cupState_familyCup_empty, mulState_box, Category.comp_id, emptyState,
      Iso.inv_hom_id_assoc]
  rw [matrix, Matrix.of_apply, hb, T.tensor_mul, T.tensor_emptyState, one_mul, T.tensor_scalar]

end Seed.StateModel

end TensorReconstruction
