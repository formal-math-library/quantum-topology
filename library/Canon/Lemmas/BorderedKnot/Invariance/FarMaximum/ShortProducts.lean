/-
Products of two bimodules with short operations.
-/
import Canon.Lemmas.BorderedKnot.CrossingNegative
import Canon.Lemmas.BorderedKnot.Invariance.Associativity
import Canon.Lemmas.BorderedKnot.Invariance.Minimum.Step
import Canon.Lemmas.BorderedKnot.Invariance.RowPairs
import Canon.Lemmas.BorderedKnot.Invariance.ShortBox
import Canon.Lemmas.BorderedKnot.Invariance.Windows

/-!
# Products of two short bimodules

When two pairs of bimodules with at most two inputs have the same box product up to the names of
the generators, they act equivalently below every type D structure.  Turning round commutes with
such box products.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.DAOperations.box_turnedRound`: turning round a product.
* `BorderedKnot.DAOperations.equivalentAlong_of_relabelled`: equal products act equivalently.
-/

namespace BorderedKnot

open SliceAlgebra

attribute [local instance] Classical.propDecidable

namespace SliceAlgebra

variable {m k : ℕ} {S T : Finset ℕ}

/-- The linear extension of zero is zero. -/
@[simp]
theorem extend_zero_fun {m' k' : ℕ} {S' : Finset ℕ} (a : SliceAlgebra m k S) :
    extend (fun _ => (0 : SliceAlgebra m' k' S')) a = 0 :=
  LinearMap.congr_fun (g := 0) (ext_basisElem fun b => by simp) a

/-- A linear extension on two elements may be taken in either order. -/
theorem extend_comm {m' k' n l : ℕ} {S' T' : Finset ℕ}
    (f : PureElement m k S → PureElement m' k' S' → SliceAlgebra n l T') (a : SliceAlgebra m k S)
    (b : SliceAlgebra m' k' S') :
    extend (fun p => extend (f p) b) a = extend (fun q => extend (fun p => f p q) a) b := by
  induction a using SliceAlgebra.induction_linear with
  | zero => exact ((map_zero _).trans (LinearMap.congr_fun (f := 0)
      (ext_basisElem fun q => by simp) b))
  | add a a' ha ha' =>
    rw [map_add, ha, ha', ← LinearMap.add_apply]
    refine LinearMap.congr_fun (ext_basisElem fun q => ?_) b
    simp
  | single p r =>
    rw [map_smul, extend_basisElem, ← LinearMap.smul_apply]
    refine LinearMap.congr_fun (ext_basisElem fun q => ?_) b
    simp

end SliceAlgebra

namespace DAOperations

variable {m₃ k₃ m₂ k₂ m₂' k₂' m₁ k₁ : ℕ} {S₃ S₃' S₂ S₂' S₁ : Finset ℕ}

/-- Renamings compose. -/
theorem IsRelabelledTo.trans {P Q R : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} (h : P.IsRelabelledTo Q)
    (h' : Q.IsRelabelledTo R) : P.IsRelabelledTo R := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨e.trans e', fun g => (he'.left _).trans (he.left g),
    fun g => (he'.right _).trans (he.right g), fun g => (he'.maslov _).trans (he.maslov g),
    fun g => (he'.alexander _).trans (he.alexander g),
    fun g as h => (he'.op _ as _).trans (he.op g as h)⟩

/-- Renamings go both ways. -/
theorem IsRelabelledTo.symm {P Q : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} (h : P.IsRelabelledTo Q) :
    Q.IsRelabelledTo P := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun g => ?_, fun g => ?_, fun g => ?_, fun g => ?_, fun g as h => ?_⟩
  · rw [← he.left, e.apply_symm_apply]
  · rw [← he.right, e.apply_symm_apply]
  · rw [← he.maslov, e.apply_symm_apply]
  · rw [← he.alexander, e.apply_symm_apply]
  · rw [← he.op, e.apply_symm_apply, e.apply_symm_apply]

/-- A renaming turned round. -/
theorem IsRelabelledTo.turnedRound {X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}
    {Y : DAOperations m₂ k₂ S₂' m₁ k₁ S₁} {h : S₂ = S₂'}
    (he : (X.retarget h).IsRelabelledTo Y) :
    (X.turnedRound.retarget h).IsRelabelledTo Y.turnedRound := by
  subst h
  obtain ⟨e, he⟩ := he
  refine ⟨e, he.left, he.right, fun g => congrArg Neg.neg (he.maslov g),
    fun g => congrArg Neg.neg (he.alexander g), fun g as g' => ?_⟩
  exact congrArg opposite (he.op _ _ _)

/-- Renamings between products with the upward points named alike. -/
theorem IsRelabelledTo.trans_retarget {X X' : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}
    {Y Y' : DAOperations m₂ k₂ S₂' m₁ k₁ S₁} {h : S₂ = S₂'} (h₁ : X'.IsRelabelledTo X)
    (he : (X.retarget h).IsRelabelledTo Y) (h₂ : Y.IsRelabelledTo Y') :
    (X'.retarget h).IsRelabelledTo Y' := by
  subst h
  exact (h₁.trans he).trans h₂

variable {X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂} {Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}

/-- A product of bimodules with at most two inputs has at most four. -/
theorem box_op_eq_zero_of_length (hX : ∀ g as g', 2 < as.length → X.op g as g' = 0)
    (hY : ∀ g as g', 2 < as.length → Y.op g as g' = 0) (p : (X.box Y).Gen)
    (as : List (PureElement m₁ k₁ S₁)) (q : (X.box Y).Gen) (h : 4 < as.length) :
    (X.box Y).op p as q = 0 := by
  rw [box_op_of_length_two hX, if_neg fun e => by simp [e.1] at h, hY _ _ _ (by omega), map_zero,
    Coefficients.splitSum_eq_sum, Finset.sum_eq_zero fun j hj => ?_]
  · simp
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases hu : 2 < (as.take j).length
  · simp [hY _ _ _ hu]
  · have hv : 2 < (as.drop j).length := by
      simp only [List.length_take, List.length_drop, Finset.mem_range] at *
      omega
    simp [hY _ _ _ hv]

/-- A product with an outer bimodule with at most two inputs keeps renamings inside. -/
theorem IsRelabelledTo.box_inner_short {Y' : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}
    (h : Y.IsRelabelledTo Y') (hX : ∀ g as g', 2 < as.length → X.op g as g' = 0) :
    (X.box Y).IsRelabelledTo (X.box Y') := by
  obtain ⟨e, he⟩ := h
  refine ⟨{
    toFun := fun p => ⟨(p.1.1, e p.1.2), p.2.trans (he.left _).symm⟩
    invFun := fun p => ⟨(p.1.1, e.symm p.1.2), by
      have := he.left (e.symm p.1.2)
      rw [e.apply_symm_apply] at this
      exact p.2.trans this⟩
    left_inv := fun p => Subtype.ext (Prod.ext rfl (e.symm_apply_apply _))
    right_inv := fun p => Subtype.ext (Prod.ext rfl (e.apply_symm_apply _)) },
    ⟨fun _ => rfl, fun p => he.right _, fun p => congrArg (X.maslov p.1.1 + ·) (he.maslov _),
      fun p => congrArg (X.alexander p.1.1 + ·) (he.alexander _), fun p as q => ?_⟩⟩
  refine (box_op_of_length_two hX _ _ as).trans
    (Eq.trans ?_ (box_op_of_length_two hX p q as).symm)
  refine congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (if_congr (and_congr_right fun _ => ?_) rfl rfl) ?_) ?_
  · exact e.injective.eq_iff
  · exact congrArg (extend _) (he.op _ as _)
  · refine Coefficients.splitSum_congr as fun u v => (Fintype.sum_equiv e _ _ fun z => ?_).symm
    exact (congrArg₂ (fun a b => extend (fun c => extend (fun c' => X.op p.1.1 [c, c'] q.1.1) a) b)
      (he.op z v q.1.2) (he.op p.1.2 u z)).symm

/-- The part of a product in which the inner bimodule acts twice, turned round. -/
theorem opposite_two_steps (g g' : X.Gen) (u v : List (PureElement m₁ k₁ S₁)) (h z h' : Y.Gen) :
    opposite (extend (fun b => extend (fun b' => X.op g [b, b'] g') (Y.op z v h')) (Y.op h u z)) =
      extend (fun b => extend (fun b' => opposite (X.op g [b'.opposite, b.opposite] g'))
        (opposite (Y.op h u z))) (opposite (Y.op z v h')) := by
  rw [extend_comm]
  have e : ∀ b : PureElement m₂ k₂ S₂,
      extend (fun b' => opposite (X.op g [b'.opposite, b.opposite] g')) (opposite (Y.op h u z)) =
        opposite (extend (fun b' => X.op g [b', b.opposite] g') (Y.op h u z)) := fun b => by
    rw [extend_opposite fun b' => X.op g [b', b.opposite] g', opposite_opposite]
  simp only [e]
  rw [extend_opposite fun b => extend (fun b' => X.op g [b', b] g') (Y.op h u z), opposite_opposite]

/-- Turning round commutes with a product whose outer bimodule has at most two inputs. -/
theorem box_turnedRound (hX : ∀ g as g', 2 < as.length → X.op g as g' = 0) :
    (X.turnedRound.box Y.turnedRound).IsRelabelledTo (X.box Y).turnedRound := by
  have hX' : ∀ g as g', 2 < as.length → X.turnedRound.op g as g' = 0 := fun g as g' h =>
    (congrArg opposite (hX _ _ _ (by simpa using h))).trans (map_zero _)
  refine ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, fun g => neg_add (X.maslov _) (Y.maslov _),
    fun g => neg_add (X.alexander _) (Y.alexander _), fun q as p => ?_⟩
  have e := box_op_of_length_two (Y := Y) hX p q (as.reverse.map PureElement.opposite)
  rw [box_op_of_length_two hX']
  show opposite ((X.box Y).op p (as.reverse.map PureElement.opposite) q) = _
  refine (congrArg opposite e).trans ?_
  clear e
  obtain ⟨⟨g', h'⟩, hq⟩ := q
  obtain ⟨⟨g, h⟩, hp⟩ := p
  dsimp only
  rw [map_add, map_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · by_cases hc : as = [] ∧ h' = h
    · rw [if_pos ⟨by simp [hc.1], hc.2.symm⟩, if_pos hc]
      rfl
    · rw [if_neg fun e => hc ⟨by simpa using e.1, e.2.symm⟩, if_neg hc, map_zero]
  · show _ = extend (fun b => opposite (X.op g [b.opposite] g'))
      (opposite (Y.op h (as.reverse.map PureElement.opposite) h'))
    rw [extend_opposite fun b => X.op g [b] g', opposite_opposite]
  · refine (Coefficients.map_splitSum (opposite (m := m₃) (k := k₃) (S := S₃)).toAddMonoidHom
      _ _).trans ?_
    rw [Coefficients.splitSum_eq_sum, Coefficients.splitSum_eq_sum, List.length_map,
      List.length_reverse, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [LinearMap.toAddMonoidHom_coe, map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have eu : (as.reverse.map PureElement.opposite).take (as.length + 1 - 1 - j) =
        (as.drop j).reverse.map PureElement.opposite := by
      rw [← List.map_take, List.take_reverse,
        show as.length - (as.length + 1 - 1 - j) = j by omega]
    have ev : (as.reverse.map PureElement.opposite).drop (as.length + 1 - 1 - j) =
        (as.take j).reverse.map PureElement.opposite := by
      rw [← List.map_drop, List.drop_reverse,
        show as.length - (as.length + 1 - 1 - j) = j by omega]
    rw [eu, ev]
    refine (opposite_two_steps (X := X) (Y := Y) g g'
      ((as.drop j).reverse.map PureElement.opposite) ((as.take j).reverse.map PureElement.opposite)
      h z h').trans ?_
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.map_cons, List.map_nil]

/-- Two pairs of bimodules with at most two inputs and the same product act equivalently below a
type D structure. -/
theorem equivalentAlong_of_relabelled {X' : DAOperations m₃ k₃ S₃' m₂' k₂' S₂'}
    {Y' : DAOperations m₂' k₂' S₂' m₁ k₁ S₁} {A : DAOperations m₁ k₁ S₁ 0 0 ∅} (h : S₃ = S₃')
    (he : ((X.box Y).retarget h).IsRelabelledTo (X'.box Y'))
    (hX : ∀ g as g', 2 < as.length → X.op g as g' = 0)
    (hY : ∀ g as g', 2 < as.length → Y.op g as g' = 0)
    (hX' : ∀ g as g', 2 < as.length → X'.op g as g' = 0)
    (hY' : ∀ g as g', 2 < as.length → Y'.op g as g' = 0)
    (hXm : X.IsDABimodule) (hYm : Y.IsDABimodule) (hXm' : X'.IsDABimodule)
    (hYm' : Y'.IsDABimodule) (hA : A.IsDABimodule) (g : ℕ → ℕ)
    (cX : (X.box (Y.box A)).Gen → List Corner) (cY : (X'.box (Y'.box A)).Gen → List Corner)
    (d d' : Prop) {lX : ∀ a b, (cX a).length = (cX b).length}
    {tX : IsIteratedProduct (X.box (Y.box A)) cX d} {lY : ∀ a b, (cY a).length = (cY b).length}
    {tY : IsIteratedProduct (X'.box (Y'.box A)) cY d'} :
    PartialProduct.EquivalentAlong g ⟨m₃, k₃, S₃, X.box (Y.box A), cX, d, lX, tX⟩
      ⟨m₃, k₃, S₃', X'.box (Y'.box A), cY, d', lY, tY⟩ := by
  subst h
  have e₁ := box_assoc_of_length 2 hX hXm hYm hA (settled_of_length 2 hY)
    (settled_of_length 4 (box_op_eq_zero_of_length hX hY))
  have e₂ := box_assoc_of_length 2 hX' hXm' hYm' hA (settled_of_length 2 hY')
    (settled_of_length 4 (box_op_eq_zero_of_length hX' hY'))
  exact .mk _ _ _ _ _ _ (Relation.EqvGen.rel _ _
    (Or.inr ((e₁.symm.trans (he.box_outer A)).trans e₂)))

end DAOperations

end BorderedKnot
