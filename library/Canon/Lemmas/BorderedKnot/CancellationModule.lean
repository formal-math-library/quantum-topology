/-
The module behind the cancellation of pairs of generators.
-/
import Canon.BorderedKnot.Bimodule
import Canon.Lemmas.BorderedKnot.OperationsBridge
import Canon.Lemmas.BorderedKnot.PerturbationSeries
import Canon.Lemmas.BorderedKnot.SliceAlgebraLaws
import Mathlib.LinearAlgebra.Pi

/-!
# The left module of a bimodule and the retraction along pairs

The operations of a type DA bimodule act on the vectors with one entry for each generator, the
entry ending at the state of the generator.  Pairs of generators joined by an arrow with
coefficient one retract these vectors onto those of the unpaired generators.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.DAOperations.vecOp_relation`: the vectors form a module.
* `BorderedKnot.DAOperations.IsCancellable.perturbation_nilpotent`: the perturbation is nilpotent.
-/

open Finsupp (single)

namespace BorderedKnot

open Coefficients SliceAlgebra

attribute [local instance] Classical.propDecidable

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ}

namespace SliceAlgebra

variable {m k : ℕ} {S : Finset ℕ}

/-- Scalars move out of a product from the left. -/
theorem smul_mul' (c : ZMod 2) (x y : SliceAlgebra m k S) : c • x * y = c • (x * y) := by
  simp only [mul_def, map_smul, LinearMap.smul_apply]

/-- Scalars move out of a product from the right. -/
theorem mul_smul' (c : ZMod 2) (x y : SliceAlgebra m k S) : x * c • y = c • (x * y) := by
  simp only [mul_def, map_smul]

/-- A linear extension into the algebra, read on the lists of the differential of the bar
construction. -/
theorem extend_barD (F : List (PureElement m₁ k₁ S₁) → SliceAlgebra m k S)
    (as : List (PureElement m₁ k₁ S₁)) :
    Coefficients.extend F (barD mulCoef diffCoef as) =
      (∑ j : Fin as.length, SliceAlgebra.extend (fun b => F (as.set (j : ℕ) b))
        (differential (basisElem as[(j : ℕ)]))) +
      ∑ j : Fin (as.length - 1),
        SliceAlgebra.extend (fun b => F (as.take (j : ℕ) ++ b :: as.drop ((j : ℕ) + 2)))
          (basisElem (as[(j : ℕ)]'(by omega)) * basisElem (as[(j : ℕ) + 1]'(by omega))) := by
  have hmul : ∀ a b : PureElement m₁ k₁ S₁,
      toFinsupp (basisElem a * basisElem b) = mulCoef a b := fun a b => by
    rw [mul_def, mulHom_basisElem]; rfl
  have hext : ∀ (f : PureElement m₁ k₁ S₁ → SliceAlgebra m k S) (a : SliceAlgebra m₁ k₁ S₁),
      toFinsupp (SliceAlgebra.extend f a) = spread (fun b => toFinsupp (f b)) (toFinsupp a) :=
    fun f a => by
    induction a using SliceAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single p r => simp [map_smul, spread, Finsupp.linearCombination_single]
  have hl : toFinsupp (Coefficients.extend F (barD mulCoef diffCoef as)) =
      spread (fun l => toFinsupp (F l)) (barD mulCoef diffCoef as) := by
    induction barD mulCoef diffCoef as using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp [hv, hw]
    | single l c => simp [Coefficients.extend, spread, Finsupp.linearCombination_single]
  refine toFinsupp.injective ?_
  rw [hl, barD, map_add, spread_dList_eq_sum, spread_pList_eq_sum, map_add, map_sum, map_sum]
  simp only [hext, hmul]
  rfl

end SliceAlgebra

namespace DAOperations

variable (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁)

/-- The idempotent at the outgoing state of a generator. -/
noncomputable def leftIdem (g : X.Gen) : SliceAlgebra m₂ k₂ S₂ :=
  basisElem (PureElement.idem (X.left g))

/-- The vectors whose entry at each generator ends at its state. -/
noncomputable def endingVectors : Submodule (ZMod 2) (X.Gen → SliceAlgebra m₂ k₂ S₂) where
  carrier := {v | ∀ g, v g * X.leftIdem g = v g}
  add_mem' {v w} hv hw g := by rw [Pi.add_apply, add_mul, hv g, hw g]
  zero_mem' g := by rw [Pi.zero_apply, zero_mul]
  smul_mem' c v hv g := by rw [Pi.smul_apply, smul_mul', hv g]

variable {X}

/-- Terms of an operation start and end at the states of its generators. -/
theorem IsDABimodule.idem_mul_op (hX : X.IsDABimodule) (x : X.Gen)
    (as : List (PureElement m₁ k₁ S₁)) (y : X.Gen) :
    X.leftIdem x * X.op x as y = X.op x as y ∧ X.op x as y * X.leftIdem y = X.op x as y :=
  ⟨idem_mul_of_left fun b hb => (hX.outgoing x as y b hb).1,
    mul_idem_of_right fun b hb => (hX.outgoing x as y b hb).2⟩

/-- An idempotent is idempotent. -/
theorem leftIdem_mul_self (g : X.Gen) : X.leftIdem g * X.leftIdem g = X.leftIdem g := by
  refine idem_mul_of_left fun p hp => ?_
  by_contra hne
  refine hp (Finsupp.single_eq_of_ne ?_)
  rintro rfl
  exact hne rfl

/-- The differential keeps the end of an element. -/
theorem differential_mul_leftIdem {g : X.Gen} {a : SliceAlgebra m₂ k₂ S₂}
    (h : a * X.leftIdem g = a) : differential a * X.leftIdem g = differential a := by
  conv_rhs => rw [← h, differential_mul, leftIdem, differential_idem, mul_zero, add_zero]
  rfl

/-- An operation of the bimodule on vectors, the differential included. -/
noncomputable def vecOp (hX : X.IsDABimodule) (as : List (PureElement m₁ k₁ S₁)) :
    X.endingVectors →ₗ[ZMod 2] X.endingVectors where
  toFun v := ⟨fun y => ∑ x, v.1 x * X.op x as y + if as = [] then differential (v.1 y) else 0,
    fun y => by
      rw [add_mul, Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl fun x _ => by rw [mul_assoc, (hX.idem_mul_op x as y).2]
      · split_ifs
        · exact differential_mul_leftIdem (v.2 y)
        · exact zero_mul _⟩
  map_add' v w := Subtype.ext (funext fun y => by
    simp only [Submodule.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, map_add]
    split_ifs <;> abel)
  map_smul' c v := Subtype.ext (funext fun y => by
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_mul', map_smul, RingHom.id_apply,
      ← Finset.smul_sum, smul_add]
    split_ifs <;> simp)

/-- The value of an operation on vectors. -/
theorem vecOp_apply (hX : X.IsDABimodule) (as : List (PureElement m₁ k₁ S₁))
    (v : X.endingVectors) (y : X.Gen) :
    (vecOp hX as v).1 y =
      ∑ x, v.1 x * X.op x as y + if as = [] then differential (v.1 y) else 0 := rfl

/-- The vectors form a module. -/
theorem vecOp_relation (hX : X.IsDABimodule) (as : List (PureElement m₁ k₁ S₁)) :
    splitSum (fun u v => vecOp hX v ∘ₗ vecOp hX u) as +
      Coefficients.extend (vecOp hX) (barD mulCoef diffCoef as) = 0 := by
  refine LinearMap.ext fun v => Subtype.ext (funext fun y => ?_)
  let ev : (X.endingVectors →ₗ[ZMod 2] X.endingVectors) →+ SliceAlgebra m₂ k₂ S₂ :=
    AddMonoidHom.mk' (fun L => (L v).1 y) fun _ _ => rfl
  show ev (splitSum (fun u v => vecOp hX v ∘ₗ vecOp hX u) as) +
    ev (Coefficients.extend (vecOp hX) (barD mulCoef diffCoef as)) = 0
  rw [map_splitSum]
  have hext : ∀ c : List (PureElement m₁ k₁ S₁) →₀ ZMod 2,
      ev (Coefficients.extend (vecOp hX) c) =
        Coefficients.extend (fun l => ev (vecOp hX l)) c := fun c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c c' hc hc' => simp [map_add, hc, hc']
    | single l r =>
      simp only [Coefficients.extend, Finsupp.linearCombination_single]
      rfl
  have hin : ev (Coefficients.extend (vecOp hX) (barD mulCoef diffCoef as)) = ∑ x, v.1 x *
      ((∑ j : Fin as.length, SliceAlgebra.extend (fun b => X.op x (as.set (j : ℕ) b) y)
        (differential (basisElem as[(j : ℕ)]))) +
      ∑ j : Fin (as.length - 1),
        SliceAlgebra.extend (fun b => X.op x (as.take (j : ℕ) ++ b :: as.drop ((j : ℕ) + 2)) y)
          (basisElem (as[(j : ℕ)]'(by omega)) * basisElem (as[(j : ℕ) + 1]'(by omega)))) := by
    rw [hext, extend_barD_congr mulCoef diffCoef _ (fun l => ∑ x, v.1 x * X.op x l y)
      (fun a r => (vecOp_apply hX _ v y).trans (by simp)) as]
    rw [Finset.sum_congr rfl fun x _ =>
      congrArg (v.1 x * ·) (extend_barD (fun l => X.op x l y) as).symm]
    induction barD mulCoef diffCoef as using Finsupp.induction_linear with
    | zero => simp
    | add c c' hc hc' => simp [map_add, hc, hc', mul_add, Finset.sum_add_distrib]
    | single l r =>
      simp [Coefficients.extend, Finsupp.linearCombination_single, Finset.smul_sum, mul_smul']
  have hcut : ∀ u w, ev (vecOp hX w ∘ₗ vecOp hX u) =
      ∑ x, v.1 x * ∑ z, X.op x u z * X.op z w y +
      ((if u = [] then ∑ z, differential (v.1 z) * X.op z w y else 0) +
      ((if w = [] then ∑ x, (differential (v.1 x) * X.op x u y +
          v.1 x * differential (X.op x u y)) else 0))) := fun u w => by
    show (vecOp hX w (vecOp hX u v)).1 y = _
    simp only [vecOp_apply, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun x _ => (Finset.sum_congr rfl fun z _ =>
      (mul_assoc _ _ _)).trans (Finset.mul_sum _ _ _).symm, add_assoc]
    congr 1
    congr 1
    · split_ifs <;> simp
    · split_ifs
      · simp [map_sum, differential_mul, Finset.sum_add_distrib, differential_differential]
      · simp [map_sum, differential_mul, Finset.sum_add_distrib]
      · rfl
  rw [splitSum_congr as hcut, splitSum_add, splitSum_add,
    splitSum_of_fst (fun u w => if u = [] then ∑ z, differential (v.1 z) * X.op z w y else 0) as
      (fun a u w => if_neg (List.cons_ne_nil a u)),
    splitSum_of_snd (fun u w => if w = [] then ∑ x, (differential (v.1 x) * X.op x u y +
      v.1 x * differential (X.op x u y)) else 0) as (fun u a w => if_neg (List.cons_ne_nil a w)),
    if_pos rfl, if_pos rfl, splitSum_sum, hin, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [show splitSum (fun u w => v.1 x * ∑ z, X.op x u z * X.op z w y) as =
    v.1 x * splitSum (fun u w => ∑ z, X.op x u z * X.op z w y) as from
      (map_splitSum (AddMonoidHom.mulLeft (v.1 x)) _ as).symm]
  have hrel := congrArg (v.1 x * ·) (hX.structure_eq x as y)
  simp only [relation, mul_zero, mul_add] at hrel
  rw [splitSum_eq_sum, mul_add]
  have key : ∀ a b c d e : SliceAlgebra m₂ k₂ S₂,
      b + c + d + e = 0 → e + (a + (a + b)) + (c + d) = 0 := fun a b c d e h => by
    rw [show e + (a + (a + b)) + (c + d) = a + a + (b + c + d + e) by abel, h, add_zero]
    exact ZModModule.add_self a
  exact key _ _ _ _ _ hrel

/-! ### The retraction along pairs -/

variable (X) (Pair : X.Gen → X.Gen → Prop)

/-- The generators are paired disjointly by arrows with coefficient one, and arrows without input
between paired generators lower a rank. -/
structure IsCancellable : Prop where
  target_unique : ∀ {s t t'}, Pair s t → Pair s t' → t = t'
  source_unique : ∀ {s s' t}, Pair s t → Pair s' t → s = s'
  disjoint : ∀ {s t u}, Pair s t → ¬ Pair t u
  arrow : ∀ {s t}, Pair s t → coeff (X.op s [] t) (PureElement.idem (X.left s)) ≠ 0
  ranked : ∃ ρ : X.Gen → ℕ, ∀ {s t s' t'}, Pair s t → Pair s' t' →
    X.reduced Pair s [] t' ≠ 0 → ρ s' < ρ s

variable {X Pair}

/-- The two generators of a pair have the same states. -/
theorem IsCancellable.left_eq (hP : X.IsCancellable Pair) (hX : X.IsDABimodule) {s t : X.Gen}
    (h : Pair s t) : X.left t = X.left s :=
  ((hX.outgoing s [] t _ (hP.arrow h)).2).symm

/-- The two generators of a pair have the same incoming states. -/
theorem IsCancellable.right_eq (hP : X.IsCancellable Pair) (hX : X.IsDABimodule) {s t : X.Gen}
    (h : Pair s t) : X.right t = X.right s :=
  (hX.incoming s [] t fun e => hP.arrow h (by rw [e]; rfl)).symm

/-- The arrows of the pairs, on vectors. -/
noncomputable def pairOp (hX : X.IsDABimodule) (hP : X.IsCancellable Pair) :
    X.endingVectors →ₗ[ZMod 2] X.endingVectors where
  toFun v := ⟨fun y => ∑ x, if Pair x y then v.1 x else 0, fun y => by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with h
    · have := v.2 x
      rwa [leftIdem, ← hP.left_eq hX h] at this
    · exact zero_mul _⟩
  map_add' v w := Subtype.ext (funext fun y => by
    simp only [Submodule.coe_add, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp)
  map_smul' c v := Subtype.ext (funext fun y => by
    simp only [Submodule.coe_smul, Pi.smul_apply, Finset.smul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp)

/-- The way back along the arrows of the pairs. -/
noncomputable def pairBack (hX : X.IsDABimodule) (hP : X.IsCancellable Pair) :
    X.endingVectors →ₗ[ZMod 2] X.endingVectors where
  toFun v := ⟨fun x => ∑ y, if Pair x y then v.1 y else 0, fun x => by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with h
    · have := v.2 y
      rwa [leftIdem, hP.left_eq hX h] at this
    · exact zero_mul _⟩
  map_add' v w := Subtype.ext (funext fun x => by
    simp only [Submodule.coe_add, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp)
  map_smul' c v := Subtype.ext (funext fun x => by
    simp only [Submodule.coe_smul, Pi.smul_apply, Finset.smul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp)

variable (X Pair) in
/-- The vectors of the unpaired generators. -/
noncomputable def unpairedVectors :
    Submodule (ZMod 2) ({g : X.Gen // IsUnpaired Pair g} → SliceAlgebra m₂ k₂ S₂) where
  carrier := {v | ∀ g, v g * X.leftIdem g.1 = v g}
  add_mem' {v w} hv hw g := by rw [Pi.add_apply, add_mul, hv g, hw g]
  zero_mem' g := by rw [Pi.zero_apply, zero_mul]
  smul_mem' c v hv g := by rw [Pi.smul_apply, smul_mul', hv g]

variable (X Pair) in
/-- The entries at the unpaired generators. -/
noncomputable def restrictUnpaired : X.endingVectors →ₗ[ZMod 2] X.unpairedVectors Pair where
  toFun v := ⟨fun g => v.1 g.1, fun g => v.2 g.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (X Pair) in
/-- Vectors of unpaired generators as vectors. -/
noncomputable def extendUnpaired : X.unpairedVectors Pair →ₗ[ZMod 2] X.endingVectors where
  toFun w := ⟨fun y => if h : IsUnpaired Pair y then w.1 ⟨y, h⟩ else 0, fun y => by
    beta_reduce
    split_ifs with h
    · exact w.2 ⟨y, h⟩
    · exact zero_mul _⟩
  map_add' v w := Subtype.ext (funext fun y => by
    simp only [Submodule.coe_add, Pi.add_apply]; split_ifs <;> simp)
  map_smul' c v := Subtype.ext (funext fun y => by
    simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp)

/-- The pairs retract the vectors onto those of the unpaired generators. -/
theorem IsCancellable.retraction (hP : X.IsCancellable Pair) (hX : X.IsDABimodule) :
    pairOp hX hP ∘ₗ pairOp hX hP = 0 ∧
      pairOp hX hP ∘ₗ pairBack hX hP + pairBack hX hP ∘ₗ pairOp hX hP + LinearMap.id =
        extendUnpaired X Pair ∘ₗ restrictUnpaired X Pair ∧
      pairOp hX hP ∘ₗ extendUnpaired X Pair = 0 ∧ restrictUnpaired X Pair ∘ₗ pairOp hX hP = 0 ∧
      restrictUnpaired X Pair ∘ₗ extendUnpaired X Pair = LinearMap.id := by
  refine ⟨LinearMap.ext fun v => Subtype.ext (funext fun y => ?_),
    LinearMap.ext fun v => Subtype.ext (funext fun y => ?_),
    LinearMap.ext fun v => Subtype.ext (funext fun y => ?_),
    LinearMap.ext fun v => Subtype.ext (funext fun y => ?_),
    LinearMap.ext fun v => Subtype.ext (funext fun y => dif_pos y.2)⟩
  · show (∑ x, if Pair x y then ∑ z, if Pair z x then v.1 z else 0 else 0) = 0
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs with h
    · exact Finset.sum_eq_zero fun z _ => if_neg fun hz => hP.disjoint hz h
    · rfl
  · show ((∑ x, if Pair x y then ∑ z, if Pair x z then v.1 z else 0 else 0) +
      (∑ z, if Pair y z then ∑ x, if Pair x z then v.1 x else 0 else 0)) + v.1 y =
      if h : IsUnpaired Pair y then v.1 y else 0
    by_cases ht : ∃ s, Pair s y
    · obtain ⟨s, hs⟩ := ht
      rw [dif_neg fun hu => (hu s).2 hs, Finset.sum_eq_single s
        (fun x _ hx => if_neg fun h => hx (hP.source_unique h hs)) (by simp), if_pos hs,
        Finset.sum_eq_single y (fun z _ hz => if_neg fun h => hz (hP.target_unique h hs))
          (by simp), if_pos hs,
        Finset.sum_eq_zero (s := Finset.univ) fun z _ => if_neg (hP.disjoint hs), add_zero]
      exact ZModModule.add_self _
    · rw [Finset.sum_eq_zero fun x _ => if_neg fun h => ht ⟨x, h⟩, zero_add]
      by_cases hs : ∃ t, Pair y t
      · obtain ⟨t, ht'⟩ := hs
        rw [dif_neg fun hu => (hu t).1 ht', Finset.sum_eq_single t
          (fun z _ hz => if_neg fun h => hz (hP.target_unique h ht')) (by simp), if_pos ht',
          Finset.sum_eq_single y (fun x _ hx => if_neg fun h => hx (hP.source_unique h ht'))
            (by simp), if_pos ht']
        exact ZModModule.add_self _
      · rw [dif_pos (show IsUnpaired Pair y from fun z => ⟨fun h => hs ⟨z, h⟩, fun h => ht ⟨z, h⟩⟩),
          Finset.sum_eq_zero fun z _ => if_neg fun h => hs ⟨z, h⟩, zero_add]
  · show (∑ x, if Pair x y then (if h : IsUnpaired Pair x then v.1 ⟨x, h⟩ else 0) else 0) = 0
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs with h hu
    · exact absurd h (hu y).1
    · rfl
    · rfl
  · show (∑ x, if Pair x y.1 then v.1 x else 0) = 0
    exact Finset.sum_eq_zero fun x _ => if_neg (y.2 x).2

/-- The perturbation of the arrows of the pairs on a vector. -/
theorem perturbation_apply (hX : X.IsDABimodule) (hP : X.IsCancellable Pair)
    (v : X.endingVectors) (y : X.Gen) :
    ((vecOp hX [] + pairOp hX hP) v).1 y =
      ∑ x, v.1 x * X.reduced Pair x [] y + differential (v.1 y) := by
  show (∑ x, v.1 x * X.op x [] y + if ([] : List (PureElement m₁ k₁ S₁)) = [] then _ else 0) +
    (∑ x, if Pair x y then v.1 x else 0) = _
  rw [if_pos rfl, add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [reduced, mul_add, true_and]
  split_ifs with h
  · exact congrArg _ (v.2 x).symm
  · rw [mul_zero]

/-- The perturbation composed with the way back is nilpotent. -/
theorem IsCancellable.perturbation_nilpotent (hP : X.IsCancellable Pair) (hX : X.IsDABimodule) :
    ∃ n, (((vecOp hX [] + pairOp hX hP) ∘ₗ pairBack hX hP :
      X.endingVectors →ₗ[ZMod 2] X.endingVectors) : Module.End (ZMod 2) X.endingVectors) ^ n =
        0 := by
  obtain ⟨ρ, hρ⟩ := hP.ranked
  set f : Module.End (ZMod 2) X.endingVectors :=
    (vecOp hX [] + pairOp hX hP) ∘ₗ pairBack hX hP with hf
  set R := Finset.univ.sup ρ with hR
  have key : ∀ i v x, (pairBack hX hP ((f ^ i) v)).1 x ≠ 0 →
      (∃ t, Pair x t) ∧ ρ x + i ≤ R := by
    intro i
    induction i with
    | zero =>
      intro v x hx
      obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      exact ⟨⟨t, by_contra fun h => ht (if_neg h)⟩,
        by simpa using Finset.le_sup (f := ρ) (Finset.mem_univ x)⟩
    | succ i ih =>
      intro v x hx
      obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      have hxt : Pair x t := by_contra fun h => ht (if_neg h)
      rw [if_pos hxt, pow_succ'] at ht
      refine ⟨⟨t, hxt⟩, ?_⟩
      change ((vecOp hX [] + pairOp hX hP) (pairBack hX hP ((f ^ i) v))).1 t ≠ 0 at ht
      rw [perturbation_apply] at ht
      have h0 : (pairBack hX hP ((f ^ i) v)).1 t = 0 := by
        by_contra h
        obtain ⟨⟨u, hu⟩, -⟩ := ih v t h
        exact hP.disjoint hxt hu
      rw [h0, map_zero, add_zero] at ht
      obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
      obtain ⟨⟨u, hu⟩, hle⟩ := ih v s fun h => hs (by rw [h, zero_mul])
      have := hρ hu hxt fun h => hs (by rw [h, mul_zero])
      omega
  refine ⟨R + 2, LinearMap.ext fun v => ?_⟩
  rw [pow_succ']
  show (vecOp hX [] + pairOp hX hP) (pairBack hX hP ((f ^ (R + 1)) v)) = 0
  rw [show pairBack hX hP ((f ^ (R + 1)) v) = 0 from Subtype.ext (funext fun x => by_contra
    fun h => by have := (key _ v x h).2; omega), map_zero]

end DAOperations

end BorderedKnot
