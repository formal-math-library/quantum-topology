/-
The laws of a negative crossing from those of the positive one.
-/
import Canon.Lemmas.BorderedKnot.Cancellation
import Canon.Lemmas.BorderedKnot.CrossingGradings
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The laws of a negative crossing

Turning every pure element round is an anti-automorphism of the algebra of a slice that commutes
with the differential.  Hence a bimodule with the operations turned round and both gradings of
the opposite sign satisfies the laws of the original one; the negative crossing is of this kind.

This file contains lemmas and an auxiliary definition for them only.

## Main results

* `BorderedKnot.DAOperations.turnedRound_isDABimodule`: the laws of the bimodule turned round.
* `BorderedKnot.negativeCrossing_balance`: the balance on the two arcs of a negative crossing.
* `BorderedKnot.negativeCrossing_isDABimodule_of_structure_eq`, `negativeCrossing_isGradedBy`.
-/

namespace BorderedKnot

open SliceAlgebra

variable {m k : ℕ} {S : Finset ℕ}

/-- Turning round twice gives back a pure element. -/
theorem PureElement.opposite_opposite (p : PureElement m k S) : p.opposite.opposite = p :=
  rfl

/-- An idempotent turned round is itself. -/
theorem PureElement.opposite_idem (x : IdemState m k) :
    (PureElement.idem (S := S) x).opposite = PureElement.idem x :=
  rfl

/-- The data of a pure element with the two states exchanged give the element turned round. -/
theorem PureElement.ofData_opposite (x y : IdemState m k) (W : ℕ → ℕ) (J : Finset ℕ) :
    PureElement.ofData (S := S) y x W J =
      (PureElement.ofData (S := S) x y W J).map PureElement.opposite := by
  have key : ∀ {u v : Finset ℕ}, PureElement.IsAllowed m S u v W J →
      PureElement.IsAllowed m S v u W J := fun h => by
    refine ⟨fun t => by rw [abs_sub_comm]; exact h.1 t, fun t => ?_, h.2.2.1, h.2.2.2.1,
      fun v => h.2.2.2.2 v.symm⟩
    have e := h.2.1 t
    rw [Int.even_iff] at e ⊢
    omega
  unfold PureElement.ofData
  by_cases h : PureElement.IsAllowed m S x.1 y.1 W J
  · rw [dif_pos h, dif_pos (key h)]
    rfl
  · rw [dif_neg h, dif_neg (mt key h)]
    rfl

/-- The product of two turned pure elements is the product in the other order, turned round. -/
theorem PureElement.mul_opposite (p q : PureElement m k S) :
    PureElement.mul p.opposite q.opposite = (PureElement.mul q p).map PureElement.opposite := by
  have hc : (p.left = q.right ∧ Disjoint p.gens q.gens) ↔
      (q.right = p.left ∧ Disjoint q.gens p.gens) := by
    rw [eq_comm, disjoint_comm]
  unfold PureElement.mul
  by_cases h : q.right = p.left ∧ Disjoint q.gens p.gens
  · rw [if_pos (show p.opposite.right = q.opposite.left ∧
      Disjoint p.opposite.gens q.opposite.gens from hc.2 h), if_pos h]
    change PureElement.ofData p.right q.left (fun t => p.weight t + q.weight t)
      (p.gens ∪ q.gens) = _
    rw [Finset.union_comm p.gens,
      show (fun t => p.weight t + q.weight t) = fun t => q.weight t + p.weight t from
        funext fun t => add_comm _ _]
    exact ofData_opposite _ _ _ _
  · rw [if_neg (show ¬ (p.opposite.right = q.opposite.left ∧
      Disjoint p.opposite.gens q.opposite.gens) from mt hc.1 h), if_neg h]
    rfl

/-- The derivative of a turned pure element is the derivative, turned round. -/
theorem PureElement.deriv_opposite (j : ℕ) (p : PureElement m k S) :
    PureElement.deriv j p.opposite = (PureElement.deriv j p).map PureElement.opposite := by
  unfold PureElement.deriv
  by_cases h : j ∈ p.gens
  · rw [if_pos (show j ∈ p.opposite.gens from h), if_pos h]
    exact ofData_opposite _ _ _ _
  · rw [if_neg (show j ∉ p.opposite.gens from h), if_neg h]
    rfl

namespace SliceAlgebra

/-- The value of turning round at a pure element or zero. -/
theorem opposite_ofOption (o : Option (PureElement m k S)) :
    opposite (ofOption o) = ofOption (o.map PureElement.opposite) := by
  cases o
  · exact map_zero _
  · exact extend_basisElem _ _

/-- Turning round twice gives back an element. -/
theorem opposite_opposite (a : SliceAlgebra m k S) : opposite (opposite a) = a := by
  refine LinearMap.congr_fun (f := opposite.comp opposite) (g := LinearMap.id)
    (ext_basisElem fun p => ?_) a
  simp [opposite, PureElement.opposite_opposite]

/-- The terms of an element turned round. -/
theorem coeff_opposite (a : SliceAlgebra m k S) (b : PureElement m k S) :
    coeff (opposite a) b = coeff a b.opposite := by
  induction a using induction_linear with
  | zero => simp only [map_zero]; rfl
  | add a a' ha ha' =>
    simp only [coeff_eq] at ha ha' ⊢
    rw [map_add, map_add, Finsupp.add_apply, map_add, Finsupp.add_apply, ha, ha']
  | single p r =>
    have e : p.opposite = b ↔ p = b.opposite :=
      ⟨fun h => h ▸ (PureElement.opposite_opposite p).symm,
        fun h => h ▸ PureElement.opposite_opposite b⟩
    classical
    simp only [opposite, map_smul, extend_basisElem]
    simp only [coeff_eq, map_smul, toFinsupp_basisElem, Finsupp.smul_apply, Finsupp.single_apply,
      e]

/-- Turning round reverses products. -/
theorem opposite_mul (a b : SliceAlgebra m k S) :
    opposite (a * b) = opposite b * opposite a := by
  induction a using induction_linear with
  | zero => simp
  | add a a' ha ha' => rw [add_mul, map_add, map_add, mul_add, ha, ha']
  | single p r =>
    induction b using induction_linear with
    | zero => simp
    | add b b' hb hb' => rw [mul_add, map_add, map_add, add_mul, hb, hb']
    | single q r' =>
      simp only [mul_def, map_smul, LinearMap.smul_apply, mulHom_basisElem, opposite_ofOption]
      simp only [opposite, extend_basisElem, mulHom_basisElem, PureElement.mul_opposite]
      rw [smul_comm]

/-- Turning round commutes with the differential. -/
theorem differential_opposite (a : SliceAlgebra m k S) :
    differential (opposite a) = opposite (differential a) := by
  refine LinearMap.congr_fun (f := differential.comp opposite) (g := opposite.comp differential)
    (ext_basisElem fun p => ?_) a
  simp only [LinearMap.comp_apply, differential, opposite, extend_basisElem, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PureElement.deriv_opposite]
  exact (opposite_ofOption _).symm

/-- The linear extension of a map composed with turning round on both sides. -/
theorem extend_opposite {m' k' : ℕ} {S' : Finset ℕ}
    (f : PureElement m k S → SliceAlgebra m' k' S') (a : SliceAlgebra m k S) :
    extend (fun b => opposite (f b.opposite)) a = opposite (extend f (opposite a)) := by
  refine LinearMap.congr_fun (g := opposite.comp ((extend f).comp opposite))
    (ext_basisElem fun p => ?_) a
  simp [opposite]

end SliceAlgebra

namespace DAOperations

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ}

/-- Turned inputs lead back from the end state to the initial one. -/
theorem composable_turn :
    ∀ {x y : IdemState m k} {as : List (PureElement m k S)}, Composable x as y →
      Composable y (as.reverse.map PureElement.opposite) x
  | _, _, [], h => h.symm
  | _, _, a :: as, h => by
    rw [List.reverse_cons, List.map_append]
    exact composable_append (composable_turn h.2) ⟨rfl, h.1⟩

/-- Turned inputs have the same weights. -/
theorem inputWeight_turn (as : List (PureElement m k S)) (t : ℕ) :
    inputWeight (as.reverse.map PureElement.opposite) t = inputWeight as t := by
  simp only [inputWeight, List.map_map, List.map_reverse, List.sum_reverse]
  rfl

/-- The bimodule with every operation turned round and both gradings of the opposite sign. -/
noncomputable abbrev turnedRound (P : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) :
    DAOperations m₂ k₂ S₂ m₁ k₁ S₁ where
  Gen := P.Gen
  fintype := P.fintype
  left := P.left
  right := P.right
  maslov g := -P.maslov g
  alexander g := -P.alexander g
  op y as x := opposite (P.op x (as.reverse.map PureElement.opposite) y)

/-- The structure equation turned round. -/
theorem relation_turnedRound (P : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) (x y : P.Gen)
    (as : List (PureElement m₁ k₁ S₁)) :
    P.turnedRound.relation y as x =
      opposite (P.relation x (as.reverse.map PureElement.opposite) y) := by
  set as' := as.reverse.map PureElement.opposite with has
  have hlen : as'.length = as.length := by simp [has]
  have hget : ∀ (j : ℕ) (h : j < as'.length),
      as'[j] = (as[as.length - 1 - j]'(by omega)).opposite := by
    intro j h
    simp [has]
  simp only [relation, map_add, map_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · exact differential_opposite _
  · refine Fintype.sum_equiv (Fin.revPerm.trans (finCongr hlen.symm)) _ _ fun j => ?_
    have hj : ((Fin.revPerm.trans (finCongr hlen.symm) j : Fin as'.length) : ℕ) =
        as.length - 1 - j := by
      simp [Fin.val_rev]
      omega
    have hb : ∀ b : PureElement m₁ k₁ S₁, (as.set (j : ℕ) b).reverse.map PureElement.opposite =
        as'.set (as.length - 1 - j) b.opposite := by
      intro b
      refine List.ext_getElem (by simp [has]) fun t h1 h2 => ?_
      simp only [List.length_map, List.length_reverse, List.length_set] at h1
      rw [List.getElem_map, List.getElem_reverse, List.getElem_set, List.getElem_set, hget]
      simp only [List.length_set]
      have ht : (j : ℕ) = as.length - 1 - t ↔ as.length - 1 - j = t := by
        have := j.2
        omega
      split_ifs with h3 h4 h4
      · rfl
      · exact absurd (ht.1 h3) h4
      · exact absurd (ht.2 h4) h3
      · rfl
    simp only [hb, hj, hget]
    rw [extend_opposite fun b => P.op x (as'.set (as.length - 1 - j) b) y,
      ← differential_opposite]
    simp only [opposite, extend_basisElem,
      show as.length - 1 - (as.length - 1 - (j : ℕ)) = j by omega]
  · refine Fintype.sum_equiv (Fin.revPerm.trans (finCongr (by omega))) _ _ fun j => ?_
    have hj : ((Fin.revPerm.trans (finCongr (by omega : as.length - 1 = as'.length - 1)) j :
        Fin (as'.length - 1)) : ℕ) = as.length - 2 - j := by
      simp [Fin.val_rev]
      omega
    have hb : ∀ b : PureElement m₁ k₁ S₁,
        (as.take (j : ℕ) ++ b :: as.drop ((j : ℕ) + 2)).reverse.map PureElement.opposite =
          as'.take (as.length - 2 - j) ++
            b.opposite :: as'.drop (as.length - 2 - j + 2) := by
      intro b
      rw [has, ← List.map_take, ← List.map_drop, List.take_reverse, List.drop_reverse,
        show as.length - (as.length - 2 - (j : ℕ)) = j + 2 by omega,
        show as.length - (as.length - 2 - (j : ℕ) + 2) = j by omega]
      simp
    simp only [hb, hj, hget]
    rw [extend_opposite fun b => P.op x
      (as'.take (as.length - 2 - j) ++ b :: as'.drop (as.length - 2 - j + 2)) y, opposite_mul]
    simp only [opposite, extend_basisElem,
      show as.length - 1 - (as.length - 2 - (j : ℕ)) = j + 1 by omega,
      show as.length - 1 - (as.length - 2 - (j : ℕ) + 1) = j by omega]
  · rw [hlen, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← opposite_mul, has, ← List.map_take, ← List.map_drop, List.take_reverse,
      List.drop_reverse, show as.length + 1 - 1 - j = as.length - j by omega]

/-- The laws of a bimodule pass to the bimodule turned round. -/
theorem turnedRound_isDABimodule {P : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} (hP : P.IsDABimodule) :
    P.turnedRound.IsDABimodule where
  outgoing y as x b hb := by
    rw [show P.turnedRound.op y as x =
      opposite (P.op x (as.reverse.map PureElement.opposite) y) from rfl, coeff_opposite] at hb
    exact ⟨(hP.outgoing _ _ _ _ hb).2, (hP.outgoing _ _ _ _ hb).1⟩
  incoming y as x hne := by
    have := composable_turn (hP.incoming x _ y fun h => hne ((congrArg opposite h).trans
      (map_zero _)))
    simpa [List.map_reverse, List.map_map, Function.comp_def,
      PureElement.opposite_opposite] using this
  unit_self x := by
    show opposite (P.op x [(PureElement.idem (P.right x)).opposite] x) = _
    rw [PureElement.opposite_idem, hP.unit_self]
    exact extend_basisElem _ _
  unit_other y x hne := by
    show opposite (P.op x [(PureElement.idem (P.right y)).opposite] y) = 0
    rw [PureElement.opposite_idem]
    by_cases h : P.right y = P.right x
    · rw [h, hP.unit_other x y hne.symm, map_zero]
    · by_contra hn
      exact h (hP.incoming x _ y fun h0 => hn ((congrArg opposite h0).trans (map_zero _))).1
  unit_among y as x hl := by
    rintro ⟨s, hs⟩
    show opposite (P.op x _ y) = 0
    rw [hP.unit_among x _ y (by simpa using hl) ⟨s, List.mem_map.2 ⟨_, List.mem_reverse.2 hs,
      PureElement.opposite_idem s⟩⟩, map_zero]
  maslov_op y as x b hb := by
    rw [show P.turnedRound.op y as x =
      opposite (P.op x (as.reverse.map PureElement.opposite) y) from rfl, coeff_opposite] at hb
    have h := hP.maslov_op _ _ _ _ hb
    simp only [List.map_map, List.map_reverse, List.sum_reverse, List.length_map,
      List.length_reverse] at h
    change b.maslov + -P.maslov x = -P.maslov y + (as.map PureElement.maslov).sum + as.length - 1
    change b.maslov + _ = _ + (as.map PureElement.maslov).sum + _ - 1 at h
    omega
  alexander_op y as x b hb := by
    rw [show P.turnedRound.op y as x =
      opposite (P.op x (as.reverse.map PureElement.opposite) y) from rfl, coeff_opposite] at hb
    have h := hP.alexander_op _ _ _ _ hb
    simp only [List.map_map, List.map_reverse, List.sum_reverse] at h
    change b.alexander + -P.alexander x = -P.alexander y + (as.map PureElement.alexander).sum
    change b.alexander + _ = _ + (as.map PureElement.alexander).sum at h
    linarith
  structure_eq y as x := by
    rw [relation_turnedRound P x y as, hP.structure_eq, map_zero]

end DAOperations

open DAOperations

variable {i : ℕ}

/-- The negative crossing is the positive one turned round. -/
theorem negativeCrossing_eq_turnedRound (m k : ℕ) (S : Finset ℕ) (i : ℕ) :
    negativeCrossing m k S i = (positiveCrossing m k S i).turnedRound :=
  rfl

/-- The operations of a negative crossing have the Maslov degree of their number of inputs. -/
theorem negativeCrossing_maslov {X Y : CrossingState m k i} {as : List (PureElement m k S)}
    {b : PureElement m k (S.image (Equiv.swap i (i + 1)))}
    (h : coeff ((negativeCrossing m k S i).op Y as X) b ≠ 0) :
    b.maslov + (negativeCrossing m k S i).maslov X =
      (negativeCrossing m k S i).maslov Y + (as.map PureElement.maslov).sum + as.length - 1 := by
  simp only [negativeCrossing, coeff_opposite] at h
  have e := positiveCrossing_maslov h
  simp only [List.map_map, List.map_reverse, List.sum_reverse, List.length_map,
    List.length_reverse] at e
  simp only [negativeCrossing]
  change b.maslov + _ = _ + (as.map PureElement.maslov).sum + _ - 1 at e
  omega

/-- The refined gradings of the opposite sign and the weights balance on the arcs of a negative
crossing. -/
theorem negativeCrossing_balance {X Y : CrossingState m k i} {as : List (PureElement m k S)}
    {b : PureElement m k (S.image (Equiv.swap i (i + 1)))}
    (h : coeff ((negativeCrossing m k S i).op Y as X) b ≠ 0) :
    ∀ p ∈ boundaryPoints m m,
      let σ : ℕ ⊕ ℕ → ℚ :=
        Sum.elim (fun t => if t ∈ S.image (Equiv.swap i (i + 1)) then -1 else 1)
          (fun t => if t ∈ S then -1 else 1)
      let out : ℕ ⊕ ℕ → ℚ := Sum.elim (fun t => (b.totalWeight t : ℚ) / 2) (fun _ => 0)
      let inp : ℕ ⊕ ℕ → ℚ := Sum.elim (fun _ => 0) (fun t => (inputWeight as t : ℚ) / 2)
      (-crossingGrading (S.image (Equiv.swap i (i + 1))) i Y.corner p) +
          (σ p * inp p + σ (crossingArcs i p) * inp (crossingArcs i p)) =
        -crossingGrading (S.image (Equiv.swap i (i + 1))) i X.corner p +
          (σ p * out p + σ (crossingArcs i p) * out (crossingArcs i p)) := by
  simp only [negativeCrossing, coeff_opposite] at h
  intro p hp
  have e := positiveCrossing_balance h p hp
  simp only [inputWeight_turn] at e
  change _ = _ + (_ * Sum.elim (fun t => ((b.totalWeight t : ℕ) : ℚ) / 2) (fun _ => 0) p +
    _ * Sum.elim (fun t => ((b.totalWeight t : ℕ) : ℚ) / 2) (fun _ => 0) _) at e
  dsimp only at e ⊢
  linarith

/-- The bimodule of a negative crossing is a type DA bimodule, given the structure equation of
the positive one. -/
theorem negativeCrossing_isDABimodule_of_structure_eq
    (h : ∀ X as Y, (positiveCrossing m k S i).relation X as Y = 0) :
    (negativeCrossing m k S i).IsDABimodule :=
  negativeCrossing_eq_turnedRound m k S i ▸
    turnedRound_isDABimodule (positiveCrossing_isDABimodule_of_structure_eq h)

/-- The bimodule of a negative crossing is graded by its one-manifold. -/
theorem negativeCrossing_isGradedBy (hi : 1 ≤ i) (him : i + 1 ≤ m) :
    (negativeCrossing m k S i).IsGradedBy (crossingArcs i) :=
  ⟨crossing_isOrientedMatching hi him, fun _ _ _ _ hb => negativeCrossing_maslov hb,
    fun Z p => -crossingGrading (S.image (Equiv.swap i (i + 1))) i Z.corner p,
    fun _ p _ => congrArg Neg.neg (crossingGrading_arc _ _ p),
    fun Z => by
      rw [Finset.sum_neg_distrib, neg_div, ← alexander_eq_sum_crossingGrading hi him]
      rfl,
    fun _ _ _ _ hb => negativeCrossing_balance hb⟩

end BorderedKnot
