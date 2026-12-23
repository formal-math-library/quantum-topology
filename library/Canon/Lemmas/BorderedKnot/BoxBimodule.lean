/-
The box product of two type DA bimodules is a type DA bimodule.
-/
import Canon.Lemmas.BorderedKnot.BoxStructure
import Canon.Lemmas.BorderedKnot.Cancellation

/-!
# The laws of a box product

The operations of a box product compose iterated operations of the inner bimodule with those of
the outer one.  So a property of terms that composes along steps passes to the product, and when
the product is defined it is again a graded, strictly unital type DA bimodule.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.DAOperations.exists_steps_of_box`: where the terms of a box product come from.
* `BorderedKnot.DAOperations.Settled.isDABimodule_box`: the laws.
-/

namespace BorderedKnot.DAOperations

open SliceAlgebra

attribute [local instance] Classical.propDecidable

variable {m₃ k₃ m₂ k₂ m₁ k₁ : ℕ} {S₃ S₂ S₁ : Finset ℕ}
variable {X : DAOperations m₃ k₃ S₃ m₂ k₂ S₂} {Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}

open Classical in
/-- A property that composes along steps holds for every sequence of steps that contributes. -/
theorem path_induction
    (C : Y.Gen → List (PureElement m₁ k₁ S₁) → List (PureElement m₂ k₂ S₂) → Y.Gen → Prop)
    (nil : ∀ h, C h [] [] h)
    (cons : ∀ h u b z v l h', coeff (Y.op h u z) b ≠ 0 → C z v l h' → C h (u ++ v) (b :: l) h') :
    ∀ (steps : List Y.Step) (h h' : Y.Gen), Y.pathCoeff h steps h' ≠ 0 →
      C h (steps.map fun s => s.1).flatten (Y.outputsOf steps) h'
  | [], h, h', hc => by
    simp only [pathCoeff] at hc
    split_ifs at hc with e
    · subst e; exact nil h
    · exact absurd rfl hc
  | (u, b, z) :: r, h, h', hc => by
    simp only [pathCoeff] at hc
    obtain ⟨hb, hr⟩ := mul_ne_zero_iff.1 hc
    simpa [outputsOf] using cons h u b z _ _ h' hb (path_induction C nil cons r z h' hr)

open Classical in
/-- A term of an operation of a box product comes from a term of the outer bimodule on the
outputs of steps that contribute. -/
theorem exists_steps_of_box {p q : (X.box Y).Gen} {as : List (PureElement m₁ k₁ S₁)}
    {c : PureElement m₃ k₃ S₃} (hc : coeff ((X.box Y).op p as q) c ≠ 0) :
    ∃ steps : List Y.Step, (steps.map fun s => s.1).flatten = as ∧
      Y.pathCoeff p.1.2 steps q.1.2 ≠ 0 ∧
        coeff (X.op p.1.1 (Y.outputsOf steps) q.1.1) c ≠ 0 := by
  have hop : (X.box Y).op p as q = ∑ᶠ bs : List (PureElement m₂ k₂ S₂),
      Y.multiplicity p.1.2 as bs q.1.2 • X.op p.1.1 bs q.1.1 := rfl
  by_cases hfin : (Function.support fun bs : List (PureElement m₂ k₂ S₂) =>
      Y.multiplicity p.1.2 as bs q.1.2 • X.op p.1.1 bs q.1.1).Finite
  · rw [hop, finsum_eq_sum _ hfin, coeff_eq, map_sum, Finsupp.finsetSum_apply] at hc
    obtain ⟨bs, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_ne_zero_iff, ← coeff_eq] at hs
    obtain ⟨steps, hfl, rfl, hp⟩ := exists_steps_of_multiplicity_ne_zero hs.1
    exact ⟨steps, hfl, hp, hs.2⟩
  · rw [hop, finsum_of_infinite_support hfin] at hc
    exact absurd rfl hc

open Classical in
/-- A sequence of steps that reads an idempotent either has a step that kills it, or puts out an
idempotent. -/
theorem idem_mem_outputs (hY : Y.IsDABimodule) {e : IdemState m₁ k₁} :
    ∀ (steps : List Y.Step) (h h' : Y.Gen), Y.pathCoeff h steps h' ≠ 0 →
      PureElement.idem e ∈ (steps.map fun s => s.1).flatten →
        ∃ z, ([PureElement.idem e], PureElement.idem (Y.left z), z) ∈ steps ∧
          (steps.length = 1 → h = z ∧ h' = z)
  | [], _, _, _, hmem => by simp at hmem
  | (u, b, z) :: r, h, h', hc, hmem => by
    simp only [pathCoeff] at hc
    obtain ⟨hb, hr⟩ := mul_ne_zero_iff.1 hc
    simp only [List.map_cons, List.flatten_cons, List.mem_append] at hmem
    rcases hmem with hu | hrest
    · rcases u with _ | ⟨a, _ | ⟨a', l⟩⟩
      · simp at hu
      · obtain rfl : PureElement.idem e = a := by simpa using hu
        have hinc := hY.incoming h [PureElement.idem e] z fun h0 => hb (by rw [h0]; rfl)
        obtain rfl : e = Y.right h := hinc.1
        obtain rfl : h = z := by
          by_contra hne
          exact hb (by rw [hY.unit_other h z hne]; rfl)
        rw [hY.unit_self] at hb
        obtain rfl : b = PureElement.idem (Y.left h) := by
          by_contra hne
          exact hb (Finsupp.single_eq_of_ne hne)
        refine ⟨h, List.mem_cons_self .., fun hl => ⟨rfl, ?_⟩⟩
        obtain rfl : r = [] := List.length_eq_zero_iff.1 (by simpa using hl)
        simp only [pathCoeff] at hr
        split_ifs at hr with e
        · exact e.symm
        · exact absurd rfl hr
      · exact absurd (by rw [hY.unit_among h _ z (by simp) ⟨e, hu⟩]; rfl) hb
    · obtain ⟨z', hz', -⟩ := idem_mem_outputs hY r z h' hr hrest
      refine ⟨z', List.mem_cons_of_mem _ hz', fun hl => ?_⟩
      obtain rfl : r = [] := List.length_eq_zero_iff.1 (by simpa using hl)
      simp at hz'

open Classical in
/-- The box product of a settled pair of type DA bimodules is a type DA bimodule. -/
theorem Settled.isDABimodule_box (hs : Settled X Y) (hX : X.IsDABimodule)
    (hY : Y.IsDABimodule) : (X.box Y).IsDABimodule where
  outgoing p as q c hc := by
    obtain ⟨steps, -, -, hx⟩ := exists_steps_of_box hc
    exact hX.outgoing _ _ _ c hx
  incoming p as q hne := by
    obtain ⟨c, hc⟩ := exists_coeff_ne_zero hne
    obtain ⟨steps, hfl, hp, -⟩ := exists_steps_of_box hc
    rw [← hfl]
    exact path_induction (fun h u _ h' => Composable (Y.right h) u (Y.right h')) (fun _ => rfl)
      (fun h u b z v _ h' hb hv => composable_append
        (hY.incoming h u z fun h0 => hb (by rw [h0]; rfl)) hv) steps _ _ hp
  unit_self p := by
    have hterm : ∀ steps, steps ≠ [([PureElement.idem (Y.right p.1.2)],
        PureElement.idem (Y.left p.1.2), p.1.2)] →
          boxTerm X Y p.1 [PureElement.idem (Y.right p.1.2)] p.1 steps = 0 := fun steps hne => by
      rw [boxTerm]
      split_ifs with hfl
      · by_cases hp : Y.pathCoeff p.1.2 steps p.1.2 = 0
        · rw [hp, zero_smul]
        obtain ⟨z, hz, hone⟩ := idem_mem_outputs hY (e := Y.right p.1.2) steps _ _ hp
          (by rw [hfl]; exact List.mem_singleton_self _)
        rw [hX.unit_among _ _ _ ?_ ⟨Y.left z, List.mem_map.2 ⟨_, hz, rfl⟩⟩, smul_zero]
        rw [List.length_map]
        by_contra hlt
        have hl : steps.length = 1 := le_antisymm (by omega) (List.length_pos_of_mem hz)
        obtain ⟨rfl, -⟩ := hone hl
        obtain ⟨s, rfl⟩ := List.length_eq_one_iff.1 hl
        exact hne (by rw [List.mem_singleton.1 hz])
      · rfl
    refine (box_op_eq_boxTerm X _ hterm).trans ?_
    refine (if_pos (by simp)).trans ?_
    simp only [pathCoeff, List.map_cons, List.map_nil]
    refine (congrArg₂ (· • ·) (x' := (1 : ZMod 2)) ?_ ?_).trans (one_smul _ _)
    · rw [if_pos trivial, mul_one, hY.unit_self]
      exact Finsupp.single_eq_same
    · rw [← p.2, hX.unit_self]
      rfl
  unit_other p q hpq := by
    refine box_op_eq_zero_of_forall X fun steps => ?_
    rw [boxTerm]
    split_ifs with hfl
    · by_cases hp : Y.pathCoeff p.1.2 steps q.1.2 = 0
      · rw [hp, zero_smul]
      obtain ⟨z, hz, hone⟩ := idem_mem_outputs hY (e := Y.right p.1.2) steps _ _ hp
        (by rw [hfl]; exact List.mem_singleton_self _)
      by_cases hl : steps.length = 1
      · obtain ⟨rfl, h2⟩ := hone hl
        obtain ⟨s, rfl⟩ := List.length_eq_one_iff.1 hl
        rw [← List.mem_singleton.1 hz, List.map_singleton]
        show _ • X.op p.1.1 [PureElement.idem (Y.left p.1.2)] q.1.1 = 0
        rw [← p.2, hX.unit_other _ _ fun e => hpq (Subtype.ext (Prod.ext e h2.symm)), smul_zero]
      · rw [hX.unit_among _ _ _ ?_ ⟨Y.left z, List.mem_map.2 ⟨_, hz, rfl⟩⟩, smul_zero]
        rw [List.length_map]
        have := List.length_pos_of_mem hz
        omega
    · rfl
  unit_among p as q hl he := by
    obtain ⟨e, he⟩ := he
    refine box_op_eq_zero_of_forall X fun steps => ?_
    rw [boxTerm]
    split_ifs with hfl
    · by_cases hp : Y.pathCoeff p.1.2 steps q.1.2 = 0
      · rw [hp, zero_smul]
      obtain ⟨z, hz, -⟩ := idem_mem_outputs hY (e := e) steps _ _ hp (by rw [hfl]; exact he)
      rw [hX.unit_among _ _ _ ?_ ⟨Y.left z, List.mem_map.2 ⟨_, hz, rfl⟩⟩, smul_zero]
      rw [List.length_map]
      by_contra hlt
      obtain ⟨s, rfl⟩ := List.length_eq_one_iff.1
        (show steps.length = 1 by have := List.length_pos_of_mem hz; omega)
      rw [← List.mem_singleton.1 hz] at hfl
      rw [← hfl] at hl
      simp at hl
    · rfl
  maslov_op p as q c hc := by
    obtain ⟨steps, hfl, hp, hx⟩ := exists_steps_of_box hc
    have hbal := path_induction (fun h u l h' => (l.map PureElement.maslov).sum + l.length +
        Y.maslov h' = Y.maslov h + (u.map PureElement.maslov).sum + u.length)
      (fun h => by simp)
      (fun h u b z v l h' hb hv => by
        have := hY.maslov_op h u z b hb
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.map_append,
          List.sum_append, List.length_append, Nat.cast_add, Nat.cast_one]
        omega) steps _ _ hp
    rw [hfl] at hbal
    have := hX.maslov_op _ _ _ c hx
    show c.maslov + (X.maslov q.1.1 + Y.maslov q.1.2) =
      X.maslov p.1.1 + Y.maslov p.1.2 + (as.map PureElement.maslov).sum + as.length - 1
    omega
  alexander_op p as q c hc := by
    obtain ⟨steps, hfl, hp, hx⟩ := exists_steps_of_box hc
    have hbal := path_induction (fun h u l h' => (l.map PureElement.alexander).sum +
        Y.alexander h' = Y.alexander h + (u.map PureElement.alexander).sum)
      (fun h => by simp)
      (fun h u b z v l h' hb hv => by
        have := hY.alexander_op h u z b hb
        simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append]
        linarith) steps _ _ hp
    rw [hfl] at hbal
    have := hX.alexander_op _ _ _ c hx
    show c.alexander + (X.alexander q.1.1 + Y.alexander q.1.2) =
      X.alexander p.1.1 + Y.alexander p.1.2 + (as.map PureElement.alexander).sum
    linarith
  structure_eq p as q :=
    hs.box_structure_eq (fun g l g' => hX.incoming g l g') hY.outgoing hX.structure_eq
      hY.structure_eq p as q

end BorderedKnot.DAOperations
