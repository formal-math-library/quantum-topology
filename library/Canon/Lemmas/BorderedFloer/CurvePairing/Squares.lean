/-
The four slots of a pair of arcs in the cut-open torus.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.Homology
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Pi

/-!
# Pairs of arcs

An arc joins a lower side to a higher one.  A pair of arcs has four slots, the pairs of their ends;
the differential of morphisms moves the first end down or the second end up.  Cut down to the slots
whose first side is lower than the second, this square is contracted here onto at most one class.

## Main definitions

* `BorderedFloer.CurvePairing.HasClass`: pairs of arcs that keep a class.
* `BorderedFloer.CurvePairing.blockMap`: the maps given by coefficients on the slots.
* `BorderedFloer.CurvePairing.squareDiff`: the differential on the slots that are present.

## Main statements

* `BorderedFloer.CurvePairing.finrank_homology_squares_add`: homology after the contraction.
-/

namespace BorderedFloer.CurvePairing

/-- A slot: the lower (`false`) or higher end of each of the two arcs. -/
abbrev Slot : Type := Bool × Bool

/-- Which slots are present; the presence of `(true, false)` forces that of all four. -/
def IsPattern (S : Slot → Bool) : Prop :=
  (S (true, false) → S (false, false) ∧ S (true, true)) ∧
    (S (false, false) → S (false, true)) ∧ (S (true, true) → S (false, true))

instance (S : Slot → Bool) : Decidable (IsPattern S) := by
  unfold IsPattern
  infer_instance

/-- The differential between slots: the first end moves down or the second end moves up. -/
def slotStep (o i : Slot) : ZMod 2 :=
  if o.1 = false ∧ i = (true, o.2) then 1
  else if o.2 = true ∧ i = (o.1, false) then 1 else 0

/-- The differential cut down to the slots that are present. -/
def slotDiff (S : Slot → Bool) (o i : Slot) : ZMod 2 :=
  if S o ∧ S i then slotStep o i else 0

/-- The pattern keeps a class. -/
def HasClass (S : Slot → Bool) : Prop :=
  (S (false, false) ∧ S (true, true) ∧ ¬ S (true, false)) ∨
    (S (false, true) ∧ ¬ S (false, false) ∧ ¬ S (true, true))

instance (S : Slot → Bool) : Decidable (HasClass S) := by
  unfold HasClass
  infer_instance

/-- The coefficient of a slot in the class. -/
def slotProj (S : Slot → Bool) (i : Slot) : ZMod 2 :=
  if HasClass S ∧ i = (if S (false, false) then (false, false) else (false, true)) then 1 else 0

/-- The cycle of the class. -/
def slotIncl (S : Slot → Bool) (o : Slot) : ZMod 2 :=
  if HasClass S ∧
      (if S (false, false) then o = (false, false) ∨ o = (true, true) else o = (false, true)) then
    1
  else 0

/-- The contraction. -/
def slotHomotopy (S : Slot → Bool) (o i : Slot) : ZMod 2 :=
  if i = (false, true) ∧ S i ∧
      (if S (true, true) then o = (true, true) else S (false, false) ∧ o = (false, false)) then 1
  else if i = (false, false) ∧ S (true, false) ∧ o = (true, false) then 1 else 0

/-- The identities of the contraction on one square. -/
theorem slot_identities : ∀ S : Slot → Bool, IsPattern S →
    (∀ o i, ∑ j, slotDiff S o j * slotDiff S j i = 0) ∧
    (∀ i, ∑ j, slotProj S j * slotDiff S j i = 0) ∧
    (∀ o, ∑ j, slotDiff S o j * slotIncl S j = 0) ∧
    (∑ j, slotProj S j * slotIncl S j = if HasClass S then 1 else 0) ∧
    (∀ o i, ∑ j, slotDiff S o j * slotHomotopy S j i + ∑ j, slotHomotopy S o j * slotDiff S j i =
      (if o = i ∧ S i then 1 else 0) + slotIncl S o * slotProj S i) := by
  decide +kernel

/-- The coefficients vanish at absent slots. -/
theorem slot_support : ∀ S : Slot → Bool, IsPattern S →
    (∀ o i, slotDiff S o i ≠ 0 → S o ∧ S i) ∧ (∀ i, slotProj S i ≠ 0 → S i) ∧
    (∀ o, slotIncl S o ≠ 0 → S o) ∧ (∀ o i, slotHomotopy S o i ≠ 0 → S o ∧ S i) := by
  decide +kernel

section Blocks

variable {P : Type} [Fintype P] [DecidableEq P] {M : Type} [AddCommGroup M] [Module (ZMod 2) M]

/-- The map with the coefficients `C p` between the slots of every pair `p`. -/
def blockMap {J L : Type} [Fintype J] (C : P → L → J → ZMod 2) :
    (P → J → M) →ₗ[ZMod 2] (P → L → M) where
  toFun f p o := ∑ i, C p o i • f p i
  map_add' f g := by ext p o; simp [Finset.sum_add_distrib]
  map_smul' r f := by ext p o; simp [Finset.smul_sum, smul_comm r]

omit [Fintype P] [DecidableEq P] in
/-- Composition multiplies the coefficients. -/
theorem blockMap_blockMap {J L T : Type} [Fintype J] [Fintype L] (C : P → L → J → ZMod 2)
    (C' : P → T → L → ZMod 2) (f : P → J → M) (p : P) (t : T) :
    blockMap C' (blockMap C f) p t = ∑ i, (∑ j, C' p t j * C p j i) • f p i := by
  simp only [blockMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum, Finset.sum_smul, smul_smul]
  exact Finset.sum_comm

variable (S : P → Slot → Bool)

/-- A place: a pair with a slot that is present. -/
abbrev Place : Type := {z : P × Slot // S z.1 z.2}

/-- A pair that keeps a class. -/
abbrev ClassPair : Type := {p : P // HasClass (S p)}

variable (M) in
/-- Extend a family on the places by zero. -/
def extendPlaces : (Place S → M) →ₗ[ZMod 2] (P → Slot → M) where
  toFun f p i := if h : S p i then f ⟨(p, i), h⟩ else 0
  map_add' f g := by ext p i; by_cases h : S p i <;> simp [h]
  map_smul' r f := by ext p i; by_cases h : S p i <;> simp [h]

variable (M) in
/-- Restrict a family to the places. -/
def restrictPlaces : (P → Slot → M) →ₗ[ZMod 2] (Place S → M) where
  toFun f z := f z.1.1 z.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype P] [DecidableEq P] in
/-- Restricting an extension gives the family back. -/
theorem restrictPlaces_extendPlaces (f : Place S → M) :
    restrictPlaces M S (extendPlaces M S f) = f := funext fun z => dif_pos z.2

omit [Fintype P] [DecidableEq P] in
/-- A map whose coefficients vanish at absent slots is not changed by cutting down. -/
theorem extendPlaces_restrictPlaces {C : P → Slot → Slot → ZMod 2}
    (hC : ∀ p o i, C p o i ≠ 0 → S p o) (f : P → Slot → M) :
    extendPlaces M S (restrictPlaces M S (blockMap C f)) = blockMap C f := by
  funext p o
  by_cases h : S p o
  · exact dif_pos h
  · refine (dif_neg h).trans (Eq.symm ?_)
    show ∑ i, C p o i • f p i = 0
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [show C p o i = 0 from not_not.1 fun hh => h (hC p o i hh), zero_smul]

variable (M) in
/-- The differential on the places. -/
def squareDiff : (Place S → M) →ₗ[ZMod 2] (Place S → M) :=
  (restrictPlaces M S).comp ((blockMap fun p => slotDiff (S p)).comp (extendPlaces M S))

variable (M) in
/-- The contraction on the places. -/
def squareHomotopy : (Place S → M) →ₗ[ZMod 2] (Place S → M) :=
  (restrictPlaces M S).comp ((blockMap fun p => slotHomotopy (S p)).comp (extendPlaces M S))

variable (M) in
/-- The projection onto the classes. -/
def squareProj : (Place S → M) →ₗ[ZMod 2] (ClassPair S → M) :=
  (LinearMap.funLeft (ZMod 2) M fun p : ClassPair S => p.1).comp
    ((LinearMap.pi fun p : P => (LinearMap.proj ()).comp (LinearMap.proj p)).comp
      ((blockMap fun p (_ : Unit) i => slotProj (S p) i).comp (extendPlaces M S)))

omit [Fintype P] [DecidableEq P] in
/-- The value of a restriction. -/
theorem restrictPlaces_apply (g : P → Slot → M) (z : Place S) :
    restrictPlaces M S g z = g z.1.1 z.1.2 := rfl

omit [Fintype P] [DecidableEq P] in
/-- The projection of one pair is the combination of its slots. -/
theorem squareProj_apply (f : Place S → M) (p : ClassPair S) :
    squareProj M S f p = ∑ i, slotProj (S p.1) i • extendPlaces M S f p.1 i := rfl

variable (M) in
/-- The cycles of the classes. -/
def squareIncl : (ClassPair S → M) →ₗ[ZMod 2] (Place S → M) where
  toFun u z := if h : HasClass (S z.1.1) then slotIncl (S z.1.1) z.1.2 • u ⟨z.1.1, h⟩ else 0
  map_add' u u' := by ext z; by_cases h : HasClass (S z.1.1) <;> simp [h]
  map_smul' r u := by ext z; by_cases h : HasClass (S z.1.1) <;> simp [h, smul_comm r]

variable [FiniteDimensional (ZMod 2) M] {D : Type} [AddCommGroup D] [Module (ZMod 2) D]
  [FiniteDimensional (ZMod 2) D]

omit [DecidableEq P] in
/-- The homology of a complex made of a space without differential mapped into the squares. -/
theorem finrank_homology_squares_add (hS : ∀ p, IsPattern (S p)) (c : D →ₗ[ZMod 2] (Place S → M))
    (hc : (squareDiff M S).comp c = 0) :
    Module.finrank (ZMod 2) (homology (coneMap c (squareDiff M S))) + Module.finrank (ZMod 2) D =
      Module.finrank (ZMod 2) (ClassPair S → M) +
        2 * Module.finrank (ZMod 2) (LinearMap.ker ((squareProj M S).comp c)) := by
  have hblock : ∀ (C : P → Slot → Slot → ZMod 2) (_ : ∀ p o i, C p o i ≠ 0 → S p o)
      (g : P → Slot → M), extendPlaces M S (restrictPlaces M S (blockMap C g)) = blockMap C g :=
    fun C hC g => extendPlaces_restrictPlaces S hC g
  have hd := hblock (fun p => slotDiff (S p))
    fun p o i h => ((slot_support _ (hS p)).1 o i h).1
  have hH := hblock (fun p => slotHomotopy (S p))
    fun p o i h => ((slot_support _ (hS p)).2.2.2 o i h).1
  have hι : ∀ (u : ClassPair S → M) p o, extendPlaces M S (squareIncl M S u) p o =
      if h : HasClass (S p) then slotIncl (S p) o • u ⟨p, h⟩ else 0 := by
    intro u p o
    by_cases h : S p o
    · exact dif_pos h
    · refine (dif_neg h).trans ?_
      split_ifs
      · rw [show slotIncl (S p) o = 0 from
          not_not.1 fun hh => h ((slot_support _ (hS p)).2.2.1 o hh), zero_smul]
      · rfl
  refine finrank_homology_add c (squareDiff M S) (squareHomotopy M S) (squareProj M S)
    (squareIncl M S) ?_ hc ?_ ?_ ?_ ?_
  · refine LinearMap.ext fun f => funext fun z => ?_
    simp only [squareDiff, LinearMap.comp_apply, hd, LinearMap.zero_apply, Pi.zero_apply]
    rw [restrictPlaces_apply, blockMap_blockMap]
    simp [(slot_identities _ (hS z.1.1)).1]
  · refine LinearMap.ext fun f => funext fun p => ?_
    simp only [LinearMap.comp_apply, squareDiff, squareProj_apply, hd, LinearMap.zero_apply,
      Pi.zero_apply]
    show blockMap (fun p (_ : Unit) i => slotProj (S p) i) (blockMap _ _) p.1 () = 0
    rw [blockMap_blockMap]
    simp [(slot_identities _ (hS p.1)).2.1]
  · refine LinearMap.ext fun u => funext fun z => ?_
    show ∑ i, slotDiff (S z.1.1) z.1.2 i • extendPlaces M S (squareIncl M S u) z.1.1 i = 0
    simp only [hι]
    by_cases h : HasClass (S z.1.1)
    · simp only [dif_pos h, smul_smul, ← Finset.sum_smul,
        (slot_identities _ (hS z.1.1)).2.2.1, zero_smul]
    · simp [h]
  · refine LinearMap.ext fun u => funext fun p => ?_
    simp only [LinearMap.comp_apply, squareProj_apply, hι, dif_pos p.2, smul_smul,
      ← Finset.sum_smul, (slot_identities _ (hS p.1)).2.2.2.1, if_pos p.2, one_smul,
      LinearMap.id_apply]
  · refine LinearMap.ext fun f => funext fun z => ?_
    simp only [squareDiff, squareHomotopy, LinearMap.add_apply, LinearMap.comp_apply, hd, hH,
      LinearMap.sub_apply, LinearMap.id_apply, Pi.add_apply, Pi.sub_apply]
    rw [restrictPlaces_apply, restrictPlaces_apply, blockMap_blockMap, blockMap_blockMap,
      ← Finset.sum_add_distrib]
    simp only [← add_smul, (slot_identities _ (hS z.1.1)).2.2.2.2]
    simp only [add_smul, Finset.sum_add_distrib]
    have e₁ : ∑ i, (if z.1.2 = i ∧ S z.1.1 i then (1 : ZMod 2) else 0) •
        extendPlaces M S f z.1.1 i = f z := by
      rw [Finset.sum_eq_single z.1.2 (fun i _ hi => by simp [Ne.symm hi]) (by simp),
        if_pos ⟨rfl, z.2⟩, one_smul]
      exact dif_pos z.2
    have e₂ : squareIncl M S (squareProj M S f) z =
        ∑ i, (slotIncl (S z.1.1) z.1.2 * slotProj (S z.1.1) i) • extendPlaces M S f z.1.1 i := by
      show (if h : HasClass (S z.1.1) then
        slotIncl (S z.1.1) z.1.2 • squareProj M S f ⟨z.1.1, h⟩ else 0) = _
      split_ifs with h
      · rw [squareProj_apply, Finset.smul_sum]
        simp only [smul_smul]
      · simp [slotIncl, h]
    rw [e₁, e₂, sub_eq_add_neg]
    congr 1
    rw [← neg_one_smul (ZMod 2), show (-1 : ZMod 2) = 1 by decide, one_smul]

end Blocks

end BorderedFloer.CurvePairing
