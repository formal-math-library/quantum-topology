/-
Gauss diagrams with a dashed arrow and the virtual Vassiliev skein relation.
-/
import Canon.GaussDiagram.CircleGaussDiagram
import Mathlib.Data.Finsupp.Single

/-!
# Gauss diagrams with a dashed arrow

In a Gauss diagram on one oriented circle one arrow may be marked as dashed.  The marked diagram
stands for a formal integer combination of two ordinary Gauss diagrams: the diagram itself, with
the dashed arrow read as an ordinary arrow, minus the diagram from which the dashed arrow and its
two end points are removed.  This is the relation that plays, for Gauss diagrams, the part of the
Vassiliev skein relation for knots with a double point.

A Gauss diagram is given by a cyclic word in the ends of numbered arrows
(`GaussDiagramB 1`), up to renumbering (`CircleGaussDiagram`); a Gauss diagram with a dashed
arrow is given by such a word and the number of the dashed arrow, up to the renumberings that
carry the dashed arrows to each other.

## Main definitions

* `GaussDiagramB.deleteArrow`: the cyclic words without the ends of one arrow.
* `DashedGaussDiagram`: the type of Gauss diagrams with a dashed arrow.
* `DashedGaussDiagram.solid`, `DashedGaussDiagram.deleted`: the Gauss diagram in which the dashed
  arrow is an ordinary arrow, and the one without it.
* `DashedGaussDiagram.resolve`: the formal combination `solid - deleted`.
-/

namespace GaussDiagramB

variable {n : ℕ}

/-- The `j`-th of the numbers `0, …, m - 1` other than `a`, in increasing order. -/
def skipArrow {m : ℕ} (a : Fin m) (j : Fin (m - 1)) : Fin m :=
  if (j : ℕ) < a then ⟨j, lt_of_lt_of_le j.isLt (Nat.sub_le m 1)⟩
  else ⟨j + 1, Nat.add_lt_of_lt_sub j.isLt⟩

/-- The place of the number `x` among the numbers `0, …, m - 1` other than `a`, in increasing
order; there is none for `x = a`. -/
def unskipArrow {m : ℕ} (a x : Fin m) : Option (Fin (m - 1)) :=
  if h : (x : ℕ) < a then some ⟨x, by omega⟩
  else if h' : (a : ℕ) < x then some ⟨x - 1, by omega⟩
  else none

/-- The number `x` has the place `j` among the numbers other than `a` exactly if it is the
`j`-th of them. -/
theorem unskipArrow_eq_some_iff {m : ℕ} (a x : Fin m) (j : Fin (m - 1)) :
    unskipArrow a x = some j ↔ skipArrow a j = x := by
  unfold unskipArrow skipArrow
  split_ifs with h1 h2 h3 h3 h3 <;> simp [Fin.ext_iff] <;> omega

/-- The number `a` itself has no place among the numbers other than `a`. -/
theorem unskipArrow_self {m : ℕ} (a : Fin m) : unskipArrow a a = none := by
  simp [unskipArrow]

/-- The numbers other than `a` are different from `a`. -/
theorem skipArrow_ne {m : ℕ} (a : Fin m) (j : Fin (m - 1)) : skipArrow a j ≠ a := by
  intro h
  have h' := (unskipArrow_eq_some_iff a a j).2 h
  rw [unskipArrow_self] at h'
  cases h'

/-- Every number other than `a` has a place among the numbers other than `a`. -/
theorem isSome_unskipArrow {m : ℕ} {a x : Fin m} (h : x ≠ a) : (unskipArrow a x).isSome := by
  have h' : (x : ℕ) ≠ a := fun h' => h (Fin.ext h')
  unfold unskipArrow
  split_ifs with h1 h2
  · rfl
  · rfl
  · omega

/-- The numbers `0, …, m - 2` number the numbers `0, …, m - 1` other than `a`. -/
def skipEquiv {m : ℕ} (a : Fin m) : Fin (m - 1) ≃ { x : Fin m // x ≠ a } where
  toFun j := ⟨skipArrow a j, skipArrow_ne a j⟩
  invFun x := (unskipArrow a x.1).get (isSome_unskipArrow x.2)
  left_inv j := by
    have h : unskipArrow a (skipArrow a j) = some j := (unskipArrow_eq_some_iff a _ j).2 rfl
    simp [h]
  right_inv x := by
    refine Subtype.ext ?_
    exact (unskipArrow_eq_some_iff a x.1 _).1 (Option.some_get _).symm

/-- What an arrow end becomes when the arrow `a` is removed and the other arrows are numbered
anew in their order: nothing, for the two ends of `a`. -/
def unskipEnd {m : ℕ} (a : Fin m) (e : Fin m × Bool) : Option (Fin (m - 1) × Bool) :=
  (unskipArrow a e.1).map fun j => (j, e.2)

/-- An end becomes the end `e'` exactly if it is the end `e'` with its old number. -/
theorem unskipEnd_eq_some_iff {m : ℕ} (a : Fin m) (e : Fin m × Bool) (e' : Fin (m - 1) × Bool) :
    unskipEnd a e = some e' ↔ (skipArrow a e'.1, e'.2) = e := by
  rcases e with ⟨x, b⟩
  rcases e' with ⟨j, b'⟩
  unfold unskipEnd
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨k, hk, hkj⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkj
    rw [(unskipArrow_eq_some_iff a x k).1 hk]
  · intro h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨j, (unskipArrow_eq_some_iff a _ j).2 rfl, rfl⟩

/-- Two lists that are rotations of each other stay so when a partial function is applied to
their entries and the entries without a value are left out. -/
theorem isRotated_filterMap_of_isRotated {α β : Type*} (f : α → Option β) {l₁ l₂ : List α}
    (h : l₁ ~r l₂) :
    l₁.filterMap f ~r l₂.filterMap f := by
  obtain ⟨k, rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod, List.filterMap_append]
  have e : l₁.filterMap f =
      (l₁.take (k % l₁.length)).filterMap f ++ (l₁.drop (k % l₁.length)).filterMap f := by
    rw [← List.filterMap_append, List.take_append_drop]
  rw [e]
  exact List.isRotated_append

/-- The values of a partial function on the entries of a cyclic word, in their cyclic order. -/
def cycleFilterMap {α β : Type*} (f : α → Option β) : Cycle α → Cycle β :=
  Quotient.map' (List.filterMap f) fun _ _ h => isRotated_filterMap_of_isRotated f h

/-- The entries of the cyclic word of values are the values. -/
theorem mem_cycleFilterMap {α β : Type*} (f : α → Option β) (s : Cycle α) (y : β) :
    y ∈ cycleFilterMap f s ↔ ∃ x ∈ s, f x = some y := by
  induction s using Quotient.inductionOn' with
  | h l => exact List.mem_filterMap

/-- The Gauss diagram `D` without the arrow `a`: on every circle the two ends of `a` are left
out of the cyclic word, all the other ends stay in their cyclic order, and the other arrows,
numbered anew in their order, keep their directions and their signs. -/
def deleteArrow (D : GaussDiagramB n) (a : Fin D.arrows) : GaussDiagramB n where
  arrows := D.arrows - 1
  circle i := cycleFilterMap (unskipEnd a) (D.circle i)
  nodup i := by
    have h := D.nodup i
    revert h
    refine Quotient.inductionOn' (D.circle i) fun l h => ?_
    refine List.Nodup.filterMap (fun e₁ e₂ e' h₁ h₂ => ?_) h
    rw [Option.mem_def, unskipEnd_eq_some_iff] at h₁ h₂
    exact h₁.symm.trans h₂
  mem_iff e' := by
    obtain ⟨i, hi⟩ := D.mem_iff (skipArrow a e'.1, e'.2)
    refine ⟨i, fun j => ?_⟩
    rw [← hi j, mem_cycleFilterMap]
    constructor
    · rintro ⟨e, he, hee⟩
      rwa [(unskipEnd_eq_some_iff a e e').1 hee]
    · intro h
      exact ⟨_, h, (unskipEnd_eq_some_iff a _ e').2 rfl⟩
  sign j := D.sign (skipArrow a j)

end GaussDiagramB

open GaussDiagramB

/-- Two cyclic words with a marked arrow give the same Gauss diagram with a dashed arrow: a
renumbering of the arrows carries the cyclic word of the first to that of the second, keeps the
signs, and sends the marked arrow to the marked arrow. -/
def DashedGaussDiagram.Rel (p q : Σ D : GaussDiagramB 1, Fin D.arrows) : Prop :=
  ∃ σ : Fin p.1.arrows ≃ Fin q.1.arrows,
    (p.1.circle 0).map (Prod.map σ id) = q.1.circle 0 ∧ (∀ x, p.1.sign x = q.1.sign (σ x)) ∧
      σ p.2 = q.2

instance (p q : Σ D : GaussDiagramB 1, Fin D.arrows) : Decidable (DashedGaussDiagram.Rel p q) := by
  unfold DashedGaussDiagram.Rel; infer_instance

/-- The type of Gauss diagrams with a dashed arrow: Gauss diagrams on one oriented circle in
which one of the arrows is marked as dashed.  Such a diagram is given by a cyclic word in the
ends of numbered arrows, with signs, and by the number of the dashed arrow; two of these give
the same Gauss diagram with a dashed arrow exactly if a renumbering of the arrows carries the
cyclic word, the signs and the dashed arrow of the first to those of the second. -/
def DashedGaussDiagram : Type :=
  Quot DashedGaussDiagram.Rel

namespace DashedGaussDiagram

/-- The Gauss diagram with a dashed arrow given by a cyclic word with numbered arrows and the
number `a` of the dashed arrow. -/
def mk (D : GaussDiagramB 1) (a : Fin D.arrows) : DashedGaussDiagram :=
  Quot.mk _ ⟨D, a⟩

/-- The Gauss diagram in which the dashed arrow has become an ordinary arrow, with the same end
points, direction and sign. -/
def solid : DashedGaussDiagram → CircleGaussDiagram :=
  Quot.lift (fun p => CircleGaussDiagram.ofDiagram p.1) fun p q h => by
    obtain ⟨σ, hc, hs, -⟩ := h
    refine Quot.sound ⟨1, σ, fun i => ?_, hs⟩
    rw [Subsingleton.elim i 0, hc]
    rfl

/-- The Gauss diagram without the dashed arrow and its two end points, all the rest being
unchanged. -/
def deleted : DashedGaussDiagram → CircleGaussDiagram :=
  Quot.lift (fun p => CircleGaussDiagram.ofDiagram (p.1.deleteArrow p.2)) fun p q h => by
    obtain ⟨D, a⟩ := p
    obtain ⟨D', a'⟩ := q
    obtain ⟨σ, hc, hs, ha⟩ := h
    change (D.circle 0).map (Prod.map σ id) = D'.circle 0 at hc
    change ∀ x, D.sign x = D'.sign (σ x) at hs
    change σ a = a' at ha
    have hσ : ∀ x : Fin D.arrows, x ≠ a ↔ σ x ≠ a' := fun x => by
      rw [← ha]
      exact σ.injective.ne_iff.symm
    let τ : Fin (D.arrows - 1) ≃ Fin (D'.arrows - 1) :=
      (skipEquiv a).trans ((σ.subtypeEquiv hσ).trans (skipEquiv a').symm)
    have hτ : ∀ j, skipArrow a' (τ j) = σ (skipArrow a j) := fun j =>
      congrArg Subtype.val ((skipEquiv a').apply_symm_apply (σ.subtypeEquiv hσ (skipEquiv a j)))
    have hpt : ∀ e : Fin D.arrows × Bool,
        (unskipEnd a e).map (Prod.map τ id) = unskipEnd a' (Prod.map σ id e) := fun e => by
      rcases e with ⟨x, b⟩
      by_cases hx : x = a
      · subst hx
        simp [unskipEnd, unskipArrow_self, ha]
      · obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (isSome_unskipArrow hx)
        have hj' : unskipArrow a' (σ x) = some (τ j) := by
          rw [unskipArrow_eq_some_iff, hτ, (unskipArrow_eq_some_iff a x j).1 hj]
        simp [unskipEnd, hj, hj']
    refine Quot.sound ⟨1, τ, fun i => ?_, fun j => ?_⟩
    · rw [Subsingleton.elim i 0]
      change (cycleFilterMap (unskipEnd a) (D.circle 0)).map (Prod.map τ id) =
        cycleFilterMap (unskipEnd a') (D'.circle 0)
      rw [← hc]
      induction D.circle 0 using Quotient.inductionOn' with
      | h l =>
        have hl : (l.filterMap (unskipEnd a)).map (Prod.map τ id) =
            (l.map (Prod.map σ id)).filterMap (unskipEnd a') := by
          rw [List.map_filterMap, List.filterMap_map]
          exact List.filterMap_congr fun e _ => hpt e
        exact congrArg Quotient.mk'' hl
    · exact (hs _).trans (congrArg D'.sign (hτ j).symm)

/-- The virtual Vassiliev skein relation: a Gauss diagram with a dashed arrow, that is, a Gauss
diagram on one oriented circle in which one of the arrows is marked as dashed, stands for the
formal integer combination of Gauss diagrams `solid - deleted`, the Gauss diagram in which the
dashed arrow is an ordinary arrow with the same end points, direction and sign, minus the Gauss
diagram from which the dashed arrow and its two end points are removed, everything else being
unchanged.

See more: cdm-vassiliev-book p.396
Convention: a Gauss diagram with a dashed arrow is recorded as in `CircleGaussDiagram`, by the cyclic word of the ends of its numbered arrows, with the number of the dashed arrow, up to renumbering. -/
noncomputable def resolve (G : DashedGaussDiagram) : CircleGaussDiagram →₀ ℤ :=
  Finsupp.single G.solid 1 - Finsupp.single G.deleted 1

end DashedGaussDiagram
