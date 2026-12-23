/-
A closed braid on three strands that is a knot and is not isotopic to its reverse.
-/
import Canon.Lemmas.Diagram.CodeLink
import Canon.Lemmas.Supplements.ReversedBraid

/-!
# A knot that is not isotopic to its reverse

The closure of the braid `σ₀⁻⁴ σ₁ σ₀⁻² σ₁ σ₀⁻¹ σ₁` on three strands is a knot.  Half a turn in the
plane carries its closure diagram to the closure diagram of the word read backwards with the two
generators exchanged, and the strands that ran down the braid then run up.  The colourings of the
diagram by a quandle, directed one way or the other, are therefore the triples that the one word or
the other word fixes.  For a quandle on the Heisenberg group modulo `3` these are `729` and `81`
triples, so that the knot is not isotopic to its reverse.

## Main results

* `Braid.NonReversible.not_isDiagramOf_upwardOrientation`: the closure diagram directed down the
  braid and the closure diagram directed up the braid are not diagrams of one link.
* `Braid.NonReversible.not_isotopicB_reverse`: a closed braid of the word is not isotopic to its
  reverse.
* `Braid.NonReversible.exists_isClosedBraid`: the word has a closed braid with one component.
-/

open scoped Manifold Quandles
open Diagram Published3

namespace Braid.NonReversible

/-! ### A quandle on the Heisenberg group -/

/-- The elements of the Heisenberg group modulo `3`. -/
@[ext]
structure Colour where
  /-- The first coordinate. -/
  a : ZMod 3
  /-- The second coordinate. -/
  b : ZMod 3
  /-- The central coordinate. -/
  c : ZMod 3
deriving DecidableEq, Fintype

/-- The quandle of the Heisenberg group for the automorphism `(a, b, c) ↦ (a + b, a, -c)`, in which
`x` moves `y` to the product of `x` and the image of `x⁻¹ y`. -/
instance : Quandle Colour where
  act x y := ⟨y.a + y.b - x.b, y.a - x.a + x.b, 2 * x.c - y.c + (x.a * y.b - x.b * y.a) +
    (x.a * (y.a - x.a) - x.b * (y.a - x.a + (y.b - x.b)))⟩
  invAct x y := ⟨y.b - x.b + x.a, y.a - x.a - y.b + 2 * x.b, 2 * x.c - y.c +
    (x.a * y.b - x.b * y.a) + (x.a * (y.a - x.a - (y.b - x.b)) - x.b * (y.b - x.b))⟩
  self_distrib {x y z} := by ext <;> simp <;> ring
  left_inv x y := by ext <;> simp <;> ring
  right_inv x y := by ext <;> simp <;> ring
  fix {x} := by ext <;> simp; ring

/-- Multiplication from the left by an element of the Heisenberg group. -/
def translate (h : Colour) : Colour ≃ Colour where
  toFun x := ⟨h.a + x.a, h.b + x.b, h.c + x.c + (h.a * x.b - h.b * x.a)⟩
  invFun x := ⟨x.a - h.a, x.b - h.b, x.c - h.c - (h.a * x.b - h.b * x.a)⟩
  left_inv x := by ext <;> simp; ring
  right_inv x := by ext <;> simp; ring

theorem translate_act (h x y : Colour) : translate h (x ◃ y) = translate h x ◃ translate h y := by
  ext <;> simp [translate, Shelf.act] <;> ring

variable {n : ℕ}

theorem hurwitzMove_translate (h : Colour) (i : Fin (n - 1)) (x : Fin n → Colour) :
    hurwitzMove Colour i (translate h ∘ x) = translate h ∘ hurwitzMove Colour i x := by
  funext k
  simp only [hurwitzMove, Equiv.coe_fn_mk, Function.comp_apply]
  split_ifs <;> simp only [translate_act]

/-- The Hurwitz moves of a word respect the multiplication from the left. -/
theorem levelTuple_translate (h : Colour) (w : List (Fin (n - 1) × Bool)) (x : Fin n → Colour) :
    levelTuple w (translate h ∘ x) 0 = translate h ∘ levelTuple w x 0 := by
  unfold levelTuple
  rw [List.drop_zero]
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
    cases a.2
    · rw [cond_false, Equiv.Perm.inv_eq_iff_eq, hurwitzMove_translate, Equiv.Perm.inv_def,
        Equiv.apply_symm_apply]
    · exact hurwitzMove_translate h a.1 _

/-- A triple of elements is its first entry times a triple that starts with the unit. -/
def tripleEquiv : Colour × Colour × Colour ≃ (Fin 3 → Colour) where
  toFun q := translate q.1 ∘ ![⟨0, 0, 0⟩, q.2.1, q.2.2]
  invFun x := (x 0, (translate (x 0)).symm (x 1), (translate (x 0)).symm (x 2))
  left_inv q := by
    have h : translate q.1 ⟨0, 0, 0⟩ = q.1 := by ext <;> simp [translate]
    simp [h]
  right_inv x := by
    funext k
    fin_cases k
    · ext <;> simp [translate]
    · simp
    · simp

/-- The pairs that form a fixed triple together with the unit. -/
def fixedPairs (w : List (Fin (3 - 1) × Bool)) : Finset (Colour × Colour) :=
  Finset.univ.filter fun p => levelTuple w ![⟨0, 0, 0⟩, p.1, p.2] 0 = ![⟨0, 0, 0⟩, p.1, p.2]

/-- Fixed triples are counted by those that start with the unit. -/
theorem natCard_fixedTriples (w : List (Fin (3 - 1) × Bool)) :
    Nat.card {x : Fin 3 → Colour //
        hurwitzAction 3 Colour (BraidGroup.mk 3 (FreeGroup.mk w)) x = x} =
      Nat.card Colour * (fixedPairs w).card := by
  have h (q : Colour × Colour × Colour) : q.2 ∈ fixedPairs w ↔ hurwitzAction 3 Colour
      (BraidGroup.mk 3 (FreeGroup.mk w)) (tripleEquiv q) = tripleEquiv q := by
    rw [← levelTuple_zero, fixedPairs, Finset.mem_filter]
    show _ ↔ levelTuple w (translate q.1 ∘ _) 0 = translate q.1 ∘ _
    rw [levelTuple_translate]
    exact ⟨fun h => congrArg _ h.2,
      fun h => ⟨Finset.mem_univ _, (translate q.1).injective.comp_left h⟩⟩
  rw [← Nat.card_eq_finsetCard, ← Nat.card_prod, ← Nat.card_congr (tripleEquiv.subtypeEquiv h)]
  exact Nat.card_congr
    { toFun := fun q => (q.1.1, ⟨q.1.2, q.2⟩)
      invFun := fun q => ⟨(q.1, q.2.1), q.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-! ### The knot -/

/-- The word `σ₀⁻⁴ σ₁ σ₀⁻² σ₁ σ₀⁻¹ σ₁`. -/
def word : List (Fin (3 - 1) × Bool) :=
  [(0, false), (0, false), (0, false), (0, false), (1, true), (0, false), (0, false), (1, true),
    (0, false), (1, true)]

/-- The word read backwards, with the two generators exchanged. -/
def turnedWord : List (Fin (3 - 1) × Bool) :=
  [(0, true), (1, false), (0, true), (1, false), (1, false), (0, true), (1, false), (1, false),
    (1, false), (1, false)]

/-- Half a turn in the plane carries the closure diagram of the one word to that of the other, and
the strands that run down the one braid run up the other. -/
theorem isoCarrying_turnedWord :
    PD.IsoCarrying (closureDiagram word) (closureDiagram turnedWord) (closureOrientation word).out
      (upwardOrientation turnedWord).out :=
  ⟨by decide +kernel, Fin.revPerm (n := 10), fun _ => 2, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- The two words fix different numbers of triples. -/
theorem natCard_fixedTriples_ne :
    Nat.card {x : Fin 3 → Colour //
        hurwitzAction 3 Colour (BraidGroup.mk 3 (FreeGroup.mk word)) x = x} ≠
      Nat.card {x : Fin 3 → Colour //
        hurwitzAction 3 Colour (BraidGroup.mk 3 (FreeGroup.mk turnedWord)) x = x} := by
  rw [natCard_fixedTriples, natCard_fixedTriples, Nat.card_eq_fintype_card]
  decide +kernel

variable {m : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- **The closure diagram does not fit both directions.**  The closure diagram of the word, directed
down the braid, and the same diagram directed up the braid are not diagrams of one link. -/
theorem not_isDiagramOf_upwardOrientation
    (h : (closureDiagram word).IsDiagramOf (closureOrientation word) L) :
    ¬ (closureDiagram word).IsDiagramOf (upwardOrientation word) L := fun h' => by
  have h1 := Supplements.natCard_quandleColouring_eq (X := Colour) h'
    (h.of_isoCarrying isoCarrying_turnedWord)
  rw [Nat.card_congr (quandleColouringEquiv Colour _),
    Nat.card_congr (quandleColouringEquiv Colour _)] at h1
  exact natCard_fixedTriples_ne h1

/-- **The knot is not isotopic to its reverse.** -/
theorem not_isotopicB_reverse (h : IsClosedBraid word L) : ¬ L.IsotopicB L.reverse := fun hL =>
  not_isDiagramOf_upwardOrientation h.isDiagramOf
    ((h.isDiagramOf.reverse fun _ => rfl).of_isotopic hL.symm)

/-- The closure of the word is a knot. -/
theorem exists_isClosedBraid :
    ∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsClosedBraid word K := by
  refine ⟨_, ClosedBraid.isClosedBraid_closedBraid word (fun _ => 0) fun k => ⟨0, ?_, fun c _ =>
    Subsingleton.elim _ _⟩⟩
  revert k
  decide +kernel

end Braid.NonReversible
