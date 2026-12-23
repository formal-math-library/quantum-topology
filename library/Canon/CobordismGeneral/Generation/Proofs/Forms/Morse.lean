import Canon.CobordismGeneral.Generation.Proofs.Forms.MorseForms
import Canon.CobordismGeneral.Sites.Proofs.Patches.Basic
import Canon.CobordismGeneral.Generation.Proofs.Slopes.Rows
import Canon.CobordismLow.DimensionTwo.Proofs.Small.Narrow

/-!
# The Morse form of a part

A part has the Morse form of index `k` when it has a patch in which the last time is a function on
all of the coordinates whose second derivatives are negative on the first `k` coordinates and
positive on the others and, for `k` at most the number of lower times, the times of the rows are
the first `k` coordinates.  Nothing is asked of the other times and of the frames, so a piece of
a part with the form has it again.

## Main definitions

* `CobordismGeneral.Generation.IsMorseForm k M W`.
* `CobordismGeneral.Generation.morseFormPart n k`: the form as a condition on parts of labelled
  bordisms.

## Main results

* `CobordismGeneral.Generation.IsMorseForm.restrict`, `IsMorseForm.piece`.
* `CobordismGeneral.Generation.morseFormPart_mono`, `morseFormPart_univ`.
-/

open CategoryTheory Set Filter Canon Canon.Bordism CobordismLow
open CobordismGeneral.Sites (IsPatchOf)
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Generation

variable {n l k : ℕ}

/-- The Morse form of index `k`: a patch in which the last time has second derivatives negative
on the first `k` coordinates and positive on the others, with these coordinates as the times of
the rows. -/
def IsMorseForm (k : ℕ) (M W : Set (Point (n + 1) l)) : Prop :=
  ∃ (N : ℕ) (dom : Set (Coord (n + 1) × Canon.TopologicalSimplex l))
    (φ : Coord (n + 1) × Canon.TopologicalSimplex l → (Fin N → ℝ) × Coord (n + 1))
    (F : Coord (n + 1) × Canon.TopologicalSimplex l → ℝ),
    IsPatchOf M W dom φ ∧ IsSmoothAlongFibres F univ ∧
      (∀ q, fibreDeriv (fibreDeriv F) q ∈ morseForms k) ∧
      ∀ q ∈ dom, (φ q).2 (Fin.last n) = F q ∧
        ∀ (h : k ≤ n) (i : Fin k), (φ q).2 (rowDir i) = q.1 (i.castLE (h.trans n.le_succ))

/-- A Morse form restricts to an open part of its part. -/
theorem IsMorseForm.restrict {M W W' : Set (Point (n + 1) l)} (h : IsMorseForm k M W)
    (hW : IsOpen W') (hle : W' ∩ M ⊆ W) : IsMorseForm k M W' := by
  obtain ⟨N, dom, φ, F, hφ, hF, hB, ht⟩ := h
  exact ⟨N, _, φ, F, hφ.restrict hW hle, hF, hB, fun q hq ↦ ht q hq.1⟩

variable {D : FieldType (n + 1)} {i m m' : ℕ} {k₀ k' : Fin (n + 1) → ℕ} {a b : SimplexCategory}
  {σ : StructuredFamily (fieldStructure D) m k₀ a} {τ : StructuredFamily (fieldStructure D) m' k' b}
  {u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}
  {W : Set (Point (n + 1) a.len)}

/-- A piece of a part with a Morse form has that form. -/
theorem IsMorseForm.piece (h : IsMorseForm k σ.family.total W) (hτ : Stage.IsPiece i σ τ u) :
    IsMorseForm k τ.family.total
      ((fun q : Point (n + 1) b.len ↦ ((q.1, u q.2) : Point (n + 1) a.len)) ⁻¹' W) := by
  obtain ⟨N, dom, φ, F, hφ, hF, hB, ht⟩ := h
  exact ⟨N, _, _, fun q ↦ F (q.1, u q.2), hφ.piece hτ,
    (hF.pullback u.continuous).mono fun _ _ ↦ trivial, fun q ↦ hB (q.1, u q.2),
    fun q hq ↦ ht _ hq.1⟩

/-- The parts with the Morse form of index `k`. -/
def morseFormPart (n k : ℕ) : Tower.PartProperty (labelType (n + 1)) :=
  fun _ _ _ σ W ↦ IsMorseForm k σ.family.total W

variable (σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ a)

/-- A Morse form passes to smaller open sets. -/
theorem morseFormPart_mono (W W' : Set (Point (n + 1) a.len)) (hW' : IsOpen W') (hle : W' ⊆ W)
    (h : morseFormPart n k σ W) : morseFormPart n k σ W' :=
  IsMorseForm.restrict h hW' (inter_subset_left.trans hle)

/-- A Morse form on a set containing the family is one on everything. -/
theorem morseFormPart_univ (W : Set (Point (n + 1) a.len)) (hW : σ.family.total ⊆ W)
    (h : morseFormPart n k σ W) : morseFormPart n k σ univ :=
  IsMorseForm.restrict h isOpen_univ (inter_subset_right.trans hW)

end CobordismGeneral.Generation
