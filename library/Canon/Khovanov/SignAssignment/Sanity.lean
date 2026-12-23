/-
Tests for sign assignments on the cube of smoothings.
-/
import Canon.Khovanov.SignAssignment
import Canon.Lemmas.Khovanov.CubeCommutes
import Canon.Lemmas.Khovanov.CubeGauge
import Canon.Diagram.Witnesses.Standard
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Tests for sign assignments

The signs of Khovanov's complex, and the same signs for every other order of the crossings, are
sign assignments, and so are their negatives and their products with signs of the states; these
products are all of them, so a sign assignment is Khovanov's sign up to signs of the basis.  The
constant sign is one exactly when there is no square, that is, for at most one crossing; a family
with a value other than `1` and `-1` is none.
-/

namespace KhovanovB

namespace SignAssignmentSanity

open Diagram

variable (D : PD)

/-- Example. The signs of Khovanov's complex are a sign assignment. -/
theorem isSignAssignment_edgeSign : IsSignAssignment D edgeSign :=
  ⟨fun _ _ => neg_one_pow_eq_or ℤ _, fun s _ _ hne hc hc' =>
    CubeCommutes.edgeSign_antisymm s hne hc hc'⟩

/-- Example. For every order of the crossings the signs that count the crossings which come
before the changed one and carry the 1-smoothing are a sign assignment. -/
theorem isSignAssignment_order (e : Equiv.Perm D.Crossing) :
    IsSignAssignment D fun s c =>
      (-1) ^ (Finset.univ.filter fun k => e k < e c ∧ s k = true).card := by
  have key : ∀ (s : D.State) (c : D.Crossing),
      (-1 : ℤ) ^ (Finset.univ.filter fun k => e k < e c ∧ s k = true).card =
        edgeSign (s ∘ e.symm : D.State) (e c) := by
    intro s c
    unfold edgeSign
    congr 1
    refine Finset.card_equiv e fun k => ?_
    simp
  refine ⟨fun s c => neg_one_pow_eq_or ℤ _, fun s c c' hne hc hc' => ?_⟩
  have hup : ∀ (a : D.Crossing), (Function.update s a true ∘ e.symm : D.State) =
      Function.update (s ∘ e.symm : D.State) (e a) true := fun a =>
    (Function.update_comp_equiv s e.symm a true).trans (by rw [Equiv.symm_symm])
  simp only [key, hup]
  exact CubeCommutes.edgeSign_antisymm _ (fun h => hne (e.injective h)) (by simp [hc])
    (by simp [hc'])

/-- Property. The negative of a sign assignment is a sign assignment. -/
theorem neg_isSignAssignment {σ : D.State → D.Crossing → ℤ} (h : IsSignAssignment D σ) :
    IsSignAssignment D fun s c => -σ s c := by
  refine ⟨fun s c => ?_, fun s c c' hne hc hc' => ?_⟩
  · rcases h.1 s c with h1 | h1 <;> simp [h1]
  · simpa using h.2 s c c' hne hc hc'

/-- Property. Signs `η` of the states change a sign assignment into a sign assignment: the edge
from `s` to `s'` gets the sign multiplied by `η s * η s'`. -/
theorem gauge_isSignAssignment {σ : D.State → D.Crossing → ℤ} (h : IsSignAssignment D σ)
    (η : D.State → ℤ) (hη : ∀ s, η s = 1 ∨ η s = -1) :
    IsSignAssignment D fun s c => η s * σ s c * η (Function.update s c true) := by
  refine ⟨fun s c => ?_, fun s c c' hne hc hc' => ?_⟩
  · rcases hη s with h1 | h1 <;> rcases h.1 s c with h2 | h2 <;>
      rcases hη (Function.update s c true) with h3 | h3 <;> simp [h1, h2, h3]
  · simp only [Function.update_comm hne]
    have h0 := h.2 s c c' hne hc hc'
    have sq : ∀ s, η s * η s = 1 := fun s => by rcases hη s with h | h <;> simp [h]
    linear_combination (η s * η (Function.update (Function.update s c' true) c true)) * h0 +
      (η s * η (Function.update (Function.update s c' true) c true) * σ s c *
        σ (Function.update s c true) c') * sq (Function.update s c true) +
      (η s * η (Function.update (Function.update s c' true) c true) * σ s c' *
        σ (Function.update s c' true) c) * sq (Function.update s c' true)

/-- Give-back. The sign assignments are the families `(-1)^ε` of the mod two 1-cochains `ε` of the
cube whose coboundary is `1` on every square. -/
theorem isSignAssignment_iff_cochain (σ : D.State → D.Crossing → ℤ) :
    IsSignAssignment D σ ↔ ∃ ε : D.State → D.Crossing → ZMod 2,
      (∀ s c, σ s c = (-1) ^ (ε s c).val) ∧
        ∀ s c c', c ≠ c' → s c = false → s c' = false →
          ε s c + ε (Function.update s c true) c' + ε s c' + ε (Function.update s c' true) c = 1 := by
  constructor
  · intro h
    refine ⟨fun s c => if σ s c = 1 then 0 else 1, fun s c => ?_, fun s c c' hne hc hc' => ?_⟩
    · rcases h.1 s c with h' | h' <;> simp [h', ZMod.val_one]
    · have e := h.2 s c c' hne hc hc'
      rcases h.1 s c with h₁ | h₁ <;>
        rcases h.1 (Function.update s c true) c' with h₂ | h₂ <;>
        rcases h.1 s c' with h₃ | h₃ <;>
        rcases h.1 (Function.update s c' true) c with h₄ | h₄ <;>
        simp [h₁, h₂, h₃, h₄] at e ⊢ <;> decide
  · rintro ⟨ε, hσ, hε⟩
    refine ⟨fun s c => (hσ s c).symm ▸ neg_one_pow_eq_or ℤ _, fun s c c' hne hc hc' => ?_⟩
    have key : ∀ a b u v : ZMod 2, a + b + u + v = 1 →
        ((-1 : ℤ) ^ a.val * (-1) ^ b.val = -((-1) ^ u.val * (-1) ^ v.val)) := by decide
    simpa [hσ] using key _ _ _ _ (hε s c c' hne hc hc')

/-- Value. On three crossings the standard assignment `edgeSign` is `-1` exactly on the edges
`100 → 110`, `100 → 101`, `010 → 011` and `101 → 111`. -/
theorem edgeSign_three :
    ∀ (s : Fin 3 → Bool) (c : Fin 3), s c = false →
      (edgeSign (D := Diagram.Example.trefoilLeft) s c = -1 ↔
        (s, c) ∈ [(![true, false, false], (1 : Fin 3)), (![true, false, false], 2),
          (![false, true, false], 2), (![true, false, true], 1)]) := by
  simp only [edgeSign]
  decide

/-- Uniqueness. A family of signs is a sign assignment exactly when its values are `1` or `-1`
and on the edges it is Khovanov's sign `edgeSign` changed by signs `η` of the states at the two
ends. -/
theorem isSignAssignment_iff_gauge (σ : D.State → D.Crossing → ℤ) :
    IsSignAssignment D σ ↔ (∀ s c, σ s c = 1 ∨ σ s c = -1) ∧
      ∃ η : D.State → ℤ, (∀ s, η s = 1 ∨ η s = -1) ∧
        ∀ s c, s c = false → σ s c = η s * edgeSign s c * η (Function.update s c true) := by
  constructor
  · intro h
    obtain ⟨η, hη, hg⟩ := CubeGauge.exists_gauge σ
      (fun s c => by rcases h.1 s c with h1 | h1 <;> simp [h1]) h.2
    exact ⟨h.1, η, fun s => mul_self_eq_one_iff.mp (hη s), hg⟩
  · rintro ⟨h1, η, hη, hg⟩
    have hG := (gauge_isSignAssignment D (isSignAssignment_edgeSign D) η hη).2
    refine ⟨h1, fun s c c' hne hc hc' => ?_⟩
    rw [hg s c hc, hg s c' hc', hg _ c' (by rwa [Function.update_of_ne hne.symm]),
      hg _ c (by rwa [Function.update_of_ne hne])]
    exact hG s c c' hne hc hc'

/-- Non-example. The constant sign `1` is no sign assignment on the two-crossing diagram of the
Hopf link: its square commutes. -/
theorem not_isSignAssignment_one :
    ¬ IsSignAssignment Diagram.Example.hopf fun _ _ => 1 := fun h =>
  absurd (h.2 (fun _ => false) (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one rfl rfl) (by decide)

/-- Example. On a diagram with one crossing the cube has no square, and the constant sign `1` is
a sign assignment. -/
theorem isSignAssignment_one_kink : IsSignAssignment Diagram.Example.kink fun _ _ => 1 :=
  ⟨fun _ _ => Or.inl rfl, fun _ c c' hne _ _ =>
    absurd (@Subsingleton.elim (Fin 1) _ c c') hne⟩

/-- Non-example. The signs have to be `1` or `-1`: zero on every edge is no sign assignment,
although every square anticommutes. -/
theorem not_isSignAssignment_zero :
    ¬ IsSignAssignment Diagram.Example.hopf fun _ _ => 0 := fun h => by
  rcases h.1 (fun _ => false) (0 : Fin 2) with h | h <;> simp at h

/-- Non-example. The sign `-1` to the number of all 1-smoothed crossings is constant on each
square's first and second edges, so it is no sign assignment. -/
theorem not_isSignAssignment_height : ¬ IsSignAssignment Diagram.Example.hopf fun s _ =>
    (-1) ^ (Finset.univ.filter fun k => s k = true).card := fun h =>
  absurd (h.2 (fun _ => false) (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one rfl rfl) (by decide)

/-- Non-example. A sign is asked for also at a pair that is no edge: values `1` on the edges
and `0` elsewhere are no sign assignment. -/
theorem not_isSignAssignment_offEdge :
    ¬ IsSignAssignment Diagram.Example.kink fun s c => if s c then 0 else 1 := fun h => by
  rcases h.1 (fun _ => true) (0 : Fin 1) with h | h <;> simp at h

end SignAssignmentSanity

end KhovanovB
