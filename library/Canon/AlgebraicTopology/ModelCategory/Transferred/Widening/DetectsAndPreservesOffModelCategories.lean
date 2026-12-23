import Canon.AlgebraicTopology.ModelCategory.Transferred
import Mathlib.CategoryTheory.Category.Preorder

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace DetectsAndPreservesWidening

/-- The poset `ℕ` with the isomorphisms as weak equivalences.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 4.1.5.

Catalogue: ht-def-a-functor-detects-and-preserves-weak-equivalences-of-a-subca. -/
@[instance_reducible]
def natIsoWeakEquivalences : CategoryWithWeakEquivalences ℕ := ⟨isomorphisms _⟩

attribute [local instance] natIsoWeakEquivalences

/-- The shift `n ↦ n + 1` of the poset `ℕ`, as a functor.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 4.1.5.

Catalogue: ht-def-a-functor-detects-and-preserves-weak-equivalences-of-a-subca. -/
def shift : ℕ ⥤ ℕ :=
  Monotone.functor (f := fun n => n + 1) fun _ _ h => Nat.add_le_add_right h 1

/-- The weak equivalences of `ℕ` here are not all maps: `0 ⟶ 1` is not one. So the witness
below is not the degenerate one where every map is a weak equivalence.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 4.1.5.
Catalogue: ht-def-a-functor-detects-and-preserves-weak-equivalences-of-a-subca. -/
theorem not_weakEquivalences_zero_one :
    ¬ weakEquivalences ℕ (homOfLE (Nat.zero_le 1)) := by
  intro h
  have : IsIso (homOfLE (Nat.zero_le 1)) := h
  have h10 : 1 ≤ 0 := leOfHom (inv (homOfLE (Nat.zero_le 1)))
  omega

/-- The declaration holds at this instance: the shift of `ℕ` detects and preserves the weak
equivalences (the isomorphisms) of the full subcategory on all objects.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 4.1.5.
Catalogue: ht-def-a-functor-detects-and-preserves-weak-equivalences-of-a-subca. -/
theorem shift_detectsAndPreservesWeakEquivalencesOn :
    shift.DetectsAndPreservesWeakEquivalencesOn ⊤ := by
  intro X Y _ _ f
  change IsIso f ↔ IsIso (shift.map f)
  constructor
  · intro _
    infer_instance
  · intro hf
    have : IsIso (shift.map f) := hf
    have h1 := leOfHom (inv (shift.map f))
    change Y + 1 ≤ X + 1 at h1
    have h2 : X ≤ Y := leOfHom f
    obtain rfl : X = Y := by omega
    rw [Subsingleton.elim f (𝟙 X)]
    infer_instance

/-- The source's standing assumption fails at this instance: `ℕ` admits no model structure
(whatever its weak equivalences), since a model category has finite limits, hence a terminal
object, and `ℕ` has no greatest element.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 4.1.5.
Catalogue: ht-def-a-functor-detects-and-preserves-weak-equivalences-of-a-subca. -/
theorem not_nonempty_modelCategory_nat : ¬ Nonempty (ModelCategory ℕ) := by
  rintro ⟨M⟩
  have : HasFiniteLimits ℕ := M.cm1a
  have h := leOfHom (terminal.from ((⊤_ ℕ) + 1))
  omega

end DetectsAndPreservesWidening
