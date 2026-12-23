import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Deformation

/-!
# Deformations which fix a set of parameters, and induction along them

A deformation fixes a set of parameters when it keeps there every property which the family has,
that is when its members there do not move.  Such deformations concatenate, so a finite induction
in which each step is one of them ends in one.

## Main definitions

* `CobordismLow.Tower.Deformation.FixesOver`: no member over the set moves.

## Main results

* `CobordismLow.Tower.exists_deformation_refl`: the constant deformation.
* `CobordismLow.Tower.exists_fixesOver_induction`: induction along deformations fixing a set.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism
open CobordismLow.DimensionOne (pullField pullField_pullField)
open CobordismLow.Generic (atParam)
open scoped unitInterval

noncomputable section

namespace CobordismLow.Tower

variable {n m : ℕ} {k : Fin n → ℕ} {b : SimplexCategory} {D : FieldType n}
  {x y z : StructuredFamily (fieldStructure D) m k b}

/-- The members over a set of parameters do not move: every property which they have is kept. -/
def Deformation.FixesOver (G : Deformation x y) (S : Set (TopologicalSimplex b.len)) : Prop :=
  ∀ s ∈ S, ∀ Q, Q (atParam x s) → G.KeepsOver Q {s}

/-- A property of the members over a fixed set is kept. -/
theorem Deformation.FixesOver.keepsOver {G : Deformation x y}
    {S : Set (TopologicalSimplex b.len)} (h : G.FixesOver S)
    {Q : StructuredFamily (fieldStructure D) m k ⦋0⦌ → Prop} (hQ : ∀ s ∈ S, Q (atParam x s)) :
    G.KeepsOver Q S :=
  fun s hs r ↦ h s hs Q (hQ s hs) s rfl r

/-- Over a fixed set the last members are the first ones. -/
theorem Deformation.FixesOver.atParam_eq {G : Deformation x y}
    {S : Set (TopologicalSimplex b.len)} (h : G.FixesOver S) {s : TopologicalSimplex b.len}
    (hs : s ∈ S) : atParam y s = atParam x s :=
  (G.member_one s).symm.trans (h s hs (· = atParam x s) rfl s rfl 1)

/-- The constant deformation fixes everything. -/
theorem exists_deformation_refl (x : StructuredFamily (fieldStructure D) m k b) :
    ∃ G : Deformation x x, G.FixesOver univ :=
  ⟨⟨fun _ u _ ↦ pullField u x, fun u _ v ↦ pullField_pullField v u x, fun _ _ _ ↦ rfl,
    fun _ _ _ ↦ rfl⟩, fun s _ Q hQ t ht r ↦ by
      obtain rfl : t = s := ht
      exact hQ⟩

/-- Deformations fixing a set concatenate to one fixing it. -/
theorem exists_concatenation_fixesOver (G : Deformation x y) (H : Deformation y z)
    {S : Set (TopologicalSimplex b.len)} (hG : G.FixesOver S) (hH : H.FixesOver S) :
    ∃ K : Deformation x z, K.FixesOver S := by
  obtain ⟨K, hK⟩ := exists_concatenation G H
  exact ⟨K, fun s hs Q hQ ↦ hK Q {s} (hG s hs Q hQ) (hH s hs Q (hG.atParam_eq hs ▸ hQ))⟩

/-- **Induction.** When a count of what is left to do can be lowered by a deformation fixing a
set, some deformation fixing it ends where nothing is left. -/
theorem exists_fixesOver_induction {S : Set (TopologicalSimplex b.len)}
    {P : ℕ → StructuredFamily (fieldStructure D) m k b → Prop}
    (hstep : ∀ j x, P (j + 1) x → ∃ (y : _) (G : Deformation x y), G.FixesOver S ∧ P j y) :
    ∀ j x, P j x → ∃ (y : _) (G : Deformation x y), G.FixesOver S ∧ P 0 y := by
  intro j
  induction j with
  | zero =>
    intro x h
    obtain ⟨G, hG⟩ := exists_deformation_refl x
    exact ⟨x, G, fun s _ ↦ hG s trivial, h⟩
  | succ j ih =>
    intro x h
    obtain ⟨y, G, hG, hy⟩ := hstep j x h
    obtain ⟨z, H, hH, hz⟩ := ih y hy
    obtain ⟨K, hK⟩ := exists_concatenation_fixesOver G H hG hH
    exact ⟨z, K, hK, hz⟩

end CobordismLow.Tower
