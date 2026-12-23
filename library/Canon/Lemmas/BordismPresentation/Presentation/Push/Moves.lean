/-
Changes of a 1-cell into an object by 1-cells before it, and the automorphisms they carry.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Planar.Loops
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Elements

/-!
# Moves

A move from `f : Y ⟶ X` to `f' : Y' ⟶ X` is a 1-cell `Y' ⟶ Y` with an isomorphism of its
composite with `f` and `f'`.  A move carries automorphisms of `f` to automorphisms of `f'`.
Moves compose, and two moves whose 1-cells are isomorphic compatibly with their isomorphisms
carry automorphisms alike.

## Main definitions

* `BordismPresentation.Push.Move`, `Move.pull`, `Move.comp`, `Move.Agrees`.

## Main results

* `Move.pull_comp`, `Move.Agrees.pull_eq`: composition and agreement.
-/

universe w v u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.Push

open MappingClass Planar

variable {B : Type u} [Bicategory.{w, v} B] {X Y Y' Y'' : B}

/-- A 1-cell before `f` with an isomorphism to `f'`. -/
structure Move (f : Y ⟶ X) (f' : Y' ⟶ X) where
  /-- The 1-cell. -/
  map : Y' ⟶ Y
  /-- The composite with `f` is `f'`. -/
  iso : map ≫ f ≅ f'

variable {f : Y ⟶ X} {f' : Y' ⟶ X} {f'' : Y'' ⟶ X}

namespace Move

/-- The automorphisms carried by a move. -/
def pull (μ : Move f f') : Aut f →* Aut f' :=
  (carryHom μ.iso).comp (beforeHom μ.map f)

@[simp]
theorem pull_hom (μ : Move f f') (x : Aut f) :
    (μ.pull x).hom = μ.iso.inv ≫ μ.map ◁ x.hom ≫ μ.iso.hom :=
  rfl

/-- Two moves one after the other. -/
def comp (μ : Move f f') (ν : Move f' f'') : Move f f'' where
  map := ν.map ≫ μ.map
  iso := α_ _ _ _ ≪≫ whiskerLeftIso _ μ.iso ≪≫ ν.iso

/-- The composite carries automorphisms by the two moves in turn. -/
theorem pull_comp (μ : Move f f') (ν : Move f' f'') (x : Aut f) :
    (μ.comp ν).pull x = ν.pull (μ.pull x) :=
  Iso.ext (by simp [comp])

/-- Two moves agree when their 1-cells are isomorphic compatibly with their isomorphisms. -/
def Agrees (μ ν : Move f f') : Prop :=
  ∃ θ : μ.map ≅ ν.map, μ.iso = whiskerRightIso θ f ≪≫ ν.iso

/-- Moves which agree carry automorphisms alike. -/
theorem Agrees.pull_eq {μ ν : Move f f'} (h : Agrees μ ν) : μ.pull = ν.pull := by
  obtain ⟨θ, hθ⟩ := h
  refine MonoidHom.ext fun x => Iso.ext ?_
  simp only [pull_hom, hθ, Iso.trans_inv, Iso.trans_hom, whiskerRightIso_inv,
    whiskerRightIso_hom, Category.assoc]
  rw [whisker_exchange_assoc, inv_hom_whiskerRight_assoc]

end Move

end BordismPresentation.Push
