import Canon.Lemmas.StableHomotopy.Additive

/-!
# The abelian groups of homotopy classes of maps of spectra

The sets `[X, Y] = ho S(X, Y)` of morphisms of the homotopy category of spectra are abelian
groups.  Every spectrum `Y` is weakly equivalent to the loop spectrum `Ω(Y ∧ S¹)` of its
suspension, and the sum of two classes is given by the concatenation of loops.

## Main definitions

* `SequentialSpectrum.homotopyClassesAddCommGroup A B`: the abelian group of morphisms `A ⟶ B`
  of `ho S`.
* `SequentialSpectrum.homotopyClassesAddCommGroup.add f g`: its sum, by the concatenation of
  loops.
-/

universe u

open CategoryTheory

namespace SequentialSpectrum

/-- The sum of two morphisms `f g : A ⟶ B` of the homotopy category of spectra. Let `Y` be the
spectrum underlying `B`, and let `η : Y → Ω(Y ∧ S¹)` be the map of spectra into the loops of the
suspension that sends a point `y` to the loop `u ↦ [y, u]`, a weak equivalence. The sum is the
composite of the pair `(f ≫ η, g ≫ η) : A ⟶ Ω(Y ∧ S¹) × Ω(Y ∧ S¹)`, the class of the
concatenation of loops `Ω(Y ∧ S¹) × Ω(Y ∧ S¹) → Ω(Y ∧ S¹)`, and the inverse of the class of
`η`. -/
noncomputable def homotopyClassesAddCommGroup.add {A B : HomotopyCategory.{u}} (f g : A ⟶ B) :
    A ⟶ B :=
  ((hoPair (f ≫ toHomotopyCategory.map (ofHo B).loopUnit)
      (g ≫ toHomotopyCategory.map (ofHo B).loopUnit) ≫
    toHomotopyCategory.map (loopMul (ofHo B).suspension)) ≫
      inv (toHomotopyCategory.map (ofHo B).loopUnit) :
    A ⟶ toHomotopyCategory.obj (ofHo B))

/-- The abelian group `[X, Y] = ho S(X, Y)` of homotopy classes of maps of spectra: the set of
morphisms `A ⟶ B` of the homotopy category of spectra is an abelian group. Let `Y` be the
spectrum underlying `B`, and let `η : Y → Ω(Y ∧ S¹)` be the map of spectra into the loops of the
suspension that sends a point `y` to the loop `u ↦ [y, u]`; it is a weak equivalence, so its
class is an isomorphism of `ho S`. The sum of `f` and `g` is the composite of the pair
`(f ≫ η, g ≫ η) : A ⟶ Ω(Y ∧ S¹) × Ω(Y ∧ S¹)`, the class of the concatenation of loops
`Ω(Y ∧ S¹) × Ω(Y ∧ S¹) → Ω(Y ∧ S¹)`, and the inverse of the class of `η`. The zero is the
morphism through the point spectrum, mapped to the constant loops, followed by the inverse of
the class of `η`; the opposite of `f` is `f ≫ η` followed by the class of the reversal of loops
and the inverse of the class of `η`. These are the groups of morphisms of the only structure of
preadditive category on `ho S`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.40
Convention: the source names the abelian group without its sum; the sum is taken to be the concatenation of loops under the isomorphism of `Y` with `Ω(Y ∧ S¹)` in `ho S`. -/
noncomputable instance homotopyClassesAddCommGroup (A B : HomotopyCategory.{u}) :
    AddCommGroup (A ⟶ B) :=
  { @AddGroup.ofRightAxioms (A ⟶ B) ⟨homotopyClassesAddCommGroup.add⟩
      ⟨fun f => (hoNeg (ofHo B) f : A ⟶ toHomotopyCategory.obj (ofHo B))⟩
      ⟨(hoZero A (ofHo B) : A ⟶ toHomotopyCategory.obj (ofHo B))⟩
      (hoAdd_assoc (ofHo B)) (hoAdd_zero (ofHo B)) (hoAdd_neg (ofHo B)) with
    add_comm := hoAdd_comm (ofHo B) }

end SequentialSpectrum
