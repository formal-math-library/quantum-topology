import Canon.CategoryTheory.Presentable.DGCategory.TensorProduct
import Canon.Lemmas.ComplementaryLemmas.NerveMonoidal.Composite
import Canon.Lemmas.ComplementaryLemmas.NerveMonoidal.Coproduct
import Canon.Lemmas.ComplementaryLemmas.NerveMonoidal.Data
import Canon.Lemmas.ComplementaryLemmas.NerveMonoidal.Pairs
import Canon.Lemmas.ComplementaryLemmas.NerveMonoidal.PointedSets
import Canon.Lemmas.SSet.NerveZeroVertex

/-!
# Tests for cocartesian monoidal structures

On the nerve of a monoidal category the notion is the classical one: the unit is initial and the
canonical maps make the tensor product the coproduct.  Disjoint unions of sets give an example.

The pointed sets that are trivial or countably infinite have a monoidal structure by the product.
There the unit is initial and the product of two of them is a coproduct by some maps, but not by
the canonical ones, so the structure is not cocartesian.
-/

namespace ComplementaryLemmas.CocartesianSanity

universe u

open CategoryTheory MonoidalCategory Limits SSet NerveMonoidal

section Nerve

variable {D : Type u} [Category.{0} D] [MonoidalCategory D] (x y : D)

/-- The condition on the canonical map from the left factor, in a nerve. -/
theorem isComposite_left_iff (g : 𝟙_ D ⟶ y) (i : x ⟶ x ⊗ y) : IsComposite
      ((nerveMonoidalData D).rightUnitor.component (ComposableArrows.mk₀ x)).edge
      (ComposableArrows.mk₁ i) (((nerveMonoidalData D).tensorLeft (ComposableArrows.mk₀ x)).app _
        (nerve.edgeMk g).edge) ↔ (ρ_ x).hom ≫ i = x ◁ g := by
  rw [← exists_triangle_iff, ← nerveRightUnitor_component, ← tensorLeft_mk₁]
  rfl

/-- The condition on the canonical map from the right factor, in a nerve. -/
theorem isComposite_right_iff (f : 𝟙_ D ⟶ x) (j : y ⟶ x ⊗ y) : IsComposite
      ((nerveMonoidalData D).leftUnitor.component (ComposableArrows.mk₀ y)).edge
      (ComposableArrows.mk₁ j) (((nerveMonoidalData D).tensorRight (ComposableArrows.mk₀ y)).app _
        (nerve.edgeMk f).edge) ↔ (λ_ y).hom ≫ j = f ▷ y := by
  rw [← exists_triangle_iff, ← nerveLeftUnitor_component, ← tensorRight_mk₁]
  rfl

end Nerve

/-- The monoidal structure of the nerve of a monoidal category is cocartesian exactly when the
unit is initial and the canonical maps from any two objects to their tensor product make it their
coproduct. -/
theorem isCocartesian_nerve_iff (D : Type u) [Category.{0} D] [MonoidalCategory D] :
    (nerveMonoidalData D).IsCocartesian ↔ Nonempty (IsInitial (𝟙_ D)) ∧
      ∀ (x y : D) (f : 𝟙_ D ⟶ x) (g : 𝟙_ D ⟶ y), ∃ (i : x ⟶ x ⊗ y) (j : y ⟶ x ⊗ y),
        (ρ_ x).hom ≫ i = x ◁ g ∧ (λ_ y).hom ≫ j = f ▷ y ∧
          Nonempty (IsColimit (BinaryCofan.mk i j)) := by
  have hu : IsHomInitial (nerve D) (nerveMonoidalData D).unit ↔ Nonempty (IsInitial (𝟙_ D)) :=
    isHomInitial_nerve_iff_isInitial _
  refine and_congr hu ⟨fun H x y f g => ?_, fun H x y f g => ?_⟩
  · obtain ⟨c, hc, hi, hj⟩ := H (ComposableArrows.mk₀ x) (ComposableArrows.mk₀ y)
      (nerve.edgeMk f) (nerve.edgeMk g)
    have ha := hc.trans (nerveTensor_mk₀ x y)
    obtain ⟨i, hi'⟩ := InfinityCat.exists_eq_mk₁ (c.leg (ULift.up WalkingPair.left)).edge (a := x)
      (b := x ⊗ y) ((c.leg _).src_eq.trans (InfinityCat.DiscreteDiagram.hom_app_zero ..))
      ((c.leg _).tgt_eq.trans ha)
    obtain ⟨j, hj'⟩ := InfinityCat.exists_eq_mk₁ (c.leg (ULift.up WalkingPair.right)).edge (a := y)
      (b := x ⊗ y) ((c.leg _).src_eq.trans (InfinityCat.DiscreteDiagram.hom_app_zero ..))
      ((c.leg _).tgt_eq.trans ha)
    rw [hi'] at hi
    rw [hj'] at hj
    exact ⟨i, j, (isComposite_left_iff x y g i).1 hi, (isComposite_right_iff x y f j).1 hj,
      nonempty_isColimit_of_diagramColimit c ha hi' hj'⟩
  · obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
    obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective (x := 𝟙_ D) f
    obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective (x := 𝟙_ D) g
    obtain ⟨i, j, hi, hj, ⟨h⟩⟩ := H x y f g
    obtain ⟨c, hc, hi', hj'⟩ := exists_diagramColimit_pair h
    exact ⟨c, hc.trans (nerveTensor_mk₀ x y).symm,
      (congrArg (IsComposite _ · _) hi').mpr ((isComposite_left_iff x y g i).2 hi),
      (congrArg (IsComposite _ · _) hj').mpr ((isComposite_right_iff x y f j).2 hj)⟩

/-- Example: coproducts and an initial object give a cocartesian monoidal structure. -/
theorem isCocartesian_of_hasFiniteCoproducts (D : Type u) [Category.{0} D] [HasInitial D]
    [HasBinaryCoproducts D] : letI := monoidalOfHasFiniteCoproducts D
    (nerveMonoidalData D).IsCocartesian := by
  let := monoidalOfHasFiniteCoproducts D
  refine (isCocartesian_nerve_iff D).2 ⟨⟨initialIsInitial⟩, fun x y f g => ?_⟩
  obtain rfl : f = initial.to x := initial.hom_ext _ _
  obtain rfl : g = initial.to y := initial.hom_ext _ _
  exact exists_isColimit_tensor x y

/-- Example: sets with their disjoint unions. -/
theorem isCocartesian_sets : letI := monoidalOfHasFiniteCoproducts Type
    (nerveMonoidalData Type).IsCocartesian :=
  isCocartesian_of_hasFiniteCoproducts Type

open CountablePointed in
/-- Non-example: among the pointed sets that are trivial or countably infinite the unit of the
product is initial and the product of any two is their coproduct by some maps, but the canonical
maps do not make it one. -/
theorem not_isCocartesian_countablePointed :
    Nonempty (IsInitial (𝟙_ Obj)) ∧ (∀ A B : Obj, ∃ c : BinaryCofan A B, c.pt = A ⊗ B ∧
      Nonempty (IsColimit c)) ∧ ¬ (nerveMonoidalData Obj).IsCocartesian := by
  refine ⟨⟨isInitial⟩, exists_isColimit, fun h => ?_⟩
  let A : Obj := ⟨⟨ℕ, (0 : ℕ)⟩, inferInstanceAs (Countable ℕ), Or.inr (inferInstanceAs (Infinite ℕ))⟩
  have hA : Infinite A.obj := inferInstanceAs (Infinite ℕ)
  obtain ⟨i, j, hi, hj, ⟨hc⟩⟩ :=
    ((isCocartesian_nerve_iff Obj).1 h).2 A A (isInitial.to A) (isInitial.to A)
  exact (isEmpty_isColimit hA hA hi hj).false hc

end ComplementaryLemmas.CocartesianSanity
