import Canon.HigherFusion.FusionTwo.Classification.WittVertices
import Canon.HigherFusion.FusionTwo.Classification.WittContext.Sanity
import Canon.HigherFusion.FusionTwo.Classification.Spec.Sanity
import Canon.HigherFusion.FusionTwo.Classification.Witt.Sanity
import Canon.Lemmas.ShortProofs.WittVertices.Comparison
import Canon.Lemmas.ShortProofs.WittVertices.PiZero
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Tests for the vertices of the Witt space

* The vertices are the contexts on one object, and two of them lie in one component exactly when
  they are joined by weak equivalences; the contexts on two objects give no paths here.
* The non-trivial edge of `Bℤ/2` acts on a degenerate edge by the parity, which is not the
  identity outside characteristic two.
* Taking endomorphisms of the unit is a weak equivalence to `BMF1C^ndeg(sVect)`, so the space
  has its homotopy type in all degrees; in particular the components agree, and there are at
  least two outside characteristic two.
-/

namespace HigherFusion.WittSanity

open CategoryTheory MonoidalCategory Simplicial Opposite

variable (k : Type 1) [Field k]

/-- Every context on one object is a vertex. -/
theorem exists_wittVertices_vertex (X : WittContext.{1, 1} k 0) :
    ∃ x : (wittVertices.{1} k).X _⦋0⦌, x.obj 0 = X :=
  ⟨ComposableArrows.mk₀ X, rfl⟩

/-- The components are the classes of contexts under weak equivalences: only these give paths. -/
theorem π₀_wittVertices_mk_eq_iff (x y : (wittVertices.{1} k).X _⦋0⦌) :
    SSet.π₀.mk x = SSet.π₀.mk y ↔
      Relation.EqvGen (fun X Y : WittContext.{1, 1} k 0 => Nonempty (X ⟶ Y))
        (x.obj 0) (y.obj 0) := by
  rw [SSet.π₀.mk_eq_mk_iff]
  constructor
  · intro h
    induction h with
    | rel a b hab => exact .rel _ _ ⟨nerve.homEquiv hab.some⟩
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂
  · have hv : ∀ z : (wittVertices.{1} k).X _⦋0⦌, ∃ X : WittContext.{1, 1} k 0,
        z = ComposableArrows.mk₀ X ∧ z.obj 0 = X :=
      fun z => ⟨z.obj 0, ComposableArrows.ext₀ rfl, rfl⟩
    intro h
    obtain ⟨X, rfl, hX⟩ := hv x
    obtain ⟨Y, rfl, hY⟩ := hv y
    rw [hX, hY] at h
    clear hX hY
    induction h with
    | rel a b hab => exact .rel _ _ ⟨nerve.homEquiv.symm hab.some⟩
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂

/-- Outside characteristic two `Bℤ/2` acts on the contexts on one object non-trivially. -/
theorem exists_wittVertices_smul_ne (h2 : (2 : k) ≠ 0) :
    ∃ X : WittContext.{1, 1} k 0,
      ComposableArrows.hom (HigherCat.smulApp BZTwo.X (wittVertices.{1} k).X
        (BZTwoSanity.edge BZTwoSanity.gen) (ComposableArrows.mk₁ (𝟙 X))) ≠ 𝟙 X :=
  ⟨Delooping.superContext k, fun h => WittContextSanity.parityAction_ne k h2
    (((Category.id_comp _).trans (SpecSanity.pow_gen _ _)).symm.trans h)⟩

/-- The source's notion is given back on components: endomorphisms of the unit identify them
with the components of `BMF1C^ndeg(sVect)`, so they are not Witt classes. -/
theorem bijective_wittVertices_π₀_omega :
    Function.Bijective (SSet.mapπ₀ (omega.{1} k).hom) :=
  ShortProofs.HigherFusion.WittVertices.bijective_π₀_omega k

/-- The source's notion is given back in all degrees: taking endomorphisms of the unit is a weak
equivalence from the contexts on one object to `BMF1C^ndeg(sVect)`. -/
theorem isEquivariantWeakEquivalence_wittVertices_omega :
    HigherCat.IsEquivariantWeakEquivalence (omega.{1} k) :=
  ShortProofs.HigherFusion.WittVertices.isEquivariantWeakEquivalence_omega k

/-- Outside characteristic two the contexts on one object are not all joined. -/
theorem not_subsingleton_π₀_wittVertices (h2 : (2 : k) ≠ 0) :
    ¬ Subsingleton (SSet.π₀ (wittVertices.{1} k).X) := fun h =>
  let ⟨_, _, hne⟩ := exists_wittVertices_π₀_ne k h2
  hne (h.elim _ _)

end HigherFusion.WittSanity
