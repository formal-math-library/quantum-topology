/-
Linearity of pasting between images of bimodule functors.
-/
import Canon.Lemmas.FusionFieldTheory.Dualizable.RigidTransfer
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Pasting at a cut, carried to labels

Let equivalences of categories of morphisms carry composites to composites, naturally, out of a
bicategory with linear categories of morphisms. A circle has a 1-morphism to the base and the
cell of a surface runs from that of its incoming circle to the composite of the surface with that
of its outgoing one. Pasting of such cells along cuts is linear in the cell at the cut, read
downstairs, and a cell on the surface there acts on it through that cell alone. So an equation at
one circle passes to every surface cut along it.

## Main results

* `FusionFieldTheory.Handles.map_comp_compIso_inv_whiskerRight`: cells at the cut.
* `FusionFieldTheory.Handles.paste_comp_whisker`: their action on the pasting.
* `FusionFieldTheory.Handles.exists_linearMap_paste`: **pasting is linear.**
-/

open CategoryTheory CategoryTheory.Bicategory
open scoped CategoryTheory.Bicategory

namespace FusionFieldTheory.Handles

open Dualizable

universe w₂ v₂ u₂ w₁ v₁ u₁

variable {T : Type u₁} [Bicategory.{w₁, v₁} T] {B : Type u₂} [Bicategory.{w₂, v₂} B] {ι : Type}
  {q : ι → T} {p : ι → B} (Φ : HomTransfer q p)

/-- A cell at the cut acts on the cell there as the whiskered cell does downstairs. -/
theorem map_comp_compIso_inv_whiskerRight {o i j : ι} (b₁ : q i ⟶ q o) {b₂ : q j ⟶ q o}
    {d t : q i ⟶ q j} (h : d ⟶ t) (γ : b₁ ⟶ d ≫ b₂) :
    (Φ.equiv i o).functor.map γ ≫ (Φ.compIso d b₂).inv ≫
        (Φ.equiv i j).functor.map h ▷ Φ.obj b₂ =
      (Φ.equiv i o).functor.map (γ ≫ h ▷ b₂) ≫ (Φ.compIso t b₂).inv := by
  rw [Functor.map_comp, Category.assoc, ← cancel_mono (Φ.compIso t b₂).hom]
  simp [Φ.compIso_natural_left]

/-- A cell at the cut, whiskered by the part before it, acts on the pasting through the cell at
the cut alone. -/
theorem paste_comp_whisker {o i j l : ι} {b₀ : q l ⟶ q o} {b₁ : q i ⟶ q o} (b₂ : q j ⟶ q o)
    {r : q l ⟶ q i} {d t : q i ⟶ q j} (h : d ⟶ t) (γ : b₁ ⟶ d ≫ b₂)
    (δ : Φ.obj b₀ ⟶ Φ.obj r ≫ Φ.obj b₁) :
    (δ ≫ Φ.obj r ◁ ((Φ.equiv i o).functor.map γ ≫ (Φ.compIso d b₂).inv)) ≫
        Φ.obj r ◁ ((Φ.equiv i j).functor.map h ▷ Φ.obj b₂) =
      δ ≫ Φ.obj r ◁ ((Φ.equiv i o).functor.map (γ ≫ h ▷ b₂) ≫ (Φ.compIso t b₂).inv) := by
  rw [← map_comp_compIso_inv_whiskerRight Φ b₁ h γ]
  simp

variable {k : Type*} [Field k] [∀ i j, Preadditive (q i ⟶ q j)] [∀ i j, Linear k (q i ⟶ q j)]
  [∀ i j l (r : q i ⟶ q j), (precomp (q l) r).Additive]
  [∀ i j l (r : q i ⟶ q j), (precomp (q l) r).Linear k]

/-- **Pasting is linear.** After a fixed cell before the cut, and read through a fixed cell into
an image, the pasting is a linear function of the cell at the cut downstairs. -/
theorem exists_linearMap_paste {o i j l : ι} {b₀ : q l ⟶ q o} {b₁ : q i ⟶ q o}
    (b₂ : q j ⟶ q o) (r : q l ⟶ q i) (d : q i ⟶ q j) (δ : Φ.obj b₀ ⟶ Φ.obj r ≫ Φ.obj b₁)
    {e : q l ⟶ q o} (x : Φ.obj r ≫ Φ.obj d ≫ Φ.obj b₂ ⟶ Φ.obj e) :
    ∃ L : (b₁ ⟶ d ≫ b₂) →ₗ[k] (b₀ ⟶ e), ∀ γ, (Φ.equiv l o).functor.map (L γ) =
      δ ≫ Φ.obj r ◁ ((Φ.equiv i o).functor.map γ ≫ (Φ.compIso d b₂).inv) ≫ x := by
  let F := (Φ.equiv l o).functor
  let x₀ : r ≫ d ≫ b₂ ⟶ e := F.preimage
    ((Φ.compIso r (d ≫ b₂)).inv ≫ Φ.obj r ◁ (Φ.compIso d b₂).inv ≫ x)
  let y₀ : b₀ ⟶ r ≫ b₁ := F.preimage (δ ≫ (Φ.compIso r b₁).hom)
  refine ⟨(Linear.leftComp k e y₀).comp ((Linear.rightComp k _ x₀).comp
    ((precomp (q o) r).mapLinearMap k)), fun γ => ?_⟩
  change F.map (y₀ ≫ r ◁ γ ≫ x₀) = _
  rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, Functor.map_preimage]
  simp only [Category.assoc, whiskerLeft_comp]
  rw [← reassoc_of% (Φ.compIso_natural_right r γ), Iso.hom_inv_id_assoc]

end FusionFieldTheory.Handles
