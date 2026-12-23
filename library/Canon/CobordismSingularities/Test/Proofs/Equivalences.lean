import Canon.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.WeakEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# Deformations into a subcomplex

An endomorphism of a simplicial set is contracted relative to a subcomplex when it carries the
subcomplex into itself and is homotopic to the identity both on the whole simplicial set and on
the subcomplex. A pairing with the interval that keeps the subcomplex gives such maps, they are
closed under composition, and when one of them lands in the subcomplex the inclusion of the
subcomplex is a weak equivalence.

## Main results

* `CobordismSingularities.Test.IsSubHomotopicId.of_pairing_end`: maps from pairings.
* `CobordismSingularities.Test.IsSubHomotopicId.comp`: composition.
* `CobordismSingularities.Test.IsSubHomotopicId.isWeakEquivalence_ι`: the criterion.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite HigherCat

noncomputable section

namespace CobordismSingularities.Test

variable {A B : SSet.{u}} {S : B.Subcomplex}

/-- The map `g` carries the subcomplex into itself and is homotopic to the identity, on the whole
and on the subcomplex. -/
def IsSubHomotopicId (S : B.Subcomplex) (g : B ⟶ B) : Prop :=
  HomotopyClass.mk g = HomotopyClass.mk (𝟙 B) ∧
    ∃ g' : (S : SSet.{u}) ⟶ S, g' ≫ S.ι = S.ι ≫ g ∧
      HomotopyClass.mk g' = HomotopyClass.mk (𝟙 (S : SSet.{u}))

/-- The pairing `H` carries the subcomplex times the interval into the subcomplex. -/
def KeepsSub (S : B.Subcomplex) (H : B ⊗ Δ[1] ⟶ B) : Prop :=
  ∀ (L : SimplexCategoryᵒᵖ) (x : B.obj L) (a : (Δ[1] : SSet.{u}).obj L),
    x ∈ S.obj L → H.app L (x, a) ∈ S.obj L

/-- A pairing that keeps the subcomplex, restricted to it. -/
def restrictPairing (H : B ⊗ Δ[1] ⟶ B) (hH : KeepsSub S H) : (S : SSet.{u}) ⊗ Δ[1] ⟶ S :=
  SSet.Subcomplex.lift (S.ι ▷ _ ≫ H) (by
    rintro L _ ⟨⟨x, a⟩, rfl⟩
    exact hH L x.1 a x.2)

/-- The restriction of a pairing commutes with the inclusion. -/
@[reassoc]
theorem restrictPairing_ι (H : B ⊗ Δ[1] ⟶ B) (hH : KeepsSub S H) :
    restrictPairing H hH ≫ S.ι = S.ι ▷ _ ≫ H :=
  SSet.Subcomplex.lift_ι _ _

/-- Two maps joined by a pairing have the same homotopy class. -/
theorem mk_eq_of_pairing {f g : A ⟶ B} (H : A ⊗ Δ[1] ⟶ B) (h₀ : SSet.ι₀ ≫ H = f)
    (h₁ : SSet.ι₁ ≫ H = g) : HomotopyClass.mk f = HomotopyClass.mk g :=
  HomotopyClass.mk_eq_of_homotopy
    { h := H
      h₀ := h₀
      h₁ := h₁
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }

namespace IsSubHomotopicId

variable {f g : B ⟶ B}

/-- The identity is homotopic to itself relative to every subcomplex. -/
protected theorem id (S : B.Subcomplex) : IsSubHomotopicId S (𝟙 B) :=
  ⟨rfl, 𝟙 _, by simp, rfl⟩

/-- The end of a pairing that keeps the subcomplex and starts at a map homotopic to the identity
relative to it is homotopic to the identity relative to it. -/
theorem of_pairing_end (H : B ⊗ Δ[1] ⟶ B) (hH : KeepsSub S H) (h₀ : SSet.ι₀ ≫ H = f)
    (h₁ : SSet.ι₁ ≫ H = g) (hf : IsSubHomotopicId S f) : IsSubHomotopicId S g := by
  obtain ⟨hf₁, f', hf', hf₂⟩ := hf
  refine ⟨(mk_eq_of_pairing H h₀ h₁).symm.trans hf₁, SSet.ι₁ ≫ restrictPairing H hH, ?_, ?_⟩
  · rw [Category.assoc, restrictPairing_ι, SSet.ι₁_comp_assoc, h₁]
  · refine (mk_eq_of_pairing _ ?_ rfl).symm.trans hf₂
    rw [← cancel_mono S.ι, Category.assoc, restrictPairing_ι, SSet.ι₀_comp_assoc, h₀, hf']

/-- Maps homotopic to the identity relative to a subcomplex compose. -/
theorem comp (hf : IsSubHomotopicId S f) (hg : IsSubHomotopicId S g) :
    IsSubHomotopicId S (f ≫ g) := by
  obtain ⟨hf₁, f', hf', hf₂⟩ := hf
  obtain ⟨hg₁, g', hg', hg₂⟩ := hg
  refine ⟨?_, f' ≫ g', by rw [Category.assoc, hg', reassoc_of% hf'], ?_⟩
  · rw [HomotopyClass.mk_comp_congr_left hf₁ g, Category.id_comp, hg₁]
  · rw [HomotopyClass.mk_comp_congr_left hf₂ g', Category.id_comp, hg₂]

/-- If a map homotopic to the identity relative to a subcomplex lands in it, the inclusion of the
subcomplex is a weak equivalence. -/
theorem isWeakEquivalence_ι (hg : IsSubHomotopicId S g)
    (hland : ∀ (L : SimplexCategoryᵒᵖ) (x : B.obj L), g.app L x ∈ S.obj L) :
    IsWeakEquivalence S.ι := by
  obtain ⟨hg₁, g', hg', hg₂⟩ := hg
  let r : B ⟶ (S : SSet.{u}) := SSet.Subcomplex.lift g (by
    rintro L _ ⟨x, rfl⟩
    exact hland L x)
  have hr : r ≫ S.ι = g := SSet.Subcomplex.lift_ι _ _
  refine isWeakEquivalence_of_homotopyInverse S.ι r ?_ (hr ▸ hg₁)
  have : S.ι ≫ r = g' := by rw [← cancel_mono S.ι, Category.assoc, hr, hg']
  rw [this, hg₂]

end IsSubHomotopicId

end CobordismSingularities.Test
