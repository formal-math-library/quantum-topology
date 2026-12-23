/-
Two different arrows into a whiskered cap, transposed along the duality of the boundary.
-/
import Canon.FusionFieldTheory.Proofs.Extension.CellRelation

/-!
# Selection transposed to endomorphisms of the boundary

Let `ev` be left adjoint to `c`. A cell out of `c ≫ ev` is the counit precomposed with a whiskered
cell out of `c`, and transposing keeps two different arrows. So two different arrows between an
endomorphism `k` of `c`, closed by the counit, and a cell `u` closed by `ε` are two different
arrows from `k` to the composite of `u` with the transpose of `ε`.

* `FusionFieldTheory.Boundary.hasTwoCells_counit_iff`: the transposition.
-/

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Extension

noncomputable section

namespace FusionFieldTheory.Boundary

universe w

variable {C AR : SegalGamma ⥤ NUpleSimplicialSpace.{w} 2} {hC : IsSymmetricMonoidalComplete C}
  {hA : IsSymmetricMonoidalComplete AR} {i : C ⟶ AR} {s t : AR ⟶ C} (hs : i ≫ s = 𝟙 C)
  (ht : i ≫ t = 𝟙 C) {x y : LabelBicat hC oneLabel} {c b : x ⟶ y} {ev : y ⟶ x}

/-- Transposing a whiskered cell followed by a cell is composing with the transpose. -/
theorem homEquiv₂_whiskerRight_comp (adj : ev ⊣ c) (u : c ⟶ b) (ε : b ≫ ev ⟶ 𝟙 x) :
    adj.homEquiv₂ (u ▷ ev ≫ ε) = u ≫ adj.homEquiv₂ ε := by
  simp only [Adjunction.homEquiv₂_apply, comp_whiskerRight, rightUnitor_inv_naturality_assoc,
    ← whisker_exchange_assoc, whiskerRight_comp, Category.assoc, Iso.hom_inv_id_assoc]

/-- **Transposition.** Two different arrows from `k` closed by the counit to `u` closed by `ε`
are two different arrows from `k` to `u` followed by the transpose of `ε`. -/
theorem hasTwoCells_counit_iff (adj : ev ⊣ c) {l : x ⟶ x} (ι : l ≅ c ≫ ev) (k : c ⟶ c)
    (u : c ⟶ b) (ε : b ≫ ev ⟶ 𝟙 x) :
    HasTwoCells hA hs ht (ι.hom ≫ k ▷ ev ≫ adj.counit) (ι.hom ≫ u ▷ ev ≫ ε) ↔
      HasTwoCells hA hs ht k (u ≫ adj.homEquiv₂ ε ≫ (λ_ c).hom) := by
  have hzig : adj.homEquiv₂ adj.counit = (λ_ c).inv := by
    have e := congrArg ((ρ_ c).inv ≫ ·) adj.right_triangle
    simpa [Adjunction.homEquiv₂_apply, rightZigzag, bicategoricalComp] using e
  have h : adj.homEquiv₂ (k ▷ ev ≫ adj.counit) = k ≫ (λ_ c).inv :=
    (homEquiv₂_whiskerRight_comp adj k adj.counit).trans (congrArg (k ≫ ·) hzig)
  have hι : HasTwoCells hA hs ht (ι.hom ≫ k ▷ ev ≫ adj.counit) (ι.hom ≫ u ▷ ev ≫ ε) ↔
      HasTwoCells hA hs ht (k ▷ ev ≫ adj.counit) (u ▷ ev ≫ ε) :=
    hasTwoCells_comp_iff hs ht ι _ _
  have hl := hasTwoCells_conj_iff (hA := hA) hs ht (Iso.refl c) (λ_ c) (k ≫ (λ_ c).inv)
    (u ≫ adj.homEquiv₂ ε)
  simp only [Iso.refl_inv, Category.id_comp, Category.assoc, Iso.inv_hom_id,
    Category.comp_id] at hl
  have ht' := hasTwoCells_homEquiv₂_iff (hA := hA) hs ht adj (k ▷ ev ≫ adj.counit) (u ▷ ev ≫ ε)
  rw [h, homEquiv₂_whiskerRight_comp adj u ε] at ht'
  exact hι.trans (ht'.symm.trans hl.symm)

end FusionFieldTheory.Boundary
