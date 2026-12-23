/-
The classes of the transposed arrows at the triple of a boundary value.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.CentreAssembly.BoundaryTriple
import Canon.Lemmas.HigherFusion.GappedBoundary.AdjunctionExchange

/-!
# Transposed arrows in the homotopy bicategory

An inclusion followed by a whiskered arrow is read as a transposed cell, which depends on the
cell of the inclusion and on that of the arrow. By the triangle identities the transposed unit and
counit compose to the identity, and any such cell is the transpose of the unit followed by that at
the counit.

* `HigherFusion.transposedCell`, with `transposedCell_comp`, `transposedCell_unit_counit`.
* `HigherFusion.BoundaryTriple.map_inclusion_whisker`: the reading.
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
  BraidedDualizability.ThreeCells
open scoped Bicategory

noncomputable section

namespace HigherFusion

universe w₁ v₁ u₁

section Bicategory

open Bicategory

variable {K : Type u₁} [Bicategory.{w₁, v₁} K] {a b : K} {F F' F₁ F₂ : a ⟶ b} {g : b ⟶ a}
  (θ : F ≅ F₂) (κ : F₁ ≅ F')

/-- The cell `φ` out of an identity, whiskered, then `e` whiskered. -/
def transposedCell (φ : 𝟙 a ⟶ F₁ ≫ g) (e : g ≫ F₂ ⟶ 𝟙 b) : F ⟶ F' :=
  θ.hom ≫ (λ_ F₂).inv ≫ φ ▷ F₂ ≫ (α_ F₁ g F₂).hom ≫ F₁ ◁ e ≫ (ρ_ F₁).hom ≫ κ.hom

/-- A transposed cell is a conjugate of an insertion followed by a contraction. -/
theorem transposedCell_eq {θ : F ≅ F₂} {κ : F₁ ≅ F} (φ : 𝟙 a ⟶ F₁ ≫ g) (e : g ≫ F₂ ⟶ 𝟙 b) :
    transposedCell θ κ φ e =
      κ.inv ≫ (insertion φ ≫ counitContraction (g ◁ (κ.hom ≫ θ.hom) ≫ e)) ≫ κ.hom := by
  simp only [transposedCell, insertion, counitContraction, Bicategory.whiskerLeft_comp,
    Category.assoc]
  rw [← associator_naturality_right_assoc, ← associator_naturality_right_assoc,
    ← whisker_exchange_assoc, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc,
    ← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc]

variable (adj : Bicategory.Adjunction F₁ g)

/-- The transposed unit at the transported counit is the identity. -/
theorem transposedCell_unit_counit {θ : F ≅ F₂} {κ : F₁ ≅ F} :
    transposedCell θ κ adj.unit (g ◁ (θ.inv ≫ κ.inv) ≫ adj.counit) = 𝟙 F := by
  rw [transposedCell_eq, ← Bicategory.whiskerLeft_comp_assoc]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Bicategory.whiskerLeft_id,
    Category.id_comp]
  have h := adjunction_unit_counit adj
  simp only [insertion, counitContraction, Category.assoc] at h
  rw [reassoc_of% h, Iso.inv_hom_id]

/-- A transposed cell is the transposed unit followed by the cell transposed at the counit. -/
theorem transposedCell_comp {θ : F ≅ F₂} {κ : F₁ ≅ F} (φ : 𝟙 a ⟶ F₁ ≫ g)
    (e : g ≫ F₂ ⟶ 𝟙 b) :
    transposedCell θ κ φ e = transposedCell θ κ adj.unit e ≫
      transposedCell θ κ φ (g ◁ (θ.inv ≫ κ.inv) ≫ adj.counit) := by
  simp only [transposedCell_eq, ← Bicategory.whiskerLeft_comp_assoc]
  rw [adjunction_insertion_contraction adj φ]
  simp

end Bicategory

namespace BoundaryTriple

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)} {hX : IsCompleteNFoldSegal X} {a b : X.Obj}
  {f : (X.homSpace a b).Obj} (D : BoundaryTriple hX f) {o : (X.homSpace b b).Obj}
  (σx : (arrowSpan hX a b b).Point f o f)
  (i : (arrowHom hX a a).obj (hoCat.mk (objMap (pathArrow X a) (objMap (startPath X a b) D.f₂))) ≅
    𝟙 _)
  (io : (arrowHom hX b b).obj (hoCat.mk o) ≅ 𝟙 _)

/-- The class of `f` to the last arrow of the triple, read through the unit point. -/
def entryIso : (arrowHom hX a b).obj (hoCat.mk f) ≅ (arrowHom hX a b).obj (hoCat.mk D.f₂) :=
  have := D.isIso₂
  (arrowHom hX a b).mapIso (asIso (hoCat.homMk D.k₂.as)) ≪≫
    (arrowFrame hX a a b).iso (leftUnitPoint hX a b D.f₂) ≪≫
      Bicategory.whiskerRightIso i _ ≪≫ λ_ _

/-- The class of the first arrow of the triple to `f`, read through the target point. -/
def exitIso : (arrowHom hX a b).obj (hoCat.mk D.f₁) ≅ (arrowHom hX a b).obj (hoCat.mk f) :=
  have := D.isIso₁
  (ρ_ _).symm ≪≫ Bicategory.whiskerRightIso
      ((arrowHom hX a b).mapIso (asIso (hoCat.homMk D.k₁.as))) _ ≪≫
    Bicategory.whiskerLeftIso _ io.symm ≪≫ ((arrowFrame hX a b b).iso σx).symm

/-- **An inclusion followed by a whiskered arrow is read as a transposed cell.** -/
theorem map_inclusion_whisker
    (s : hoCat ((X.homSpace a a).homSpace (objMap (pathArrow X a) (objMap (startPath X a b) D.f₂))
      D.q)) (h : hoCat ((X.homSpace b b).homSpace D.p o)) :
    (arrowHom hX a b).map (hoCat.homMk ((compFunctor (isCompleteNFoldSegal_homSpace hX a b)
        f D.r f).obj (D.inclusion s, (D.whisker σx).obj h)).as) =
      transposedCell (D.entryIso i) (D.exitIso σx io)
        (i.inv ≫ (arrowHom hX a a).map (hoCat.homMk s.as) ≫ ((arrowFrame hX a b a).iso D.τ₃).hom)
        (((arrowFrame hX b a b).iso D.τ₀).inv ≫ (arrowHom hX b b).map (hoCat.homMk h.as) ≫
          io.hom) := by
  have h₁₂ : ((arrowFrame hX a a b).iso D.τ₁).inv ≫ ((arrowFrame hX a b b).iso D.τ₂).hom =
      ((arrowFrame hX a b a).iso D.τ₃).hom ▷ (arrowHom hX a b).obj (hoCat.mk D.f₂) ≫
        (α_ _ _ _).hom ≫
          (arrowHom hX a b).obj (hoCat.mk D.f₁) ◁ ((arrowFrame hX b a b).iso D.τ₀).inv := by
    have h := isFramed_tripleAssoc hX a b a b D.t D.τ₃ D.τ₂ D.τ₁ D.τ₀ D.face₃ D.face₂ D.face₁
      D.face₀
    rw [Iso.inv_comp_eq, reassoc_of% h, ← Bicategory.whiskerLeft_comp, Iso.hom_inv_id,
      Bicategory.whiskerLeft_id, Category.comp_id]
  have hid : (arrowHom hX a b).map (hoCat.homMk (hoCat.mk ((X.homSpace a b).idHom D.f₂)).as) =
      𝟙 _ := (congrArg _ (hoCat.homMk_idHom D.f₂)).trans ((arrowHom hX a b).map_id _)
  simp only [inclusion, whisker, CompSpan.whiskerFst, Functor.comp_obj,
    CategoryTheory.Prod.sectR_obj,
    homMk_compFunctor_obj, Functor.map_comp, (arrowFrame hX a a b).map_comp,
    (arrowFrame hX a b b).map_comp, hid, Bicategory.whiskerLeft_id, Category.comp_id,
    Category.assoc]
  rw [reassoc_of% h₁₂]
  simp only [transposedCell, entryIso, exitIso, Iso.trans_hom, Functor.mapIso_hom, asIso_hom,
    Iso.symm_hom, Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, Category.assoc,
    Iso.hom_inv_id_assoc, Bicategory.hom_inv_whiskerRight_assoc]
  rw [Bicategory.whisker_exchange_assoc ((arrowHom hX a b).map (hoCat.homMk D.k₁.as)) io.hom,
    ← Bicategory.whiskerLeft_comp_assoc ((arrowHom hX a b).obj (hoCat.mk f)), Iso.hom_inv_id,
    Bicategory.whiskerLeft_id, Category.id_comp, Bicategory.whisker_exchange_assoc,
    Bicategory.whisker_exchange_assoc, Bicategory.whisker_exchange_assoc]

end BoundaryTriple

end HigherFusion
