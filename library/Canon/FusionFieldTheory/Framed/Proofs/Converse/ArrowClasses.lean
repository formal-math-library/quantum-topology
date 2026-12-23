/-
Classes of arrows in complete Segal spaces, and composition given naturally by arrows.
-/
import Canon.Bridge.Proofs.HigherCat.Cells.NaturalFamily
import Canon.HigherCat.HoCat.Witnesses.IsoEquivalent
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.TensorCat.TC.Presentation

/-!
# Classes of arrows in complete fold Segal spaces

In a complete fold Segal space the morphisms of the homotopy category are the arrows up to
equivalence. The relations between arrows in which a presentation of the 3-category of finite
tensor categories is phrased then become equations there.

* `FusionFieldTheory.homMk_eq_iff`, `FusionFieldTheory.exists_homMk_eq`: the morphisms.
* `FusionFieldTheory.exists_natIso_of_isNaturalCompositeAt`: witnesses of a natural composition
  give, naturally, isomorphisms of their three sides with the given arrows.
-/

namespace FusionFieldTheory

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat

universe u

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- Every morphism of the homotopy category of a complete fold Segal space is the class of an
arrow. -/
theorem exists_homMk_eq (hX : IsCompleteNFoldSegal X) {x y : X.Obj}
    (f : hoCat.mk x ⟶ hoCat.mk y) : ∃ a : (X.homSpace x y).Obj, hoCat.homMk a = f :=
  hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice hX).1 f

/-- In a complete fold Segal space two arrows give one morphism of the homotopy category exactly
when they are equivalent. -/
theorem homMk_eq_iff (hX : IsCompleteNFoldSegal X) {x y : X.Obj}
    {a b : (X.homSpace x y).Obj} :
    hoCat.homMk a = hoCat.homMk b ↔ IsEquivalentObj (X.homSpace x y) a b :=
  ⟨fun hab => (isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_homSpace hX x y) a b).2 (π₀_mk_eq_of_homMk_eq hX hab),
    hoCat.homMk_eq_of_isEquivalentObj⟩

/-- When composition is given naturally by arrows with witnesses `t`, the three sides of the
witnesses are isomorphic to the given arrows, and for every index of arrows some morphism of
witnesses has images that these isomorphisms carry to the given morphisms. -/
theorem exists_natIso_of_isNaturalCompositeAt {W V₁ V₂ V₃ : NUpleSimplicialSpace.{u} (n + 1)}
    {φ₁ : W ⟶ V₁} {φ₂ : W ⟶ V₂} {φ₃ : W ⟶ V₃} {T : Type*} {S : T → T → Type*}
    {F : T → V₁.Obj} {G : T → V₂.Obj} {K : T → V₃.Obj}
    {Fm : ∀ {τ τ' : T}, S τ τ' → (V₁.homSpace (F τ) (F τ')).Obj}
    {Gm : ∀ {τ τ' : T}, S τ τ' → (V₂.homSpace (G τ) (G τ')).Obj}
    {Km : ∀ {τ τ' : T}, S τ τ' → (V₃.homSpace (K τ) (K τ')).Obj} {t : T → W.Obj}
    (h : TCPresentation.IsNaturalCompositeAt φ₁ φ₂ φ₃ F G K Fm Gm Km t) :
    ∃ (a : ∀ τ, (hoCat.map φ₁).obj (hoCat.mk (t τ)) ≅ hoCat.mk (F τ))
      (b : ∀ τ, (hoCat.map φ₂).obj (hoCat.mk (t τ)) ≅ hoCat.mk (G τ))
      (c : ∀ τ, (hoCat.map φ₃).obj (hoCat.mk (t τ)) ≅ hoCat.mk (K τ)),
      ∀ {τ τ' : T} (s : S τ τ'), ∃ u : hoCat.mk (t τ) ⟶ hoCat.mk (t τ'),
        (hoCat.map φ₁).map u ≫ (a τ').hom = (a τ).hom ≫ hoCat.homMk (Fm s) ∧
        (hoCat.map φ₂).map u ≫ (b τ').hom = (b τ).hom ≫ hoCat.homMk (Gm s) ∧
        (hoCat.map φ₃).map u ≫ (c τ').hom = (c τ).hom ≫ hoCat.homMk (Km s) := by
  obtain ⟨a, b, c, hinv, hnat⟩ := h
  have ha : ∀ τ, IsIso (hoCat.homMk (a τ)) := fun τ =>
    isIso_hoCat_homMk_of_isInvertibleArrow (hinv τ).1
  have hb : ∀ τ, IsIso (hoCat.homMk (b τ)) := fun τ =>
    isIso_hoCat_homMk_of_isInvertibleArrow (hinv τ).2.1
  have hc : ∀ τ, IsIso (hoCat.homMk (c τ)) := fun τ =>
    isIso_hoCat_homMk_of_isInvertibleArrow (hinv τ).2.2
  refine ⟨fun τ => @asIso _ _ _ _ _ (ha τ), fun τ => @asIso _ _ _ _ _ (hb τ),
    fun τ => @asIso _ _ _ _ _ (hc τ), fun {τ τ'} s => ?_⟩
  obtain ⟨u, h₁, h₂, h₃⟩ := hnat s
  refine ⟨hoCat.homMk u, ?_, ?_, ?_⟩
  · exact (congrArg (· ≫ hoCat.homMk (a τ')) (hoCat.map_map_homMk φ₁ u)).trans
      (hoCat_homMk_comp_eq_of_isCommutingSquare h₁)
  · exact (congrArg (· ≫ hoCat.homMk (b τ')) (hoCat.map_map_homMk φ₂ u)).trans
      (hoCat_homMk_comp_eq_of_isCommutingSquare h₂)
  · exact (congrArg (· ≫ hoCat.homMk (c τ')) (hoCat.map_map_homMk φ₃ u)).trans
      (hoCat_homMk_comp_eq_of_isCommutingSquare h₃)

end FusionFieldTheory
