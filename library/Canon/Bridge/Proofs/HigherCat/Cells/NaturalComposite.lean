/-
Natural composites from witnesses with prescribed images.
-/
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.TensorCat.TC.Presentation

/-!
# Natural composites in complete spaces

In complete spaces `TensorCat.TCPresentation.IsNaturalComposite` follows from witnesses whose
images are the given objects and arrows between witnesses whose images are equivalent to the
given arrows: identity arrows are units for composition, so squares with identity arrows as two
opposite sides commute when the other two are equivalent.

* `HigherCat.Bridge.isCompositeArrow_idHom`: identity arrows are units;
* `HigherCat.Bridge.isNaturalComposite_of_images`: the criterion.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

open NUpleSimplicialSpace TensorCat
open TensorCat.TCPresentation (IsInvertibleArrow IsCommutingSquare IsNaturalComposite
  IsNaturalCompositeAt)

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- In a complete space every arrow is a composite of itself with the identity arrow at either
end. -/
theorem isCompositeArrow_idHom (h : IsCompleteNFoldSegal X) {x y : X.Obj}
    (a : (X.homSpace x y).Obj) :
    IsCompositeArrow X (X.idHom x) a a ∧ IsCompositeArrow X a (X.idHom y) a := by
  have hK := (isCompleteSegalSpace_zeroSlice h).1.1 0
  have hi := fun p q : X.Obj =>
    isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace h p q)
  constructor
  · obtain ⟨t, h₁, h₂, h₃⟩ :=
      isComposite_idPoint_left X.zeroSlice hK (x := X.objZero x) (y := X.objZero y) (SSet.π₀.mk a)
    exact ⟨t, (hi x x _ _).2 (h₁.trans (congrArg SSet.π₀.mk (X.idHom_eq_idPoint x)).symm),
      (hi x y _ _).2 h₂, (hi x y _ _).2 h₃⟩
  · obtain ⟨t, h₁, h₂, h₃⟩ :=
      isComposite_idPoint_right X.zeroSlice hK (x := X.objZero x) (y := X.objZero y) (SSet.π₀.mk a)
    exact ⟨t, (hi x y _ _).2 h₁,
      (hi y y _ _).2 (h₂.trans (congrArg SSet.π₀.mk (X.idHom_eq_idPoint y)).symm),
      (hi x y _ _).2 h₃⟩

/-- In a complete space the identity arrow of an object is invertible. -/
theorem isInvertibleArrow_idHom (h : IsCompleteNFoldSegal X) (x : X.Obj) :
    IsInvertibleArrow X (X.idHom x) :=
  ⟨X.idHom x, (isCompositeArrow_idHom h _).1, (isCompositeArrow_idHom h _).1⟩

/-- In a complete space equivalent arrows make a commuting square with identity arrows. -/
theorem isCommutingSquare_idHom (h : IsCompleteNFoldSegal X) {x y : X.Obj}
    {f g : (X.homSpace x y).Obj} (hfg : IsEquivalentObj (X.homSpace x y) f g) :
    IsCommutingSquare X f (X.idHom y) (X.idHom x) g := by
  obtain ⟨t, h₁, h₂, h₃⟩ := (isCompositeArrow_idHom h f).2
  exact ⟨g, ⟨t, h₁, h₂, isEquivalentObj_trans_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_homSpace h x y) h₃ hfg⟩, (isCompositeArrow_idHom h g).1⟩

/-- Between complete spaces, arrows of witnesses whose images are equivalent to given arrows
between the images of the witnesses make the family of witnesses one of natural composition. -/
theorem isNaturalCompositeAt_of_images {W V₁ V₂ V₃ : NUpleSimplicialSpace.{u} (n + 1)}
    (φ₁ : W ⟶ V₁) (φ₂ : W ⟶ V₂) (φ₃ : W ⟶ V₃) (h₁ : IsCompleteNFoldSegal V₁)
    (h₂ : IsCompleteNFoldSegal V₂) (h₃ : IsCompleteNFoldSegal V₃)
    {T : Type*} {S : T → T → Type*} (t : T → W.Obj)
    {F : T → V₁.Obj} {G : T → V₂.Obj} {K : T → V₃.Obj}
    {Fm : ∀ {τ τ' : T}, S τ τ' → (V₁.homSpace (F τ) (F τ')).Obj}
    {Gm : ∀ {τ τ' : T}, S τ τ' → (V₂.homSpace (G τ) (G τ')).Obj}
    {Km : ∀ {τ τ' : T}, S τ τ' → (V₃.homSpace (K τ) (K τ')).Obj}
    (hF : ∀ τ, objMap φ₁ (t τ) = F τ) (hG : ∀ τ, objMap φ₂ (t τ) = G τ)
    (hK : ∀ τ, objMap φ₃ (t τ) = K τ)
    (hs : ∀ {τ τ' : T} (s : S τ τ'), ∃ u : (W.homSpace (t τ) (t τ')).Obj,
      IsEquivalentObj (V₁.homSpace (F τ) (F τ'))
          (hF τ ▸ hF τ' ▸ objMap (homSpaceMap φ₁ (t τ) (t τ')) u) (Fm s) ∧
        IsEquivalentObj (V₂.homSpace (G τ) (G τ'))
            (hG τ ▸ hG τ' ▸ objMap (homSpaceMap φ₂ (t τ) (t τ')) u) (Gm s) ∧
          IsEquivalentObj (V₃.homSpace (K τ) (K τ'))
            (hK τ ▸ hK τ' ▸ objMap (homSpaceMap φ₃ (t τ) (t τ')) u) (Km s)) :
    IsNaturalCompositeAt φ₁ φ₂ φ₃ F G K Fm Gm Km t := by
  obtain rfl : (fun τ => objMap φ₁ (t τ)) = F := funext hF
  obtain rfl : (fun τ => objMap φ₂ (t τ)) = G := funext hG
  obtain rfl : (fun τ => objMap φ₃ (t τ)) = K := funext hK
  refine ⟨fun τ => V₁.idHom _, fun τ => V₂.idHom _, fun τ => V₃.idHom _,
    fun τ => ⟨isInvertibleArrow_idHom h₁ _, isInvertibleArrow_idHom h₂ _,
      isInvertibleArrow_idHom h₃ _⟩, fun s => ?_⟩
  obtain ⟨u, e₁, e₂, e₃⟩ := hs s
  exact ⟨u, isCommutingSquare_idHom h₁ e₁, isCommutingSquare_idHom h₂ e₂,
    isCommutingSquare_idHom h₃ e₃⟩

/-- Between complete spaces, arrows of witnesses whose images are equivalent to given arrows
between the images of the witnesses give a natural composite. -/
theorem isNaturalComposite_of_images {W V₁ V₂ V₃ : NUpleSimplicialSpace.{u} (n + 1)}
    (φ₁ : W ⟶ V₁) (φ₂ : W ⟶ V₂) (φ₃ : W ⟶ V₃) (h₁ : IsCompleteNFoldSegal V₁)
    (h₂ : IsCompleteNFoldSegal V₂) (h₃ : IsCompleteNFoldSegal V₃)
    {T : Type*} {S : T → T → Type*} (t : T → W.Obj)
    {F : T → V₁.Obj} {G : T → V₂.Obj} {K : T → V₃.Obj}
    {Fm : ∀ {τ τ' : T}, S τ τ' → (V₁.homSpace (F τ) (F τ')).Obj}
    {Gm : ∀ {τ τ' : T}, S τ τ' → (V₂.homSpace (G τ) (G τ')).Obj}
    {Km : ∀ {τ τ' : T}, S τ τ' → (V₃.homSpace (K τ) (K τ')).Obj}
    (hF : ∀ τ, objMap φ₁ (t τ) = F τ) (hG : ∀ τ, objMap φ₂ (t τ) = G τ)
    (hK : ∀ τ, objMap φ₃ (t τ) = K τ)
    (hs : ∀ {τ τ' : T} (s : S τ τ'), ∃ u : (W.homSpace (t τ) (t τ')).Obj,
      IsEquivalentObj (V₁.homSpace (F τ) (F τ'))
          (hF τ ▸ hF τ' ▸ objMap (homSpaceMap φ₁ (t τ) (t τ')) u) (Fm s) ∧
        IsEquivalentObj (V₂.homSpace (G τ) (G τ'))
            (hG τ ▸ hG τ' ▸ objMap (homSpaceMap φ₂ (t τ) (t τ')) u) (Gm s) ∧
          IsEquivalentObj (V₃.homSpace (K τ) (K τ'))
            (hK τ ▸ hK τ' ▸ objMap (homSpaceMap φ₃ (t τ) (t τ')) u) (Km s)) :
    IsNaturalComposite φ₁ φ₂ φ₃ F G K Fm Gm Km :=
  ⟨t, isNaturalCompositeAt_of_images φ₁ φ₂ φ₃ h₁ h₂ h₃ t hF hG hK hs⟩

end HigherCat.Bridge
