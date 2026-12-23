import Canon.Bridge.Proofs.TensorCat.TC.Universe.Cells.Arrows

/-!
# Natural composites from strict triangles and cells between them

A cell between two strict triangles whose faces are cells between their faces is a morphism of
the space of strict triangles. Pushed along a map out of that space, such triangles and cells
give the families of witnesses that `TensorCat.TCPresentation.IsNaturalComposite` asks for.

* `HigherCat.Bridge.exists_triSpace_hom`: cells between triangles;
* `HigherCat.Bridge.isNaturalCompositeAt_of_triangles`: the natural composite, with the images of
  the triangles as witnesses;
* `HigherCat.Bridge.isNaturalCompositeAt_image_of_triangles`: the same for the images of the
  triangles and of the cells between them along given maps.
-/

universe u

open CategoryTheory Simplicial Opposite
open Canon.MultiSimplicialSpace (faceMap mapHom mapCell₁ cell Hom Simplices)

namespace HigherCat.Bridge

open NUpleSimplicialSpace

section Lift

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} {x y z : X.Obj}
  {f f' : (Hom x y).Object} {g g' : (Hom y z).Object} {h h' : (Hom x z).Object}
  {σ σ' : Simplices X 2}

/-- A cell between the simplices of two strict triangles whose faces are 2-morphisms between
the faces is a morphism between them in the space of strict triangles. -/
theorem exists_triSpace_hom (hσ : Canon.MultiSimplicialSpace.IsComposite f g h σ)
    (hσ' : Canon.MultiSimplicialSpace.IsComposite f' g' h' σ')
    (u : (Hom σ σ').Object) {a : (Hom f f').Object} {b : (Hom g g').Object}
    {c : (Hom h h').Object} (ha : mapCell₁ (faceMap X 2) u.1 = cell a)
    (hb : mapCell₁ (faceMap X 0) u.1 = cell b) (hc : mapCell₁ (faceMap X 1) u.1 = cell c) :
    ∃ v : (Hom (triObj σ hσ) (triObj σ' hσ')).Object, mapCell₁ (triι x y z) v.1 = u.1 := by
  have hm : u.1 ∈ (triSubcomplex x y z _).obj _ :=
    ⟨(congrArg (· ∈ _) ha).mpr a.1.2, (congrArg (· ∈ _) hb).mpr b.1.2,
      (congrArg (· ∈ _) hc).mpr c.1.2⟩
  obtain ⟨v, hv⟩ := exists_hom_of_injective (triι x y z) (fun _ _ _ _ e => Subtype.ext e)
    (s := triObj σ hσ) (t := triObj σ' hσ') u ⟨u.1, hm⟩ rfl
  exact ⟨v, congrArg Subtype.val hv⟩

end Lift

section Composite

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} {x y z : X.Obj}
  {W V₁ V₂ V₃ : NUpleSimplicialSpace.{u} (n + 1)}

/-- Strict triangles, and cells between them with prescribed faces, give a natural composite
along any map out of the space of strict triangles that commutes with the faces. -/
theorem isNaturalCompositeAt_of_triangles {p : triSpace x y z ⟶ W} {φ₁ : W ⟶ V₁} {φ₂ : W ⟶ V₂}
    {φ₃ : W ⟶ V₃} {ψ₁ : Hom x y ⟶ V₁} {ψ₂ : Hom y z ⟶ V₂} {ψ₃ : Hom x z ⟶ V₃}
    (e₁ : p ≫ φ₁ = triFace₂ x y z ≫ ψ₁) (e₂ : p ≫ φ₂ = triFace₀ x y z ≫ ψ₂)
    (e₃ : p ≫ φ₃ = triFace₁ x y z ≫ ψ₃) (h₁ : IsCompleteNFoldSegal V₁)
    (h₂ : IsCompleteNFoldSegal V₂) (h₃ : IsCompleteNFoldSegal V₃) {T : Type*} {S : T → T → Type*}
    {f : T → (Hom x y).Object} {g : T → (Hom y z).Object} {h : T → (Hom x z).Object}
    {Fm : ∀ {τ τ' : T}, S τ τ' → (V₁.homSpace (objMap ψ₁ (f τ)) (objMap ψ₁ (f τ'))).Obj}
    {Gm : ∀ {τ τ' : T}, S τ τ' → (V₂.homSpace (objMap ψ₂ (g τ)) (objMap ψ₂ (g τ'))).Obj}
    {Km : ∀ {τ τ' : T}, S τ τ' → (V₃.homSpace (objMap ψ₃ (h τ)) (objMap ψ₃ (h τ'))).Obj}
    (σ : T → Simplices X 2)
    (hσ : ∀ τ, Canon.MultiSimplicialSpace.IsComposite (f τ) (g τ) (h τ) (σ τ))
    (hs : ∀ {τ τ' : T} (s : S τ τ'), ∃ (u : (Hom (σ τ) (σ τ')).Object)
      (a : (Hom (f τ) (f τ')).Object) (b : (Hom (g τ) (g τ')).Object)
      (c : (Hom (h τ) (h τ')).Object),
      mapCell₁ (faceMap X 2) u.1 = cell a ∧ mapCell₁ (faceMap X 0) u.1 = cell b ∧
        mapCell₁ (faceMap X 1) u.1 = cell c ∧
        IsEquivalentObj _ (objMap (homToMap ψ₁ (f τ) (f τ')) a) (Fm s) ∧
        IsEquivalentObj _ (objMap (homToMap ψ₂ (g τ) (g τ')) b) (Gm s) ∧
        IsEquivalentObj _ (objMap (homToMap ψ₃ (h τ) (h τ')) c) (Km s)) :
    TensorCat.TCPresentation.IsNaturalCompositeAt φ₁ φ₂ φ₃ (fun τ => objMap ψ₁ (f τ))
      (fun τ => objMap ψ₂ (g τ)) (fun τ => objMap ψ₃ (h τ)) Fm Gm Km
      (fun τ => objMap p (triObj (σ τ) (hσ τ))) := by
  have v₁ : ∀ τ, objMap φ₁ (objMap p (triObj (σ τ) (hσ τ))) = objMap ψ₁ (f τ) := fun τ =>
    (congrArg (fun χ => objMap χ (triObj (σ τ) (hσ τ))) e₁).trans
      (congrArg (objMap ψ₁) (objMap_triFace₂_triObj (σ τ) (hσ τ)))
  have v₂ : ∀ τ, objMap φ₂ (objMap p (triObj (σ τ) (hσ τ))) = objMap ψ₂ (g τ) := fun τ =>
    (congrArg (fun χ => objMap χ (triObj (σ τ) (hσ τ))) e₂).trans
      (congrArg (objMap ψ₂) (objMap_triFace₀_triObj (σ τ) (hσ τ)))
  have v₃ : ∀ τ, objMap φ₃ (objMap p (triObj (σ τ) (hσ τ))) = objMap ψ₃ (h τ) := fun τ =>
    (congrArg (fun χ => objMap χ (triObj (σ τ) (hσ τ))) e₃).trans
      (congrArg (objMap ψ₃) (objMap_triFace₁_triObj (σ τ) (hσ τ)))
  refine isNaturalCompositeAt_of_arrowImage φ₁ φ₂ φ₃ h₁ h₂ h₃ (S := S) (fun τ => objMap ψ₁ (f τ))
    (fun τ => objMap ψ₂ (g τ)) (fun τ => objMap ψ₃ (h τ)) (fun s => Fm s) (fun s => Gm s)
    (fun s => Km s)
    (fun τ => objMap p (triObj (σ τ) (hσ τ))) v₁ v₂ v₃ fun {τ τ'} s => ?_
  obtain ⟨u, a, b, c, ha, hb, hc, ea, eb, ec⟩ := hs s
  obtain ⟨v, hv⟩ := exists_triSpace_hom (hσ τ) (hσ τ') u ha hb hc
  refine ⟨objMap (homToMap p _ _) v, ⟨_, ?_, ea⟩, ⟨_, ?_, eb⟩, ⟨_, ?_, ec⟩⟩
  · exact arrowImage_strictArrowImage_of_comm p φ₁ _ ψ₁ e₁ ⟨_, _, v⟩ (q := ⟨_, _, a⟩)
      (strictHom_sigma_ext _ _ (objMap_triFace₂_triObj (σ τ) (hσ τ))
        (objMap_triFace₂_triObj (σ τ') (hσ τ'))
        (Subtype.ext ((congrArg (mapCell₁ (faceMap X 2)) hv).trans ha)))
  · exact arrowImage_strictArrowImage_of_comm p φ₂ _ ψ₂ e₂ ⟨_, _, v⟩ (q := ⟨_, _, b⟩)
      (strictHom_sigma_ext _ _ (objMap_triFace₀_triObj (σ τ) (hσ τ))
        (objMap_triFace₀_triObj (σ τ') (hσ τ'))
        (Subtype.ext ((congrArg (mapCell₁ (faceMap X 0)) hv).trans hb)))
  · exact arrowImage_strictArrowImage_of_comm p φ₃ _ ψ₃ e₃ ⟨_, _, v⟩ (q := ⟨_, _, c⟩)
      (strictHom_sigma_ext _ _ (objMap_triFace₁_triObj (σ τ) (hσ τ))
        (objMap_triFace₁_triObj (σ τ') (hσ τ'))
        (Subtype.ext ((congrArg (mapCell₁ (faceMap X 1)) hv).trans hc)))

end Composite

/-- Strict triangles with given faces and cells between them with given outer faces and, up to a
path, a given remaining face give a natural composite along maps into complete spaces. -/
theorem isNaturalCompositeAt_image_of_triangles {n : ℕ} {A : NUpleSimplicialSpace.{u} (n + 2)}
    {x y z : A.Obj} {W V₁ V₂ V₃ : NUpleSimplicialSpace.{u} (n + 1)} {p : triSpace x y z ⟶ W}
    {φ₁ : W ⟶ V₁} {φ₂ : W ⟶ V₂} {φ₃ : W ⟶ V₃} {ψ₁ : Hom x y ⟶ V₁} {ψ₂ : Hom y z ⟶ V₂}
    {ψ₃ : Hom x z ⟶ V₃} (e₁ : p ≫ φ₁ = triFace₂ x y z ≫ ψ₁) (e₂ : p ≫ φ₂ = triFace₀ x y z ≫ ψ₂)
    (e₃ : p ≫ φ₃ = triFace₁ x y z ≫ ψ₃) (h₁ : IsCompleteNFoldSegal V₁)
    (h₂ : IsCompleteNFoldSegal V₂) (h₃ : IsCompleteNFoldSegal V₃)
    {χ₁ : ∀ a b : (Hom x y).Object, Hom a b ⟶ V₁.homSpace (objMap ψ₁ a) (objMap ψ₁ b)}
    {χ₂ : ∀ a b : (Hom y z).Object, Hom a b ⟶ V₂.homSpace (objMap ψ₂ a) (objMap ψ₂ b)}
    {χ₃ : ∀ a b : (Hom x z).Object, Hom a b ⟶ V₃.homSpace (objMap ψ₃ a) (objMap ψ₃ b)}
    (hχ₁ : χ₁ = homToMap ψ₁) (hχ₂ : χ₂ = homToMap ψ₂) (hχ₃ : χ₃ = homToMap ψ₃)
    {T : Type*} {S : T → T → Type*} {F : T → (Hom x y).Object} {G : T → (Hom y z).Object}
    {K : T → (Hom x z).Object} (σ : T → Simplices A 2)
    (hσ : ∀ τ, Canon.MultiSimplicialSpace.IsComposite (F τ) (G τ) (K τ) (σ τ))
    {Fm : ∀ {τ τ' : T}, S τ τ' → (Hom (F τ) (F τ')).Object}
    {Gm : ∀ {τ τ' : T}, S τ τ' → (Hom (G τ) (G τ')).Object}
    {Km : ∀ {τ τ' : T}, S τ τ' → (Hom (K τ) (K τ')).Object}
    (hs : ∀ {τ τ' : T} (s : S τ τ'),
      ∃ (ω : (Hom (σ τ) (σ τ')).Object) (w : (Hom (K τ) (K τ')).Object),
        mapCell₁ (faceMap A 2) ω.1 = cell (Fm s) ∧ mapCell₁ (faceMap A 0) ω.1 = cell (Gm s) ∧
          mapCell₁ (faceMap A 1) ω.1 = cell w ∧ SSet.π₀.mk w = SSet.π₀.mk (Km s)) :
    TensorCat.TCPresentation.IsNaturalCompositeAt φ₁ φ₂ φ₃ (fun τ => objMap ψ₁ (F τ))
      (fun τ => objMap ψ₂ (G τ)) (fun τ => objMap ψ₃ (K τ)) (fun s => objMap (χ₁ _ _) (Fm s))
      (fun s => objMap (χ₂ _ _) (Gm s)) (fun s => objMap (χ₃ _ _) (Km s))
      (fun τ => objMap p (triObj (σ τ) (hσ τ))) := by
  subst hχ₁ hχ₂ hχ₃
  refine isNaturalCompositeAt_of_triangles e₁ e₂ e₃ h₁ h₂ h₃ σ hσ fun {τ τ'} s => ?_
  obtain ⟨ω, w, h₂, h₀, h₁, hw⟩ := hs s
  exact ⟨ω, _, _, w, h₂, h₀, h₁, IsEquivalentObj.refl _ _, IsEquivalentObj.refl _ _,
    (isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace h₃ _ _) _ _).2
      (congrArg (SSet.mapπ₀ ((homToMap ψ₃ _ _).app (op (zeroIndex n)))) hw)⟩

end HigherCat.Bridge
