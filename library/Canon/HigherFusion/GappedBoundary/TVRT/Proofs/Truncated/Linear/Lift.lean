/-
Endomorphisms of identities in a small higher category and in the next universe.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.LiftedTarget
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.Linear.Loops

/-!
# Endomorphisms of identities, one universe up

The endomorphisms of the identity of an object of a small 2-category are those in its lift to the
next universe, and the endomorphisms of the identity of the identity of an object of a small
3-category are those in a 3-category that is levelwise equivalent to its lift.

* `FurtherProofs.TVRT.linked_of_isIso`: the case of 2-categories.
* `FurtherProofs.TVRT.linked_of_lift`: the case of 3-categories.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace CobordismLurie.AnyUniverse AdditionalLemmas HigherFusion
open FusionFieldTheory

noncomputable section

universe u

namespace FurtherProofs.TVRT

section Spaces

/-- The two constructions of lifted paths agree. -/
theorem pathSpace_ofLift_eq {Z : SSet.{0}} {C : SSet.{u}} (γ : SSet.uliftFunctor.{u}.obj Z ⟶ C) :
    pathSpace.ofLift γ = pathUlift Z ≫ (ihom Δ[1]).map γ := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right, pathUlift, pathSpace.ofLift,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  rfl

/-- The two constructions of the map out of a lifted homotopy fibre product agree. -/
theorem hoPullback_ofLift_eq {X Y Z : SSet.{0}} {A B C : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}
    {p : A ⟶ C} {q : B ⟶ C} {α : SSet.uliftFunctor.{u}.obj X ⟶ A}
    {β β' : SSet.uliftFunctor.{u}.obj Y ⟶ B} {γ γ' : SSet.uliftFunctor.{u}.obj Z ⟶ C}
    (hβ : β = β') (hγ : γ = γ') (hf : SSet.uliftFunctor.{u}.map f ≫ γ' = α ≫ p)
    (hg : SSet.uliftFunctor.{u}.map g ≫ γ' = β' ≫ q) :
    hoPullback.ofLift α β γ (hγ ▸ hf) (hγ ▸ hβ ▸ hg) = hoPullbackUliftTo α β' γ' hf hg := by
  subst hβ hγ
  refine hoPullback.hom_ext ?_ ?_ ?_
  · simp [hoPullback.ofLift, hoPullbackUliftTo, hoPullbackUlift]
  · simp [hoPullback.ofLift, hoPullbackUliftTo, hoPullbackUlift]
  · simp [hoPullback.ofLift, hoPullbackUliftTo, hoPullbackUlift, pathSpace_ofLift_eq]

end Spaces

section Arrows

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)} {Y Y' : NUpleSimplicialSpace.{u} (n + 1)}
  (φ : X ⋙ SSet.uliftFunctor.{u} ⟶ Y)

/-- The two constructions of the map of lifted arrows agree. -/
theorem homSpaceOfLift_eq (x y : X.Obj) :
    homSpaceOfLift φ (rfl : objMap φ (ULift.up x) = _) (rfl : objMap φ (ULift.up y) = _) =
      homSpaceTo φ x y := by
  ext1
  funext K
  exact hoPullback_ofLift_eq (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (hom_ext _ _ rfl rfl) _ _

private theorem homSpaceTo_comp (f : Y ⟶ Y') (x y : X.Obj) :
    homSpaceTo (φ ≫ f) x y =
      homSpaceTo φ x y ≫ homSpaceMap f (objMap φ (ULift.up x)) (objMap φ (ULift.up y)) := by
  ext1
  funext K
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (hoPullbackUlift _ _ ≫ ·) ?_
  dsimp only [homSpaceMap, hoPullbackFunctor.map]
  erw [hoPullback.map_comp]
  exact hoPullback.map_congr _ _ rfl (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    (hom_ext _ _ rfl rfl)

/-- The map of lifted arrows is natural in the target. -/
theorem homSpaceOfLift_comp (f : Y ⟶ Y') {x y : X.Obj} {a b : Y.Obj} {a' b' : Y'.Obj}
    (ha : objMap φ (ULift.up x) = a) (hb : objMap φ (ULift.up y) = b) (ha' : objMap f a = a')
    (hb' : objMap f b = b') (hc : objMap (φ ≫ f) (ULift.up x) = a')
    (hd : objMap (φ ≫ f) (ULift.up y) = b') :
    homSpaceOfLift (φ ≫ f) hc hd = homSpaceOfLift φ ha hb ≫ homSpaceMapOfEq f ha' hb' := by
  subst ha hb ha' hb'
  refine (homSpaceOfLift_eq (φ ≫ f) x y).trans ((homSpaceTo_comp φ f x y).trans ?_)
  rw [homSpaceOfLift_eq]
  rfl

/-- Isomorphisms induce isomorphisms of the spaces of arrows. -/
theorem isIso_homSpaceOfLift [IsIso φ] {x y : X.Obj} {x' y' : Y.Obj}
    (hx : objMap φ (ULift.up x) = x') (hy : objMap φ (ULift.up y) = y') :
    IsIso (homSpaceOfLift φ hx hy) := by
  subst hx hy
  rw [homSpaceOfLift_eq]
  exact isIso_homSpaceTo φ x y

end Arrows

section Ends

/-- The functor of homotopy categories on the endomorphisms of an object. -/
theorem hoCatLift_homMk_comp_eqToHom {Z : NUpleSimplicialSpace.{0} 1}
    {W : NUpleSimplicialSpace.{u} 1} (φ : Z ⋙ SSet.uliftFunctor.{u} ⟶ W) {z : Z.Obj} {w : W.Obj}
    (h : objMap φ (ULift.up z) = w) (ℓ : (Z.homSpace z z).Obj) :
    (hoCatLift φ).map (hoCat.homMk ℓ) ≫ eqToHom (congrArg hoCat.mk h) =
      eqToHom (congrArg hoCat.mk h) ≫
        hoCat.homMk (objMap (homSpaceOfLift φ h h) (ULift.up ℓ)) := by
  subst h
  rw [hoCatLift_map_homMk, homSpaceOfLift_eq]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

variable {X : NUpleSimplicialSpace.{0} 2} {Y Y' : NUpleSimplicialSpace.{u} 2}

/-- Endomorphisms of identities in a small 2-category correspond to those in the next universe. -/
theorem linked_of_isIso (hX : IsCompleteNFoldSegal X) (hY : IsCompleteNFoldSegal Y)
    (φ : X ⋙ SSet.uliftFunctor.{u} ⟶ Y) [IsIso φ] {x : X.Obj} {y : Y.Obj}
    (h : objMap φ (ULift.up x) = y) :
    Linked (hoCat.mk (X.idHom x)) (hoCat.mk (Y.idHom y)) fun a b =>
      ∃ ℓ : (endId X x).Obj,
        a = hoCat.homMk ℓ ∧ b = hoCat.homMk (objMap (endIdOfLift φ h) (ULift.up ℓ)) := by
  have := isIso_homSpaceOfLift φ h h
  have := isEquivalence_hoCatLift (homSpaceOfLift φ h h) (isCompleteNFoldSegal_homSpace hX x x)
    (isCompleteNFoldSegal_homSpace hY y y)
  refine (Linked.of_functor (hoCatLift (homSpaceOfLift φ h h))
    (eqToIso (congrArg hoCat.mk (objMap_homSpaceOfLift_idHom φ h)))).mono ?_
  rintro _ _ ⟨ℓ, rfl, rfl⟩
  exact hoCatLift_homMk_comp_eqToHom _ (objMap_homSpaceOfLift_idHom φ h) ℓ

/-- The map of endomorphisms of identities is natural in the target. -/
theorem endIdOfLift_comp (φ : X ⋙ SSet.uliftFunctor.{u} ⟶ Y) (f : Y ⟶ Y') {x : X.Obj} {y : Y.Obj}
    {y' : Y'.Obj} (h : objMap φ (ULift.up x) = y) (h' : objMap f y = y')
    (h'' : objMap (φ ≫ f) (ULift.up x) = y') :
    endIdOfLift (φ ≫ f) h'' = endIdOfLift φ h ≫ endIdMap f h' := by
  have key : ∀ (ψ : X.homSpace x x ⋙ SSet.uliftFunctor.{u} ⟶ Y'.homSpace y' y')
      (_ : ψ = homSpaceOfLift φ h h ≫ homSpaceMapOfEq f h' h')
      (e : objMap ψ (ULift.up (X.idHom x)) = Y'.idHom y'),
      homSpaceOfLift ψ e e = endIdOfLift φ h ≫ endIdMap f h' := by
    rintro _ rfl e
    exact homSpaceOfLift_comp _ _ _ _ _ _ _ _
  exact key _ (homSpaceOfLift_comp φ f h h h' h' h'' h'') _

/-- The endomorphisms of the identity of the identity of an object of a small 3-category correspond
to those in a 3-category that is levelwise equivalent to its lift. -/
theorem linked_of_lift {X : NUpleSimplicialSpace.{0} 3} (hX : IsCompleteNFoldSegal X)
    {D : NUpleSimplicialSpace.{1} 3} (hD : IsCompleteNFoldSegal D)
    (η : X ⋙ SSet.uliftFunctor.{1} ⟶ D) (hη : ∀ M, IsWeakEquivalence (η.app M)) (v : X.Obj) :
    Linked (hoCat.mk ((X.homSpace v v).idHom (X.idHom v)))
      (hoCat.mk ((D.homSpace _ _).idHom (D.idHom (objMap η (ULift.up v))))) fun a b =>
      ∃ ℓ : (endId (X.homSpace v v) (X.idHom v)).Obj, a = hoCat.homMk ℓ ∧
        b = hoCat.homMk (objMap (endIdOfLift (homSpaceOfLift η rfl rfl)
          (objMap_homSpaceOfLift_idHom η rfl)) (ULift.up ℓ)) := by
  have hL := isCompleteNFoldSegal_uliftFunctor.{1} hX
  let v' : (liftedUple X).Obj := ULift.up v
  let ψ : X.homSpace v v ⋙ SSet.uliftFunctor.{1} ⟶ (liftedUple X).homSpace v' v' :=
    homSpaceOfLift (𝟙 _) rfl rfl
  have : IsIso ψ := isIso_homSpaceOfLift (𝟙 _) rfl rfl
  have e : homSpaceOfLift η rfl rfl = ψ ≫ homSpaceMap η v' v' :=
    homSpaceOfLift_comp (𝟙 _) η rfl rfl rfl rfl rfl rfl
  have h₁ := linked_of_isIso (isCompleteNFoldSegal_homSpace hX v v)
    (isCompleteNFoldSegal_homSpace hL v' v') ψ (objMap_homSpaceOfLift_idHom (𝟙 _) rfl)
  have h₂ := linked_of_map (homSpaceMap η v' v') (objMap_homSpaceMap_idHom η v')
    (Core.isEquivalence_map_homSpaceMapOfEq (isCompleteNFoldSegal_homSpace hL v' v')
      (isCompleteNFoldSegal_homSpace hD _ _) (isWeakEquivalence_homSpaceMapOfEq_app η rfl rfl
        (fun M => hL.2.1 M.unop) (fun M => hD.2.1 M.unop) hη) _ _)
  refine (h₁.trans h₂).mono ?_
  rintro _ _ ⟨ℓ, rfl, rfl⟩
  refine ⟨_, ⟨ℓ, rfl, rfl⟩, _, rfl, ?_⟩
  have key : ∀ (φ : X.homSpace v v ⋙ SSet.uliftFunctor.{1} ⟶ D.homSpace _ _)
      (_ : φ = ψ ≫ homSpaceMap η v' v') (h : objMap φ (ULift.up (X.idHom v)) = D.idHom _),
      endIdOfLift φ h = endIdOfLift ψ (objMap_homSpaceOfLift_idHom (𝟙 _) rfl) ≫
        endIdMap (homSpaceMap η v' v') (objMap_homSpaceMap_idHom η v') := by
    rintro _ rfl h
    exact endIdOfLift_comp _ _ _ _ _
  exact congrArg (fun t => hoCat.homMk (objMap t (ULift.up ℓ))) (key _ e _)

end Ends

end FurtherProofs.TVRT
