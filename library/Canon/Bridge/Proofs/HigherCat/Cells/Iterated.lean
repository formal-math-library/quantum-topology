import Canon.Bridge.Proofs.HigherCat.Cells.Strict
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.HomSpaceKan
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.HomFibrant

/-!
# Iterated spaces of morphisms

The comparison `HigherCat.homTo` iterates: a map that is a weak homotopy equivalence at every
level induces such maps on spaces of arrows, so the strict 2- and 3-morphisms of an injectively
fibrant 3-uple space map by weak homotopy equivalences to the iterated spaces of arrows
(`HigherCat.homTo₂`, `HigherCat.homTo₃`).
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

namespace HigherCat

open NUpleSimplicialSpace

variable {n : ℕ}

/-- A map that is a weak homotopy equivalence at every level, between spaces with Kan levels,
induces such maps on spaces of arrows. -/
theorem isWeakEquivalence_homSpaceMap_app {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y)
    (hX : ∀ k, SSet.KanComplex (X.obj k)) (hY : ∀ k, SSet.KanComplex (Y.obj k))
    (hf : ∀ k, IsWeakEquivalence (f.app k)) (x y : X.Obj) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((homSpaceMap f x y).app k) := by
  have : SSet.KanComplex ((X.curry _⦋1⦌).obj k) := hX _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj k) := hX _
  have : SSet.KanComplex ((Y.curry _⦋1⦌).obj k) := hY _
  have : SSet.KanComplex ((Y.curry _⦋0⦌).obj k) := hY _
  have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
      (Δ[0] : SSet.{u})).obj k) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj k) := kanComplex_tensor _ _
  have : SSet.KanComplex ((Y.curry _⦋0⦌ ⊗ Y.curry _⦋0⦌).obj k) := kanComplex_tensor _ _
  have h₁ : IsWeakEquivalence (((curryMap f).app (op ⦋1⦌)).app k) := hf _
  have h₀ : IsWeakEquivalence (((curryMap f).app (op ⦋0⦌)).app k) := hf _
  have h : IsWeakEquivalence (((curryMap f).app (op ⦋0⦌) ⊗ₘ (curryMap f).app (op ⦋0⦌)).app k) :=
    isWeakEquivalence_tensorHom_of_kanComplex h₀ h₀
  have h₂ : IsWeakEquivalence
      (NatTrans.app (𝟙 ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{u}))) k) :=
    isWeakEquivalence_id _
  dsimp only [homSpaceMap, hoPullbackFunctor.map]
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence h₁ h₂ h _ _

/-- The levels of an injectively fibrant space are Kan complexes. -/
theorem kanComplex_of_isInjectivelyFibrant {X : NUpleSimplicialSpace.{u} n}
    (hX : Canon.IsInjectivelyFibrant X) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex (X.obj k) :=
  Canon.IsInjectivelyFibrant.kanComplex_obj hX k

/-- The strict space of morphisms of `X` mapped to the space of arrows of `Y` along a map
`φ : X ⟶ Y`. -/
noncomputable def homToMap {X Y : NUpleSimplicialSpace.{u} (n + 1)} (φ : X ⟶ Y) (x y : X.Obj) :
    Canon.MultiSimplicialSpace.Hom x y ⟶ Y.homSpace (objMap φ x) (objMap φ y) :=
  homTo X x y ≫ homSpaceMap φ x y

/-- The identity morphism goes to the identity arrow of the image. -/
theorem objMap_homToMap_identity {X Y : NUpleSimplicialSpace.{u} (n + 1)} (φ : X ⟶ Y)
    (x : X.Obj) :
    objMap (homToMap φ x x) (Canon.MultiSimplicialSpace.identity x) = Y.idHom (objMap φ x) :=
  (congrArg (objMap (homSpaceMap φ x x)) (objMap_homTo_identity x)).trans
    (objMap_homSpaceMap_idHom φ x)

/-- Along a levelwise weak homotopy equivalence from an injectively fibrant space to one with
Kan levels the comparison is a weak homotopy equivalence at every level. -/
theorem isWeakEquivalence_homToMap {X Y : NUpleSimplicialSpace.{u} (n + 1)} (φ : X ⟶ Y)
    (hX : Canon.IsInjectivelyFibrant X) (hY : ∀ k, SSet.KanComplex (Y.obj k))
    (hφ : ∀ k, IsWeakEquivalence (φ.app k)) (x y : X.Obj)
    (k : (Fin n → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((homToMap φ x y).app k) :=
  (isWeakEquivalence_homTo hX x y k).comp
    (isWeakEquivalence_homSpaceMap_app φ (kanComplex_of_isInjectivelyFibrant hX) hY hφ x y k)

/-- The strict space of morphisms between two morphisms maps to the iterated space of
arrows. -/
noncomputable abbrev homTo₂ (X : NUpleSimplicialSpace.{u} 3) {x y : X.Obj}
    (M N : (Canon.MultiSimplicialSpace.Hom x y).Object) :
    Canon.MultiSimplicialSpace.Hom M N ⟶
      (X.homSpace x y).homSpace (objMap (homTo X x y) M) (objMap (homTo X x y) N) :=
  homToMap (homTo X x y) M N

/-- The strict space of morphisms between two 2-morphisms maps to the iterated space of
arrows. -/
noncomputable abbrev homTo₃ (X : NUpleSimplicialSpace.{u} 3) {x y : X.Obj}
    {M N : (Canon.MultiSimplicialSpace.Hom x y).Object}
    (F G : (Canon.MultiSimplicialSpace.Hom M N).Object) :
    Canon.MultiSimplicialSpace.Hom F G ⟶
      ((X.homSpace x y).homSpace (objMap (homTo X x y) M) (objMap (homTo X x y) N)).homSpace
        (objMap (homTo₂ X M N) F) (objMap (homTo₂ X M N) G) :=
  homToMap (homTo₂ X M N) F G

/-- For an injectively fibrant space the comparison of 2-morphisms is a weak homotopy
equivalence at every level. -/
theorem isWeakEquivalence_homTo₂ {X : NUpleSimplicialSpace.{u} 3}
    (hX : Canon.IsInjectivelyFibrant X) {x y : X.Obj}
    (M N : (Canon.MultiSimplicialSpace.Hom x y).Object) (k : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((homTo₂ X M N).app k) :=
  isWeakEquivalence_homToMap _ (Canon.MultiSimplicialSpace.isInjectivelyFibrant_hom x y hX)
    (kanComplex_homSpace_obj (kanComplex_of_isInjectivelyFibrant hX) x y)
    (isWeakEquivalence_homTo hX x y) M N k

/-- For an injectively fibrant space the comparison of 3-morphisms is a weak homotopy
equivalence at every level. -/
theorem isWeakEquivalence_homTo₃ {X : NUpleSimplicialSpace.{u} 3}
    (hX : Canon.IsInjectivelyFibrant X) {x y : X.Obj}
    {M N : (Canon.MultiSimplicialSpace.Hom x y).Object}
    (F G : (Canon.MultiSimplicialSpace.Hom M N).Object) (k : (Fin 0 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((homTo₃ X F G).app k) := by
  have hH := Canon.MultiSimplicialSpace.isInjectivelyFibrant_hom M N
    (Canon.MultiSimplicialSpace.isInjectivelyFibrant_hom x y hX)
  have hK := kanComplex_homSpace_obj (kanComplex_of_isInjectivelyFibrant hX) x y
  have hK' := kanComplex_homSpace_obj hK (objMap (homTo X x y) M) (objMap (homTo X x y) N)
  have h₂ := fun l => isWeakEquivalence_homTo₂ hX M N l
  exact isWeakEquivalence_homToMap (homTo₂ X M N) hH hK' h₂ F G k

end HigherCat
