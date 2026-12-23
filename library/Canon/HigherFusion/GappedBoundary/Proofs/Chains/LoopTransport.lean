/-
Categories of double loops carried between the levels of an embedding of `Fus`.
-/
import Canon.FusionFieldTheory.Proofs.Core.Endpoints
import Canon.FusionFieldTheory.Proofs.Extension.ComponentHoms
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.LoopExists
import Canon.HigherFusion.GappedBoundary.Proofs.FusDuals.Main
import Canon.Lemmas.HigherCat.LoopActionUnit
import Canon.Lemmas.HigherFusion.GappedBoundary.Chains.LoopUnique
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopPullback
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopTransfer

/-!
# Double loops along maps

Levelwise weak equivalences, fully faithful maps and the inclusion of `Fus` induce equivalences on
the homotopy categories of double loops, so comparisons with a braided category move both ways
along them, and between equivalent objects.  Hence a category of double loops of a fusion
category `Φ` among finite tensor categories is one of the image of `Φ` in the fully dualizable
part of a 3-category that contains `Fus`.

## Main results

* `HigherFusion.isEquivalence_loopMap_of_isWeakEquivalence`, `_of_isDwyerKanEquivalence`,
  `_fusGamma`: the equivalences on double loops.
* `HigherFusion.exists_loopComparisons_map`: comparisons carried forward along such a map.
* `HigherFusion.exists_loopComparisons_of_isEquivalentObj`: between equivalent objects.
* `HigherFusion.FusEmbedding.exists_loopComparisons_incl`: into the fully dualizable part.
-/

universe u v w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace TensorCat

noncomputable section

namespace HigherFusion

section Maps

variable {n : ℕ}

/-- A levelwise weak equivalence is an equivalence on double loops. -/
theorem isEquivalence_loopMap_of_isWeakEquivalence {X X' : NUpleSimplicialSpace.{u} (n + 3)}
    (hX : IsCompleteNFoldSegal X) (hX' : IsCompleteNFoldSegal X') (g : X ⟶ X')
    (hg : ∀ M, IsWeakEquivalence (g.app M)) {x : X.Obj} {x' : X'.Obj} (h : objMap g x = x') :
    (hoCat.map (loopMap g h)).IsEquivalence :=
  FusionFieldTheory.Core.isEquivalence_map_homSpaceMapOfEq
    (isCompleteNFoldSegal_homSpace hX x x) (isCompleteNFoldSegal_homSpace hX' x' x')
    (isWeakEquivalence_homSpaceMapOfEq_app g h h (fun M => hX.2.1 M.unop)
      (fun M => hX'.2.1 M.unop) hg) _ _

/-- A Dwyer–Kan equivalence induces one between spaces of arrows with given images. -/
theorem isDwyerKanEquivalence_homSpaceMapOfEq {X X' : NUpleSimplicialSpace.{u} (n + 1)}
    {g : X ⟶ X'} (hg : IsDwyerKanEquivalence g) {a b : X.Obj} {a' b' : X'.Obj}
    (ha : objMap g a = a') (hb : objMap g b = b') :
    IsDwyerKanEquivalence (homSpaceMapOfEq g ha hb) := by
  subst ha hb
  exact hg.2 a b

/-- A map fully faithful at an object is an equivalence on its double loops. -/
theorem isEquivalence_loopMap_of_isDwyerKanEquivalence {X X' : NUpleSimplicialSpace.{u} (n + 3)}
    (hX : IsCompleteNFoldSegal X) (hX' : IsCompleteNFoldSegal X') (g : X ⟶ X') {x : X.Obj}
    {x' : X'.Obj} (hg : IsDwyerKanEquivalence (homSpaceMap g x x)) (h : objMap g x = x') :
    (hoCat.map (loopMap g h)).IsEquivalence := by
  subst h
  exact HoCatSanity.hoCat.map_isEquivalence_of_isNFoldSegal
    (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace hX x x) _ _).1
    (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace hX' _ _) _ _).1 _
    (isDwyerKanEquivalence_homSpaceMapOfEq hg _ _)

/-- Maps of double loops compose. -/
theorem loopMap_comp {X X' X'' : NUpleSimplicialSpace.{u} (n + 3)} (g : X ⟶ X') (g' : X' ⟶ X'')
    {x : X.Obj} {x' : X'.Obj} {x'' : X''.Obj} (h : objMap g x = x') (h' : objMap g' x' = x'')
    (h'' : objMap (g ≫ g') x = x'') : loopMap (g ≫ g') h'' = loopMap g h ≫ loopMap g' h' := by
  have key : ∀ (m : X.homSpace x x ⟶ X''.homSpace x'' x'')
      (_ : m = homSpaceMapOfEq g h h ≫ homSpaceMapOfEq g' h' h')
      (e : objMap m (X.idHom x) = X''.idHom x''),
      homSpaceMapOfEq m e e = loopMap g h ≫ loopMap g' h' := fun m hm e => by
    subst hm
    exact homSpaceMapOfEq_comp _ _ _ _ _ _ _ _
  exact key _ (homSpaceMapOfEq_comp g g' h h h' h' h'' h'') _

/-- Two maps that are equivalences on double loops compose to one. -/
theorem isEquivalence_loopMap_comp {X X' X'' : NUpleSimplicialSpace.{u} (n + 3)} (g : X ⟶ X')
    (g' : X' ⟶ X'') {x : X.Obj} {x' : X'.Obj} {x'' : X''.Obj} (h : objMap g x = x')
    (h' : objMap g' x' = x'') [(hoCat.map (loopMap g h)).IsEquivalence]
    [(hoCat.map (loopMap g' h')).IsEquivalence] (h'' : objMap (g ≫ g') x = x'') :
    (hoCat.map (loopMap (g ≫ g') h'')).IsEquivalence := by
  rw [loopMap_comp g g' h h' h'', hoCat.map_comp]
  infer_instance

variable {B : Type w} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]

/-- **Comparisons carried forward.** Along a map that is an equivalence on double loops,
comparisons at an object give comparisons at its image with the same braided category. -/
theorem exists_loopComparisons_map {X X' : NUpleSimplicialSpace.{u} (n + 3)}
    (hX : IsCompleteNFoldSegal X) (hX' : IsCompleteNFoldSegal X') (g : X ⟶ X') {x : X.Obj}
    {x' : X'.Obj} (h : objMap g x = x') [(hoCat.map (loopMap g h)).IsEquivalence]
    (c : GridComparisons X x B) :
    ∃ c' : GridComparisons X' x' B,
      Nonempty (hoCat.map (loopMap g h) ⋙ c'.realize ≅ c.realize) := by
  obtain ⟨B₁, _, _, _, ⟨c₁⟩⟩ := exists_loopComparisons (x := x') hX'
  obtain ⟨H, _, _, ⟨i⟩⟩ := exists_braided_of_loopComparisons (c₁.pullback g h) c hX
  exact ⟨c₁.push H, ⟨i⟩⟩

/-- Comparisons at an object give comparisons at an equivalent one, related through the paths
between them. -/
theorem exists_loopComparisons_of_isEquivalentObj {X : NUpleSimplicialSpace.{u} (n + 3)}
    (hX : IsCompleteNFoldSegal X) {a a' : X.Obj} (e : IsEquivalentObj X a a')
    (c : GridComparisons X a B) :
    ∃ (γ : (pathUple X).Obj) (h₀ : objMap (pathUple.ev X 0) γ = a)
      (h₁ : objMap (pathUple.ev X 1) γ = a') (c' : GridComparisons X a' B),
      Nonempty (hoCat.map (loopMap (pathUple.ev X 1) h₁) ⋙ c'.realize ≅
        hoCat.map (loopMap (pathUple.ev X 0) h₀) ⋙ c.realize) := by
  obtain ⟨γ, h₀, h₁⟩ := FusionFieldTheory.Core.exists_pathUple_obj hX e
  have hP := FusionFieldTheory.Core.isCompleteNFoldSegal_pathUple hX
  have hw := fun i {b : X.Obj} (hb : objMap (pathUple.ev X i) γ = b) =>
    isEquivalence_loopMap_of_isWeakEquivalence hP hX _
      (fun M => isWeakEquivalence_pathSpace_ev (X.obj M) i) hb
  have := hw 0 h₀
  have := hw 1 h₁
  obtain ⟨c', i⟩ := exists_loopComparisons_map hP hX (pathUple.ev X 1) h₁
    (c.pullback (pathUple.ev X 0) h₀)
  exact ⟨γ, h₀, h₁, c', i⟩

end Maps

section Fus

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)

/-- An isomorphism of multiple simplicial spaces is an equivalence of homotopy categories. -/
theorem isEquivalence_map_of_isIso {m : ℕ} {Z Z' : NUpleSimplicialSpace.{u} (m + 1)} (f : Z ⟶ Z')
    [IsIso f] : (hoCat.map f).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (hoCat.map f) (hoCat.map (inv f))
    (eqToIso (by rw [← hoCat.map_comp, IsIso.hom_inv_id, hoCat.map_id]))
    (eqToIso (by rw [← hoCat.map_comp, IsIso.inv_hom_id, hoCat.map_id]))).isEquivalence_functor

/-- `Fus` has all double loops of its objects. -/
theorem isEquivalence_loopMap_fusGamma {x : ((fusGamma P).obj (1 : ℕ)).Obj}
    {x' : (A.obj (1 : ℕ)).Obj} (h : objMap ((fusGamma.ι P).app (1 : ℕ)) x = x') :
    (hoCat.map (loopMap ((fusGamma.ι P).app (1 : ℕ)) h)).IsEquivalence :=
  haveI : IsIso (loopMap ((fusGamma.ι P).app (1 : ℕ)) h) :=
    FusionFieldTheory.isIso_twoHom_part (fusGamma_part P) h h
      (objMap_homSpaceMapOfEq_idHom _ h) (objMap_homSpaceMapOfEq_idHom _ h)
  isEquivalence_map_of_isIso _

end Fus

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)
  {B : Type w} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]

/-- The model maps to finite tensor categories by an equivalence on double loops. -/
theorem isEquivalence_loopMap_toTC (y : (E.model.obj (1 : ℕ)).Obj) :
    (hoCat.map (loopMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ))
      (rfl : objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) y = _))).IsEquivalence :=
  have := isEquivalence_loopMap_of_isWeakEquivalence (E.model_complete.2 _)
    ((isFullyDualizableCategory_fusGamma E.pres).1.2 _) (E.toFus.app (1 : ℕ))
    (E.toFus_weakEquivalence _) (rfl : objMap (E.toFus.app (1 : ℕ)) y = _)
  have := isEquivalence_loopMap_fusGamma E.pres
    (rfl : objMap ((fusGamma.ι E.pres).app (1 : ℕ)) (objMap (E.toFus.app (1 : ℕ)) y) = _)
  isEquivalence_loopMap_comp (E.toFus.app (1 : ℕ)) ((fusGamma.ι E.pres).app (1 : ℕ)) rfl rfl rfl

/-- The model maps to the fully dualizable part by an equivalence on double loops. -/
theorem isEquivalence_loopMap_incl (y : (E.model.obj (1 : ℕ)).Obj) :
    (hoCat.map (loopMap (E.incl.app (1 : ℕ))
      (rfl : objMap (E.incl.app (1 : ℕ)) y = _))).IsEquivalence :=
  isEquivalence_loopMap_of_isDwyerKanEquivalence (E.model_complete.2 _)
    (E.isPart.2.1.2.1.2 _) _ (E.fullyFaithful y y) rfl

/-- **Double loops in the fully dualizable part.** For an object `y` of the model whose image
among finite tensor categories is equivalent to `Φ`, comparisons of the double loops at `Φ` with
a braided category give comparisons of the double loops of the image of `y` in the part, carried
through those of `y`. -/
theorem exists_loopComparisons_incl {Φ : FinTensorCat.{0, 0, 1} ℂ}
    {y : (E.model.obj (1 : ℕ)).Obj}
    (hy : IsEquivalentObj (E.tc.obj (1 : ℕ))
      (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) y) (E.pres.obj Φ))
    (c : GridComparisons (E.tc.obj (1 : ℕ)) (E.pres.obj Φ) B) :
    ∃ (γ : (pathUple (E.tc.obj (1 : ℕ))).Obj)
      (h₀ : objMap (pathUple.ev (E.tc.obj (1 : ℕ)) 0) γ = E.pres.obj Φ)
      (h₁ : objMap (pathUple.ev (E.tc.obj (1 : ℕ)) 1) γ =
        objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) y)
      (c₁ : GridComparisons (E.tc.obj (1 : ℕ))
        (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) y) B)
      (c' : GridComparisons (E.part.obj (1 : ℕ)) (objMap (E.incl.app (1 : ℕ)) y) B),
      Nonempty (hoCat.map (loopMap (pathUple.ev _ 1) h₁) ⋙ c₁.realize ≅
        hoCat.map (loopMap (pathUple.ev _ 0) h₀) ⋙ c.realize) ∧
      Nonempty (hoCat.map (loopMap (E.incl.app (1 : ℕ))
          (rfl : objMap (E.incl.app (1 : ℕ)) y = _)) ⋙ c'.realize ≅
        hoCat.map (loopMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ))
          (rfl : objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) y = _)) ⋙ c₁.realize) := by
  have := E.isEquivalence_loopMap_toTC y
  have := E.isEquivalence_loopMap_incl y
  obtain ⟨γ, h₀, h₁, c₁, i⟩ :=
    exists_loopComparisons_of_isEquivalentObj E.pres.complete (isEquivalentObj_symm hy) c
  obtain ⟨c', j⟩ := exists_loopComparisons_map (E.model_complete.2 _) (E.isPart.2.1.2.1.2 _)
    (E.incl.app (1 : ℕ)) rfl (c₁.pullback ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) rfl)
  exact ⟨γ, h₀, h₁, c₁, c', i, j⟩

end FusEmbedding

end HigherFusion
