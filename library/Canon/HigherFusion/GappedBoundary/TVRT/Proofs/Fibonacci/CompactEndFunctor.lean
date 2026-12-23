/-
Endomorphisms of the identity of a central algebra in a space presented by braided fusion
categories.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.LabelsTwo
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.EndTransport
import Canon.Lemmas.FurtherProofs.TVRT.Fibonacci.CompactEnd

/-!
# Compact endofunctors as endomorphisms

In a space presented by `BrFus` the endomorphisms of the identity of a central algebra form the
category of its compact centred endofunctors.

* `FurtherProofs.TVRT.exists_endComparisons_of_isEquivalentObj`: comparisons of endomorphisms
  pass to equivalent objects.
* `FurtherProofs.TVRT.compactEndClass`: the class of an endofunctor.
* `FurtherProofs.TVRT.exists_compactEnd_functor`: the equivalence.
-/

open CategoryTheory MonoidalCategory Simplicial PrTensor HigherFusion HigherCat
  HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading FusionFieldTheory.Core

universe u v w

noncomputable section

namespace FurtherProofs.TVRT

/-- Comparisons of the endomorphisms of an object pass to equivalent objects. -/
theorem exists_endComparisons_of_isEquivalentObj {n : ℕ} {Y : NUpleSimplicialSpace.{u} (n + 2)}
    (hY : IsCompleteNFoldSegal Y) {y y' : Y.Obj} (h : IsEquivalentObj Y y y') {B : Type w}
    [Category.{v} B] [MonoidalCategory B] (c : EndComparisons Y y' B) :
    Nonempty (EndComparisons Y y B) := by
  have hP := isCompleteNFoldSegal_pathUple hY
  obtain ⟨γ, h₀, h₁⟩ := exists_pathUple_obj hY h
  have := isEquivalence_map_homSpaceMapOfEq hP hY
    (fun M => isWeakEquivalence_pathSpace_ev (Y.obj M) 0) h₀ h₀
  have := isEquivalence_map_homSpaceMapOfEq hP hY
    (fun M => isWeakEquivalence_pathSpace_ev (Y.obj M) 1) h₁ h₁
  obtain ⟨c', -⟩ := exists_endComparisons_map hP hY (pathUple.ev Y 0) h₀
    (c.pullback (pathUple.ev Y 1) h₁)
  exact ⟨c'⟩

/-- The identity of an object corresponds to the unit. -/
theorem nonempty_realize_idHom_iso {n : ℕ} {Y : NUpleSimplicialSpace.{u} (n + 2)} {y : Y.Obj}
    {B : Type w} [Category.{v} B] [MonoidalCategory B] (c : EndComparisons Y y B) :
    Nonempty (c.realize.obj (hoCat.mk (Y.idHom y)) ≅ 𝟙_ B) := by
  have e := (c.unitIso.app (hoCat.mk (idChain Y y ⦋0⦌))).symm
  exact ⟨eqToIso (congrArg (fun z => c.realize.obj (hoCat.mk z))
    (objMap_chainEdge_idChain y (SimplexCategory.σ (0 : Fin 1))).symm) ≪≫ e⟩

variable {S : SubBrTens ℂ} (hS : S.IsBrFus) {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4}
  (P : BrTensPresentation S D) {X Y : S.Obj} (C : S.One X Y)

/-- The regular bimodule category of a 1-morphism as a 2-morphism. -/
def regularTwo : S.Two C C :=
  ⟨CenteredBimod.regular C.1, S.two_regular C.2⟩

variable {C} in
include hS in
/-- The endofunctors of the regular bimodule category in `BrFus` are the compact ones. -/
theorem three_iff_isThree (F : (regularTwo C).1 ⟶ (regularTwo C).1) :
    S.three F ↔ SubBrTens.IsBrFus.IsThree F :=
  hS.2.2.2.2 (M := regularTwo C) (N := regularTwo C) F

/-- A compact endofunctor as a 3-morphism of `BrFus`. -/
def compactThree (F : CompactEnd C.1) : S.Three (regularTwo C) (regularTwo C) :=
  ⟨F.1, (three_iff_isThree hS F.1).2 F.2⟩

/-- The class of a compact endofunctor. -/
def compactEndClass : CompactEnd C.1 ⥤
    hoCat ((((D.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).homSpace (P.one C) (P.one C)).homSpace
      (P.two (regularTwo C)) (P.two (regularTwo C))) where
  obj F := hoCat.mk (P.three (compactThree hS C F))
  map {F G} η := fourClass P (f := compactThree hS C F) (g := compactThree hS C G) η.hom
  map_id F := fourClass_id P (compactThree hS C F)
  map_comp {F G H} η θ := (fourClass_comp P (f := compactThree hS C F) (g := compactThree hS C G)
    (h := compactThree hS C H) η.hom θ.hom).symm

/-- Every arrow is the class of one transformation. -/
instance : (compactEndClass hS P C).Faithful where
  map_injective {F G} _ _ h := ObjectProperty.hom_ext _
    ((bijective_fourClass P (compactThree hS C F) (compactThree hS C G)).1 h)

instance : (compactEndClass hS P C).Full where
  map_surjective {F G} φ :=
    have ⟨η, h⟩ := (bijective_fourClass P (compactThree hS C F) (compactThree hS C G)).2 φ
    ⟨ObjectProperty.homMk η, h⟩

instance : (compactEndClass hS P C).EssSurj where
  mem_essImage x := by
    obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 x
    obtain ⟨f, h⟩ := P.three_essSurj x
    exact ⟨⟨f.1, (three_iff_isThree hS f.1).1 f.2⟩, hoCat.nonempty_iso_of_isEquivalentObj h⟩

/-- The classes of compact endofunctors are all endomorphisms. -/
instance : (compactEndClass hS P C).IsEquivalence where

include hS in
/-- **Endomorphisms of a central algebra.** The endomorphisms of the identity of a central algebra
in a space presented by `BrFus` are its compact endofunctors, the identity being the unit. -/
theorem exists_compactEnd_functor {B : Type w} [Category.{v} B] [MonoidalCategory B]
    (c : EndComparisons (((D.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).homSpace (P.one C)
      (P.one C)) (((D.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).idHom (P.one C)) B) :
    ∃ G : CompactEnd C.1 ⥤ B, G.IsEquivalence ∧
      ∀ F : CompactEnd C.1, Nonempty (F.1 ≅ 𝟙 _) → Nonempty (G.obj F ≅ 𝟙_ B) := by
  obtain ⟨c'⟩ := exists_endComparisons_of_isEquivalentObj (isComplete_twoHom P C C)
    (P.two_regular C) c
  refine ⟨compactEndClass hS P C ⋙ c'.realize, @Functor.isEquivalence_trans _ _ _ _ _ _ _ _
    inferInstance c'.isEquivalence, fun F ⟨i⟩ => ?_⟩
  obtain ⟨j⟩ := hoCat.nonempty_iso_of_isEquivalentObj (P.three_id (regularTwo C))
  obtain ⟨e⟩ := nonempty_realize_idHom_iso c'
  have h1 := (three_iff_isThree hS _).1 (S.three_id (regularTwo C).2)
  exact ⟨c'.realize.mapIso ((compactEndClass hS P C).mapIso
    (ObjectProperty.isoMk _ (Y := ⟨𝟙 _, h1⟩) i) ≪≫ j) ≪≫ e⟩

end FurtherProofs.TVRT

end
