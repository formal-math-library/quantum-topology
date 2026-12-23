/-
Spaces of arrows do not depend on the choice of their ends in a path component.
-/
import Canon.HigherCat.DwyerKan
import Canon.HigherCat.HoCat.Witnesses.IsoEquivalent
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.HigherCat.LoopingBaseChange
import Canon.Lemmas.HigherCat.SegalSpaceInvariance

/-!
# Moving the ends of arrows

In a complete fold Segal space equivalent objects are the two ends of a path, and evaluation of
paths at either end gives weak equivalences on all spaces of arrows. So the arrows between given
objects correspond to those between equivalent objects, compatibly with equivalence,
identities, and the arrows between them.

* `FusionFieldTheory.Core.exists_pathUple_obj`: the path;
* `FusionFieldTheory.Core.exists_arrows_transport`: the correspondence of arrows, with the
  homotopy categories of the arrows between them;
* `FusionFieldTheory.Core.exists_equivalence_hoCat_homSpace`: the homotopy categories of spaces
  of arrows, with their identity arrows.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace FusionFieldTheory.Core

open HigherCat NUpleSimplicialSpace

variable {n : ℕ}

/-- Equivalent objects of a complete fold Segal space are the ends of a path of objects. -/
theorem exists_pathUple_obj {X : NUpleSimplicialSpace.{u} n} (hX : IsCompleteNFoldSegal X)
    {x y : X.Obj} (h : IsEquivalentObj X x y) :
    ∃ γ : (pathUple X).Obj,
      objMap (pathUple.ev X 0) γ = x ∧ objMap (pathUple.ev X 1) γ = y := by
  have := hX.2.1 (zeroIndex n)
  obtain ⟨c, h₀, h₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge x y).2
    (nonempty_edge_of_π₀_mk_eq _ ((isEquivalentObj_iff_of_isCompleteNFoldSegal hX x y).1 h))
  refine ⟨SSet.yonedaEquiv c, ?_, ?_⟩
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv h₀).trans (SSet.yonedaEquiv_const _))
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv h₁).trans (SSet.yonedaEquiv_const _))

/-- The paths in the levels of a complete fold Segal space form a complete fold Segal space. -/
theorem isCompleteNFoldSegal_pathUple {X : NUpleSimplicialSpace.{u} n}
    (hX : IsCompleteNFoldSegal X) : IsCompleteNFoldSegal (pathUple X) :=
  (isCompleteNFoldSegal_iff_of_isWeakEquivalence (pathUple.ev X 0)
    (fun M => isWeakEquivalence_pathSpace_ev (X.obj M) 0)
    (kanComplex_pathUple fun M => hX.2.1 M.unop) fun M => hX.2.1 M.unop).2 hX

/-- Evaluation of paths at an end gives weak equivalences of the spaces of arrows. -/
theorem isWeakEquivalence_homSpaceMapOfEq_ev {X : NUpleSimplicialSpace.{u} (n + 1)}
    (hX : IsCompleteNFoldSegal X) (i : Fin 2) {γ δ : (pathUple X).Obj} {x y : X.Obj}
    (hγ : objMap (pathUple.ev X i) γ = x) (hδ : objMap (pathUple.ev X i) δ = y)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((homSpaceMapOfEq (pathUple.ev X i) hγ hδ).app K) :=
  isWeakEquivalence_homSpaceMapOfEq_app _ hγ hδ (kanComplex_pathUple fun M => hX.2.1 M.unop)
    (fun M => hX.2.1 M.unop) (fun M => isWeakEquivalence_pathSpace_ev (X.obj M) i) K

/-- A map of complete fold Segal spaces that is a weak equivalence on objects is bijective on
equivalence classes of objects. -/
theorem objMap_bijective_of_isWeakEquivalence {X Y : NUpleSimplicialSpace.{u} n}
    (hX : IsCompleteNFoldSegal X) (hY : IsCompleteNFoldSegal Y) (f : X ⟶ Y)
    (hf : IsWeakEquivalence (f.app (op (zeroIndex n)))) :
    (∀ a b, IsEquivalentObj Y (objMap f a) (objMap f b) ↔ IsEquivalentObj X a b) ∧
      ∀ b, ∃ a, IsEquivalentObj Y (objMap f a) b := by
  refine ⟨fun a b => ⟨fun h => (isEquivalentObj_iff_of_isCompleteNFoldSegal hX a b).2
    (hf.bijective_mapπ₀.1 ((isEquivalentObj_iff_of_isCompleteNFoldSegal hY _ _).1 h)),
    isEquivalentObj_objMap f⟩, fun b => ?_⟩
  obtain ⟨c, hc⟩ := hf.bijective_mapπ₀.2 (SSet.π₀.mk b)
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective c
  exact ⟨a, (isEquivalentObj_iff_of_isCompleteNFoldSegal hY _ _).2 hc⟩

/-- Objects with a common preimage correspond under the equivalence that a span of equivalences
of categories gives. -/
theorem nonempty_iso_trans_symm_asEquivalence {A B C D : Type*} [Category A] [Category B]
    [Category C] [Category D] (d : D ≌ B) (F : A ⥤ B) (G : A ⥤ C) [F.IsEquivalence]
    [G.IsEquivalence] {x : A} {y : D} {z : C} (i : d.functor.obj y ≅ F.obj x)
    (j : G.obj x ≅ z) :
    Nonempty ((d.trans (F.asEquivalence.symm.trans G.asEquivalence)).functor.obj y ≅ z) :=
  ⟨G.mapIso (F.asEquivalence.inverse.mapIso i ≪≫ F.asEquivalence.unitIso.symm.app x) ≪≫ j⟩

/-- A levelwise weak equivalence of complete fold Segal spaces gives equivalences of the
homotopy categories of arrows. -/
theorem isEquivalence_map_homSpaceMapOfEq {X Y : NUpleSimplicialSpace.{u} (n + 2)}
    (hX : IsCompleteNFoldSegal X) (hY : IsCompleteNFoldSegal Y) {f : X ⟶ Y}
    (hf : ∀ M, IsWeakEquivalence (f.app M)) {x x' : X.Obj} {y y' : Y.Obj}
    (hx : objMap f x = y) (hx' : objMap f x' = y') :
    (hoCat.map (homSpaceMapOfEq f hx hx')).IsEquivalence :=
  HoCatSanity.hoCat.map_isEquivalence_of_isNFoldSegal (isCompleteNFoldSegal_homSpace hX x x').1
    (isCompleteNFoldSegal_homSpace hY y y').1 _
    (isDwyerKanEquivalence_of_forall_isWeakEquivalence _
      (fun M => kanComplex_homSpace_obj (fun N => hX.2.1 N.unop) _ _ M)
      (fun M => kanComplex_homSpace_obj (fun N => hY.2.1 N.unop) _ _ M)
      (isWeakEquivalence_homSpaceMapOfEq_app f hx hx' (fun N => hX.2.1 N.unop)
        (fun N => hY.2.1 N.unop) hf))

/-- In a complete 2-fold Segal space the homotopy category of the arrows between two objects
depends, up to equivalence, only on the equivalence classes of the objects; for arrows from an
object to itself, identity arrows correspond. -/
theorem exists_equivalence_hoCat_homSpace {X : NUpleSimplicialSpace.{u} 2}
    (hX : IsCompleteNFoldSegal X) {ι : Type*} {a b : ι → X.Obj}
    (h : ∀ i, IsEquivalentObj X (a i) (b i)) :
    ∃ e : ∀ i j, hoCat (X.homSpace (a i) (a j)) ≌ hoCat (X.homSpace (b i) (b j)),
      ∀ i, Nonempty ((e i i).functor.obj (hoCat.mk (X.idHom (a i))) ≅
        hoCat.mk (X.idHom (b i))) := by
  have hB := isCompleteNFoldSegal_pathUple hX
  choose γ h₀ h₁ using fun i => exists_pathUple_obj hX (h i)
  have key := fun (t : Fin 2) {i j : ι} {x y : X.Obj}
      (hi : objMap (pathUple.ev X t) (γ i) = x) (hj : objMap (pathUple.ev X t) (γ j) = y) =>
    isEquivalence_map_homSpaceMapOfEq hB hX (fun M => isWeakEquivalence_pathSpace_ev (X.obj M) t)
      hi hj
  refine ⟨fun i j =>
    have := key 0 (h₀ i) (h₀ j)
    have := key 1 (h₁ i) (h₁ j)
    (CategoryTheory.Equivalence.refl (C := hoCat (X.homSpace (a i) (a j)))).trans
      ((hoCat.map (homSpaceMapOfEq (pathUple.ev X 0) (h₀ i) (h₀ j))).asEquivalence.symm.trans
        (hoCat.map (homSpaceMapOfEq (pathUple.ev X 1) (h₁ i) (h₁ j))).asEquivalence),
    fun i => ?_⟩
  have := key 0 (h₀ i) (h₀ i)
  have := key 1 (h₁ i) (h₁ i)
  exact nonempty_iso_trans_symm_asEquivalence _ _ _
    (eqToIso (congrArg hoCat.mk (objMap_homSpaceMapOfEq_idHom _ (h₀ i))).symm)
    (eqToIso (congrArg hoCat.mk (objMap_homSpaceMapOfEq_idHom _ (h₁ i))))

/-- Arrows of arrows along two levelwise weak equivalences out of one complete 2-fold Segal space:
for objects lifted up to equivalence along the first map, the homotopy categories of arrows are
equivalent to those between their images under the second, identities corresponding. -/
theorem exists_equivalence_of_span {B X Y : NUpleSimplicialSpace.{u} 2}
    (hB : IsCompleteNFoldSegal B) (hX : IsCompleteNFoldSegal X) (hY : IsCompleteNFoldSegal Y)
    {p : B ⟶ X} {q : B ⟶ Y} (hp : ∀ M, IsWeakEquivalence (p.app M))
    (hq : ∀ M, IsWeakEquivalence (q.app M)) {ι : Type*} {a : ι → X.Obj} {φ : ι → B.Obj}
    (hφ : ∀ i, IsEquivalentObj X (objMap p (φ i)) (a i)) :
    ∃ e : ∀ i j, hoCat (X.homSpace (a i) (a j)) ≌
        hoCat (Y.homSpace (objMap q (φ i)) (objMap q (φ j))),
      ∀ i, Nonempty ((e i i).functor.obj (hoCat.mk (X.idHom (a i))) ≅
        hoCat.mk (Y.idHom (objMap q (φ i)))) := by
  obtain ⟨d, hd⟩ := exists_equivalence_hoCat_homSpace hX (b := fun i => objMap p (φ i))
    (fun i => (hφ i).symm)
  have ep := fun i j => isEquivalence_map_homSpaceMapOfEq hB hX hp (x := φ i) (x' := φ j) rfl rfl
  have eq := fun i j => isEquivalence_map_homSpaceMapOfEq hB hY hq (x := φ i) (x' := φ j) rfl rfl
  refine ⟨fun i j =>
    have := ep i j
    have := eq i j
    (d i j).trans ((hoCat.map (homSpaceMapOfEq p (x := φ i) (y := φ j) rfl rfl)).asEquivalence
      |>.symm.trans (hoCat.map (homSpaceMapOfEq q rfl rfl)).asEquivalence), fun i => ?_⟩
  have := ep i i
  have := eq i i
  obtain ⟨c⟩ := hd i
  exact nonempty_iso_trans_symm_asEquivalence _ _ _
    (c ≪≫ eqToIso (congrArg hoCat.mk (objMap_homSpaceMapOfEq_idHom p rfl)).symm)
    (eqToIso (congrArg hoCat.mk (objMap_homSpaceMapOfEq_idHom q rfl)))

/-- Arrows between the members of a family of objects of a complete 3-fold Segal space correspond
to arrows between the members of a family of equivalent objects: bijectively on classes,
identities to identities, and with equivalent homotopy categories of the arrows between two
arrows, in which identities correspond. -/
theorem exists_arrows_transport {X : NUpleSimplicialSpace.{u} 3}
    (hX : IsCompleteNFoldSegal X) {ι : Type*} {a b : ι → X.Obj}
    (h : ∀ i, IsEquivalentObj X (a i) (b i)) :
    ∃ T : ∀ i j, (X.homSpace (a i) (a j)).Obj → (X.homSpace (b i) (b j)).Obj,
      (∀ i j f g, IsEquivalentObj (X.homSpace (b i) (b j)) (T i j f) (T i j g) ↔
        IsEquivalentObj (X.homSpace (a i) (a j)) f g) ∧
      (∀ i j g, ∃ f, IsEquivalentObj (X.homSpace (b i) (b j)) (T i j f) g) ∧
      (∀ i, IsEquivalentObj (X.homSpace (b i) (b i)) (T i i (X.idHom (a i))) (X.idHom (b i))) ∧
      ∀ i j, ∃ e : ∀ f g, hoCat ((X.homSpace (a i) (a j)).homSpace f g) ≌
          hoCat ((X.homSpace (b i) (b j)).homSpace (T i j f) (T i j g)),
        ∀ f, Nonempty ((e f f).functor.obj (hoCat.mk ((X.homSpace (a i) (a j)).idHom f)) ≅
          hoCat.mk ((X.homSpace (b i) (b j)).idHom (T i j f))) := by
  have hB := isCompleteNFoldSegal_pathUple hX
  choose γ h₀ h₁ using fun i => exists_pathUple_obj hX (h i)
  have key := fun (t : Fin 2) {i j : ι} {x y : X.Obj}
      (hi : objMap (pathUple.ev X t) (γ i) = x) (hj : objMap (pathUple.ev X t) (γ j) = y) =>
    objMap_bijective_of_isWeakEquivalence (isCompleteNFoldSegal_homSpace hB (γ i) (γ j))
      (isCompleteNFoldSegal_homSpace hX x y) _
      (isWeakEquivalence_homSpaceMapOfEq_ev hX t hi hj _)
  choose φ hφ using fun i j => (key 0 (h₀ i) (h₀ j)).2
  refine ⟨fun i j f => objMap (homSpaceMapOfEq (pathUple.ev X 1) (h₁ i) (h₁ j)) (φ i j f),
    fun i j f g => ?_, fun i j g => ?_, fun i => ?_, fun i j => ?_⟩
  · rw [(key 1 (h₁ i) (h₁ j)).1, ← (key 0 (h₀ i) (h₀ j)).1]
    have hH := isCompleteNFoldSegal_homSpace hX (a i) (a j)
    exact ⟨fun e => isEquivalentObj_trans_of_isCompleteNFoldSegal hH
      (isEquivalentObj_trans_of_isCompleteNFoldSegal hH (hφ i j f).symm e) (hφ i j g),
      fun e => isEquivalentObj_trans_of_isCompleteNFoldSegal hH
      (isEquivalentObj_trans_of_isCompleteNFoldSegal hH (hφ i j f) e) (hφ i j g).symm⟩
  · obtain ⟨ψ, hψ⟩ := (key 1 (h₁ i) (h₁ j)).2 g
    refine ⟨objMap (homSpaceMapOfEq (pathUple.ev X 0) (h₀ i) (h₀ j)) ψ, ?_⟩
    exact isEquivalentObj_trans_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hX _ _)
      (isEquivalentObj_objMap _ (((key 0 (h₀ i) (h₀ j)).1 _ _).1 (hφ i j _))) hψ
  · have e := ((key 0 (h₀ i) (h₀ i)).1 (φ i i (X.idHom (a i)))
      ((pathUple X).idHom (γ i))).1 (by rw [objMap_homSpaceMapOfEq_idHom]; exact hφ i i _)
    have e' := isEquivalentObj_objMap (homSpaceMapOfEq (pathUple.ev X 1) (h₁ i) (h₁ i)) e
    rwa [objMap_homSpaceMapOfEq_idHom] at e'
  · exact exists_equivalence_of_span (isCompleteNFoldSegal_homSpace hB (γ i) (γ j))
      (isCompleteNFoldSegal_homSpace hX (a i) (a j)) (isCompleteNFoldSegal_homSpace hX (b i) (b j))
      (isWeakEquivalence_homSpaceMapOfEq_ev hX 0 (h₀ i) (h₀ j))
      (isWeakEquivalence_homSpaceMapOfEq_ev hX 1 (h₁ i) (h₁ j)) (hφ i j)

end FusionFieldTheory.Core
