import Canon.PrTensor.FramedFieldTheory.Proofs.Strict.BrTensStrict
import Canon.PrTensor.Scalar

/-!
# Presentations of sub-4-categories of `BrTens` strict at the unit

The scalar of a closed 4-manifold is read through a presentation that labels the unit object and
its identity 1-, 2- and 3-morphism by an object of the unit part and its identities. Every
presented space has such a presentation: its labels lift along one evaluation of the space of
paths, those of the identities to paths that end at identities, and their images along the other
evaluation are the labels wanted.

## Main results

* `FurtherProofs.CraneYetter.exists_isStrictAtUnit`: every presented space has a presentation
  strict at the unit.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FurtherProofs.CraneYetter

open BraidedDualizability BraidedDualizability.FFT PrTensor Transport
open BrTensPresentation.IsScalarValue (unitObj unitOne unitTwo unitThree)

variable {k : Type u} [Field k]

/-- Along a levelwise weak homotopy equivalence of symmetric monoidal complete 4-fold Segal spaces
named images of labels are, if the target is a part of `BrTens`, a presentation, strict at the unit
when the labels of the unit object and of its identities are. -/
theorem exists_isStrictAtUnit_of_image {S : SubBrTens k}
    {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4} (φ : A ⟶ A')
    (hφ : ∀ M, IsWeakEquivalence ((φ.app (1 : ℕ)).app M))
    (hA' : IsSymmetricMonoidalComplete A') (hp : IsPartOfBrTens S A') (P : BrTensLabels S A)
    (obj' : S.Obj → (A'.obj (1 : ℕ)).Obj)
    (one' : ∀ {X Y : S.Obj}, S.One X Y →
      Obj (n := 2 + 1) ((A'.obj (1 : ℕ)).homSpace (obj' X) (obj' Y)))
    (two' : ∀ {X Y : S.Obj} {C D : S.One X Y},
      S.Two C D →
      Obj (n := 1 + 1) (((A'.obj (1 : ℕ)).homSpace (obj' X) (obj' Y)).homSpace (one' C) (one' D)))
    (three' : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}, S.Three M N →
        Obj (n := 0 + 1) ((((A'.obj (1 : ℕ)).homSpace (obj' X) (obj' Y)).homSpace (one' C)
          (one' D)).homSpace (two' M) (two' N)))
    (four' : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N},
      (f.1 ⟶ g.1) → (((((A'.obj (1 : ℕ)).homSpace (obj' X) (obj' Y)).homSpace (one' C)
        (one' D)).homSpace (two' M) (two' N)).homSpace (three' f) (three' g)).Obj)
    (hobj : ∀ X, objMap (φ.app (1 : ℕ)) (P.obj X) = obj' X)
    (hone : ∀ {X Y : S.Obj} (C : S.One X Y),
      objMap (m := 2 + 1) (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj X) (hobj Y)) (P.one C) = one' C)
    (htwo : ∀ {X Y : S.Obj} {C D : S.One X Y} (M : S.Two C D),
      objMap (m := 1 + 1) (homSpaceMapOfEq (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj X) (hobj Y))
        (hone C) (hone D)) (P.two M) = two' M)
    (hthree : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (f : S.Three M N),
      objMap (m := 0 + 1) (homSpaceMapOfEq (homSpaceMapOfEq (homSpaceMapOfEq (φ.app (1 : ℕ))
        (hobj X) (hobj Y)) (hone C) (hone D)) (htwo M) (htwo N)) (P.three f) = three' f)
    (hfour : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N}
      (η : f.1 ⟶ g.1), objMap (homSpaceMapOfEq (homSpaceMapOfEq (homSpaceMapOfEq
        (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj X) (hobj Y)) (hone C) (hone D)) (htwo M) (htwo N))
        (hthree f) (hthree g)) (P.four η) = four' η)
    (hu : BrTensPresentation.IsStrictAtUnit.IsUnitCells A' (obj' (unitObj S))
      (one' (unitOne S)) (two' (unitTwo S)) (three' (unitThree S))) :
    ∃ P' : BrTensPresentation S A', BrTensPresentation.IsStrictAtUnit P' :=
  have h₀ : IsCompleteEquivalence (φ.app (1 : ℕ)) := ⟨P.complete_values _, hA'.2 _, hφ⟩
  have h₁ := fun X Y : S.Obj => IsCompleteEquivalence.homSpaceMapOfEq h₀ (hobj X) (hobj Y)
  have h₂ := fun (X Y : S.Obj) (C D : S.One X Y) =>
    IsCompleteEquivalence.homSpaceMapOfEq (h₁ X Y) (hone C) (hone D)
  have h₃ := fun (X Y : S.Obj) (C D : S.One X Y) (M N : S.Two C D) =>
    IsCompleteEquivalence.homSpaceMapOfEq (h₂ X Y C D) (htwo M) (htwo N)
  have h₄ := fun (X Y : S.Obj) (C D : S.One X Y) (M N : S.Two C D) (f g : S.Three M N) =>
    IsCompleteEquivalence.homSpaceMapOfEq (h₃ X Y C D M N) (hthree f) (hthree g)
  ⟨BrTensLabels.presentation {
     obj := obj'
     one := @one'
     two := @two'
     three := @three'
     four := @four'
     obj_essSurj := IsCompleteEquivalence.exists_label hobj h₀ P.obj_essSurj
     one_essSurj := fun {X Y} => IsCompleteEquivalence.exists_label hone (h₁ X Y) P.one_essSurj
     two_essSurj := fun {X Y C D} =>
       IsCompleteEquivalence.exists_label htwo (h₂ X Y C D) P.two_essSurj
     three_essSurj := fun {X Y C D M N} =>
       IsCompleteEquivalence.exists_label hthree (h₃ X Y C D M N) P.three_essSurj
     four_surjective := fun {X Y C D M N f g} =>
       IsCompleteEquivalence.exists_label hfour (h₄ X Y C D M N f g) P.four_surjective
     four_injective := fun {X Y C D M N f g} η θ h => P.four_injective η θ
       (IsCompleteEquivalence.isEquivalentObj_of_named hfour (h₄ X Y C D M N f g) h)
     four_discrete := fun {X Y C D M N} f g =>
       isHomotopyDiscrete_of_source ((h₄ X Y C D M N f g).2.2 _) (P.four_discrete f g)
     matchesComposition := matchesComposition_objMap φ P.obj @P.one @P.two @P.three @P.four obj'
       @one' @two' @three' @four' hobj @hone @htwo @hthree @hfour P.matchesComposition
     symmetricMonoidal := hA'.1
     complete_values := hA'.2
     obj_vect := hobj _ ▸ isUnitObj_objMap φ hA'.1 P.obj_vect
     matchesProduct := matchesProduct_objMap φ P.obj @P.one @P.two @P.three @P.four obj' @one'
       @two' @three' @four' hobj @hone @htwo @hthree @hfour hA'.1 P.matchesProduct } hp, hu⟩

/-- A pair that is a fibration induces one on spaces of arrows, with named ends on both sides. -/
theorem isPairFibration_homSpaceMapOfEq_both {n : ℕ} {X Y₁ Y₂ : NUpleSimplicialSpace.{u} (n + 1)}
    {f : X ⟶ Y₁} {g : X ⟶ Y₂} (h : IsPairFibration f g) {x y : X.Obj} {x₁ y₁ : Y₁.Obj}
    {x₂ y₂ : Y₂.Obj} (hx₁ : objMap f x = x₁) (hy₁ : objMap f y = y₁) (hx₂ : objMap g x = x₂)
    (hy₂ : objMap g y = y₂) :
    IsPairFibration (homSpaceMapOfEq f hx₁ hy₁) (homSpaceMapOfEq g hx₂ hy₂) := by
  subst hx₂ hy₂
  rw [NUpleSimplicialSpace.homSpaceMapOfEq_rfl g]
  exact isPairFibration_homSpaceMapOfEq h hx₁ hy₁

/-- Every presented space has a presentation strict at the unit. -/
theorem exists_isStrictAtUnit {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4}
    (P : BrTensPresentation S A) :
    ∃ P' : BrTensPresentation S A, BrTensPresentation.IsStrictAtUnit P' := by
  have hA := P.monoidal
  have t := fun m => isLevelTrivialFibration_evGamma hA m 0
  have hfg := isPairFibration_evGamma hA (1 : ℕ)
  obtain ⟨e, he⟩ := P.obj_vect.2
  obtain ⟨p, hp₀, hp₁⟩ := exists_path hA
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 (1 : ℕ)) _ _).2
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 (1 : ℕ)) _ _).1 he).symm)
  obtain ⟨obj, hobj, hu₀⟩ := exists_lifts
    (fun _ : S.Obj => objMap ((evGamma A 0).app (1 : ℕ))) (fun _ => (t _).exists_objMap_eq)
    P.obj (unitObj S) p hp₀
  obtain ⟨obj', hobj'⟩ : ∃ o : S.Obj → (A.obj (1 : ℕ)).Obj,
      ∀ X, objMap ((evGamma A 1).app (1 : ℕ)) (obj X) = o X := ⟨_, fun _ => rfl⟩
  -- 1-morphisms
  obtain ⟨L, hL₀, hL₁⟩ := exists_arrow_named hfg (hA.2 _) (hA.2 _) (obj (unitObj S))
    (hobj (unitObj S)) (hobj' (unitObj S)) (P.one_regular (unitObj S))
  obtain ⟨one, hone, hu₁⟩ : ∃ o : ∀ {X Y : S.Obj}, S.One X Y →
      Obj (n := 2 + 1) (((pathsGamma A).obj (1 : ℕ)).homSpace (obj X) (obj Y)),
      (∀ {X Y : S.Obj} (C : S.One X Y),
        objMap (m := 2 + 1) (homSpaceMapOfEq ((evGamma A 0).app (1 : ℕ))
        (hobj X) (hobj Y)) (o C) = P.one C) ∧ o (unitOne S) = L := by
    obtain ⟨o, ho, hu⟩ := exists_lifts
      (fun i : Σ p : S.Obj × S.Obj, S.One p.1 p.2 =>
        objMap (homSpaceMapOfEq ((evGamma A 0).app (1 : ℕ)) (hobj i.1.1) (hobj i.1.2)))
      (fun i => ((t _).homSpaceMapOfEq _ _).exists_objMap_eq) (fun i => P.one i.2)
      ⟨(unitObj S, unitObj S), unitOne S⟩ L hL₀
    exact ⟨fun {X Y} C => o ⟨(X, Y), C⟩, fun {X Y} C => ho ⟨(X, Y), C⟩, hu⟩
  obtain ⟨one', hone'⟩ : ∃ o : ∀ {X Y : S.Obj}, S.One X Y →
      Obj (n := 2 + 1) ((A.obj (1 : ℕ)).homSpace (obj' X) (obj' Y)),
      ∀ {X Y : S.Obj} (C : S.One X Y),
        objMap (m := 2 + 1) (homSpaceMapOfEq ((evGamma A 1).app (1 : ℕ))
        (hobj' X) (hobj' Y)) (one C) = o C :=
    ⟨fun {_ _} _ => _, fun _ => rfl⟩
  -- 2-morphisms
  have hfg₁ : IsPairFibration
      (homSpaceMapOfEq ((evGamma A 0).app (1 : ℕ)) (hobj (unitObj S)) (hobj (unitObj S)))
      (homSpaceMapOfEq ((evGamma A 1).app (1 : ℕ)) (hobj' (unitObj S)) (hobj' (unitObj S))) :=
    isPairFibration_homSpaceMapOfEq_both hfg _ _ _ _
  obtain ⟨L₂, hM₀, hM₁⟩ := exists_arrow_named hfg₁ (isCompleteNFoldSegal_homSpace (hA.2 _) _ _)
    (isCompleteNFoldSegal_homSpace (hA.2 _) _ _) (one (unitOne S)) (hone (unitOne S))
    (hone' (unitOne S)) (P.two_regular (unitOne S))
  obtain ⟨two, htwo, hu₂⟩ : ∃ o : ∀ {X Y : S.Obj} {C D : S.One X Y}, S.Two C D →
      Obj (n := 1 + 1)
        ((((pathsGamma A).obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace (one C) (one D)),
      (∀ {X Y : S.Obj} {C D : S.One X Y} (M : S.Two C D), objMap (m := 1 + 1) (homSpaceMapOfEq
        (homSpaceMapOfEq ((evGamma A 0).app (1 : ℕ)) (hobj X) (hobj Y)) (hone C) (hone D))
          (o M) = P.two M) ∧ o (unitTwo S) = L₂ := by
    obtain ⟨o, ho, hu⟩ := exists_lifts
      (fun i : Σ (p : S.Obj × S.Obj) (c : S.One p.1 p.2 × S.One p.1 p.2), S.Two c.1 c.2 =>
        objMap (homSpaceMapOfEq (homSpaceMapOfEq ((evGamma A 0).app (1 : ℕ)) (hobj i.1.1)
          (hobj i.1.2)) (hone i.2.1.1) (hone i.2.1.2)))
      (fun i => (((t _).homSpaceMapOfEq _ _).homSpaceMapOfEq _ _).exists_objMap_eq)
      (fun i => P.two i.2.2) ⟨(unitObj S, unitObj S), (unitOne S, unitOne S), unitTwo S⟩ L₂ hM₀
    exact ⟨fun {X Y C D} M => o ⟨(X, Y), (C, D), M⟩,
      fun {X Y C D} M => ho ⟨(X, Y), (C, D), M⟩, hu⟩
  obtain ⟨two', htwo'⟩ : ∃ o : ∀ {X Y : S.Obj} {C D : S.One X Y}, S.Two C D →
      Obj (n := 1 + 1) (((A.obj (1 : ℕ)).homSpace (obj' X) (obj' Y)).homSpace (one' C) (one' D)),
      ∀ {X Y : S.Obj} {C D : S.One X Y} (M : S.Two C D), objMap (m := 1 + 1) (homSpaceMapOfEq
        (homSpaceMapOfEq ((evGamma A 1).app (1 : ℕ)) (hobj' X) (hobj' Y)) (hone' C) (hone' D))
          (two M) = o M :=
    ⟨fun {_ _ _ _} _ => _, fun _ => rfl⟩
  -- 3-morphisms
  have hfg₂ : IsPairFibration
      (homSpaceMapOfEq (homSpaceMapOfEq ((evGamma A 0).app (1 : ℕ)) (hobj (unitObj S))
        (hobj (unitObj S))) (hone (unitOne S)) (hone (unitOne S)))
      (homSpaceMapOfEq (homSpaceMapOfEq ((evGamma A 1).app (1 : ℕ)) (hobj' (unitObj S))
        (hobj' (unitObj S))) (hone' (unitOne S)) (hone' (unitOne S))) :=
    isPairFibration_homSpaceMapOfEq_both hfg₁ _ _ _ _
  obtain ⟨L₃, hN₀, hN₁⟩ := exists_arrow_named hfg₂
    (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace (hA.2 _) _ _) _ _)
    (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace (hA.2 _) _ _) _ _)
    (two (unitTwo S)) (htwo (unitTwo S)) (htwo' (unitTwo S)) (P.three_id (unitTwo S))
  obtain ⟨three, hthree, hu₃⟩ : ∃ o : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D},
      S.Three M N → Obj (n := 0 + 1) (((((pathsGamma A).obj (1 : ℕ)).homSpace (obj X)
        (obj Y)).homSpace (one C) (one D)).homSpace (two M) (two N)),
      (∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (F : S.Three M N),
        objMap (m := 0 + 1) (homSpaceMapOfEq (homSpaceMapOfEq (homSpaceMapOfEq
          ((evGamma A 0).app (1 : ℕ)) (hobj X) (hobj Y)) (hone C) (hone D)) (htwo M) (htwo N))
          (o F) = P.three F) ∧ o (unitThree S) = L₃ := by
    obtain ⟨o, ho, hu⟩ := exists_lifts
      (fun i : Σ (p : S.Obj × S.Obj) (c : S.One p.1 p.2 × S.One p.1 p.2)
          (m : S.Two c.1 c.2 × S.Two c.1 c.2), S.Three m.1 m.2 =>
        objMap (homSpaceMapOfEq (homSpaceMapOfEq (homSpaceMapOfEq ((evGamma A 0).app (1 : ℕ))
          (hobj i.1.1) (hobj i.1.2)) (hone i.2.1.1) (hone i.2.1.2)) (htwo i.2.2.1.1)
          (htwo i.2.2.1.2)))
      (fun i => ((((t _).homSpaceMapOfEq _ _).homSpaceMapOfEq _ _).homSpaceMapOfEq
        _ _).exists_objMap_eq)
      (fun i => P.three i.2.2.2)
      ⟨(unitObj S, unitObj S), (unitOne S, unitOne S), (unitTwo S, unitTwo S), unitThree S⟩ L₃ hN₀
    exact ⟨fun {X Y C D M N} F => o ⟨(X, Y), (C, D), (M, N), F⟩,
      fun {X Y C D M N} F => ho ⟨(X, Y), (C, D), (M, N), F⟩, hu⟩
  obtain ⟨three', hthree'⟩ : ∃ o : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D},
      S.Three M N → Obj (n := 0 + 1) ((((A.obj (1 : ℕ)).homSpace (obj' X)
        (obj' Y)).homSpace (one' C) (one' D)).homSpace (two' M) (two' N)),
      ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (F : S.Three M N),
        objMap (m := 0 + 1) (homSpaceMapOfEq (homSpaceMapOfEq (homSpaceMapOfEq
          ((evGamma A 1).app (1 : ℕ)) (hobj' X) (hobj' Y)) (hone' C) (hone' D)) (htwo' M)
          (htwo' N)) (three F) = o F :=
    ⟨fun {_ _ _ _ _ _} _ => _, fun _ => rfl⟩
  -- 4-morphisms
  obtain ⟨four, hfour⟩ : ∃ o : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}
      {F G : S.Three M N}, (F.1 ⟶ G.1) →
      ((((((pathsGamma A).obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace
        (two M) (two N)).homSpace (three F) (three G)).Obj,
      ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {F G : S.Three M N} (η : F.1 ⟶ G.1),
        objMap (homSpaceMapOfEq (homSpaceMapOfEq (homSpaceMapOfEq (homSpaceMapOfEq
          ((evGamma A 0).app (1 : ℕ)) (hobj X) (hobj Y)) (hone C) (hone D)) (htwo M) (htwo N))
          (hthree F) (hthree G)) (o η) = P.four η :=
    ⟨fun {_ _ _ _ _ _ _ _} _ => _, fun {X Y C D M N F G} η =>
      ((((((t _).homSpaceMapOfEq _ _).homSpaceMapOfEq _ _).homSpaceMapOfEq _ _).homSpaceMapOfEq
        (hthree F) (hthree G)).exists_objMap_eq (P.four η)).choose_spec⟩
  have hB := isSymmetricMonoidalComplete_pathsGamma hA
  let Q := brTensLabelsOfLifts (evGamma A 0) t hB P.toBrTensLabels hobj @hone @htwo @hthree
    @hfour
  exact exists_isStrictAtUnit_of_image (evGamma A 1)
    (fun M => (isLevelTrivialFibration_evGamma hA _ 1).isWeakEquivalence_app M) hA P.isPart Q
    obj' @one' @two' @three' _ hobj' @hone' @htwo' @hthree' (fun _ => rfl)
    ⟨e, ((hobj' _).symm.trans (congrArg (objMap _) hu₀)).trans hp₁,
      ((hone' _).symm.trans (congrArg (objMap _) hu₁)).trans hL₁,
      ((htwo' _).symm.trans (congrArg (objMap _) hu₂)).trans hM₁,
      ((hthree' _).symm.trans (congrArg (objMap _) hu₃)).trans hN₁⟩

end FurtherProofs.CraneYetter
