/-
Morphisms of families all of whose coordinates are universal functors of several variables.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Products.Existence
import Canon.Bridge.Proofs.FactorizationHomology.Products.Substitution
import Canon.PrTensor.OperadCells

/-!
# Morphisms of families with universal coordinates

A morphism of families has universal coordinates when each of its coordinates is, as a functor
of the variables sent to it, a universal functor of several variables.  Such a morphism exists
over every map of indices, and composition with it is an equivalence between the morphisms over
a map of indices and the morphisms over the composite.

## Main results

* `FactorizationHomology.Bridge.exists_isUniversalHom`: morphisms with universal coordinates
  exist over every map of indices.
* `FactorizationHomology.Bridge.IsUniversalHom.bijective_whiskerLeft`,
  `FactorizationHomology.Bridge.IsUniversalHom.exists_comp_iso`: composition with such a
  morphism is fully faithful and essentially surjective.
-/

universe w

open CategoryTheory CategoryTheory.Limits PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology.Bridge

variable {k : Type w} [CommRing k]

section Cat

variable {A B C : Type*} [Category A] [Category B] [Category C]

/-- Composition with `A₁` is bijective on transformations between functors factoring through
`B₁` when the compositions with `B₁` and with `A₁ ⋙ B₁` are. -/
theorem bijective_whiskerLeft_of_comp {E : Type*} [Category E] (A₁ : A ⥤ B) (B₁ : B ⥤ C)
    {S : A ⥤ C} (h : A₁ ⋙ B₁ = S) {G G' : C ⥤ E} {H H' : B ⥤ E} (hH : H = B₁ ⋙ G)
    (hH' : H' = B₁ ⋙ G')
    (hB : Function.Bijective fun η : G ⟶ G' => Functor.whiskerLeft B₁ η)
    (hS : Function.Bijective fun η : G ⟶ G' => Functor.whiskerLeft S η) :
    Function.Bijective fun η : H ⟶ H' => Functor.whiskerLeft A₁ η := by
  subst h hH hH'
  exact (Function.Bijective.of_comp_iff _ hB).1 hS

/-- Composition with a functor is bijective on transformations between functors to a product
when it is so in each coordinate. -/
theorem bijective_whiskerLeft_pi {L : Type*} {Z : L → Type*} [∀ l, Category (Z l)] (A₁ : A ⥤ B)
    {F F' : B ⥤ ∀ l, Z l}
    (h : ∀ l, Function.Bijective fun η : F ⋙ Pi.eval Z l ⟶ F' ⋙ Pi.eval Z l =>
      Functor.whiskerLeft A₁ η) :
    Function.Bijective fun η : F ⟶ F' => Functor.whiskerLeft A₁ η := by
  refine ⟨fun η η' e => NatTrans.ext (funext fun y => funext fun l => ?_), fun θ => ?_⟩
  · exact congr_app ((h l).1 (a₁ := Functor.whiskerRight η (Pi.eval Z l))
      (a₂ := Functor.whiskerRight η' (Pi.eval Z l))
      (congrArg (fun τ : A₁ ⋙ F ⟶ A₁ ⋙ F' => Functor.whiskerRight τ (Pi.eval Z l)) e)) y
  · choose η hη using fun l => (h l).2 (Functor.whiskerRight θ (Pi.eval Z l))
    refine ⟨{ app := fun y l => (η l).app y
              naturality := fun y y' u => funext fun l => (η l).naturality u },
      NatTrans.ext (funext fun x => funext fun l => congr_app (hη l) x)⟩

end Cat

variable {X Y Z : PrOp.Fam.{w} k}

/-- A morphism of families has universal coordinates when every coordinate is a universal
functor of the variables sent to it. -/
def IsUniversalHom (e : X ⟶ Y) : Prop :=
  ∀ j : Fin Y.1, ∃ T : (∀ i : {i : Fin X.1 // Hom.index e i = some j}, (X.2 i.1).carrier) ⥤
      (Y.2 j).carrier,
    IsUniversal (piTests fun i : {i : Fin X.1 // Hom.index e i = some j} => idTests (X.2 i.1))
        (idTests (Y.2 j)) T ∧
      Hom.functor e ⋙ Pi.eval (fun j => Y.cat j) j =
        Pi.comap (fun i => X.cat i) Subtype.val ⋙ T

/-- The coordinates of a morphism of families, with respect to a map equal to its index map. -/
theorem exists_coord (g : X ⟶ Z) {α : Fin X.1 → Option (Fin Z.1)} (hα : Hom.index g = α)
    (l : Fin Z.1) :
    ∃ G : (∀ i : {i : Fin X.1 // α i = some l}, X.cat i.1) ⥤ Z.cat l,
      IsCocontinuousMultilinear k G ∧
        Hom.functor g ⋙ Pi.eval (fun l => Z.cat l) l =
          Pi.comap (fun i => X.cat i) Subtype.val ⋙ G := by
  subst hα
  exact g.2.2 l

namespace IsUniversalHom

variable {e : X ⟶ Y}

/-- After a morphism with universal coordinates, the variables used by a coordinate of a second
morphism receive a universal functor. -/
theorem exists_substitution (he : IsUniversalHom e) (β : Fin Y.1 → Option (Fin Z.1))
    (l : Fin Z.1) :
    ∃ P : (∀ i : {i : Fin X.1 // (Hom.index e i).bind β = some l}, (X.2 i.1).carrier) ⥤
        ∀ j : {j : Fin Y.1 // β j = some l}, (Y.2 j.1).carrier,
      IsUniversal
          (piTests fun i : {i : Fin X.1 // (Hom.index e i).bind β = some l} => idTests (X.2 i.1))
          (piTests fun j : {j : Fin Y.1 // β j = some l} => idTests (Y.2 j.1)) P ∧
        Hom.functor e ⋙ Pi.comap (fun j => Y.cat j) Subtype.val =
          Pi.comap (fun i => X.cat i) Subtype.val ⋙ P := by
  choose T hT hTeq using fun j : {j : Fin Y.1 // β j = some l} => he j.1
  let ι : ∀ j : {j : Fin Y.1 // β j = some l}, {i : Fin X.1 // Hom.index e i = some j.1} →
      {i : Fin X.1 // (Hom.index e i).bind β = some l} :=
    fun j i => ⟨i.1, by rw [i.2]; exact j.2⟩
  have hι : Function.Bijective fun p : Σ j : {j : Fin Y.1 // β j = some l},
      {i : Fin X.1 // Hom.index e i = some j.1} => ι p.1 p.2 := by
    refine ⟨?_, fun i => ?_⟩
    · rintro ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ ⟨⟨j', hj'⟩, ⟨i', hi'⟩⟩ h
      obtain rfl : i = i' := congrArg Subtype.val h
      obtain rfl : j = j' := Option.some_injective _ (hi.symm.trans hi')
      rfl
    · obtain ⟨j, hij, hjl⟩ := Option.bind_eq_some_iff.1 i.2
      exact ⟨⟨⟨j, hjl⟩, ⟨i.1, hij⟩⟩, rfl⟩
  refine ⟨_, IsUniversal.substitution
    (C := fun i : {i : Fin X.1 // (Hom.index e i).bind β = some l} => X.2 i.1) ι hι
    (P := fun j => Y.2 j.1) (T := T) hT, ?_⟩
  exact Functor.pi_ext _ _ fun j => hTeq j

/-- Composition with a morphism with universal coordinates is fully faithful on the natural
transformations between morphisms with the same index map. -/
theorem bijective_whiskerLeft (he : IsUniversalHom e) (g g' : Y ⟶ Z)
    (h : Hom.index g = Hom.index g') :
    Function.Bijective fun η : Hom.functor g ⟶ Hom.functor g' =>
      Functor.whiskerLeft (Hom.functor e) η := by
  refine bijective_whiskerLeft_pi _ fun l => ?_
  obtain ⟨P, hP, hPeq⟩ := he.exists_substitution (Hom.index g) l
  obtain ⟨G, hG, hGeq⟩ := exists_coord g rfl l
  obtain ⟨G', hG', hG'eq⟩ := exists_coord g' h.symm l
  refine bijective_whiskerLeft_of_comp _ _ hPeq hGeq hG'eq
    (bijective_whiskerLeft_comap (fun j => Y.2 j) Subtype.val_injective G G') ?_
  exact (bijective_whiskerLeft_comap
      (C := fun i => X.2 i) (ι := fun i : {i : Fin X.1 // _} => i.1) Subtype.val_injective
      (P ⋙ G) (P ⋙ G')).comp
    (hP.bijective (isTested_multi_iff.2 hG) (isTested_multi_iff.2 hG'))

/-- Every morphism over a composite map of indices factors, up to isomorphism, through a
morphism with universal coordinates. -/
theorem exists_comp_iso (he : IsUniversalHom e) (h : X ⟶ Z) (β : Fin Y.1 → Option (Fin Z.1))
    (hh : Hom.index h = fun i => (Hom.index e i).bind β) :
    ∃ g : Y ⟶ Z, Hom.index g = β ∧ Nonempty (Hom.functor (e ≫ g) ≅ Hom.functor h) := by
  have key : ∀ l : Fin Z.1,
      ∃ G : (∀ j : {j : Fin Y.1 // β j = some l}, Y.cat j.1) ⥤ Z.cat l,
        IsCocontinuousMultilinear k G ∧
          Nonempty (Hom.functor e ⋙ Pi.comap (fun j => Y.cat j) Subtype.val ⋙ G ≅
            Hom.functor h ⋙ Pi.eval (fun l => Z.cat l) l) := by
    intro l
    obtain ⟨P, hP, hPeq⟩ := he.exists_substitution β l
    obtain ⟨H, hH, hHeq⟩ := exists_coord h hh l
    obtain ⟨G, hG, ⟨e'⟩⟩ := hP.exists_factor (isTested_multi_iff.2 hH)
    refine ⟨G, isTested_multi_iff.1 hG, ⟨?_⟩⟩
    rw [← Functor.assoc, hPeq, hHeq, Functor.assoc]
    exact Functor.isoWhiskerLeft _ e'
  choose G hG hGiso using key
  exact ⟨Hom.mk' β G hG, rfl, ⟨NatIso.pi' fun l => (hGiso l).some⟩⟩

end IsUniversalHom

/-- Over every map of indices out of a family there is a morphism with universal coordinates. -/
theorem exists_isUniversalHom {k : Type w} [CommRing k] (X : PrOp.Fam.{w} k) {n : ℕ}
    (α : Fin X.1 → Option (Fin n)) :
    ∃ (P : Fin n → Pr.{w, w, w+1} k) (e : X ⟶ PrOp.Fam.of P),
      Hom.index e = α ∧ IsUniversalHom e := by
  choose P T hT using fun j : Fin n =>
    exists_isUniversal (k := k) {i : Fin X.1 // α i = some j} fun i => X.2 i.1
  exact ⟨P, Hom.mk' (Y := PrOp.Fam.of P) α T
    (fun j => isTested_multi_iff.1 ((hT j).tested (G := 𝟭 (P j).carrier) (isTested_id_iff.2
      ⟨inferInstance, inferInstance, inferInstance⟩))), rfl, fun j => ⟨T j, hT j, rfl⟩⟩

end FactorizationHomology.Bridge
