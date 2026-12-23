/-
Formal complexes up to homotopy and up to sign under a change of coefficients.
-/
import Canon.BarNatan.Projectivization
import Canon.Lemmas.BarNatan.BracketHom

/-!
# Changing the coefficients of formal complexes

An additive functor acts on formal complexes, object by object.  If it is full and faithful, then so
is the functor on formal complexes, and two chain maps become homotopic, or homotopic up to sign,
only if they were so before.

## Main definitions

* `BarNatan.mapKom F : Kom C ⥤ Kom D`: the functor on formal complexes.
* `BarNatan.Kom.upToSign C`: the functor that takes chain maps up to homotopy and up to sign.

## Main results

* `BarNatan.homotopic_map_iff`, `BarNatan.upToSign_map_mapKom_eq_iff`: a full and faithful functor
  reflects equality up to homotopy, and equality up to homotopy and up to sign.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] {D : Type u₂} [Category.{v₂} D]
  [Preadditive D]

/-- Equality up to sign is an equivalence relation, and composition respects it. -/
instance signRel.instCongruence : Congruence (signRel C) where
  equivalence :=
    { refl := fun f => Or.inl rfl
      symm := by
        rintro f g (rfl | rfl)
        exacts [Or.inl rfl, Or.inr (neg_neg g).symm]
      trans := by
        rintro f g h (rfl | rfl) (rfl | rfl)
        exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inl (neg_neg h)] }
  comp_left := by
    rintro X Y Z f g g' (rfl | rfl)
    exacts [Or.inl rfl, Or.inr (Preadditive.comp_neg f g')]
  comp_right := by
    rintro X Y Z f f' g (rfl | rfl)
    exacts [Or.inl rfl, Or.inr (Preadditive.neg_comp f' g)]

variable (C) in
/-- The functor from formal complexes that takes chain maps up to homotopy and up to sign. -/
def Kom.upToSign : Kom C ⥤ Projectivization (KomH C) :=
  KomH.quotient C ⋙ Projectivization.functor (KomH C)

/-- Two chain maps are the same up to homotopy and up to sign exactly when one is homotopic to the
other or to its negative. -/
theorem Kom.upToSign_map_eq_iff {K L : Kom C} {f g : K ⟶ L} :
    (Kom.upToSign C).map f = (Kom.upToSign C).map g ↔
      Kom.homotopic C f g ∨ Kom.homotopic C f (-g) := by
  have := Kom.congruence_homotopic (C := C)
  refine (Quotient.functor_map_eq_iff (signRel (KomH C)) _ _).trans (or_congr ?_ ?_)
  · exact Quotient.functor_map_eq_iff (Kom.homotopic C) f g
  · exact Quotient.functor_map_eq_iff (Kom.homotopic C) f (-g)

variable (F : C ⥤ D) [F.Additive]

/-- The functor on formal complexes that an additive functor gives. -/
def mapKom : Kom C ⥤ Kom D :=
  (finiteLength D).lift ((finiteLength C).ι ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ))
    fun K => K.property.imp fun _ => Exists.imp fun _ h i hi => F.map_isZero (h i hi)

instance : (mapKom F).Additive where
  map_add := fun {_ _ f g} => ObjectProperty.hom_ext _
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map_add (f := f.hom) (g := g.hom))

instance [F.Faithful] : (mapKom F).Faithful :=
  Functor.Faithful.of_comp_iso ((finiteLength D).liftCompιIso _ _)

instance [F.Full] [F.Faithful] : (mapKom F).Full :=
  Functor.Full.of_comp_faithful_iso ((finiteLength D).liftCompιIso _ _)

variable [F.Full] [F.Faithful] {K L : Kom C} {f g : K ⟶ L}

/-- A full and faithful functor reflects homotopies. -/
theorem homotopic_map_iff :
    Kom.homotopic D ((mapKom F).map f) ((mapKom F).map g) ↔ Kom.homotopic C f g :=
  ⟨fun ⟨h⟩ => ⟨F.preimageHomotopy h⟩, fun ⟨h⟩ => ⟨F.mapHomotopy h⟩⟩

/-- A full and faithful functor reflects equality up to homotopy and up to sign. -/
theorem upToSign_map_mapKom_eq_iff :
    (Kom.upToSign D).map ((mapKom F).map f) = (Kom.upToSign D).map ((mapKom F).map g) ↔
      (Kom.upToSign C).map f = (Kom.upToSign C).map g := by
  rw [Kom.upToSign_map_eq_iff, Kom.upToSign_map_eq_iff, homotopic_map_iff,
    ← homotopic_map_iff F (g := -g), Functor.map_neg]

end BarNatan
