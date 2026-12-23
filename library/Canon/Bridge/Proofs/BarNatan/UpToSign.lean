/-
Formal complexes without ends up to homotopy and sign, in the two parts of the library.
-/
import Canon.BarNatan.FormalComplex
import Canon.BarNatan.Projectivization
import Canon.Bridge.Proofs.BarNatan.Relations
import Canon.Lemmas.BarNatan.BracketHom
import Canon.Other.Proofs.LinkHomology.BarNatan.Functoriality

/-!
# The category `Kob/±h(∅)` in both forms

Chain maps between formal complexes over `Cob3l 0` are equal modulo homotopy and sign exactly when
their images over the undotted category are.

## Main results

* `BarNatan.komToUndotted`: the functor on formal complexes induced by `toUndotted`.
* `BarNatan.projectivization_map_eq_iff`: the two equalities up to homotopy and sign agree.
-/

namespace BarNatan

open CategoryTheory
open Canon.BarNatan (UndottedCob KobUpToSign toKobUpToSign)

/-- Formal sums of smoothings without ends, read in the undotted category. -/
noncomputable def matToUndotted : Mat_ (Cob3l 0) ⥤ Mat_ (UndottedCob ℤ 0) :=
  toUndotted.mapMat_

instance : matToUndotted.Additive where
  map_add {_ _ f g} := by
    ext i j
    exact toUndotted.map_add

instance : matToUndotted.Full where
  map_surjective f := ⟨fun i j => toUndotted.preimage (f i j), by
    ext i j
    exact toUndotted.map_preimage _⟩

instance : matToUndotted.Faithful where
  map_injective h := by
    ext i j
    exact toUndotted.map_injective (congrFun (congrFun h i) j)

/-- Formal complexes without ends, read over the undotted category. -/
noncomputable def komToUndotted :
    Kom (Mat_ (Cob3l 0)) ⥤ CochainComplex (Mat_ (UndottedCob ℤ 0)) ℤ :=
  (finiteLength _).ι ⋙ matToUndotted.mapHomologicalComplex (ComplexShape.up ℤ)

instance : komToUndotted.Additive :=
  inferInstanceAs
    ((finiteLength _).ι ⋙ matToUndotted.mapHomologicalComplex (ComplexShape.up ℤ)).Additive

/-- Homotopy is kept and reflected. -/
theorem nonempty_homotopy_komToUndotted_iff {K L : Kom (Mat_ (Cob3l 0))} (f g : K ⟶ L) :
    Nonempty (Homotopy (komToUndotted.map f) (komToUndotted.map g)) ↔
      Nonempty (Homotopy f.hom g.hom) :=
  ⟨fun ⟨h⟩ => ⟨matToUndotted.preimageHomotopy h⟩, fun ⟨h⟩ => ⟨matToUndotted.mapHomotopy h⟩⟩

/-- Equality in the projectivization of the category modulo homotopy is homotopy up to sign. -/
theorem projectivization_quotient_map_eq_iff {K L : Kom (Mat_ (Cob3l 0))} (f g : K ⟶ L) :
    (Projectivization.functor (KomH (Mat_ (Cob3l 0)))).map
        ((CategoryTheory.Quotient.functor (Kom.homotopic _)).map f) =
      (Projectivization.functor (KomH (Mat_ (Cob3l 0)))).map
        ((CategoryTheory.Quotient.functor (Kom.homotopic _)).map g) ↔
      Nonempty (Homotopy f.hom g.hom) ∨ Nonempty (Homotopy f.hom (-g).hom) := by
  have := Kom.congruence_homotopic (C := Mat_ (Cob3l 0))
  have hs : Congruence (signRel (KomH (Mat_ (Cob3l 0)))) :=
    { equivalence :=
        ⟨fun _ => .inl rfl,
          fun h => h.elim (fun e => .inl e.symm) fun e => .inr (by rw [e, neg_neg]),
          by rintro a b c (rfl | rfl) (rfl | rfl) <;> simp [signRel]⟩
      comp_left := by rintro _ _ _ a b b' (rfl | rfl) <;> simp [signRel]
      comp_right := by rintro _ _ _ a a' b (rfl | rfl) <;> simp [signRel] }
  rw [Projectivization.functor, @CategoryTheory.Quotient.functor_map_eq_iff _ _ _ hs, signRel]
  refine or_congr (CategoryTheory.Quotient.functor_map_eq_iff _ _ _) ?_
  rw [show -(CategoryTheory.Quotient.functor (Kom.homotopic (Mat_ (Cob3l 0)))).map g =
      (CategoryTheory.Quotient.functor (Kom.homotopic _)).map (-g) from rfl]
  exact CategoryTheory.Quotient.functor_map_eq_iff _ _ _

/-- Equality in `Kob/±h(∅)` over the undotted category is homotopy up to sign. -/
theorem toKobUpToSign_map_eq_iff {K L : CochainComplex (Mat_ (UndottedCob ℤ 0)) ℤ} (f g : K ⟶ L) :
    (toKobUpToSign ℤ).map f = (toKobUpToSign ℤ).map g ↔
      Nonempty (Homotopy f g) ∨ Nonempty (Homotopy f (-g)) := by
  have hq : ∀ a b : K ⟶ L, (HomotopyCategory.quotient _ _).map a =
      (HomotopyCategory.quotient _ _).map b ↔ Nonempty (Homotopy a b) := fun a b =>
    ⟨fun h => ⟨HomotopyCategory.homotopyOfEq _ _ h⟩,
      fun ⟨h⟩ => HomotopyCategory.eq_of_homotopy _ _ h⟩
  refine (CategoryTheory.Quotient.functor_map_eq_iff
    (Canon.signRel (HomotopyCategory (Mat_ (UndottedCob ℤ 0)) (ComplexShape.up ℤ))) _ _).trans ?_
  rw [Canon.signRel]
  refine or_congr (hq f g) ?_
  rw [← Functor.map_neg]
  exact hq f (-g)

/-- Two chain maps of formal complexes without ends are equal up to homotopy and sign exactly
when they are so over the undotted category. -/
theorem projectivization_map_eq_iff {K L : Kom (Mat_ (Cob3l 0))} (f g : K ⟶ L) :
    (Projectivization.functor (KomH (Mat_ (Cob3l 0)))).map
        ((CategoryTheory.Quotient.functor (Kom.homotopic _)).map f) =
      (Projectivization.functor (KomH (Mat_ (Cob3l 0)))).map
        ((CategoryTheory.Quotient.functor (Kom.homotopic _)).map g) ↔
      (toKobUpToSign ℤ).map (komToUndotted.map f) =
        (toKobUpToSign ℤ).map (komToUndotted.map g) := by
  rw [projectivization_quotient_map_eq_iff, toKobUpToSign_map_eq_iff,
    ← nonempty_homotopy_komToUndotted_iff, ← nonempty_homotopy_komToUndotted_iff f (-g),
    Functor.map_neg]

end BarNatan
