/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.HigherCat.HoMonoidal
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.LoopActionUnit
import Canon.TensorCat.TC.Presentation

/-!
# The distinguished objects of a symmetric monoidal Segal space

In a symmetric monoidal Segal space `A` the value `A⟨0⟩` is weakly equivalent to a point and gives a
distinguished object of every `A⟨m⟩`, the unit for `m = 1` (Calaque–Scheimbauer, Examples 3.8 and
3.10).  This file proves that the objects with the property `TensorCat.IsUnitObj` are these.

## Main results

* `Checks.isUnitObj_iff_nonempty_iso_unit`: an object of `A⟨1⟩` has the property exactly when it is
  the unit of the symmetric monoidal structure that `A` induces on the homotopy category.
* `Checks.isUnitObj_iff_forall_segalMorphism`: an object of `A⟨m⟩` has the property exactly when its
  `m` images in `A⟨1⟩` have it.
-/

open CategoryTheory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace TensorCat Simplicial
  Opposite

universe w

namespace Checks

/-- Objects of a Segal space that are isomorphic in its homotopy category are equivalent. -/
theorem isEquivalentObj_of_iso {X : NUpleSimplicialSpace.{w} 1} (hX : IsSegalSpace X.zeroSlice)
    {x y : X.Obj} (i : hoCat.mk x ≅ hoCat.mk y) : IsEquivalentObj X x y := by
  obtain ⟨a, ha⟩ := hoCat.exists_homMk_eq hX i.hom
  obtain ⟨b, hb⟩ := hoCat.exists_homMk_eq hX i.inv
  have key : ∀ {p q : X.Obj} (f : (X.homSpace p q).Obj) (g : (X.homSpace q p).Obj),
      hoCat.homMk f ≫ hoCat.homMk g = 𝟙 (hoCat.mk p) →
        ∃ t : (X.compSpace p q p).Obj,
          Quot.mk (IsEquivalentObj (X.homSpace p q)) (objMap (X.compFirst p q p) t) = Quot.mk _ f ∧
          Quot.mk (IsEquivalentObj (X.homSpace q p)) (objMap (X.compSecond p q p) t) =
            Quot.mk _ g ∧
          Quot.mk (IsEquivalentObj (X.homSpace p p)) (objMap (X.compComposite p q p) t) =
            Quot.mk _ (X.idHom p) := by
    intro p q f g h
    obtain ⟨t, e₁, e₂⟩ : ∃ t : (X.compSpace p q p).Obj,
        Quot.mk (IsEquivalentObj (X.homSpace p q)) (objMap (X.compFirst p q p) t) = Quot.mk _ f ∧
        Quot.mk (IsEquivalentObj (X.homSpace q p)) (objMap (X.compSecond p q p) t) =
          Quot.mk _ g := by
      obtain ⟨c, ⟨t, h₁, h₂, -⟩, -⟩ := SegalComposition.existsUnique hX
        (x := X.objZero p) (y := X.objZero q) (z := X.objZero p) (SSet.π₀.mk f) (SSet.π₀.mk g)
      exact ⟨t, hoCat.class_eq_of_π₀_mk_eq h₁, hoCat.class_eq_of_π₀_mk_eq h₂⟩
    refine ⟨t, e₁, e₂, hoCat.class_eq_of_π₀_mk_eq (hoCat.π₀_mk_eq_of_homMk_eq hX ?_)⟩
    rw [← hoCat.homMk_comp, hoCat.homMk_congr e₁, hoCat.homMk_congr e₂, h, hoCat.homMk_idHom]
  refine ⟨Quot.mk _ a, Quot.mk _ b, key a b ?_, key b a ?_⟩
  · rw [ha, hb, i.hom_inv_id]
  · rw [ha, hb, i.inv_hom_id]

section Unit

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (0 + 1)}

/-- The values of a symmetric monoidal Segal space are Segal spaces. -/
theorem isSegalSpace_zeroSlice (hA : IsSymmetricMonoidal A) (m : SegalGamma) :
    IsSegalSpace (A.obj m).zeroSlice := by
  rw [← slice_first_eq_zeroSlice]
  exact (hA.1 m).1 0 _

/-- The value at `⟨0⟩` of a symmetric monoidal Segal space has an object. -/
theorem nonempty_obj_zero (hA : IsSymmetricMonoidal A) : Nonempty (A.obj (0 : ℕ)).Obj := by
  have := hA.isEquivalence_hoSegalFunctor 0
  exact ⟨((hoSegalFunctor A 0).objPreimage fun β => β.elim0).as⟩

/-- An object of `A⟨1⟩` is distinguished exactly when it is the unit of a symmetric monoidal
structure that `A` induces on the homotopy category. -/
theorem isUnitObj_iff_nonempty_iso_unit [MonoidalCategory (hoCat (A.obj (1 : ℕ)))]
    [SymmetricCategory (hoCat (A.obj (1 : ℕ)))] (hA : Nonempty (InducedComparisons A))
    (x : (A.obj (1 : ℕ)).Obj) :
    IsUnitObj A x ↔ Nonempty (hoCat.mk x ≅ 𝟙_ (hoCat (A.obj (1 : ℕ)))) := by
  obtain ⟨⟨hmon, -, u, -, -, -⟩⟩ := hA
  constructor
  · rintro ⟨-, e, h⟩
    obtain ⟨i⟩ := hoCat.nonempty_iso_of_isEquivalentObj h
    exact ⟨i.symm ≪≫ (u.app (hoCat.mk e)).symm⟩
  · rintro ⟨i⟩
    obtain ⟨e⟩ := nonempty_obj_zero hmon
    exact ⟨hmon, e, isEquivalentObj_of_iso (isSegalSpace_zeroSlice hmon _)
      ((u.app (hoCat.mk e)).symm ≪≫ i.symm)⟩

/-- An object of `A⟨m⟩` is distinguished exactly when its images in `A⟨1⟩` under the `m` Segal
morphisms are. -/
theorem isUnitObj_iff_forall_segalMorphism (hA : IsSymmetricMonoidal A) {m : ℕ}
    (x : (A.obj m).Obj) :
    IsUnitObj A (m := m) x ↔
      ∀ β : Fin m, IsUnitObj A (objMap (A.map (SegalGamma.segalMorphism m β)) x) := by
  have hS := isSegalSpace_zeroSlice hA
  have key : ∀ (l : ℕ) (p q : (A.obj l).Obj),
      (∀ β : Fin l, Nonempty ((hoCat.map (A.map (SegalGamma.segalMorphism l β))).obj (hoCat.mk p) ≅
        (hoCat.map (A.map (SegalGamma.segalMorphism l β))).obj (hoCat.mk q))) →
        Nonempty (hoCat.mk p ≅ hoCat.mk q) := by
    intro l p q h
    have := hA.isEquivalence_hoSegalFunctor l
    exact ⟨(hoSegalFunctor A l).preimageIso (Pi.isoMk fun β => (h β).some)⟩
  have hu : ∀ (β : Fin m) (e : (A.obj (0 : ℕ)).Obj),
      objMap (A.map (SegalGamma.segalMorphism m β)) (objMap (A.map (SegalGamma.unitHom m)) e) =
        objMap (A.map (SegalGamma.unitHom (1 : ℕ))) e :=
    fun β e => objMap_map_gammaBase A e _
  constructor
  · rintro ⟨-, e, h⟩ β
    obtain ⟨i⟩ := hoCat.nonempty_iso_of_isEquivalentObj h
    refine ⟨hA, e, isEquivalentObj_of_iso (hS _) ?_⟩
    rw [← hu β]
    exact (hoCat.map (A.map (SegalGamma.segalMorphism m β))).mapIso i
  · intro h
    obtain ⟨e⟩ := nonempty_obj_zero hA
    obtain ⟨i⟩ := key m (objMap (A.map (SegalGamma.unitHom m)) e) x fun β => by
      obtain ⟨-, e', h'⟩ := h β
      obtain ⟨i'⟩ := hoCat.nonempty_iso_of_isEquivalentObj h'
      obtain ⟨j⟩ := key 0 e e' fun β => β.elim0
      have j' : (hoCat.map (A.map (SegalGamma.unitHom (1 : ℕ)))).obj (hoCat.mk e) ≅
          (hoCat.map (A.map (SegalGamma.unitHom (1 : ℕ)))).obj (hoCat.mk e') :=
        (hoCat.map (A.map (SegalGamma.unitHom (1 : ℕ)))).mapIso j
      exact ⟨eqToIso (congrArg hoCat.mk (hu β e)) ≪≫ j' ≪≫ i'⟩
    exact ⟨hA, e, isEquivalentObj_of_iso (hS _) i⟩

end Unit

end Checks
