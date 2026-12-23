/-
Disoriented cobordisms, in the two parts of the library.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.Gluing
import Canon.ClarkMorrisonWalker.Category
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.CobordismCategory

/-!
# Disoriented cobordisms in both forms

Every cobordism is the class of a surface, and reading surfaces in the other form is a fully
faithful functor between the two categories of disoriented cobordisms, which keeps the degree.

## Main results

* `ClarkMorrisonWalker.cobFunctor`, full and faithful;
* `ClarkMorrisonWalker.degree_toOtherCob`.
-/

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

attribute [local instance] DisorientedSmoothing.circleFintype DisorientedSmoothing.sourceFintype
  DisorientedSmoothing.sinkFintype

open CategoryTheory Sum
open Canon.ClarkMorrisonWalker (DottedDisorientedCobordism)

variable {S T U : DisorientedSmoothing}

/-- Every cobordism is the class of a surface. -/
theorem DisorientedCobordism.exists_mk_eq (f : DisorientedCobordism S T) :
    ∃ Y, DisorientedCobordism.mk Y = f := Quotient.exists_rep f

/-- A cobordism in the other form. -/
def toOtherCob (f : DisorientedCobordism S T) :
    DottedDisorientedCobordism S.toOther T.toOther :=
  DottedDisorientedCobordism.mk f.exists_mk_eq.choose.toOther

theorem toOtherCob_mk (Y : DisorientedSurface S T) :
    toOtherCob (DisorientedCobordism.mk Y) = DottedDisorientedCobordism.mk Y.toOther :=
  Quotient.sound <| DisorientedSurface.toOther_isHomeomorphic_iff.2 <|
    Quotient.exact (DisorientedCobordism.mk Y).exists_mk_eq.choose_spec

theorem toOtherCob_injective : Function.Injective (toOtherCob (S := S) (T := T)) := by
  intro f g h
  obtain ⟨Y, rfl⟩ := f.exists_mk_eq
  obtain ⟨Z, rfl⟩ := g.exists_mk_eq
  rw [toOtherCob_mk, toOtherCob_mk] at h
  exact Quotient.sound (DisorientedSurface.toOther_isHomeomorphic_iff.1 (Quotient.exact h))

theorem toOtherCob_surjective : Function.Surjective (toOtherCob (S := S) (T := T)) := by
  intro f
  obtain ⟨W, rfl⟩ := f.exists_mk_eq
  exact ⟨DisorientedCobordism.mk (DisorientedSurface.ofOther W), (toOtherCob_mk _).trans
    (Quotient.sound (DisorientedSurface.toOther_ofOther_isHomeomorphic W))⟩

theorem toOtherCob_comp (f : DisorientedCobordism S T) (g : DisorientedCobordism T U) :
    toOtherCob (f.comp g) = (toOtherCob f).comp (toOtherCob g) := by
  obtain ⟨Y, rfl⟩ := f.exists_mk_eq
  obtain ⟨Z, rfl⟩ := g.exists_mk_eq
  have h : (DisorientedCobordism.mk Y).comp (DisorientedCobordism.mk Z) =
      DisorientedCobordism.mk (Y.comp Z) :=
    rfl
  rw [h, toOtherCob_mk, toOtherCob_mk, toOtherCob_mk, DottedDisorientedCobordism.comp_mk]
  exact Quotient.sound (DisorientedSurface.toOther_comp Y Z)

theorem toOtherCob_id (S : DisorientedSmoothing) :
    toOtherCob (𝟙 S) = 𝟙 S.toOther := by
  obtain ⟨f, hf⟩ := toOtherCob_surjective (S := S) (T := S) (𝟙 S.toOther)
  calc toOtherCob (𝟙 S) = toOtherCob (𝟙 S) ≫ 𝟙 S.toOther :=
       (Category.comp_id (X := S.toOther) (Y := S.toOther) _).symm
    _ = (toOtherCob (𝟙 S)).comp (toOtherCob f) := by rw [hf]; rfl
    _ = toOtherCob (DisorientedCobordism.comp (𝟙 S) f) := (toOtherCob_comp _ _).symm
    _ = toOtherCob f := congrArg toOtherCob (Category.id_comp (X := S) (Y := S) f)
    _ = 𝟙 S.toOther := hf

/-- Smoothings and cobordisms in the other form. -/
def cobFunctor : DisorientedSmoothing ⥤ Canon.ClarkMorrisonWalker.DisorientedSmoothing where
  obj S := S.toOther
  map f := toOtherCob f
  map_id S := toOtherCob_id S
  map_comp f g := toOtherCob_comp f g

instance : cobFunctor.Faithful where
  map_injective h := toOtherCob_injective h

instance : cobFunctor.Full where
  map_surjective f := toOtherCob_surjective f

/-- The two Euler characteristics agree. -/
theorem DisorientedSurface.eulerChar_toOther (Y : DisorientedSurface S T) :
    Y.toOther.eulerChar = Y.eulerChar := by
  have h4 := Canon.ClarkMorrisonWalker.DisorientedSurface.four_mul_eulerChar Y.toOther
  let : Fintype Y.Region := Fintype.ofFinite _
  let : Fintype Y.Seam := Fintype.ofFinite _
  have hdeg : (Y.toOther.regions.map Canon.BarNatan.ComponentData.degree).sum =
      ∑ r, (4 * Y.euler r - ((Y.markSides r).card : ℤ)) := by
    rw [Finset.sum_eq_multiset_sum, DisorientedSurface.regions_toOther, Multiset.map_map]
    exact congrArg Multiset.sum (Multiset.map_congr (by congr) fun r _ => rfl)
  have hsides : ∑ r, ((Y.markSides r).card : ℤ) =
      Fintype.card (Canon.ClarkMorrisonWalker.BoundarySide S.toOther T.toOther) := by
    rw [← Nat.cast_sum, ← Finset.card_univ]
    refine congrArg Nat.cast (Eq.trans ?_
      (Finset.card_eq_sum_card_fiberwise (f := fun x => Y.regionOf (sidePiece Y.seamOf x.1 x.2))
        (t := Finset.univ) fun _ _ => Finset.mem_univ _).symm)
    exact Finset.sum_congr rfl fun r _ => rfl
  have hcard : Fintype.card (Canon.ClarkMorrisonWalker.BoundarySide S.toOther T.toOther) =
      4 * Nat.card {m : EndMark S T // m.isEntry = true} := by
    have e : {m : EndMark S T // m.isEntry = true} ≃ S.Sink ⊕ T.Source :=
      { toFun := fun
          | ⟨inl (inr x), _⟩ => inl x
          | ⟨inr (inl x), _⟩ => inr x
          | ⟨inl (inl _), h⟩ => absurd h Bool.false_ne_true
          | ⟨inr (inr _), h⟩ => absurd h Bool.false_ne_true
        invFun := Sum.elim (fun x => ⟨inl (inr x), rfl⟩) fun x => ⟨inr (inl x), rfl⟩
        left_inv := by
          rintro ⟨(x | x) | (x | x), h⟩ <;> first | rfl | exact absurd h Bool.false_ne_true
        right_inv := by rintro (x | x) <;> rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sum]
    have h₁ := S.natCard_source
    have h₂ := T.natCard_source
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h₁ h₂
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool]
    omega
  rw [hdeg, Finset.sum_sub_distrib, hsides, hcard, ← Finset.mul_sum] at h4
  rw [DisorientedSurface.eulerChar, finsum_eq_sum_of_fintype]
  omega

/-- The two degrees agree. -/
theorem degree_toOtherCob (Y : DisorientedSurface S T) :
    Y.toOther.degree = Y.degree := by
  let : Fintype Y.Region := Fintype.ofFinite _
  rw [Canon.ClarkMorrisonWalker.DisorientedSurface.degree, DisorientedSurface.degree,
    Y.eulerChar_toOther, finsum_eq_sum_of_fintype, DisorientedSurface.regions_toOther,
    Multiset.map_map]
  congr 2
  rw [← Nat.cast_sum, Finset.sum_eq_multiset_sum]
  exact congrArg Nat.cast (congrArg Multiset.sum (Multiset.map_congr (by congr) fun r _ => rfl))

end ClarkMorrisonWalker

end
