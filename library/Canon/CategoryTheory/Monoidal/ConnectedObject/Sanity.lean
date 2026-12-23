import Canon.CategoryTheory.Monoidal.ConnectedObject
import Canon.QT.Bordism.Combinatorial
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.Algebra.Group.TypeTags.Basic

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory.MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The unit (the empty object) is not connected. -/
theorem not_isConnectedObject_tensorUnit : ¬ IsConnectedObject (𝟙_ C) :=
  fun h => h.1.false (Iso.refl _)

/-- Connectedness is invariant under isomorphism. -/
theorem IsConnectedObject.of_iso {X Y : C} (e : X ≅ Y) (h : IsConnectedObject X) :
    IsConnectedObject Y :=
  ⟨⟨fun f => h.1.false (e ≪≫ f)⟩, fun A B ⟨f⟩ => h.2 A B ⟨e ≪≫ f⟩⟩

/-- A disjoint union of two non-empty objects is not connected. -/
theorem not_isConnectedObject_tensorObj {A B : C} (hA : IsEmpty (A ≅ 𝟙_ C))
    (hB : IsEmpty (B ≅ 𝟙_ C)) : ¬ IsConnectedObject (A ⊗ B) := by
  intro h
  rcases h.2 A B ⟨Iso.refl _⟩ with h' | h'
  · exact h'.elim hA.false
  · exact h'.elim hB.false

/-- A connected object is not the unit. -/
theorem IsConnectedObject.not_iso_tensorUnit {X : C} (h : IsConnectedObject X) (e : X ≅ 𝟙_ C) :
    False :=
  h.1.false e

end CategoryTheory.MonoidalCategory

namespace ConnectedObjectSanity

open Bordism.Combinatorial

/-- The object `n` of `(ℕ, +)` read as a discrete monoidal category. -/
abbrev num (n : ℕ) : Discrete (Multiplicative ℕ) := Discrete.mk (Multiplicative.ofAdd n)

/-- Isomorphic objects of the discrete category are equal numbers. -/
theorem toAdd_eq_of_iso {X Y : Discrete (Multiplicative ℕ)} (e : X ≅ Y) :
    Multiplicative.toAdd X.as = Multiplicative.toAdd Y.as :=
  congrArg Multiplicative.toAdd (Discrete.eq_of_hom e.hom)

/-- Compiled non-degenerate example: `1` is a connected object of `(ℕ, +)`. -/
theorem isConnectedObject_num_one : IsConnectedObject (num 1) := by
  refine ⟨⟨fun e => ?_⟩, fun A B ⟨e⟩ => ?_⟩
  · have h : (1 : ℕ) = 0 := toAdd_eq_of_iso e
    exact absurd h one_ne_zero
  · have h : (1 : ℕ) = Multiplicative.toAdd A.as + Multiplicative.toAdd B.as := toAdd_eq_of_iso e
    rcases Nat.eq_zero_or_pos (Multiplicative.toAdd A.as) with hA | hA
    · exact Or.inl ⟨Discrete.eqToIso (Multiplicative.toAdd.injective hA)⟩
    · refine Or.inr ⟨Discrete.eqToIso (Multiplicative.toAdd.injective ?_)⟩
      show Multiplicative.toAdd B.as = 0
      omega

/-- Non-example: `2 = 1 + 1` is not connected in `(ℕ, +)`. -/
theorem not_isConnectedObject_num_two : ¬ IsConnectedObject (num 2) := by
  intro h
  have key : ¬ Nonempty (num 1 ≅ 𝟙_ (Discrete (Multiplicative ℕ))) := fun ⟨f⟩ =>
    absurd (show (1 : ℕ) = 0 from toAdd_eq_of_iso f) one_ne_zero
  rcases h.2 (num 1) (num 1) ⟨Iso.refl _⟩ with h' | h'
  · exact key h'
  · exact key h'

/-- Non-example: `0` (the unit) is not connected in `(ℕ, +)`. -/
theorem not_isConnectedObject_num_zero : ¬ IsConnectedObject (num 0) :=
  not_isConnectedObject_tensorUnit

/-- On signed points: no isomorphism joins the point `+` to the empty object (there is not even
a morphism). -/
theorem isEmpty_plusPt_iso_unit : IsEmpty (OrientedPoints.plusPt ≅ 𝟙_ OrientedPoints) :=
  ⟨fun e => by
    rcases OneCob.Hom.arc e.hom (Sum.inl ⟨(0 : Fin 1), rfl⟩) with ⟨x, hx⟩ | ⟨x, _⟩
    · exact Bool.false_ne_true (hx.symm.trans rfl)
    · exact x.elim⟩

/-- On signed points: no isomorphism joins the point `−` to the empty object. -/
theorem isEmpty_minusPt_iso_unit : IsEmpty (OrientedPoints.minusPt ≅ 𝟙_ OrientedPoints) :=
  ⟨fun e => by
    rcases OneCob.Hom.arc e.inv (Sum.inr ⟨(0 : Fin 1), rfl⟩) with ⟨x, _⟩ | ⟨x, hx⟩
    · exact x.elim
    · exact Bool.false_ne_true (show false = true from hx)⟩

/-- Non-example on the named category of signed points: `+ ⊔ −` is not connected. -/
theorem not_isConnectedObject_plusPt_tensor_minusPt :
    ¬ IsConnectedObject (OrientedPoints.plusPt ⊗ OrientedPoints.minusPt) :=
  not_isConnectedObject_tensorObj isEmpty_plusPt_iso_unit isEmpty_minusPt_iso_unit

/-- In a composite `1 → 0 → 1` of Kock's skeleton the incoming and the outgoing circle lie on
different components: nothing is glued along the empty middle. -/
theorem comp_through_zero_rel (F : NormalForm (Fin 1) (Fin 0)) (G : NormalForm (Fin 0) (Fin 1)) :
    (NormalForm.comp F G).part.rel (Sum.inl 0) (Sum.inr 0) = false :=
  rfl

/-- In the identity cylinder the incoming and the outgoing circle lie on one component. -/
theorem id_one_rel :
    (NormalForm.ofEquiv (Equiv.refl (Fin 1))).part.rel (Sum.inl 0) (Sum.inr 0) = true := by
  decide

/-- On Kock's skeleton: the circle `1` is not isomorphic to the empty object `0`. -/
theorem isEmpty_twoCobSkel_one_iso_unit : IsEmpty ((⟨1⟩ : TwoCobSkel) ≅ 𝟙_ TwoCobSkel) :=
  ⟨fun e => by
    have h : (NormalForm.comp (A := Fin 1) (B := Fin 0) (C := Fin 1) e.hom e.inv).part.rel
          (Sum.inl 0) (Sum.inr 0) =
        (NormalForm.ofEquiv (Equiv.refl (Fin 1))).part.rel (Sum.inl 0) (Sum.inr 0) :=
      congrArg (fun F : NormalForm (Fin 1) (Fin 1) => F.part.rel (Sum.inl 0) (Sum.inr 0))
        e.hom_inv_id
    rw [comp_through_zero_rel, id_one_rel] at h
    exact Bool.false_ne_true h⟩

/-- Non-example on the named category Kock's skeleton: two circles `2 = 1 ⊔ 1` are not a
connected object. -/
theorem not_isConnectedObject_twoCobSkel_two : ¬ IsConnectedObject (⟨2⟩ : TwoCobSkel) :=
  not_isConnectedObject_tensorObj (A := (⟨1⟩ : TwoCobSkel)) (B := (⟨1⟩ : TwoCobSkel))
    isEmpty_twoCobSkel_one_iso_unit isEmpty_twoCobSkel_one_iso_unit

/-- Non-example on Kock's skeleton: the empty object `0` is not connected. -/
theorem not_isConnectedObject_twoCobSkel_zero :
    ¬ IsConnectedObject (𝟙_ TwoCobSkel) :=
  not_isConnectedObject_tensorUnit

end ConnectedObjectSanity

#print axioms CategoryTheory.MonoidalCategory.not_isConnectedObject_tensorUnit
#print axioms CategoryTheory.MonoidalCategory.IsConnectedObject.of_iso
#print axioms CategoryTheory.MonoidalCategory.not_isConnectedObject_tensorObj
#print axioms ConnectedObjectSanity.isConnectedObject_num_one
#print axioms ConnectedObjectSanity.not_isConnectedObject_num_two
#print axioms ConnectedObjectSanity.not_isConnectedObject_num_zero
#print axioms ConnectedObjectSanity.not_isConnectedObject_plusPt_tensor_minusPt
#print axioms ConnectedObjectSanity.not_isConnectedObject_twoCobSkel_zero
#print axioms ConnectedObjectSanity.isEmpty_twoCobSkel_one_iso_unit
#print axioms ConnectedObjectSanity.not_isConnectedObject_twoCobSkel_two

