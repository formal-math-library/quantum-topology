/-
Isomorphisms of graded 2-categories on shifted 1-morphisms.
-/
import Canon.Bicategory.Isomorphism
import Canon.Bridge.Proofs.KTheory.ShiftClass

/-!
# Isomorphisms of graded 2-categories on shifted 1-morphisms

An isomorphism of 2-categories that is additive on 2-morphisms and keeps and reflects their
degrees gives equivalences of the categories of shifted 1-morphisms.

## Main statements

* `CategoryTheory.StrictPseudofunctor.exists_shiftedFunctor`: the equivalences.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

noncomputable section

open CategoryTheory CategoryTheory.Bicategory

namespace CategoryTheory.StrictPseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] [∀ a b : C, Preadditive (a ⟶ b)] [Grading C]
  (Φ : StrictPseudofunctor B C)

/-- An isomorphism of 2-categories that is additive and keeps and reflects degrees gives
equivalences of the categories of shifted 1-morphisms, a shifted 1-morphism going to its image
with the same shift; the equivalences commute with shifts. -/
theorem exists_shiftedFunctor (hΦ : Φ.IsIsomorphism)
    (hadd : ∀ (a b : B) (f g : a ⟶ b) (η θ : f ⟶ g), Φ.map₂ (η + θ) = Φ.map₂ η + Φ.map₂ θ)
    (hdeg : ∀ (a b : B) (f g : a ⟶ b) (n : ℤ) (η : f ⟶ g),
      η ∈ Grading.deg f g n ↔ Φ.map₂ η ∈ Grading.deg (Φ.map f) (Φ.map g) n)
    (a b : B) (a' b' : C) (ha : Φ.obj a = a') (hb : Φ.obj b = b') :
    ∃ (K : ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b) ⥤
        ((Shifted.mk a' : Shifted C) ⟶ Shifted.mk b')) (_ : K.Additive),
      K.IsEquivalence ∧ SplitGrothendieck.CommutesWithShift K ∧
        ∀ (f : a ⟶ b) (t : ℤ) (g : a' ⟶ b'), HEq (Φ.map f) g →
        K.obj (Shifted.shift f t) = Shifted.shift g t := by
  subst ha hb
  let K : ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b) ⥤
      ((Shifted.mk (Φ.obj a) : Shifted C) ⟶ Shifted.mk (Φ.obj b)) :=
    { obj := fun M => Shifted.shift (Φ.map M.1) M.2
      map := fun {M N} f => ⟨Φ.map₂ f.1, (hdeg a b _ _ _ _).1 f.2⟩
      map_id := fun M => Subtype.ext (Φ.map₂_id M.1)
      map_comp := fun f g => Subtype.ext (Φ.map₂_comp f.1 g.1) }
  have : K.Additive := { map_add := fun {_ _ f g} => Subtype.ext (hadd _ _ _ _ f.1 g.1) }
  refine ⟨K, this, ?_, fun _ _ => rfl,
    fun f t g e => congrArg (fun g => Shifted.shift g t) (eq_of_heq e)⟩
  have : K.Faithful :=
    ⟨fun {M N} f g e => Subtype.ext ((hΦ.2.2 a b M.1 N.1).1 (congrArg Subtype.val e))⟩
  have : K.Full :=
    ⟨fun {M N} g => by
      obtain ⟨η, hη⟩ := (hΦ.2.2 a b M.1 N.1).2 g.1
      exact ⟨⟨η, (hdeg a b _ _ _ _).2 (hη ▸ g.2)⟩, Subtype.ext hη⟩⟩
  have : K.EssSurj :=
    ⟨fun Y => by
      obtain ⟨f, hf⟩ := (hΦ.2.1 a b).2 Y.1
      exact ⟨Shifted.shift f Y.2, ⟨eqToIso (Shifted.Hom.ext hf rfl)⟩⟩⟩
  exact { }

end CategoryTheory.StrictPseudofunctor
