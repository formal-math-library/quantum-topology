/-
Tests for `CategoryTheory.KaroubiEnvelope`.
-/
import Canon.CategoryTheory.Idempotents.KaroubiEnvelope
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Types.Basic

/-!
# Tests for the Karoubi envelope

* objects are exactly the pairs `(b, e)` with `e ∘ e = e`;
* arrows `(b, e) ⟶ (b', e')` are exactly the arrows `f` of `C` with `e' ∘ f = f` and `f ∘ e = f`
  (equivalently `f = e' ∘ f ∘ e`), and an arrow is determined by its `f`;
* composition is that of `C`, and the identity of `(b, e)` is `e`;
* `b ↦ (b, 1_b)` is a full and faithful functor `C ⥤ Kar(C)`, an equivalence when the
  idempotents of `C` split; every idempotent of `Kar(C)` splits, and `(b, e)` splits `e`;
* in the category of types, the constant map `true` on `Bool` gives an object of the envelope
  isomorphic to the image of a one-point type; its identity is not the identity map of `Bool`,
  and the identity map of `Bool` is not an arrow on it.
-/

namespace KaroubiEnvelopeSanity

open CategoryTheory Idempotents

universe v u

variable {C : Type u} [Category.{v} C]

/-- The underlying category of `Kar(C)` is Mathlib's `Idempotents.Karoubi C`: the objects, the
arrows, the identities and the composition are the same. -/
theorem karoubiEnvelope_eq : KaroubiEnvelope C = Cat.of (Karoubi C) :=
  rfl

/-- The objects of `Kar(C)` are the pairs `(b, e)` with `e` idempotent. -/
theorem exists_obj_iff (b : C) (e : b ⟶ b) :
    (∃ B : KaroubiEnvelope C, (⟨B.X, B.p⟩ : Σ X : C, X ⟶ X) = ⟨b, e⟩) ↔ e ≫ e = e := by
  refine ⟨?_, fun h => ⟨⟨b, e, h⟩, rfl⟩⟩
  rintro ⟨B, h⟩
  cases h
  exact B.idem

/-- Two objects of `Kar(C)` with the same underlying pair are equal. -/
theorem obj_ext {P Q : KaroubiEnvelope C}
    (h : (⟨P.X, P.p⟩ : Σ X : C, X ⟶ X) = ⟨Q.X, Q.p⟩) : P = Q := by
  obtain ⟨X, p, hp⟩ := P
  obtain ⟨Y, q, hq⟩ := Q
  cases h
  rfl

/-- The arrows `(b, e) ⟶ (b', e')` of `Kar(C)` are the arrows `f : b ⟶ b'` with `e' ∘ f = f`
and `f ∘ e = f`. -/
theorem exists_hom_iff {P Q : KaroubiEnvelope C} (f : P.X ⟶ Q.X) :
    (∃ g : P ⟶ Q, g.f = f) ↔ f ≫ Q.p = f ∧ P.p ≫ f = f := by
  refine ⟨?_, fun ⟨h1, h2⟩ => ⟨⟨f, by rw [h1, h2]⟩, rfl⟩⟩
  rintro ⟨g, rfl⟩
  exact ⟨Karoubi.comp_p g, Karoubi.p_comp g⟩

/-- The two absorption equations amount to the single equation `f = e' ∘ f ∘ e`. -/
theorem absorb_iff {P Q : KaroubiEnvelope C} (f : P.X ⟶ Q.X) :
    f ≫ Q.p = f ∧ P.p ≫ f = f ↔ f = P.p ≫ f ≫ Q.p := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
  · intro h
    constructor
    · rw [h, Category.assoc, Category.assoc, Q.idem]
    · rw [h, ← Category.assoc, P.idem]

/-- An arrow of `Kar(C)` is determined by its underlying arrow of `C`. -/
theorem hom_eq_iff {P Q : KaroubiEnvelope C} (g h : P ⟶ Q) : g = h ↔ g.f = h.f :=
  ⟨fun e => e ▸ rfl, fun e => Karoubi.hom_ext g h e⟩

/-- Composition in `Kar(C)` is composition in `C`. -/
theorem comp_f {P Q R : KaroubiEnvelope C} (g : P ⟶ Q) (h : Q ⟶ R) : (g ≫ h).f = g.f ≫ h.f :=
  rfl

/-- The identity of `(b, e)` is `e`. -/
theorem id_f (P : KaroubiEnvelope C) : (𝟙 P : P ⟶ P).f = P.p :=
  rfl

/-- The functor `C ⥤ Kar(C)` sends `b` to `(b, 1_b)` and is the identity on arrows. -/
theorem toKaroubi_obj_map (b b' : C) (f : b ⟶ b') :
    ((toKaroubi C).obj b : KaroubiEnvelope C).X = b ∧
      ((toKaroubi C).obj b : KaroubiEnvelope C).p = 𝟙 b ∧ ((toKaroubi C).map f).f = f :=
  ⟨rfl, rfl, rfl⟩

/-- The functor `C ⥤ Kar(C)` is full and faithful. -/
theorem toKaroubi_map_bijective (b b' : C) :
    Function.Bijective
      ((toKaroubi C).map : (b ⟶ b') → ((toKaroubi C).obj b ⟶ (toKaroubi C).obj b')) :=
  ⟨(toKaroubi C).map_injective, (toKaroubi C).map_surjective⟩

/-- Every idempotent of `Kar(C)` splits. -/
theorem isIdempotentComplete : IsIdempotentComplete (KaroubiEnvelope C) :=
  (inferInstance : IsIdempotentComplete (Karoubi C))

/-- The object `(b, e)` splits the idempotent `e` of `(b, 1_b)`: there are arrows
`(b, 1_b) ⟶ (b, e) ⟶ (b, 1_b)` composing to `e` one way and to the identity the other way. -/
theorem exists_splitting (P : KaroubiEnvelope C) :
    ∃ (r : (toKaroubi C).obj P.X ⟶ P) (s : P ⟶ (toKaroubi C).obj P.X),
      r ≫ s = (toKaroubi C).map P.p ∧ s ≫ r = 𝟙 P :=
  ⟨⟨P.p, by change 𝟙 _ ≫ P.p ≫ P.p = P.p; rw [P.idem, Category.id_comp]⟩,
    ⟨P.p, by change P.p ≫ P.p ≫ 𝟙 _ = P.p; rw [Category.comp_id, P.idem]⟩,
    Karoubi.hom_ext _ _ P.idem, Karoubi.hom_ext _ _ P.idem⟩

/-- If the idempotents of `C` split, `C ⥤ Kar(C)` is an equivalence. -/
theorem isEquivalence_toKaroubi [IsIdempotentComplete C] : (toKaroubi C).IsEquivalence :=
  Idempotents.toKaroubi_isEquivalence C

/-- If `C ⥤ Kar(C)` is an equivalence, the idempotents of `C` split. -/
theorem isIdempotentComplete_of_isEquivalence (h : (toKaroubi C).IsEquivalence) :
    IsIdempotentComplete C :=
  (isIdempotentComplete_iff_of_equivalence (toKaroubi C).asEquivalence).mpr inferInstance

/-! ### An example in the category of types -/

/-- The constant map `true` on `Bool`. -/
def constTrue : Bool ⟶ Bool :=
  TypeCat.ofHom fun _ => true

/-- The object `(Bool, const true)` of the Karoubi envelope of the category of types. -/
def boolTrue : KaroubiEnvelope (Type) :=
  ⟨Bool, constTrue, rfl⟩

/-- The identity of `(Bool, const true)` is the constant map, which is not the identity map. -/
theorem id_boolTrue_ne : (𝟙 boolTrue : boolTrue ⟶ boolTrue).f ≠ 𝟙 Bool := by
  intro h
  have := congrArg (fun g : Bool ⟶ Bool => g false) h
  exact absurd this (by decide)

/-- The identity map of `Bool` is not an arrow of the envelope on `(Bool, const true)`. -/
theorem not_exists_hom_id : ¬ ∃ g : boolTrue ⟶ boolTrue, g.f = 𝟙 Bool := by
  rintro ⟨g, hg⟩
  have h := (exists_hom_iff (P := boolTrue) (Q := boolTrue) (𝟙 Bool)).mp ⟨g, hg⟩
  have := congrArg (fun g : Bool ⟶ Bool => g false) h.1
  exact absurd this (by decide)

/-- The object `(Bool, const true)` is isomorphic to the image of a one-point type. -/
theorem nonempty_iso_boolTrue : Nonempty (boolTrue ≅ (toKaroubi (Type)).obj Unit) := by
  exact ⟨⟨⟨TypeCat.ofHom fun _ => (), rfl⟩, ⟨TypeCat.ofHom fun _ => true, rfl⟩,
    Karoubi.hom_ext _ _ rfl, Karoubi.hom_ext _ _ rfl⟩⟩

/-- The object `(Bool, const true)` is not isomorphic to the image `(Bool, 1)` of `Bool`. -/
theorem isEmpty_iso_boolTrue : IsEmpty (boolTrue ≅ (toKaroubi (Type)).obj Bool) := by
  refine ⟨fun i => ?_⟩
  have h1 : i.inv.f ≫ i.hom.f = 𝟙 Bool := congrArg Karoubi.Hom.f i.inv_hom_id
  have h2 : constTrue ≫ i.hom.f = i.hom.f := Karoubi.p_comp i.hom
  have h3 : ∀ x : Bool, i.hom.f x = i.hom.f true := fun x =>
    (congrArg (fun g : Bool ⟶ Bool => g x) h2).symm.trans rfl
  have h4 : ∀ y : Bool, i.hom.f (i.inv.f y) = y := fun y =>
    congrArg (fun g : Bool ⟶ Bool => g y) h1
  have ht : i.hom.f true = true := (h3 _).symm.trans (h4 true)
  have hf : i.hom.f true = false := (h3 _).symm.trans (h4 false)
  exact Bool.noConfusion (ht.symm.trans hf : (true : Bool) = false)

end KaroubiEnvelopeSanity
