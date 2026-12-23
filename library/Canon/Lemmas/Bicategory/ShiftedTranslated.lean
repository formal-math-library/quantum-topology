/-
The bicategory of shifted 1-morphisms inside the translation closure.
-/
import Canon.Bicategory.Shifted
import Canon.Lemmas.Bicategory.GradedAdditive
import Canon.Lemmas.Bicategory.Translation
import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# Shifted 1-morphisms and the translation closure

For a graded bicategory `B` the bicategory `Shifted B` and the translation closure
`Translated B` have the same objects and the same 1-morphisms, the pairs `f{t}`.  The
2-morphisms of `Shifted B` are the 2-morphisms of degree zero of `Translated B`.

* `Shifted.translate x s`: the translate `x{s}` of a shifted 1-morphism.
* `Shifted.translateMap`: a 2-morphism from `x` to `y` is one from `x{s}` to `y{s}`; the
  translation by `s` is an equivalence of each category of shifted 1-morphisms
  (`Shifted.translation_isEquivalence`).
* `Shifted.enrichedHom x y`: the sum of the underlying 2-morphisms of `B`, from the direct sum
  of the groups of 2-morphisms from `x{s}` to `y` over all integers `s`; it is bijective
  (`Shifted.enrichedHom_bijective`), and the 2-morphisms from `x{s}` to `y` are the 2-morphisms
  of degree `s` of the translation closure (`Shifted.mem_translated_deg_iff`).
* `Shifted.toTranslated`: the inclusion of `Shifted B` into `Translated B`, a strict
  pseudofunctor that does nothing on objects and on 1-morphisms; its image on 2-morphisms is
  the part of degree zero (`Shifted.toTranslated_map₂_mem_iff`), and in the translation
  closure `x` and `x{s}` are isomorphic (`Shifted.exists_iso_toTranslated_translate`).
* `Shifted.nonempty_iso_shift_iff`: `f{s}` and `g{t}` are isomorphic in `Shifted B` exactly
  when `f` and `g` are isomorphic in `B` by an isomorphism of degree `s - t`.
* `GradedRing.forall_mem_sub_iff_apply_one_mem`: the linear maps from a graded commutative
  ring to itself that preserve the degree after shifts.
-/

namespace CategoryTheory.Bicategory

universe w v u

open Bicategory

namespace Shifted

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- The translate `x{s}` of a shifted 1-morphism `x`: the same 1-morphism of `B`, with `s`
added to the shift. -/
abbrev translate {a b : Shifted B} (x : a ⟶ b) (s : ℤ) : a ⟶ b :=
  Hom.mk x.hom (x.shift + s)

/-- Translating by zero does nothing. -/
theorem translate_zero {a b : Shifted B} (x : a ⟶ b) : translate x 0 = x :=
  Hom.ext rfl (add_zero x.shift)

/-- Translating by `s` and then by `t` is translating by `s + t`. -/
theorem translate_translate {a b : Shifted B} (x : a ⟶ b) (s t : ℤ) :
    translate (translate x s) t = translate x (s + t) :=
  Hom.ext rfl (add_assoc x.shift s t)

/-- A 2-morphism from `x` to `y`, as a 2-morphism from `x{s}` to `y{s}`: the translation of
2-morphisms, which does not change the underlying 2-morphism of `B`. -/
def translateMap {a b : Shifted B} {x y : a ⟶ b} (s : ℤ) :
    (x ⟶ y) →+ (translate x s ⟶ translate y s) where
  toFun η := ⟨η.1, Grading.mem_of_eq
    (show x.shift - y.shift = x.shift + s - (y.shift + s) by ring) η.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Translation of 2-morphisms is bijective: the 2-morphisms from `x{s}` to `y{s}` are those
from `x` to `y`. -/
theorem translateMap_bijective {a b : Shifted B} {x y : a ⟶ b} (s : ℤ) :
    Function.Bijective (translateMap (x := x) (y := y) s) :=
  ⟨fun _ _ h => Subtype.ext (by
      have h' := congrArg Subtype.val h
      exact h'),
    fun θ => ⟨⟨θ.1, Grading.mem_of_eq
      (show x.shift + s - (y.shift + s) = x.shift - y.shift by ring) θ.2⟩, rfl⟩⟩

/-- The underlying 2-morphism of `B` of a 2-morphism of `Shifted B`, as an additive map. -/
def underlying {a b : Shifted B} (x y : a ⟶ b) : (x ⟶ y) →+ (x.hom ⟶ y.hom) :=
  AddSubgroup.subtype _

/-- The enriched hom of two shifted 1-morphisms `x` and `y`: the direct sum over all integers
`s` of the groups of 2-morphisms from `x{s}` to `y`, mapped to the 2-morphisms of `B` between
the underlying 1-morphisms by taking the sum of the underlying 2-morphisms. -/
def enrichedHom {a b : Shifted B} (x y : a ⟶ b) :
    (DirectSum ℤ fun s => (translate x s ⟶ y)) →+ (x.hom ⟶ y.hom) :=
  DirectSum.toAddMonoid fun s => underlying (translate x s) y

/-- On the summand of `s` the enriched hom is the underlying 2-morphism. -/
theorem enrichedHom_of {a b : Shifted B} (x y : a ⟶ b) (s : ℤ) (η : translate x s ⟶ y) :
    enrichedHom x y (DirectSum.of (fun s => (translate x s ⟶ y)) s η) = η.1 := by
  rw [enrichedHom, DirectSum.toAddMonoid_of]
  rfl

/-- The enriched hom is bijective: every 2-morphism of `B` from the 1-morphism under `x` to
the one under `y` is, in exactly one way, a sum of 2-morphisms from the translates `x{s}` to
`y`. -/
theorem enrichedHom_bijective {a b : Shifted B} (x y : a ⟶ b) :
    Function.Bijective (enrichedHom x y) :=
  GradedModule.isInternal_comp_equiv ((Equiv.addLeft x.shift).trans (Equiv.subRight y.shift))
    (Grading.isInternal x.hom y.hom)

/-- A 2-morphism of the translation closure from `x` to `y` has degree `s` exactly when it is
a 2-morphism from the translate `x{s}` to `y` in `Shifted B`. -/
theorem mem_translated_deg_iff {a b : Shifted B} (x y : a ⟶ b) (s : ℤ)
    (θ : Translated.shift x.hom x.shift ⟶ Translated.shift y.hom y.shift) :
    θ ∈ (Translated.grading (B := B)).deg (Translated.shift x.hom x.shift)
        (Translated.shift y.hom y.shift) s ↔
      ∃ η : translate x s ⟶ y, η.1 = θ :=
  ⟨fun h => ⟨⟨θ, Grading.mem_of_eq
      (show s + x.shift - y.shift = x.shift + s - y.shift by ring) h⟩, rfl⟩,
    fun ⟨η, h⟩ => h ▸ Grading.mem_of_eq
      (show x.shift + s - y.shift = s + x.shift - y.shift by ring) η.2⟩

/-- The translation by `s` is an equivalence of categories: it is undone by the translation
by `-s`. -/
theorem translation_isEquivalence (a b : Shifted B) (s : ℤ) :
    (translation a b s).IsEquivalence where
  faithful := ⟨fun h => (translateMap_bijective s).1 h⟩
  full := ⟨fun θ => (translateMap_bijective s).2 θ⟩
  essSurj := ⟨fun x => ⟨translate x (-s), ⟨eqToIso (by
    show translate (translate x (-s)) s = x
    rw [translate_translate, neg_add_cancel, translate_zero])⟩⟩⟩

variable (B) in
/-- The inclusion of the bicategory of shifted 1-morphisms into the translation closure: it
does nothing on objects and on 1-morphisms, and takes a 2-morphism to the underlying
2-morphism of `B`. -/
noncomputable def toTranslated : StrictPseudofunctor (Shifted B) (Translated B) where
  obj a := ⟨a.as⟩
  map x := (x.hom, x.shift)
  map₂ η := η.1
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left {a b c} f g g' η := by
    show f.hom ◁ η.1 = 𝟙 (f.hom ≫ g.hom) ≫ f.hom ◁ η.1 ≫ 𝟙 (f.hom ≫ g'.hom)
    rw [Category.id_comp, Category.comp_id]
  map₂_whisker_right {a b c f f'} η g := by
    show η.1 ▷ g.hom = 𝟙 (f.hom ≫ g.hom) ≫ η.1 ▷ g.hom ≫ 𝟙 (f'.hom ≫ g.hom)
    rw [Category.id_comp, Category.comp_id]
  map₂_associator {a b c d} f g h := by
    show (α_ f.hom g.hom h.hom).hom = 𝟙 ((f.hom ≫ g.hom) ≫ h.hom) ≫
      𝟙 (f.hom ≫ g.hom) ▷ h.hom ≫ (α_ f.hom g.hom h.hom).hom ≫
        f.hom ◁ 𝟙 (g.hom ≫ h.hom) ≫ 𝟙 (f.hom ≫ g.hom ≫ h.hom)
    simp
  map₂_left_unitor {a b} f := by
    show (λ_ f.hom).hom = 𝟙 (𝟙 a.as ≫ f.hom) ≫ 𝟙 (𝟙 a.as) ▷ f.hom ≫ (λ_ f.hom).hom
    simp
  map₂_right_unitor {a b} f := by
    show (ρ_ f.hom).hom = 𝟙 (f.hom ≫ 𝟙 b.as) ≫ f.hom ◁ 𝟙 (𝟙 b.as) ≫ (ρ_ f.hom).hom
    simp
  map_id _ := rfl
  mapId_eq_eqToIso _ := rfl
  map_comp _ _ := rfl
  mapComp_eq_eqToIso _ _ := rfl

/-- The inclusion into the translation closure is injective on 2-morphisms. -/
theorem toTranslated_map₂_injective {a b : Shifted B} (x y : a ⟶ b) :
    Function.Injective fun η : x ⟶ y => (toTranslated B).map₂ η :=
  fun _ _ h => Subtype.ext h

/-- A 2-morphism of the translation closure between two shifted 1-morphisms has degree zero
exactly when it is a 2-morphism of `Shifted B`. -/
theorem toTranslated_map₂_mem_iff {a b : Shifted B} (x y : a ⟶ b)
    (θ : (toTranslated B).map x ⟶ (toTranslated B).map y) :
    θ ∈ (Translated.grading (B := B)).deg ((toTranslated B).map x)
        ((toTranslated B).map y) 0 ↔
      ∃ η : x ⟶ y, (toTranslated B).map₂ η = θ :=
  ⟨fun h => ⟨⟨θ, Grading.mem_of_eq
      (show (0 : ℤ) + x.shift - y.shift = x.shift - y.shift by ring) h⟩, rfl⟩,
    fun ⟨η, h⟩ => h ▸ Grading.mem_of_eq
      (show x.shift - y.shift = 0 + x.shift - y.shift by ring) η.2⟩

/-- In the translation closure a shifted 1-morphism `x` is isomorphic to its translate `x{s}`
by the identity 2-morphism of `B`, which has degree `s` there; its inverse has degree `-s`. -/
theorem exists_iso_toTranslated_translate {a b : Shifted B} (x : a ⟶ b) (s : ℤ) :
    ∃ e : (toTranslated B).map x ≅ (toTranslated B).map (translate x s),
      e.hom ∈ (Translated.grading (B := B)).deg _ _ s ∧
        e.inv ∈ (Translated.grading (B := B)).deg _ _ (-s) :=
  ⟨Translated.shiftIso x.hom x.shift (x.shift + s),
    Grading.mem_of_eq (show (0 : ℤ) = s + x.shift - (x.shift + s) by ring)
      (Grading.id_mem x.hom),
    Grading.mem_of_eq (show (0 : ℤ) = -s + (x.shift + s) - x.shift by ring)
      (Grading.id_mem x.hom)⟩

/-- An isomorphism of `Shifted B` from `f{s}` to `g{t}`, from an isomorphism from `f` to `g`
in `B` that is homogeneous of degree `s - t`. -/
def isoOfMemDeg {a b : B} {f g : a ⟶ b} (e : f ≅ g) {s t : ℤ}
    (h : e.hom ∈ Grading.deg f g (s - t)) : shift f s ≅ shift g t where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, Grading.mem_of_eq (neg_sub s t) (Grading.inv_mem_neg _ e h)⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

/-- The shifted 1-morphisms `f{s}` and `g{t}` are isomorphic in `Shifted B` exactly when `f`
and `g` are isomorphic in `B` by an isomorphism that is homogeneous of degree `s - t`. -/
theorem nonempty_iso_shift_iff {a b : B} (f g : a ⟶ b) (s t : ℤ) :
    Nonempty (shift f s ≅ shift g t) ↔ ∃ e : f ≅ g, e.hom ∈ Grading.deg f g (s - t) :=
  ⟨fun ⟨e⟩ => ⟨⟨e.hom.1, e.inv.1, congrArg Subtype.val e.hom_inv_id,
      congrArg Subtype.val e.inv_hom_id⟩, e.hom.2⟩,
    fun ⟨e, h⟩ => ⟨isoOfMemDeg e h⟩⟩

end Shifted

end CategoryTheory.Bicategory

namespace GradedRing

variable {R : Type*} [CommRing R] {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R]
  (𝒜 : ℤ → σ) [GradedRing 𝒜]

/-- For a graded commutative ring `R`, write `R{t}` for `R` with the part of degree `n - t` of
`R` in degree `n`.  An `R`-linear map from `R` to `R` preserves the degrees from `R{t}` to
`R{t'}` exactly when its value at `1`, by which it multiplies, has degree `t - t'`. -/
theorem forall_mem_sub_iff_apply_one_mem (t t' : ℤ) (φ : R →ₗ[R] R) :
    (∀ (n : ℤ) (m : R), m ∈ 𝒜 (n - t) → φ m ∈ 𝒜 (n - t')) ↔ φ 1 ∈ 𝒜 (t - t') := by
  constructor
  · intro h
    exact h t 1 (by
      rw [sub_self]
      exact SetLike.GradedOne.one_mem)
  · intro h n m hm
    have h1 : φ m = m * φ 1 := by
      rw [← smul_eq_mul, ← φ.map_smul, smul_eq_mul, mul_one]
    rw [h1]
    have h2 : n - t + (t - t') = n - t' := by ring
    exact h2 ▸ SetLike.GradedMul.mul_mem hm h

end GradedRing
