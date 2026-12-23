/-
Nil Hecke relations and classes in split Grothendieck categories.
-/
import Canon.Lemmas.Bicategory.GradedDecategorification

/-!
# Nil Hecke relations and classes in split Grothendieck categories

Let endomorphisms `t`, `x`, `y` of an object satisfy the nil Hecke relations in two strands,
`x ≫ t = t ≫ y + 𝟙`, `y ≫ t = t ≫ x - 𝟙` and `t ≫ t = 0`. Then `t ≫ x` is an idempotent, and
`t` and `-(y ≫ t ≫ x)` identify its image with the image of the complementary idempotent. For a
1-morphism `f` of a locally preadditive bicategory this gives `[f] = 2 [f, t ≫ x]` in the split
Grothendieck category, and for a graded bicategory, with `t` of degree `-2 d` and `x`, `y` of
degree `2 d`, the graded form `[f] = (T ^ d + T ^ (-d)) [f{-d}, t ≫ x]`; the isomorphism behind
it, in the completed category of shifted 1-morphisms, is
`SplitGrothendieck.nonempty_iso_biprod_of_nilHecke`.
-/

namespace CategoryTheory

/-- In a preadditive category, if endomorphisms `t`, `x`, `y` of an object satisfy the nil Hecke
relations `x ≫ t = t ≫ y + 𝟙` and `t ≫ t = 0`, then `t ≫ x` is an idempotent. -/
theorem nilHecke_idem {C : Type*} [Category C] [Preadditive C] {f : C} (t x y : f ⟶ f)
    (h4 : x ≫ t = t ≫ y + 𝟙 f) (h1 : t ≫ t = 0) : (t ≫ x) ≫ t ≫ x = t ≫ x := by
  rw [Category.assoc, ← Category.assoc x t x, h4, Preadditive.add_comp, Preadditive.comp_add,
    Category.id_comp, Category.assoc, ← Category.assoc t t, h1, Limits.zero_comp, zero_add]

/-- In a preadditive category, let endomorphisms `t`, `x`, `y` of an object satisfy the nil
Hecke relations `x ≫ t = t ≫ y + 𝟙`, `y ≫ t = t ≫ x - 𝟙` and `t ≫ t = 0`. Then `t` and
`-(y ≫ t ≫ x)` factor the idempotent `t ≫ x` and the complementary idempotent `𝟙 - t ≫ x`. -/
theorem nilHecke_factor {C : Type*} [Category C] [Preadditive C] {f : C} (t x y : f ⟶ f)
    (h1 : x ≫ t = t ≫ y + 𝟙 f) (h2 : y ≫ t = t ≫ x - 𝟙 f) (h3 : t ≫ t = 0) :
    t ≫ (-(y ≫ t ≫ x)) = t ≫ x ∧ (-(y ≫ t ≫ x)) ≫ t = 𝟙 f - t ≫ x := by
  have h4 : t ≫ y ≫ t = -t := by
    have h5 : t ≫ y = x ≫ t - 𝟙 f := by rw [h1]; abel
    rw [← Category.assoc, h5, Preadditive.sub_comp, Category.assoc, h3, Limits.comp_zero,
      Category.id_comp, zero_sub]
  constructor
  · rw [Preadditive.comp_neg, ← Category.assoc, ← Category.assoc, Category.assoc t y t, h4,
      Preadditive.neg_comp, neg_neg]
  · rw [Preadditive.neg_comp, Category.assoc, Category.assoc, h1, Preadditive.comp_add,
      Preadditive.comp_add, Category.comp_id, ← Category.assoc t t y, h3, Limits.zero_comp,
      Limits.comp_zero, zero_add, h2]
    abel

namespace Bicategory

open Idempotents Limits

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts in
/-- The object of the idempotent completion cut out by the sum `e` of two orthogonal idempotents
`e₁` and `e₂` of a 1-morphism `f` is the direct sum of the objects cut out by `e₁` and by
`e₂`. -/
noncomputable def karOfIdemAddIso {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    {a b : B} (f : a ⟶ b) {e e₁ e₂ : f ⟶ f} (he : e ≫ e = e) (he₁ : e₁ ≫ e₁ = e₁)
    (he₂ : e₂ ≫ e₂ = e₂) (h₁₂ : e₁ ≫ e₂ = 0) (h₂₁ : e₂ ≫ e₁ = 0) (hsum : e₁ + e₂ = e) :
    karOfIdem f e he ≅ karOfIdem f e₁ he₁ ⊞ karOfIdem f e₂ he₂ := by
  subst hsum
  have h1 : (e₁ + e₂) ≫ e₁ = e₁ := by rw [Preadditive.add_comp, he₁, h₂₁, add_zero]
  have h2 : (e₁ + e₂) ≫ e₂ = e₂ := by rw [Preadditive.add_comp, he₂, h₁₂, zero_add]
  have h1' : e₁ ≫ (e₁ + e₂) = e₁ := by rw [Preadditive.comp_add, he₁, h₁₂, add_zero]
  have h2' : e₂ ≫ (e₁ + e₂) = e₂ := by rw [Preadditive.comp_add, he₂, h₂₁, zero_add]
  let c : BinaryBicone (karOfIdem f e₁ he₁) (karOfIdem f e₂ he₂) :=
    { pt := karOfIdem f (e₁ + e₂) he
      fst := ⟨matOfMap e₁, by
        show matOfMap (e₁ + e₂) ≫ matOfMap e₁ ≫ matOfMap e₁ = matOfMap e₁
        rw [matOfMap_comp, matOfMap_comp, he₁, h1]⟩
      snd := ⟨matOfMap e₂, by
        show matOfMap (e₁ + e₂) ≫ matOfMap e₂ ≫ matOfMap e₂ = matOfMap e₂
        rw [matOfMap_comp, matOfMap_comp, he₂, h2]⟩
      inl := ⟨matOfMap e₁, by
        show matOfMap e₁ ≫ matOfMap e₁ ≫ matOfMap (e₁ + e₂) = matOfMap e₁
        rw [matOfMap_comp, matOfMap_comp, h1', he₁]⟩
      inr := ⟨matOfMap e₂, by
        show matOfMap e₂ ≫ matOfMap e₂ ≫ matOfMap (e₁ + e₂) = matOfMap e₂
        rw [matOfMap_comp, matOfMap_comp, h2', he₂]⟩
      inl_fst := Karoubi.hom_ext _ _ (by
        show matOfMap e₁ ≫ matOfMap e₁ = matOfMap e₁
        rw [matOfMap_comp, he₁])
      inl_snd := Karoubi.hom_ext _ _ (by
        show matOfMap e₁ ≫ matOfMap e₂ = 0
        rw [matOfMap_comp, h₁₂]
        rfl)
      inr_fst := Karoubi.hom_ext _ _ (by
        show matOfMap e₂ ≫ matOfMap e₁ = 0
        rw [matOfMap_comp, h₂₁]
        rfl)
      inr_snd := Karoubi.hom_ext _ _ (by
        show matOfMap e₂ ≫ matOfMap e₂ = matOfMap e₂
        rw [matOfMap_comp, he₂]) }
  have hc : c.IsBilimit := isBinaryBilimitOfTotal c (Karoubi.hom_ext _ _ (by
    show matOfMap e₁ ≫ matOfMap e₁ + matOfMap e₂ ≫ matOfMap e₂ = matOfMap (e₁ + e₂)
    rw [matOfMap_comp, matOfMap_comp, he₁, he₂, matOfMap_add]))
  exact biprod.uniqueUpToIso _ _ hc

end Bicategory

namespace Bicategory.SplitGrothendieck

open Bicategory

/-- If 2-endomorphisms `t`, `x`, `y` of a 1-morphism `f` satisfy the nil Hecke relations
`x ≫ t = t ≫ y + 𝟙`, `y ≫ t = t ≫ x - 𝟙` and `t ≫ t = 0`, then `f` is the sum of two copies of
the image of the idempotent `t ≫ x`: `[f] = 2 [f, t ≫ x]`. -/
theorem classOf_eq_two_nsmul_of_nilHecke {B : Type*} [Bicategory B]
    [∀ a b : B, Preadditive (a ⟶ b)] [LocallyPreadditive B] {a b : B} (f : a ⟶ b)
    (t x y : f ⟶ f) (h1 : x ≫ t = t ≫ y + 𝟙 f) (h2 : y ≫ t = t ≫ x - 𝟙 f) (h3 : t ≫ t = 0) :
    classOf f = 2 • classOfIdem f (t ≫ x) (nilHecke_idem t x y h1 h3) := by
  have he := nilHecke_idem t x y h1 h3
  obtain ⟨hb1, hb2⟩ := nilHecke_factor t x y h1 h2 h3
  have he' : (𝟙 f - t ≫ x) ≫ (𝟙 f - t ≫ x) = 𝟙 f - t ≫ x := by
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub, Category.id_comp,
      Category.id_comp, Category.comp_id, he]
    abel
  have h12 : (t ≫ x) ≫ (𝟙 f - t ≫ x) = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id, he, sub_self]
  have h21 : (𝟙 f - t ≫ x) ≫ t ≫ x = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, he, sub_self]
  have hsum : t ≫ x + (𝟙 f - t ≫ x) = 𝟙 f := by abel
  have s1 : classOf f = classOfIdem f (t ≫ x) he + classOfIdem f (𝟙 f - t ≫ x) he' := by
    rw [← classOfIdem_add f (t ≫ x) (𝟙 f - t ≫ x) he he' h12 h21]
    exact classOfIdem_congr f hsum.symm (Category.id_comp _) _
  have s2 : classOfIdem f (𝟙 f - t ≫ x) he' = classOfIdem f (t ≫ x) he :=
    classOfIdem_eq_of_factor he' he (-(y ≫ t ≫ x)) t hb2 hb1
  rw [s1, s2, two_nsmul]

/-- A class `[f{t}, e]` does not change when the shift and the idempotent are replaced by equal
ones. -/
theorem classOfShiftedIdem_congr {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    [Grading B] {a b : B} (f : a ⟶ b) {t t' : ℤ} (ht : t = t')
    {e e' : f ⟶ f} (hee : e = e') (he : e ≫ e = e) (hdeg : e ∈ Grading.deg f f 0)
    (he' : e' ≫ e' = e') (hdeg' : e' ∈ Grading.deg f f 0) :
    classOfShiftedIdem f t e he hdeg = classOfShiftedIdem f t' e' he' hdeg' := by
  subst ht hee
  rfl

/-- The class `[f{t}, e₁ + e₂]` of a sum of two orthogonal idempotents of degree zero is the sum
of the classes `[f{t}, e₁]` and `[f{t}, e₂]`. -/
theorem classOfShiftedIdem_add {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    [Grading B] {a b : B} (f : a ⟶ b) (t : ℤ) (e₁ e₂ : f ⟶ f)
    (he₁ : e₁ ≫ e₁ = e₁) (hdeg₁ : e₁ ∈ Grading.deg f f 0) (he₂ : e₂ ≫ e₂ = e₂)
    (hdeg₂ : e₂ ∈ Grading.deg f f 0) (h₁₂ : e₁ ≫ e₂ = 0) (h₂₁ : e₂ ≫ e₁ = 0)
    (he : (e₁ + e₂) ≫ (e₁ + e₂) = e₁ + e₂) (hdeg : e₁ + e₂ ∈ Grading.deg f f 0) :
    classOfShiftedIdem f t (e₁ + e₂) he hdeg =
      classOfShiftedIdem f t e₁ he₁ hdeg₁ + classOfShiftedIdem f t e₂ he₂ hdeg₂ :=
  classOfIdem_add (B := Shifted B) (Shifted.Hom.mk f t : Shifted.Hom (Shifted.mk a) (Shifted.mk b))
    ⟨e₁, Grading.mem_of_eq (sub_self t).symm hdeg₁⟩ ⟨e₂, Grading.mem_of_eq (sub_self t).symm hdeg₂⟩
    (Subtype.ext he₁) (Subtype.ext he₂) (Subtype.ext h₁₂) (Subtype.ext h₂₁)

/-- If 2-endomorphisms `t` of degree `-2 d` and `x`, `y` of degree `2 d` of a 1-morphism `f`
satisfy the nil Hecke relations `x ≫ t = t ≫ y + 𝟙`, `y ≫ t = t ≫ x - 𝟙` and `t ≫ t = 0`, then
`f` is the sum of the shifts by `d` and by `-d` of the image of the idempotent `t ≫ x` shifted
by `-d`: `[f] = (T ^ d + T ^ (-d)) [f{-d}, t ≫ x]`. -/
theorem classOf_eq_smul_of_nilHecke {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    [Grading B] {a b : B} (f : a ⟶ b) (d : ℤ) (t x y : f ⟶ f)
    (ht : t ∈ Grading.deg f f (-(2 * d))) (hx : x ∈ Grading.deg f f (2 * d))
    (hy : y ∈ Grading.deg f f (2 * d))
    (h1 : x ≫ t = t ≫ y + 𝟙 f) (h2 : y ≫ t = t ≫ x - 𝟙 f) (h3 : t ≫ t = 0) :
    classOf (Shifted.Hom.mk f 0 : Shifted.Hom (Shifted.mk a) (Shifted.mk b)) =
      (LaurentPolynomial.T d + LaurentPolynomial.T (-d) : LaurentPolynomial ℤ) •
        classOfShiftedIdem f (-d) (t ≫ x) (nilHecke_idem t x y h1 h3)
          (Grading.mem_of_eq (neg_add_cancel (2 * d)) (Grading.comp_mem ht hx)) := by
  have he := nilHecke_idem t x y h1 h3
  have hdeg : t ≫ x ∈ Grading.deg f f 0 :=
    Grading.mem_of_eq (neg_add_cancel (2 * d)) (Grading.comp_mem ht hx)
  obtain ⟨hb1, hb2⟩ := nilHecke_factor t x y h1 h2 h3
  have he' : (𝟙 f - t ≫ x) ≫ (𝟙 f - t ≫ x) = 𝟙 f - t ≫ x := by
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub, Category.id_comp,
      Category.id_comp, Category.comp_id, he]
    abel
  have hdeg' : 𝟙 f - t ≫ x ∈ Grading.deg f f 0 := sub_mem (Grading.id_mem f) hdeg
  have h12 : (t ≫ x) ≫ (𝟙 f - t ≫ x) = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id, he, sub_self]
  have h21 : (𝟙 f - t ≫ x) ≫ t ≫ x = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, he, sub_self]
  have hsum : t ≫ x + (𝟙 f - t ≫ x) = 𝟙 f := by abel
  have hbdeg : -(y ≫ t ≫ x) ∈ Grading.deg f f (2 * d) :=
    neg_mem (Grading.mem_of_eq (by ring) (Grading.comp_mem hy (Grading.comp_mem ht hx)))
  -- `[f] = [f, t ≫ x] + [f, 𝟙 - t ≫ x]`
  have s1 : classOf (Shifted.Hom.mk f 0 : Shifted.Hom (Shifted.mk a) (Shifted.mk b)) =
      classOfShiftedIdem f 0 (t ≫ x) he hdeg + classOfShiftedIdem f 0 (𝟙 f - t ≫ x) he' hdeg' := by
    rw [← classOfShiftedIdem_add f 0 (t ≫ x) (𝟙 f - t ≫ x) he hdeg he' hdeg' h12 h21
      (by rw [hsum, Category.id_comp]) (by rw [hsum]; exact Grading.id_mem f)]
    exact classOfShiftedIdem_congr f rfl hsum.symm (Category.id_comp _) (Grading.id_mem f) _ _
  -- the crossing `t`, of degree `-2 d`, identifies `[f{-2 d}, t ≫ x]` with `[f, 𝟙 - t ≫ x]`
  have s2 : classOfShiftedIdem f (-d + -d) (t ≫ x) he hdeg =
      classOfShiftedIdem f 0 (𝟙 f - t ≫ x) he' hdeg' :=
    classOfIdem_eq_of_factor _ _
      (⟨t, Grading.mem_of_eq (by ring) ht⟩ :
        (Shifted.Hom.mk f (-d + -d) : Shifted.Hom (Shifted.mk a) (Shifted.mk b)) ⟶
          Shifted.Hom.mk f 0)
      (⟨-(y ≫ t ≫ x), Grading.mem_of_eq (by ring) hbdeg⟩ :
        (Shifted.Hom.mk f 0 : Shifted.Hom (Shifted.mk a) (Shifted.mk b)) ⟶
          Shifted.Hom.mk f (-d + -d))
      (Subtype.ext hb1) (Subtype.ext hb2)
  rw [add_smul, T_smul_classOfShiftedIdem, T_smul_classOfShiftedIdem, s1, s2]
  congr 1
  exact classOfShiftedIdem_congr f (by ring) rfl _ _ _ _

open Idempotents in
/-- Equal shifts and equal idempotents of degree zero on a 1-morphism give isomorphic objects of
the completed category of shifted 1-morphisms. -/
theorem nonempty_karOfIdem_iso_of_eq {B : Type*} [Bicategory B]
    [∀ a b : B, Preadditive (a ⟶ b)] [Grading B] {a b : B} {f : a ⟶ b} {s s' : ℤ} (hs : s = s')
    {e e' : f ⟶ f} (hee : e = e') (he : e ≫ e = e) (hdeg : e ∈ Grading.deg f f 0)
    (he' : e' ≫ e' = e') (hdeg' : e' ∈ Grading.deg f f 0) :
    Nonempty (karOfIdem (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b)
        (Shifted.Hom.mk f s) ⟨e, Grading.mem_of_eq (sub_self s).symm hdeg⟩ (Subtype.ext he) ≅
      karOfIdem (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b)
        (Shifted.Hom.mk f s') ⟨e', Grading.mem_of_eq (sub_self s').symm hdeg'⟩
        (Subtype.ext he')) := by
  subst hs hee
  exact ⟨Iso.refl _⟩

open Idempotents Limits in
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts in
/-- If 2-endomorphisms `t` of degree `-2 d` and `x`, `y` of degree `2 d` of a 1-morphism `f` of
a graded bicategory satisfy the nil Hecke relations `x ≫ t = t ≫ y + 𝟙`, `y ≫ t = t ≫ x - 𝟙`
and `t ≫ t = 0`, then, in the category of shifted 1-morphisms completed by formal finite direct
sums and images of idempotents, `f` is the direct sum of the image of the idempotent `t ≫ x`
and of the shift of that image by `-2 d`. -/
theorem nonempty_iso_biprod_of_nilHecke {B : Type*} [Bicategory B]
    [∀ a b : B, Preadditive (a ⟶ b)] [Grading B] {a b : B} (f : a ⟶ b) (d : ℤ) (t x y : f ⟶ f)
    (ht : t ∈ Grading.deg f f (-(2 * d))) (hx : x ∈ Grading.deg f f (2 * d))
    (hy : y ∈ Grading.deg f f (2 * d))
    (h1 : x ≫ t = t ≫ y + 𝟙 f) (h2 : y ≫ t = t ≫ x - 𝟙 f) (h3 : t ≫ t = 0) :
    Nonempty (karOfIdem (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b)
        (Shifted.Hom.mk f 0) (𝟙 _) (Category.id_comp _) ≅
      karOfIdem (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b) (Shifted.Hom.mk f 0)
          ⟨t ≫ x, Grading.mem_of_eq (by ring) (Grading.comp_mem ht hx)⟩
          (Subtype.ext (nilHecke_idem t x y h1 h3)) ⊞
        karOfIdem (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b)
          (Shifted.Hom.mk f (-(2 * d)))
          ⟨t ≫ x, Grading.mem_of_eq (by ring) (Grading.comp_mem ht hx)⟩
          (Subtype.ext (nilHecke_idem t x y h1 h3))) := by
  have he := nilHecke_idem t x y h1 h3
  have hdeg : t ≫ x ∈ Grading.deg f f 0 :=
    Grading.mem_of_eq (neg_add_cancel (2 * d)) (Grading.comp_mem ht hx)
  obtain ⟨hb1, hb2⟩ := nilHecke_factor t x y h1 h2 h3
  have he' : (𝟙 f - t ≫ x) ≫ (𝟙 f - t ≫ x) = 𝟙 f - t ≫ x := by
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub, Category.id_comp,
      Category.id_comp, Category.comp_id, he]
    abel
  have hdeg' : 𝟙 f - t ≫ x ∈ Grading.deg f f 0 := sub_mem (Grading.id_mem f) hdeg
  have h12 : (t ≫ x) ≫ (𝟙 f - t ≫ x) = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id, he, sub_self]
  have h21 : (𝟙 f - t ≫ x) ≫ t ≫ x = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, he, sub_self]
  have hsum : t ≫ x + (𝟙 f - t ≫ x) = 𝟙 f := by abel
  have hbdeg : -(y ≫ t ≫ x) ∈ Grading.deg f f (2 * d) :=
    neg_mem (Grading.mem_of_eq (by ring) (Grading.comp_mem hy (Grading.comp_mem ht hx)))
  let F : (Shifted.mk a : Shifted B) ⟶ Shifted.mk b := Shifted.Hom.mk f 0
  let F' : (Shifted.mk a : Shifted B) ⟶ Shifted.mk b := Shifted.Hom.mk f (-(2 * d))
  let E : F ⟶ F := ⟨t ≫ x, Grading.mem_of_eq (by ring) (Grading.comp_mem ht hx)⟩
  let E' : F ⟶ F := ⟨𝟙 f - t ≫ x, Grading.mem_of_eq (sub_self (0 : ℤ)).symm hdeg'⟩
  let E'' : F' ⟶ F' := ⟨t ≫ x, Grading.mem_of_eq (by ring) (Grading.comp_mem ht hx)⟩
  have i₁ : karOfIdem F (𝟙 F) (Category.id_comp _) ≅
      karOfIdem F E (Subtype.ext he) ⊞ karOfIdem F E' (Subtype.ext he') :=
    karOfIdemAddIso F (Category.id_comp _) (Subtype.ext he) (Subtype.ext he')
      (Subtype.ext h12) (Subtype.ext h21) (Subtype.ext hsum)
  have i₂ : karOfIdem F E' (Subtype.ext he') ≅ karOfIdem F' E'' (Subtype.ext he) :=
    karOfIdemIso (Subtype.ext he') (Subtype.ext he)
      (⟨-(y ≫ t ≫ x), Grading.mem_of_eq (by ring) hbdeg⟩ : F ⟶ F')
      (⟨t, Grading.mem_of_eq (by ring) ht⟩ : F' ⟶ F) (Subtype.ext hb2) (Subtype.ext hb1)
  exact ⟨i₁ ≪≫ biprod.mapIso (Iso.refl _) i₂⟩

end Bicategory.SplitGrothendieck

end CategoryTheory
