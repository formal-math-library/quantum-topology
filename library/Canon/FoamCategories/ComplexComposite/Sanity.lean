/-
Tests for horizontal composites of bounded complexes.
-/
import Canon.FoamCategories.ComplexComposite
import Canon.Lemmas.Bicategory.Preadditive
import Canon.Lemmas.FoamCategories.Complexes.CompositeTwoTerm
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-!
# Tests for horizontal composites

* The composite of two 1-morphisms, each alone in one degree, is their composite alone in the sum
  of the degrees; in particular the composite of two identity complexes is the identity.
* The differential on a summand is the Koszul sum of the two whiskered differentials.
* The composite respects homotopy equivalences of its factors.
* In the one-object bicategory of abelian groups and their tensor product the identity complex
  is `ℤ` in degree `0`, and so is its composite with itself.
* The composite of two complexes with two terms, like those of two crossings, is a square with
  one edge negated; over the integers that of the multiplications by `2` and `3` has a last
  differential with a section, that of two multiplications by `2` has none and is not
  contractible, and the differential of the factor applied second is not lost.
* A shift moves the terms down and multiplies the differential by a sign.
-/

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe w v u

namespace FoamCat.ComplexCompositeSanity

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]

/-- The term of a shifted complex in degree `i` is the old term in degree `i + k`, and its
differential has the sign `(-1) ^ k`. -/
theorem shiftHomComplex_terms {a b : B} (K : BoundedHomComplex a b) (k i j : ℤ) :
    (shiftHomComplex K k).1.X i = K.1.X (i + k) ∧
      (shiftHomComplex K k).1.d i j = k.negOnePow • K.1.d (i + k) (j + k) :=
  ⟨rfl, rfl⟩

variable [∀ a b : B, HasFiniteBiproducts (a ⟶ b)]

/-- The identity complex is the identity 1-morphism in degree `0` and nothing elsewhere. -/
theorem identityComplex_terms (a : B) :
    Nonempty ((identityComplex a).1.X 0 ≅ 𝟙 a) ∧
      ∀ i : ℤ, i ≠ 0 → IsZero ((identityComplex a).1.X i) :=
  haveI : HasZeroObject (a ⟶ a) := hasZeroObject_of_hasFiniteBiproducts _
  ⟨⟨singleObjXSelf _ 0 _⟩, fun i h => isZero_single_obj_X _ 0 _ i h⟩

variable [LocallyPreadditive B]

/-- A composite vanishes in every degree that is no sum of degrees of non-zero terms. -/
theorem hcompComplex_isZero {a b c : B} (K : BoundedHomComplex a b) (L : BoundedHomComplex b c)
    (m : ℤ) (h : ∀ i j, i + j = m → IsZero (K.1.X i) ∨ IsZero (L.1.X j)) :
    IsZero ((hcompComplex K L).1.X m) := by
  have := precomposing_additive a b c
  have : ∀ f : a ⟶ b, ((precomposing a b c).obj f).Additive := precomposing_obj_additive a b c
  have := hasMapBifunctor_of_isBounded (precomposing a b c) K.2 L.2
  exact (IsZero.iff_id_eq_zero _).2 (mapBifunctor.hom_ext fun i j hij =>
    (isZero_obj_obj (precomposing a b c) (h i j hij)).eq_of_src _ _)

/-- In a composite of two complexes that are each alone in degree `0` the only term is in
degree `0`. -/
theorem hcompComplex_identity (a : B) (m : ℤ) (hm : m ≠ 0) :
    IsZero ((hcompComplex (identityComplex a) (identityComplex a)).1.X m) :=
  hcompComplex_isZero _ _ m fun i j h => by
    by_cases hi : i = 0
    · exact Or.inr ((identityComplex_terms a).2 j (by omega))
    · exact Or.inl ((identityComplex_terms a).2 i hi)

/-- When only `K^i` and `L^j` contribute to degree `i + j`, the term of the composite there is
their composite. -/
theorem hcompComplex_term {a b c : B} (K : BoundedHomComplex a b) (L : BoundedHomComplex b c)
    (i j : ℤ)
    (h : ∀ p q, p + q = i + j → p ≠ i → IsZero (K.1.X p) ∨ IsZero (L.1.X q)) :
    Nonempty (K.1.X i ≫ L.1.X j ≅ (hcompComplex K L).1.X (i + j)) := by
  have := precomposing_additive a b c
  have : ∀ f : a ⟶ b, ((precomposing a b c).obj f).Additive := precomposing_obj_additive a b c
  have := hasMapBifunctor_of_isBounded (precomposing a b c) K.2 L.2
  let back : (hcompComplex K L).1.X (i + j) ⟶ K.1.X i ≫ L.1.X j :=
    mapBifunctorDesc fun p q hpq => if hp : p = i then
      eqToHom (by
        have hq : p + q = i + j := hpq
        obtain rfl : q = j := by omega
        subst hp
        rfl) else 0
  refine ⟨⟨ιMapBifunctor K.1 L.1 (precomposing a b c) (ComplexShape.up ℤ) i j (i + j) rfl, back,
    ?_, ?_⟩⟩
  · exact (ι_mapBifunctorDesc _ i j rfl).trans ((dif_pos rfl).trans rfl)
  · refine mapBifunctor.hom_ext fun p q hpq => ?_
    have hq : p + q = i + j := hpq
    by_cases hp : p = i
    · obtain rfl : q = j := by omega
      subst hp
      exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        ((ι_mapBifunctorDesc _ p q hpq).trans ((dif_pos rfl).trans rfl))).trans
          (Category.id_comp _))).trans (Category.comp_id _).symm
    · exact (isZero_obj_obj (precomposing a b c) (h p q hq hp)).eq_of_src _ _

/-- Homotopy equivalent factors give homotopy equivalent composites. -/
theorem hcompComplex_homotopyEquiv {a b c : B} {K K' : BoundedHomComplex a b}
    {L L' : BoundedHomComplex b c} (e : HomotopyEquiv K.1 K'.1) (f : HomotopyEquiv L.1 L'.1) :
    Nonempty (HomotopyEquiv (hcompComplex K L).1 (hcompComplex K' L').1) := by
  have := precomposing_additive a b c
  have : ∀ g : a ⟶ b, ((precomposing a b c).obj g).Additive := precomposing_obj_additive a b c
  have := hasMapBifunctor_of_isBounded (precomposing a b c) K.2 L.2
  have := hasMapBifunctor_of_isBounded (precomposing a b c) K'.2 L'.2
  exact ⟨mapBifunctorHomotopyEquiv (precomposing a b c) (ComplexShape.up ℤ) e f⟩

/-- The differential on the composite of `K^i` and `L^j` is the differential of `K` whiskered on
the right plus `(-1) ^ i` times that of `L` whiskered on the left. -/
theorem hcompComplex_d {a b c : B} (K : BoundedHomComplex a b) (L : BoundedHomComplex b c)
    (i j : ℤ) :
    haveI := precomposing_additive a b c
    haveI : ∀ f : a ⟶ b, ((precomposing a b c).obj f).Additive := precomposing_obj_additive a b c
    haveI := hasMapBifunctor_of_isBounded (precomposing a b c) K.2 L.2
    ιMapBifunctor K.1 L.1 (precomposing a b c) (ComplexShape.up ℤ) i j (i + j) rfl ≫
        (hcompComplex K L).1.d (i + j) (i + j + 1) =
      (K.1.d i (i + 1) ▷ L.1.X j) ≫
          ιMapBifunctor K.1 L.1 (precomposing a b c) (ComplexShape.up ℤ) (i + 1) j (i + j + 1)
            (by simp; omega) +
        i.negOnePow • ((K.1.X i ◁ L.1.d j (j + 1)) ≫
          ιMapBifunctor K.1 L.1 (precomposing a b c) (ComplexShape.up ℤ) i (j + 1) (i + j + 1)
            (by simp; omega)) := by
  have := precomposing_additive a b c
  have : ∀ f : a ⟶ b, ((precomposing a b c).obj f).Additive := precomposing_obj_additive a b c
  have := hasMapBifunctor_of_isBounded (precomposing a b c) K.2 L.2
  change ιMapBifunctor K.1 L.1 (precomposing a b c) (ComplexShape.up ℤ) i j (i + j) rfl ≫
      (mapBifunctor.D₁ K.1 L.1 (precomposing a b c) (ComplexShape.up ℤ) (i + j) (i + j + 1) +
        mapBifunctor.D₂ K.1 L.1 (precomposing a b c) (ComplexShape.up ℤ) (i + j) (i + j + 1)) = _
  rw [Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
    mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl) j (i + j + 1)
      (by simp; omega),
    mapBifunctor.d₂_eq _ _ _ _ i (show (ComplexShape.up ℤ).Rel j (j + 1) from rfl) (i + j + 1)
      (by simp; omega)]
  simp
  rfl

section Model

/-- The one-object bicategory of abelian groups, composed by the tensor product. -/
abbrev AbBicat : Type := MonoidalSingleObj (ModuleCat.{0} ℤ)

attribute [local instance] singleObjHomPreadditive

instance (a b : AbBicat) : HasFiniteBiproducts (a ⟶ b) :=
  inferInstanceAs (HasFiniteBiproducts (ModuleCat.{0} ℤ))

instance : LocallyPreadditive AbBicat := locallyPreadditive_singleObj _

/-- The identity 1-morphism of the model is the group of integers, which is not zero. -/
theorem not_isZero_id : ¬ IsZero (𝟙 (MonoidalSingleObj.star (ModuleCat.{0} ℤ)) :
    MonoidalSingleObj.star (ModuleCat.{0} ℤ) ⟶ MonoidalSingleObj.star (ModuleCat.{0} ℤ)) :=
  fun h => one_ne_zero (α := ℤ)
    (congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => f.hom 1)
      ((IsZero.iff_id_eq_zero _).1 h))

/-- The identity complex of the model lives in degree `0`. -/
theorem identityComplex_model :
    ¬ IsZero ((identityComplex (MonoidalSingleObj.star (ModuleCat.{0} ℤ))).1.X 0) := fun h =>
  not_isZero_id (h.of_iso ((identityComplex_terms _).1.some).symm)

/-- The composite of two identity complexes of the model lives in degree `0`. -/
theorem hcompComplex_model :
    ¬ IsZero ((hcompComplex (identityComplex (MonoidalSingleObj.star (ModuleCat.{0} ℤ)))
      (identityComplex (MonoidalSingleObj.star (ModuleCat.{0} ℤ)))).1.X (0 + 0)) := by
  obtain ⟨e₀⟩ := (identityComplex_terms (MonoidalSingleObj.star (ModuleCat.{0} ℤ))).1
  obtain ⟨e⟩ := hcompComplex_term (identityComplex (MonoidalSingleObj.star (ModuleCat.{0} ℤ)))
    (identityComplex _) 0 0 fun p _ _ hp => Or.inl ((identityComplex_terms _).2 p hp)
  intro h
  exact not_isZero_id ((h.of_iso e).of_iso
    ((λ_ _).symm ≪≫ whiskerRightIso e₀.symm _ ≪≫ whiskerLeftIso _ e₀.symm))

/-- The identity complex of the model shifted by `[1]` lives in degree `-1`. -/
theorem shiftHomComplex_model :
    ¬ IsZero ((shiftHomComplex (identityComplex (MonoidalSingleObj.star (ModuleCat.{0} ℤ))) 1).1.X
      (-1)) :=
  identityComplex_model

/-- The composite of `X ⟶ Y` and `Z ⟶ W`, both in the degrees `0` and `1`, is the square of two
crossings: the corners in the degrees `0` and `2`, the sum of the two other composites in degree
`1`, one edge negated, and nothing else. -/
theorem hcompComplex_twoTerm_square {X Y Z W : MonoidalSingleObj.star (ModuleCat.{0} ℤ) ⟶
    MonoidalSingleObj.star (ModuleCat.{0} ℤ)} (f : X ⟶ Y) (g : Z ⟶ W) :
    (∀ n : ℤ, n ≠ 0 → n ≠ 1 → n ≠ 2 →
      IsZero ((hcompComplex (twoTermComplex f) (twoTermComplex g)).1.X n)) ∧
    ∃ (p : X ≫ Z ≅ (hcompComplex (twoTermComplex f) (twoTermComplex g)).1.X 0)
      (q : Y ≫ W ≅ (hcompComplex (twoTermComplex f) (twoTermComplex g)).1.X 2)
      (u : Y ≫ Z ⟶ (hcompComplex (twoTermComplex f) (twoTermComplex g)).1.X 1)
      (v : X ≫ W ⟶ (hcompComplex (twoTermComplex f) (twoTermComplex g)).1.X 1),
      p.hom ≫ (hcompComplex (twoTermComplex f) (twoTermComplex g)).1.d 0 1 =
          f ▷ Z ≫ u + X ◁ g ≫ v ∧
        u ≫ (hcompComplex (twoTermComplex f) (twoTermComplex g)).1.d 1 2 = -(Y ◁ g ≫ q.hom) ∧
        v ≫ (hcompComplex (twoTermComplex f) (twoTermComplex g)).1.d 1 2 = f ▷ W ≫ q.hom := by
  obtain ⟨h, p, q, u, v, h₁, h₂, h₃, -⟩ := exists_hcompComplex_twoTerm f g
  exact ⟨h, p, q, u, v, h₁, h₂, h₃⟩

/-- The composite of the multiplications by `2` and by `3` has a last differential with a
section. -/
theorem hcompComplex_two_three :
    let o := MonoidalSingleObj.star (ModuleCat.{0} ℤ)
    ∃ s, s ≫ (hcompComplex (twoTermComplex ((2 : ℤ) • 𝟙 (𝟙 o)))
      (twoTermComplex ((3 : ℤ) • 𝟙 (𝟙 o)))).1.d 1 2 = 𝟙 _ :=
  exists_section_hcompComplex_two_three

/-- The composite of two multiplications by `2` has none and is not contractible. -/
theorem hcompComplex_two_two :
    let o := MonoidalSingleObj.star (ModuleCat.{0} ℤ)
    (¬ ∃ s, s ≫ (hcompComplex (twoTermComplex ((2 : ℤ) • 𝟙 (𝟙 o)))
      (twoTermComplex ((2 : ℤ) • 𝟙 (𝟙 o)))).1.d 1 2 = 𝟙 _) ∧
      IsEmpty (Homotopy (𝟙 (hcompComplex (twoTermComplex ((2 : ℤ) • 𝟙 (𝟙 o)))
        (twoTermComplex ((2 : ℤ) • 𝟙 (𝟙 o)))).1) 0) :=
  ⟨not_exists_section_hcompComplex_two_two, isEmpty_homotopy_zero_hcompComplex_two_two⟩

/-- Composed after the identity complex a complex keeps a differential: the differential of the
factor applied second is not lost. -/
theorem hcompComplex_second_differential :
    ∃ L : BoundedHomComplex (MonoidalSingleObj.star (ModuleCat.{0} ℤ))
        (MonoidalSingleObj.star (ModuleCat.{0} ℤ)),
      (hcompComplex (identityComplex (MonoidalSingleObj.star (ModuleCat.{0} ℤ))) L).1.d 0 1 ≠
        0 := by
  let o := MonoidalSingleObj.star (ModuleCat.{0} ℤ)
  refine ⟨twoTermComplex ((2 : ℤ) • 𝟙 (𝟙 o)), fun hd => ?_⟩
  have hz : ∀ s t : ℤ, s + t = 1 → s ≠ 0 → IsZero ((identityComplex o).1.X s) ∨
      IsZero ((twoTermComplex ((2 : ℤ) • 𝟙 (𝟙 o))).1.X t) :=
    fun s _ _ hs => Or.inl ((identityComplex_terms o).2 s hs)
  have := isIso_hcompComplexι (K := identityComplex o)
    (L := twoTermComplex ((2 : ℤ) • 𝟙 (𝟙 o))) (i := 0) (j := 1) (n := 1) rfl hz
  have e := hcompComplexι_d (K := identityComplex o) (L := twoTermComplex ((2 : ℤ) • 𝟙 (𝟙 o)))
    0 0 0 1 1 1 rfl rfl rfl rfl
  have hK : (identityComplex o).1.d 0 1 = 0 :=
    ((identityComplex_terms o).2 1 one_ne_zero).eq_of_tgt _ _
  rw [hd, comp_zero, Int.negOnePow_zero, one_smul, hK] at e
  have hr : ∀ r : o ⟶ o, (0 : (identityComplex o).1.X 0 ⟶ (identityComplex o).1.X 1) ▷ r = 0 :=
    fun r => by
      have := precomposing_additive o o o
      exact congrArg (fun s : (precomposing o o o).obj ((identityComplex o).1.X 0) ⟶ _ => s.app r)
        ((precomposing o o o).map_zero _ _)
  rw [hr, zero_comp, zero_add, eq_comm, ← cancel_mono (inv (hcompComplexι _ _ 0 1 1 rfl))] at e
  simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id, zero_comp] at e
  obtain ⟨w⟩ := (identityComplex_terms o).1
  have e' : (twoTermComplex ((2 : ℤ) • 𝟙 (𝟙 o))).1.d 0 1 = 0 := by
    have := congrArg (fun x => (λ_ _).inv ≫ w.inv ▷ _ ≫ x ≫ w.hom ▷ _ ≫ (λ_ _).hom) e
    simp [← whisker_exchange_assoc] at this
    exact this
  have e'' := congrArg (fun x => (doubleXIso₀ ((2 : ℤ) • 𝟙 (𝟙 o)) (zero_add 1)).inv ≫ x ≫
    (doubleXIso₁ ((2 : ℤ) • 𝟙 (𝟙 o)) (zero_add 1) zero_ne_one).hom) e'
  simp [twoTermComplex, double_d] at e''
  have h₂ := congrArg (fun g : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => g.hom (1 : ℤ)) e''
  change (2 : ℤ) • (1 : ℤ) = (0 : ℤ) at h₂
  norm_num at h₂

end Model

end FoamCat.ComplexCompositeSanity

end
