import Canon.CategoryTheory.Bicategory.Linear.LocallySemisimple.Sanity
import Canon.CategoryTheory.Bicategory.Linear.PresemisimpleTwoCategory
import Canon.CategoryTheory.Bicategory.Linear.SimpleObject.Sanity
import Canon.Lemmas.Bicategory.Presemisimple.DirectSum
import Canon.Lemmas.Bicategory.Presemisimple.PointedLineHom
import Canon.Lemmas.Bicategory.Presemisimple.ThinZero
import Canon.Lemmas.Bicategory.Presemisimple.Unfold
import Canon.Lemmas.Bicategory.Presemisimple.VecCopiesLinear
import Canon.Lemmas.Bicategory.Presemisimple.VectPairDeloop
import Canon.Lemmas.CategoryTheory.Bicategory.DeloopVect

/-!
# Tests for presemisimple 2-categories

`CategoryTheory.Bicategory.Presemisimple k B` says that the linear 2-category `B` is locally
semisimple, that each of its 1-morphisms has a right adjoint and a left adjoint, that each of its
objects is equivalent to a direct sum of finitely many simple objects, and that the category of
1-endomorphisms of each simple object is an infusion category.

* The helpers: having adjoints is having a right adjoint and a left adjoint in Mathlib's sense;
  identities have adjoints; a direct sum of the empty family is a zero object, a direct sum of
  one object is an object equivalent to it, a direct sum of two objects is one in the sense of
  `CategoryTheory.Bicategory.BinaryDirectSum`, and direct sums are invariant under equivalence;
  when the category of 1-endomorphisms of an object is infusion, each of them is a left adjoint
  and a right adjoint, and the object is not a zero object.
* Each clause can be read off a presemisimple 2-category; an object that is not a zero object
  receives a nonzero 1-morphism from a simple object; and the notion is unfolded as a
  locally semisimple bicategory with adjoints in which each object is itself a direct sum of
  simple objects and each simple object has a simple identity.
* The 2-category of finite-dimensional vector spaces over a field, with one object, is
  presemisimple; its object is a direct sum of itself alone, and neither of the empty family nor of two
  copies of itself.  So
  are its copies glued along an equivalence relation.
* The linear 2-category with one object, one 1-morphism and one 2-morphism is presemisimple: its
  object is the direct sum of no simple object, and the category of its 1-endomorphisms is not
  infusion.
* The pointed line model on the two-element chain is not presemisimple: it is not locally
  semisimple; the categories of 1-endomorphisms have duals and simple units without being
  infusion.  The 2-category with one object whose 1-morphisms are the pairs of vector spaces,
  composed part by part, is not presemisimple either: its object is simple and the identity
  1-morphism of that object, a line in each part, is not.
-/

namespace CategoryTheory.Bicategory

open Limits

universe w w' v u

section Helpers

variable {B : Type u} [Bicategory.{w', v} B]

/-! ### Adjoints -/

/-- A 1-morphism has adjoints exactly when it is a left adjoint and a right adjoint in Mathlib's
sense: it has a right adjoint and it has a left adjoint. -/
theorem hasAdjoints_iff_isLeftAdjoint_and_isRightAdjoint {a b : B} (f : a ⟶ b) :
    HasAdjoints f ↔ IsLeftAdjoint f ∧ IsRightAdjoint f :=
  ⟨fun ⟨⟨_, ⟨h⟩⟩, ⟨_, ⟨h'⟩⟩⟩ => ⟨.mk h, .mk h'⟩, fun ⟨_, _⟩ =>
    ⟨⟨_, ⟨Bicategory.Adjunction.ofIsLeftAdjoint f⟩⟩,
      ⟨_, ⟨Bicategory.Adjunction.ofIsRightAdjoint f⟩⟩⟩⟩

/-- The identity 1-morphism of an object has adjoints: it is adjoint to itself on both sides. -/
theorem hasAdjoints_id (a : B) : HasAdjoints (𝟙 a) :=
  ⟨⟨𝟙 a, ⟨Bicategory.Adjunction.id a⟩⟩, ⟨𝟙 a, ⟨Bicategory.Adjunction.id a⟩⟩⟩

variable (k : Type w) [Field k] [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
  [LocallyLinear k B]

/-! ### Direct sums -/

include k in
/-- In a linear 2-category, an object is a direct sum of the empty family of objects exactly
when it is a zero object. -/
theorem isDirectSum_empty_iff_isZeroObject (Y : Fin 0 → B) (X : B) :
    IsDirectSum Y X ↔ IsZeroObject X := by
  rw [isZeroObject_iff_isZero_id k]
  constructor
  · rintro ⟨ι, ρ, -, -, c, ⟨hc⟩, ⟨e⟩⟩
    exact (isZero_pt_of_isBilimit_of_isEmpty hc).of_iso e.symm
  · intro h
    let c : Bicone fun i : Fin 0 => (i.elim0 : X ⟶ Y i) ≫ (i.elim0 : Y i ⟶ X) :=
      { pt := 𝟙 X
        π := fun i => i.elim0
        ι := fun i => i.elim0
        ι_π := fun i => i.elim0 }
    exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, c,
      ⟨isBilimitOfTotal c (h.eq_of_src _ _)⟩, ⟨Iso.refl _⟩⟩

/-- An object is a direct sum of a family of one object exactly when it is equivalent to that
object. -/
theorem isDirectSum_one_iff_equivalent (Y : Fin 1 → B) (X : B) :
    IsDirectSum Y X ↔ Equivalent B (Y 0) X := by
  constructor
  · rintro ⟨ι, ρ, h1, -, c, ⟨hc⟩, ⟨e⟩⟩
    obtain ⟨e'⟩ := nonempty_iso_pt_of_isBilimit_of_unique hc
    exact ⟨ι 0, ρ 0, ⟨(h1 0).some.symm⟩, ⟨e'.symm ≪≫ e⟩⟩
  · rintro ⟨f, g, ⟨η⟩, ⟨ε⟩⟩
    have key : ∀ i : Fin 1, i = 0 := fun i => Subsingleton.elim i 0
    let ι : ∀ i, Y i ⟶ X := fun i => eqToHom (congrArg Y (key i)) ≫ f
    let ρ : ∀ i, X ⟶ Y i := fun i => g ≫ eqToHom (congrArg Y (key i)).symm
    have hι : ι 0 = 𝟙 _ ≫ f := rfl
    have hρ : ρ 0 = g ≫ 𝟙 _ := rfl
    let c : Bicone fun i => ρ i ≫ ι i :=
      { pt := ρ 0 ≫ ι 0
        π := fun i => eqToHom (by rw [key i])
        ι := fun i => eqToHom (by rw [key i])
        ι_π := fun i j => by
          obtain rfl := key i
          obtain rfl := key j
          simp }
    refine ⟨ι, ρ, fun i => ?_, fun i j hij => absurd ((key i).trans (key j).symm) hij, c,
      ⟨isBilimitOfTotal c (by simp [c])⟩, ⟨?_⟩⟩
    · obtain rfl := key i
      rw [hι, hρ]
      exact ⟨whiskerLeftIso _ (ρ_ g) ≪≫ whiskerRightIso (λ_ f) g ≪≫ η.symm⟩
    · change ρ 0 ≫ ι 0 ≅ 𝟙 X
      rw [hι, hρ]
      exact whiskerLeftIso _ (λ_ f) ≪≫ whiskerRightIso (ρ_ g) f ≪≫ ε

/-- An object is a direct sum of a family of two objects exactly when it is the object of a
direct sum of the two objects in the sense of `BinaryDirectSum`, which is given by two
inclusions and two projections. -/
theorem isDirectSum_two_iff_exists_binaryDirectSum (Y : Fin 2 → B) (X : B) :
    IsDirectSum Y X ↔ ∃ D : BinaryDirectSum (Y 0) (Y 1), D.pt = X := by
  constructor
  · rintro ⟨ι, ρ, h1, h0, c, ⟨hc⟩, ⟨e⟩⟩
    have total := IsBilimit.total hc
    rw [Fin.sum_univ_two] at total
    exact ⟨
      { pt := X
        ι₁ := ι 0
        ι₂ := ι 1
        π₁ := ρ 0
        π₂ := ρ 1
        ιπ₁ := (h1 0).some
        ιπ₂ := (h1 1).some
        isZero_ι₁_π₂ := h0 0 1 (by decide)
        isZero_ι₂_π₁ := h0 1 0 (by decide)
        bicone :=
          { pt := c.pt
            fst := c.π 0
            snd := c.π 1
            inl := c.ι 0
            inr := c.ι 1
            inl_fst := bicone_ι_π_self c 0
            inl_snd := bicone_ι_π_ne c (by decide)
            inr_fst := bicone_ι_π_ne c (by decide)
            inr_snd := bicone_ι_π_self c 1 }
        isBilimit := isBinaryBilimitOfTotal _ total
        biconeIso := e }, rfl⟩
  · rintro ⟨D, rfl⟩
    let c : Bicone fun i : Fin 2 =>
        (match i with | 0 => D.π₁ | 1 => D.π₂ : D.pt ⟶ Y i) ≫
          (match i with | 0 => D.ι₁ | 1 => D.ι₂ : Y i ⟶ D.pt) :=
      { pt := D.bicone.pt
        π := fun i => match i with | 0 => D.bicone.fst | 1 => D.bicone.snd
        ι := fun i => match i with | 0 => D.bicone.inl | 1 => D.bicone.inr
        ι_π := fun i j => match i, j with
          | 0, 0 => by simp
          | 0, 1 => by simp
          | 1, 0 => by simp
          | 1, 1 => by simp }
    refine ⟨fun i => match i with | 0 => D.ι₁ | 1 => D.ι₂,
      fun i => match i with | 0 => D.π₁ | 1 => D.π₂,
      fun i => match i with | 0 => ⟨D.ιπ₁⟩ | 1 => ⟨D.ιπ₂⟩,
      fun i j hij => match i, j with
        | 0, 0 => absurd rfl hij
        | 0, 1 => D.isZero_ι₁_π₂
        | 1, 0 => D.isZero_ι₂_π₁
        | 1, 1 => absurd rfl hij,
      c, ⟨isBilimitOfTotal c ?_⟩, ⟨D.biconeIso⟩⟩
    rw [Fin.sum_univ_two]
    exact IsBilimit.binary_total D.isBilimit

include k in
/-- Direct sums are invariant under equivalence: an object equivalent to a direct sum of a
family of objects is itself a direct sum of the family. -/
theorem isDirectSum_of_equivalent {n : ℕ} {Y : Fin n → B} {S X : B} (h : IsDirectSum Y S)
    (hX : Equivalent B X S) : IsDirectSum Y X := by
  obtain ⟨ι, ρ, h1, h0, c, ⟨hc⟩, ⟨ec⟩⟩ := h
  obtain ⟨e, g, ⟨η⟩, ⟨ε⟩⟩ := hX
  obtain ⟨t, ⟨ht⟩, hpt⟩ := exists_bicone_comp_comp k e g hc
  obtain ⟨t', ht', hpt'⟩ := exists_bicone_of_iso
    (fun i => whiskerLeftIso e (α_ (ρ i) (ι i) g) ≪≫ (α_ e (ρ i) (ι i ≫ g)).symm) ht
  have key : ∀ i j, (ι i ≫ g) ≫ e ≫ ρ j ≅ ι i ≫ ρ j := fun i j =>
    α_ (ι i) g (e ≫ ρ j) ≪≫
      whiskerLeftIso (ι i) ((α_ g e (ρ j)).symm ≪≫ whiskerRightIso ε (ρ j) ≪≫ λ_ (ρ j))
  refine ⟨fun i => ι i ≫ g, fun i => e ≫ ρ i, fun i => ⟨key i i ≪≫ (h1 i).some⟩,
    fun i j hij => (h0 i j hij).of_iso (key i j), t', ht', ?_⟩
  rw [hpt', hpt]
  exact ⟨whiskerLeftIso e (whiskerRightIso ec g ≪≫ λ_ g) ≪≫ η.symm⟩

/-! ### Infusion categories of 1-endomorphisms -/

/-- If the category of 1-endomorphisms of an object is infusion, then each 1-endomorphism of the
object is a left adjoint and a right adjoint. -/
theorem IsInfusionEnd.isLeftAdjoint_and_isRightAdjoint {A : B} (h : IsInfusionEnd A)
    (f : A ⟶ A) : IsLeftAdjoint f ∧ IsRightAdjoint f :=
  (hasAdjoints_iff_isLeftAdjoint_and_isRightAdjoint f).1 (h.2.1 f)

include k in
/-- The category of 1-endomorphisms of a zero object is not infusion: its unit, the identity
1-morphism, is a zero object and so is not simple. -/
theorem not_isInfusionEnd_of_isZeroObject {A : B} (h : IsZeroObject A) : ¬IsInfusionEnd A :=
  fun hA =>
    have := hA.2.2
    Simple.not_isZero (𝟙 A) ((isZeroObject_iff_isZero_id k A).1 h)

end Helpers

section General

variable {k : Type w} [Field k] {B : Type u} [Bicategory.{w', v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]

/-! ### The clauses of the definition -/

/-- A presemisimple 2-category is locally semisimple. -/
theorem Presemisimple.locallySemisimple (h : Presemisimple k B) : LocallySemisimple k B :=
  h.1

/-- In a presemisimple 2-category every 1-morphism is a left adjoint and a right adjoint. -/
theorem Presemisimple.isLeftAdjoint_and_isRightAdjoint (h : Presemisimple k B) {a b : B}
    (f : a ⟶ b) : IsLeftAdjoint f ∧ IsRightAdjoint f :=
  (hasAdjoints_iff_isLeftAdjoint_and_isRightAdjoint f).1 (h.2.1 f)

variable [LocallyPointed B]

/-- In a presemisimple 2-category the identity 1-morphism of a simple object is simple. -/
theorem Presemisimple.simple_id (h : Presemisimple k B) {A : B} (hA : IsSimpleObject k A) :
    Simple (𝟙 A) :=
  (h.2.2.2 A hA).2.2

/-- In a presemisimple 2-category every object is a direct sum of a finite family of simple
objects. -/
theorem Presemisimple.exists_isDirectSum (h : Presemisimple k B) (X : B) :
    ∃ (n : ℕ) (Y : Fin n → B), (∀ i, IsSimpleObject k (Y i)) ∧ IsDirectSum Y X := by
  obtain ⟨n, Y, S, hY, hS, hXS⟩ := h.2.2.1 X
  exact ⟨n, Y, hY, isDirectSum_of_equivalent k hS hXS⟩

/-- In a presemisimple 2-category every object that is not a zero object receives, from a simple
object, a 1-morphism that is not a zero 1-morphism. -/
theorem Presemisimple.exists_isSimpleObject_hom_not_isZero (h : Presemisimple k B) {X : B}
    (hX : ¬IsZeroObject X) : ∃ (A : B) (f : A ⟶ X), IsSimpleObject k A ∧ ¬IsZero f := by
  obtain ⟨n, Y, hY, hYX⟩ := h.exists_isDirectSum X
  rcases n with _ | n
  · exact absurd ((isDirectSum_empty_iff_isZeroObject k Y X).1 hYX) hX
  · obtain ⟨ι, ρ, h1, -⟩ := hYX
    exact ⟨Y 0, ι 0, hY 0, fun hz => (hY 0).1 ((isZeroObject_iff_isZero_id k _).2
      ((isZero_comp_of_isZero_left k hz (ρ 0)).of_iso (h1 0).some.symm))⟩

omit [LocallyPointed B] in
/-- A linear 2-category is presemisimple exactly when it is a locally semisimple bicategory, each
of its 1-morphisms is a left and a right adjoint, each of its objects is itself a direct sum of
finitely many simple objects, and the identity of each simple object is simple: the other
clauses on the endomorphism categories of simple objects follow. -/
theorem presemisimple_iff :
    Presemisimple k B ↔ IsLocallySemisimple B ∧
      (∀ {a b : B} (f : a ⟶ b), IsLeftAdjoint f ∧ IsRightAdjoint f) ∧
      (∀ X : B, ∃ (n : ℕ) (Y : Fin n → B), (∀ i, IsSimple (Y i)) ∧ IsDirectSum Y X) ∧
      ∀ X : B, IsSimple X → Simple (𝟙 X) := by
  constructor
  · intro h
    have := h.locallySemisimple.locallyPointed
    refine ⟨h.isLocallySemisimple, fun f => h.isLeftAdjoint_and_isRightAdjoint f, fun X => ?_,
      fun X hX => h.simple_id_of_isSimple hX⟩
    obtain ⟨n, Y, hY, hYX⟩ := h.exists_isDirectSum X
    exact ⟨n, Y, fun i => (hY i).isSimple, hYX⟩
  · rintro ⟨hls, hadj, hsum, hid⟩
    exact Presemisimple.mk_of_isLocallySemisimple hls (fun f => (hadj f).1)
      (fun f => (hadj f).2) hsum fun {X} hX => hid X hX

end General

section Vect

/-! ### The 2-category of finite-dimensional vector spaces -/

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom
  DeloopVect.locallyLinear DeloopVect.locallyPointed

/-- The 2-category with one object whose 1-morphisms are the finite-dimensional vector spaces
over a field `K`, composed by the tensor product, is presemisimple: its categories of
1-morphisms are semisimple, a right and a left adjoint of a vector space is its dual, its object
is simple, and the unit of the tensor product, the line, is a simple vector space. -/
theorem presemisimple_deloopVect (K : Type u) [Field K] :
    Presemisimple K (MonoidalSingleObj (FGModuleCat.{u} K)) := by
  have hadj : ∀ {a b : MonoidalSingleObj (FGModuleCat.{u} K)} (f : a ⟶ b), HasAdjoints f :=
    fun f => (hasAdjoints_iff_isLeftAdjoint_and_isRightAdjoint f).2
      ⟨MonoidalSingleObj.isLeftAdjoint_fgModuleCat K f,
        MonoidalSingleObj.isRightAdjoint_fgModuleCat K f⟩
  exact ⟨DeloopVect.isSemisimpleCategory_hom K, hadj,
    fun X => ⟨1, fun _ => X, X, fun _ => isSimpleObject_deloopVect K,
      (isDirectSum_one_iff_equivalent _ X).2 ⟨𝟙 X, isEquivalence_id X⟩, 𝟙 X, isEquivalence_id X⟩,
    fun A _ => ⟨DeloopVect.isSemisimpleCategory_hom K A A, fun f => hadj f,
      MonoidalSingleObj.simple_unit_fgModuleCat K⟩⟩

/-- The 2-category with one object whose 1-morphisms are the finite-dimensional rational vector
spaces is presemisimple. -/
theorem presemisimple_deloopVect_rat :
    Presemisimple ℚ (MonoidalSingleObj (FGModuleCat.{0} ℚ)) :=
  presemisimple_deloopVect ℚ

/-- The object of the 2-category of finite-dimensional rational vector spaces is the direct sum
of itself alone. -/
theorem isDirectSum_one_deloopVect_rat :
    IsDirectSum (fun _ : Fin 1 => MonoidalSingleObj.star (FGModuleCat.{0} ℚ))
      (MonoidalSingleObj.star (FGModuleCat.{0} ℚ)) :=
  (isDirectSum_one_iff_equivalent _ _).2 ⟨𝟙 _, isEquivalence_id _⟩

/-- The object of the 2-category of finite-dimensional rational vector spaces is not a direct
sum of the empty family of objects: it is not a zero object. -/
theorem not_isDirectSum_empty_deloopVect_rat
    (Y : Fin 0 → MonoidalSingleObj (FGModuleCat.{0} ℚ)) :
    ¬IsDirectSum Y (MonoidalSingleObj.star (FGModuleCat.{0} ℚ)) := fun h =>
  DeloopVect.not_isZeroObject ℚ ((isDirectSum_empty_iff_isZeroObject ℚ Y _).1 h)

open MonoidalCategory in
/-- The object of the 2-category of finite-dimensional rational vector spaces is not a direct
sum of two copies of itself: each inclusion and each projection would be a line, and a tensor
product of two lines is not zero. -/
theorem not_isDirectSum_two_deloopVect_rat :
    ¬IsDirectSum (fun _ : Fin 2 => MonoidalSingleObj.star (FGModuleCat.{0} ℚ))
      (MonoidalSingleObj.star (FGModuleCat.{0} ℚ)) := by
  rintro ⟨ι, ρ, h1, h0, -⟩
  let V : Fin 2 → FGModuleCat.{0} ℚ := ι
  let W : Fin 2 → FGModuleCat.{0} ℚ := ρ
  have hd : ∀ i, Module.finrank ℚ (V i) * Module.finrank ℚ (W i) = 1 := fun i => by
    obtain ⟨e⟩ : Nonempty (V i ⊗ W i ≅ 𝟙_ (FGModuleCat.{0} ℚ)) := h1 i
    rw [← DeloopVect.finrank_tensorObj, DeloopVect.finrank_eq_of_iso e,
      DeloopVect.finrank_tensorUnit]
  have h : IsZero (V 0 ⊗ W 1) := h0 0 1 (by decide)
  have : Subsingleton (V 0 ⊗ W 1 ⟶ V 0 ⊗ W 1) := ⟨h.eq_of_src⟩
  have hz := Module.finrank_zero_of_subsingleton (R := ℚ) (M := V 0 ⊗ W 1 ⟶ V 0 ⊗ W 1)
  rw [DeloopVect.finrank_hom, DeloopVect.finrank_tensorObj,
    Nat.eq_one_of_mul_eq_one_right (hd 0), Nat.eq_one_of_mul_eq_one_left (hd 1)] at hz
  exact one_ne_zero hz

/-- The 2-category of finite-dimensional rational vector spaces is presemisimple, and the
decomposition of its object into simple objects asked for by the definition is not the empty
one: the identity 1-morphism of the object has to be the direct sum of the composites of the
projections with the inclusions, and it is not a zero 1-morphism. -/
theorem presemisimple_deloopVect_rat_and_not_isDirectSum_empty :
    Presemisimple ℚ (MonoidalSingleObj (FGModuleCat.{0} ℚ)) ∧
      ∀ Y : Fin 0 → MonoidalSingleObj (FGModuleCat.{0} ℚ),
        ¬IsDirectSum Y (MonoidalSingleObj.star (FGModuleCat.{0} ℚ)) :=
  ⟨presemisimple_deloopVect_rat, not_isDirectSum_empty_deloopVect_rat⟩

/-- The 2-category of finite-dimensional rational vector spaces is presemisimple, and its simple
object is not the direct sum of two copies of itself: a decomposition into simple objects counts
every summand, since the inclusion of a summand followed by its projection is the identity. -/
theorem presemisimple_deloopVect_rat_and_not_isDirectSum_two :
    Presemisimple ℚ (MonoidalSingleObj (FGModuleCat.{0} ℚ)) ∧
      ¬IsDirectSum (fun _ : Fin 2 => MonoidalSingleObj.star (FGModuleCat.{0} ℚ))
        (MonoidalSingleObj.star (FGModuleCat.{0} ℚ)) :=
  ⟨presemisimple_deloopVect_rat, not_isDirectSum_two_deloopVect_rat⟩

/-- The category of 1-endomorphisms of the object of the 2-category of finite-dimensional
rational vector spaces, which is the category of these vector spaces, is infusion. -/
theorem isInfusionEnd_deloopVect_rat :
    IsInfusionEnd (MonoidalSingleObj.star (FGModuleCat.{0} ℚ)) :=
  presemisimple_deloopVect_rat.2.2.2 _ (isSimpleObject_deloopVect ℚ)

end Vect

section VecCopies

/-! ### Copies of the 2-category of vector spaces -/

attribute [local instance] VecCopies.locallyLinear VecCopies.locallyPointed

/-- The copies of the 2-category of finite-dimensional vector spaces over a field, indexed by a
type and glued along an equivalence relation on it, form a presemisimple 2-category: every
object is simple. -/
theorem presemisimple_vecCopies (k : Type) [Field k] {I : Type} (r : Setoid I) :
    Presemisimple k (VecCopies k r) :=
  ⟨VecCopies.locallySemisimple k r, fun f => VecCopies.exists_adjunction f,
    fun X => ⟨1, fun _ => X, X, fun _ => VecCopies.isSimpleObject X,
      (isDirectSum_one_iff_equivalent _ X).2 ⟨𝟙 X, isEquivalence_id X⟩, 𝟙 X, isEquivalence_id X⟩,
    fun A _ => ⟨VecCopies.isSemisimpleCategory_hom A A, fun f => VecCopies.exists_adjunction f,
      VecCopies.simple_id A⟩⟩

end VecCopies

section Terminal

/-! ### The linear 2-category with one object, one 1-morphism and one 2-morphism -/

attribute [local instance] LocallyDiscrete.preadditiveHomPUnit LocallyDiscrete.linearHomPUnit
  LocallyDiscrete.locallyLinear_punit LocallyDiscrete.locallyPointed_punit

/-- The linear 2-category with one object, one 1-morphism and one 2-morphism is presemisimple:
its object is a zero object, the direct sum of the empty family, and it has no simple object. -/
theorem presemisimple_terminal : Presemisimple ℚ (LocallyDiscrete (Discrete PUnit.{1})) :=
  ⟨fun a b => LocallyDiscrete.isSemisimpleCategory_hom a b ⟨⟨eqToHom (Subsingleton.elim _ _)⟩⟩,
    fun f => LocallyDiscrete.exists_adjunction_punit f,
    fun X => ⟨0, fun i => i.elim0, X, fun i => i.elim0,
      (isDirectSum_empty_iff_isZeroObject ℚ _ X).2 (LocallyDiscrete.isZeroObject X), 𝟙 X,
      isEquivalence_id X⟩,
    fun A hA => absurd (LocallyDiscrete.isZeroObject A) hA.1⟩

/-- The category of 1-endomorphisms of the object of the linear 2-category with one object, one
1-morphism and one 2-morphism is not infusion: its unit is a zero object. -/
theorem not_isInfusionEnd_terminal (a : LocallyDiscrete (Discrete PUnit.{1})) :
    ¬IsInfusionEnd a :=
  not_isInfusionEnd_of_isZeroObject ℚ (LocallyDiscrete.isZeroObject a)

/-- The linear 2-category with one object, one 1-morphism and one 2-morphism is presemisimple
although the category of 1-endomorphisms of its object is not infusion, its unit not being
simple: the definition asks for an infusion category of 1-endomorphisms at the simple objects
only, and this 2-category has none. -/
theorem presemisimple_terminal_and_not_isInfusionEnd :
    Presemisimple ℚ (LocallyDiscrete (Discrete PUnit.{1})) ∧
      ∀ a : LocallyDiscrete (Discrete PUnit.{1}), ¬IsInfusionEnd a :=
  ⟨presemisimple_terminal, not_isInfusionEnd_terminal⟩

end Terminal

section PointedLine

/-! ### The pointed line model -/

open Canon.PointedLineModel

attribute [local instance] Canon.PointedLineModel.locallyLinear

/-- The pointed line model on the two-element chain is not presemisimple: it is not locally
semisimple. -/
theorem not_presemisimple_pointedLineModel : ¬Presemisimple ℚ (Pt ℚ Bool) := fun h =>
  not_locallySemisimple_pointedLineModel h.locallySemisimple

/-- The category of 1-endomorphisms of an object of the pointed line model is not infusion,
although each of its objects has duals and its unit is simple: it has no direct sums, so it is not
semisimple. -/
theorem not_isInfusionEnd_pointedLineModel (a : Pt ℚ Bool) : ¬IsInfusionEnd a := fun h =>
  not_isSemisimpleCategory_hom a h.1

end PointedLine

section VectPair

/-! ### Pairs of vector spaces -/

attribute [local instance] VectPair.preadditive VectPair.linear VectPair.monoidalPreadditive
  VectPair.monoidalLinear MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom
  VectPair.locallyLinear_deloop

/-- The linear 2-category with one object whose 1-morphisms are the pairs of finite-dimensional
rational vector spaces, composed part by part, is not presemisimple, although it is locally
semisimple: the category of 1-endomorphisms of its object is not infusion, as its unit, a line
in each part, is not simple. -/
theorem not_presemisimple_deloop_vectPair :
    ¬Presemisimple ℚ (MonoidalSingleObj VectPair) :=
  VectPair.not_presemisimple_deloop

end VectPair

end CategoryTheory.Bicategory
