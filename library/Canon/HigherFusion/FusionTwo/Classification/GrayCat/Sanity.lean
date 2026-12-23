import Canon.HigherFusion.FusionTwo.Classification.EndUnit
import Canon.HigherFusion.FusionTwo.Classification.GrayCat
import Canon.Lemmas.Bicategory.GrayInterchange
import Canon.Lemmas.HigherFusion.FusionTwo.ScalarGrayMonoid
import Canon.Lemmas.ShortProofs.FusionTwo.NonWhiskering
import Canon.Lemmas.ShortProofs.FusionTwo.ScalarFunctors
import Canon.Lemmas.ShortProofs.FusionTwo.Semilinear
import Canon.Lemmas.ShortProofs.FusionTwo.StrictFunctorLaws
import Canon.Lemmas.ShortProofs.FusionTwo.TwistedTensor
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
import Mathlib.Data.ZMod.Basic

/-!
# Tests for linear Gray categories

A monoid `M` of objects, a monoid `A` of 1-endomorphisms and a bicharacter of `A` give linear Gray
monoids of scalars.  In every linear Gray category whiskering and tensoring are linear and the interchange with
an identity is an identity; a strict functor respects trivial interchanges and both tensorings.
Collapsing the objects of a scalar model is a strict functor, and there is no strict functor from
lines with the sign interchange to lines with the trivial one.  Functors into restrictions compose
along maps of objects, so they are the strict functors that may move or merge objects.
The strict linear 2-functors are Mathlib's strict pseudofunctors that are linear on 2-morphisms.
The tensor products are strict 2-functors satisfying `L_I = id`, `L_A L_B = L_AB` and
`L_A R_B = R_B L_A`, and linear functors that fix composites of 1-morphisms but not whiskering
are no 2-functors, and neither is complex conjugation of scalars.  The strict functors
between scalar models are the monoid maps with an additive map pulling back the bicharacter.
-/

namespace HigherFusion.GrayCatSanity

open CategoryTheory Bicategory

universe w u

variable {k : Type w} [Field k]

/-! ### Linear 2-categories and 2-functors -/

/-- The spaces of 2-morphisms are finite dimensional. -/
theorem finiteDimensional_twoHom (B : LinearTwoCat.{w, u} k) {a b : B} (f g : a ⟶ b) :
    FiniteDimensional k (f ⟶ g) :=
  (B.locallyLinear.homFinite a b).finiteDimensional_hom f g

/-- A zero 2-morphism stays zero after whiskering. -/
theorem whiskerLeft_zero (B : LinearTwoCat.{w, u} k) {a b c : B} (f : a ⟶ b) (g h : b ⟶ c) :
    f ◁ (0 : g ⟶ h) = 0 := by
  simpa using LocallyLinear.whiskerLeft_smul (k := k) f (0 : k) (0 : g ⟶ h)

/-- A zero 2-morphism stays zero after whiskering on the right. -/
theorem whiskerRight_zero (B : LinearTwoCat.{w, u} k) {a b c : B} (f g : a ⟶ b) (h : b ⟶ c) :
    (0 : f ⟶ g) ▷ h = 0 := by
  simpa using LocallyLinear.smul_whiskerRight (k := k) (0 : k) (0 : f ⟶ g) h

/-- Horizontal composition multiplies scalars from the two sides, so it is twisted by a field
automorphism on neither. -/
theorem smul_hcomp_smul (B : LinearTwoCat.{w, u} k) {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (r s : k) (η : f ⟶ f') (θ : g ⟶ g') :
    (r • η) ▷ g ≫ f' ◁ (s • θ) = (r * s) • (η ▷ g ≫ f' ◁ θ) := by
  rw [LocallyLinear.smul_whiskerRight, LocallyLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, smul_smul]

/-- Horizontal composition is additive on the right. -/
theorem neg_whiskerRight (B : LinearTwoCat.{w, u} k) {a b c : B} {f g : a ⟶ b} (η : f ⟶ g)
    (h : b ⟶ c) : (-η) ▷ h = -(η ▷ h) := by
  have e := LocallyLinear.add_whiskerRight (k := k) (-η) η h
  rw [neg_add_cancel, whiskerRight_zero] at e
  exact eq_neg_of_add_eq_zero_left e.symm

/-- Non-example: no space of 2-morphisms is an infinite-dimensional space. -/
theorem isEmpty_twoHom_finsupp (B : LinearTwoCat.{w, u} k) {a b : B} (f g : a ⟶ b) :
    IsEmpty ((f ⟶ g) ≃ₗ[k] (ℕ →₀ k)) := by
  refine ⟨fun e => ?_⟩
  have := finiteDimensional_twoHom B f g
  have : Module.Finite k (ℕ →₀ k) := Module.Finite.equiv e
  exact not_finite_iff_infinite.2 inferInstance
    (Module.Finite.finite_basis (Finsupp.basisSingleOne (R := k) (ι := ℕ)))

/-- A 2-functor carries a multiple of a 2-morphism to the same multiple. -/
theorem map_smul {B C : LinearTwoCat.{w, u} k} {f : B → C} (F : LinearTwoFun B C f) {x y : B}
    {p q : x ⟶ y} (r : k) (η : p ⟶ q) : (F.map x y).map (r • η) = r • (F.map x y).map η := by
  have := (F.linear x y).2
  exact CategoryTheory.Functor.map_smul _ r η

/-- A 2-functor composed with the identity is itself. -/
theorem id_comp {B C : LinearTwoCat.{w, u} k} {f : B → C} (F : LinearTwoFun B C f) :
    (LinearTwoFun.id B).comp F = F := rfl

/-- A 2-functor carries an invertible 1-morphism to an invertible one, on the nose. -/
theorem map_obj_eq_id {B C : LinearTwoCat.{w, u} k} {f : B → C} (F : LinearTwoFun B C f) {x y : B}
    {p : x ⟶ y} {q : y ⟶ x} (h : p ≫ q = 𝟙 x) :
    (F.map x y).obj p ≫ (F.map y x).obj q = 𝟙 (f x) := by
  rw [← F.map_comp, h, F.map_id]

/-- The strict pseudofunctor given by a strict linear 2-functor. -/
def toStrictPseudofunctor {B C : LinearTwoCat.{w, u} k} {f : B → C} (F : LinearTwoFun B C f) :
    StrictPseudofunctor B C :=
  .mk''
    { obj := f
      map := (F.map _ _).obj
      map₂ := (F.map _ _).map
      map_id := F.map_id
      map_comp := F.map_comp
      map₂_whisker_left := fun p _ _ θ => F.map_whiskerLeft p θ
      map₂_whisker_right := F.map_whiskerRight }

/-- Strict pseudofunctors with the same action on 1- and 2-morphisms are equal. -/
theorem strictPseudofunctor_ext {B C : Type*} [Bicategory B] [Bicategory C]
    {G G' : StrictPseudofunctor B C} (h : G.toPrelaxFunctor = G'.toPrelaxFunctor) : G = G' := by
  obtain ⟨⟨⟨P, i, c⟩, _, hi⟩, _, hc⟩ := G
  obtain ⟨⟨⟨P', i', c'⟩, _, hi'⟩, _, hc'⟩ := G'
  obtain rfl : P = P' := h
  obtain rfl : i = i' := funext fun x => (hi x).trans (hi' x).symm
  obtain rfl : @c = @c' := by
    funext x y z f g
    exact (hc f g).trans (hc' f g).symm
  rfl

/-- The strict linear 2-functors are the strict pseudofunctors that are linear on 2-morphisms. -/
theorem exists_toStrictPseudofunctor_iff {B C : LinearTwoCat.{w, u} k}
    (G : StrictPseudofunctor B C) :
    (∃ F : LinearTwoFun B C G.obj, toStrictPseudofunctor F = G) ↔
      ∀ x y, (G.mapFunctor x y).Additive ∧ (G.mapFunctor x y).Linear k := by
  refine ⟨fun ⟨F, h⟩ => ?_, fun h => ⟨⟨G.mapFunctor, h, G.map_id, G.map_comp, ?_, ?_⟩,
    strictPseudofunctor_ext rfl⟩⟩
  · have h' : ∀ x y, ((toStrictPseudofunctor F).mapFunctor x y).Additive ∧
      ((toStrictPseudofunctor F).mapFunctor x y).Linear k := F.linear
    rwa [h] at h'
  · intro x y z p q q' θ
    have := G.map₂_whisker_left p θ
    rwa [G.mapComp_eq_eqToIso, G.mapComp_eq_eqToIso] at this
  · intro x y z p p' η q
    have := G.map₂_whisker_right η q
    rwa [G.mapComp_eq_eqToIso, G.mapComp_eq_eqToIso] at this

/-- Non-example: a strict 2-functor cannot send the 1-morphism of order two of lines graded by
`ℤ/2` to a non-trivial degree of lines graded by the integers. -/
theorem map_obj_val_eq_zero {t : ScalarTwoCat.twoCat ℚ PUnit.{1} (ZMod 2) →
      ScalarTwoCat.twoCat ℚ PUnit.{1} ℤ}
    (F : LinearTwoFun (ScalarTwoCat.twoCat ℚ PUnit.{1} (ZMod 2))
      (ScalarTwoCat.twoCat ℚ PUnit.{1} ℤ) t) :
    ((F.map ⟨⟨⟩⟩ ⟨⟨⟩⟩).obj ⟨1, rfl⟩).val = 0 := by
  have h := congrArg ScalarTwoCat.Arrow.val (map_obj_eq_id F (x := ⟨⟨⟩⟩) (y := ⟨⟨⟩⟩) (p := ⟨1, rfl⟩)
    (q := ⟨1, rfl⟩) (ScalarTwoCat.Arrow.ext (by decide)))
  change _ + _ = (0 : ℤ) at h
  omega

/-- Tensoring is linear on 2-morphisms. -/
theorem tensor_smul {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i j l : ι} (a : D.hom i j)
    {x y : D.hom j l} {p q : x ⟶ y} (r : k) (η : p ⟶ q) :
    ((D.left a).map x y).map (r • η) = r • ((D.left a).map x y).map η :=
  map_smul (D.left a) r η

/-- Tensoring with a unit is the identity 2-functor, on either side. -/
theorem left_unit_eq_id {ι : Type} (D : LinearGrayCat.{w, u} k ι) (i j : ι) :
    HEq (D.left (l := j) (D.unit i)) (LinearTwoFun.id (D.hom i j)) ∧
      HEq (D.right (i := i) (D.unit j)) (LinearTwoFun.id (D.hom i j)) :=
  ⟨ShortProofs.FusionTwo.left_unit_heq_id D i j, ShortProofs.FusionTwo.right_unit_heq_id D i j⟩

/-- The composite of two left tensorings is the left tensoring with the product, and left
tensorings commute with right ones, as 2-functors. -/
theorem left_comp_left {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i j l m : ι} (a : D.hom i j)
    (b : D.hom j l) (c : D.hom l m) :
    HEq ((D.left (l := m) b).comp (D.left a)) (D.left (l := m) (D.tensor a b)) ∧
      HEq ((D.right (i := j) c).comp (D.left a)) ((D.left (l := l) a).comp (D.right c)) :=
  ⟨ShortProofs.FusionTwo.left_comp_left_heq D a b,
    ShortProofs.FusionTwo.left_comp_right_heq D a c⟩

/-- The strict linear 2-category of natural numbers with rational 2-morphisms. -/
abbrev numberLines : LinearTwoCat.{0, 0} ℚ := ShortProofs.FusionTwo.NonWhiskering.twoCat

open ShortProofs.FusionTwo.NonWhiskering in
/-- Non-example: linear functors that fix identities and composites of 1-morphisms and do not
respect whiskering form no 2-functor. -/
theorem not_exists_linearTwoFun_quadratic : ¬ ∃ F : LinearTwoFun numberLines numberLines id,
    ∀ x y, F.map x y =
      rescale (fun n => (2 : ℚ) ^ (n ^ 2)) (fun _ => pow_ne_zero _ two_ne_zero) :=
  fun ⟨F, h⟩ => not_exists_map_eq_quadratic ⟨F, funext fun x => funext fun y => h x y⟩

open ShortProofs.FusionTwo.NonWhiskering in
/-- A strict linear 2-functor may move 2-morphisms between different 1-morphisms. -/
theorem exists_linearTwoFun_ne_id : ∃ F : LinearTwoFun numberLines numberLines id,
    val ((F.map pt pt).map gen) = 2 :=
  exists_linearTwoFun_double

/-- The linear strict 2-category with one object, one 1-morphism and complex scalars. -/
noncomputable abbrev complexLine : LinearTwoCat.{0, 0} ℂ where Obj := ScalarTwoCat ℂ PUnit.{1} PUnit.{1}

/-- Non-example: complex conjugation of the scalars keeps sums, composites and whiskerings, but
is no linear 2-functor. -/
theorem not_exists_linearTwoFun_conj :
    ¬ ∃ F : LinearTwoFun complexLine complexLine fun x => ⟨x.pt⟩, ∀ x y, F.map x y =
      ScalarTwoCat.translate (O' := PUnit.{1}) (fun o => o) (AddMonoidHom.id PUnit.{1})
        (starRingEnd ℂ) :=
  ShortProofs.FusionTwo.Semilinear.not_exists_map_eq_conj

/-! ### Linear Gray categories -/

/-- The interchange with an identity 1-morphism in the first variable is an identity. -/
theorem interchange_id_left (D : LinearGrayCat.{w, u} k (Fin 1)) (a : D.hom 0 0)
    {b b' : D.hom 0 0} (g : b ⟶ b') :
    HEq (D.interchange (𝟙 a) g).hom (𝟙 (((D.left a).map b b').obj g)) := by
  have h := GrayMonoid.interchange_id_left (D.grayMonoid 0) a g
  refine (heq_of_eq h).trans ((eqToHom_heq_id_cod _ _ _).trans ?_)
  exact congr_arg_heq (fun f => 𝟙 f) ((congrArg (((D.left a).map b b').obj g ≫ ·)
    ((D.right b').map_id a)).trans (Strict.comp_id _))

/-- The unit is the only two-sided unit. -/
theorem eq_unit (D : LinearGrayCat.{w, u} k (Fin 1)) (e : D.hom 0 0)
    (he : ∀ a : D.hom 0 0, D.tensor e a = a) : e = D.unit 0 :=
  (D.tensor_unit e).symm.trans (he _)

/-- A strict functor respects the monoids of objects. -/
theorem obj_unit_tensor {D E : LinearGrayCat.{w, u} k (Fin 1)} (Φ : LinearGrayCat.Functor D E)
    (x : E.hom 0 0) : E.tensor (Φ.obj 0 0 (D.unit 0)) x = x := by
  rw [Φ.obj_unit]
  exact E.unit_tensor x

/-- If an interchange is an identity, so is the interchange of the images under a strict
functor. -/
theorem interchange_id_image {D E : LinearGrayCat.{w, u} k (Fin 1)}
    (Φ : LinearGrayCat.Functor D E) {a a' b b' : D.hom 0 0} (f : a ⟶ a') (g : b ⟶ b')
    (e : ((D.right b).map a a').obj f ≫ ((D.left a').map b b').obj g =
      ((D.left a).map b b').obj g ≫ ((D.right b').map a a').obj f)
    (h : (D.interchange f g).hom = eqToHom e) :
    HEq (E.interchange (((Φ.fn 0 0).map a a').obj f) (((Φ.fn 0 0).map b b').obj g)).hom
      (eqToHom (congrArg ((Φ.fn 0 0).map (D.tensor a b) (D.tensor a' b')).obj e)) := by
  refine (Φ.fn_interchange f g).symm.trans (heq_of_eq ?_)
  rw [h, eqToHom_map]

/-- Functors into restrictions are the functors over maps of objects: they compose along the
composite map. -/
def compAlong {ι₁ ι₂ ι₃ : Type} {f : ι₁ → ι₂} {g : ι₂ → ι₃} {D : LinearGrayCat.{w, u} k ι₁}
    {E : LinearGrayCat.{w, u} k ι₂} {F : LinearGrayCat.{w, u} k ι₃}
    (Φ : D ⟶ E.reindex f) (Ψ : E ⟶ F.reindex g) : D ⟶ F.reindex (g ∘ f) :=
  Φ ≫ (LinearGrayCat.reindexFunctor f).map Ψ

/-- Along the composite the maps of objects of the 2-categories of morphisms compose. -/
theorem compAlong_obj {ι₁ ι₂ ι₃ : Type} {f : ι₁ → ι₂} {g : ι₂ → ι₃}
    {D : LinearGrayCat.{w, u} k ι₁} {E : LinearGrayCat.{w, u} k ι₂}
    {F : LinearGrayCat.{w, u} k ι₃} (Φ : D ⟶ E.reindex f) (Ψ : E ⟶ F.reindex g) (i j : ι₁)
    (x : D.hom i j) : (compAlong Φ Ψ).obj i j x = Ψ.obj (f i) (f j) (Φ.obj i j x) := rfl

/-- A functor with map of objects `f` is the same as a morphism into the restriction along `f`
in the category of categories on one set of objects. -/
def functorReindexEquiv {ι₁ ι₂ : Type} (f : ι₁ → ι₂) (D : LinearGrayCat.{w, u} k ι₁)
    (E : LinearGrayCat.{w, u} k ι₂) : LinearGrayCat.Functor D E f ≃ (D ⟶ E.reindex f) where
  toFun Φ := { obj := Φ.obj
               fn := Φ.fn
               obj_unit := Φ.obj_unit
               obj_tensor := Φ.obj_tensor
               fn_left := Φ.fn_left
               fn_right := Φ.fn_right
               fn_interchange := Φ.fn_interchange }
  invFun Φ := { obj := Φ.obj
                fn := Φ.fn
                obj_unit := Φ.obj_unit
                obj_tensor := Φ.obj_tensor
                fn_left := Φ.fn_left
                fn_right := Φ.fn_right
                fn_interchange := Φ.fn_interchange }
  left_inv _ := rfl
  right_inv _ := rfl

/-- A strict functor may move objects: merging two objects into one is a functor with constant
map of objects, under which every composite of units is the unit. -/
theorem exists_functor_const (E : LinearGrayCat.{w, u} k (Fin 1)) :
    ∃ (D : LinearGrayCat.{w, u} k (Fin 2)) (Φ : LinearGrayCat.Functor D E fun _ => 0),
      ∀ i, Φ.obj i i (D.unit i) = E.unit 0 :=
  ⟨E.reindex fun _ => 0, (functorReindexEquiv _ _ _).symm (𝟙 _), fun _ => rfl⟩

open ShortProofs.FusionTwo in
/-- A functor respects the product of objects: the image of `4` is the square of that of `2`. -/
theorem functor_obj_four {l r : ℕ →* ℕ}
    (Φ : LinearGrayCat.Functor (TwistedTensor.gray l r) (TwistedTensor.gray l r)) :
    (Φ.obj 0 0 ⟨4⟩).num = (Φ.obj 0 0 ⟨2⟩).num * (Φ.obj 0 0 ⟨2⟩).num :=
  TwistedTensor.obj_four Φ

open ShortProofs.FusionTwo.TwistedTensor in
/-- Non-example: where tensoring on the left moves degrees, the collapse of all objects that
fixes the degrees keeps units, products of objects and interchanges and is no functor. -/
theorem not_exists_functor_collapse_left :
    ¬ ∃ Φ : LinearGrayCat.Functor (gray (MonoidHom.id ℕ) 1) (gray (MonoidHom.id ℕ) 1),
      (∀ x, Φ.obj 0 0 x = (⟨1⟩ : Label)) ∧
        ∀ (x y : ℕ) (p : ShortProofs.FusionTwo.NonWhiskering.Line),
          ((mapAt Φ x y).obj p).deg = p.deg :=
  not_exists_functor_left

open ShortProofs.FusionTwo.TwistedTensor in
/-- Non-example: the same where tensoring on the right moves degrees. -/
theorem not_exists_functor_collapse_right :
    ¬ ∃ Φ : LinearGrayCat.Functor (gray 1 (MonoidHom.id ℕ)) (gray 1 (MonoidHom.id ℕ)),
      (∀ x, Φ.obj 0 0 x = (⟨1⟩ : Label)) ∧
        ∀ (x y : ℕ) (p : ShortProofs.FusionTwo.NonWhiskering.Line),
          ((mapAt Φ x y).obj p).deg = p.deg :=
  not_exists_functor_right

/-! ### Scalar models -/

section Scalar

universe v

variable (K : Type v) [Field K] (M A : Type v) [Monoid M] [AddCommMonoid A]
  (c : A → A → Kˣ) (hl : ∀ a a' b, c (a + a') b = c a b * c a' b)
  (hr : ∀ a b b', c a (b + b') = c a b * c a b')

/-- Restriction along the identity changes nothing; along a constant map it repeats the
endomorphisms of one object. -/
theorem reindex_id {ι : Type} (D : LinearGrayCat.{w, u} k ι) : D.reindex id = D := rfl

theorem reindex_const {ι : Type} (D : LinearGrayCat.{w, u} k ι) (i : ι) (a b : Fin 3) :
    (D.reindex fun _ : Fin 3 => i).hom a b = D.hom i i := rfl

/-- The functor of a scalar model that sends every object to the unit. -/
def collapse : LinearGrayCat.Functor (ScalarTwoCat.gray K M A c hl hr)
    (ScalarTwoCat.gray K M A c hl hr) where
  obj _ _ _ := ⟨1⟩
  fn _ _ := ScalarTwoCat.shift fun _ => 1
  obj_unit _ := rfl
  obj_tensor _ _ := congrArg ScalarTwoCat.mk (mul_one 1).symm
  fn_left _ _ _ := ScalarTwoCat.functor_heq (congrArg ScalarTwoCat.mk (mul_one 1).symm)
    (congrArg ScalarTwoCat.mk (mul_one 1).symm) (fun _ => rfl) fun _ => rfl
  fn_right _ _ _ := ScalarTwoCat.functor_heq (congrArg ScalarTwoCat.mk (mul_one 1).symm)
    (congrArg ScalarTwoCat.mk (mul_one 1).symm) (fun _ => rfl) fun _ => rfl
  fn_interchange _ _ := ScalarTwoCat.cell_heq (congrArg ScalarTwoCat.mk (mul_one 1).symm)
    (congrArg ScalarTwoCat.mk (mul_one 1).symm) rfl rfl rfl

/-- With more than one object the collapse is not the identity. -/
theorem collapse_ne_id {m : M} (hm : m ≠ 1) :
    collapse K M A c hl hr ≠ LinearGrayCat.Functor.id _ := fun h =>
  hm (congrArg ScalarTwoCat.pt
    (congrFun (congrFun (congrFun (congrArg LinearGrayCat.Functor.obj h) 0) 0) ⟨m⟩)).symm

/-- Between scalar models the strict functors are the pairs of a monoid map of objects and an
additive map of degrees that pulls the bicharacter back, so the degrees move in the same way at
every object. -/
theorem nonempty_functor_equiv_maps (N B : Type v) [Monoid N] [AddCommMonoid B] (c' : B → B → Kˣ)
    (hl' : ∀ a a' b, c' (a + a') b = c' a b * c' a' b)
    (hr' : ∀ a b b', c' a (b + b') = c' a b * c' a b') :
    Nonempty (LinearGrayCat.Functor (ScalarTwoCat.gray K M A c hl hr)
        (ScalarTwoCat.gray K N B c' hl' hr') ≃
      {p : (M →* N) × (A →+ B) // ∀ a b, c' (p.2 a) (p.2 b) = c a b}) :=
  ⟨ShortProofs.FusionTwo.ScalarFunctors.equiv⟩

end Scalar

/-- The bicharacter `(-1)^(ab)` of `ℤ/2`. -/
def sign (a b : ZMod 2) : ℚˣ := if a * b = 0 then 1 else -1

theorem sign_add_left : ∀ a a' b : ZMod 2, sign (a + a') b = sign a b * sign a' b := by
  intro a a' b
  fin_cases a <;> fin_cases a' <;> fin_cases b <;> simp +decide [sign]

theorem sign_add_right : ∀ a b b' : ZMod 2, sign a (b + b') = sign a b * sign a b' := by
  intro a b b'
  fin_cases a <;> fin_cases b <;> fin_cases b' <;> simp +decide [sign]

/-- A functor may merge two objects into one: it sends every line between them to itself. -/
theorem exists_functor_merging_objects :
    ∃ (D : LinearGrayCat.{0, 0} ℚ (Fin 2)) (E : LinearGrayCat.{0, 0} ℚ (Fin 1))
      (Φ : D ⟶ E.reindex fun _ => 0), ∀ (x : D.hom 0 1), HEq (Φ.obj 0 1 x) x :=
  ⟨(ScalarTwoCat.gray ℚ PUnit (ZMod 2) sign sign_add_left sign_add_right).reindex fun _ => 0,
    ScalarTwoCat.gray ℚ PUnit (ZMod 2) sign sign_add_left sign_add_right, 𝟙 _, fun _ => HEq.rfl⟩

/-- Two scalar models with different interchanges on the same 2-category: lines with the
trivial and with the sign bicharacter. -/
theorem exists_interchange_ne :
    ∃ (f : (⟨1⟩ : ScalarTwoCat ℚ PUnit.{1} (ZMod 2)) ⟶ ⟨1⟩),
      ((ScalarTwoCat.gray ℚ PUnit (ZMod 2) sign sign_add_left sign_add_right).interchange
        (i := 0) (j := 0) (l := 0) f f).hom.val ≠ 1 :=
  ⟨⟨1, rfl⟩, by
    change ((sign 1 1 : ℚˣ) : ℚ) ≠ 1
    rw [sign, if_neg (by decide)]
    norm_num⟩

/-- Lines with the sign interchange. -/
abbrev signLines : LinearGrayCat.{0, 0} ℚ (Fin 1) :=
  ScalarTwoCat.gray ℚ PUnit (ZMod 2) sign sign_add_left sign_add_right

/-- Lines with the trivial interchange. -/
abbrev plainLines : LinearGrayCat.{0, 0} ℚ (Fin 1) :=
  ScalarTwoCat.gray ℚ PUnit (ZMod 2) (fun _ _ => 1) (fun _ _ _ => (mul_one 1).symm)
    fun _ _ _ => (mul_one 1).symm

/-- A strict functor respects the scalar of an interchange, so none goes from lines with the sign
interchange to lines with the trivial one. -/
theorem isEmpty_functor_sign_plain : IsEmpty (LinearGrayCat.Functor signLines plainLines) := by
  refine ⟨fun Φ => ?_⟩
  let pt : ScalarTwoCat ℚ PUnit.{1} (ZMod 2) := ⟨1⟩
  let g : pt ⟶ pt := ⟨1, rfl⟩
  let F : (pt ⟶ pt) ⥤ (pt ⟶ pt) := (Φ.fn 0 0).map pt pt
  have hlin : F.Linear ℚ := ((Φ.fn 0 0).linear pt pt).2
  have hobj : F.obj (g ≫ g) = F.obj g ≫ F.obj g := (Φ.fn 0 0).map_comp g g
  let η : g ≫ g ⟶ g ≫ g := (signLines.interchange (i := 0) (j := 0) (l := 0) g g).hom
  have hη : η = (-1 : ℚ) • 𝟙 (g ≫ g) := ScalarTwoCat.cell_ext (by
    change ((sign 1 1 : ℚˣ) : ℚ) = -1 * 1
    rw [sign, if_neg (by decide)]
    norm_num)
  have h : (F.map η).val = (1 : ℚ) := by
    have e : ∀ {p q : pt ⟶ pt} {θ : p ⟶ p} {θ' : q ⟶ q}, p = q → HEq θ θ' → θ.val = θ'.val := by
      intro p q θ θ' hp hh
      subst hp
      rw [eq_of_heq hh]
    exact e (θ' := (plainLines.interchange (i := 0) (j := 0) (l := 0) (F.obj g) (F.obj g)).hom)
      hobj (Φ.fn_interchange g g)
  rw [hη, CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_id] at h
  change (-1 : ℚ) * 1 = 1 at h
  norm_num at h

end HigherFusion.GrayCatSanity
