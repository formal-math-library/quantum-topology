/-
A faithful grading of a fusion category from an object of its Drinfeld centre that lies over
the unit object.
-/
import Canon.BraidRep.Basic
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.Grading
import Canon.Lemmas.TensorCat.NilpotentSubcategory
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SimpleUnit
import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.Invertible
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity

/-!
# The grading given by an object of the Drinfeld centre over the unit object

Let `g` be an object of the Drinfeld centre of a monoidal category `C` and `u` an isomorphism
of its underlying object with the unit object. Conjugating the half-braiding of `g` by `u`
gives an endomorphism of every object `U` of `C`, the twist
`U ≅ 𝟙 ⊗ U ≅ g ⊗ U ≅ U ⊗ g ≅ U ⊗ 𝟙 ≅ U`. It is natural in `U` and compatible with the
tensor product, and tensor products and isomorphisms in the centre become composites and
equalities of twists.

In a fusion category over an algebraically closed field the twist is a scalar `χ X` on every
simple object `X`. If the `l`-th tensor power of `g` is the unit object of the centre then
`χ X ^ l = 1`, and the objects on which the twist is a given `l`-th root of unity are the
components of a grading by a cyclic group with `l` elements. If `l` is prime and `g` is not
the unit object of the centre, the grading is faithful.

## Main definitions and results

* `TensorCat.unitConj`, `TensorCat.unitConj_tensorObj`: conjugation of a morphism
  `Z ⊗ U ⟶ U ⊗ Z` by an isomorphism of `Z` with the unit object.
* `TensorCat.DrinfeldCenter.unitTwist`: the twist, with `unitTwist_naturality`,
  `unitTwist_tensor`, `unitTwist_unit`, `unitTwist_congr`, `unitTwist_tensorObj`.
* `TensorCat.DrinfeldCenter.nonempty_iso_unit_of_unitTwist_eq_id`: an object over the unit
  object with trivial twist is the unit object of the centre.
* `TensorCat.Grading.ofTwist`: the grading given by a natural family of endomorphisms that is
  compatible with the tensor product and acts on the simple objects through a character.
* `TensorCat.Grading.isFaithful_of_prime_card`: a grading of a fusion category by a group of
  prime order with a non-zero homogeneous object of non-trivial degree is faithful.
* `TensorCat.exists_grading_of_forget_iso_unit`: the faithful grading given by an object of
  prime order of the Drinfeld centre over the unit object.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w' w v u

section UnitConj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The endomorphism of `U` obtained from a morphism `c : Z ⊗ U ⟶ U ⊗ Z` and an isomorphism
`u` of `Z` with the unit object: `U ≅ 𝟙 ⊗ U ≅ Z ⊗ U ⟶ U ⊗ Z ≅ U ⊗ 𝟙 ≅ U`. -/
def unitConj {Z : C} (u : Z ≅ 𝟙_ C) {U : C} (c : Z ⊗ U ⟶ U ⊗ Z) : U ⟶ U :=
  (λ_ U).inv ≫ u.inv ▷ U ≫ c ≫ U ◁ u.hom ≫ (ρ_ U).hom

/-- Moving `Z'` and then `Z` across `U` is, after conjugation, the composite of the two
endomorphisms of `U`. -/
theorem unitConj_tensorObj {Z Z' : C} (u : Z ≅ 𝟙_ C) (u' : Z' ≅ 𝟙_ C) {U : C}
    (c : Z ⊗ U ⟶ U ⊗ Z) (c' : Z' ⊗ U ⟶ U ⊗ Z') :
    unitConj ((u ⊗ᵢ u') ≪≫ λ_ (𝟙_ C))
        ((α_ Z Z' U).hom ≫ Z ◁ c' ≫ (α_ Z U Z').inv ≫ c ▷ Z' ≫ (α_ U Z Z').hom) =
      unitConj u' c' ≫ unitConj u c := by
  unfold unitConj
  simp only [Iso.trans_hom, Iso.trans_inv, tensorIso_hom, tensorIso_inv]
  rw [tensorHom_def' u.hom u'.hom, tensorHom_def u.inv u'.inv]
  set a := u.inv
  set a' := u'.inv
  set b := u.hom
  set b' := u'.hom
  have P1 : (λ_ U).inv ≫ ((λ_ (𝟙_ C)).inv ≫ a ▷ 𝟙_ C ≫ Z ◁ a') ▷ U ≫ (α_ Z Z' U).hom =
      (λ_ U).inv ≫ (λ_ (𝟙_ C ⊗ U)).inv ≫ a ▷ (𝟙_ C ⊗ U) ≫ Z ◁ (a' ▷ U) := by
    monoidal
  have E2 : a ▷ (𝟙_ C ⊗ U) ≫ Z ◁ (a' ▷ U) = 𝟙_ C ◁ (a' ▷ U) ≫ a ▷ (Z' ⊗ U) :=
    (whisker_exchange a (a' ▷ U)).symm
  have E3 : a ▷ (Z' ⊗ U) ≫ Z ◁ c' = 𝟙_ C ◁ c' ≫ a ▷ (U ⊗ Z') :=
    (whisker_exchange a c').symm
  have S1 : (α_ U Z Z').hom ≫ U ◁ (Z ◁ b' ≫ b ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom) ≫ (ρ_ U).hom =
      (U ⊗ Z) ◁ b' ≫ (ρ_ (U ⊗ Z)).hom ≫ U ◁ b ≫ (ρ_ U).hom := by
    monoidal
  have E5 : c ▷ Z' ≫ (U ⊗ Z) ◁ b' = (Z ⊗ U) ◁ b' ≫ c ▷ 𝟙_ C :=
    (whisker_exchange c b').symm
  have S6 : (α_ Z U Z').inv ≫ (Z ⊗ U) ◁ b' = Z ◁ (U ◁ b') ≫ (α_ Z U (𝟙_ C)).inv := by
    monoidal
  have E7 : a ▷ (U ⊗ Z') ≫ Z ◁ (U ◁ b') = 𝟙_ C ◁ (U ◁ b') ≫ a ▷ (U ⊗ 𝟙_ C) :=
    (whisker_exchange a (U ◁ b')).symm
  calc (λ_ U).inv ≫ ((λ_ (𝟙_ C)).inv ≫ a ▷ 𝟙_ C ≫ Z ◁ a') ▷ U ≫
        ((α_ Z Z' U).hom ≫ Z ◁ c' ≫ (α_ Z U Z').inv ≫ c ▷ Z' ≫ (α_ U Z Z').hom) ≫
          U ◁ ((Z ◁ b' ≫ b ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom) ≫ (ρ_ U).hom
      = (λ_ U).inv ≫ (λ_ (𝟙_ C ⊗ U)).inv ≫ 𝟙_ C ◁ (a' ▷ U) ≫ 𝟙_ C ◁ c' ≫
          𝟙_ C ◁ (U ◁ b') ≫ a ▷ (U ⊗ 𝟙_ C) ≫ (α_ Z U (𝟙_ C)).inv ≫ c ▷ 𝟙_ C ≫
            (ρ_ (U ⊗ Z)).hom ≫ U ◁ b ≫ (ρ_ U).hom := by
        simp only [Category.assoc]
        rw [reassoc_of% P1, reassoc_of% E2, reassoc_of% E3, S1, reassoc_of% E5,
          reassoc_of% S6, reassoc_of% E7]
    _ = ((λ_ U).inv ≫ a' ▷ U ≫ c' ≫ U ◁ b' ≫ (ρ_ U).hom) ≫
          (λ_ U).inv ≫ a ▷ U ≫ c ≫ U ◁ b ≫ (ρ_ U).hom := by
        monoidal

end UnitConj

namespace DrinfeldCenter

section Twist

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The endomorphism of `U` given by the half-braiding of an object `g` of the Drinfeld centre
with an isomorphism `u` of its underlying object with the unit object:
`U ≅ 𝟙 ⊗ U ≅ g ⊗ U ≅ U ⊗ g ≅ U ⊗ 𝟙 ≅ U`. -/
def unitTwist (g : DrinfeldCenter C) (u : (forget C).obj g ≅ 𝟙_ C) (U : C) : U ⟶ U :=
  unitConj u (halfBraiding g U).hom

variable (g : DrinfeldCenter C) (u : (forget C).obj g ≅ 𝟙_ C)

/-- The twist is natural. -/
@[reassoc]
theorem unitTwist_naturality {U V : C} (f : U ⟶ V) :
    unitTwist g u U ≫ f = f ≫ unitTwist g u V := by
  unfold unitTwist unitConj
  simp only [Category.assoc]
  rw [← rightUnitor_naturality, whisker_exchange_assoc, ← halfBraiding_naturality_assoc,
    ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]

/-- The twist of a tensor product is the tensor product of the twists. -/
theorem unitTwist_tensor (U V : C) :
    unitTwist g u (U ⊗ V) = unitTwist g u U ▷ V ≫ U ◁ unitTwist g u V := by
  unfold unitTwist unitConj
  rw [halfBraiding_tensor]
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have h1 : (λ_ (U ⊗ V)).inv ≫ u.inv ▷ (U ⊗ V) ≫ (α_ _ U V).inv =
      (λ_ U).inv ▷ V ≫ u.inv ▷ U ▷ V := by
    monoidal
  have h2 : (α_ U V _).inv ≫ (U ⊗ V) ◁ u.hom ≫ (ρ_ (U ⊗ V)).hom =
      U ◁ V ◁ u.hom ≫ U ◁ (ρ_ V).hom := by
    monoidal
  have h3 : (ρ_ U).hom ▷ V ≫ U ◁ (λ_ V).inv ≫ U ◁ u.inv ▷ V =
      (U ◁ u.inv) ▷ V ≫ (α_ U _ V).hom := by
    monoidal
  have h4 : (U ◁ u.hom) ▷ V ≫ (U ◁ u.inv) ▷ V = 𝟙 _ := by
    rw [← comp_whiskerRight, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, id_whiskerRight]
  rw [reassoc_of% h1, h2, reassoc_of% h3, reassoc_of% h4]

/-- The twist of the unit object of the centre is the identity. -/
theorem unitTwist_unit (U : C) :
    unitTwist (𝟙_ (DrinfeldCenter C)) (Iso.refl _) U = 𝟙 U := by
  unfold unitTwist unitConj
  rw [halfBraiding_unit]
  simp

/-- The twist depends on the object of the centre only up to isomorphism. -/
theorem unitTwist_congr {g g' : DrinfeldCenter C} (φ : g ≅ g')
    (u' : (forget C).obj g' ≅ 𝟙_ C) (U : C) :
    unitTwist g ((forget C).mapIso φ ≪≫ u') U = unitTwist g' u' U := by
  unfold unitTwist unitConj
  have h := halfBraiding_comm φ.inv U
  simp only [Iso.trans_inv, Iso.trans_hom, Functor.mapIso_inv, Functor.mapIso_hom,
    comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% h, ← MonoidalCategory.whiskerLeft_comp_assoc, ← Functor.map_comp,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

/-- The twist of a tensor product in the centre is the composite of the twists. -/
theorem unitTwist_tensorObj (g g' : DrinfeldCenter C) (u : (forget C).obj g ≅ 𝟙_ C)
    (u' : (forget C).obj g' ≅ 𝟙_ C) (U : C) :
    unitTwist (g ⊗ g') ((u ⊗ᵢ u') ≪≫ λ_ (𝟙_ C)) U = unitTwist g' u' U ≫ unitTwist g u U :=
  unitConj_tensorObj u u' (halfBraiding g U).hom (halfBraiding g' U).hom

/-- The isomorphism of the underlying object of a tensor power with the unit object given by
an isomorphism of the underlying object with the unit object. -/
def unitPowIso : (n : ℕ) → ((forget C).obj (BraidRep.tensorPow g n) ≅ 𝟙_ C)
  | 0 => Iso.refl _
  | n + 1 => (u ⊗ᵢ unitPowIso n) ≪≫ λ_ (𝟙_ C)

/-- The twist of a tensor power with one more factor is the twist of the tensor power followed
by the twist of the object, so that the twist of the `n`-th tensor power is the `n`-th power
of the twist. -/
theorem unitTwist_tensorPow_succ (n : ℕ) (U : C) :
    unitTwist (BraidRep.tensorPow g (n + 1)) (unitPowIso g u (n + 1)) U =
      unitTwist (BraidRep.tensorPow g n) (unitPowIso g u n) U ≫ unitTwist g u U :=
  unitTwist_tensorObj g (BraidRep.tensorPow g n) u (unitPowIso g u n) U

/-- An object of the centre over the unit object whose twist is trivial is isomorphic to the
unit object of the centre. -/
theorem nonempty_iso_unit_of_unitTwist_eq_id (h : ∀ U : C, unitTwist g u U = 𝟙 U) :
    Nonempty (g ≅ 𝟙_ (DrinfeldCenter C)) := by
  have comm : ∀ U : C, u.hom ▷ U ≫ (halfBraiding (𝟙_ (DrinfeldCenter C)) U).hom =
      (halfBraiding g U).hom ≫ U ◁ u.hom := by
    intro U
    have hU := h U
    unfold unitTwist unitConj at hU
    rw [halfBraiding_unit]
    calc u.hom ▷ U ≫ (λ_ U ≪≫ (ρ_ U).symm).hom
        = u.hom ▷ U ≫ (λ_ U).hom ≫ ((λ_ U).inv ≫ u.inv ▷ U ≫ (halfBraiding g U).hom ≫
            U ◁ u.hom ≫ (ρ_ U).hom) ≫ (ρ_ U).inv := by
          rw [hU]
          simp
      _ = (halfBraiding g U).hom ≫ U ◁ u.hom := by
          simp
  let f : g ⟶ 𝟙_ (DrinfeldCenter C) := homMk u.hom comm
  have : IsIso ((forget C).map f) := inferInstanceAs (IsIso u.hom)
  have : IsIso f := isIso_of_reflects_iso f (forget C)
  exact ⟨asIso f⟩

end Twist

end DrinfeldCenter

section Linear

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Conjugation by an isomorphism with the unit object does not change when the isomorphism is
multiplied by an invertible scalar. -/
theorem unitConj_eq_of_smul {Z : C} (u u' : Z ≅ 𝟙_ C) {s s' : k} (h : u'.hom = s • u.hom)
    (h' : u'.inv = s' • u.inv) (hs : s * s' = 1) {U : C} (c : Z ⊗ U ⟶ U ⊗ Z) :
    unitConj u' c = unitConj u c := by
  unfold unitConj
  rw [h, h', MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul]
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, hs, one_smul]

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A natural family of endomorphisms that is a scalar on each of finitely many objects is that
scalar on a direct sum of them. -/
theorem eq_smul_id_of_isBilimit (T : ∀ U : C, U ⟶ U)
    (hnat : ∀ {U V : C} (f : U ⟶ V), T U ≫ f = f ≫ T V) (a : k) {n : ℕ} {Y : Fin n → C}
    (b : Bicone Y) (hb : b.IsBilimit) (hY : ∀ i, T (Y i) = a • 𝟙 (Y i)) :
    T b.pt = a • 𝟙 b.pt := by
  calc T b.pt = T b.pt ≫ ∑ i, b.π i ≫ b.ι i := by rw [IsBilimit.total hb, Category.comp_id]
    _ = ∑ i, b.π i ≫ T (Y i) ≫ b.ι i := by
        rw [Preadditive.comp_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [← Category.assoc, hnat, Category.assoc]
    _ = a • ∑ i, b.π i ≫ b.ι i := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => by
          rw [hY, Linear.smul_comp, Linear.comp_smul, Category.id_comp]
    _ = a • 𝟙 b.pt := by rw [IsBilimit.total hb]

variable (k) in
/-- A natural family of endomorphisms of the objects of a semisimple category that is
compatible with the tensor product and acts on every simple object by a value of an injective
character `e` of a group `G` gives a grading by `G`: the objects of degree `j` are those on
which it is the scalar `e j`. -/
def Grading.ofTwist [IsLocallyFinite k C] [IsSemisimple C] {G : Type w'} [Group G]
    (e : G →* k)
    (he : Function.Injective e) (T : ∀ U : C, U ⟶ U)
    (hnat : ∀ {U V : C} (f : U ⟶ V), T U ≫ f = f ≫ T V)
    (htens : ∀ U V : C, T (U ⊗ V) = T U ▷ V ≫ U ◁ T V)
    (hsimple : ∀ X : C, Simple X → ∃ j : G, T X = e j • 𝟙 X) : Grading G C :=
  Grading.ofTensorAdditive (fun j X => T X = e j • 𝟙 X)
    (by
      intro g h X Y hX hY
      rw [htens, hX, hY, map_mul, MonoidalLinear.smul_whiskerRight,
        MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]
      simp)
    (by
      intro g h hgh X Y hX hY f
      have h1 := hnat f
      rw [hX, hY, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id] at h1
      have h2 : (e g - e h) • f = 0 := by rw [sub_smul, h1, sub_self]
      rcases smul_eq_zero.1 h2 with h3 | h3
      · exact absurd (he (sub_eq_zero.1 h3)) hgh
      · exact h3)
    (by
      intro X
      obtain ⟨n, S, b, hS, hb, i⟩ := exists_bicone_simple k X
      choose j hj using fun i => hsimple (S i) (hS i)
      exact ⟨n, j, S, b, hj, hb, i⟩)
    (by
      intro g n Y b hb hY
      exact eq_smul_id_of_isBilimit T hnat (e g) b hb hY)

/-- The objects of degree `j` of the grading given by a natural family of endomorphisms are
those on which the family is the scalar `e j`. -/
theorem Grading.ofTwist_component [IsLocallyFinite k C] [IsSemisimple C] {G : Type w'} [Group G]
    (e : G →* k)
    (he : Function.Injective e) (T : ∀ U : C, U ⟶ U)
    (hnat : ∀ {U V : C} (f : U ⟶ V), T U ≫ f = f ≫ T V)
    (htens : ∀ U V : C, T (U ⊗ V) = T U ▷ V ≫ U ◁ T V)
    (hsimple : ∀ X : C, Simple X → ∃ j : G, T X = e j • 𝟙 X) (j : G) (X : C) :
    (Grading.ofTwist k e he T hnat htens hsimple).component j X ↔ T X = e j • 𝟙 X :=
  Iff.rfl

end Linear

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

open DrinfeldCenter

include k in
/-- In a fusion category the twist of an object of the centre over the unit object does not
depend on the isomorphism of its underlying object with the unit object. -/
theorem DrinfeldCenter.unitTwist_eq (g : DrinfeldCenter C) (u u' : (forget C).obj g ≅ 𝟙_ C)
    (U : C) : unitTwist g u' U = unitTwist g u U := by
  have hadd := IsMultitensor.monoidalPreadditiveB k (C := C)
  have hlin := IsMultitensor.monoidalLinear (k := k) (C := C)
  have h1 : Simple (𝟙_ C) := IsFusion.simple_unit k C
  obtain ⟨s, hs⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple k (𝟙_ C) h1 (u.inv ≫ u'.hom)
  obtain ⟨s', hs'⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple k (𝟙_ C) h1 (u'.inv ≫ u.hom)
  have e1 : u'.hom = s • u.hom := by
    calc u'.hom = u.hom ≫ u.inv ≫ u'.hom := by simp
      _ = s • u.hom := by rw [hs, Linear.comp_smul, Category.comp_id]
  have e2 : u'.inv = s' • u.inv := by
    calc u'.inv = (u'.inv ≫ u.hom) ≫ u.inv := by simp
      _ = s' • u.inv := by rw [hs', Linear.smul_comp, Category.id_comp]
  have e3 : s * s' = 1 := by
    have h2 : (s * s') • 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C) := by
      calc (s * s') • 𝟙 (𝟙_ C) = (s • 𝟙 (𝟙_ C)) ≫ (s' • 𝟙 (𝟙_ C)) := by
            rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
        _ = (u.inv ≫ u'.hom) ≫ u'.inv ≫ u.hom := by rw [hs, hs']
        _ = 𝟙 _ := by simp
    have h3 : (s * s' - 1) • 𝟙 (𝟙_ C) = 0 := by rw [sub_smul, h2, one_smul, sub_self]
    rcases smul_eq_zero.1 h3 with h4 | h4
    · exact sub_eq_zero.1 h4
    · exact absurd h4 (id_nonzero (𝟙_ C))
  exact unitConj_eq_of_smul u u' e1 e2 e3 _

include k in
/-- If the `l`-th tensor power of an object of the centre over the unit object is the unit
object of the centre, the scalar by which its twist acts on a simple object is an `l`-th root
of unity. -/
theorem DrinfeldCenter.pow_eq_one_of_unitTwist_eq_smul (g : DrinfeldCenter C)
    (u : (forget C).obj g ≅ 𝟙_ C) {l : ℕ}
    (hgl : Nonempty (BraidRep.tensorPow g l ≅ 𝟙_ (DrinfeldCenter C))) {X : C} (hX : Simple X)
    {χ : k} (hχ : unitTwist g u X = χ • 𝟙 X) : χ ^ l = 1 := by
  obtain ⟨ψ⟩ := hgl
  have h1 : ∀ n : ℕ,
      unitTwist (BraidRep.tensorPow g n) (unitPowIso g u n) X = χ ^ n • 𝟙 X := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, one_smul]
      exact unitTwist_unit X
    | succ n ih =>
      rw [unitTwist_tensorPow_succ, ih, hχ, Linear.smul_comp, Linear.comp_smul,
        Category.id_comp, smul_smul, pow_succ]
  have h2 : unitTwist (BraidRep.tensorPow g l) ((forget C).mapIso ψ ≪≫ Iso.refl _) X = 𝟙 X := by
    rw [unitTwist_congr ψ (Iso.refl _) X]
    exact unitTwist_unit X
  have h3 := unitTwist_eq k (BraidRep.tensorPow g l) (unitPowIso g u l)
    ((forget C).mapIso ψ ≪≫ Iso.refl _) X
  rw [h2, h1] at h3
  have h4 : (χ ^ l - 1) • 𝟙 X = 0 := by rw [sub_smul, ← h3, one_smul, sub_self]
  rcases smul_eq_zero.1 h4 with h5 | h5
  · exact sub_eq_zero.1 h5
  · exact absurd h5 (id_nonzero X)

omit [IsAlgClosed k] in
include k in
/-- A grading of a fusion category by a group of prime order that has a non-zero homogeneous
object of non-trivial degree is faithful: the tensor powers of that object are not zero, and
their degrees are all the elements of the group. -/
theorem Grading.isFaithful_of_prime_card {G : Type w'} [Group G] [Finite G] {l : ℕ}
    (hl : l.Prime) (hG : Nat.card G = l) (γ : Grading G C) {g : G} (hg : g ≠ 1) {X : C}
    (hX : γ.component g X) (hX0 : ¬ IsZero X) : γ.IsFaithful := by
  have : Fact l.Prime := ⟨hl⟩
  have hmem : ∀ n : ℕ, γ.component (g ^ n) (BraidRep.tensorPow X n) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero]
      exact γ.unit_mem
    | succ n ih =>
      rw [pow_succ']
      exact γ.tensor_mem hX ih
  have hne : ∀ n : ℕ, ¬ IsZero (BraidRep.tensorPow X n) := by
    intro n
    induction n with
    | zero =>
      have := IsFusion.simple_unit k C
      exact Simple.not_isZero (𝟙_ C)
    | succ n ih => exact not_isZero_tensor_of_isFusion k hX0 ih
  intro h
  have hz : h ∈ Subgroup.zpowers g := by
    rw [zpowers_eq_top_of_prime_card hG hg]
    exact Subgroup.mem_top h
  obtain ⟨n, rfl⟩ := mem_powers_iff_mem_zpowers.2 hz
  exact ⟨_, hmem n, hne n⟩

end Fusion

section Main

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]

open DrinfeldCenter

include k in
/-- An invertible object of prime order `l` of the Drinfeld centre, not the unit, that
lies over the unit object, gives a faithful grading by a group with `l` elements: its twist is
an `l`-th root of unity on every simple object, the objects on which it is a given root are
the components, and some simple object has a non-trivial root. The proof does not use that
the object is invertible. -/
theorem exists_grading_of_forget_iso_unit (g : DrinfeldCenter C) (l : ℕ) (hl : l.Prime)
    (_hg : IsInvertible g) (hg1 : IsEmpty (g ≅ 𝟙_ (DrinfeldCenter C)))
    (hgl : Nonempty (BraidRep.tensorPow g l ≅ 𝟙_ (DrinfeldCenter C)))
    (hF : Nonempty ((DrinfeldCenter.forget C).obj g ≅ 𝟙_ C)) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (γ : Grading G C),
      γ.IsFaithful ∧ Nat.card G = l := by
  obtain ⟨u⟩ := hF
  have : NeZero l := ⟨hl.ne_zero⟩
  have hadd := IsMultitensor.monoidalPreadditiveB k (C := C)
  have hlin := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k l
  let e : Multiplicative (ZMod l) →* k := (AddChar.zmodChar l hζ.pow_eq_one).toMonoidHom
  have he_apply : ∀ j : Multiplicative (ZMod l), e j = ζ ^ (Multiplicative.toAdd j).val :=
    fun j => AddChar.zmodChar_apply hζ.pow_eq_one _
  have he : Function.Injective e := by
    intro i j hij
    rw [he_apply, he_apply] at hij
    exact Multiplicative.toAdd.injective (ZMod.val_injective l
      (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hij))
  have hsimple : ∀ X : C, Simple X →
      ∃ j : Multiplicative (ZMod l), unitTwist g u X = e j • 𝟙 X := by
    intro X hX
    obtain ⟨χ, hχ⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple k X hX (unitTwist g u X)
    have hχl := pow_eq_one_of_unitTwist_eq_smul k g u hgl hX hχ
    obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hχl
    refine ⟨Multiplicative.ofAdd (i : ZMod l), ?_⟩
    rw [hχ, he_apply, toAdd_ofAdd, ZMod.val_cast_of_lt hi]
  let γ : Grading (Multiplicative (ZMod l)) C :=
    Grading.ofTwist k e he (unitTwist g u) (unitTwist_naturality g u) (unitTwist_tensor g u)
      hsimple
  have hex : ∃ X : C, Simple X ∧ ¬ γ.component 1 X := by
    by_contra hall
    replace hall : ∀ X : C, Simple X → γ.component 1 X := fun X hX =>
      by_contra fun h => hall ⟨X, hX, h⟩
    refine hg1.false (Classical.choice (nonempty_iso_unit_of_unitTwist_eq_id g u fun U => ?_))
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨i⟩⟩ := exists_bicone_simple k U
    have h1 : γ.component 1 U :=
      γ.of_iso i.symm (γ.biproduct_mem 1 b hb fun j => hall (S j) (hS j))
    rw [(Grading.ofTwist_component e he _ _ _ hsimple 1 U).1 h1, map_one, one_smul]
  obtain ⟨X, hX, hX1⟩ := hex
  obtain ⟨j, hj⟩ := hsimple X hX
  have hj1 : j ≠ 1 := fun h => hX1 (h ▸ hj)
  have hcard : Nat.card (Multiplicative (ZMod l)) = l :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod l)
  exact ⟨Multiplicative (ZMod l), inferInstance, inferInstance, γ,
    Grading.isFaithful_of_prime_card k hl hcard γ hj1 hj (Simple.not_isZero X), hcard⟩

end Main

end TensorCat
