/-
A bicategory in which whiskering on the two sides differs and a pseudofunctor into it from the
shifted copies of the rational numbers, as test cases for squares of pseudofunctors that
commute up to an equivalence.
-/
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.Lemmas.Bicategory.DegreeZeroLinear
import Canon.Lemmas.Bicategory.GradedLinear
import Canon.Lemmas.Bicategory.ShiftBicatLinear
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

/-!
# Central 1-morphisms and squares of pseudofunctors

A 1-endomorphism `X` of an object `a` of a bicategory that is isomorphic to the identity
commutes with the 2-endomorphisms `z` of the identity: `z ▷ X` and `X ◁ z` agree through the
unit constraints (`Bicategory.leftUnitor_conj_eq_rightUnitor_conj_of_iso`).  Pseudofunctors
preserve the two sides of this equation.  So in a square of pseudofunctors `ι`, `Ψ`, `Ψ'`, `F`
that commutes up to an equivalence, with `F` faithful on 2-morphisms, `Ψ t` commutes with the
2-endomorphisms of the identity whenever `ι t` is isomorphic to an identity
(`Pseudofunctor.leftUnitor_conj_eq_rightUnitor_conj_of_comp_equivalence`).

Test cases:

* `TwistBicat`: one object, the integers as 1-morphisms and the rational sequences as
  2-endomorphisms of each integer; whiskering on the left by `m` translates a sequence by `m`
  and whiskering on the right does nothing, so the 1-morphism `1` does not commute with the
  sequence `TwistBicat.delta`;
* `TwistBicat.ofDegreeZero`: the pseudofunctor from the part of degree zero of the translation
  closure of the shifted copies of the rational numbers that takes `f{t}` to the integer `t`.
-/

namespace CategoryTheory

open Bicategory

open scoped Pseudofunctor.StrongTrans

universe w v u w' v' u' w'' v'' u'' w₃ v₃ u₃

namespace Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- A 1-endomorphism `X` of an object `a` that is isomorphic to the identity commutes with the
2-endomorphisms of the identity: whiskering `z : 𝟙 a ⟶ 𝟙 a` with `X` on the right and on the
left gives, through the unit constraints, the same 2-endomorphism of `X`. -/
theorem leftUnitor_conj_eq_rightUnitor_conj_of_iso {a : B} {X : a ⟶ a} (φ : X ≅ 𝟙 a)
    (z : 𝟙 a ⟶ 𝟙 a) :
    (λ_ X).inv ≫ z ▷ X ≫ (λ_ X).hom = (ρ_ X).inv ≫ X ◁ z ≫ (ρ_ X).hom := by
  have h1 : z ▷ X ≫ (λ_ X).hom ≫ φ.hom = (λ_ X).hom ≫ φ.hom ≫ z := by
    rw [← leftUnitor_naturality φ.hom, ← Category.assoc, ← whisker_exchange, Category.assoc,
      unitors_equal, rightUnitor_naturality, ← unitors_equal, ← Category.assoc,
      leftUnitor_naturality, Category.assoc]
  have h2 : X ◁ z ≫ (ρ_ X).hom ≫ φ.hom = (ρ_ X).hom ≫ φ.hom ≫ z := by
    rw [← rightUnitor_naturality φ.hom, ← Category.assoc, whisker_exchange, Category.assoc,
      ← unitors_equal, leftUnitor_naturality, unitors_equal, ← Category.assoc,
      rightUnitor_naturality, Category.assoc]
  have h3 : (λ_ X).inv ≫ z ▷ X ≫ (λ_ X).hom = φ.hom ≫ z ≫ φ.inv := by
    rw [← cancel_mono φ.hom, ← cancel_epi (λ_ X).hom]
    simpa using h1
  have h4 : (ρ_ X).inv ≫ X ◁ z ≫ (ρ_ X).hom = φ.hom ≫ z ≫ φ.inv := by
    rw [← cancel_mono φ.hom, ← cancel_epi (ρ_ X).hom]
    simpa using h2
  rw [h3, h4]

end Bicategory

namespace Pseudofunctor

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u'} [Bicategory.{w', v'} C]

/-- A pseudofunctor takes the action of a 2-endomorphism `z` of an identity 1-morphism on a
1-endomorphism `T` from the left to the action of the transported 2-endomorphism on the image
of `T`. -/
theorem map₂_leftUnitor_conj (F : Pseudofunctor B C) {a : B} (T : a ⟶ a) (z : 𝟙 a ⟶ 𝟙 a) :
    F.map₂ ((λ_ T).inv ≫ z ▷ T ≫ (λ_ T).hom) =
      (λ_ (F.map T)).inv ≫ ((F.mapId a).inv ≫ F.map₂ z ≫ (F.mapId a).hom) ▷ F.map T ≫
        (λ_ (F.map T)).hom := by
  have h : F.map₂ (z ▷ T) ≫ F.map₂ (λ_ T).hom = F.map₂ (λ_ T).hom ≫ (λ_ (F.map T)).inv ≫
      ((F.mapId a).inv ≫ F.map₂ z ≫ (F.mapId a).hom) ▷ F.map T ≫ (λ_ (F.map T)).hom := by
    simp [F.map₂_whisker_right, F.map₂_left_unitor]
  rw [F.map₂_comp, F.map₂_comp, h, ← Category.assoc, ← F.map₂_comp, Iso.inv_hom_id, F.map₂_id,
    Category.id_comp]

/-- A pseudofunctor takes the action of a 2-endomorphism `z` of an identity 1-morphism on a
1-endomorphism `T` from the right to the action of the transported 2-endomorphism on the image
of `T`. -/
theorem map₂_rightUnitor_conj (F : Pseudofunctor B C) {a : B} (T : a ⟶ a) (z : 𝟙 a ⟶ 𝟙 a) :
    F.map₂ ((ρ_ T).inv ≫ T ◁ z ≫ (ρ_ T).hom) =
      (ρ_ (F.map T)).inv ≫ F.map T ◁ ((F.mapId a).inv ≫ F.map₂ z ≫ (F.mapId a).hom) ≫
        (ρ_ (F.map T)).hom := by
  have h : F.map₂ (T ◁ z) ≫ F.map₂ (ρ_ T).hom = F.map₂ (ρ_ T).hom ≫ (ρ_ (F.map T)).inv ≫
      F.map T ◁ ((F.mapId a).inv ≫ F.map₂ z ≫ (F.mapId a).hom) ≫ (ρ_ (F.map T)).hom := by
    simp [F.map₂_whisker_left, F.map₂_right_unitor]
  rw [F.map₂_comp, F.map₂_comp, h, ← Category.assoc, ← F.map₂_comp, Iso.inv_hom_id, F.map₂_id,
    Category.id_comp]

end Pseudofunctor

namespace Pseudofunctor

variable {C : Type u} [Bicategory.{w, v} C] {C' : Type u''} [Bicategory.{w'', v''} C']
  {M : Type u'} [Bicategory.{w', v'} M] {M' : Type u₃} [Bicategory.{w₃, v₃} M']

/-- In a square of pseudofunctors `ι`, `Ψ`, `Ψ'` and `F` that commutes up to an equivalence, a
1-endomorphism `t` that `ι` takes to a 1-morphism isomorphic to an identity goes under `Ψ`
and then `F` to a 1-morphism isomorphic to an identity. -/
def isoIdOfCompEquivalence (ι : Pseudofunctor C C') (Ψ : Pseudofunctor C M)
    (Ψ' : Pseudofunctor C' M') (F : Pseudofunctor M M') (e : ι.comp Ψ' ≌ Ψ.comp F) {a : C}
    (t : a ⟶ a) (s : ι.map t ≅ 𝟙 (ι.obj a)) : F.map (Ψ.map t) ≅ 𝟙 (F.obj (Ψ.obj a)) :=
  let c : e.inv.app a ≫ e.hom.app a ≅ 𝟙 (F.obj (Ψ.obj a)) :=
    { hom := e.counit.hom.as.app a
      inv := e.counit.inv.as.app a
      hom_inv_id := congrArg (fun m => m.as.app a) e.counit.hom_inv_id
      inv_hom_id := congrArg (fun m => m.as.app a) e.counit.inv_hom_id }
  (λ_ _).symm ≪≫ whiskerRightIso c.symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (e.hom.naturality t).symm ≪≫
    whiskerLeftIso _ (whiskerRightIso (Ψ'.map₂Iso s ≪≫ Ψ'.mapId _) _) ≪≫
    whiskerLeftIso _ (λ_ _) ≪≫ c

/-- In a square of pseudofunctors `ι`, `Ψ`, `Ψ'` and `F` that commutes up to an equivalence and
in which `F` is faithful on 2-morphisms, the image under `Ψ` of a 1-endomorphism `t` that `ι`
takes to a 1-morphism isomorphic to an identity commutes with the 2-endomorphisms of the
identity: whiskering `z` with `Ψ t` on the right and on the left gives, through the unit
constraints, the same 2-endomorphism of `Ψ t`. -/
theorem leftUnitor_conj_eq_rightUnitor_conj_of_comp_equivalence (ι : Pseudofunctor C C')
    (Ψ : Pseudofunctor C M) (Ψ' : Pseudofunctor C' M') (F : Pseudofunctor M M')
    (e : ι.comp Ψ' ≌ Ψ.comp F) (hF : ∀ x y : M, (F.mapFunctor x y).Faithful) {a : C}
    (t : a ⟶ a) (s : ι.map t ≅ 𝟙 (ι.obj a)) (z : 𝟙 (Ψ.obj a) ⟶ 𝟙 (Ψ.obj a)) :
    (λ_ (Ψ.map t)).inv ≫ z ▷ Ψ.map t ≫ (λ_ (Ψ.map t)).hom =
      (ρ_ (Ψ.map t)).inv ≫ Ψ.map t ◁ z ≫ (ρ_ (Ψ.map t)).hom := by
  apply (hF _ _).map_injective
  change F.map₂ _ = F.map₂ _
  rw [F.map₂_leftUnitor_conj, F.map₂_rightUnitor_conj]
  exact leftUnitor_conj_eq_rightUnitor_conj_of_iso (isoIdOfCompEquivalence ι Ψ Ψ' F e t s) _

end Pseudofunctor

namespace Bicategory

/-- The type with one element, the object of the bicategory `TwistBicat`. -/
structure TwistBicat : Type where

namespace TwistBicat

/-- The 1-morphisms of `TwistBicat`: integers. -/
structure Hom (a b : TwistBicat) : Type where
  /-- The integer. -/
  n : ℤ

/-- The translate of a rational sequence by `m`: its value at `i` is the value of the sequence
at `i + m`. -/
def tw (m : ℤ) (x : ℤ → ℚ) : ℤ → ℚ := fun i => x (i + m)

/-- The rational sequences that are 2-morphisms of `TwistBicat` from the integer `m` to the
integer `n`: all of them when `m = n` and only zero otherwise. -/
def homSub (m n : ℤ) : Submodule ℚ (ℤ → ℚ) where
  carrier := {x | m ≠ n → x = 0}
  add_mem' hx hy h := by rw [hx h, hy h, add_zero]
  zero_mem' _ := rfl
  smul_mem' r _ hx h := by rw [hx h, smul_zero]

namespace homSub

/-- The sequence `1` as a 2-morphism between equal integers. -/
def one (m n : ℤ) (h : m = n) : homSub m n :=
  ⟨1, fun hne => absurd h hne⟩

/-- The vertical composite of two 2-morphisms: the termwise product. -/
def comp {m n p : ℤ} (x : homSub m n) (y : homSub n p) : homSub m p :=
  ⟨x.1 * y.1, fun hne => by
    by_cases hmn : m = n
    · rw [y.2 fun hnp => hne (hmn.trans hnp), mul_zero]
    · rw [x.2 hmn, zero_mul]⟩

/-- Whiskering on the left by the integer `k`: the translate of the sequence by `k`. -/
def whiskerLeft (k : ℤ) {m n : ℤ} (x : homSub m n) : homSub (k + m) (k + n) :=
  ⟨tw k x.1, fun hne => by
    rw [x.2 fun hmn => hne (congrArg (k + ·) hmn)]
    rfl⟩

/-- Whiskering on the right by the integer `k`: the same sequence. -/
def whiskerRight {m n : ℤ} (x : homSub m n) (k : ℤ) : homSub (m + k) (n + k) :=
  ⟨x.1, fun hne => x.2 fun hmn => hne (congrArg (· + k) hmn)⟩

end homSub

/-- The category of 1-morphisms of `TwistBicat`: the morphisms from an integer to itself are
the rational sequences, multiplied termwise, and there is only the zero morphism between two
different integers. -/
instance homCategory (a b : TwistBicat) : Category (Hom a b) where
  Hom f g := homSub f.n g.n
  id f := homSub.one f.n f.n rfl
  comp x y := homSub.comp x y
  id_comp x := Subtype.ext (one_mul x.1)
  comp_id x := Subtype.ext (mul_one x.1)
  assoc x y z := Subtype.ext (mul_assoc x.1 y.1 z.1)

/-- The sequence `1` as an isomorphism between two 1-morphisms of `TwistBicat` with the same
integer. -/
def oneIso {a b : TwistBicat} (f g : Hom a b) (h : f.n = g.n) : f ≅ g where
  hom := homSub.one f.n g.n h
  inv := homSub.one g.n f.n h.symm
  hom_inv_id := Subtype.ext (mul_one (1 : ℤ → ℚ))
  inv_hom_id := Subtype.ext (mul_one (1 : ℤ → ℚ))

/-- The bicategory `TwistBicat`: one object, the integers as 1-morphisms, composed by
addition, and the rational sequences as 2-morphisms from an integer to itself.  Whiskering on
the left by `m` translates a sequence by `m`, whiskering on the right does nothing, and the
constraints are the sequence `1`. -/
instance bicategory : Bicategory.{0, 0} TwistBicat where
  Hom a b := Hom a b
  id _ := ⟨0⟩
  comp f g := ⟨f.n + g.n⟩
  homCategory a b := TwistBicat.homCategory a b
  whiskerLeft f _ _ η := homSub.whiskerLeft f.n η
  whiskerRight η h := homSub.whiskerRight η h.n
  associator f g h := oneIso _ _ (add_assoc f.n g.n h.n)
  leftUnitor f := oneIso _ _ (zero_add f.n)
  rightUnitor f := oneIso _ _ (add_zero f.n)
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft η := Subtype.ext (funext fun i => by
    change Subtype.val η (i + 0) = 1 * (Subtype.val η i * 1)
    rw [add_zero, mul_one, one_mul])
  comp_whiskerLeft f g _ _ η := Subtype.ext (funext fun i => by
    change Subtype.val η (i + (f.n + g.n)) = 1 * (Subtype.val η (i + f.n + g.n) * 1)
    rw [add_assoc, mul_one, one_mul])
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id η := Subtype.ext (funext fun i => by
    change Subtype.val η i = 1 * (Subtype.val η i * 1)
    rw [mul_one, one_mul])
  whiskerRight_comp η _ _ := Subtype.ext (funext fun i => by
    change Subtype.val η i = 1 * (Subtype.val η i * 1)
    rw [mul_one, one_mul])
  whisker_assoc f _ _ η _ := Subtype.ext (funext fun i => by
    change Subtype.val η (i + f.n) = 1 * (Subtype.val η (i + f.n) * 1)
    rw [mul_one, one_mul])
  whisker_exchange {_ _ _ f g _ _} η θ := Subtype.ext (by
    change tw f.n (Subtype.val θ) * Subtype.val η = Subtype.val η * tw g.n (Subtype.val θ)
    by_cases hfg : f.n = g.n
    · rw [congrArg (fun m => tw m (Subtype.val θ)) hfg, mul_comm]
    · rw [Subtype.property η hfg, mul_zero, zero_mul])
  pentagon _ _ _ _ := Subtype.ext (funext fun _ => by
    change (1 : ℚ) * (1 * 1) = 1 * 1
    simp only [mul_one])
  triangle _ _ := Subtype.ext (funext fun _ => by
    change (1 : ℚ) * 1 = 1
    rw [mul_one])

/-- The object of `TwistBicat`. -/
def star : TwistBicat :=
  ⟨⟩

/-- The integer `n` as a 1-morphism of `TwistBicat`. -/
def mor (n : ℤ) : star ⟶ star :=
  Hom.mk n

/-- A rational sequence as a 2-endomorphism of the integer `n` in `TwistBicat`. -/
def cell (n : ℤ) (x : ℤ → ℚ) : mor n ⟶ mor n :=
  (⟨x, fun h => absurd rfl h⟩ : homSub n n)

/-- The categories of 1-morphisms of `TwistBicat` are preadditive. -/
instance homPreadditive (a b : TwistBicat) : Preadditive (a ⟶ b) where
  homGroup f g := (inferInstance : AddCommGroup (homSub (Hom.n f) (Hom.n g)))
  add_comp _ _ _ x y z := Subtype.ext (add_mul (Subtype.val x) (Subtype.val y) (Subtype.val z))
  comp_add _ _ _ x y z := Subtype.ext (mul_add (Subtype.val x) (Subtype.val y) (Subtype.val z))

/-- The categories of 1-morphisms of `TwistBicat` are linear over the rational numbers. -/
instance homLinear (a b : TwistBicat) : Linear ℚ (a ⟶ b) where
  homModule f g := (inferInstance : Module ℚ (homSub (Hom.n f) (Hom.n g)))
  smul_comp _ _ _ r x y := Subtype.ext (smul_mul_assoc r (Subtype.val x) (Subtype.val y))
  comp_smul _ _ _ x r y := Subtype.ext (mul_smul_comm r (Subtype.val x) (Subtype.val y))

section OfDegreeZero

attribute [local instance] ShiftBicat.trivialGrading

/-- The homogeneous parts of the translation closure of the bicategory of the shifted copies of
the rational numbers, all of whose 2-morphisms have degree zero, are closed under the
rational scalars. -/
theorem smul_mem_translated_deg {a b : Translated (ShiftBicat ℚ 0)} {f g : a ⟶ b} {n : ℤ} (r : ℚ)
    {x : f ⟶ g} (hx : x ∈ (Translated.grading (B := ShiftBicat ℚ 0)).deg f g n) :
    r • x ∈ (Translated.grading (B := ShiftBicat ℚ 0)).deg f g n :=
  ShiftBicat.smul_mem_trivialGrading_deg (a := a.as) (b := b.as) (f := f.1) (g := g.1) r hx

/-- The pseudofunctor to `TwistBicat` from the part of degree zero of the translation closure
of the bicategory of the shifted copies of the rational numbers, all of whose 2-morphisms have
degree zero: it takes the shifted 1-morphism `f{t}` to the integer `t` and a rational number
to the constant sequence. -/
noncomputable def ofDegreeZero :
    Pseudofunctor (DegreeZero (Translated.grading (B := ShiftBicat ℚ 0))) TwistBicat where
  obj _ := star
  map f := Hom.mk (DegreeZero.Hom.hom f : Translated.Hom _ _).2
  map₂ {_ _ f g} η := (⟨fun _ => (Subtype.val η : ℚ), fun h => funext fun _ =>
    (GradedModule.mem_trivialGrading_of_ne (by
      rw [zero_add]
      exact sub_ne_zero.2 h)).1 (Subtype.property η)⟩ :
      homSub (DegreeZero.Hom.hom f : Translated.Hom _ _).2
        (DegreeZero.Hom.hom g : Translated.Hom _ _).2)
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left _ _ _ η := Subtype.ext (funext fun _ => by
    change (Subtype.val η : ℚ) = 1 * ((Subtype.val η : ℚ) * 1)
    rw [mul_one, one_mul])
  map₂_whisker_right η _ := Subtype.ext (funext fun _ => by
    change (Subtype.val η : ℚ) = 1 * ((Subtype.val η : ℚ) * 1)
    rw [mul_one, one_mul])
  map₂_associator _ _ _ := Subtype.ext (funext fun _ => by
    change (1 : ℚ) = 1 * (1 * (1 * (1 * 1)))
    simp only [mul_one])
  map₂_left_unitor _ := Subtype.ext (funext fun _ => by
    change (1 : ℚ) = 1 * (1 * 1)
    simp only [mul_one])
  map₂_right_unitor _ := Subtype.ext (funext fun _ => by
    change (1 : ℚ) = 1 * (1 * 1)
    simp only [mul_one])

/-- The pseudofunctor `ofDegreeZero` is additive and linear over the rational numbers on the
2-morphisms. -/
theorem ofDegreeZero_locallyLinear :
    letI := DegreeZero.homLinear (k := ℚ) (G := Translated.grading (B := ShiftBicat ℚ 0))
      smul_mem_translated_deg
    ofDegreeZero.LocallyLinear ℚ :=
  letI := DegreeZero.homLinear (k := ℚ) (G := Translated.grading (B := ShiftBicat ℚ 0))
    smul_mem_translated_deg
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

end OfDegreeZero

/-- The sequence with the value `1` at `0` and `0` elsewhere, a 2-endomorphism of the identity
1-morphism of `TwistBicat`. -/
def delta : 𝟙 star ⟶ 𝟙 star :=
  cell 0 fun i => if i = 0 then 1 else 0

/-- In `TwistBicat` the 1-morphism `1` does not commute with the 2-endomorphism `delta` of the
identity: whiskered on the right it is `delta`, and whiskered on the left it is the translate
of `delta`. -/
theorem leftUnitor_conj_delta_ne :
    (λ_ (mor 1)).inv ≫ delta ▷ mor 1 ≫ (λ_ (mor 1)).hom ≠
      (ρ_ (mor 1)).inv ≫ mor 1 ◁ delta ≫ (ρ_ (mor 1)).hom := by
  intro h
  have h1 := congrFun (congrArg Subtype.val h) 0
  change (1 : ℚ) * ((if (0 : ℤ) = 0 then 1 else 0) * 1) =
    1 * ((if (0 : ℤ) + 1 = 0 then 1 else 0) * 1) at h1
  norm_num at h1

end TwistBicat

end Bicategory

end CategoryTheory
