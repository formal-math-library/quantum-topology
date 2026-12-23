/-
Tests for Hamiltonian reduction.
-/
import Canon.CategoryTheory.Monoidal.AlgebraObject.CoendAlgebra.Sanity
import Canon.CategoryTheory.Monoidal.AlgebraObject.HamiltonianReduction
import Canon.CategoryTheory.Monoidal.AlgebraObject.QuantumMomentMap.Sanity
import Canon.CategoryTheory.Monoidal.AlgebraObject.ReflectionEquationAlgebra.Sanity
import Canon.Lemmas.Checks.NoncentralMoment
import Canon.Lemmas.CoendAlgebra.InvariantProduct
import Canon.Lemmas.CategoryTheory.MonoidBimodules
import Canon.Lemmas.PrTensor.TwistedRep
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.CategoryTheory.Monoidal.Internal.Module

/-!
# Tests for Hamiltonian reduction

* In sets, for monoids `B` and `C` over the trivial one, the reduction is `B × C` and the
  product of `(b, c)` and `(b', c')` is `(b b', c' c)`; in a free monoid this differs from the
  other order.
* A monoid reduced along its identity collapses to the other one.
* The class of the units is the unit of the product of invariants and of every reduction.
* The endomorphisms of the unit object of a linear monoidal category are the reduction of the
  trivial algebras; those of the zero space are not, and such a reduction commutes.
* An algebra reduced along its identity at a character is the scalars: polynomials at the value
  at `0` give the rationals, and not the polynomials.
* In representations of the group with two elements the functions on it reduce to the constants,
  and the matrices reduced along the diagonal ones to the scalars: the left ideal of a moment map
  with invariants, where the two-sided ideal would give zero.
* With trivial first algebra the reduction is the opposite of the second one.
* A quotient of `B` by `B φ(ker χ)` is the reduction of `B` along `φ` at the character `χ`.
* The reduction of an algebra `B` over the trivial one with trivial second algebra is `B`: in
  modules over a commutative ring every algebra, with its own product, is such a reduction.
* Along two quantum moment maps out of a coend algebra any two invariants have exactly one
  product; with a braided opposite on the right it is that of the braided tensor product.  A
  coend algebra whose identity is a quantum moment map reduces along it and a counit
  to the endomorphisms of the unit object; in vector spaces every algebra is the Hamiltonian
  reduction of itself along the coend algebra `k`, and zero is not the reduction of `k`.
* There the reduction with second algebra `C` is the opposite of `C`, which for the algebra of a
  quiver with two arrows out of one vertex is not `C`.
* For the representations of a finite group `G`, with coend algebra the functions on `G`, the
  functions on `G × G` reduced along the first projection at the counit are the constants: the
  invariants of the quotient by `B φ(ker ε)`, the functions on `G`.
* Along a map of algebras that is no quantum moment map there is no Hamiltonian reduction, even if
  the invariants form an algebra: functions that act on matrices through diagonal ones.
-/

namespace HamiltonianReductionSanity

universe v u w

open CategoryTheory Limits MonoidalCategory MonObj
open MonoidBimodules

noncomputable section

section General

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] {R B C : Mon 𝒞}

/-- The restricted bimodules have the algebras as objects and their products as outer
actions. -/
theorem restrict_actions (φ : R ⟶ B) (ψ : R ⟶ C) :
    ((Bimod.restrictRight φ).X = B.X ∧ (Bimod.restrictRight φ).actLeft = μ[B.X]) ∧
      (Bimod.restrictLeft ψ).X = C.X ∧ (Bimod.restrictLeft ψ).actRight = μ[C.X] :=
  ⟨⟨rfl, rfl⟩, rfl, rfl⟩

variable [HasCoequalizers 𝒞] [∀ X : 𝒞, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : 𝒞, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The class of the units is a right unit for the product of invariants. -/
theorem isInvariantProduct_one (φ : R ⟶ B) (ψ : R ⟶ C) (f : 𝟙_ 𝒞 ⟶ (Bimod.relTensor φ ψ).X) :
    Bimod.IsInvariantProduct φ ψ f (Bimod.relTensorOne φ ψ) f :=
  ⟨𝟙 _, Category.comp_id _, Category.comp_id _⟩

/-- The unit of a reduction is the class of the units. -/
theorem one_of_isInvariantAlgebra {k : Type w} [CommSemiring k] [Preadditive 𝒞] [Linear k 𝒞]
    {𝔸 : Type*} [Semiring 𝔸] [Algebra k 𝔸] {φ : R ⟶ B} {ψ : R ⟶ C}
    (h : Bimod.IsInvariantAlgebra k 𝔸 φ ψ) :
    ∃ e : 𝔸 ≃ₗ[k] (𝟙_ 𝒞 ⟶ (Bimod.relTensor φ ψ).X),
      e 1 = Bimod.relTensorOne φ ψ ∧ ∀ (a b : 𝔸) (h : 𝟙_ 𝒞 ⟶ (Bimod.relTensor φ ψ).X),
        Bimod.IsInvariantProduct φ ψ (e a) (e b) h ↔ h = e (a * b) := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, ?_, he⟩
  obtain ⟨a, ha⟩ := e.surjective (Bimod.relTensorOne φ ψ)
  have h₁ := (he 1 a (e 1)).1 (by rw [ha]; exact isInvariantProduct_one φ ψ (e 1))
  rw [_root_.one_mul] at h₁
  rw [h₁, ha]

end General

section Sets

attribute [local instance] preservesColimits_tensorRight

variable {R B C : Type} [Monoid R] [Monoid B] [Monoid C]

/-- The class of a pair in a reduction of monoids in sets. -/
abbrev cls (φ : R →* B) (ψ : R →* C) (b : B) (c : C) :
    (Bimod.relTensor (monHom φ) (monHom ψ)).X :=
  tensorClass (Bimod.restrictRight (monHom φ)) (Bimod.restrictLeft (monHom ψ)) (b, c)

/-- The invariant with value the class of a pair. -/
abbrev invariant (φ : R →* B) (ψ : R →* C) (b : B) (c : C) :
    𝟙_ (Type) ⟶ (Bimod.relTensor (monHom φ) (monHom ψ)).X :=
  ↾fun _ => cls φ ψ b c

/-- In sets the class of the units is the class of `(1, 1)`. -/
theorem relTensorOne_eq (φ : R →* B) (ψ : R →* C) :
    Bimod.relTensorOne (monHom φ) (monHom ψ) = invariant φ ψ 1 1 :=
  rfl

/-- In sets the classes satisfy `(b φ(r), c) = (b, ψ(r) c)`. -/
theorem cls_balanced (φ : R →* B) (ψ : R →* C) (b : B) (r : R) (c : C) :
    cls φ ψ (b * φ r) c = cls φ ψ b (ψ r * c) :=
  tensorClass_balanced (Bimod.restrictRight (monHom φ)) (Bimod.restrictLeft (monHom ψ)) b r c

/-- A monoid reduced along its identity collapses: the class of `(b, c)` is that of
`(1, ψ(b) c)`, and `(b, c) ↦ ψ(b) c` separates the classes. -/
theorem cls_id_iff (ψ : B →* C) (b b' : B) (c c' : C) :
    cls (MonoidHom.id B) ψ b c = cls (MonoidHom.id B) ψ b' c' ↔ ψ b * c = ψ b' * c' := by
  have h : ∀ (b : B) (c : C), cls (MonoidHom.id B) ψ b c =
      cls (MonoidHom.id B) ψ 1 (ψ b * c) := fun b c => by
    rw [← cls_balanced (MonoidHom.id B) ψ 1 b c, MonoidHom.id_apply, _root_.one_mul]
  obtain ⟨d, hd⟩ := exists_desc (Bimod.restrictRight (monHom (MonoidHom.id B)))
    (Bimod.restrictLeft (monHom ψ)) (fun p : B × C => ψ p.1 * p.2)
    (fun (x : B) (r : B) (y : C) => by
      change ψ (x * r) * y = ψ x * (ψ r * y)
      rw [map_mul, _root_.mul_assoc])
  refine ⟨fun e => ((hd (b, c)).symm.trans (congrArg d e)).trans (hd (b', c')), fun e => ?_⟩
  rw [h b c, h b' c', e]

/-- Over the trivial monoid the classes of different pairs differ. -/
theorem cls_injective {b b' : B} {c c' : C}
    (h : cls (1 : PUnit.{1} →* B) (1 : PUnit.{1} →* C) b c =
      cls (1 : PUnit.{1} →* B) (1 : PUnit.{1} →* C) b' c') :
    b = b' ∧ c = c' := by
  obtain ⟨d, hd⟩ := exists_desc (Bimod.restrictRight (monHom (1 : PUnit.{1} →* B)))
    (Bimod.restrictLeft (monHom (1 : PUnit.{1} →* C))) (fun p : B × C => p)
    (fun (x : B) (r : PUnit.{1}) (y : C) => by
      change ((x * 1, y) : B × C) = (x, 1 * y)
      rw [_root_.mul_one, _root_.one_mul])
  exact Prod.mk.inj (((hd (b, c)).symm.trans (congrArg d h)).trans (hd (b', c')))

/-- Over the trivial monoid the product of the invariants `(b, c)` and `(b', c')` is the
invariant `(b b', c' c)`, and no other. -/
theorem isInvariantProduct_iff (b b' : B) (c c' : C)
    (h : 𝟙_ (Type) ⟶ (Bimod.relTensor (monHom (1 : PUnit.{1} →* B))
      (monHom (1 : PUnit.{1} →* C))).X) :
    Bimod.IsInvariantProduct _ _ (invariant 1 1 b c) (invariant 1 1 b' c') h ↔
      h = invariant 1 1 (b * b') (c' * c) := by
  let P := Bimod.restrictRight (monHom (1 : PUnit.{1} →* B))
  let Q := Bimod.restrictLeft (monHom (1 : PUnit.{1} →* C))
  constructor
  · rintro ⟨e, h₁, h₂⟩
    rw [← h₂]
    ext ⟨⟩
    have he : e.hom (cls 1 1 (1 : B) (1 : C)) = cls 1 1 b' c' :=
      congrArg (fun f : 𝟙_ (Type) ⟶ (Bimod.relTensor (monHom (1 : PUnit.{1} →* B))
        (monHom (1 : PUnit.{1} →* C))).X => f PUnit.unit) h₁
    have hb : (P.tensorBimod Q).actLeft (b, cls 1 1 (1 : B) c) = cls 1 1 b c :=
      (actLeft_tensorClass P Q b (1 : B) c).trans
        (congrArg (fun z : B => cls 1 1 z c) (_root_.mul_one b))
    have hc : (P.tensorBimod Q).actRight (cls 1 1 (1 : B) (1 : C), c) = cls 1 1 (1 : B) c :=
      (actRight_tensorClass P Q (1 : B) (1 : C) c).trans
        (congrArg (fun z : C => cls 1 1 (1 : B) z) (_root_.one_mul c))
    change e.hom (cls 1 1 b c) = cls 1 1 (b * b') (c' * c)
    rw [← hb, ← hc]
    refine (hom_actLeft e b _).trans ?_
    refine (congrArg (fun z => (P.tensorBimod Q).actLeft (b, z))
      ((hom_actRight e _ c).trans ((congrArg (fun z => (P.tensorBimod Q).actRight (z, c)) he).trans
        (actRight_tensorClass P Q b' c' c)))).trans ?_
    exact actLeft_tensorClass P Q b b' (c' * c : C)
  · rintro rfl
    let f : P ⟶ P :=
      { hom := ↾fun x : B => x * b'
        left_act_hom := by ext ⟨x, y⟩; exact _root_.mul_assoc x y b'
        right_act_hom := by
          ext ⟨(x : B), y⟩
          change x * 1 * b' = x * b' * 1
          simp }
    let g : Q ⟶ Q :=
      { hom := ↾fun y : C => c' * y
        left_act_hom := by
          ext ⟨x, (y : C)⟩
          change c' * (1 * y) = 1 * (c' * y)
          simp
        right_act_hom := by ext ⟨x, y⟩; exact (_root_.mul_assoc c' x y).symm }
    have hfg : ∀ (x : B) (y : C), (Bimod.whiskerRight f Q ≫ Bimod.whiskerLeft P g).hom
        (cls 1 1 x y) = cls 1 1 (x * b') (c' * y) := fun x y =>
      (congrArg (Bimod.whiskerLeft P g).hom (whiskerRight_tensorClass f Q x y)).trans
        (whiskerLeft_tensorClass P g (x * b' : B) y)
    refine ⟨Bimod.whiskerRight f Q ≫ Bimod.whiskerLeft P g, ?_, ?_⟩
    · ext ⟨⟩
      refine (hfg 1 1).trans ?_
      change cls 1 1 ((1 : B) * b') (c' * (1 : C)) = cls 1 1 b' c'
      rw [_root_.one_mul, _root_.mul_one]
    · ext ⟨⟩
      exact hfg b c

/-- In the reduction of the free monoid on two letters `x`, `y` over the trivial monoid the
product of `x` and `y` is `x y`, and not `y x`. -/
theorem isInvariantProduct_freeMonoid (x y : Bool) (hxy : x ≠ y) :
    let w : FreeMonoid Bool → (𝟙_ (Type) ⟶ (Bimod.relTensor
        (monHom (1 : PUnit.{1} →* FreeMonoid Bool)) (monHom (1 : PUnit.{1} →* PUnit.{1}))).X) :=
      fun m => invariant 1 1 m PUnit.unit
    Bimod.IsInvariantProduct _ _ (w (.of x)) (w (.of y)) (w (.of x * .of y)) ∧
      ¬ Bimod.IsInvariantProduct _ _ (w (.of x)) (w (.of y)) (w (.of y * .of x)) := by
  refine ⟨(isInvariantProduct_iff _ _ _ _ _).2 rfl, fun h => hxy.symm ?_⟩
  have h' := (cls_injective (congrArg (fun f : 𝟙_ (Type) ⟶ (Bimod.relTensor
      (monHom (1 : PUnit.{1} →* FreeMonoid Bool)) (monHom (1 : PUnit.{1} →* PUnit.{1}))).X =>
        f PUnit.unit) ((isInvariantProduct_iff _ _ _ _ _).1 h))).1
  exact (List.cons.inj (congrArg FreeMonoid.toList h')).1

end Sets

section Linear

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] [HasCoequalizers 𝒞]
  [∀ X : 𝒞, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : 𝒞, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- In the reduction of the trivial algebras the class of the units is an isomorphism. -/
theorem isIso_relTensorOne_trivial :
    IsIso (Bimod.relTensorOne (𝟙 (Mon.trivial 𝒞)) (𝟙 (Mon.trivial 𝒞))) := by
  have : IsIso (coequalizer.π ((Bimod.restrictRight (𝟙 (Mon.trivial 𝒞))).actRight ▷
        (Bimod.restrictLeft (𝟙 (Mon.trivial 𝒞))).X)
      ((α_ _ _ _).hom ≫ (Bimod.restrictRight (𝟙 (Mon.trivial 𝒞))).X ◁
        (Bimod.restrictLeft (𝟙 (Mon.trivial 𝒞))).actLeft)) := by
    refine coequalizer.π_of_eq ?_
    simp [Bimod.restrictRight, Bimod.restrictLeft, Mon.trivial]
    monoidal
  exact @IsIso.comp_isIso 𝒞 _ _ _ _ _ _ inferInstance
    (@IsIso.comp_isIso 𝒞 _ _ _ _ (𝟙 (𝟙_ 𝒞) ⊗ₘ 𝟙 (𝟙_ 𝒞)) _ inferInstance this)

/-- An endomorphism of the unit object as an endomorphism of a bimodule whose right algebra is
trivial. -/
def scalarEnd {B : Mon 𝒞} (P : Bimod B (Mon.trivial 𝒞)) (g : 𝟙_ 𝒞 ⟶ 𝟙_ 𝒞) : P ⟶ P where
  hom := (ρ_ P.X).inv ≫ P.X ◁ g ≫ (ρ_ P.X).hom
  left_act_hom := by
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
    simp
  right_act_hom := by
    have h : P.actRight = (ρ_ P.X).hom :=
      ((Category.id_comp _).symm.trans (congrArg (· ≫ P.actRight) (whiskerLeft_id _ _).symm)).trans
        P.actRight_one
    rw [h]
    exact (rightUnitor_naturality _).symm

theorem comp_scalarEnd {B : Mon 𝒞} (P : Bimod B (Mon.trivial 𝒞)) (g : 𝟙_ 𝒞 ⟶ 𝟙_ 𝒞)
    (x : 𝟙_ 𝒞 ⟶ P.X) : x ≫ (scalarEnd P g).hom = g ≫ x := by
  change x ≫ (ρ_ P.X).inv ≫ P.X ◁ g ≫ (ρ_ P.X).hom = g ≫ x
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
  simp [unitors_equal, unitors_inv_equal]

/-- Where the second algebra is trivial and the class of the units is an isomorphism, the
endomorphisms of the unit object are the reduction. -/
theorem isInvariantAlgebra_of_isIso (k : Type w) [CommSemiring k] [Preadditive 𝒞]
    [Linear k 𝒞] {R B : Mon 𝒞} (φ : R ⟶ B) (ψ : R ⟶ Mon.trivial 𝒞)
    [IsIso (Bimod.relTensorOne φ ψ)] :
    Bimod.IsInvariantAlgebra k (End (𝟙_ 𝒞))ᵐᵒᵖ φ ψ := by
  let u := asIso (Bimod.relTensorOne φ ψ)
  let L := (MulOpposite.opLinearEquiv k).symm.trans (Linear.homCongr k (Iso.refl (𝟙_ 𝒞)) u)
  have hL : ∀ x : (End (𝟙_ 𝒞))ᵐᵒᵖ, L x = x.unop ≫ u.hom := fun x =>
    congrArg (fun z => z ≫ u.hom) (Category.id_comp x.unop)
  refine ⟨L, fun f g h => ?_⟩
  rw [hL, hL, hL]
  constructor
  · rintro ⟨e, h₁, h₂⟩
    rw [← h₂, MulOpposite.unop_mul, End.mul_def, Category.assoc, Category.assoc]
    exact congrArg (f.unop ≫ ·) h₁
  · rintro rfl
    refine ⟨scalarEnd (Bimod.relTensor φ ψ) g.unop, comp_scalarEnd _ _ _, ?_⟩
    rw [MulOpposite.unop_mul, End.mul_def, Category.assoc, Category.assoc]
    exact congrArg (f.unop ≫ ·) (comp_scalarEnd _ _ _)

/-- The endomorphisms of the unit object of a linear monoidal category are the reduction of
the trivial algebras. -/
theorem isInvariantAlgebra_unit (k : Type w) [CommSemiring k] [Preadditive 𝒞] [Linear k 𝒞] :
    Bimod.IsInvariantAlgebra k (End (𝟙_ 𝒞))ᵐᵒᵖ (𝟙 (Mon.trivial 𝒞)) (𝟙 (Mon.trivial 𝒞)) := by
  have := isIso_relTensorOne_trivial (𝒞 := 𝒞)
  exact isInvariantAlgebra_of_isIso k _ _

omit [HasCoequalizers 𝒞] [∀ X : 𝒞, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : 𝒞, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- A multiplicative map to the unit object equalizes the two maps of the reduction. -/
theorem character_balanced {R : Mon 𝒞} (c : R.X ⟶ 𝟙_ 𝒞)
    (hμ : μ[R.X] ≫ c = (c ⊗ₘ c) ≫ (λ_ (𝟙_ 𝒞)).hom) :
    (R.X ◁ 𝟙 R.X ≫ μ[R.X]) ▷ 𝟙_ 𝒞 ≫ c ▷ 𝟙_ 𝒞 ≫ (λ_ (𝟙_ 𝒞)).hom =
      ((α_ R.X R.X (𝟙_ 𝒞)).hom ≫ R.X ◁ (c ▷ 𝟙_ 𝒞 ≫ (λ_ (𝟙_ 𝒞)).hom)) ≫ c ▷ 𝟙_ 𝒞 ≫
        (λ_ (𝟙_ 𝒞)).hom := by
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, ← comp_whiskerRight_assoc, hμ,
    MonoidalCategory.tensorHom_def']
  simp [whisker_exchange_assoc, unitors_equal]

omit [HasCoequalizers 𝒞] [∀ X : 𝒞, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : 𝒞, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- A map equalized by those two maps sees a class only through the map to the unit object. -/
theorem character_collapse {R : Mon 𝒞} (c : R.X ⟶ 𝟙_ 𝒞) {Z : 𝒞} (p : R.X ⊗ 𝟙_ 𝒞 ⟶ Z)
    (hp : (R.X ◁ 𝟙 R.X ≫ μ[R.X]) ▷ 𝟙_ 𝒞 ≫ p =
      ((α_ R.X R.X (𝟙_ 𝒞)).hom ≫ R.X ◁ (c ▷ 𝟙_ 𝒞 ≫ (λ_ (𝟙_ 𝒞)).hom)) ≫ p) :
    (c ▷ 𝟙_ 𝒞 ≫ (λ_ (𝟙_ 𝒞)).hom) ≫ ((λ_ (𝟙_ 𝒞)).inv ≫ η[R.X] ▷ 𝟙_ 𝒞) ≫ p = p := by
  have hr := congrArg (fun z => ((λ_ R.X).inv ≫ η[R.X] ▷ R.X) ▷ 𝟙_ 𝒞 ≫ z) hp
  simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp] at hr
  rw [← comp_whiskerRight_assoc, Category.assoc, MonObj.one_mul, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp] at hr
  refine Eq.trans ?_ hr.symm
  simp only [← Category.assoc]
  congr 1
  simp [← whisker_exchange, unitors_equal, unitors_inv_equal]

/-- An algebra reduced along its identity at a character collapses to the unit object: every
class `r ⊗ 1` is the class of `χ(r)`. -/
theorem isIso_relTensorOne_character {R : Mon 𝒞} (χ : R ⟶ Mon.trivial 𝒞) :
    IsIso (Bimod.relTensorOne (𝟙 R) χ) := by
  let P := Bimod.restrictRight (𝟙 R)
  let Q := Bimod.restrictLeft χ
  let c : R.X ⟶ 𝟙_ 𝒞 := χ.hom
  have hμ : μ[R.X] ≫ c = (c ⊗ₘ c) ≫ (λ_ (𝟙_ 𝒞)).hom := IsMonHom.mul_hom χ.hom
  have h1 : η[R.X] ≫ c = 𝟙 _ := IsMonHom.one_hom χ.hom
  let d : (Bimod.relTensor (𝟙 R) χ).X ⟶ 𝟙_ 𝒞 :=
    coequalizer.desc (c ▷ 𝟙_ 𝒞 ≫ (λ_ (𝟙_ 𝒞)).hom) (character_balanced c hμ)
  let π' : R.X ⊗ 𝟙_ 𝒞 ⟶ (Bimod.relTensor (𝟙 R) χ).X :=
    coequalizer.π (P.actRight ▷ Q.X) ((α_ _ _ _).hom ≫ P.X ◁ Q.actLeft)
  have hd : π' ≫ d = c ▷ 𝟙_ 𝒞 ≫ (λ_ (𝟙_ 𝒞)).hom := coequalizer.π_desc _ _
  have hc := character_collapse c π'
    (coequalizer.condition (P.actRight ▷ Q.X) ((α_ _ _ _).hom ≫ P.X ◁ Q.actLeft))
  have ho : Bimod.relTensorOne (𝟙 R) χ = ((λ_ (𝟙_ 𝒞)).inv ≫ η[R.X] ▷ 𝟙_ 𝒞) ≫ π' := by
    rw [Category.assoc, ← tensorHom_id]
    rfl
  refine ⟨d, ?_, coequalizer.hom_ext ?_⟩
  · refine (congrArg (· ≫ d) ho).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hd).trans ?_))
    rw [Category.assoc, ← comp_whiskerRight_assoc, h1, id_whiskerRight, Category.id_comp,
      Iso.inv_hom_id]
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Bimod.relTensorOne (𝟙 R) χ) hd).trans
      ((congrArg (_ ≫ ·) ho).trans (hc.trans (Category.comp_id _).symm)))

/-- A character of an algebra reduces it, along its identity, to the endomorphisms of the unit
object. -/
theorem isInvariantAlgebra_character (k : Type w) [CommSemiring k] [Preadditive 𝒞]
    [Linear k 𝒞] {R : Mon 𝒞} (χ : R ⟶ Mon.trivial 𝒞) :
    Bimod.IsInvariantAlgebra k (End (𝟙_ 𝒞))ᵐᵒᵖ (𝟙 R) χ := by
  have := isIso_relTensorOne_character χ
  exact isInvariantAlgebra_of_isIso k _ _

/-- The reduction of the trivial algebras is commutative. -/
theorem mul_comm_of_isInvariantAlgebra_trivial (k : Type w) [CommSemiring k] [Preadditive 𝒞]
    [Linear k 𝒞] {𝔸 : Type*} [Semiring 𝔸] [Algebra k 𝔸]
    (h : Bimod.IsInvariantAlgebra k 𝔸 (𝟙 (Mon.trivial 𝒞)) (𝟙 (Mon.trivial 𝒞))) (a b : 𝔸) :
    a * b = b * a := by
  obtain ⟨e, he⟩ := h
  have := isIso_relTensorOne_trivial (𝒞 := 𝒞)
  let u := asIso (Bimod.relTensorOne (𝟙 (Mon.trivial 𝒞)) (𝟙 (Mon.trivial 𝒞)))
  have key : ∀ a b : 𝔸, e a ≫ u.inv ≫ e b = e (a * b) := fun a b =>
    (he a b _).1 ⟨endOfUnit _ (u.inv ≫ e b), u.hom_inv_id_assoc _, rfl⟩
  refine e.injective ?_
  rw [← key a b, ← key b a, ← cancel_mono u.inv]
  simp only [Category.assoc]
  rw [← Category.assoc, unit_end_comm (e a ≫ u.inv) (e b ≫ u.inv)]
  exact Category.assoc _ _ _

end Linear

attribute [local instance] preservesColimits_tensorRight in
/-- The rational vector space `ℚ` has the endomorphisms of the reduction of the trivial
algebras, and the zero space does not. -/
theorem isInvariantAlgebra_rat :
    Bimod.IsInvariantAlgebra ℚ (End (𝟙_ (ModuleCat.{0} ℚ)))ᵐᵒᵖ
        (𝟙 (Mon.trivial (ModuleCat.{0} ℚ))) (𝟙 (Mon.trivial (ModuleCat.{0} ℚ))) ∧
      ¬ Bimod.IsInvariantAlgebra ℚ (End (ModuleCat.of ℚ PUnit.{1}))ᵐᵒᵖ
        (𝟙 (Mon.trivial (ModuleCat.{0} ℚ))) (𝟙 (Mon.trivial (ModuleCat.{0} ℚ))) := by
  refine ⟨isInvariantAlgebra_unit ℚ, fun ⟨e, _⟩ => ?_⟩
  obtain ⟨e', -⟩ := isInvariantAlgebra_unit (𝒞 := ModuleCat.{0} ℚ) ℚ
  have h := (e'.trans e.symm).injective (a₁ := 1) (a₂ := 0) (MulOpposite.unop_injective
    ((ModuleCat.isZero_of_subsingleton (ModuleCat.of ℚ PUnit.{1})).eq_of_src _ _))
  exact one_ne_zero (α := ℚ)
    (congrArg (fun f : (End (𝟙_ (ModuleCat.{0} ℚ)))ᵐᵒᵖ => f.unop.hom (1 : ℚ)) h)

section Trivial

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] [HasCoequalizers 𝒞]
  [∀ X : 𝒞, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : 𝒞, PreservesColimitsOfSize.{0, 0} (tensorRight X)] (B : Mon 𝒞)

/-- The map of algebras out of the trivial one. -/
abbrev unitHom : Mon.trivial 𝒞 ⟶ B := default

/-- The map `b ↦ b ⊗ 1` to the reduction of `B` over the trivial algebra with trivial second
algebra. -/
def includeLeft : B.X ⟶ (Bimod.relTensor (unitHom B) (𝟙 (Mon.trivial 𝒞))).X :=
  (ρ_ B.X).inv ≫ coequalizer.π _ _

omit [HasCoequalizers 𝒞] [∀ X : 𝒞, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : 𝒞, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The trivial algebra acts on `B` by the right unitor. -/
theorem actRight_unitHom :
    (Bimod.restrictRight (unitHom B)).actRight = (ρ_ B.X).hom := by
  change B.X ◁ (unitHom B).hom ≫ μ[B.X] = _
  have hu : (unitHom B).hom = η[B.X] :=
    (Category.id_comp _).symm.trans (IsMonHom.one_hom (unitHom B).hom)
  rw [hu]
  exact MonObj.mul_one B.X

/-- That map is an isomorphism. -/
theorem isIso_includeLeft : IsIso (includeLeft B) := by
  have : IsIso (coequalizer.π ((Bimod.restrictRight (unitHom B)).actRight ▷
        (Bimod.restrictLeft (𝟙 (Mon.trivial 𝒞))).X)
      ((α_ _ _ _).hom ≫ (Bimod.restrictRight (unitHom B)).X ◁
        (Bimod.restrictLeft (𝟙 (Mon.trivial 𝒞))).actLeft)) := by
    refine coequalizer.π_of_eq ?_
    rw [actRight_unitHom]
    change (ρ_ B.X).hom ▷ 𝟙_ 𝒞 = (α_ B.X (𝟙_ 𝒞) (𝟙_ 𝒞)).hom ≫ B.X ◁ (𝟙 (𝟙_ 𝒞) ▷ 𝟙_ 𝒞 ≫
      (λ_ (𝟙_ 𝒞)).hom)
    simp
  exact @IsIso.comp_isIso 𝒞 _ _ _ _ _ _ inferInstance this

theorem one_includeLeft :
    η[B.X] ≫ includeLeft B = Bimod.relTensorOne (unitHom B) (𝟙 (Mon.trivial 𝒞)) := by
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine congrArg (· ≫ coequalizer.π _ _) ?_
  change η[B.X] ≫ (ρ_ B.X).inv = (λ_ (𝟙_ 𝒞)).inv ≫ (η[B.X] ⊗ₘ 𝟙 (𝟙_ 𝒞))
  simp [tensorHom_id, unitors_inv_equal]

/-- `b ↦ b ⊗ 1` is linear for the actions of `B` on the left. -/
theorem whiskerLeft_includeLeft_actLeft :
    B.X ◁ includeLeft B ≫ (Bimod.relTensor (unitHom B) (𝟙 (Mon.trivial 𝒞))).actLeft =
      μ[B.X] ≫ includeLeft B := by
  have h := Bimod.TensorBimod.whiskerLeft_π_actLeft (Bimod.restrictRight (unitHom B))
    (Bimod.restrictLeft (𝟙 (Mon.trivial 𝒞)))
  refine (congrArg (· ≫ _) (whiskerLeft_comp _ _ _)).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) h).trans ?_
  simp [includeLeft, Bimod.restrictRight, Bimod.restrictLeft]
  monoidal

/-- The product of the invariants `a ⊗ 1` and `b ⊗ 1` is `(a b) ⊗ 1`, and no other. -/
theorem isInvariantProduct_includeLeft_iff (a b : 𝟙_ 𝒞 ⟶ B.X)
    (h : 𝟙_ 𝒞 ⟶ (Bimod.relTensor (unitHom B) (𝟙 (Mon.trivial 𝒞))).X) :
    Bimod.IsInvariantProduct _ _ (a ≫ includeLeft B) (b ≫ includeLeft B) h ↔
      h = ((λ_ (𝟙_ 𝒞)).inv ≫ (a ⊗ₘ b) ≫ μ[B.X]) ≫ includeLeft B := by
  have := isIso_includeLeft B
  let u := asIso (includeLeft B)
  constructor
  · rintro ⟨e, h₁, h₂⟩
    rw [← h₂]
    let g := includeLeft B ≫ e.hom ≫ u.inv
    have hg : includeLeft B ≫ e.hom = g ≫ includeLeft B := by simp [g, u]
    have hl : μ[B.X] ≫ g = B.X ◁ g ≫ μ[B.X] := by
      rw [← cancel_mono (includeLeft B), Category.assoc, ← hg, Category.assoc,
        ← whiskerLeft_includeLeft_actLeft, ← whiskerLeft_comp_assoc, ← hg,
        ← Category.assoc, ← whiskerLeft_includeLeft_actLeft, Category.assoc, e.left_act_hom,
        whiskerLeft_comp_assoc]
    have hb : η[B.X] ≫ g = b := by
      rw [← cancel_mono (includeLeft B), Category.assoc, ← hg, ← Category.assoc,
        one_includeLeft]
      exact h₁
    rw [Category.assoc, hg, ← Category.assoc]
    congr 1
    calc a ≫ g = a ≫ ((ρ_ B.X).inv ≫ B.X ◁ η[B.X] ≫ μ[B.X]) ≫ g := by
          rw [MonObj.mul_one, Iso.inv_hom_id, Category.id_comp]
      _ = _ := by
          simp only [Category.assoc, hl, ← whiskerLeft_comp_assoc, hb]
          simp [MonoidalCategory.tensorHom_def, unitors_inv_equal]
  · rintro rfl
    let f : Bimod.restrictRight (unitHom B) ⟶ Bimod.restrictRight (unitHom B) :=
      { hom := (ρ_ B.X).inv ≫ B.X ◁ b ≫ μ[B.X]
        left_act_hom := by
          simp only [Bimod.restrictRight, whiskerLeft_comp, Category.assoc,
            MonObj.mul_assoc_flip, associator_inv_naturality_right_assoc, whisker_exchange_assoc]
          simp
        right_act_hom := by
          rw [actRight_unitHom]
          exact (rightUnitor_naturality _).symm }
    let e : Bimod.relTensor (unitHom B) (𝟙 (Mon.trivial 𝒞)) ⟶
        Bimod.relTensor (unitHom B) (𝟙 (Mon.trivial 𝒞)) :=
      Bimod.whiskerRight f (Bimod.restrictLeft (𝟙 (Mon.trivial 𝒞)))
    have hι : coequalizer.π ((Bimod.restrictRight (unitHom B)).actRight ▷
          (Bimod.restrictLeft (𝟙 (Mon.trivial 𝒞))).X)
        ((α_ _ _ _).hom ≫ (Bimod.restrictRight (unitHom B)).X ◁
          (Bimod.restrictLeft (𝟙 (Mon.trivial 𝒞))).actLeft) ≫ e.hom =
        f.hom ▷ 𝟙_ 𝒞 ≫ coequalizer.π _ _ := ι_colimMap _ _
    have hf : includeLeft B ≫ e.hom = f.hom ≫ includeLeft B :=
      (Category.assoc _ _ _).trans ((congrArg ((ρ_ B.X).inv ≫ ·) hι).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (rightUnitor_inv_naturality f.hom).symm).trans (Category.assoc _ _ _))))
    refine ⟨e, ?_, ?_⟩
    · rw [← one_includeLeft]
      refine (Category.assoc _ _ _).trans ((congrArg (η[B.X] ≫ ·) hf).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ includeLeft B) ?_)))
      change η[B.X] ≫ (ρ_ B.X).inv ≫ B.X ◁ b ≫ μ[B.X] = b
      rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, MonObj.one_mul,
        id_whiskerLeft]
      simp [unitors_equal]
    · refine (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) hf).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ includeLeft B) ?_)))
      change a ≫ (ρ_ B.X).inv ≫ B.X ◁ b ≫ μ[B.X] = _
      simp [MonoidalCategory.tensorHom_def, unitors_inv_equal]

/-- Over the trivial algebra with trivial second algebra the reduction is the algebra of
invariants of `B`, under the product of `B`. -/
theorem isInvariantAlgebra_invariants (k : Type w) [CommSemiring k] [Preadditive 𝒞]
    [Linear k 𝒞] {𝔸 : Type*} [Semiring 𝔸] [Algebra k 𝔸] (e : 𝔸 ≃ₗ[k] (𝟙_ 𝒞 ⟶ B.X))
    (he : ∀ a b, (λ_ (𝟙_ 𝒞)).inv ≫ (e a ⊗ₘ e b) ≫ μ[B.X] = e (a * b)) :
    Bimod.IsInvariantAlgebra k 𝔸 (unitHom B) (𝟙 (Mon.trivial 𝒞)) := by
  have := isIso_includeLeft B
  refine ⟨e.trans (Linear.homCongr k (Iso.refl _) (asIso (includeLeft B))), fun a b h => ?_⟩
  have hL : ∀ x, e.trans (Linear.homCongr k (Iso.refl _) (asIso (includeLeft B))) x =
      e x ≫ includeLeft B := fun x =>
    congrArg (fun z => z ≫ includeLeft B) (Category.id_comp (e x))
  rw [hL, hL, hL, isInvariantProduct_includeLeft_iff, he]

end Trivial

section Algebra

attribute [local instance] preservesColimits_tensorRight
attribute [local instance] ModuleCat.MonModuleEquivalenceAlgebra.inverseObj

variable (k : Type w) [CommRing k] (A : Type w) [Ring A] [Algebra k A]

/-- An algebra as an algebra in modules. -/
abbrev algMon : Mon (ModuleCat.{w} k) :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj (AlgCat.of k A)

/-- In modules over a commutative ring every algebra, with its own product, is the reduction of
itself over the trivial algebra with trivial second algebra. -/
theorem isInvariantAlgebra_algebra :
    Bimod.IsInvariantAlgebra k A (unitHom (algMon k A))
      (𝟙 (Mon.trivial (ModuleCat.{w} k))) := by
  let e₀ : A ≃ₗ[k] (𝟙_ (ModuleCat.{w} k) ⟶ (algMon k A).X) :=
    ((ModuleCat.homLinearEquiv (S := k)).trans (LinearMap.ringLmapEquivSelf k k A)).symm
  have he₁ : ∀ x, (e₀ x).hom (1 : k) = x := fun x => one_smul k x
  refine isInvariantAlgebra_invariants _ k e₀ fun a b => ?_
  ext
  change LinearMap.mul' k A ((e₀ a).hom (1 : k) ⊗ₜ[k] (e₀ b).hom (1 : k)) =
    (e₀ (a * b)).hom (1 : k)
  rw [he₁, he₁, he₁]
  exact LinearMap.mul'_apply

/-- A map of algebras to the scalars, as a map to the trivial algebra in modules. -/
def character (f : A →ₐ[k] k) : algMon k A ⟶ Mon.trivial (ModuleCat.{w} k) :=
  let c : (algMon k A).X ⟶ (Mon.trivial (ModuleCat.{w} k)).X := ModuleCat.ofHom f.toLinearMap
  have h₁ : η[(algMon k A).X] ≫ c = η[(Mon.trivial (ModuleCat.{w} k)).X] := by
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : k) => ?_)
    exact f.commutes x
  have h₂ : μ[(algMon k A).X] ≫ c = (c ⊗ₘ c) ≫ μ[(Mon.trivial (ModuleCat.{w} k)).X] := by
    refine ModuleCat.MonoidalCategory.tensor_ext fun (x : A) (y : A) => ?_
    change f (LinearMap.mul' k A (x ⊗ₜ[k] y)) = f x * f y
    exact (congrArg f LinearMap.mul'_apply).trans (map_mul f x y)
  have : IsMonHom c := ⟨h₁, h₂⟩
  Mon.Hom.mk c

open Polynomial in
/-- Rational polynomials reduced along their identity at the value at `0` give the rationals,
and not the polynomials. -/
theorem isInvariantAlgebra_polynomial :
    Bimod.IsInvariantAlgebra ℚ (End (𝟙_ (ModuleCat.{0} ℚ)))ᵐᵒᵖ (𝟙 (algMon ℚ ℚ[X]))
        (character ℚ ℚ[X] (aeval (0 : ℚ))) ∧
      ¬ Bimod.IsInvariantAlgebra ℚ ℚ[X] (𝟙 (algMon ℚ ℚ[X]))
        (character ℚ ℚ[X] (aeval (0 : ℚ))) := by
  refine ⟨isInvariantAlgebra_character ℚ _, fun ⟨e, _⟩ => ?_⟩
  obtain ⟨e', -⟩ := isInvariantAlgebra_character (𝒞 := ModuleCat.{0} ℚ) ℚ
    (character ℚ ℚ[X] (aeval (0 : ℚ)))
  let g : ℚ[X] →ₗ[ℚ] ℚ := ((e.trans e'.symm).trans ((MulOpposite.opLinearEquiv ℚ).symm.trans
    ((ModuleCat.homLinearEquiv (S := ℚ)).trans (LinearMap.ringLmapEquivSelf ℚ ℚ ℚ)))).toLinearMap
  have hg : Function.Injective g := LinearEquiv.injective _
  have h : g (g X • 1 - g 1 • X) = g 0 := by
    simp only [map_sub, map_smul, map_zero, smul_eq_mul]
    ring
  have h₁ : g 1 = 0 := by
    have := congrArg (fun p : ℚ[X] => p.coeff 1) (hg h)
    simpa [Polynomial.coeff_one] using this
  exact one_ne_zero (hg (h₁.trans (map_zero g).symm))

/-- A map of algebras as a map of algebras in modules. -/
abbrev algHom {R : Type w} [Ring R] [Algebra k R] (φ : R →ₐ[k] A) : algMon k R ⟶ algMon k A :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverse.map (AlgCat.ofHom φ)

/-- The source's value of a reduction with second algebra the scalars: a quotient of `B` by
`B φ(ker χ)` is the reduction of `B` along `φ` at the character `χ`. -/
theorem isInvariantAlgebra_quotient {R B : Type w} [Ring R] [Algebra k R] [Ring B]
    [Algebra k B] (φ : R →ₐ[k] B) (χ : R →ₐ[k] k) (π : B →ₐ[k] A) (hπ : Function.Surjective π)
    (hφ : ∀ r, π (φ r) = algebraMap k A (χ r))
    (hker : ∀ b, π b = 0 →
      b ∈ Submodule.span k (Set.range fun p : B × R => p.1 * φ p.2 - χ p.2 • p.1)) :
    Bimod.IsInvariantAlgebra k A (algHom k B φ) (character k R χ) := by
  let P := Bimod.restrictRight (algHom k B φ)
  let Q := Bimod.restrictLeft (character k R χ)
  let p : (algMon k B).X ⊗ 𝟙_ (ModuleCat.{w} k) ⟶ (P.tensorBimod Q).X :=
    coequalizer.π (P.actRight ▷ Q.X) ((α_ _ _ _).hom ≫ P.X ◁ Q.actLeft)
  let cl : B →ₗ[k] (P.tensorBimod Q).X := ((ρ_ (algMon k B).X).inv ≫ p).hom
  let d : (P.tensorBimod Q).X ⟶ ModuleCat.of k A :=
    coequalizer.desc ((ρ_ (algMon k B).X).hom ≫ ModuleCat.ofHom π.toLinearMap) (by
      refine ModuleCat.MonoidalCategory.tensor_ext₃' fun (b : B) (r : R) (c : k) => ?_
      change π (c • LinearMap.mul' k B (b ⊗ₜ[k] φ r)) = π ((χ r * c) • b)
      rw [LinearMap.mul'_apply, map_smul, map_smul, map_mul, hφ, ← Algebra.commutes,
        ← Algebra.smul_def, smul_smul, mul_comm c])
  have hd : ∀ b, d.hom (cl b) = π b := fun b => by
    refine (congrArg (fun f : (algMon k B).X ⊗ 𝟙_ (ModuleCat.{w} k) ⟶ ModuleCat.of k A =>
      f.hom ((ρ_ (algMon k B).X).inv.hom b)) (coequalizer.π_desc _ _)).trans ?_
    change π ((1 : k) • b) = π b
    rw [one_smul]
  have hcl : ∀ (b : B) (r : R), cl (b * φ r) = cl (χ r • b) := fun b r => by
    have h := congrArg (fun f => f.hom ((b ⊗ₜ[k] r) ⊗ₜ[k] (1 : k)))
      (coequalizer.condition (P.actRight ▷ Q.X) ((α_ _ _ _).hom ≫ P.X ◁ Q.actLeft))
    change p.hom (LinearMap.mul' k B (b ⊗ₜ[k] φ r) ⊗ₜ[k] (1 : k)) =
      p.hom (b ⊗ₜ[k] (χ r * 1)) at h
    rw [LinearMap.mul'_apply] at h
    refine h.trans (congrArg p.hom ?_)
    change b ⊗ₜ[k] (χ r * 1) = (χ r • b) ⊗ₜ[k] (1 : k)
    rw [TensorProduct.smul_tmul]
    rfl
  have hsur : Function.Surjective cl := fun x => by
    obtain ⟨t, rfl⟩ := (ModuleCat.epi_iff_surjective p).1 coequalizer.π_epi x
    exact ⟨(ρ_ (algMon k B).X).hom.hom t, congrArg p.hom (Iso.hom_inv_id_apply (ρ_ (algMon k B).X) t)⟩
  have hle : ∀ b, π b = 0 → cl b = 0 := fun b hb => by
    refine (Submodule.span_le (p := LinearMap.ker cl)).2 ?_ (hker b hb)
    rintro _ ⟨⟨b', r⟩, rfl⟩
    exact (map_sub cl _ _).trans (sub_eq_zero.2 (hcl b' r))
  have hinj : Function.Injective d.hom := by
    refine (injective_iff_map_eq_zero d.hom).2 fun x hx => ?_
    obtain ⟨b, rfl⟩ := hsur x
    exact hle b ((hd b).symm.trans hx)
  let D : (P.tensorBimod Q).X ≃ₗ[k] A := LinearEquiv.ofBijective d.hom ⟨hinj, fun a => by
    obtain ⟨b, rfl⟩ := hπ a
    exact ⟨cl b, hd b⟩⟩
  have hD : ∀ b, D (cl b) = π b := hd
  let e : A ≃ₗ[k] (𝟙_ (ModuleCat.{w} k) ⟶ (P.tensorBimod Q).X) :=
    D.symm.trans ((ModuleCat.homLinearEquiv (S := k)).trans
      (LinearMap.ringLmapEquivSelf k k (P.tensorBimod Q).X)).symm
  have he : ∀ a, (e a).hom (1 : k) = D.symm a := fun a => one_smul k _
  have hone : (Bimod.relTensorOne (algHom k B φ) (character k R χ)).hom (1 : k) = cl 1 := by
    change p.hom ((algebraMap k B 1) ⊗ₜ[k] (algebraMap k k 1)) = p.hom ((1 : B) ⊗ₜ[k] (1 : k))
    rw [map_one, map_one]
  have hact : ∀ (b : B) x, D ((P.tensorBimod Q).actLeft.hom (b ⊗ₜ[k] x)) = π b * D x :=
    fun b x => by
      obtain ⟨b', rfl⟩ := hsur x
      have h : (P.tensorBimod Q).actLeft.hom (b ⊗ₜ[k] cl b') =
          p.hom (LinearMap.mul' k B (b ⊗ₜ[k] b') ⊗ₜ[k] (1 : k)) :=
        congrArg (fun f => f.hom (b ⊗ₜ[k] (b' ⊗ₜ[k] (1 : k))))
          (Bimod.TensorBimod.whiskerLeft_π_actLeft P Q)
      rw [h, LinearMap.mul'_apply]
      exact ((hd (b * b')).trans (map_mul π b b')).trans (congrArg (π b * ·) (hD b').symm)
  refine ⟨e, fun a a' h => ?_⟩
  constructor
  · rintro ⟨f, h₁, h₂⟩
    obtain ⟨b, rfl⟩ := hπ a
    rw [← h₂]
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change f.hom.hom ((e (π b)).hom (1 : k)) = (e (π b * a')).hom (1 : k)
    rw [he, he]
    have hf : f.hom.hom (cl 1) = D.symm a' := by
      rw [← hone, ← he]
      exact congrArg (fun g : 𝟙_ (ModuleCat.{w} k) ⟶ (P.tensorBimod Q).X => g.hom (1 : k)) h₁
    have hb : D.symm (π b) = (P.tensorBimod Q).actLeft.hom (b ⊗ₜ[k] cl 1) :=
      D.injective (by rw [D.apply_symm_apply, hact, hD, map_one, _root_.mul_one])
    have hl : f.hom.hom ((P.tensorBimod Q).actLeft.hom (b ⊗ₜ[k] cl 1)) =
        (P.tensorBimod Q).actLeft.hom (b ⊗ₜ[k] f.hom.hom (cl 1)) :=
      congrArg (fun g => g.hom (b ⊗ₜ[k] cl 1)) f.left_act_hom
    refine D.injective ?_
    rw [hb, hl, hf, hact, D.apply_symm_apply, D.apply_symm_apply]
  · rintro rfl
    let g : (P.tensorBimod Q).X ⟶ (P.tensorBimod Q).X := ModuleCat.ofHom
      (D.symm.toLinearMap ∘ₗ (LinearMap.mulRight k a') ∘ₗ D.toLinearMap)
    have hg : ∀ x, g.hom x = D.symm (D x * a') := fun _ => rfl
    refine ⟨{ hom := g, left_act_hom := ?_, right_act_hom := ?_ }, ?_, ?_⟩
    · refine ModuleCat.MonoidalCategory.tensor_ext fun (b : B) x => ?_
      change g.hom ((P.tensorBimod Q).actLeft.hom (b ⊗ₜ[k] x)) =
        (P.tensorBimod Q).actLeft.hom (b ⊗ₜ[k] g.hom x)
      refine D.injective ?_
      refine (D.apply_symm_apply _).trans (Eq.trans ?_ (hact b _).symm)
      exact ((congrArg (· * a') (hact b x)).trans (_root_.mul_assoc _ _ _)).trans
        (congrArg (π b * ·) (D.apply_symm_apply (D x * a')).symm)
    · have hr : (P.tensorBimod Q).actRight = (ρ_ (P.tensorBimod Q).X).hom :=
        ((Category.id_comp _).symm.trans
          (congrArg (· ≫ (P.tensorBimod Q).actRight) (whiskerLeft_id _ _).symm)).trans
            (P.tensorBimod Q).actRight_one
      change (P.tensorBimod Q).actRight ≫ g =
        g ▷ 𝟙_ (ModuleCat.{w} k) ≫ (P.tensorBimod Q).actRight
      rw [hr]
      exact (rightUnitor_naturality g).symm
    · refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      change g.hom ((Bimod.relTensorOne (algHom k B φ) (character k R χ)).hom (1 : k)) =
        (e a').hom (1 : k)
      rw [hone, hg, hD, map_one, _root_.one_mul, he]
    · refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      change g.hom ((e a).hom (1 : k)) = (e (a * a')).hom (1 : k)
      rw [he, he, hg, D.apply_symm_apply]

open Polynomial in
/-- Polynomials over an algebra `A`, reduced along their central variable at the value `0`,
give `A` with its own product. -/
theorem isInvariantAlgebra_polynomialExtension :
    Bimod.IsInvariantAlgebra k A
      (algHom k A[X] (Polynomial.mapAlgHom (Algebra.ofId k A)))
      (character k k[X] (Polynomial.aeval (0 : k))) := by
  refine isInvariantAlgebra_quotient k A _ _
    { (constantCoeff : A[X] →+* A) with commutes' := fun r => by simp [Polynomial.algebraMap_eq] }
    (fun a => ⟨C a, by simp⟩) (fun r => ?_) fun b hb => ?_
  · change ((Polynomial.mapAlgHom (Algebra.ofId k A)) r).coeff 0 = algebraMap k A (aeval 0 r)
    rw [← coeff_zero_eq_aeval_zero]
    simp
  · have h0 : b.coeff 0 = 0 := hb
    refine Submodule.subset_span ⟨(b.divX, X), ?_⟩
    change b.divX * (Polynomial.mapAlgHom (Algebra.ofId k A)) X - aeval (0 : k) X • b.divX = b
    have hX : (Polynomial.mapAlgHom (Algebra.ofId k A)) X = (X : A[X]) := by simp
    rw [hX, aeval_X, zero_smul, sub_zero]
    conv_rhs => rw [← divX_mul_X_add b, h0, map_zero, add_zero]

/-- With trivial first algebra the product of the second one is reversed: in modules every
algebra `C` has, over the trivial algebra, the opposite of `C` as its reduction. -/
theorem isInvariantAlgebra_opposite :
    Bimod.IsInvariantAlgebra k Aᵐᵒᵖ (𝟙 (Mon.trivial (ModuleCat.{w} k)))
      (unitHom (algMon k A)) := by
  let φ : Mon.trivial (ModuleCat.{w} k) ⟶ Mon.trivial (ModuleCat.{w} k) := 𝟙 _
  let P := Bimod.restrictRight φ
  let Q := Bimod.restrictLeft (unitHom (algMon k A))
  let p : 𝟙_ (ModuleCat.{w} k) ⊗ (algMon k A).X ⟶ (P.tensorBimod Q).X :=
    coequalizer.π (P.actRight ▷ Q.X) ((α_ _ _ _).hom ≫ P.X ◁ Q.actLeft)
  let cl : A →ₗ[k] (P.tensorBimod Q).X := ((λ_ (algMon k A).X).inv ≫ p).hom
  let d : (P.tensorBimod Q).X ⟶ ModuleCat.of k A :=
    coequalizer.desc (λ_ (algMon k A).X).hom (by
      refine ModuleCat.MonoidalCategory.tensor_ext₃' fun (c : k) (r : k) (x : A) => ?_
      change (c * r) • x = c • LinearMap.mul' k A (algebraMap k A r ⊗ₜ[k] x)
      rw [LinearMap.mul'_apply, ← Algebra.smul_def, smul_smul])
  have hd : ∀ x, d.hom (cl x) = x := fun x => by
    refine (congrArg (fun f : 𝟙_ (ModuleCat.{w} k) ⊗ (algMon k A).X ⟶ ModuleCat.of k A =>
      f.hom ((1 : k) ⊗ₜ[k] x)) (coequalizer.π_desc _ _)).trans ?_
    change (1 : k) • x = x
    rw [one_smul]
  have hsur : Function.Surjective cl := fun x => by
    obtain ⟨t, rfl⟩ := (ModuleCat.epi_iff_surjective p).1 coequalizer.π_epi x
    exact ⟨(λ_ (algMon k A).X).hom.hom t,
      congrArg p.hom (Iso.hom_inv_id_apply (λ_ (algMon k A).X) t)⟩
  let D : (P.tensorBimod Q).X ≃ₗ[k] A := LinearEquiv.ofBijective d.hom
    ⟨fun x y h => by
      obtain ⟨x', rfl⟩ := hsur x
      obtain ⟨y', rfl⟩ := hsur y
      rw [(hd x').symm.trans (h.trans (hd y'))], fun x => ⟨cl x, hd x⟩⟩
  have hD : ∀ x, D (cl x) = x := hd
  let e : Aᵐᵒᵖ ≃ₗ[k] (𝟙_ (ModuleCat.{w} k) ⟶ (P.tensorBimod Q).X) :=
    (MulOpposite.opLinearEquiv k).symm.trans (D.symm.trans ((ModuleCat.homLinearEquiv (S := k)).trans
      (LinearMap.ringLmapEquivSelf k k (P.tensorBimod Q).X)).symm)
  have he : ∀ a, (e a).hom (1 : k) = D.symm a.unop := fun a => one_smul k _
  have hone : (Bimod.relTensorOne φ (unitHom (algMon k A))).hom (1 : k) = cl 1 := by
    change p.hom ((1 : k) ⊗ₜ[k] algebraMap k A 1) = p.hom ((1 : k) ⊗ₜ[k] (1 : A))
    rw [map_one]
  have hact : ∀ x (c : A), D ((P.tensorBimod Q).actRight.hom (x ⊗ₜ[k] c)) = D x * c :=
    fun x c => by
      obtain ⟨x', rfl⟩ := hsur x
      have h : (P.tensorBimod Q).actRight.hom (cl x' ⊗ₜ[k] c) =
          p.hom ((1 : k) ⊗ₜ[k] LinearMap.mul' k A (x' ⊗ₜ[k] c)) :=
        congrArg (fun f => f.hom (((1 : k) ⊗ₜ[k] x') ⊗ₜ[k] c))
          (Bimod.TensorBimod.π_tensor_id_actRight P Q)
      rw [h, LinearMap.mul'_apply]
      exact (hd (x' * c)).trans (congrArg (· * c) (hD x').symm)
  refine ⟨e, fun a b h => ?_⟩
  constructor
  · rintro ⟨f, h₁, h₂⟩
    rw [← h₂]
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change f.hom.hom ((e a).hom (1 : k)) = (e (a * b)).hom (1 : k)
    rw [he, he]
    have hf : f.hom.hom (cl 1) = D.symm b.unop := by
      rw [← hone, ← he]
      exact congrArg (fun g : 𝟙_ (ModuleCat.{w} k) ⟶ (P.tensorBimod Q).X => g.hom (1 : k)) h₁
    have ha : D.symm a.unop = (P.tensorBimod Q).actRight.hom (cl 1 ⊗ₜ[k] a.unop) :=
      D.injective (by rw [D.apply_symm_apply, hact, hD, _root_.one_mul])
    have hr : f.hom.hom ((P.tensorBimod Q).actRight.hom (cl 1 ⊗ₜ[k] a.unop)) =
        (P.tensorBimod Q).actRight.hom (f.hom.hom (cl 1) ⊗ₜ[k] a.unop) :=
      congrArg (fun g => g.hom (cl 1 ⊗ₜ[k] a.unop)) f.right_act_hom
    refine D.injective ?_
    rw [ha, hr, hf, hact, D.apply_symm_apply, D.apply_symm_apply, MulOpposite.unop_mul]
  · rintro rfl
    let g : (P.tensorBimod Q).X ⟶ (P.tensorBimod Q).X := ModuleCat.ofHom
      (D.symm.toLinearMap ∘ₗ (LinearMap.mulLeft k b.unop) ∘ₗ D.toLinearMap)
    have hg : ∀ x, g.hom x = D.symm (b.unop * D x) := fun _ => rfl
    refine ⟨{ hom := g, left_act_hom := ?_, right_act_hom := ?_ }, ?_, ?_⟩
    · have hl : (P.tensorBimod Q).actLeft = (λ_ (P.tensorBimod Q).X).hom :=
        ((Category.id_comp _).symm.trans
          (congrArg (· ≫ (P.tensorBimod Q).actLeft) (id_whiskerRight _ _).symm)).trans
            (P.tensorBimod Q).one_actLeft
      change (P.tensorBimod Q).actLeft ≫ g =
        𝟙_ (ModuleCat.{w} k) ◁ g ≫ (P.tensorBimod Q).actLeft
      rw [hl]
      exact (leftUnitor_naturality g).symm
    · refine ModuleCat.MonoidalCategory.tensor_ext fun x (c : A) => ?_
      change g.hom ((P.tensorBimod Q).actRight.hom (x ⊗ₜ[k] c)) =
        (P.tensorBimod Q).actRight.hom (g.hom x ⊗ₜ[k] c)
      refine D.injective ?_
      refine (D.apply_symm_apply _).trans (Eq.trans ?_ (hact _ c).symm)
      exact ((congrArg (b.unop * ·) (hact x c)).trans (_root_.mul_assoc _ _ _).symm).trans
        (congrArg (· * c) (D.apply_symm_apply (b.unop * D x)).symm)
    · refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      change g.hom ((Bimod.relTensorOne φ (unitHom (algMon k A))).hom (1 : k)) =
        (e b).hom (1 : k)
      rw [hone, hg, hD, _root_.mul_one, he]
    · refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      change g.hom ((e a).hom (1 : k)) = (e (a * b)).hom (1 : k)
      rw [he, he, hg, D.apply_symm_apply, MulOpposite.unop_mul]

open Polynomial in
/-- A Hamiltonian reduction is the algebra of invariants of the tensor product over the source of
the moment maps, which cuts down: the polynomials over themselves at the value `0` leave the
rationals, and not the polynomials. -/
theorem isHamiltonianReduction_imp_and_polynomial :
    (∀ {𝒞 : Type 1} [Category.{0} 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞] [HasCoequalizers 𝒞]
      [∀ X : 𝒞, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
      [∀ X : 𝒞, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
      (k : Type) [CommSemiring k] [Preadditive 𝒞] [Linear k 𝒞]
      {F : BraidedCategory.CoendAlgebra 𝒞} {B C : Mon 𝒞} (𝔸 : Type) [Semiring 𝔸] [Algebra k 𝔸]
      (φ : F.toMon ⟶ B) (ψ : F.toMon ⟶ C),
      Bimod.IsHamiltonianReduction k 𝔸 φ ψ → Bimod.IsInvariantAlgebra k 𝔸 φ ψ) ∧
    Bimod.IsInvariantAlgebra ℚ (End (𝟙_ (ModuleCat.{0} ℚ)))ᵐᵒᵖ (𝟙 (algMon ℚ ℚ[X]))
        (character ℚ ℚ[X] (aeval (0 : ℚ))) ∧
      ¬ Bimod.IsInvariantAlgebra ℚ ℚ[X] (𝟙 (algMon ℚ ℚ[X]))
        (character ℚ ℚ[X] (aeval (0 : ℚ))) :=
  ⟨by intros; exact (‹Bimod.IsHamiltonianReduction _ _ _ _›).2.2, isInvariantAlgebra_polynomial⟩

end Algebra

section Representations

open PrTensorLemmas

attribute [local instance] preservesColimits_tensorRight

/-- In representations tensoring on the left preserves colimits. -/
theorem preservesColimits_tensorLeft_rep (X : Action (ModuleCat.{0} ℚ) ℤˣ) :
    PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  (isPrTensor_action ℚ ℤˣ).preservesColimits_tensorLeft X

attribute [local instance] preservesColimits_tensorLeft_rep
attribute [local instance] ModuleCat.MonModuleEquivalenceAlgebra.inverseObj

/-- The functions on the group with two elements, an algebra in its representations. -/
def functions : Mon (Action (ModuleCat.{0} ℚ) ℤˣ) where
  X := functionRep ℚ ℤˣ
  mon :=
    { one := { hom := η[(algMon ℚ (ℤˣ → ℚ)).X]
               comm := fun g => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl) }
      mul := { hom := μ[(algMon ℚ (ℤˣ → ℚ)).X]
               comm := fun g => ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl }
      one_mul := Action.hom_ext _ _ (ModuleCat.MonoidalCategory.tensor_ext
        fun (c : ℚ) (f : ℤˣ → ℚ) => by
          change LinearMap.mul' ℚ (ℤˣ → ℚ) (algebraMap ℚ (ℤˣ → ℚ) c ⊗ₜ[ℚ] f) = c • f
          rw [LinearMap.mul'_apply, Algebra.smul_def])
      mul_one := Action.hom_ext _ _ (ModuleCat.MonoidalCategory.tensor_ext
        fun (f : ℤˣ → ℚ) (c : ℚ) => by
          change LinearMap.mul' ℚ (ℤˣ → ℚ) (f ⊗ₜ[ℚ] algebraMap ℚ (ℤˣ → ℚ) c) = c • f
          rw [LinearMap.mul'_apply, Algebra.smul_def, Algebra.commutes])
      mul_assoc := Action.hom_ext _ _ (ModuleCat.MonoidalCategory.tensor_ext₃'
        fun (f : ℤˣ → ℚ) (g : ℤˣ → ℚ) (h : ℤˣ → ℚ) => by
          change LinearMap.mul' ℚ (ℤˣ → ℚ) (LinearMap.mul' ℚ (ℤˣ → ℚ) (f ⊗ₜ[ℚ] g) ⊗ₜ[ℚ] h) =
            LinearMap.mul' ℚ (ℤˣ → ℚ) (f ⊗ₜ[ℚ] LinearMap.mul' ℚ (ℤˣ → ℚ) (g ⊗ₜ[ℚ] h))
          simp only [LinearMap.mul'_apply, _root_.mul_assoc]) }

/-- In representations of the group with two elements the functions on the group reduce to
their invariants, the constants. -/
theorem isInvariantAlgebra_functions :
    Bimod.IsInvariantAlgebra ℚ ℚ (unitHom functions)
      (𝟙 (Mon.trivial (Action (ModuleCat.{0} ℚ) ℤˣ))) := by
  let e : ℚ →ₗ[ℚ] (𝟙_ (Action (ModuleCat.{0} ℚ) ℤˣ) ⟶ functions.X) :=
    LinearMap.toSpanSingleton ℚ _ η[functions.X]
  have hval : ∀ (a : ℚ) (x : ℤˣ), ((e a).hom.hom (1 : ℚ) : ℤˣ → ℚ) x = a * 1 := fun _ _ => rfl
  have he : Function.Bijective e := by
    refine ⟨fun a b h => ?_, fun f => ⟨(f.hom.hom (1 : ℚ) : ℤˣ → ℚ) 1, ?_⟩⟩
    · have h₁ := congrArg (fun f : 𝟙_ (Action (ModuleCat.{0} ℚ) ℤˣ) ⟶ functions.X =>
        (f.hom.hom (1 : ℚ) : ℤˣ → ℚ) 1) h
      simpa only [hval, _root_.mul_one] using h₁
    · refine Action.hom_ext _ _ (ModuleCat.hom_ext (LinearMap.ext_ring (funext fun x => ?_)))
      refine (hval _ x).trans ((_root_.mul_one _).trans ?_)
      have h : (f.hom.hom (1 : ℚ) : ℤˣ → ℚ) 1 = (f.hom.hom (1 : ℚ) : ℤˣ → ℚ) (1 * x) :=
        congrArg (fun g => (g.hom (1 : ℚ) : ℤˣ → ℚ) 1) (f.comm x)
      rwa [_root_.one_mul] at h
  refine isInvariantAlgebra_invariants _ ℚ (LinearEquiv.ofBijective e he) fun a b => ?_
  refine Action.hom_ext _ _ (ModuleCat.hom_ext (LinearMap.ext_ring (funext fun x => ?_)))
  change (LinearMap.mul' ℚ (ℤˣ → ℚ)
    (((e a).hom.hom (1 : ℚ) : ℤˣ → ℚ) ⊗ₜ[ℚ] ((e b).hom.hom (1 : ℚ) : ℤˣ → ℚ))) x =
      ((e (a * b)).hom.hom (1 : ℚ) : ℤˣ → ℚ) x
  refine (congrFun LinearMap.mul'_apply x).trans ?_
  refine (congrArg₂ (· * ·) (hval a x) (hval b x)).trans (Eq.trans ?_ (hval (a * b) x).symm)
  ring

end Representations

section UnitMultiples

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] [HasCoequalizers 𝒞]
  [∀ X : 𝒞, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : 𝒞, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- Where every invariant is exactly one multiple of the class of the units, the scalars are the
reduction. -/
theorem isInvariantAlgebra_scalars (k : Type w) [CommSemiring k] [Preadditive 𝒞]
    [Linear k 𝒞] {R B : Mon 𝒞} (φ : R ⟶ B) (ψ : R ⟶ Mon.trivial 𝒞)
    (h : Function.Bijective fun a : k => a • Bimod.relTensorOne φ ψ) :
    Bimod.IsInvariantAlgebra k k φ ψ := by
  let e := LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (Bimod.relTensorOne φ ψ)) h
  have he : ∀ a : k, e a = a • Bimod.relTensorOne φ ψ := fun _ => rfl
  refine ⟨e, fun a b f => ?_⟩
  simp only [he]
  constructor
  · rintro ⟨g, h₁, h₂⟩
    rw [← h₂, Linear.smul_comp, h₁, smul_smul]
  · rintro rfl
    refine ⟨scalarEnd (Bimod.relTensor φ ψ) (b • 𝟙 (𝟙_ 𝒞)), ?_, ?_⟩
    · rw [comp_scalarEnd, Linear.smul_comp, Category.id_comp]
    · rw [comp_scalarEnd, Linear.smul_comp, Category.id_comp, smul_smul, mul_comm]

end UnitMultiples

section Conjugation

open PrTensorLemmas

attribute [local instance] preservesColimits_tensorRight
attribute [local instance] preservesColimits_tensorLeft_rep
attribute [local instance] ModuleCat.MonModuleEquivalenceAlgebra.inverseObj

/-- The square matrices of size `2`. -/
abbrev M₂ : Type := Matrix (Fin 2) (Fin 2) ℚ

/-- Conjugation of a matrix by `diag(1, g)`. -/
def conjBy (g : ℤˣ) : M₂ →ₗ[ℚ] M₂ where
  toFun b := Matrix.of fun i j => if i = j then b i j else ((g : ℤ) : ℚ) * b i j
  map_add' b c := by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_add]
  map_smul' a b := by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_left_comm]

theorem conjBy_mul (g : ℤˣ) (b c : M₂) : conjBy g (b * c) = conjBy g b * conjBy g c := by
  rcases Int.units_eq_one_or g with rfl | rfl <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [conjBy, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem conjBy_diag (g : ℤˣ) (r : ℚ × ℚ) :
    conjBy g (Matrix.diagonal ![r.1, r.2]) = Matrix.diagonal ![r.1, r.2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conjBy]

/-- Conjugation by `diag(1, g)` as a representation on the matrices. -/
def matrixRep : Action (ModuleCat.{0} ℚ) ℤˣ where
  V := ModuleCat.of ℚ M₂
  ρ :=
    { toFun g := ModuleCat.ofHom (conjBy g)
      map_one' := by
        refine ModuleCat.hom_ext (LinearMap.ext fun (b : M₂) => ?_)
        change conjBy 1 b = b
        ext i j; fin_cases i <;> fin_cases j <;> simp [conjBy]
      map_mul' g h := by
        refine ModuleCat.hom_ext (LinearMap.ext fun (b : M₂) => ?_)
        change conjBy (g * h) b = conjBy g (conjBy h b)
        ext i j; fin_cases i <;> fin_cases j <;> simp [conjBy] <;> ring }

/-- The matrices, with the group with two elements conjugating by `diag(1, g)`. -/
def matrices : Mon (Action (ModuleCat.{0} ℚ) ℤˣ) where
  X := matrixRep
  mon :=
    { one := { hom := η[(algMon ℚ M₂).X]
               comm := fun g => ModuleCat.hom_ext (LinearMap.ext fun (c : ℚ) => by
                 change algebraMap ℚ M₂ c = conjBy g (algebraMap ℚ M₂ c)
                 have h := conjBy_diag g (c, c)
                 rw [show (![c, c] : Fin 2 → ℚ) = fun _ => c from funext fun i => by
                   fin_cases i <;> rfl] at h
                 exact h.symm) }
      mul := { hom := μ[(algMon ℚ M₂).X]
               comm := fun g => ModuleCat.MonoidalCategory.tensor_ext fun (b : M₂) (c : M₂) => by
                 change LinearMap.mul' ℚ M₂ (conjBy g b ⊗ₜ[ℚ] conjBy g c) =
                   conjBy g (LinearMap.mul' ℚ M₂ (b ⊗ₜ[ℚ] c))
                 rw [LinearMap.mul'_apply, LinearMap.mul'_apply, conjBy_mul] }
      one_mul := Action.hom_ext _ _ (ModuleCat.MonoidalCategory.tensor_ext
        fun (c : ℚ) (b : M₂) => by
          change LinearMap.mul' ℚ M₂ (algebraMap ℚ M₂ c ⊗ₜ[ℚ] b) = c • b
          rw [LinearMap.mul'_apply, Algebra.smul_def])
      mul_one := Action.hom_ext _ _ (ModuleCat.MonoidalCategory.tensor_ext
        fun (b : M₂) (c : ℚ) => by
          change LinearMap.mul' ℚ M₂ (b ⊗ₜ[ℚ] algebraMap ℚ M₂ c) = c • b
          rw [LinearMap.mul'_apply, Algebra.smul_def, Algebra.commutes])
      mul_assoc := Action.hom_ext _ _ (ModuleCat.MonoidalCategory.tensor_ext₃'
        fun (a : M₂) (b : M₂) (c : M₂) => by
          change LinearMap.mul' ℚ M₂ (LinearMap.mul' ℚ M₂ (a ⊗ₜ[ℚ] b) ⊗ₜ[ℚ] c) =
            LinearMap.mul' ℚ M₂ (a ⊗ₜ[ℚ] LinearMap.mul' ℚ M₂ (b ⊗ₜ[ℚ] c))
          simp only [LinearMap.mul'_apply, _root_.mul_assoc]) }

/-- The trivial representation on pairs of scalars. -/
def pairRep : Action (ModuleCat.{0} ℚ) ℤˣ where
  V := ModuleCat.of ℚ (ℚ × ℚ)
  ρ := 1

/-- Pairs of scalars, fixed by the group. -/
def pairs : Mon (Action (ModuleCat.{0} ℚ) ℤˣ) where
  X := pairRep
  mon :=
    { one := { hom := η[(algMon ℚ (ℚ × ℚ)).X], comm := fun _ => rfl }
      mul := { hom := μ[(algMon ℚ (ℚ × ℚ)).X]
               comm := fun _ => ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl }
      one_mul := Action.hom_ext _ _ (ModuleCat.MonoidalCategory.tensor_ext
        fun (c : ℚ) (b : ℚ × ℚ) => by
          change LinearMap.mul' ℚ (ℚ × ℚ) (algebraMap ℚ (ℚ × ℚ) c ⊗ₜ[ℚ] b) = c • b
          rw [LinearMap.mul'_apply, Algebra.smul_def])
      mul_one := Action.hom_ext _ _ (ModuleCat.MonoidalCategory.tensor_ext
        fun (b : ℚ × ℚ) (c : ℚ) => by
          change LinearMap.mul' ℚ (ℚ × ℚ) (b ⊗ₜ[ℚ] algebraMap ℚ (ℚ × ℚ) c) = c • b
          rw [LinearMap.mul'_apply, Algebra.smul_def, Algebra.commutes])
      mul_assoc := Action.hom_ext _ _ (ModuleCat.MonoidalCategory.tensor_ext₃'
        fun (a : ℚ × ℚ) (b : ℚ × ℚ) (c : ℚ × ℚ) => by
          change LinearMap.mul' ℚ (ℚ × ℚ) (LinearMap.mul' ℚ (ℚ × ℚ) (a ⊗ₜ[ℚ] b) ⊗ₜ[ℚ] c) =
            LinearMap.mul' ℚ (ℚ × ℚ) (a ⊗ₜ[ℚ] LinearMap.mul' ℚ (ℚ × ℚ) (b ⊗ₜ[ℚ] c))
          simp only [LinearMap.mul'_apply, _root_.mul_assoc]) }

/-- The diagonal matrices as a map of algebras. -/
def diagAlgHom : ℚ × ℚ →ₐ[ℚ] M₂ :=
  (Matrix.diagonalAlgHom ℚ).comp
    { toFun := fun r => ![r.1, r.2]
      map_one' := funext fun i => by fin_cases i <;> rfl
      map_mul' := fun _ _ => funext fun i => by fin_cases i <;> rfl
      map_zero' := funext fun i => by fin_cases i <;> rfl
      map_add' := fun _ _ => funext fun i => by fin_cases i <;> rfl
      commutes' := fun _ => funext fun i => by fin_cases i <;> rfl }

/-- The moment map `(a, b) ↦ diag(a, b)`. -/
def diagMap : pairs ⟶ matrices :=
  let m : pairs.X ⟶ matrices.X :=
    { hom := (algHom ℚ M₂ diagAlgHom).hom
      comm := fun g => ModuleCat.hom_ext (LinearMap.ext fun (r : ℚ × ℚ) =>
        (conjBy_diag g r).symm) }
  have h₁ : η[pairs.X] ≫ m = η[matrices.X] :=
    Action.hom_ext _ _ (IsMonHom.one_hom (algHom ℚ M₂ diagAlgHom).hom)
  have h₂ : μ[pairs.X] ≫ m = (m ⊗ₘ m) ≫ μ[matrices.X] :=
    Action.hom_ext _ _ (IsMonHom.mul_hom (algHom ℚ M₂ diagAlgHom).hom)
  have : IsMonHom m := ⟨h₁, h₂⟩
  Mon.Hom.mk m

/-- The character `(a, b) ↦ a`. -/
def fstMap : pairs ⟶ Mon.trivial (Action (ModuleCat.{0} ℚ) ℤˣ) :=
  let χ := character ℚ (ℚ × ℚ) (AlgHom.fst ℚ ℚ ℚ)
  let m : pairs.X ⟶ (Mon.trivial (Action (ModuleCat.{0} ℚ) ℤˣ)).X :=
    { hom := χ.hom, comm := fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl) }
  have h₁ : η[pairs.X] ≫ m = η[(Mon.trivial (Action (ModuleCat.{0} ℚ) ℤˣ)).X] :=
    Action.hom_ext _ _ (IsMonHom.one_hom χ.hom)
  have h₂ : μ[pairs.X] ≫ m = (m ⊗ₘ m) ≫ μ[(Mon.trivial (Action (ModuleCat.{0} ℚ) ℤˣ)).X] :=
    Action.hom_ext _ _ (ModuleCat.MonoidalCategory.tensor_ext fun (x : ℚ × ℚ) (y : ℚ × ℚ) => by
      change (LinearMap.mul' ℚ (ℚ × ℚ) (x ⊗ₜ[ℚ] y)).1 = x.1 * y.1
      rw [LinearMap.mul'_apply]
      rfl)
  have : IsMonHom m := ⟨h₁, h₂⟩
  Mon.Hom.mk m

/-- The first column, with the group scaling its second entry. -/
def column : Action (ModuleCat.{0} ℚ) ℤˣ where
  V := ModuleCat.of ℚ (Fin 2 → ℚ)
  ρ :=
    { toFun g := ModuleCat.ofHom
        { toFun := fun v i => if i = 0 then v i else ((g : ℤ) : ℚ) * v i
          map_add' := fun v w => funext fun i => by fin_cases i <;> simp [mul_add]
          map_smul' := fun a v => funext fun i => by fin_cases i <;> simp [mul_left_comm] }
      map_one' := ModuleCat.hom_ext (LinearMap.ext fun (v : Fin 2 → ℚ) => funext fun i => by
        change (if i = 0 then v i else (((1 : ℤˣ) : ℤ) : ℚ) * v i) = v i
        fin_cases i <;> simp)
      map_mul' g h := ModuleCat.hom_ext (LinearMap.ext fun (v : Fin 2 → ℚ) => funext fun i => by
        change (if i = 0 then v i else (((g * h : ℤˣ) : ℤ) : ℚ) * v i) =
          (if i = 0 then (if i = 0 then v i else ((h : ℤ) : ℚ) * v i)
            else ((g : ℤ) : ℚ) * (if i = 0 then v i else ((h : ℤ) : ℚ) * v i))
        fin_cases i <;> (simp; try ring)) }

/-- The first column of a matrix. -/
def firstColumn : matrices.X ⟶ column where
  hom := ModuleCat.ofHom
    { toFun := fun (b : M₂) i => b i 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  comm g := ModuleCat.hom_ext (LinearMap.ext fun (b : M₂) => funext fun i => by
    change conjBy g b i 0 = if i = 0 then b i 0 else ((g : ℤ) : ℚ) * b i 0
    fin_cases i <;> simp [conjBy])

/-- A moment map with invariants: reduced along `(a, b) ↦ diag(a, b)` at `(a, b) ↦ a`, the
matrices give their first column by the left ideal, and its invariants are `ℚ`; the two-sided
ideal would give zero, which is no reduction. -/
theorem isInvariantAlgebra_matrices :
    Bimod.IsInvariantAlgebra ℚ ℚ diagMap fstMap ∧
      ¬ Bimod.IsInvariantAlgebra ℚ PUnit.{1} diagMap fstMap := by
  let P := Bimod.restrictRight diagMap
  let Q := Bimod.restrictLeft fstMap
  let p : matrices.X ⊗ 𝟙_ (Action (ModuleCat.{0} ℚ) ℤˣ) ⟶ (P.tensorBimod Q).X :=
    coequalizer.π (P.actRight ▷ Q.X) ((α_ _ _ _).hom ≫ P.X ◁ Q.actLeft)
  let cl : matrices.X ⟶ (P.tensorBimod Q).X := (ρ_ matrices.X).inv ≫ p
  let d : (P.tensorBimod Q).X ⟶ column :=
    coequalizer.desc ((ρ_ matrices.X).hom ≫ firstColumn) (Action.hom_ext _ _
      (ModuleCat.MonoidalCategory.tensor_ext₃' fun (b : M₂) (r : ℚ × ℚ) (c : ℚ) => by
        change (fun i => (c • LinearMap.mul' ℚ M₂ (b ⊗ₜ[ℚ] diagAlgHom r)) i 0) =
          fun i => ((r.1 * c) • b) i 0
        rw [LinearMap.mul'_apply]
        funext i
        simp [diagAlgHom, Matrix.mul_apply, Fin.sum_univ_two]
        ring))
  have hd : ∀ (b : M₂) i, (d.hom.hom (cl.hom.hom b) : Fin 2 → ℚ) i = b i 0 := fun b i => by
    refine (congrArg (fun f : matrices.X ⊗ 𝟙_ (Action (ModuleCat.{0} ℚ) ℤˣ) ⟶ column =>
      (f.hom.hom (b ⊗ₜ[ℚ] (1 : ℚ)) : Fin 2 → ℚ) i) (coequalizer.π_desc _ _)).trans ?_
    change ((1 : ℚ) • b) i 0 = b i 0
    rw [one_smul]
  have hcl : ∀ (b : M₂) (r : ℚ × ℚ), cl.hom.hom (b * diagAlgHom r) = cl.hom.hom (r.1 • b) :=
    fun b r => by
    have h := congrArg (fun f : ((matrices.X ⊗ pairs.X) ⊗ 𝟙_ (Action (ModuleCat.{0} ℚ) ℤˣ) ⟶
        (P.tensorBimod Q).X) => f.hom.hom ((b ⊗ₜ[ℚ] r) ⊗ₜ[ℚ] (1 : ℚ)))
      (coequalizer.condition (P.actRight ▷ Q.X) ((α_ _ _ _).hom ≫ P.X ◁ Q.actLeft))
    change p.hom.hom (LinearMap.mul' ℚ M₂ (b ⊗ₜ[ℚ] diagAlgHom r) ⊗ₜ[ℚ] (1 : ℚ)) =
      p.hom.hom (b ⊗ₜ[ℚ] (r.1 * 1)) at h
    rw [LinearMap.mul'_apply] at h
    refine h.trans (congrArg p.hom.hom ?_)
    change b ⊗ₜ[ℚ] (r.1 * 1) = (r.1 • b) ⊗ₜ[ℚ] (1 : ℚ)
    rw [TensorProduct.smul_tmul]
    rfl
  have hsur : Function.Surjective cl.hom.hom := fun x => by
    have : Epi p := coequalizer.π_epi
    have : Epi p.hom := (Action.forget (ModuleCat.{0} ℚ) ℤˣ).map_epi p
    obtain ⟨t, rfl⟩ := (ModuleCat.epi_iff_surjective p.hom).1 this x
    exact ⟨(ρ_ matrices.X).hom.hom.hom t,
      congrArg p.hom.hom (congrArg (fun f : matrices.X ⊗ 𝟙_ (Action (ModuleCat.{0} ℚ) ℤˣ) ⟶ _ =>
        f.hom.hom t) (ρ_ matrices.X).hom_inv_id)⟩
  have hinj : ∀ b : M₂, (∀ i, b i 0 = 0) → cl.hom.hom b = 0 := fun b hb => by
    have h : b * diagAlgHom (0, 1) = b := by
      ext i j
      fin_cases j <;> simp [diagAlgHom, Matrix.mul_apply, Fin.sum_univ_two, hb i]
    refine (congrArg cl.hom.hom h).symm.trans ((hcl b (0, 1)).trans ?_)
    exact (congrArg cl.hom.hom (zero_smul ℚ b)).trans (LinearMap.map_zero _)
  have hone : ∀ a : ℚ, (a • Bimod.relTensorOne diagMap fstMap).hom.hom (1 : ℚ) =
      cl.hom.hom (a • (1 : M₂)) := fun a => by
    refine Eq.trans ?_ (LinearMap.map_smul cl.hom.hom a (1 : M₂)).symm
    change a • p.hom.hom ((algebraMap ℚ M₂ 1) ⊗ₜ[ℚ] (algebraMap ℚ ℚ 1)) =
      a • p.hom.hom ((1 : M₂) ⊗ₜ[ℚ] (1 : ℚ))
    rw [map_one, map_one]
  have hbij : Function.Bijective fun a : ℚ => a • Bimod.relTensorOne diagMap fstMap := by
    refine ⟨fun a a' h => ?_, fun f => ?_⟩
    · have h' := congrArg (fun x => (d.hom.hom x : Fin 2 → ℚ) 0)
        ((hone a).symm.trans ((congrArg (fun f : 𝟙_ (Action (ModuleCat.{0} ℚ) ℤˣ) ⟶
          (P.tensorBimod Q).X => f.hom.hom (1 : ℚ)) h).trans (hone a')))
      simpa [hd] using h'
    · obtain ⟨(b : M₂), hb⟩ := hsur (f.hom.hom (1 : ℚ))
      refine ⟨b 0 0, Action.hom_ext _ _ (ModuleCat.hom_ext (LinearMap.ext_ring ?_))⟩
      refine (hone _).trans (Eq.trans ?_ hb)
      refine sub_eq_zero.1 ?_
      refine (LinearMap.map_sub cl.hom.hom (b 0 0 • (1 : M₂)) b).symm.trans (hinj _ fun i => ?_)
      have hfix : (d.hom.hom (f.hom.hom (1 : ℚ)) : Fin 2 → ℚ) 1 =
          -(d.hom.hom (f.hom.hom (1 : ℚ)) : Fin 2 → ℚ) 1 := by
        have h := congrArg (fun g => ((g.hom (1 : ℚ)) : Fin 2 → ℚ) 1) ((f ≫ d).comm (-1))
        refine h.trans ?_
        change (if (1 : Fin 2) = 0 then (d.hom.hom (f.hom.hom (1 : ℚ)) : Fin 2 → ℚ) 1
          else (((-1 : ℤˣ) : ℤ) : ℚ) * (d.hom.hom (f.hom.hom (1 : ℚ)) : Fin 2 → ℚ) 1) = _
        simp
      rw [← hb, hd] at hfix
      fin_cases i
      · change b 0 0 * (1 : M₂) 0 0 - b 0 0 = 0
        simp
      · change b 0 0 * (1 : M₂) 1 0 - b 1 0 = 0
        simp
        linarith
  refine ⟨isInvariantAlgebra_scalars ℚ _ _ hbij, fun ⟨e, _⟩ => ?_⟩
  have h : (1 : ℚ) • Bimod.relTensorOne diagMap fstMap =
      (0 : ℚ) • Bimod.relTensorOne diagMap fstMap :=
    e.symm.injective (Subsingleton.elim _ _)
  exact one_ne_zero (α := ℚ) (hbij.1 h)

end Conjugation

section Moment

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞]
  [HasCoequalizers 𝒞] [∀ X : 𝒞, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : 𝒞, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {F : BraidedCategory.CoendAlgebra 𝒞}

/-- In a Hamiltonian reduction the product of invariants is everywhere defined and unique, so
the invariants are an algebra, whatever the bijection with `𝔸`. -/
theorem existsUnique_product {B C : Mon 𝒞} (φ : F.toMon ⟶ B) (ψ : F.toMon ⟶ C)
    (hφ : F.IsQuantumMomentMap φ.hom) (hψ : F.IsQuantumMomentMap ψ.hom)
    (f g : 𝟙_ 𝒞 ⟶ (Bimod.relTensor φ ψ).X) : ∃! h, Bimod.IsInvariantProduct φ ψ f g h :=
  BraidedCategory.CoendAlgebra.existsUnique_isInvariantProduct F φ ψ hφ hψ f g

/-- With the braided opposite of `D` on the right, the product of the classes of two elements of
`B ⊗ D` is the class of their product in the braided tensor product of `B` and `D`. -/
theorem isInvariantProduct_braidedTensor {B D : Mon 𝒞} (φ : F.toMon ⟶ B)
    (ψ : F.toMon ⟶ Mon.braidedOpposite D) (hφ : F.IsQuantumMomentMap φ.hom)
    (hψ : F.IsQuantumMomentMap ψ.hom) (f g : 𝟙_ 𝒞 ⟶ B.X ⊗ D.X) :
    let p := coequalizer.π ((B.X ◁ φ.hom ≫ μ) ▷ _)
      ((α_ _ _ _).hom ≫ B.X ◁ (ψ.hom ▷ _ ≫ μ))
    Bimod.IsInvariantProduct φ ψ (f ≫ p) (g ≫ p)
      (((λ_ (𝟙_ 𝒞)).inv ≫ (f ⊗ₘ g) ≫ (α_ B.X D.X (B.X ⊗ D.X)).hom ≫
          B.X ◁ ((α_ D.X B.X D.X).inv ≫ (β_ B.X D.X).inv ▷ D.X ≫ (α_ B.X D.X D.X).hom ≫
            B.X ◁ μ) ≫ (α_ B.X B.X D.X).inv ≫ μ ▷ D.X) ≫ p) := by
  have h := BraidedCategory.CoendAlgebra.isInvariantProduct_relTensorCls F φ ψ hφ hψ f g
  rw [BraidedCategory.CoendAlgebra.crossedMul_braidedOpposite] at h
  exact h

/-- A coend algebra whose identity is a quantum moment map reduces along it, at a counit, to the
endomorphisms of the unit object. -/
theorem isHamiltonianReduction_id_counit (k : Type w) [CommSemiring k] [Preadditive 𝒞]
    [Linear k 𝒞] (h : F.IsQuantumMomentMap (A := F.toMon.X) (𝟙 F.X))
    (ε : F.toMon ⟶ Mon.trivial 𝒞) :
    Bimod.IsHamiltonianReduction k (End (𝟙_ 𝒞))ᵐᵒᵖ (𝟙 F.toMon) ε :=
  ⟨h, QuantumMomentMapSanity.isQuantumMomentMap_unit F _ (IsMonHom.one_hom ε.hom)
    (IsMonHom.mul_hom ε.hom), isInvariantAlgebra_character k ε⟩

end Moment

section VectorSpaces

attribute [local instance] preservesColimits_tensorRight
attribute [local instance] ModuleCat.MonModuleEquivalenceAlgebra.inverseObj

variable (k : Type) [Field k]

/-- The coend algebra `k` of vector spaces. -/
abbrev vectF : BraidedCategory.CoendAlgebra (ModuleCat.{0} k) :=
  CoendAlgebraSanity.coendAlgebraModuleCat k

theorem vectF_one : (vectF k).one = 𝟙 _ := by
  change (λ_ _).inv ≫ (ρ_ _).hom = _
  monoidal

/-- The map `k ⟶ B` of the coend algebra of vector spaces to an algebra by its unit. -/
def vectUnit (B : Mon (ModuleCat.{0} k)) : (vectF k).toMon ⟶ B :=
  Mon.Hom.mk' η[B.X]
    (by
      change (vectF k).one ≫ η[B.X] = η[B.X]
      rw [vectF_one]
      exact Category.id_comp _)
    (by
      change (λ_ _).hom ≫ η[B.X] = (η[B.X] ⊗ₘ η[B.X]) ≫ μ[B.X]
      rw [MonoidalCategory.tensorHom_def', Category.assoc, MonObj.one_mul, leftUnitor_naturality])

/-- The unit map of an algebra of vector spaces is a quantum moment map. -/
theorem isQuantumMomentMap_vectUnit (B : Mon (ModuleCat.{0} k)) :
    (vectF k).IsQuantumMomentMap (vectUnit k B).hom := by
  have h := QuantumMomentMapSanity.isQuantumMomentMap_comp_one (vectF k) (A := B.X) (𝟙 _)
    ((Category.comp_id _).trans (vectF_one k)) ((Category.comp_id _).trans (by
      change (λ_ (𝟙_ (ModuleCat.{0} k))).hom = (𝟙 (𝟙_ (ModuleCat.{0} k)) ⊗ₘ 𝟙 _) ≫ _
      rw [id_tensorHom_id, Category.id_comp]))
  have e : (vectUnit k B).hom = 𝟙 (𝟙_ (ModuleCat.{0} k)) ≫ η[B.X] := (Category.id_comp η[B.X]).symm
  rw [e]
  exact h

/-- In vector spaces every algebra is the Hamiltonian reduction of itself along the coend algebra
`k`, at the trivial algebra. -/
theorem isHamiltonianReduction_moduleCat (A : Type) [Ring A] [Algebra k A] :
    Bimod.IsHamiltonianReduction k A (vectUnit k (algMon k A))
      (vectUnit k (Mon.trivial (ModuleCat.{0} k))) :=
  ⟨isQuantumMomentMap_vectUnit k _, isQuantumMomentMap_vectUnit k _,
    isInvariantAlgebra_algebra k A⟩

/-- The zero algebra is not the Hamiltonian reduction of `k` along the coend algebra. -/
theorem not_isHamiltonianReduction_punit :
    ¬ Bimod.IsHamiltonianReduction k PUnit.{1} (vectUnit k (algMon k k))
      (vectUnit k (Mon.trivial (ModuleCat.{0} k))) := by
  rintro ⟨-, -, e, -⟩
  obtain ⟨-, -, e', -⟩ := isHamiltonianReduction_moduleCat k k
  exact one_ne_zero (α := k) ((e'.trans e.symm).injective (Subsingleton.elim _ _))

/-- In vector spaces the Hamiltonian reduction with trivial first algebra and any second algebra
`C` is the opposite of `C`. -/
theorem isHamiltonianReduction_moduleCat_opposite (C : Type) [Ring C] [Algebra k C] :
    Bimod.IsHamiltonianReduction k Cᵐᵒᵖ (vectUnit k (Mon.trivial (ModuleCat.{0} k)))
      (vectUnit k (algMon k C)) :=
  ⟨isQuantumMomentMap_vectUnit k _, isQuantumMomentMap_vectUnit k _,
    isInvariantAlgebra_opposite k C⟩

/-- Two algebras with the same Hamiltonian reduction are isomorphic. -/
theorem exists_mulEquiv_of_isHamiltonianReduction {𝒞 : Type u} [Category.{v} 𝒞]
    [MonoidalCategory 𝒞] [BraidedCategory 𝒞] [HasCoequalizers 𝒞]
    [∀ X : 𝒞, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : 𝒞, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    (K : Type w) [CommSemiring K] [Preadditive 𝒞] [Linear K 𝒞]
    {F : BraidedCategory.CoendAlgebra 𝒞} {B C : Mon 𝒞} {φ : F.toMon ⟶ B} {ψ : F.toMon ⟶ C}
    {𝔸 𝔸' : Type*} [Semiring 𝔸] [Algebra K 𝔸] [Semiring 𝔸'] [Algebra K 𝔸']
    (h : Bimod.IsHamiltonianReduction K 𝔸 φ ψ) (h' : Bimod.IsHamiltonianReduction K 𝔸' φ ψ) :
    Nonempty (𝔸 ≃ₐ[K] 𝔸') := by
  obtain ⟨-, -, e, he⟩ := h
  obtain ⟨-, -, e', he'⟩ := h'
  refine ⟨AlgEquiv.ofLinearEquiv (e.trans e'.symm) ?_ fun a b => ?_⟩
  · have hm : ∀ a b, (e.trans e'.symm) (a * b) = (e.trans e'.symm) a * (e.trans e'.symm) b :=
      fun a b => e'.injective (by
        have := (he a b _).2 rfl
        rw [← e'.apply_symm_apply (e a), ← e'.apply_symm_apply (e b)] at this
        simpa using (he' _ _ _).1 this)
    obtain ⟨x, hx⟩ := (e.trans e'.symm).surjective 1
    have := hm 1 x
    rw [_root_.one_mul, hx, _root_.mul_one] at this
    exact this.symm
  · exact e'.injective (by
      have := (he a b _).2 rfl
      rw [← e'.apply_symm_apply (e a), ← e'.apply_symm_apply (e b)] at this
      simpa using (he' _ _ _).1 this)

/-- The algebra of the quiver with two arrows out of one vertex: the matrices of size `3` that
vanish off the first column and the diagonal. -/
def quiverAlgebra : Subalgebra k (Matrix (Fin 3) (Fin 3) k) where
  carrier := {M | M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 1 2 = 0 ∧ M 2 1 = 0}
  mul_mem' := by
    rintro M N ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩
    simp [Matrix.mul_apply, Fin.sum_univ_three, a, b, c, d, a', b', c', d']
  one_mem' := by simp
  add_mem' := by
    rintro M N ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩
    simp [a, b, c, d, a', b', c', d']
  zero_mem' := by simp
  algebraMap_mem' r := by simp [Matrix.algebraMap_matrix_apply]

/-- Two orthogonal idempotents that kill every element of square zero from the right. -/
def RightKilled (R : Type) [Ring R] : Prop :=
  ∃ x y : R, x * x = x ∧ y * y = y ∧ x * y = 0 ∧ x ≠ 0 ∧ y ≠ 0 ∧
    ∀ n : R, n * n = 0 → n * x = 0 ∧ n * y = 0

/-- That algebra is not isomorphic to its opposite. -/
theorem not_algEquiv_quiverAlgebra_opposite :
    IsEmpty ((quiverAlgebra k)ᵐᵒᵖ ≃ₐ[k] quiverAlgebra k) := by
  refine ⟨fun e => ?_⟩
  have hr : RightKilled (quiverAlgebra k) := by
    refine ⟨⟨Matrix.single 1 1 1, by simp [quiverAlgebra]⟩,
      ⟨Matrix.single 2 2 1, by simp [quiverAlgebra]⟩, by ext1; simp, by ext1; simp,
      by ext1; simp, fun h => ?_, fun h => ?_, fun n hn => ?_⟩
    · simpa using congrArg (fun M : quiverAlgebra k => (M : Matrix (Fin 3) (Fin 3) k) 1 1) h
    · simpa using congrArg (fun M : quiverAlgebra k => (M : Matrix (Fin 3) (Fin 3) k) 2 2) h
    · obtain ⟨M, a, b, c, d⟩ := n
      have hM : M * M = 0 := congrArg Subtype.val hn
      have h₁ := congrFun (congrFun hM 1) 1
      have h₂ := congrFun (congrFun hM 2) 2
      simp [Matrix.mul_apply, Fin.sum_univ_three, a, b, c, d] at h₁ h₂
      constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, a, b, c, d, h₁, h₂]
  obtain ⟨x, y, hx, hy, hxy, hx0, hy0, hn⟩ := hr
  have hx' := congrArg MulOpposite.unop (congrArg e.symm hx)
  have hy' := congrArg MulOpposite.unop (congrArg e.symm hy)
  have hxy' := congrArg MulOpposite.unop (congrArg e.symm hxy)
  simp only [map_mul, MulOpposite.unop_mul, map_zero, MulOpposite.unop_zero] at hx' hy' hxy'
  have key : ∀ z : quiverAlgebra k, z ≠ 0 → z * z = z →
      (∀ n : quiverAlgebra k, n * n = 0 → z * n = 0) → (z : Matrix (Fin 3) (Fin 3) k) 0 0 = 1 := by
    rintro ⟨M, a, b, c, d⟩ h0 hz hkill
    have hM : M * M = M := congrArg Subtype.val hz
    have h₁ := congrArg Subtype.val (hkill ⟨Matrix.single 1 0 1, by simp [quiverAlgebra]⟩
      (by ext1; simp))
    have h₂ := congrArg Subtype.val (hkill ⟨Matrix.single 2 0 1, by simp [quiverAlgebra]⟩
      (by ext1; simp))
    have h11 : M 1 1 = 0 := by simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun h₁ 1) 0
    have h22 : M 2 2 = 0 := by simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun h₂ 2) 0
    have h00 := congrFun (congrFun hM 0) 0
    have h10 := congrFun (congrFun hM 1) 0
    have h20 := congrFun (congrFun hM 2) 0
    simp [Matrix.mul_apply, Fin.sum_univ_three, a, b, h11, h22, c, d] at h00 h10 h20
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp h00 with h | h
    · refine absurd ?_ h0
      rw [h] at h10 h20
      simp only [mul_zero] at h10 h20
      ext i j
      fin_cases i <;> fin_cases j <;> simp [a, b, c, d, h, h11, h22, h10.symm, h20.symm]
    · exact h
  have kill : ∀ z : quiverAlgebra k, (∀ n, n * n = 0 → n * z = 0) →
      ∀ n : quiverAlgebra k, n * n = 0 → (e.symm z).unop * n = 0 := fun z hz n hn => by
    have h := hz (e (MulOpposite.op n)) (by rw [← map_mul, ← MulOpposite.op_mul, hn]; simp)
    simpa using congrArg MulOpposite.unop (congrArg e.symm h)
  have ex := key _ (fun h => hx0 (e.symm.injective (by simpa using h))) hx'
    (kill x fun n hm => (hn n hm).1)
  have ey := key _ (fun h => hy0 (e.symm.injective (by simpa using h))) hy'
    (kill y fun n hm => (hn n hm).2)
  have h := congrFun (congrFun (congrArg Subtype.val hxy') 0) 0
  have my := ((e.symm y).unop).2
  simp [Matrix.mul_apply, Fin.sum_univ_three, ex, ey, my.1, my.2.1] at h

/-- The order in the second factor matters: the algebra of that quiver is not the Hamiltonian
reduction with itself as second algebra, only its opposite is. -/
theorem not_isHamiltonianReduction_quiverAlgebra :
    ¬ Bimod.IsHamiltonianReduction k (quiverAlgebra k)
      (vectUnit k (Mon.trivial (ModuleCat.{0} k))) (vectUnit k (algMon k (quiverAlgebra k))) :=
  fun h => (exists_mulEquiv_of_isHamiltonianReduction k
    (isHamiltonianReduction_moduleCat_opposite k (quiverAlgebra k)) h).elim
      (not_algEquiv_quiverAlgebra_opposite k).false

end VectorSpaces

section FiniteGroup

open CoendAlgebraLemmas

variable (k : Type) [Field k] (G : Type) [Group G] [Finite G]

/-- The functions on a finite group, with conjugation, as a representation of finite dimension. -/
def functionsFD : FDRep k G where
  V := FGModuleCat.of k (G → k)
  ρ :=
    { toFun := fun g => FGModuleCat.ofHom ((functionRep k G).ρ g).hom
      map_one' := ObjectProperty.hom_ext _ ((functionRep k G).ρ.map_one)
      map_mul' := fun g h => ObjectProperty.hom_ext _ ((functionRep k G).ρ.map_mul g h) }

/-- A map of the underlying representations as a map of representations of finite dimension. -/
def fdPre {X Y : FDRep k G} (f : (fdInclusion k G).obj X ⟶ (fdInclusion k G).obj Y) : X ⟶ Y where
  hom := ObjectProperty.homMk f.hom
  comm g := ObjectProperty.hom_ext _ (f.comm g)

omit [Finite G] in
/-- Maps of representations of finite dimension agree when their underlying maps do. -/
theorem fd_ext {X Y : FDRep k G} {f g : X ⟶ Y}
    (h : (fdInclusion k G).map f = (fdInclusion k G).map g) : f = g :=
  Action.Hom.ext (ObjectProperty.hom_ext _ (congrArg Action.Hom.hom h))

/-- The coend algebra of the representations of finite dimension of a finite group: the functions
on the group, with conjugation, the matrix coefficients and the pointwise product. -/
def repCoend : BraidedCategory.CoendAlgebra (FDRep k G) :=
  .mk (functionsFD k G) (fun V _ => fdPre k G (coefficient V))
    (fun M g hg => by
      obtain ⟨h, hh, hu⟩ :=
        (ReflectionEquationAlgebraSanity.groupAlgebraOfFunctions k G).universal
          ((fdInclusion k G).obj M) (fun V _ => (fdInclusion k G).map (g V))
          (fun V W _ _ f => (Functor.map_comp _ _ _).symm.trans
            ((congrArg _ (hg V W f)).trans (Functor.map_comp _ _ _)))
      refine ⟨fdPre k G (X := functionsFD k G) h, fun V _ => fd_ext k G (hh V), fun h' hh' => ?_⟩
      exact fd_ext k G (hu ((fdInclusion k G).map h') fun V _ =>
        (Functor.map_comp (fdInclusion k G) _ _).symm.trans
          (congrArg (fdInclusion k G).map (hh' V))))
    (fun V W _ _ f => fd_ext k G (coefficient_dinatural V W f))
    (fdPre k G (X := functionsFD k G ⊗ functionsFD k G) (Y := functionsFD k G)
      μ[(functionMon k G).X])
    (fun {M f g} h => by
      classical
      have := Fintype.ofFinite G
      refine Action.Hom.ext (ObjectProperty.hom_ext _ (ModuleCat.hom_ext
        (TensorProduct.ext' fun a b => ?_)))
      let R := regularRep k G
      let e₁ : R.V.obj := (Pi.single 1 1 : G → k)
      have hs : ∀ a : G → k, ∃ ξ, (coefficient R).hom.hom (ξ ⊗ₜ[k] e₁) = a := fun a => by
        obtain ⟨ξ, hξ, -⟩ := evaluation_nondegenerate R (dotProductBilin k k a)
        refine ⟨ξ, funext fun x => ?_⟩
        have he : (R.ρ x e₁ : G → k) = Pi.single x 1 := funext fun y => by
          change (Pi.single 1 1 : G → k) (x⁻¹ * y) = _
          simp [Pi.single_apply, inv_mul_eq_one, eq_comm]
        rw [coefficient_apply, hξ, he]
        change a ⬝ᵥ Pi.single x 1 = a x
        simp
      obtain ⟨ξ, rfl⟩ := hs a
      obtain ⟨ζ, rfl⟩ := hs b
      exact congrArg (fun t => t.hom.hom.hom ((ξ ⊗ₜ[k] e₁) ⊗ₜ[k] (ζ ⊗ₜ[k] e₁))) (h R R))
    (fun V W _ _ => fd_ext k G
      ((ReflectionEquationAlgebraSanity.groupAlgebraOfFunctions k G).mul_ι V W))
    (fdPre k G (X := 𝟙_ (FDRep k G)) (Y := functionsFD k G) η[(functionMon k G).X])
    (fd_ext k G (ReflectionEquationAlgebraSanity.groupAlgebraOfFunctions k G).one_eq)
    (fd_ext k G (MonObj.one_mul (functionMon k G).X))
    (fd_ext k G (MonObj.mul_one (functionMon k G).X))
    (fd_ext k G (MonObj.mul_assoc (functionMon k G).X))

omit [Finite G] in
/-- Tensoring with a representation of finite dimension preserves colimits. -/
theorem preservesColimits_tensorLeft_fdRep (X : FDRep k G) : PreservesColimitsOfSize.{0, 0} (tensorLeft X) := by
  let _ : ExactPairing (Xᘁ : FDRep k G) X := BraidedCategory.exactPairing_swap X (Xᘁ : FDRep k G)
  have : (tensorLeft X).IsLeftAdjoint := (tensorLeftAdjunction (Xᘁ : FDRep k G) X).isLeftAdjoint
  infer_instance

omit [Finite G] in
/-- Tensoring with a representation of finite dimension on the right preserves colimits. -/
theorem preservesColimits_tensorRight_fdRep (X : FDRep k G) : PreservesColimitsOfSize.{0, 0} (tensorRight X) := by
  have := preservesColimits_tensorLeft_fdRep k G X
  exact preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

attribute [local instance] preservesColimits_tensorLeft_fdRep preservesColimits_tensorRight_fdRep

/-- The functions on `G × G`, with conjugation in the first variable and translation in the
second. -/
def pairFns : FDRep k G where
  V := FGModuleCat.of k (G × G → k)
  ρ :=
    { toFun := fun g => FGModuleCat.ofHom
        (LinearMap.funLeft k k fun p : G × G => (g⁻¹ * p.1 * g, g⁻¹ * p.2))
      map_one' := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun b => funext fun p => by
        simp; rfl))
      map_mul' := fun g h => ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun b =>
        funext fun p => by
          change (show G × G → k from b) ((g * h)⁻¹ * p.1 * (g * h), (g * h)⁻¹ * p.2) =
            (show G × G → k from b) (h⁻¹ * (g⁻¹ * p.1 * g) * h, h⁻¹ * (g⁻¹ * p.2))
          simp [_root_.mul_assoc])) }

/-- Those functions as an algebra, with the pointwise product. -/
def pairMon : Mon (FDRep k G) where
  X := pairFns k G
  mon :=
    { one := ⟨FGModuleCat.ofHom (LinearMap.toSpanSingleton k (G × G → k) 1), fun g =>
        ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext_ring (funext fun x => rfl)))⟩
      mul := ⟨FGModuleCat.ofHom (LinearMap.mul' k (G × G → k)), fun g =>
        ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext' fun a b => funext fun x => rfl))⟩
      one_mul := Action.Hom.ext (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext'
        fun (a : k) (b : G × G → k) => funext fun x => by
          change a * 1 * b x = a * b x
          rw [_root_.mul_one])))
      mul_one := Action.Hom.ext (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext'
        fun (b : G × G → k) (a : k) => funext fun x => by
          change b x * (a * 1) = a * b x
          rw [_root_.mul_one, mul_comm])))
      mul_assoc := Action.Hom.ext (ObjectProperty.hom_ext _ (ModuleCat.hom_ext
        (TensorProduct.ext_threefold fun a b c => funext fun x => _root_.mul_assoc _ _ _))) }

/-- The moment map `r ↦ r ∘ fst`. -/
def fstFns : (repCoend k G).toMon ⟶ pairMon k G :=
  let m : functionsFD k G ⟶ pairFns k G :=
    ⟨FGModuleCat.ofHom (LinearMap.funLeft k k Prod.fst), fun g => rfl⟩
  Mon.Hom.mk' m
    (Action.Hom.ext (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext_ring rfl))))
    (Action.Hom.ext (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext'
      fun a b => funext fun x => rfl))))

/-- The counit: the value at `1`. -/
def evalOne : (repCoend k G).toMon ⟶ Mon.trivial (FDRep k G) :=
  let m : functionsFD k G ⟶ 𝟙_ (FDRep k G) :=
    ⟨FGModuleCat.ofHom (LinearMap.proj (1 : G)), fun g => ObjectProperty.hom_ext _ (ModuleCat.hom_ext
      (LinearMap.ext fun (a : G → k) => by
        change a (g⁻¹ * 1 * g) = a 1
        simp))⟩
  Mon.Hom.mk' m
    (Action.Hom.ext (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext_ring
      (by
        change (1 : k) • ((1 : G → k) 1) = (1 : k)
        exact one_smul k _)))))
    (Action.Hom.ext (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext'
      fun a b => rfl))))

/-- The pullback along the projection and the counit are quantum moment maps. -/
theorem isQuantumMomentMap_fstFns : (repCoend k G).IsQuantumMomentMap (fstFns k G).hom ∧
    (repCoend k G).IsQuantumMomentMap (evalOne k G).hom := by
  refine ⟨(QuantumMomentMapSanity.isQuantumMomentMap_iff_central _ _).2
    ⟨IsMonHom.one_hom (fstFns k G).hom, IsMonHom.mul_hom (fstFns k G).hom, fun X _ => ?_⟩,
    QuantumMomentMapSanity.isQuantumMomentMap_unit _ _ (IsMonHom.one_hom (evalOne k G).hom)
      (IsMonHom.mul_hom (evalOne k G).hom)⟩
  refine congrArg (fun t => (pairMon k G).X ◁ ((repCoend k G).2 X ≫ (fstFns k G).hom) ≫ t) ?_
  exact Action.Hom.ext (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext'
    fun a b => funext fun x => mul_comm _ _)))

/-- The functions on `G × G` reduced along the projection at the counit: the quotient by
`B φ(ker ε)` is the functions on `G`, translated, and its invariants are the constants. -/
theorem isHamiltonianReduction_groupFunctions :
    Bimod.IsHamiltonianReduction k k (fstFns k G) (evalOne k G) := by
  classical
  refine ⟨(isQuantumMomentMap_fstFns k G).1, (isQuantumMomentMap_fstFns k G).2, isInvariantAlgebra_scalars k _ _ ?_⟩
  let φ := fstFns k G
  let ψ := evalOne k G
  let P := Bimod.restrictRight φ
  let Q := Bimod.restrictLeft ψ
  let p : pairFns k G ⊗ 𝟙_ (FDRep k G) ⟶ (Bimod.relTensor φ ψ).X :=
    coequalizer.π (P.actRight ▷ Q.X) ((α_ _ _ _).hom ≫ P.X ◁ Q.actLeft)
  let cl : pairFns k G ⟶ (Bimod.relTensor φ ψ).X := (ρ_ _).inv ≫ p
  let restr : pairFns k G ⟶ regularRep k G :=
    ⟨FGModuleCat.ofHom (LinearMap.funLeft k k fun y => ((1 : G), y)), fun g =>
      ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun (b : G × G → k) =>
        funext fun y => by
          change b (g⁻¹ * 1 * g, g⁻¹ * y) = b (1, g⁻¹ * y)
          simp))⟩
  let lift : regularRep k G ⟶ pairFns k G :=
    ⟨FGModuleCat.ofHom (LinearMap.funLeft k k Prod.snd), fun g => rfl⟩
  let d : (Bimod.relTensor φ ψ).X ⟶ regularRep k G :=
    coequalizer.desc ((ρ_ _).hom ≫ restr) (Action.Hom.ext (ObjectProperty.hom_ext _
      (ModuleCat.hom_ext (TensorProduct.ext_threefold fun (b : G × G → k) (r : G → k) (c : k) =>
        funext fun y => by
          change c * LinearMap.mul' k (G × G → k) (b ⊗ₜ[k] (fun x => r x.1)) (1, y) =
            (show k from (λ_ (𝟙_ (ModuleCat k))).hom.hom (r 1 ⊗ₜ[k] c)) * b (1, y)
          rw [LinearMap.mul'_apply]
          change c * (b (1, y) * r 1) = (r 1 * c) * b (1, y)
          ring))))
  have hcl : ∀ (b : G × G → k) (r : G → k),
      cl.hom.hom.hom (b * fun x => r x.1) = cl.hom.hom.hom (r 1 • b) := fun b r => by
    have h := congrArg (fun f : ((pairFns k G ⊗ functionsFD k G) ⊗ 𝟙_ (FDRep k G) ⟶
        (P.tensorBimod Q).X) => f.hom.hom.hom ((b ⊗ₜ[k] r) ⊗ₜ[k] (1 : k)))
      (coequalizer.condition (P.actRight ▷ Q.X) ((α_ _ _ _).hom ≫ P.X ◁ Q.actLeft))
    change p.hom.hom.hom (LinearMap.mul' k (G × G → k) (b ⊗ₜ[k] (fun x => r x.1)) ⊗ₜ[k] (1 : k)) =
      p.hom.hom.hom (b ⊗ₜ[k] (r 1 * 1)) at h
    rw [LinearMap.mul'_apply] at h
    refine h.trans (congrArg p.hom.hom.hom ?_)
    change b ⊗ₜ[k] (r 1 * 1) = (r 1 • b) ⊗ₜ[k] (1 : k)
    rw [TensorProduct.smul_tmul]
    rfl
  have hkill : ∀ b : G × G → k, (∀ y, b (1, y) = 0) → cl.hom.hom.hom b = 0 := fun b hb => by
    have h : b = b * fun x => (1 - Pi.single (1 : G) 1 : G → k) x.1 := funext fun ⟨x, y⟩ => by
      by_cases hx : x = 1
      · subst hx; simp [hb]
      · simp [hx]
    rw [h]
    refine (hcl b _).trans ?_
    have h0 : ((1 - Pi.single (1 : G) 1 : G → k) 1) • b = 0 := by simp
    rw [h0]
    exact LinearMap.map_zero _
  have hdl : d ≫ lift ≫ cl = 𝟙 (Bimod.relTensor φ ψ).X := by
    refine coequalizer.hom_ext ?_
    refine (cancel_epi (ρ_ (pairFns k G)).inv).1 ?_
    change (ρ_ _).inv ≫ p ≫ d ≫ lift ≫ cl = cl ≫ 𝟙 _
    rw [show p ≫ d ≫ lift ≫ cl = ((ρ_ _).hom ≫ restr) ≫ lift ≫ cl from
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ lift ≫ cl) (coequalizer.π_desc _ _))]
    rw [Category.assoc, Iso.inv_hom_id_assoc, Category.comp_id]
    refine Action.Hom.ext (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext
      fun (b : G × G → k) => ?_)))
    refine sub_eq_zero.1 ((LinearMap.map_sub cl.hom.hom.hom (fun x => b (1, x.2)) b).symm.trans
      (hkill _ fun y => ?_))
    change b (1, y) - b (1, y) = 0
    exact sub_self _
  have hone : ∀ a : k, ((a • Bimod.relTensorOne φ ψ) ≫ d).hom.hom.hom (1 : k) =
      fun _ : G => a := fun a => by
    rw [Linear.smul_comp]
    change a • ((Bimod.relTensorOne φ ψ ≫ d).hom.hom.hom (1 : k)) = _
    have h : Bimod.relTensorOne φ ψ ≫ d = (λ_ (𝟙_ (FDRep k G))).inv ≫
        (η[(pairMon k G).X] ⊗ₘ η[(Mon.trivial (FDRep k G)).X]) ≫ (ρ_ _).hom ≫ restr := by
      simp only [Bimod.relTensorOne, Category.assoc]
      exact congrArg (fun t => (λ_ _).inv ≫ (_ ⊗ₘ _) ≫ t) (coequalizer.π_desc _ _)
    rw [h]
    funext y
    change a * ((1 : k) * ((1 : k) * 1)) = a
    simp
  refine ⟨fun a a' h => ?_, fun f => ?_⟩
  · have := congrArg (fun t => (show G → k from ((t ≫ d).hom.hom.hom (1 : k))) 1) h
    exact (congrFun (hone a) 1).symm.trans (this.trans (congrFun (hone a') 1))
  · let c : G → k := (f ≫ d).hom.hom.hom (1 : k)
    refine ⟨c 1, ?_⟩
    have hc : ∀ y, c y = c 1 := fun y => by
      have h := congrArg (fun g => (show G → k from g.hom.hom (1 : k)) y) ((f ≫ d).comm y)
      change c y = c (y⁻¹ * y) at h
      simpa using h
    have he : (c 1 • Bimod.relTensorOne φ ψ) ≫ d = f ≫ d :=
      Action.Hom.ext (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext_ring
        ((hone _).trans (funext fun y => (hc y).symm)))))
    have h2 := congrArg (· ≫ lift ≫ cl) he
    simp only [Category.assoc, hdl] at h2
    exact ((Category.comp_id _).symm.trans h2).trans (Category.comp_id _)

/-- That reduction is not zero. -/
theorem not_isHamiltonianReduction_groupFunctions_punit :
    ¬ Bimod.IsHamiltonianReduction k PUnit.{1} (fstFns k G) (evalOne k G) := fun h => by
  obtain ⟨e⟩ := exists_mulEquiv_of_isHamiltonianReduction k
    (isHamiltonianReduction_groupFunctions k G) h
  exact one_ne_zero (α := k) (e.injective (Subsingleton.elim _ _))

end FiniteGroup

section Diagonal

open SharedLemmasB.HamiltonianReduction Checks.NoncentralMoment

/-- The first map has to be a moment map: functions on the group with two elements act on matrices
through diagonal ones, which are not central, and there is no Hamiltonian reduction along this map
of algebras, although the invariants may form an algebra. -/
theorem exists_isInvariantAlgebra_not_isHamiltonianReduction :
    ∃ (F : BraidedCategory.CoendAlgebra (Action (ModuleCat.{0} ℚ) ℤˣ))
      (B C : Mon (Action (ModuleCat.{0} ℚ) ℤˣ)) (φ : F.toMon ⟶ B) (ψ : F.toMon ⟶ C),
      F.IsQuantumMomentMap ψ.hom ∧ Bimod.IsInvariantAlgebra ℚ PUnit.{1} φ ψ ∧
        ¬ Bimod.IsHamiltonianReduction ℚ PUnit.{1} φ ψ := by
  have : Nontrivial ℤˣ := ⟨1, -1, by decide⟩
  obtain ⟨C, ψ, h⟩ :=
    Checks.NoncentralMoment.exists_isInvariantAlgebra_not_isHamiltonianReduction ℚ ℤˣ
  exact ⟨_, _, C, _, ψ, h⟩

/-- The second map has to be a moment map: the same with the two maps exchanged. -/
theorem exists_isInvariantAlgebra_not_isHamiltonianReduction_right :
    ∃ (F : BraidedCategory.CoendAlgebra (Action (ModuleCat.{0} ℚ) ℤˣ))
      (B C : Mon (Action (ModuleCat.{0} ℚ) ℤˣ)) (φ : F.toMon ⟶ B) (ψ : F.toMon ⟶ C),
      F.IsQuantumMomentMap φ.hom ∧ Bimod.IsInvariantAlgebra ℚ PUnit.{1} φ ψ ∧
        ¬ Bimod.IsHamiltonianReduction ℚ PUnit.{1} φ ψ := by
  have : Nontrivial ℤˣ := ⟨1, -1, by decide⟩
  let _ : MulSemiringAction ℤˣ PUnit.{1} :=
    { PUnit.distribMulAction, PUnit.mulDistribMulAction with }
  let m : (ℤˣ → ℚ) →ₐ[ℚ] PUnit.{1} :=
    { toFun := fun _ => 0
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let φ := momentHom m fun _ _ => rfl
  refine ⟨_, _, _, φ, diagonalHom ℚ ℤˣ, isQuantumMomentMap φ, ?_,
    fun h => not_isQuantumMomentMap_diagonalHom ℚ ℤˣ h.2.1⟩
  have h0 : 𝟙 (Bimod.relTensor φ (diagonalHom ℚ ℤˣ)).X = 0 := coequalizer.hom_ext
    (Action.Hom.ext (ModuleCat.hom_ext (TensorProduct.ext' fun a b => by
      rw [show a ⊗ₜ[ℚ] b = 0 from TensorProduct.zero_tmul _ b, map_zero, map_zero])))
  have h1 (f g : 𝟙_ (Action (ModuleCat.{0} ℚ) ℤˣ) ⟶ (Bimod.relTensor φ (diagonalHom ℚ ℤˣ)).X) :
      f = g := by
    rw [← Category.comp_id f, ← Category.comp_id g, h0, comp_zero, comp_zero]
  exact ⟨⟨⟨⟨fun _ => 0, fun _ _ => (add_zero 0).symm⟩, fun _ _ => (smul_zero _).symm⟩, fun _ => 0,
    fun _ => rfl, fun _ => h1 _ _⟩, fun a b h => ⟨fun _ => h1 _ _, fun _ =>
      ⟨𝟙 _, h1 _ _, h1 _ _⟩⟩⟩

end Diagonal

end

end HamiltonianReductionSanity
