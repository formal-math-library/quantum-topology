/-
The linearisation of a category: squared norms, dimensions and components.
-/
import Canon.Lemmas.Bicategory.LinearisationJoin
import Canon.Lemmas.Bicategory.LinearisationLinear
import Canon.Lemmas.Bicategory.Presemisimple.ComponentDim
import Canon.Lemmas.CategoryTheory.Bicategory.SquaredNorm
import Mathlib.Tactic.LinearCombination

/-!
# Dimensions in the linearisation of a category

In the linearisation over a field `k` of a category `C`, a 1-morphism given by an isomorphism of
`C` has squared norm `1`.  So when all morphisms between two objects are isomorphisms, the
category of 1-morphisms between them has dimension their number.

For the orbit category of the group with two elements this gives a bicategory with two simple
objects that are not equivalent and lie in one component, with categories of endomorphisms of
dimensions `2` and `1`.  For the join of two copies of that group both dimensions are `2`.

## Main results

* `CategoryTheory.Linearisation.squaredNorm_eq_one`, `CategoryTheory.Linearisation.homDim_eq_card`.
* `CategoryTheory.OrbitZ2.sameComponent`, `CategoryTheory.OrbitZ2.not_sameComponent`,
  `CategoryTheory.OrbitZ2.homDim_free`, `CategoryTheory.OrbitZ2.homDim_point`,
  `CategoryTheory.OrbitZ2.dim_eq_zero`.
* `CategoryTheory.JoinZ2.dim_eq`: the linearisation of the join has dimension `1 / 2`.
-/

universe u v w

namespace CategoryTheory

open Bicategory

namespace Linearisation

variable {k : Type u} [Field k] {C : Type w} [Category.{v} C] {a b : Linearisation k C}

variable (k C) in
/-- The linearisation over a field is a linear 2-category: a space of 2-morphisms is a subspace
of the field, and whiskering does not change scalars. -/
theorem locallyLinear : LocallyLinear k (Linearisation k C) where
  homFinite _ _ := ⟨fun f g => Module.Finite.of_injective
    ({ toFun := scalar, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      (f ⟶ g) →ₗ[k] k) fun _ _ h => hom_ext h⟩
  whiskerLeft_add _ _ _ _ _ := rfl
  whiskerLeft_smul _ _ _ _ _ := rfl
  add_whiskerRight _ _ _ := rfl
  smul_whiskerRight _ _ _ := rfl

/-- The scalar of a 2-endomorphism of a 1-morphism of the linearisation is its scalar in `k`. -/
theorem endScalar_eq_scalar {f : a ⟶ b} (x : f ⟶ f) : endScalar k x = scalar x := by
  have h : 𝟙 f ≠ 0 ∧ ∃ c : k, x = c • 𝟙 f :=
    ⟨fun h => one_ne_zero (congrArg scalar h), scalar x, hom_ext (mul_one _).symm⟩
  rw [endScalar, dif_pos h]
  exact ((congrArg scalar h.2.choose_spec).trans (mul_one _)).symm

/-- Every choice of adjunctions `f ⊣ g ⊣ h` and of a 2-isomorphism `f ≅ h` in the linearisation
gives the squared norm `1`. -/
theorem squaredNormWith_eq_one {f : a ⟶ b} {g : b ⟶ a} {h : a ⟶ b} (adj₁ : f ⊣ g)
    (adj₂ : g ⊣ h) (i : f ≅ h) : squaredNormWith k adj₁ adj₂ i = 1 := by
  have h₁ := scalar_unit_mul_scalar_counit adj₁
  have h₂ := scalar_unit_mul_scalar_counit adj₂
  have h₃ : scalar i.hom * scalar i.inv = 1 :=
    (scalar_comp _ _).symm.trans ((congrArg scalar i.hom_inv_id).trans (scalar_id _))
  rw [squaredNormWith, endScalar_eq_scalar, endScalar_eq_scalar]
  simp only [scalar_comp, scalar_whiskerLeft, scalar_whiskerRight]
  linear_combination (scalar adj₂.unit * scalar adj₂.counit * scalar i.hom * scalar i.inv) * h₁ +
    (scalar i.hom * scalar i.inv) * h₂ + h₃

/-- A 1-morphism of the linearisation given by an isomorphism of `C` has squared norm `1`. -/
theorem squaredNorm_eq_one (g : a ⟶ b) [IsIso g.as] : squaredNorm k g = 1 :=
  squaredNorm_eq_of_forall k (f := g) (g := Hom.mk (inv g.as)) (h := g)
    (adjunctionOfIso (asIso g.as)) (adjunctionOfIso (asIso g.as).symm) (Iso.refl g)
    fun _ _ adj₁ adj₂ i => squaredNormWith_eq_one adj₁ adj₂ i

/-- Two 1-morphisms of the linearisation with the same morphism of `C` are equal. -/
theorem hom_eq_of_as_eq {f g : a ⟶ b} (h : f.as = g.as) : f = g := by
  cases f
  cases g
  exact congrArg Hom.mk h

/-- If all morphisms of `C` between two objects are isomorphisms and they are finite in number,
the category of 1-morphisms between these objects in the linearisation has dimension their
number: its simple objects, one for each morphism, have squared norm `1`. -/
theorem homDim_eq_card [Fintype (a.as ⟶ b.as)] (h : ∀ f : a.as ⟶ b.as, IsIso f) :
    homDim k a b = (Fintype.card (a.as ⟶ b.as) : k) := by
  let e : {x : Quotient (isIsomorphicSetoid (a ⟶ b)) // Simple x.out} ≃ (a.as ⟶ b.as) :=
    Equiv.ofBijective (fun x => x.1.out.as)
      ⟨fun x y h => Subtype.ext (Quotient.out_inj.1 (hom_eq_of_as_eq h)),
        fun f => ⟨⟨Quotient.mk _ (Hom.mk f), simple _⟩, congrArg Hom.as
          (eq_of_iso (Quotient.mk_out (s := isIsomorphicSetoid _) (Hom.mk f : a ⟶ b)).some)⟩⟩
  rw [homDim]
  refine (finsum_comp_equiv e
    (f := fun f : a.as ⟶ b.as => squaredNorm k (A := a) (B := b) (Hom.mk f))).trans ?_
  have h1 : ∀ f : a.as ⟶ b.as, squaredNorm k (A := a) (B := b) (Hom.mk f) = 1 := fun f =>
    haveI : IsIso (Hom.mk f : a ⟶ b).as := h f
    squaredNorm_eq_one _
  simp only [h1, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]

end Linearisation

namespace OrbitZ2

variable {k : Type u} [Field k]

/-- Every endomorphism of an orbit is an isomorphism. -/
theorem isIso_end : ∀ {X : OrbitZ2} (f : X ⟶ X), IsIso f
  | free, f =>
    have h : (show ZMod 2 from f) + (show ZMod 2 from f) = 0 :=
      (by decide : ∀ z : ZMod 2, z + z = 0) f
    ⟨f, h, h⟩
  | point, _ => ⟨(), rfl, rfl⟩

/-- The endomorphisms of an orbit are finite in number. -/
instance fintypeEnd : ∀ X : OrbitZ2, Fintype (X ⟶ X)
  | free => inferInstanceAs (Fintype (ZMod 2))
  | point => inferInstanceAs (Fintype Unit)

variable (k) in
/-- The free orbit, as a simple object of the linearisation of the orbit category. -/
def freeObj : {X : Linearisation k OrbitZ2 // IsSimple X} := ⟨⟨free⟩, isSimple _⟩

variable (k) in
/-- The point, as a simple object of the linearisation of the orbit category. -/
def pointObj : {X : Linearisation k OrbitZ2 // IsSimple X} := ⟨⟨point⟩, isSimple _⟩

/-- The free orbit and the point lie in the same component: there is a 1-morphism from the free
orbit to the point, and no 1-morphism of the linearisation is zero. -/
theorem sameComponent : SameComponent (freeObj k) (pointObj k) :=
  ⟨Linearisation.Hom.mk (), Linearisation.not_isZero _⟩

/-- There is no 1-morphism from the point to the free orbit. -/
theorem not_sameComponent : ¬SameComponent (pointObj k) (freeObj k) := fun ⟨f, _⟩ =>
  Empty.elim f.as

/-- The linearisation of the orbit category has one component. -/
instance uniqueSimpleComponents : Unique (SimpleComponents (Linearisation k OrbitZ2)) where
  default := Quot.mk _ (freeObj k)
  uniq q := Quot.inductionOn q fun X => by
    rcases X with ⟨⟨_ | _⟩, hX⟩
    · rfl
    · exact (Quot.sound sameComponent).symm

/-- The category of endomorphisms of the free orbit has dimension `2`. -/
theorem homDim_free : homDim k (⟨free⟩ : Linearisation k OrbitZ2) ⟨free⟩ = 2 := by
  rw [Linearisation.homDim_eq_card fun f => isIso_end f]
  exact congrArg (Nat.cast (R := k)) (ZMod.card 2)

/-- The category of endomorphisms of the point has dimension `1`. -/
theorem homDim_point : homDim k (⟨point⟩ : Linearisation k OrbitZ2) ⟨point⟩ = 1 := by
  rw [Linearisation.homDim_eq_card fun f => isIso_end f]
  exact (congrArg (Nat.cast (R := k)) Fintype.card_unit).trans Nat.cast_one

/-- The component of the linearisation of the orbit category has no dimension: its two simple
objects have categories of endomorphisms of different dimensions. -/
theorem componentDim_eq_zero (c : SimpleComponents (Linearisation k OrbitZ2)) :
    componentDim k c = 0 :=
  Bicategory.componentDim_eq_zero k (freeObj k) (pointObj k) (Subsingleton.elim _ _)
    (Subsingleton.elim _ _) (by
      rw [show homDim k (freeObj k).1 (freeObj k).1 = 2 from homDim_free,
        show homDim k (pointObj k).1 (pointObj k).1 = 1 from homDim_point]
      exact fun h => one_ne_zero (α := k) (by linear_combination h))

/-- The linearisation of the orbit category has dimension `0`, by the convention for a component
whose simple objects have categories of endomorphisms of different dimensions. -/
theorem dim_eq_zero : dim (Linearisation k OrbitZ2) k = 0 := by
  rw [dim, finsum_unique, componentDim_eq_zero, inv_zero]

end OrbitZ2

namespace JoinZ2

variable {k : Type u} [Field k]

variable (k) in
/-- The first object of the join, as a simple object of its linearisation. -/
def leftObj : {X : Linearisation k JoinZ2 // IsSimple X} := ⟨⟨left⟩, isSimple _⟩

variable (k) in
/-- The second object of the join, as a simple object of its linearisation. -/
def rightObj : {X : Linearisation k JoinZ2 // IsSimple X} := ⟨⟨right⟩, isSimple _⟩

/-- The two objects of the join lie in the same component. -/
theorem sameComponent : SameComponent (leftObj k) (rightObj k) :=
  ⟨arrow, Linearisation.not_isZero _⟩

/-- The linearisation of the join has one component. -/
instance uniqueSimpleComponents : Unique (SimpleComponents (Linearisation k JoinZ2)) where
  default := Quot.mk _ (leftObj k)
  uniq q := Quot.inductionOn q fun X => by
    rcases X with ⟨⟨_ | _⟩, hX⟩
    · rfl
    · exact (Quot.sound sameComponent).symm

/-- The category of endomorphisms of each object of the join has dimension `2`. -/
theorem homDim_eq (X : Linearisation k JoinZ2) : homDim k X X = 2 := by
  rw [Linearisation.homDim_eq_card fun f => isIso_end f]
  exact congrArg (Nat.cast (R := k)) (card_end X.as)

/-- The linearisation of the join has dimension `1 / 2`: it has one component, whose two simple
objects have categories of endomorphisms of dimension `2`. -/
theorem dim_eq : dim (Linearisation k JoinZ2) k = 2⁻¹ := by
  rw [dim, finsum_unique, componentDim_eq k fun X _ => homDim_eq X.1]

end JoinZ2

end CategoryTheory
