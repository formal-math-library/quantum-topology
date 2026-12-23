/-
One-object symmetric monoidal categories of commutative monoids.
-/
import Canon.CategoryTheory.Monoidal.Free.StrongBraidedFunctor
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Quotient
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic

/-!
# One-object symmetric monoidal categories

The one-object category `BM M` of a commutative monoid `M`, with tensor product the
multiplication of `M`, is symmetric monoidal.  A monoid map `M →* End (𝟙_ C)` gives a symmetric
monoidal functor `BM M ⥤ C` at the unit object.  The file collects these, the one-object discrete
category `D1`, the categories `B(ℕ, +)` and `B(ℤ/2)` and the reduction functor between them: the
material of the examples of free symmetric monoidal categories on a generating endomorphism of
the unit, with and without a relation.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace FreeEndUnitExample

/-- The one-object category of a commutative monoid `M`. -/
def BM (M : Type) [CommMonoid M] : Type := SingleObj M

namespace BM

variable {M : Type} [CommMonoid M]

/-- `B M` is a category: composition `f ≫ g` is the product `g * f` in `M`. -/
instance : Category (BM M) := inferInstanceAs (Category (SingleObj M))

/-- The object of `B M`. -/
def pt : BM M := SingleObj.star M

/-- The morphism of `B M` named by an element of `M`. -/
def hom {X Y : BM M} (m : M) : X ⟶ Y := m

/-- The element of `M` that a morphism of `B M` is. -/
def elt {X Y : BM M} (f : X ⟶ Y) : M := f

/-- The morphism named by `m` is `m`. -/
@[simp]
lemma elt_hom {X Y : BM M} (m : M) : elt (hom m : X ⟶ Y) = m := rfl

/-- A morphism is named by its element. -/
@[simp]
lemma hom_elt {X Y : BM M} (f : X ⟶ Y) : hom (elt f) = f := rfl

/-- Composition in `B M` is the product in `M`, in the opposite order. -/
@[simp]
lemma elt_comp {X Y Z : BM M} (f : X ⟶ Y) (g : Y ⟶ Z) : elt (f ≫ g) = elt g * elt f := rfl

/-- The identity of `B M` is the unit of `M`. -/
@[simp]
lemma elt_id (X : BM M) : elt (𝟙 X) = 1 := rfl

/-- Two morphisms of `B M` with the same element are equal. -/
lemma hom_ext {X Y : BM M} {f g : X ⟶ Y} (h : elt f = elt g) : f = g := h

/-- The identity isomorphism between any two objects of `B M`. -/
def oneIso (X Y : BM M) : X ≅ Y where
  hom := hom 1
  inv := hom 1
  hom_inv_id := mul_one (1 : M)
  inv_hom_id := mul_one (1 : M)

/-- The forward map of `oneIso` is the unit of `M`. -/
@[simp]
lemma elt_oneIso_hom (X Y : BM M) : elt (oneIso X Y).hom = 1 := rfl

/-- The backward map of `oneIso` is the unit of `M`. -/
@[simp]
lemma elt_oneIso_inv (X Y : BM M) : elt (oneIso X Y).inv = 1 := rfl

/-- `B M` is monoidal: the tensor product of morphisms is the product in `M`. -/
instance : MonoidalCategory (BM M) where
  tensorObj _ _ := pt
  whiskerLeft _ _ _ f := hom (elt f)
  whiskerRight f _ := hom (elt f)
  tensorHom f g := hom (elt f * elt g)
  tensorUnit := pt
  associator _ _ _ := oneIso _ _
  leftUnitor _ := oneIso _ _
  rightUnitor _ := oneIso _ _
  tensorHom_def _ _ := hom_ext (by simp [mul_comm])
  id_tensorHom_id _ _ := hom_ext (by simp)
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext (by simp [mul_mul_mul_comm])
  whiskerLeft_id _ _ := hom_ext (by simp)
  id_whiskerRight _ _ := hom_ext (by simp)
  associator_naturality _ _ _ := hom_ext (by simp [mul_assoc])
  leftUnitor_naturality _ := hom_ext (by simp)
  rightUnitor_naturality _ := hom_ext (by simp)
  pentagon _ _ _ _ := hom_ext (by simp)
  triangle _ _ := hom_ext (by simp)

/-- Whiskering on the left leaves the element unchanged. -/
@[simp]
lemma elt_whiskerLeft (X : BM M) {Y Z : BM M} (f : Y ⟶ Z) : elt (X ◁ f) = elt f := rfl

/-- Whiskering on the right leaves the element unchanged. -/
@[simp]
lemma elt_whiskerRight {X Y : BM M} (f : X ⟶ Y) (Z : BM M) : elt (f ▷ Z) = elt f := rfl

/-- The tensor product of morphisms is the product in `M`. -/
@[simp]
lemma elt_tensorHom {X Y Z W : BM M} (f : X ⟶ Y) (g : Z ⟶ W) :
    elt (f ⊗ₘ g) = elt f * elt g := rfl

/-- The associator is the unit of `M`. -/
@[simp]
lemma elt_associator_hom (X Y Z : BM M) : elt (α_ X Y Z).hom = 1 := rfl

/-- The inverse associator is the unit of `M`. -/
@[simp]
lemma elt_associator_inv (X Y Z : BM M) : elt (α_ X Y Z).inv = 1 := rfl

/-- The left unitor is the unit of `M`. -/
@[simp]
lemma elt_leftUnitor_hom (X : BM M) : elt (λ_ X).hom = 1 := rfl

/-- The inverse left unitor is the unit of `M`. -/
@[simp]
lemma elt_leftUnitor_inv (X : BM M) : elt (λ_ X).inv = 1 := rfl

/-- The right unitor is the unit of `M`. -/
@[simp]
lemma elt_rightUnitor_hom (X : BM M) : elt (ρ_ X).hom = 1 := rfl

/-- The inverse right unitor is the unit of `M`. -/
@[simp]
lemma elt_rightUnitor_inv (X : BM M) : elt (ρ_ X).inv = 1 := rfl

/-- `B M` is symmetric monoidal, with identity braiding (`M` is commutative). -/
instance : SymmetricCategory (BM M) where
  braiding _ _ := oneIso _ _
  braiding_naturality_right _ _ _ _ := hom_ext (by simp)
  braiding_naturality_left _ _ := hom_ext (by simp)
  hexagon_forward _ _ _ := hom_ext (by simp)
  hexagon_reverse _ _ _ := hom_ext (by simp)
  symmetry _ _ := hom_ext (by simp)

/-- The braiding is the unit of `M`. -/
@[simp]
lemma elt_braiding_hom (X Y : BM M) : elt (β_ X Y).hom = 1 := rfl

end BM

/-- The one-object discrete symmetric monoidal category: a copy of `Discrete PUnit` with a name
of its own, so that the symmetric structure below is not an instance on a type of Mathlib. -/
def D1 : Type := Discrete PUnit.{1}

instance : Category D1 := inferInstanceAs (Category (Discrete PUnit.{1}))

instance : MonoidalCategory D1 := inferInstanceAs (MonoidalCategory (Discrete PUnit.{1}))

instance : BraidedCategory D1 := inferInstanceAs (BraidedCategory (Discrete PUnit.{1}))

instance : Subsingleton D1 := inferInstanceAs (Subsingleton (Discrete PUnit.{1}))

instance (X Y : D1) : Subsingleton (X ⟶ Y) :=
  inferInstanceAs (Subsingleton ((show Discrete PUnit.{1} from X) ⟶ show Discrete PUnit.{1} from Y))

/-- `D1` is symmetric monoidal (all its morphisms are identities). -/
instance : SymmetricCategory D1 :=
  { (inferInstance : BraidedCategory D1) with symmetry := fun _ _ => Subsingleton.elim _ _ }

section Unit

universe v' u'

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C]

/-- The structure map `μ` of a symmetric monoidal functor out of `D1` is forced by `ε`. -/
lemma whiskerRight_ε_μ [SymmetricCategory C] (Θ : StrongBraidedFunctor D1 C) :
    ε Θ.obj.toFunctor ▷ Θ.obj.obj (𝟙_ D1) ≫ μ Θ.obj.toFunctor (𝟙_ D1) (𝟙_ D1) =
      (λ_ _).hom := by
  have h₀ : (λ_ (𝟙_ D1)).hom = 𝟙 (𝟙_ D1) := Subsingleton.elim _ _
  have h : Θ.obj.toFunctor.map (λ_ (𝟙_ D1)).hom = 𝟙 (Θ.obj.obj (𝟙_ D1)) :=
    (congrArg Θ.obj.toFunctor.map h₀).trans (Θ.obj.toFunctor.map_id _)
  have h₁ := left_unitality Θ.obj.toFunctor (𝟙_ D1)
  exact (h₁.trans (by
    refine congrArg (_ ≫ ·) ?_
    exact (congrArg (_ ≫ ·) h).trans (Category.comp_id _))).symm

/-- Endomorphisms of the unit act alike on the two sides of `λ_ (𝟙_ C)`. -/
lemma whiskerRight_leftUnitor (g : 𝟙_ C ⟶ 𝟙_ C) :
    g ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ g := by
  rw [unitors_equal, rightUnitor_naturality]

/-- The associativity constraint of `λ_ (𝟙_ C)` as a multiplication on `𝟙_ C`. -/
lemma leftUnitor_unit_assoc :
    (λ_ (𝟙_ C)).hom ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom ≫ 𝟙 _ =
      (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom := by
  rw [Category.comp_id]
  monoidal_coherence

/-- The left unit law of `λ_ (𝟙_ C)` as a multiplication on `𝟙_ C`. -/
lemma leftUnitor_unit_left :
    (λ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C) ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom ≫ 𝟙 _ := by
  simp

/-- The right unit law of `λ_ (𝟙_ C)` as a multiplication on `𝟙_ C`. -/
lemma leftUnitor_unit_right :
    (ρ_ (𝟙_ C)).hom = 𝟙_ C ◁ 𝟙 (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom ≫ 𝟙 _ := by
  simp [unitors_equal]

/-- The braiding of `𝟙_ C` with itself is invisible after `λ_ (𝟙_ C)`. -/
lemma leftUnitor_unit_braiding [BraidedCategory C] :
    (λ_ (𝟙_ C)).hom ≫ 𝟙 _ = (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom := by
  rw [Category.comp_id, braiding_leftUnitor, unitors_equal]

end Unit

section FromEnd

universe v' u'

variable {M : Type} [CommMonoid M] {C : Type u'} [Category.{v'} C] [MonoidalCategory C]

/-- The functor `B M ⥤ C` at the unit object of `C`, given by a monoid map `M → End (𝟙_ C)`. -/
abbrev unitFunctor (φ : M →* End (𝟙_ C)) : BM M ⥤ C :=
  { obj := fun _ => 𝟙_ C
    map := fun f => φ (BM.elt f)
    map_id := fun _ => map_one φ
    map_comp := fun f g => by rw [BM.elt_comp, map_mul, End.mul_def] }

/-- `unitFunctor φ` sends a morphism to the image of its element under `φ`. -/
lemma unitFunctor_map (φ : M →* End (𝟙_ C)) {X Y : BM M} (f : X ⟶ Y) :
    (unitFunctor φ).map f = φ (BM.elt f) := rfl

/-- `unitFunctor φ` sends a morphism whose element is `1` to the identity. -/
lemma unitFunctor_map_eq_id (φ : M →* End (𝟙_ C)) {X Y : BM M} (f : X ⟶ Y)
    (hf : BM.elt f = 1) : (unitFunctor φ).map f = 𝟙 (𝟙_ C) := by
  rw [unitFunctor_map, hf, map_one, End.one_def]

variable [SymmetricCategory C]

/-- `unitFunctor φ` is lax braided monoidal (strength: `unitSBF`), with `ε = 𝟙` and
`μ = λ_ (𝟙_ C)`. -/
instance unitFunctor_laxBraided (φ : M →* End (𝟙_ C)) : (unitFunctor φ).LaxBraided where
  ε := 𝟙 _
  μ _ _ := (λ_ (𝟙_ C)).hom
  μ_natural_left f _ := by
    rw [unitFunctor_map, unitFunctor_map, BM.elt_whiskerRight]
    exact whiskerRight_leftUnitor _
  μ_natural_right _ f := by
    rw [unitFunctor_map, unitFunctor_map, BM.elt_whiskerLeft]
    exact leftUnitor_naturality _
  associativity _ _ _ := by
    rw [unitFunctor_map, BM.elt_associator_hom, map_one, End.one_def]
    exact leftUnitor_unit_assoc
  left_unitality _ := by
    rw [unitFunctor_map, BM.elt_leftUnitor_hom, map_one, End.one_def]
    exact leftUnitor_unit_left
  right_unitality _ := by
    rw [unitFunctor_map, BM.elt_rightUnitor_hom, map_one, End.one_def]
    exact leftUnitor_unit_right
  braided _ _ := by
    rw [unitFunctor_map, BM.elt_braiding_hom, map_one, End.one_def]
    exact leftUnitor_unit_braiding

/-- `unitFunctor φ` as an object of `Fun^{⊗,sym}(B M, C)`. -/
def unitSBF (φ : M →* End (𝟙_ C)) : StrongBraidedFunctor (BM M) C :=
  ⟨LaxBraidedFunctor.of (unitFunctor φ), show IsIso (𝟙 _) from inferInstance,
    fun _ _ => show IsIso (λ_ (𝟙_ C)).hom from inferInstance⟩

end FromEnd

section Helpers

universe v' u'

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C]

/-- The unit map of a lax monoidal functor intertwines `λ_ (𝟙_ C)` with its `μ` at the unit. -/
lemma leftUnitor_ε {F : Type*} [Category F] [MonoidalCategory F] (Θ : F ⥤ C) [Θ.LaxMonoidal] :
    (λ_ (𝟙_ C)).hom ≫ ε Θ = (ε Θ ⊗ₘ ε Θ) ≫ μ Θ (𝟙_ F) (𝟙_ F) ≫ Θ.map (λ_ (𝟙_ F)).hom := by
  rw [tensorHom_def', Category.assoc, ← left_unitality, leftUnitor_naturality]

/-- The identity symmetric monoidal functor. -/
def idSBF (D : Type*) [Category D] [MonoidalCategory D] [BraidedCategory D] :
    StrongBraidedFunctor D D :=
  ⟨{ toFunctor := 𝟭 D }, show IsIso (𝟙 _) from inferInstance,
    fun _ _ => show IsIso (𝟙 _) from inferInstance⟩

end Helpers

section Graph

universe v' u'

/-- `B(ℕ, +)`: one object, the morphisms the natural numbers, composition and tensor product
both addition. -/
abbrev BN : Type := BM (Multiplicative ℕ)

/-- The unique functor `D1 ⥤ B(ℕ, +)`. -/
abbrev jD1 : D1 ⥤ BN :=
  { obj := fun _ => BM.pt
    map := fun _ => 𝟙 _
    map_comp := fun _ _ => (Category.comp_id _).symm }

/-- `jD1` sends every morphism to `0 ∈ ℕ`. -/
@[simp]
lemma elt_jD1_map {X Y : D1} (f : X ⟶ Y) : BM.elt (jD1.map f) = 1 := rfl

/-- `jD1` is monoidal, with identity structure maps. -/
def jD1CoreMonoidal : jD1.CoreMonoidal where
  εIso := BM.oneIso _ _
  μIso _ _ := BM.oneIso _ _
  μIso_hom_natural_left _ _ := BM.hom_ext (by simp)
  μIso_hom_natural_right _ _ := BM.hom_ext (by simp)
  associativity _ _ _ := BM.hom_ext (by simp)
  left_unitality _ := BM.hom_ext (by simp)
  right_unitality _ := BM.hom_ext (by simp)

/-- `jD1` is braided (symmetric) monoidal. -/
instance : jD1.Braided :=
  { jD1CoreMonoidal.toMonoidal with braided := fun _ _ => rfl }

/-- The source and target of the generating morphism: the unit object of `D1`. -/
abbrev sD1 : Unit → D1 := fun _ => 𝟙_ D1

/-- The generating morphism `f : 𝟙 → 𝟙` of `B(ℕ, +)`: the number `1`. -/
def genBN : ∀ f : Unit, jD1.obj (sD1 f) ⟶ jD1.obj (sD1 f) :=
  fun _ => BM.hom (Multiplicative.ofAdd 1)

/-- The generating morphism is the number `1`. -/
@[simp]
lemma elt_genBN (f : Unit) : BM.elt (genBN f) = Multiplicative.ofAdd 1 := rfl

/-- Non-degeneracy: the generating morphism is not the identity. -/
theorem genBN_ne_id : genBN () ≠ 𝟙 _ := fun h =>
  absurd (congrArg BM.elt h) (by decide)

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The number `n` as an endomorphism of the object of `B(ℕ, +)`. -/
abbrev homBN (n : ℕ) : (BM.pt : BN) ⟶ BM.pt := BM.hom (Multiplicative.ofAdd n)

omit [MonoidalCategory C] [SymmetricCategory C] in
/-- A functor out of `B(ℕ, +)` sends `n + 1` to the composite of its values at `1` and `n`. -/
lemma map_homBN_succ (Φ : BN ⥤ C) (n : ℕ) :
    Φ.map (homBN (n + 1)) = Φ.map (homBN 1) ≫ Φ.map (homBN n) := by
  rw [← Φ.map_comp]
  rfl

omit [MonoidalCategory C] [SymmetricCategory C] in
/-- A morphism at the object of `B(ℕ, +)` commuting with the values at `1` commutes with all. -/
lemma comm_of_gen {Φ Ψ : BN ⥤ C} (a : Φ.obj BM.pt ⟶ Ψ.obj BM.pt)
    (h : Φ.map (homBN 1) ≫ a = a ≫ Ψ.map (homBN 1)) (n : ℕ) :
    Φ.map (homBN n) ≫ a = a ≫ Ψ.map (homBN n) := by
  induction n with
  | zero =>
    rw [show homBN 0 = 𝟙 _ from rfl, Φ.map_id, Ψ.map_id, Category.id_comp, Category.comp_id]
  | succ n ih =>
    rw [map_homBN_succ Φ, map_homBN_succ Ψ, Category.assoc, ih, reassoc_of% h]

omit [SymmetricCategory C] in
/-- The value at `1` of `unitFunctor` at the powers of an endomorphism `g` of the unit is `g`. -/
lemma unitFunctor_powersHom_map_one (g : End (𝟙_ C)) :
    (unitFunctor (powersHom (End (𝟙_ C)) g)).map (genBN ()) = g := by
  rw [unitFunctor_map, elt_genBN, powersHom_apply, toAdd_ofAdd, pow_one]

end Graph

section Presentation

universe v' u'

/-- `B(ℤ/2)`: one object, the morphisms the residues mod `2`, composition and tensor product
both addition. -/
abbrev BZ2 : Type := BM (Multiplicative (ZMod 2))

/-- Reduction mod `2`, as a monoid map `(ℕ, +) → (ℤ/2, +)`. -/
def red : Multiplicative ℕ →* Multiplicative (ZMod 2) :=
  AddMonoidHom.toMultiplicative (Nat.castAddMonoidHom (ZMod 2))

/-- Reduction sends `n` to its residue. -/
@[simp]
lemma red_ofAdd (n : ℕ) : red (Multiplicative.ofAdd n) = Multiplicative.ofAdd (n : ZMod 2) :=
  rfl

/-- The reduction functor `S : B(ℕ, +) ⥤ B(ℤ/2)`. -/
abbrev sZ2 : BN ⥤ BZ2 :=
  { obj := fun _ => BM.pt
    map := fun f => BM.hom (red (BM.elt f))
    map_id := fun _ => map_one red
    map_comp := fun f g => map_mul red (BM.elt g) (BM.elt f) }

/-- `S` reduces the element mod `2`. -/
@[simp]
lemma elt_sZ2_map {X Y : BN} (f : X ⟶ Y) : BM.elt (sZ2.map f) = red (BM.elt f) := rfl

/-- `sZ2` is monoidal, with identity structure maps. -/
def sZ2CoreMonoidal : sZ2.CoreMonoidal where
  εIso := BM.oneIso _ _
  μIso _ _ := BM.oneIso _ _
  μIso_hom_natural_left _ _ := BM.hom_ext (by simp)
  μIso_hom_natural_right _ _ := BM.hom_ext (by simp)
  associativity _ _ _ := BM.hom_ext (by simp)
  left_unitality _ := BM.hom_ext (by simp)
  right_unitality _ := BM.hom_ext (by simp)

/-- `sZ2` is braided (symmetric) monoidal. -/
instance : sZ2.Braided :=
  { sZ2CoreMonoidal.toMonoidal with braided := fun _ _ => BM.hom_ext (by simp; rfl) }

/-- The relation `G₂ = {(f ∘ f, id)}`: the pair `(2, 0)` of endomorphisms of `B(ℕ, +)`. -/
def relZ2 : HomRel BN := fun _ _ f₁ f₂ =>
  BM.elt f₁ = Multiplicative.ofAdd 2 ∧ BM.elt f₂ = Multiplicative.ofAdd 0

/-- Non-degeneracy: the relation relates two distinct morphisms, `2 ≠ 0`. -/
theorem relZ2_two_zero : relZ2 (homBN 2) (homBN 0) ∧ homBN 2 ≠ homBN 0 :=
  ⟨⟨rfl, rfl⟩, fun h => absurd (congrArg BM.elt h) (by decide)⟩

/-- Non-degeneracy: `S` does not collapse the generator, `S 1 ≠ id` in `B(ℤ/2)`. -/
theorem sZ2_map_homBN_one_ne_id : sZ2.map (homBN 1) ≠ 𝟙 _ := fun h =>
  absurd (congrArg BM.elt h) (by decide)

/-- `S` identifies each related pair. -/
theorem sZ2_map_rel ⦃X Y : BN⦄ (f₁ f₂ : X ⟶ Y) (h : relZ2 f₁ f₂) : sZ2.map f₁ = sZ2.map f₂ :=
  BM.hom_ext (by rw [elt_sZ2_map, elt_sZ2_map, h.1, h.2]; decide)

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The generator of a symmetric monoidal functor out of `B(ℕ, +)`, carried to `𝟙_ C`. -/
noncomputable def genEndN (Φ : StrongBraidedFunctor BN C) : End (𝟙_ C) :=
  haveI := Φ.property.1
  ε Φ.obj.toFunctor ≫ Φ.obj.map (homBN 1) ≫ inv (ε Φ.obj.toFunctor)

/-- `genEndN Φ ^ n` is the value of `Φ` at `n`, carried to `𝟙_ C`. -/
lemma genEndN_pow (Φ : StrongBraidedFunctor BN C) (n : ℕ) :
    (genEndN Φ ^ n : End (𝟙_ C)) ≫ ε Φ.obj.toFunctor =
      ε Φ.obj.toFunctor ≫ Φ.obj.map (homBN n) := by
  have := Φ.property.1
  induction n with
  | zero =>
    have h₀ : Φ.obj.map (homBN 0) = 𝟙 _ := Φ.obj.toFunctor.map_id _
    rw [h₀, pow_zero, End.one_def, Category.id_comp]
    exact (Category.comp_id _).symm
  | succ n ih =>
    rw [pow_succ, End.mul_def, Category.assoc, ih, map_homBN_succ Φ.obj.toFunctor, genEndN]
    simp

/-- The monoid map `(ℤ/2, +) → End (𝟙_ C)` of an involution `g`. -/
def z2Hom (g : End (𝟙_ C)) (hg : g ^ 2 = 1) : Multiplicative (ZMod 2) →* End (𝟙_ C) where
  toFun z := g ^ (Multiplicative.toAdd z).val
  map_one' := by simp
  map_mul' x y := by
    rw [toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ hg, pow_add]

omit [SymmetricCategory C] in
/-- `z2Hom g` at the residue of `n` is `g ^ n`. -/
lemma z2Hom_red (g : End (𝟙_ C)) (hg : g ^ 2 = 1) (n : ℕ) :
    z2Hom g hg (red (Multiplicative.ofAdd n)) = g ^ n := by
  change g ^ (n : ZMod 2).val = g ^ n
  rw [ZMod.val_natCast, ← pow_eq_pow_mod _ hg]

end Presentation

end FreeEndUnitExample
