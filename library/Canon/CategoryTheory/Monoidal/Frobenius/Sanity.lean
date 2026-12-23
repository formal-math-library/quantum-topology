import Canon.CategoryTheory.Monoidal.Frobenius
import Canon.Frobenius.Category
import Canon.Frobenius.Hom
import Canon.Lemmas.Frobenius.Examples
import Canon.Lemmas.Frobenius.Handle
import Canon.Lemmas.Frobenius.ModuleCatObject
import Canon.Lemmas.Frobenius.TensorSquare
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Category.RelCat
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Tests of Frobenius objects, their homomorphisms and their categories

* Consequences of the two Frobenius equations: the comultiplication is the copairing `η ≫ Δ`
  followed by a multiplication on either side, and the copairing and the pairing `μ ≫ ε` satisfy
  the two zigzag identities, so a Frobenius object is dual to itself.
* Neither of the two Frobenius equations follows from the other: an endofunctor of the category
  of sets and relations is a monoid and a comonoid that satisfies the first one only, and in the
  opposite category the second one only.
* In the cartesian monoidal category of types only one-point types are Frobenius objects.
* In the category of modules over a commutative ring the form `ε (a b)` of a Frobenius object is
  nondegenerate and represents every linear form; Frobenius homomorphisms are the linear maps
  that preserve unit, products, counit and coproducts, and they are bijective; a Frobenius object
  is symmetric exactly if `ε (a b) = ε (b a)`.
* Comparison with Frobenius algebras over a commutative ring: an algebra with a coalgebra
  structure is a Frobenius algebra (`FrobeniusAlgebra`) exactly if it is a Frobenius object of the
  category of modules, and it is symmetric exactly if that object is; Frobenius homomorphisms
  are the homomorphisms of Frobenius algebras given by linear maps (`FrobeniusAlgebra.IsHom`);
  the morphisms of commutative Frobenius algebras (`CommFrobAlgCat`) are those of their
  commutative Frobenius objects.
* Examples: `ℚ × ℚ` with the trace form (commutative, symmetric; its Frobenius endomorphisms
  are the identity and the exchange of factors), the `2 × 2` matrices with the trace (symmetric,
  not commutative, `Δ ≫ μ` is twice the identity), the `2 × 2` matrices with a twisted trace
  (not symmetric), the unit object.  The form `(a, b) ↦ a` on `ℚ × ℚ` is degenerate and gives
  no Frobenius object.
* The category of Frobenius objects: morphisms are the Frobenius homomorphisms, composed as in
  the underlying category; isomorphisms are detected on underlying morphisms; over modules every
  morphism is an isomorphism.
* Commutative Frobenius objects form a full subcategory; a Frobenius object lies in it exactly if
  its multiplication is commutative; in a symmetric monoidal category this is the same as being
  cocommutative.  Group algebras of finite commutative groups and the dual numbers are examples.
-/

namespace CategoryTheory.FrobeniusSanity

open CategoryTheory MonoidalCategory MonObj ComonObj

open scoped TensorProduct

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-! ### Frobenius objects: first consequences -/

/-- The comultiplication of a Frobenius object is the copairing `η ≫ Δ` followed by a
multiplication on the right. -/
theorem comul_eq_copairing_mul (X : C) [FrobeniusObj X] :
    Δ[X] = (λ_ X).inv ≫ (η[X] ≫ Δ[X]) ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ[X] := by
  rw [comp_whiskerRight, Category.assoc, ← FrobeniusObj.mul_comul X, ← Category.assoc,
    ← Category.assoc, Category.assoc _ _ μ[X], MonObj.one_mul, Iso.inv_hom_id, Category.id_comp]

/-- The comultiplication of a Frobenius object is the copairing `η ≫ Δ` followed by a
multiplication on the left. -/
theorem comul_eq_mul_copairing (X : C) [FrobeniusObj X] :
    Δ[X] = (ρ_ X).inv ≫ X ◁ (η[X] ≫ Δ[X]) ≫ (α_ X X X).inv ≫ μ[X] ▷ X := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← FrobeniusObj.mul_comul' X,
    ← Category.assoc, ← Category.assoc, Category.assoc _ _ μ[X], MonObj.mul_one, Iso.inv_hom_id,
    Category.id_comp]

/-- First zigzag identity: a Frobenius object is dual to itself, with the copairing `η ≫ Δ` and
the pairing `μ ≫ ε`. -/
theorem copairing_pairing (X : C) [FrobeniusObj X] :
    (η[X] ≫ Δ[X]) ▷ X ≫ (α_ X X X).hom ≫ X ◁ (μ[X] ≫ ε[X]) = (λ_ X).hom ≫ (ρ_ X).inv := by
  calc (η[X] ≫ Δ[X]) ▷ X ≫ (α_ X X X).hom ≫ X ◁ (μ[X] ≫ ε[X])
      = η[X] ▷ X ≫ (Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ[X]) ≫ X ◁ ε[X] := by
        simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    _ = (η[X] ▷ X ≫ μ[X]) ≫ Δ[X] ≫ X ◁ ε[X] := by
        rw [← FrobeniusObj.mul_comul X, Category.assoc, Category.assoc]
    _ = (λ_ X).hom ≫ (ρ_ X).inv := by rw [MonObj.one_mul, ComonObj.comul_counit]

/-- Second zigzag identity. -/
theorem pairing_copairing (X : C) [FrobeniusObj X] :
    X ◁ (η[X] ≫ Δ[X]) ≫ (α_ X X X).inv ≫ (μ[X] ≫ ε[X]) ▷ X = (ρ_ X).hom ≫ (λ_ X).inv := by
  calc X ◁ (η[X] ≫ Δ[X]) ≫ (α_ X X X).inv ≫ (μ[X] ≫ ε[X]) ▷ X
      = X ◁ η[X] ≫ (X ◁ Δ[X] ≫ (α_ X X X).inv ≫ μ[X] ▷ X) ≫ ε[X] ▷ X := by
        simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    _ = (X ◁ η[X] ≫ μ[X]) ≫ Δ[X] ≫ ε[X] ▷ X := by
        rw [← FrobeniusObj.mul_comul' X, Category.assoc, Category.assoc]
    _ = (ρ_ X).hom ≫ (λ_ X).inv := by rw [MonObj.mul_one, ComonObj.counit_comul]

/-- In the cartesian monoidal category of types only a type with at most one element carries
a Frobenius object structure. -/
theorem subsingleton_of_type (X : Type u) [FrobeniusObj X] : Subsingleton X := by
  have h1 : ∀ a : X, (Δ[X] a).2 = a := fun a ↦
    congrArg (fun p : PUnit × X ↦ p.2) (ConcreteCategory.congr_hom (ComonObj.counit_comul X) a)
  have h2 : ∀ a : X, (Δ[X] a).1 = a := fun a ↦
    congrArg (fun p : X × PUnit ↦ p.1) (ConcreteCategory.congr_hom (ComonObj.comul_counit X) a)
  refine ⟨fun a b ↦ ?_⟩
  have h3 := congrArg (fun p : X × X ↦ p.2)
    (ConcreteCategory.congr_hom (FrobeniusObj.mul_comul' X) ((a, b) : X × X))
  have h4 := congrArg (fun p : X × X ↦ p.1)
    (ConcreteCategory.congr_hom (FrobeniusObj.mul_comul X) ((a, b) : X × X))
  have h5 : (Δ[X] (μ[X] (a, b))).2 = (Δ[X] b).2 := h3
  have h6 : (Δ[X] (μ[X] (a, b))).1 = (Δ[X] a).1 := h4
  rw [h1, h1] at h5
  rw [h2, h2] at h6
  exact h6.symm.trans h5

/-- The two-element type carries no Frobenius object structure in the category of types; in
particular `(Bool, ∧, true)` with the diagonal, a monoid and a comonoid, is not one. -/
theorem isEmpty_frobeniusObj_bool : IsEmpty (FrobeniusObj Bool) :=
  ⟨fun _ ↦ absurd ((subsingleton_of_type Bool).elim true false) (by decide)⟩

/-! ### Frobenius objects of the category of modules -/

section ModuleCat

variable {k : Type u} [CommRing k]

/-- The form `(a, b) ↦ ε (a b)` of a Frobenius object of the category of modules is
nondegenerate: an element `a` with `ε (a b) = 0` for all `b` is zero. -/
theorem eq_zero_of_counit_mul_eq_zero (X : ModuleCat.{u} k) [FrobeniusObj X] (a : X)
    (h : ∀ b : X, ε[X].hom (μ[X].hom (a ⊗ₜ[k] b)) = 0) : a = 0 := by
  have key : ∀ t : (X ⊗ X : ModuleCat.{u} k),
      ((μ[X] ≫ ε[X]) ▷ X).hom ((α_ X X X).inv.hom (a ⊗ₜ[k] t)) = 0 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      have e : ((μ[X] ≫ ε[X]) ▷ X).hom ((α_ X X X).inv.hom (a ⊗ₜ[k] (x ⊗ₜ[k] y))) =
          ε[X].hom (μ[X].hom (a ⊗ₜ[k] x)) ⊗ₜ[k] y := rfl
      rw [e, h x, TensorProduct.zero_tmul]
    | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy, add_zero]
  have h1 := LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 (pairing_copairing X)) (a ⊗ₜ[k] (1 : k))
  have h2 : (X ◁ (η[X] ≫ Δ[X]) ≫ (α_ X X X).inv ≫ (μ[X] ≫ ε[X]) ▷ X).hom (a ⊗ₜ[k] (1 : k)) =
      ((μ[X] ≫ ε[X]) ▷ X).hom ((α_ X X X).inv.hom (a ⊗ₜ[k] (η[X] ≫ Δ[X]).hom (1 : k))) := rfl
  have h3 : ((ρ_ X).hom ≫ (λ_ X).inv).hom (a ⊗ₜ[k] (1 : k)) = (1 : k) ⊗ₜ[k] a := by
    show (λ_ X).inv.hom ((ρ_ X).hom.hom (a ⊗ₜ[k] (1 : k))) = _
    erw [ModuleCat.MonoidalCategory.rightUnitor_hom_apply, one_smul,
      ModuleCat.MonoidalCategory.leftUnitor_inv_apply]
  rw [h2, key, h3] at h1
  have h4 := congrArg (λ_ X).hom.hom h1
  erw [ModuleCat.MonoidalCategory.leftUnitor_hom_apply] at h4
  simpa using h4.symm

/-- Every linear form on a Frobenius object of the category of modules is `b ↦ ε (a b)` for
some element `a`, namely for `a = ∑ φ (xᵢ) yᵢ` when `Δ (η 1) = ∑ xᵢ ⊗ yᵢ`. -/
theorem exists_counit_mul_eq (X : ModuleCat.{u} k) [FrobeniusObj X] (φ : X →ₗ[k] k) :
    ∃ a : X, ∀ b : X, φ b = ε[X].hom (μ[X].hom (a ⊗ₜ[k] b)) := by
  have key : ∀ (t : (X ⊗ X : ModuleCat.{u} k)) (b : X),
      ε[X].hom (μ[X].hom ((TensorProduct.lid k X) (φ.rTensor X t) ⊗ₜ[k] b)) =
        TensorProduct.lid k k (φ.rTensor k
          ((X ◁ (μ[X] ≫ ε[X])).hom ((α_ X X X).hom.hom (t ⊗ₜ[k] b)))) := by
    intro t b
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      have e : (X ◁ (μ[X] ≫ ε[X])).hom ((α_ X X X).hom.hom ((x ⊗ₜ[k] y) ⊗ₜ[k] b)) =
          x ⊗ₜ[k] ε[X].hom (μ[X].hom (y ⊗ₜ[k] b)) := rfl
      rw [e, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
        TensorProduct.lid_tmul, ← TensorProduct.smul_tmul', map_smul, map_smul]
    | add x y hx hy =>
      simp only [map_add, TensorProduct.add_tmul] at hx hy ⊢
      rw [hx, hy]
  refine ⟨TensorProduct.lid k X (φ.rTensor X ((η[X] ≫ Δ[X]).hom (1 : k))), fun b => ?_⟩
  have h1 := LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 (copairing_pairing X))
    ((1 : k) ⊗ₜ[k] b)
  have h2 : ((η[X] ≫ Δ[X]) ▷ X ≫ (α_ X X X).hom ≫ X ◁ (μ[X] ≫ ε[X])).hom ((1 : k) ⊗ₜ[k] b) =
      (X ◁ (μ[X] ≫ ε[X])).hom ((α_ X X X).hom.hom ((η[X] ≫ Δ[X]).hom (1 : k) ⊗ₜ[k] b)) := rfl
  have h3 : ((λ_ X).hom ≫ (ρ_ X).inv).hom ((1 : k) ⊗ₜ[k] b) = b ⊗ₜ[k] (1 : k) := by
    show (ρ_ X).inv.hom ((λ_ X).hom.hom ((1 : k) ⊗ₜ[k] b)) = _
    erw [ModuleCat.MonoidalCategory.leftUnitor_hom_apply, one_smul,
      ModuleCat.MonoidalCategory.rightUnitor_inv_apply]
  rw [h2, h3] at h1
  rw [key, h1, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, smul_eq_mul, _root_.mul_one]

/-- The map `a ↦ ε (a ·)` from a Frobenius object of the category of modules to its linear dual
is bijective: every linear form is `b ↦ ε (a b)` for a unique `a`. -/
theorem existsUnique_counit_mul_eq (X : ModuleCat.{u} k) [FrobeniusObj X] (φ : X →ₗ[k] k) :
    ∃! a : X, ∀ b : X, φ b = ε[X].hom (μ[X].hom (a ⊗ₜ[k] b)) := by
  obtain ⟨a, ha⟩ := exists_counit_mul_eq X φ
  refine ⟨a, ha, fun a' ha' => sub_eq_zero.1 (eq_zero_of_counit_mul_eq_zero X _ fun b => ?_)⟩
  rw [TensorProduct.sub_tmul, map_sub, map_sub, ← ha b, ← ha' b, sub_self]

/-- A morphism of Frobenius objects of the category of modules is a Frobenius homomorphism
exactly if it sends the unit to the unit, products to products, has `ε (f a) = ε a` and
`Δ (f a) = (f ⊗ f) (Δ a)`. -/
theorem isFrobeniusHom_iff_apply {X Y : ModuleCat.{u} k} [FrobeniusObj X] [FrobeniusObj Y]
    (f : X ⟶ Y) :
    IsFrobeniusHom f ↔
      (f.hom (η[X].hom (1 : k)) = η[Y].hom (1 : k) ∧
        ∀ a b : X, f.hom (μ[X].hom (a ⊗ₜ[k] b)) = μ[Y].hom (f.hom a ⊗ₜ[k] f.hom b)) ∧
      (∀ a : X, ε[Y].hom (f.hom a) = ε[X].hom a) ∧
        ∀ a : X, Δ[Y].hom (f.hom a) = TensorProduct.map f.hom f.hom (Δ[X].hom a) := by
  constructor
  · intro h
    refine ⟨⟨?_, fun a b => ?_⟩, fun a => ?_, fun a => ?_⟩
    · exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 (IsMonHom.one_hom f)) (1 : k)
    · exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 (IsMonHom.mul_hom f)) (a ⊗ₜ[k] b)
    · exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 (IsComonHom.hom_counit f)) a
    · exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 (IsComonHom.hom_comul f)) a
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact { one_hom := ModuleCat.hom_ext (LinearMap.ext_ring h1)
            mul_hom := ModuleCat.hom_ext (TensorProduct.ext' h2)
            hom_counit := ModuleCat.hom_ext (LinearMap.ext h3)
            hom_comul := ModuleCat.hom_ext (LinearMap.ext h4) }

/-- A Frobenius homomorphism between Frobenius objects of the category of modules is
bijective. -/
theorem bijective_of_isFrobeniusHom {X Y : ModuleCat.{u} k} [FrobeniusObj X] [FrobeniusObj Y]
    (f : X ⟶ Y) [IsFrobeniusHom f] : Function.Bijective f.hom := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (isFrobeniusHom_iff_apply f).1 inferInstance
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    refine eq_zero_of_counit_mul_eq_zero X a fun b => ?_
    rw [← h3, h2, ha, TensorProduct.zero_tmul, map_zero, map_zero]
  · intro y
    have key : ∀ t : (X ⊗ X : ModuleCat.{u} k),
        TensorProduct.lid k Y (((μ[Y] ≫ ε[Y]) ▷ Y).hom ((α_ Y Y Y).inv.hom
          (y ⊗ₜ[k] TensorProduct.map f.hom f.hom t))) ∈ LinearMap.range f.hom := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x x' =>
        have e : ((μ[Y] ≫ ε[Y]) ▷ Y).hom ((α_ Y Y Y).inv.hom
            (y ⊗ₜ[k] TensorProduct.map f.hom f.hom (x ⊗ₜ[k] x'))) =
            ε[Y].hom (μ[Y].hom (y ⊗ₜ[k] f.hom x)) ⊗ₜ[k] f.hom x' := rfl
        rw [e, TensorProduct.lid_tmul, ← map_smul]
        exact LinearMap.mem_range_self _ _
      | add s t hs ht =>
        rw [map_add, TensorProduct.tmul_add, map_add, map_add, map_add]
        exact Submodule.add_mem _ hs ht
    have h5 := LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 (pairing_copairing Y))
      (y ⊗ₜ[k] (1 : k))
    have h6 : (Y ◁ (η[Y] ≫ Δ[Y]) ≫ (α_ Y Y Y).inv ≫ (μ[Y] ≫ ε[Y]) ▷ Y).hom (y ⊗ₜ[k] (1 : k)) =
        ((μ[Y] ≫ ε[Y]) ▷ Y).hom ((α_ Y Y Y).inv.hom
          (y ⊗ₜ[k] TensorProduct.map f.hom f.hom (Δ[X].hom (η[X].hom (1 : k))))) := by
      rw [← h4, h1]
      rfl
    have h7 : ((ρ_ Y).hom ≫ (λ_ Y).inv).hom (y ⊗ₜ[k] (1 : k)) = (1 : k) ⊗ₜ[k] y := by
      show (λ_ Y).inv.hom ((ρ_ Y).hom.hom (y ⊗ₜ[k] (1 : k))) = _
      erw [ModuleCat.MonoidalCategory.rightUnitor_hom_apply, one_smul,
        ModuleCat.MonoidalCategory.leftUnitor_inv_apply]
    rw [h6, h7] at h5
    have h8 := key (Δ[X].hom (η[X].hom (1 : k)))
    rw [h5, TensorProduct.lid_tmul, one_smul] at h8
    exact h8

/-- A Frobenius object of the category of modules is symmetric exactly if its form is a trace:
`ε (a b) = ε (b a)` for all `a` and `b`. -/
theorem isSymmetricFrobeniusObj_iff_apply (X : ModuleCat.{u} k) [FrobeniusObj X] :
    IsSymmetricFrobeniusObj X ↔
      ∀ a b : X, ε[X].hom (μ[X].hom (a ⊗ₜ[k] b)) = ε[X].hom (μ[X].hom (b ⊗ₜ[k] a)) := by
  constructor
  · intro h a b
    exact (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1
      (IsSymmetricFrobeniusObj.braiding_mul_counit X)) (b ⊗ₜ[k] a) :)
  · intro h
    exact ⟨ModuleCat.hom_ext (TensorProduct.ext' fun a b => h b a)⟩

end ModuleCat

/-! ### Frobenius algebras given by linear maps -/

section LinearMaps

variable {k : Type u} [CommRing k]

/-- The four structure maps of a Frobenius object of the category of modules, as linear maps,
satisfy the relations of a Frobenius algebra given by linear maps. -/
theorem isStructure_hom (X : ModuleCat.{u} k) [FrobeniusObj X] :
    FrobeniusAlgebra.IsStructure μ[X].hom (η[X].hom : k →ₗ[k] X) Δ[X].hom
      (ε[X].hom : X →ₗ[k] k) :=
  ⟨⟨ModuleCat.hom_ext_iff.1 (MonObj.mul_assoc X), ModuleCat.hom_ext_iff.1 (MonObj.one_mul X),
      ModuleCat.hom_ext_iff.1 (MonObj.mul_one X)⟩,
    ⟨(ModuleCat.hom_ext_iff.1 (ComonObj.comul_assoc X)).symm,
      ModuleCat.hom_ext_iff.1 (ComonObj.counit_comul X),
      ModuleCat.hom_ext_iff.1 (ComonObj.comul_counit X)⟩,
    ModuleCat.hom_ext_iff.1 (FrobeniusObj.mul_comul' X),
    ModuleCat.hom_ext_iff.1 (FrobeniusObj.mul_comul X)⟩

/-- A morphism of Frobenius objects of the category of modules is a Frobenius homomorphism
exactly if its linear map is a homomorphism of the Frobenius algebras given by the structure
maps. -/
theorem isFrobeniusHom_iff_isHom {X Y : ModuleCat.{u} k} [FrobeniusObj X] [FrobeniusObj Y]
    (f : X ⟶ Y) :
    IsFrobeniusHom f ↔
      FrobeniusAlgebra.IsHom μ[X].hom (η[X].hom : k →ₗ[k] X) Δ[X].hom (ε[X].hom : X →ₗ[k] k)
        μ[Y].hom (η[Y].hom : k →ₗ[k] Y) Δ[Y].hom (ε[Y].hom : Y →ₗ[k] k) f.hom := by
  constructor
  · intro h
    exact ⟨isStructure_hom X, isStructure_hom Y, ModuleCat.hom_ext_iff.1 (IsMonHom.mul_hom f),
      ModuleCat.hom_ext_iff.1 (IsMonHom.one_hom f),
      ModuleCat.hom_ext_iff.1 (IsComonHom.hom_comul f),
      ModuleCat.hom_ext_iff.1 (IsComonHom.hom_counit f)⟩
  · intro h
    exact { one_hom := ModuleCat.hom_ext h.map_unit
            mul_hom := ModuleCat.hom_ext h.map_mul
            hom_counit := ModuleCat.hom_ext h.map_counit
            hom_comul := ModuleCat.hom_ext h.map_comul }

end LinearMaps

/-! ### Frobenius algebras -/

section Link

variable (k : Type u) [CommRing k] (A : Type u) [Ring A] [Algebra k A] [Coalgebra k A]

/-- A Frobenius algebra over `k` is a Frobenius object of the category of `k`-modules, with the
multiplication, unit, comultiplication and counit of the algebra. -/
noncomputable abbrev ofFrobeniusAlgebra [FrobeniusAlgebra k A] :
    FrobeniusObj (ModuleCat.of k A) :=
  { ModuleCat.monObjOfAlgebra k A, ModuleCat.comonObjOfCoalgebra k A with
    mul_comul := ModuleCat.mul_comul_of_frobeniusAlgebra
    mul_comul' := ModuleCat.mul_comul'_of_frobeniusAlgebra }

/-- An algebra with a coalgebra structure is a Frobenius algebra exactly if its monoid object
and its comonoid object of the category of modules form a Frobenius object. -/
theorem frobeniusAlgebra_iff :
    FrobeniusAlgebra k A ↔ ∃ F : FrobeniusObj (ModuleCat.of k A),
      F.toMonObj = ModuleCat.monObjOfAlgebra k A ∧
        F.toComonObj = ModuleCat.comonObjOfCoalgebra k A := by
  constructor
  · intro h
    exact ⟨ofFrobeniusAlgebra k A, rfl, rfl⟩
  · rintro ⟨F, hm, hc⟩
    have h1 := F.mul_comul
    have h2 := F.mul_comul'
    rw [hm, hc] at h1 h2
    exact ModuleCat.frobeniusAlgebra_of_mul_comul h1 h2

/-- A Frobenius algebra is symmetric, `ε (a b) = ε (b a)`, exactly if its Frobenius object of the
category of modules is symmetric. -/
theorem isSymmetric_iff [FrobeniusAlgebra k A] :
    FrobeniusAlgebra.IsSymmetric k A ↔
      @IsSymmetricFrobeniusObj _ _ _ _ (ModuleCat.of k A) (ofFrobeniusAlgebra k A) := by
  constructor
  · intro h
    exact @IsSymmetricFrobeniusObj.mk _ _ _ _ (ModuleCat.of k A) (ofFrobeniusAlgebra k A)
      (ModuleCat.braiding_mul_counit_iff.2 fun a b => h.counit_mul_comm a b)
  · intro h
    have h1 := @IsSymmetricFrobeniusObj.braiding_mul_counit _ _ _ _ (ModuleCat.of k A)
      (ofFrobeniusAlgebra k A) h
    exact { counit_mul_comm := ModuleCat.braiding_mul_counit_iff.1 h1 }

end Link

/-! ### The Frobenius algebra `ℚ × ℚ` with the trace form -/

section Pair

/-- `ℚ × ℚ` with its trace form `(a, b) ↦ a + b`, a Frobenius object of the category of rational
vector spaces. -/
noncomputable abbrev pair : FrobeniusObj (ModuleCat.of ℚ (ℚ × ℚ)) :=
  haveI := FrobeniusAlgebra.prodSelf ℚ
  ofFrobeniusAlgebra ℚ (ℚ × ℚ)

attribute [local instance] pair

/-- The unit of `ℚ × ℚ` is `(1, 1)`. -/
theorem pair_one : η[ModuleCat.of ℚ (ℚ × ℚ)].hom (1 : ℚ) = (1, 1) := rfl

/-- The multiplication of `ℚ × ℚ` is the componentwise product. -/
theorem pair_mul (a b : ℚ × ℚ) :
    μ[ModuleCat.of ℚ (ℚ × ℚ)].hom (a ⊗ₜ[ℚ] b) = (a.1 * b.1, a.2 * b.2) := rfl

/-- The counit of `ℚ × ℚ` is the trace form `(a, b) ↦ a + b`. -/
theorem pair_counit (a : ℚ × ℚ) : ε[ModuleCat.of ℚ (ℚ × ℚ)].hom a = a.1 + a.2 := rfl

/-- The comultiplication of `ℚ × ℚ` sends the idempotent `(1, 0)` to `(1, 0) ⊗ (1, 0)`. -/
theorem pair_comul_fst :
    Δ[ModuleCat.of ℚ (ℚ × ℚ)].hom ((1, 0) : ℚ × ℚ) = ((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] ((1, 0) : ℚ × ℚ) := by
  show Coalgebra.comul (R := ℚ) ((1, 0) : ℚ × ℚ) = _
  simp [_root_.Prod.comul_apply]

/-- The comultiplication of `ℚ × ℚ` sends the idempotent `(0, 1)` to `(0, 1) ⊗ (0, 1)`. -/
theorem pair_comul_snd :
    Δ[ModuleCat.of ℚ (ℚ × ℚ)].hom ((0, 1) : ℚ × ℚ) = ((0, 1) : ℚ × ℚ) ⊗ₜ[ℚ] ((0, 1) : ℚ × ℚ) := by
  show Coalgebra.comul (R := ℚ) ((0, 1) : ℚ × ℚ) = _
  simp [_root_.Prod.comul_apply]

/-- In `ℚ × ℚ` the counit of the unit is `2`, not `1`. -/
theorem pair_one_counit :
    (η[ModuleCat.of ℚ (ℚ × ℚ)] ≫ ε[ModuleCat.of ℚ (ℚ × ℚ)]).hom (1 : ℚ) = 2 := by
  show ((1 : ℚ) + 1 : ℚ) = 2
  norm_num

end Pair

/-! ### Frobenius homomorphisms -/

/-- A morphism of Frobenius objects is a Frobenius homomorphism exactly if it commutes with
the units, the multiplications, the counits and the comultiplications. -/
theorem isFrobeniusHom_iff {M N : C} [FrobeniusObj M] [FrobeniusObj N] (f : M ⟶ N) :
    IsFrobeniusHom f ↔
      (η[M] ≫ f = η[N] ∧ μ[M] ≫ f = (f ⊗ₘ f) ≫ μ[N]) ∧
        (f ≫ ε[N] = ε[M] ∧ f ≫ Δ[N] = Δ[M] ≫ (f ⊗ₘ f)) :=
  ⟨fun _ => ⟨⟨IsMonHom.one_hom f, IsMonHom.mul_hom f⟩,
      IsComonHom.hom_counit f, IsComonHom.hom_comul f⟩,
    fun h => { one_hom := h.1.1, mul_hom := h.1.2, hom_counit := h.2.1, hom_comul := h.2.2 }⟩

section PairHom

attribute [local instance] pair

/-- The exchange of the two factors of `ℚ × ℚ`. -/
noncomputable abbrev swap : ModuleCat.of ℚ (ℚ × ℚ) ⟶ ModuleCat.of ℚ (ℚ × ℚ) :=
  ModuleCat.ofHom (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap

/-- The map `(a, b) ↦ (a, a)` of `ℚ × ℚ`. -/
noncomputable abbrev firstDiag : ModuleCat.of ℚ (ℚ × ℚ) ⟶ ModuleCat.of ℚ (ℚ × ℚ) :=
  ModuleCat.ofHom ((LinearMap.fst ℚ ℚ ℚ).prod (LinearMap.fst ℚ ℚ ℚ))

/-- The map `(a, b) ↦ (a + b, 0)` of `ℚ × ℚ`. -/
noncomputable abbrev sumFirst : ModuleCat.of ℚ (ℚ × ℚ) ⟶ ModuleCat.of ℚ (ℚ × ℚ) :=
  ModuleCat.ofHom ((LinearMap.inl ℚ ℚ ℚ).comp
    ((LinearMap.fst ℚ ℚ ℚ) + (LinearMap.snd ℚ ℚ ℚ)))

/-- The exchange of the two factors is a Frobenius homomorphism of `ℚ × ℚ`. -/
theorem isFrobeniusHom_swap : IsFrobeniusHom swap := by
  refine (isFrobeniusHom_iff_apply swap).2 ⟨⟨rfl, fun a b => rfl⟩, fun a => ?_, fun a => ?_⟩
  · show a.2 + a.1 = a.1 + a.2
    ring
  · obtain ⟨a, b⟩ := a
    show Coalgebra.comul (R := ℚ) ((b, a) : ℚ × ℚ) = TensorProduct.map
      (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap
      (Coalgebra.comul (R := ℚ) ((a, b) : ℚ × ℚ))
    simp [_root_.Prod.comul_apply, add_comm]

/-- The map `(a, b) ↦ (a, a)` is a homomorphism of algebras, so of monoid objects, but not a
Frobenius homomorphism of `ℚ × ℚ`: it does not preserve the counit. -/
theorem isMonHom_firstDiag_not_isFrobeniusHom : IsMonHom firstDiag ∧ ¬ IsFrobeniusHom firstDiag := by
  refine ⟨⟨ModuleCat.hom_ext (LinearMap.ext_ring rfl),
    ModuleCat.hom_ext (TensorProduct.ext' fun a b => rfl)⟩, fun h => ?_⟩
  have h1 := ((isFrobeniusHom_iff_apply firstDiag).1 h).2.1 ((0, 1) : ℚ × ℚ)
  have h2 : ((0 : ℚ) + 0 : ℚ) = 0 + 1 := h1
  norm_num at h2

/-- The map `(a, b) ↦ (a + b, 0)` is a homomorphism of coalgebras, so of comonoid objects, but
not a Frobenius homomorphism of `ℚ × ℚ`: it does not preserve the unit. -/
theorem isComonHom_sumFirst_not_isFrobeniusHom :
    IsComonHom sumFirst ∧ ¬ IsFrobeniusHom sumFirst := by
  refine ⟨⟨ModuleCat.hom_ext (LinearMap.ext fun a => ?_),
    ModuleCat.hom_ext (LinearMap.ext fun a => ?_)⟩, fun h => ?_⟩
  · show (a.1 + a.2 + 0 : ℚ) = a.1 + a.2
    ring
  · obtain ⟨a, b⟩ := a
    show Coalgebra.comul (R := ℚ) ((a + b, 0) : ℚ × ℚ) = TensorProduct.map
      ((LinearMap.inl ℚ ℚ ℚ).comp ((LinearMap.fst ℚ ℚ ℚ) + (LinearMap.snd ℚ ℚ ℚ)))
      ((LinearMap.inl ℚ ℚ ℚ).comp ((LinearMap.fst ℚ ℚ ℚ) + (LinearMap.snd ℚ ℚ ℚ)))
      (Coalgebra.comul (R := ℚ) ((a, b) : ℚ × ℚ))
    simp [_root_.Prod.comul_apply, TensorProduct.tmul_add]
  · have h1 := ((isFrobeniusHom_iff_apply sumFirst).1 h).1.1
    have h2 : (((1 : ℚ) + 1, 0) : ℚ × ℚ) = (1, 1) := h1
    have h3 := congrArg _root_.Prod.snd h2
    norm_num at h3

/-- The Frobenius homomorphisms from `ℚ × ℚ` to itself are the identity and the exchange of the
two factors, and no other map. -/
theorem isFrobeniusHom_pair_iff (f : ModuleCat.of ℚ (ℚ × ℚ) ⟶ ModuleCat.of ℚ (ℚ × ℚ)) :
    IsFrobeniusHom f ↔ f = 𝟙 _ ∨ f = swap := by
  constructor
  · intro h
    obtain ⟨⟨h1, h2⟩, h3, -⟩ := (isFrobeniusHom_iff_apply f).1 h
    have e1 : f.hom ((1, 0) : ℚ × ℚ) = f.hom ((1, 0) : ℚ × ℚ) * f.hom ((1, 0) : ℚ × ℚ) := by
      have h4 := h2 ((1, 0) : ℚ × ℚ) ((1, 0) : ℚ × ℚ)
      have h5 : μ[ModuleCat.of ℚ (ℚ × ℚ)].hom (((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] ((1, 0) : ℚ × ℚ)) =
          ((1, 0) : ℚ × ℚ) := by
        rw [pair_mul]
        simp
      rw [h5] at h4
      exact h4
    have e2 : (f.hom ((1, 0) : ℚ × ℚ)).1 + (f.hom ((1, 0) : ℚ × ℚ)).2 = 1 := by
      have h4 := h3 ((1, 0) : ℚ × ℚ)
      rw [pair_counit, pair_counit] at h4
      simpa using h4
    have e3 : f.hom ((1, 0) : ℚ × ℚ) + f.hom ((0, 1) : ℚ × ℚ) = (1, 1) := by
      have h4 : f.hom ((1, 1) : ℚ × ℚ) = (1, 1) := h1
      rw [← map_add]
      simpa using h4
    rcases hpq : f.hom ((1, 0) : ℚ × ℚ) with ⟨p, q⟩
    rw [hpq] at e1 e2 e3
    have hp : p = p * p := congrArg _root_.Prod.fst e1
    have hp' : p = 0 ∨ p = 1 := by
      have : p * (p - 1) = 0 := by linear_combination -hp
      rcases mul_eq_zero.1 this with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (by linarith)
    have hq : q = 1 - p := by
      have : p + q = 1 := e2
      linarith
    have e4 : f.hom ((0, 1) : ℚ × ℚ) = (1 - p, p) := by
      have : f.hom ((0, 1) : ℚ × ℚ) = (1, 1) - (p, q) := eq_sub_of_add_eq' e3
      rw [this, hq]
      ext <;> simp
    rcases hp' with rfl | rfl
    · right
      refine ModuleCat.hom_ext (LinearMap.prod_ext (LinearMap.ext_ring ?_) (LinearMap.ext_ring ?_))
      · rw [LinearMap.comp_apply, LinearMap.inl_apply, hpq, hq]
        simp
      · rw [LinearMap.comp_apply, LinearMap.inr_apply, e4]
        simp
    · left
      refine ModuleCat.hom_ext (LinearMap.prod_ext (LinearMap.ext_ring ?_) (LinearMap.ext_ring ?_))
      · rw [LinearMap.comp_apply, LinearMap.inl_apply, hpq, hq]
        simp
      · rw [LinearMap.comp_apply, LinearMap.inr_apply, e4]
        simp
  · rintro (rfl | rfl)
    · infer_instance
    · exact isFrobeniusHom_swap

end PairHom

/-! ### Matrix algebras: a noncommutative and a nonsymmetric Frobenius object -/

section Matrix

variable (k : Type u) [CommRing k]

/-- The algebra of `2 × 2` matrices over `k` with the trace as counit, a Frobenius object of the
category of `k`-modules. -/
noncomputable abbrev matTrace : FrobeniusObj (ModuleCat.of k (Matrix (Fin 2) (Fin 2) k)) :=
  letI := Frobenius.matrixCoalgebra k (Fin 2)
  haveI : FrobeniusAlgebra k (Matrix (Fin 2) (Fin 2) k) :=
    FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  ofFrobeniusAlgebra k (Matrix (Fin 2) (Fin 2) k)

/-- The algebra of `2 × 2` matrices over `k` with the counit `a ↦ tr (a u)`,
`u = !![1, 1; 0, 1]`, a Frobenius object of the category of `k`-modules. -/
noncomputable abbrev matShear : FrobeniusObj (ModuleCat.of k (Matrix (Fin 2) (Fin 2) k)) :=
  letI := Frobenius.twistedMatrixCoalgebra k (Fin 2) (Frobenius.MatrixWitness.shear k)
  haveI : FrobeniusAlgebra k (Matrix (Fin 2) (Fin 2) k) :=
    FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  ofFrobeniusAlgebra k (Matrix (Fin 2) (Fin 2) k)

/-- The multiplication of the matrix algebra is the product of matrices and its counit is the
trace. -/
theorem matTrace_apply (a b : Matrix (Fin 2) (Fin 2) k) :
    letI := matTrace k
    μ[ModuleCat.of k (Matrix (Fin 2) (Fin 2) k)].hom (a ⊗ₜ[k] b) = a * b ∧
      ε[ModuleCat.of k (Matrix (Fin 2) (Fin 2) k)].hom a = Matrix.trace a :=
  ⟨rfl, rfl⟩

/-- For the matrix algebra with the trace, the comultiplication followed by the multiplication
sends the identity matrix to twice itself. -/
theorem matTrace_comul_mul_one :
    letI := matTrace k
    (Δ[ModuleCat.of k (Matrix (Fin 2) (Fin 2) k)] ≫
      μ[ModuleCat.of k (Matrix (Fin 2) (Fin 2) k)]).hom (1 : Matrix (Fin 2) (Fin 2) k) =
        2 • (1 : Matrix (Fin 2) (Fin 2) k) := by
  have h := Frobenius.mul'_comul_one_matrix (R := k) (Fin 2)
  rw [Fintype.card_fin] at h
  exact h

/-- The counit of the twisted matrix algebra is `a ↦ tr (a u)` with `u = !![1, 1; 0, 1]`. -/
theorem matShear_counit (a : Matrix (Fin 2) (Fin 2) k) :
    letI := matShear k
    ε[ModuleCat.of k (Matrix (Fin 2) (Fin 2) k)].hom a = Matrix.trace (a * !![1, 1; 0, 1]) :=
  rfl

/-- The matrix algebra over a nontrivial ring is not a commutative monoid object. -/
theorem matTrace_not_isCommMonObj [Nontrivial k] :
    letI := matTrace k
    ¬ IsCommMonObj (ModuleCat.of k (Matrix (Fin 2) (Fin 2) k)) := by
  intro h
  have h1 := (ModuleCat.isCommMonObj_iff (k := k) (A := Matrix (Fin 2) (Fin 2) k)).1 h
    (Matrix.single 0 1 1) (Matrix.single 1 0 1)
  have h2 := congrFun (congrFun h1 0) 0
  simp [Matrix.mul_apply, Matrix.single_apply] at h2

/-- The matrix algebra with the trace is a symmetric Frobenius object: `tr (a b) = tr (b a)`. -/
theorem matTrace_isSymmetricFrobeniusObj :
    letI := matTrace k
    IsSymmetricFrobeniusObj (ModuleCat.of k (Matrix (Fin 2) (Fin 2) k)) :=
  (@isSymmetricFrobeniusObj_iff_apply k _ _ (matTrace k)).2 fun a b => Matrix.trace_mul_comm a b

/-- The matrix algebra with the counit `a ↦ tr (a u)`, `u = !![1, 1; 0, 1]`, over a nontrivial
ring is a Frobenius object that is not symmetric: the counit is `1` on `E₁₀ E₀₀` and `0` on
`E₀₀ E₁₀`. -/
theorem matShear_not_isSymmetricFrobeniusObj [Nontrivial k] :
    letI := matShear k
    ¬ IsSymmetricFrobeniusObj (ModuleCat.of k (Matrix (Fin 2) (Fin 2) k)) := by
  intro h
  have h1 := (@isSymmetricFrobeniusObj_iff_apply k _ _ (matShear k)).1 h
    (Matrix.single 1 0 1) (Matrix.single 0 0 1)
  have h2 : Matrix.trace ((Matrix.single 1 0 1 * Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) k) *
      !![1, 1; 0, 1]) = Matrix.trace ((Matrix.single 0 0 1 * Matrix.single 1 0 1 :
        Matrix (Fin 2) (Fin 2) k) * !![1, 1; 0, 1]) := h1
  simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two] at h2

/-- The trace form of the complex `2 × 2` matrices is nondegenerate: every linear form on them
is `b ↦ tr (a b)` for exactly one matrix `a`. -/
theorem complex_matrix_existsUnique_trace_mul
    (φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ) :
    ∃! a : Matrix (Fin 2) (Fin 2) ℂ, ∀ b : Matrix (Fin 2) (Fin 2) ℂ, φ b = Matrix.trace (a * b) :=
  @existsUnique_counit_mul_eq ℂ _ _ (matTrace ℂ) φ

end Matrix

/-! ### Frobenius objects that are not special, not normalised, not of the wrong kind -/

/-- There is a Frobenius object whose comultiplication followed by its multiplication is not
the identity: the Frobenius equations do not make `Δ` a section of `μ`. -/
theorem exists_comul_mul_ne_id :
    ∃ (X : ModuleCat.{0} ℚ) (_ : FrobeniusObj X), Δ[X] ≫ μ[X] ≠ 𝟙 X := by
  refine ⟨_, matTrace ℚ, fun h => ?_⟩
  have h1 := matTrace_comul_mul_one ℚ
  rw [h] at h1
  have h2 := congrFun (congrFun h1 0) 0
  simp at h2

/-- There is a Frobenius object whose unit followed by its counit is not the identity. -/
theorem exists_one_counit_ne_id :
    ∃ (X : ModuleCat.{0} ℚ) (_ : FrobeniusObj X), η[X] ≫ ε[X] ≠ 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) := by
  refine ⟨_, pair, fun h => ?_⟩
  have h1 := pair_one_counit
  rw [h] at h1
  have h2 : (1 : ℚ) = 2 := h1
  norm_num at h2

/-- The form `(a, b) ↦ a` on the algebra `ℚ × ℚ` is degenerate, so no comultiplication makes
`ℚ × ℚ` with this counit a Frobenius object. -/
theorem not_exists_frobeniusObj_counit_fst :
    ¬ ∃ F : FrobeniusObj (ModuleCat.of ℚ (ℚ × ℚ)),
      F.toMonObj = ModuleCat.monObjOfAlgebra ℚ (ℚ × ℚ) ∧
        F.counit = ModuleCat.ofHom (LinearMap.fst ℚ ℚ ℚ) := by
  rintro ⟨F, hm, hc⟩
  have h := @eq_zero_of_counit_mul_eq_zero ℚ _ (ModuleCat.of ℚ (ℚ × ℚ)) F ((0, 1) : ℚ × ℚ)
    (fun b => by
      rw [hm, hc]
      show ((0, 1) * b : ℚ × ℚ).1 = 0
      simp)
  have h2 := congrArg _root_.Prod.snd h
  simp at h2

/-! ### The unit object -/

section Unit

attribute [local instance] FrobeniusObj.instTensorUnit

/-- The structure maps of the unit object: `μ = λ`, `η = 𝟙`, `Δ = λ⁻¹` and `ε = 𝟙`. -/
theorem tensorUnit_structure :
    μ[𝟙_ C] = (λ_ (𝟙_ C)).hom ∧ η[𝟙_ C] = 𝟙 (𝟙_ C) ∧ Δ[𝟙_ C] = (λ_ (𝟙_ C)).inv ∧
      ε[𝟙_ C] = 𝟙 (𝟙_ C) :=
  ⟨rfl, rfl, rfl, rfl⟩

end Unit

/-- The unit object as an object of the category of Frobenius objects. -/
abbrev unitFrob (C : Type u) [Category.{v} C] [MonoidalCategory C] : Frob.Obj C :=
  letI := FrobeniusObj.instTensorUnit (C := C)
  ⟨𝟙_ C⟩

/-! ### The category of Frobenius objects -/

section Frob

variable {A B D : Frob.Obj C}

/-- A morphism of the category of Frobenius objects is determined by its underlying morphism. -/
theorem frob_hom_injective : Function.Injective (Frob.Hom.hom : (A ⟶ B) → (A.X ⟶ B.X)) :=
  fun _ _ h => Frob.Hom.ext h

/-- The identity of a Frobenius object is the identity of the underlying object. -/
theorem frob_id_hom (A : Frob.Obj C) : (𝟙 A : A ⟶ A).hom = 𝟙 A.X := rfl

/-- Morphisms of Frobenius objects are composed as in the underlying category. -/
theorem frob_comp_hom (f : A ⟶ B) (g : B ⟶ D) : (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- The underlying morphism of a morphism of Frobenius objects is a Frobenius homomorphism, and
every Frobenius homomorphism is the underlying morphism of exactly one morphism. -/
theorem frob_exists_hom_iff (g : A.X ⟶ B.X) : (∃ f : A ⟶ B, f.hom = g) ↔ IsFrobeniusHom g :=
  ⟨by rintro ⟨f, rfl⟩; infer_instance, fun h => ⟨⟨g⟩, rfl⟩⟩

/-- A morphism of Frobenius objects is an isomorphism exactly if its underlying morphism is:
the inverse of an invertible Frobenius homomorphism is a Frobenius homomorphism. -/
theorem frob_isIso_iff (f : A ⟶ B) : IsIso f ↔ IsIso f.hom := by
  constructor
  · intro h
    exact ⟨(inv f).hom, by rw [← frob_comp_hom, IsIso.hom_inv_id, frob_id_hom],
      by rw [← frob_comp_hom, IsIso.inv_hom_id, frob_id_hom]⟩
  · intro h
    have h1 : IsMonHom (asIso f.hom).hom := inferInstanceAs (IsMonHom f.hom)
    have h2 : IsComonHom (asIso f.hom).hom := inferInstanceAs (IsComonHom f.hom)
    have h3 : IsFrobeniusHom (asIso f.hom).inv := { }
    exact ⟨⟨(asIso f.hom).inv⟩, Frob.Hom.ext (asIso f.hom).hom_inv_id,
      Frob.Hom.ext (asIso f.hom).inv_hom_id⟩

/-- In the category of types the underlying type of every object of the category of Frobenius
objects has at most one element. -/
theorem frob_subsingleton_of_type (A : Frob.Obj (Type u)) : Subsingleton A.X :=
  subsingleton_of_type A.X

/-- Every morphism of the category of Frobenius objects of the category of modules is an
isomorphism: Frobenius algebras and their homomorphisms form a groupoid. -/
theorem frob_isIso_of_moduleCat {k : Type u} [CommRing k] {A B : Frob.Obj (ModuleCat.{u} k)}
    (f : A ⟶ B) : IsIso f :=
  (frob_isIso_iff f).2
    ((ConcreteCategory.isIso_iff_bijective f.hom).2 (bijective_of_isFrobeniusHom f.hom))

/-- `ℚ × ℚ` with the trace form as an object of the category of Frobenius objects. -/
noncomputable abbrev pairFrob : Frob.Obj (ModuleCat.{0} ℚ) :=
  letI := pair
  ⟨ModuleCat.of ℚ (ℚ × ℚ)⟩

/-- The endomorphisms of `ℚ × ℚ` in the category of Frobenius objects are the identity and the
exchange of the two factors: the underlying morphisms of endomorphisms are these two maps. -/
theorem pairFrob_exists_hom_iff (g : ModuleCat.of ℚ (ℚ × ℚ) ⟶ ModuleCat.of ℚ (ℚ × ℚ)) :
    (∃ f : pairFrob ⟶ pairFrob, f.hom = g) ↔ g = 𝟙 _ ∨ g = swap :=
  (@frob_exists_hom_iff _ _ _ pairFrob pairFrob g).trans (isFrobeniusHom_pair_iff g)

/-- There is no morphism of Frobenius objects from the unit object `ℚ` to `ℚ × ℚ`: the unit
`(1, 1)` has counit `2`. -/
theorem isEmpty_unitFrob_hom_pairFrob : IsEmpty (unitFrob (ModuleCat.{0} ℚ) ⟶ pairFrob) := by
  refine ⟨fun f => ?_⟩
  have h1 := LinearMap.congr_fun (ModuleCat.hom_ext_iff.1
    (@IsMonHom.one_hom _ _ _ _ _ _ _ f.hom f.isFrobeniusHom.toIsMonHom)) (1 : ℚ)
  have h2 := LinearMap.congr_fun (ModuleCat.hom_ext_iff.1
    (@IsComonHom.hom_counit _ _ _ _ _ _ _ f.hom f.isFrobeniusHom.toIsComonHom)) (1 : ℚ)
  have h3 : f.hom.hom (1 : ℚ) = ((1, 1) : ℚ × ℚ) := h1
  have h4 : (f.hom.hom (1 : ℚ)).1 + (f.hom.hom (1 : ℚ)).2 = (1 : ℚ) := h2
  rw [h3] at h4
  norm_num at h4

/-- The category of Frobenius algebras over `ℚ` is not discrete: exchanging the factors of
`ℚ × ℚ` is an endomorphism other than the identity. -/
theorem frob_exists_hom_ne_id :
    ∃ (A : Frob.Obj (ModuleCat.{0} ℚ)) (f : A ⟶ A), f ≠ 𝟙 A := by
  obtain ⟨f, hf⟩ := (pairFrob_exists_hom_iff swap).2 (Or.inr rfl)
  refine ⟨pairFrob, f, fun h => ?_⟩
  have h1 : swap = 𝟙 (ModuleCat.of ℚ (ℚ × ℚ)) := hf.symm.trans (congrArg Frob.Hom.hom h)
  have h2 : ((0, 1) : ℚ × ℚ) = (1, 0) := LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 h1) (1, 0)
  exact zero_ne_one (α := ℚ) (congrArg (fun p : ℚ × ℚ => p.1) h2)

end Frob

/-! ### Commutative Frobenius objects -/

section CommFrob

variable [BraidedCategory C]

/-- The Frobenius object of a commutative Frobenius object has the same underlying object. -/
theorem commFrob_toObj_X (A : CommFrob.Obj C) : A.toObj.X = A.X := rfl

/-- The multiplication of an object of the category of commutative Frobenius objects is
commutative. -/
theorem commFrob_mul_comm (A : CommFrob.Obj C) : (β_ A.X A.X).hom ≫ μ[A.X] = μ[A.X] :=
  A.comm.mul_comm

/-- A commutative Frobenius object is determined by its Frobenius object. -/
theorem commFrob_toObj_injective : Function.Injective (CommFrob.Obj.toObj (C := C)) := by
  rintro ⟨X, _, _⟩ ⟨Y, _, _⟩ h
  cases h
  rfl

/-- The morphisms between two commutative Frobenius objects are all the morphisms between
their Frobenius objects: the subcategory is full. -/
theorem commFrob_hom_bijective (A B : CommFrob.Obj C) :
    Function.Bijective (fun f : A ⟶ B => (f.hom : A.toObj ⟶ B.toObj)) :=
  (InducedCategory.homEquiv (F := CommFrob.Obj.toObj (C := C))).bijective

/-- Identities and composition of commutative Frobenius objects are those of Frobenius
objects. -/
theorem commFrob_id_comp {A B D : CommFrob.Obj C} (f : A ⟶ B) (g : B ⟶ D) :
    (𝟙 A : A ⟶ A).hom = 𝟙 A.toObj ∧ (f ≫ g).hom = f.hom ≫ g.hom :=
  ⟨rfl, rfl⟩

/-- The unit object of the category of commutative Frobenius objects is the unit object with
its Frobenius structure. -/
theorem commFrob_unit_toObj : (CommFrob.unit C).toObj = unitFrob C := rfl

/-- A Frobenius object is the Frobenius object of a commutative Frobenius object exactly if its
multiplication is commutative. -/
theorem exists_toObj_eq_iff (A : Frob.Obj C) :
    (∃ B : CommFrob.Obj C, B.toObj = A) ↔ IsCommMonObj A.X := by
  constructor
  · rintro ⟨B, rfl⟩
    exact B.comm
  · intro h
    exact ⟨⟨A⟩, rfl⟩

/-- The category `cFrob(C)` is a full subcategory of `Frob(C)`, and a Frobenius object belongs
to it exactly if its multiplication is commutative. -/
theorem commFrob_full_subcategory :
    ∃ F : CommFrob.Obj C ⥤ Frob.Obj C, F.Full ∧ F.Faithful ∧
      ∀ A : Frob.Obj C, (∃ B, F.obj B = A) ↔ IsCommMonObj A.X :=
  ⟨inducedFunctor CommFrob.Obj.toObj, InducedCategory.full _, InducedCategory.faithful _,
    fun A => exists_toObj_eq_iff A⟩

/-- Every morphism of commutative Frobenius algebras over a commutative ring is an
isomorphism. -/
theorem commFrob_isIso_of_moduleCat {k : Type u} [CommRing k]
    {A B : CommFrob.Obj (ModuleCat.{u} k)} (f : A ⟶ B) : IsIso f :=
  haveI := InducedCategory.full (CommFrob.Obj.toObj (C := ModuleCat.{u} k))
  haveI := InducedCategory.faithful (CommFrob.Obj.toObj (C := ModuleCat.{u} k))
  haveI : IsIso ((inducedFunctor CommFrob.Obj.toObj).map f) := frob_isIso_of_moduleCat _
  isIso_of_fully_faithful (inducedFunctor CommFrob.Obj.toObj) f

/-- There is an object of the category of Frobenius objects that is not special: comultiplication
followed by multiplication is not the identity on it. -/
theorem exists_frob_comul_mul_ne_id :
    ∃ A : Frob.Obj (ModuleCat.{0} ℚ), Δ[A.X] ≫ μ[A.X] ≠ 𝟙 A.X :=
  let ⟨X, hX, h⟩ := exists_comul_mul_ne_id
  ⟨@Frob.Obj.mk _ _ _ X hX, h⟩

/-- `ℚ × ℚ` with the trace form as a commutative Frobenius object. -/
noncomputable abbrev pairCommFrob : CommFrob.Obj (ModuleCat.{0} ℚ) :=
  letI := pair
  haveI : IsCommMonObj (ModuleCat.of ℚ (ℚ × ℚ)) := ModuleCat.isCommMonObj_iff.2 mul_comm
  ⟨⟨ModuleCat.of ℚ (ℚ × ℚ)⟩⟩

/-- The Frobenius object of the commutative Frobenius object `ℚ × ℚ`. -/
theorem pairCommFrob_toObj : pairCommFrob.toObj = pairFrob := rfl

/-- The matrix algebra with the trace is not the Frobenius object of a commutative Frobenius
object, although its pairing is symmetric and the braiding squares to the identity. -/
theorem matTrace_ne_toObj (B : CommFrob.Obj (ModuleCat.{0} ℚ)) :
    B.toObj ≠ @Frob.Obj.mk _ _ _ (ModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) (matTrace ℚ) := fun h =>
  matTrace_not_isCommMonObj ℚ ((exists_toObj_eq_iff _).1 ⟨B, h⟩)

/-- A commutative Frobenius algebra is cocommutative: the comultiplication of its Frobenius
object is invariant under the symmetry. -/
theorem comul_braiding_of_commRing (k : Type u) [CommRing k] (A : Type u) [CommRing A]
    [Algebra k A] [Coalgebra k A] [FrobeniusAlgebra k A] :
    letI := ofFrobeniusAlgebra k A
    Δ[ModuleCat.of k A] ≫ (β_ (ModuleCat.of k A) (ModuleCat.of k A)).hom = Δ[ModuleCat.of k A] :=
  haveI := FrobeniusAlgebra.isCocomm (R := k) (A := A)
  ModuleCat.hom_ext (Coalgebra.comm_comp_comul k A)

/-- The commutative Frobenius object of the category of modules given by a commutative
Frobenius algebra. -/
noncomputable abbrev ofCommFrobAlgCat {k : Type u} [CommRing k] (A : CommFrobAlgCat.{u, u} k) :
    CommFrob.Obj (ModuleCat.{u} k) :=
  letI := ofFrobeniusAlgebra k A
  haveI : IsCommMonObj (ModuleCat.of k A) := ModuleCat.isCommMonObj_iff.2 mul_comm
  ⟨⟨ModuleCat.of k A⟩⟩

/-- The morphisms between two commutative Frobenius algebras are the morphisms between their
commutative Frobenius objects of the category of modules: a linear map underlies a morphism of
the one kind exactly if it underlies a morphism of the other kind. -/
theorem commFrobAlgCat_exists_hom_iff {k : Type u} [CommRing k] (A B : CommFrobAlgCat.{u, u} k)
    (g : A →ₗ[k] B) :
    (∃ f : A →ₐc[k] B, (f : A →ₗ[k] B) = g) ↔
      ∃ f : ofCommFrobAlgCat A ⟶ ofCommFrobAlgCat B, f.hom.hom.hom = g := by
  constructor
  · rintro ⟨f, rfl⟩
    have h : @IsFrobeniusHom _ _ _ (ModuleCat.of k A) (ModuleCat.of k B) (ofFrobeniusAlgebra k A)
        (ofFrobeniusAlgebra k B) (ModuleCat.ofHom (f : A →ₗ[k] B)) :=
      (@isFrobeniusHom_iff_apply k _ (ModuleCat.of k A) (ModuleCat.of k B)
        (ofFrobeniusAlgebra k A) (ofFrobeniusAlgebra k B) _).2
        ⟨⟨by
            show f (algebraMap k A 1) = algebraMap k B 1
            rw [map_one (algebraMap k A), map_one (algebraMap k B), map_one f],
          fun a b => map_mul f a b⟩,
          fun a => CoalgHomClass.counit_comp_apply f a,
          fun a => (CoalgHomClass.map_comp_comul_apply f a).symm⟩
    exact ⟨InducedCategory.homMk (@Frob.Hom.mk _ _ _ (ofCommFrobAlgCat A).toObj
      (ofCommFrobAlgCat B).toObj (ModuleCat.ofHom (f : A →ₗ[k] B)) h), rfl⟩
  · rintro ⟨f, rfl⟩
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (@isFrobeniusHom_iff_apply k _ (ModuleCat.of k A)
      (ModuleCat.of k B) (ofFrobeniusAlgebra k A) (ofFrobeniusAlgebra k B) f.hom.hom).1
      f.hom.isFrobeniusHom
    have h1' : f.hom.hom.hom (1 : A) = (1 : B) := by
      have h5 : f.hom.hom.hom (algebraMap k A 1) = algebraMap k B 1 := h1
      rwa [map_one (algebraMap k A), map_one (algebraMap k B)] at h5
    exact ⟨{ f.hom.hom.hom with
      counit_comp := LinearMap.ext h3
      map_comp_comul := LinearMap.ext fun a => (h4 a).symm
      map_one' := h1'
      map_mul' := h2 }, rfl⟩

end CommFrob

/-! ### Commutativity and cocommutativity -/

section Cocommutative

/-- Two copairings with zigzag identities on opposite sides for the same pairing are equal. -/
theorem copairing_unique {X : C} {p : X ⊗ X ⟶ 𝟙_ C} {c c' : 𝟙_ C ⟶ X ⊗ X}
    (h : c ▷ X ≫ (α_ X X X).hom ≫ X ◁ p = (λ_ X).hom ≫ (ρ_ X).inv)
    (h' : X ◁ c' ≫ (α_ X X X).inv ≫ p ▷ X = (ρ_ X).hom ≫ (λ_ X).inv) : c = c' := by
  calc c = c ≫ X ◁ ((ρ_ X).inv ≫ (X ◁ c' ≫ (α_ X X X).inv ≫ p ▷ X) ≫ (λ_ X).hom) := by
        rw [h']; simp
    _ = 𝟙 _ ⊗≫ (c ▷ 𝟙_ C ≫ (X ⊗ X) ◁ c') ⊗≫ X ◁ p ▷ X ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ c' ≫ c ▷ (X ⊗ X)) ⊗≫ X ◁ p ▷ X ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = c' ≫ ((λ_ X).inv ≫ (c ▷ X ≫ (α_ X X X).hom ≫ X ◁ p) ≫ (ρ_ X).hom) ▷ X := by monoidal
    _ = c' := by rw [h]; simp

/-- Two pairings with zigzag identities on opposite sides for the same copairing are equal. -/
theorem pairing_unique {X : C} {c : 𝟙_ C ⟶ X ⊗ X} {p p' : X ⊗ X ⟶ 𝟙_ C}
    (h : c ▷ X ≫ (α_ X X X).hom ≫ X ◁ p = (λ_ X).hom ≫ (ρ_ X).inv)
    (h' : X ◁ c ≫ (α_ X X X).inv ≫ p' ▷ X = (ρ_ X).hom ≫ (λ_ X).inv) : p = p' := by
  calc p = ((ρ_ X).inv ≫ (X ◁ c ≫ (α_ X X X).inv ≫ p' ▷ X) ≫ (λ_ X).hom) ▷ X ≫ p := by
        rw [h']; simp
    _ = 𝟙 _ ⊗≫ X ◁ c ▷ X ⊗≫ (p' ▷ (X ⊗ X) ≫ 𝟙_ C ◁ p) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ c ▷ X ⊗≫ ((X ⊗ X) ◁ p ≫ p' ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = X ◁ ((λ_ X).inv ≫ (c ▷ X ≫ (α_ X X X).hom ≫ X ◁ p) ≫ (ρ_ X).hom) ≫ p' := by monoidal
    _ = p' := by rw [h]; simp

variable [SymmetricCategory C]

/-- In a symmetric monoidal category, exchanging the two tensor factors of both the copairing and
the pairing turns one zigzag identity into the other. -/
theorem zigzag_braiding {X : C} {c : 𝟙_ C ⟶ X ⊗ X} {p : X ⊗ X ⟶ 𝟙_ C}
    (h : c ▷ X ≫ (α_ X X X).hom ≫ X ◁ ((β_ X X).hom ≫ p) = (λ_ X).hom ≫ (ρ_ X).inv) :
    X ◁ (c ≫ (β_ X X).hom) ≫ (α_ X X X).inv ≫ p ▷ X = (ρ_ X).hom ≫ (λ_ X).inv := by
  have hs : (β_ X X).inv = (β_ X X).hom :=
    (SymmetricCategory.braiding_swap_eq_inv_braiding X X).symm
  have hm : (β_ X (X ⊗ X)).inv ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ (β_ (X ⊗ X) X).hom =
      (α_ X X X).hom ≫ X ◁ (β_ X X).hom := by
    simp [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_inv, hs,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_whiskerRight_assoc]
  calc X ◁ (c ≫ (β_ X X).hom) ≫ (α_ X X X).inv ≫ p ▷ X
      = (β_ X (𝟙_ C)).hom ≫ c ▷ X ≫ ((β_ X (X ⊗ X)).inv ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫
          (β_ (X ⊗ X) X).hom) ≫ X ◁ p ≫ (β_ (𝟙_ C) X).inv := by
        have n1 := BraidedCategory.braiding_naturality_right X c
        have n2 := BraidedCategory.braiding_naturality_left p X
        simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
        rw [← reassoc_of% n1, Iso.hom_inv_id_assoc, ← reassoc_of% n2, Iso.hom_inv_id,
          Category.comp_id]
    _ = (β_ X (𝟙_ C)).hom ≫ (c ▷ X ≫ (α_ X X X).hom ≫ X ◁ ((β_ X X).hom ≫ p)) ≫
          (β_ (𝟙_ C) X).inv := by
        rw [hm]
        simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    _ = _ := by rw [h]; simp

/-- The copairing of a commutative Frobenius object is symmetric. -/
theorem copairing_braiding (X : C) [FrobeniusObj X] [IsCommMonObj X] :
    (η[X] ≫ Δ[X]) ≫ (β_ X X).hom = η[X] ≫ Δ[X] :=
  (copairing_unique (copairing_pairing X) (zigzag_braiding (by
    rw [← Category.assoc (β_ X X).hom, IsCommMonObj.mul_comm]; exact copairing_pairing X))).symm

/-- The pairing of a cocommutative Frobenius object is symmetric. -/
theorem pairing_braiding (X : C) [FrobeniusObj X] [IsCommComonObj X] :
    (β_ X X).hom ≫ μ[X] ≫ ε[X] = μ[X] ≫ ε[X] := by
  have hc : (η[X] ≫ Δ[X]) ≫ (β_ X X).hom = η[X] ≫ Δ[X] := by
    rw [Category.assoc, IsCommComonObj.comul_comm]
  refine (pairing_unique (copairing_pairing X) ?_).symm
  have h := zigzag_braiding (X := X) (c := η[X] ≫ Δ[X]) (p := (β_ X X).hom ≫ μ[X] ≫ ε[X])
    (by rw [SymmetricCategory.symmetry_assoc]; exact copairing_pairing X)
  rwa [hc] at h

/-- A cocommutative Frobenius object of a symmetric monoidal category is commutative. -/
theorem mul_braiding (X : C) [FrobeniusObj X] [IsCommComonObj X] :
    (β_ X X).hom ≫ μ[X] = μ[X] := by
  have hp := pairing_braiding X
  have hμ1 : X ◁ Δ[X] ≫ (α_ X X X).inv ≫ (μ[X] ≫ ε[X]) ▷ X ≫ (λ_ X).hom = μ[X] := by
    rw [comp_whiskerRight, Category.assoc, ← reassoc_of% FrobeniusObj.mul_comul' X]
    simp
  have hμ2 : Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ (μ[X] ≫ ε[X]) ≫ (ρ_ X).hom = μ[X] := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      ← reassoc_of% FrobeniusObj.mul_comul X]
    simp
  have hm : (β_ (X ⊗ X) X).hom ≫ (α_ X X X).inv ≫ (β_ (X ⊗ X) X).hom =
      (β_ X X).hom ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom := by
    simp only [BraidedCategory.braiding_tensor_left_hom, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← cancel_epi (α_ X X X).inv]
    simp only [Iso.inv_hom_id_assoc]
    conv_lhs => rw [← BraidedCategory.yang_baxter_assoc]
    simp [← comp_whiskerRight_assoc]
  calc (β_ X X).hom ≫ μ[X]
      = Δ[X] ▷ X ≫ ((β_ (X ⊗ X) X).hom ≫ (α_ X X X).inv ≫ (β_ (X ⊗ X) X).hom) ≫
          X ◁ (μ[X] ≫ ε[X]) ≫ (ρ_ X).hom := by
        generalize μ[X] ≫ ε[X] = p at hμ1 ⊢
        rw [← hμ1, ← reassoc_of% BraidedCategory.braiding_naturality_left Δ[X] X]
        simp only [Category.assoc]
        rw [← reassoc_of% BraidedCategory.braiding_naturality_left p X]
        simp
    _ = (Δ[X] ≫ (β_ X X).hom) ▷ X ≫ (α_ X X X).hom ≫
          X ◁ ((β_ X X).hom ≫ μ[X] ≫ ε[X]) ≫ (ρ_ X).hom := by
        rw [hm]
        simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
    _ = μ[X] := by rw [hp, IsCommComonObj.comul_comm]; exact hμ2

/-- A commutative Frobenius object of a symmetric monoidal category is cocommutative. -/
theorem comul_braiding (X : C) [FrobeniusObj X] [IsCommMonObj X] :
    Δ[X] ≫ (β_ X X).hom = Δ[X] := by
  have hc := copairing_braiding X
  have hμ := IsCommMonObj.mul_comm X
  have hm : (β_ X (X ⊗ X)).hom ≫ (α_ X X X).hom ≫ (β_ X (X ⊗ X)).hom =
      X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ (β_ X X).hom ▷ X := by
    simp only [BraidedCategory.braiding_tensor_right_hom, Category.assoc, Iso.hom_inv_id_assoc]
    rw [BraidedCategory.yang_baxter_assoc]
    simp [← MonoidalCategory.whiskerLeft_comp_assoc]
  calc Δ[X] ≫ (β_ X X).hom
      = (λ_ X).inv ≫ (η[X] ≫ Δ[X]) ▷ X ≫ (α_ X X X).hom ≫ (β_ X (X ⊗ X)).hom ≫ μ[X] ▷ X := by
        rw [← BraidedCategory.braiding_naturality_right X μ[X]]
        conv_lhs => rw [comul_eq_copairing_mul X]
        simp only [Category.assoc]
    _ = (ρ_ X).inv ≫ X ◁ (η[X] ≫ Δ[X]) ≫ ((β_ X (X ⊗ X)).hom ≫ (α_ X X X).hom ≫
          (β_ X (X ⊗ X)).hom) ≫ μ[X] ▷ X ≫ 𝟙 _ := by
        generalize η[X] ≫ Δ[X] = c
        have n1 := BraidedCategory.braiding_naturality_right X c
        simp only [Category.assoc, Category.comp_id]
        rw [reassoc_of% n1, braiding_tensorUnit_right]
        simp
    _ = (ρ_ X).inv ≫ X ◁ ((η[X] ≫ Δ[X]) ≫ (β_ X X).hom) ≫ (α_ X X X).inv ≫
          ((β_ X X).hom ≫ μ[X]) ▷ X := by
        rw [hm]
        simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
          Category.comp_id]
    _ = Δ[X] := by rw [hc, hμ]; exact (comul_eq_mul_copairing X).symm

/-- For Frobenius objects of a symmetric monoidal category commutativity and cocommutativity are
the same condition. -/
theorem isCommMonObj_iff_isCommComonObj (X : C) [FrobeniusObj X] :
    IsCommMonObj X ↔ IsCommComonObj X :=
  ⟨fun _ => ⟨comul_braiding X⟩, fun _ => ⟨mul_braiding X⟩⟩

/-- The group algebra of a finite commutative group, with the coefficient of the identity as
counit, is a commutative Frobenius object of the category of modules. -/
theorem exists_groupAlgebra_commFrob (k : Type u) [CommRing k] (G : Type u) [CommGroup G]
    [Fintype G] [DecidableEq G] :
    ∃ A : CommFrob.Obj (ModuleCat.{u} k), ∃ e : A.X ≃ₗ[k] MonoidAlgebra k G,
      (∀ a, ε[A.X].hom a = (e a).coeff 1) ∧ ∀ a b, e (μ[A.X].hom (a ⊗ₜ[k] b)) = e a * e b := by
  let _ := Frobenius.groupCoalgebra k G
  have : FrobeniusAlgebra k (MonoidAlgebra k G) := FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  refine ⟨ofCommFrobAlgCat (CommFrobAlgCat.of k (MonoidAlgebra k G)), LinearEquiv.refl _ _, ?_, ?_⟩
  · exact fun a => rfl
  · exact fun a b => rfl

/-- The dual numbers `k[x]/(x²)`, with the coefficient of `x` as counit, are a commutative
Frobenius object of the category of modules. -/
theorem exists_dualNumber_commFrob (k : Type u) [CommRing k] :
    ∃ A : CommFrob.Obj (ModuleCat.{u} k), ∃ e : A.X ≃ₗ[k] DualNumber k,
      (∀ a, ε[A.X].hom a = (e a).snd) ∧ ∀ a b, e (μ[A.X].hom (a ⊗ₜ[k] b)) = e a * e b := by
  let _ := Frobenius.dualNumberCoalgebra k
  have : FrobeniusAlgebra k (DualNumber k) := FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  exact ⟨ofCommFrobAlgCat (CommFrobAlgCat.of k (DualNumber k)), LinearEquiv.refl _ _,
    fun a => rfl, fun a b => rfl⟩

end Cocommutative

/-! ### Symmetric Frobenius objects -/

section Symmetric

variable [SymmetricCategory C]

/-- A Frobenius object with commutative multiplication is symmetric. -/
theorem isSymmetricFrobeniusObj_of_isCommMonObj (X : C) [FrobeniusObj X] [IsCommMonObj X] :
    IsSymmetricFrobeniusObj X :=
  ⟨by rw [← Category.assoc, IsCommMonObj.mul_comm]⟩

/-- `ℚ × ℚ` with the trace form is a symmetric Frobenius object. -/
theorem pair_isSymmetricFrobeniusObj :
    letI := pair
    IsSymmetricFrobeniusObj (ModuleCat.of ℚ (ℚ × ℚ)) :=
  letI := pair
  haveI : IsCommMonObj (ModuleCat.of ℚ (ℚ × ℚ)) := ModuleCat.isCommMonObj_iff.2 mul_comm
  isSymmetricFrobeniusObj_of_isCommMonObj _

/-- The unit object is a symmetric Frobenius object. -/
theorem tensorUnit_isSymmetricFrobeniusObj :
    letI := FrobeniusObj.instTensorUnit (C := C)
    IsSymmetricFrobeniusObj (𝟙_ C) :=
  letI := FrobeniusObj.instTensorUnit (C := C)
  isSymmetricFrobeniusObj_of_isCommMonObj _

/-- There is a Frobenius object that is not symmetric. -/
theorem exists_not_isSymmetricFrobeniusObj :
    ∃ (X : ModuleCat.{0} ℚ) (_ : FrobeniusObj X), ¬ IsSymmetricFrobeniusObj X :=
  ⟨_, matShear ℚ, matShear_not_isSymmetricFrobeniusObj ℚ⟩

/-- There is a symmetric Frobenius object whose multiplication is not commutative. -/
theorem exists_isSymmetricFrobeniusObj_not_isCommMonObj :
    ∃ (X : ModuleCat.{0} ℚ) (_ : FrobeniusObj X), IsSymmetricFrobeniusObj X ∧ ¬ IsCommMonObj X :=
  ⟨_, matTrace ℚ, matTrace_isSymmetricFrobeniusObj ℚ, matTrace_not_isCommMonObj ℚ⟩

end Symmetric

/-! ### Neither Frobenius equation follows from the other -/

section OneEquation

attribute [local instance] endofunctorMonoidalCategory

/-- Labels `(a, m, b)`, read as arrows `b → a` between natural numbers with a weight `m`. -/
abbrev Label : Type := ℕ × ℕ × ℕ

/-- Two relations are equal if they relate the same elements. -/
theorem relCat_ext {X Y : RelCat.{0}} {R S : X ⟶ Y}
    (h : ∀ x y, (x, y) ∈ R.rel ↔ (x, y) ∈ S.rel) : R = S :=
  RelCat.Hom.ext _ _ (Set.ext fun p => h p.1 p.2)

/-- The endofunctor `Y ↦ Y × Label` of the category of sets and relations. -/
def labelled : RelCat.{0} ⥤ RelCat.{0} where
  obj Y := Prod Y Label
  map R := .ofRel {p | ∃ y z l, (y, z) ∈ R.rel ∧ p = ((y, l), z, l)}
  map_id _ := relCat_ext fun _ _ =>
    ⟨by rintro ⟨_, _, _, ⟨⟩, ⟨⟩⟩; rfl, by rintro ⟨⟩; exact ⟨_, _, _, rfl, rfl⟩⟩
  map_comp _ _ := relCat_ext fun _ _ =>
    ⟨by rintro ⟨_, _, _, ⟨_, h, h'⟩, ⟨⟩⟩; exact ⟨_, ⟨_, _, _, h, rfl⟩, _, _, _, h', rfl⟩,
      by rintro ⟨_, ⟨_, _, _, h, ⟨⟩⟩, _, _, _, h', ⟨⟩⟩; exact ⟨_, _, _, ⟨_, h, h'⟩, rfl⟩⟩

/-- The multiplication composes the arrows and adds their weights; the units are the arrows
`a → a` of weight `0`. -/
instance labelledMon : MonObj labelled where
  one :=
    { app Y := .ofRel {p : Prod Y (Prod Y Label) | ∃ y a, p = (y, y, a, 0, a)}
      naturality _ _ _ := relCat_ext fun _ _ =>
        ⟨by rintro ⟨_, h, _, _, ⟨⟩⟩; exact ⟨_, ⟨_, _, rfl⟩, _, _, _, h, rfl⟩,
          by rintro ⟨_, ⟨_, _, ⟨⟩⟩, _, _, _, h, ⟨⟩⟩; exact ⟨_, h, _, _, rfl⟩⟩ }
  mul :=
    { app Y := .ofRel {p : Prod (Prod (Prod Y Label) Label) (Prod Y Label) |
        ∃ y a m b n c k, m + n = k ∧ p = (((y, a, m, b), b, n, c), y, a, k, c)}
      naturality _ _ _ := relCat_ext fun _ _ =>
        ⟨by rintro ⟨_, ⟨_, _, _, ⟨_, _, _, h, ⟨⟩⟩, ⟨⟩⟩, _, _, _, _, _, _, _, h', ⟨⟩⟩
            exact ⟨_, ⟨_, _, _, _, _, _, _, h', rfl⟩, _, _, _, h, rfl⟩,
          by rintro ⟨_, ⟨_, _, _, _, _, _, _, h', ⟨⟩⟩, _, _, _, h, ⟨⟩⟩
             exact ⟨_, ⟨_, _, _, ⟨_, _, _, h, rfl⟩, rfl⟩, _, _, _, _, _, _, _, h', rfl⟩⟩ }
  one_mul := NatTrans.ext <| funext fun _ => relCat_ext fun _ _ =>
    ⟨by rintro ⟨_, ⟨_, _, _, ⟨_, _, ⟨⟩⟩, ⟨⟩⟩, _, _, _, _, _, _, _, h, ⟨⟩⟩
        cases (Nat.zero_add _).symm.trans h
        rfl,
      by rintro ⟨⟩
         exact ⟨_, ⟨_, _, _, ⟨_, _, rfl⟩, rfl⟩, _, _, _, _, _, _, _, Nat.zero_add _, rfl⟩⟩
  mul_one := NatTrans.ext <| funext fun _ => relCat_ext fun _ _ =>
    ⟨by rintro ⟨_, ⟨_, _, ⟨⟩⟩, _, _, _, _, _, _, _, ⟨⟩, ⟨⟩⟩; rfl,
      by rintro ⟨⟩; exact ⟨_, ⟨_, _, rfl⟩, _, _, _, _, _, _, _, rfl, rfl⟩⟩
  mul_assoc := NatTrans.ext <| funext fun _ => relCat_ext fun _ _ =>
    ⟨by rintro ⟨_, ⟨_, _, _, ⟨_, _, _, _, _, _, _, ⟨⟩, ⟨⟩⟩, ⟨⟩⟩, _, _, _, _, _, _, _, h, ⟨⟩⟩
        exact ⟨_, rfl, _, ⟨_, _, _, _, _, _, _, rfl, rfl⟩, _, _, _, _, _, _, _,
          (Nat.add_assoc _ _ _).symm.trans h, rfl⟩,
      by rintro ⟨_, ⟨⟩, _, ⟨_, _, _, _, _, _, _, ⟨⟩, ⟨⟩⟩, _, _, _, _, _, _, _, h, ⟨⟩⟩
         exact ⟨_, ⟨_, _, _, ⟨_, _, _, _, _, _, _, rfl, rfl⟩, rfl⟩, _, _, _, _, _, _, _,
           (Nat.add_assoc _ _ _).trans h, rfl⟩⟩

/-- With pairs `(n, c)` of natural numbers read as natural numbers `⟨n, c⟩`, the comultiplication
relates `(a, m, b)` to the pairs of `(a, n, c)` and `(⟨n, c⟩, m, b)`; the counit is defined on the
labels `(⟨m, b⟩, m, b)`. -/
instance labelledComon : ComonObj labelled where
  counit :=
    { app Y := .ofRel {p : Prod (Prod Y Label) Y |
        ∃ y a m b, Nat.pair m b = a ∧ p = ((y, a, m, b), y)}
      naturality _ _ _ := relCat_ext fun _ _ =>
        ⟨by rintro ⟨_, ⟨_, _, _, h, ⟨⟩⟩, _, _, _, _, h', ⟨⟩⟩; exact ⟨_, ⟨_, _, _, _, h', rfl⟩, h⟩,
          by rintro ⟨_, ⟨_, _, _, _, h', ⟨⟩⟩, h⟩
             exact ⟨_, ⟨_, _, _, h, rfl⟩, _, _, _, _, h', rfl⟩⟩ }
  comul :=
    { app Y := .ofRel {p : Prod (Prod Y Label) (Prod (Prod Y Label) Label) |
        ∃ y a l b n c, Nat.pair n c = b ∧ p = ((y, a, l), (y, a, n, c), b, l)}
      naturality _ _ _ := relCat_ext fun _ _ =>
        ⟨by rintro ⟨_, ⟨_, _, _, h, ⟨⟩⟩, _, _, _, _, _, _, h', ⟨⟩⟩
            exact ⟨_, ⟨_, _, _, _, _, _, h', rfl⟩, _, _, _, ⟨_, _, _, h, rfl⟩, rfl⟩,
          by rintro ⟨_, ⟨_, _, _, _, _, _, h', ⟨⟩⟩, _, _, _, ⟨_, _, _, h, ⟨⟩⟩, ⟨⟩⟩
             exact ⟨_, ⟨_, _, _, h, rfl⟩, _, _, _, _, _, _, h', rfl⟩⟩ }
  counit_comul := NatTrans.ext <| funext fun _ => relCat_ext fun _ _ =>
    ⟨by rintro ⟨_, ⟨_, _, _, _, _, _, h, ⟨⟩⟩, _, _, _, ⟨_, _, _, _, h', ⟨⟩⟩, ⟨⟩⟩
        cases h.symm.trans h'
        rfl,
      by rintro ⟨⟩
         exact ⟨_, ⟨_, _, _, _, _, _, Nat.pair_unpair _, rfl⟩, _, _, _,
           ⟨_, _, _, _, Nat.pair_unpair _, rfl⟩, rfl⟩⟩
  comul_counit := NatTrans.ext <| funext fun _ => relCat_ext fun _ _ =>
    ⟨by rintro ⟨_, ⟨_, _, _, _, _, _, h, ⟨⟩⟩, _, _, _, _, h', ⟨⟩⟩
        obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.1 (h.trans h'.symm)
        rfl,
      by rintro ⟨⟩; exact ⟨_, ⟨_, _, _, _, _, _, rfl, rfl⟩, _, _, _, _, rfl, rfl⟩⟩
  comul_assoc := NatTrans.ext <| funext fun _ => relCat_ext fun _ _ =>
    ⟨by rintro ⟨_, ⟨_, _, _, _, _, _, h, ⟨⟩⟩, _, _, _, _, _, _, h', ⟨⟩⟩
        exact ⟨_, ⟨_, _, _, _, _, _, h', rfl⟩, _, ⟨_, _, _, ⟨_, _, _, _, _, _, h, rfl⟩, rfl⟩, rfl⟩,
      by rintro ⟨_, ⟨_, _, _, _, _, _, h, ⟨⟩⟩, _, ⟨_, _, _, ⟨_, _, _, _, _, _, h', ⟨⟩⟩, ⟨⟩⟩, ⟨⟩⟩
         exact ⟨_, ⟨_, _, _, _, _, _, h', rfl⟩, _, _, _, _, _, _, h, rfl⟩⟩

/-- The monoid and comonoid `labelled` satisfies the first Frobenius equation. -/
theorem labelled_mul_comul : μ[labelled] ≫ Δ[labelled] =
    Δ[labelled] ▷ labelled ≫ (α_ labelled labelled labelled).hom ≫ labelled ◁ μ[labelled] :=
  NatTrans.ext <| funext fun _ => relCat_ext fun _ _ =>
    ⟨by rintro ⟨_, ⟨_, _, _, _, _, _, _, h, ⟨⟩⟩, _, _, _, _, _, _, h', ⟨⟩⟩
        exact ⟨_, ⟨_, _, _, ⟨_, _, _, _, _, _, h', rfl⟩, rfl⟩, _, rfl, _, _, _, _, _, _, _, h, rfl⟩,
      by rintro ⟨_, ⟨_, _, _, ⟨_, _, _, _, _, _, h', ⟨⟩⟩, ⟨⟩⟩, _, ⟨⟩, _, _, _, _, _, _, _, h, ⟨⟩⟩
         exact ⟨_, ⟨_, _, _, _, _, _, _, h, rfl⟩, _, _, _, _, _, _, h', rfl⟩⟩

/-- The monoid and comonoid `labelled` does not satisfy the second Frobenius equation: the weight
of the product of `(0, 1, 0)` and `(0, 0, 0)` is in the right factor on one side and in the left
factor on the other. -/
theorem labelled_mul_comul_ne : μ[labelled] ≫ Δ[labelled] ≠
    labelled ◁ Δ[labelled] ≫ (α_ labelled labelled labelled).inv ≫ μ[labelled] ▷ labelled := by
  intro h
  have h1 : ((((), 0, 1, 0), 0, 0, 0), (((), 0, 0, 0), 0, 1, 0)) ∈
      ((μ[labelled] ≫ Δ[labelled]).app (Unit : Type)).rel :=
    ⟨((), 0, 1, 0), ⟨_, _, _, _, _, _, _, rfl, rfl⟩, _, _, _, _, _, _, rfl, rfl⟩
  rw [h] at h1
  obtain ⟨_, ⟨_, _, _, _, _, _, _, ⟨⟩⟩, _, ⟨⟩, _, _, _, _, h2⟩ := h1
  cases h2

/-- A monoid is a comonoid of the opposite category. -/
abbrev opComon (X : C) [MonObj X] : ComonObj (Opposite.op X) where
  counit := η[X].op
  comul := μ[X].op
  counit_comul := by
    rw [← op_whiskerRight, ← op_comp, MonObj.one_mul]
    rfl
  comul_counit := by
    rw [← op_whiskerLeft, ← op_comp, MonObj.mul_one]
    rfl
  comul_assoc := by
    rw [← op_whiskerRight, ← op_whiskerLeft, ← op_comp, MonObj.mul_assoc_flip, ← Category.assoc]
    rfl

/-- The first Frobenius equation does not suffice: a monoid and comonoid on one object that
satisfies it need not be a Frobenius object. -/
theorem exists_mul_comul_not_frobeniusObj :
    ∃ (C : Type 1) (_ : Category.{1} C) (_ : MonoidalCategory C) (X : C) (M : MonObj X)
      (N : ComonObj X), μ[X] ≫ Δ[X] = Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ[X] ∧
        ¬ ∃ F : FrobeniusObj X, F.toMonObj = M ∧ F.toComonObj = N := by
  refine ⟨_, _, inferInstance, labelled, labelledMon, labelledComon, labelled_mul_comul, ?_⟩
  rintro ⟨F, hM, hN⟩
  have h := F.mul_comul'
  rw [hM, hN] at h
  exact labelled_mul_comul_ne h

/-- The second Frobenius equation does not suffice: a monoid and comonoid on one object that
satisfies it need not be a Frobenius object. -/
theorem exists_mul_comul'_not_frobeniusObj :
    ∃ (C : Type 1) (_ : Category.{1} C) (_ : MonoidalCategory C) (X : C) (M : MonObj X)
      (N : ComonObj X), μ[X] ≫ Δ[X] = X ◁ Δ[X] ≫ (α_ X X X).inv ≫ μ[X] ▷ X ∧
        ¬ ∃ F : FrobeniusObj X, F.toMonObj = M ∧ F.toComonObj = N := by
  refine ⟨(RelCat.{0} ⥤ RelCat.{0})ᵒᵖ, inferInstance, inferInstance, Opposite.op labelled,
    Comon.ComonToMonOpOpObjMon ⟨labelled⟩, opComon labelled, ?_, ?_⟩
  · rw [← Category.assoc (_ ◁ _)]
    exact congrArg Quiver.Hom.op labelled_mul_comul
  · rintro ⟨F, hM, hN⟩
    have h := F.mul_comul
    rw [hM, hN] at h
    exact labelled_mul_comul_ne ((congrArg Quiver.Hom.unop h).trans (Category.assoc _ _ _))

end OneEquation

end CategoryTheory.FrobeniusSanity
