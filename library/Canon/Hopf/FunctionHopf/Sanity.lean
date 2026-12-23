import Canon.Hopf.FunctionHopf
import Canon.Lemmas.Hopf.FunctionGroup
import Canon.Lemmas.Hopf.FunctionSetting.Manifolds
import Canon.Lemmas.Hopf.FunctionSetting.Sets
import Canon.RingTheory.HopfAlgebra.Drinfeld.Basic
import Mathlib.Algebra.Category.CommHopfAlgCat
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for the Hopf algebra of functions on a group

* In every setting the product sends the external product of `a` and `b` to `a * b`, the unit
  map sends `c` to `c · 1`, the counit is the pullback along the unit of the group read in `k`,
  `ε (i c) = c` and `ε (S φ) = ε φ`. The identities pin the coproduct: a coassociative map with
  the left counit law, so the second map of every tuple with the identities
  `Hopf.IsFunctionHopf`, is the pullback along the multiplication. The pullback along a product
  map `f × id` or `id × f` acts on external products as `f^* ⊗ id` or `id ⊗ f^*`: the pullbacks
  along `ι × id` and `id × ι` of the antipode laws are `S ⊗ id` and `id ⊗ S` for the antipode of
  the tuple, those along `g ↦ (e, g)` and `g ↦ (g, e)` of the counit laws are `ε ⊗ id` and
  `id ⊗ ε` for its counit, and where `Δ φ` is an external product of `a` and `b` the antipode
  law reads `S a * b = ε φ · 1`.
* Sets with all maps: a group is a group object with its own operations, maps pull functions
  back by composition, and `m F g = F (g, g)`, `Δ φ (g, h) = φ (g h)`, `ε φ = φ e` and
  `S φ g = φ g⁻¹` for every group, in the additive form of Sawin for an additive group, and on
  the delta functions. The identities `Hopf.IsFunctionHopf` read point by point:
  `Δ φ (x y, z) = Δ φ (x, y z)`, `Δ φ (e, g) = φ g = Δ φ (g, e)`, `m` sends
  `(g, h) ↦ Δ φ (g⁻¹, h)` and `(g, h) ↦ Δ φ (g, h⁻¹)` to `i (ε φ)` and `(g, h) ↦ a g * b h`
  to `a b`; the tuple with the pullback
  along the first projection in the place of the coproduct fails them. The map from the
  algebraic tensor product sends `a ⊗ b` to `(x, y) ↦ a x * b y` and is bijective when the
  second set is finite; for a finite group it
  carries the structure maps of the ordinary Hopf algebra of functions to these maps. For an
  infinite group and `k ≠ 0` the coproduct of the delta function at the unit lies outside the
  image of the algebraic tensor product: the completion is needed. The coproduct of the
  permutations of three letters is not cocommutative, the antipode of the integers is not the
  identity, and the counit is the value at no point other than the unit.
* Affine group schemes with their coordinate rings: the algebra of the product is the algebraic
  tensor product, the comparison map is the identity, the product is the multiplication map of
  the coordinate ring, and the three other maps are the coproduct, the counit and the antipode
  of the Hopf algebra of the coordinate ring, the algebra `HopfAlgebra.FunctionAlgebra k G`; on
  the multiplicative group `Δ T = T ⊗ T`, `ε T = 1` and `S T = T⁻¹`.
* Real Lie groups with smooth real or complex functions: a Lie group is a group object of the
  smooth manifolds with its own operations, and `m F g = F (g, g)`, `Δ φ (g, h) = φ (g h)`,
  `ε φ = φ e` and `S φ g = φ g⁻¹`; the algebraic tensor product maps to the smooth functions
  on the product by `a ⊗ b ↦ ((x, y) ↦ a x * b y)`; on the circle the coordinate function `ζ`
  is group-like, `ε ζ = 1`, `S ζ` is the complex conjugate of `ζ`, and its coproduct is not the
  pullback of `ζ` along the first projection.
-/

namespace Hopf.FunctionHopfSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite TensorProduct
open scoped Manifold ContDiff

universe v u w

/-! ### The structure maps in every setting -/

section General

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  (Fun : Cᵒᵖ ⥤ CommAlgCat.{w} k)
  (h : Function.Bijective (algebraMap k (Fun.obj (op (𝟙_ C))))) (G : C) [GrpObj G]

/-- The product is the product of the algebra of functions: it sends the external product of
`a` and `b`, the function `(x, y) ↦ a x * b y` on `G × G`, to `a * b`. -/
theorem functionHopf_mul_externalProduct (a b : Fun.obj (op G)) :
    (functionHopf Fun h G).1.1 ((Fun.map (fst G G).op).hom a * (Fun.map (snd G G).op).hom b) =
      a * b := by
  change (Fun.map (lift (𝟙 G) (𝟙 G)).op).hom
    ((Fun.map (fst G G).op).hom a * (Fun.map (snd G G).op).hom b) = a * b
  rw [map_mul]
  change (Fun.map (fst G G).op ≫ Fun.map (lift (𝟙 G) (𝟙 G)).op).hom a *
    (Fun.map (snd G G).op ≫ Fun.map (lift (𝟙 G) (𝟙 G)).op).hom b = a * b
  rw [← Fun.map_comp, ← Fun.map_comp, ← op_comp, ← op_comp, lift_fst, lift_snd]
  simp

/-- The product identity of `Hopf.IsFunctionHopf` pins the product on the algebraic tensor square:
the product of every tuple with the identities sends the image of `a ⊗ b` to `a * b`, as the
product of `Hopf.functionHopf` does. -/
theorem mul_eq_of_isFunctionHopf
    {t : (Fun.obj (op (G ⊗ G)) →ₐ[k] Fun.obj (op G)) ×
      (Fun.obj (op G) →ₐ[k] Fun.obj (op (G ⊗ G))) × (k →ₐ[k] Fun.obj (op G)) ×
      (Fun.obj (op G) →ₐ[k] k) × (Fun.obj (op G) →ₐ[k] Fun.obj (op G))}
    (ht : IsFunctionHopf Fun G t) :
    t.1.comp (externalProduct k Fun G G) =
      (functionHopf Fun h G).1.1.comp (externalProduct k Fun G G) :=
  Algebra.TensorProduct.ext'
    fun a b => (ht.2.2.2.2.2.1 a b).trans ((functionHopf Fun h G).2.2.2.2.2.2.1 a b).symm

/-- The unit map sends a scalar `c` to the constant function `c · 1`. -/
theorem functionHopf_unit_apply (c : k) :
    (functionHopf Fun h G).1.2.2.1 c = c • (1 : Fun.obj (op G)) :=
  Algebra.algebraMap_eq_smul_one c

/-- The counit, read as a function on the point, is the pullback along the unit of the group:
the counit evaluates at the identity element. -/
theorem algebraMap_functionHopf_counit (φ : Fun.obj (op G)) :
    algebraMap k (Fun.obj (op (𝟙_ C))) ((functionHopf Fun h G).1.2.2.2.1 φ) =
      (Fun.map η[G].op).hom φ := by
  change algebraMap k _ ((AlgEquiv.ofBijective (Algebra.ofId k (Fun.obj (op (𝟙_ C)))) h).symm
    ((Fun.map η[G].op).hom φ)) = _
  exact (AlgEquiv.ofBijective (Algebra.ofId k (Fun.obj (op (𝟙_ C)))) h).apply_symm_apply _

/-- The counit of the unit map is the identity of `k`: `ε (i c) = c`. -/
theorem functionHopf_counit_unit (c : k) :
    (functionHopf Fun h G).1.2.2.2.1 ((functionHopf Fun h G).1.2.2.1 c) = c :=
  AlgHom.commutes _ c

/-- The antipode preserves the counit, `ε (S φ) = ε φ`: the inverse of the identity element is
the identity element. -/
theorem functionHopf_counit_antipode (φ : Fun.obj (op G)) :
    (functionHopf Fun h G).1.2.2.2.1 ((functionHopf Fun h G).1.2.2.2.2 φ) =
      (functionHopf Fun h G).1.2.2.2.1 φ := by
  refine h.1 ?_
  rw [algebraMap_functionHopf_counit, algebraMap_functionHopf_counit]
  change (Fun.map ι[G].op ≫ Fun.map η[G].op).hom φ = (Fun.map η[G].op).hom φ
  rw [← Fun.map_comp, ← op_comp, GrpObj.one_inv]

/-- The identities pin the coproduct: a map `Δ` that is coassociative and satisfies the left
counit law, both read with the pullbacks along `μ × id`, `id × μ` and `g ↦ (e, g)`, is the
pullback along the multiplication. -/
theorem comul_eq_of_coassoc_of_counit_left (Δ : Fun.obj (op G) →ₐ[k] Fun.obj (op (G ⊗ G)))
    (h1 : ∀ φ, (Fun.map (μ[G] ▷ G).op).hom (Δ φ) =
      (Fun.map ((α_ G G G).hom ≫ G ◁ μ[G]).op).hom (Δ φ))
    (h2 : ∀ φ, (Fun.map (lift (toUnit G ≫ η[G]) (𝟙 G)).op).hom (Δ φ) = φ) :
    Δ = (functionHopf Fun h G).1.2.1 := by
  refine AlgHom.ext fun φ => ?_
  have e1 : lift (lift (toUnit (G ⊗ G) ≫ η[G]) (fst G G)) (snd G G) ≫ μ[G] ▷ G = 𝟙 (G ⊗ G) := by
    rw [lift_whiskerRight, lift_comp_one_left, lift_fst_snd]
  have e2 : lift (lift (toUnit (G ⊗ G) ≫ η[G]) (fst G G)) (snd G G) ≫
      (α_ G G G).hom ≫ G ◁ μ[G] = μ[G] ≫ lift (toUnit G ≫ η[G]) (𝟙 G) := by
    ext <;> simp
  have h3 := congrArg (Fun.map (lift (lift (toUnit (G ⊗ G) ≫ η[G]) (fst G G))
    (snd G G)).op).hom (h1 φ)
  change (Fun.map (μ[G] ▷ G).op ≫ Fun.map (lift (lift (toUnit (G ⊗ G) ≫ η[G]) (fst G G))
      (snd G G)).op).hom (Δ φ) =
    (Fun.map ((α_ G G G).hom ≫ G ◁ μ[G]).op ≫ Fun.map (lift (lift (toUnit (G ⊗ G) ≫ η[G])
      (fst G G)) (snd G G)).op).hom (Δ φ) at h3
  rw [← Fun.map_comp, ← Fun.map_comp, ← op_comp, ← op_comp, e1, e2, op_comp, Fun.map_comp] at h3
  simp only [op_id, Fun.map_id] at h3
  exact h3.trans (congrArg (Fun.map μ[G].op).hom (h2 φ))

/-- The identities `Hopf.IsFunctionHopf` pin the coproduct: the second map of every tuple that
has them is the coproduct, the pullback along the multiplication. -/
theorem comul_eq_of_isFunctionHopf
    {t : (Fun.obj (op (G ⊗ G)) →ₐ[k] Fun.obj (op G)) ×
      (Fun.obj (op G) →ₐ[k] Fun.obj (op (G ⊗ G))) × (k →ₐ[k] Fun.obj (op G)) ×
      (Fun.obj (op G) →ₐ[k] k) × (Fun.obj (op G) →ₐ[k] Fun.obj (op G))}
    (ht : IsFunctionHopf Fun G t) : t.2.1 = (functionHopf Fun h G).1.2.1 :=
  comul_eq_of_coassoc_of_counit_left Fun h G t.2.1 ht.1 ht.2.1

/-- Maps written as tensor products are pullbacks along product maps: the pullback along
`f × id` sends the external product of `a` and `b` to the external product of `f^* a` and `b`.
For `f` the multiplication, the unit or the inversion this is `Δ ⊗ id`, `ε ⊗ id` or `S ⊗ id`. -/
theorem map_whiskerRight_externalProduct {X X' : C} (f : X ⟶ X') (Y : C)
    (a : Fun.obj (op X')) (b : Fun.obj (op Y)) :
    (Fun.map (f ▷ Y).op).hom ((Fun.map (fst X' Y).op).hom a * (Fun.map (snd X' Y).op).hom b) =
      (Fun.map (fst X Y).op).hom ((Fun.map f.op).hom a) * (Fun.map (snd X Y).op).hom b := by
  rw [map_mul]
  change (Fun.map (fst X' Y).op ≫ Fun.map (f ▷ Y).op).hom a *
      (Fun.map (snd X' Y).op ≫ Fun.map (f ▷ Y).op).hom b =
    (Fun.map f.op ≫ Fun.map (fst X Y).op).hom a * (Fun.map (snd X Y).op).hom b
  rw [← Fun.map_comp, ← Fun.map_comp, ← Fun.map_comp, ← op_comp, ← op_comp, ← op_comp,
    whiskerRight_fst, whiskerRight_snd]

/-- The pullback along `id × f` sends the external product of `a` and `b` to the external
product of `a` and `f^* b`. -/
theorem map_whiskerLeft_externalProduct (X : C) {Y Y' : C} (f : Y ⟶ Y')
    (a : Fun.obj (op X)) (b : Fun.obj (op Y')) :
    (Fun.map (X ◁ f).op).hom ((Fun.map (fst X Y').op).hom a * (Fun.map (snd X Y').op).hom b) =
      (Fun.map (fst X Y).op).hom a * (Fun.map (snd X Y).op).hom ((Fun.map f.op).hom b) := by
  rw [map_mul]
  change (Fun.map (fst X Y').op ≫ Fun.map (X ◁ f).op).hom a *
      (Fun.map (snd X Y').op ≫ Fun.map (X ◁ f).op).hom b =
    (Fun.map (fst X Y).op).hom a * (Fun.map f.op ≫ Fun.map (snd X Y).op).hom b
  rw [← Fun.map_comp, ← Fun.map_comp, ← Fun.map_comp, ← op_comp, ← op_comp, ← op_comp,
    whiskerLeft_fst, whiskerLeft_snd]

/-- In the antipode laws `S ⊗ id` and `id ⊗ S` are the pullbacks along `ι × id` and `id × ι`:
they send the external product of `a` and `b` to the external products of `S a` and `b`, and
of `a` and `S b`, for the antipode `S` of the tuple. -/
theorem map_inv_whisker_externalProduct (a b : Fun.obj (op G)) :
    (Fun.map (ι[G] ▷ G).op).hom ((Fun.map (fst G G).op).hom a * (Fun.map (snd G G).op).hom b) =
        (Fun.map (fst G G).op).hom ((functionHopf Fun h G).1.2.2.2.2 a) *
          (Fun.map (snd G G).op).hom b ∧
      (Fun.map (G ◁ ι[G]).op).hom
          ((Fun.map (fst G G).op).hom a * (Fun.map (snd G G).op).hom b) =
        (Fun.map (fst G G).op).hom a *
          (Fun.map (snd G G).op).hom ((functionHopf Fun h G).1.2.2.2.2 b) :=
  ⟨map_whiskerRight_externalProduct Fun ι[G] G a b,
    map_whiskerLeft_externalProduct Fun G ι[G] a b⟩

/-- In the counit laws `ε ⊗ id` and `id ⊗ ε` are the pullbacks along `g ↦ (e, g)` and
`g ↦ (g, e)`: they send the external product of `a` and `b` to `ε a • b` and to `ε b • a`, for
the counit `ε` of the tuple. -/
theorem map_lift_one_externalProduct (a b : Fun.obj (op G)) :
    (Fun.map (lift (toUnit G ≫ η[G]) (𝟙 G)).op).hom
        ((Fun.map (fst G G).op).hom a * (Fun.map (snd G G).op).hom b) =
        (functionHopf Fun h G).1.2.2.2.1 a • b ∧
      (Fun.map (lift (𝟙 G) (toUnit G ≫ η[G])).op).hom
        ((Fun.map (fst G G).op).hom a * (Fun.map (snd G G).op).hom b) =
        (functionHopf Fun h G).1.2.2.2.1 b • a := by
  have key : ∀ c : Fun.obj (op G), (Fun.map (toUnit G ≫ η[G]).op).hom c =
      algebraMap k (Fun.obj (op G)) ((functionHopf Fun h G).1.2.2.2.1 c) := fun c => by
    rw [op_comp, Fun.map_comp]
    exact (map_toUnit_eq_algebraMap h G _).trans rfl
  constructor
  · rw [map_mul]
    change (Fun.map (fst G G).op ≫ Fun.map (lift (toUnit G ≫ η[G]) (𝟙 G)).op).hom a *
      (Fun.map (snd G G).op ≫ Fun.map (lift (toUnit G ≫ η[G]) (𝟙 G)).op).hom b = _
    rw [← Fun.map_comp, ← Fun.map_comp, ← op_comp, ← op_comp, lift_fst, lift_snd, key,
      Algebra.smul_def]
    simp
  · rw [map_mul]
    change (Fun.map (fst G G).op ≫ Fun.map (lift (𝟙 G) (toUnit G ≫ η[G])).op).hom a *
      (Fun.map (snd G G).op ≫ Fun.map (lift (𝟙 G) (toUnit G ≫ η[G])).op).hom b = _
    rw [← Fun.map_comp, ← Fun.map_comp, ← op_comp, ← op_comp, lift_fst, lift_snd, key,
      Algebra.smul_def, mul_comm]
    simp

/-- The antipode law on external products, in the form `∑ S (φ₁) φ₂ = ε (φ) 1` of an ordinary
Hopf algebra: when `Δ φ` is the external product of `a` and `b`, then `S a * b = ε φ · 1`. -/
theorem functionHopf_antipode_mul_of_comul_eq (φ a b : Fun.obj (op G))
    (hφ : (functionHopf Fun h G).1.2.1 φ =
      (Fun.map (fst G G).op).hom a * (Fun.map (snd G G).op).hom b) :
    (functionHopf Fun h G).1.2.2.2.2 a * b =
      (functionHopf Fun h G).1.2.2.1 ((functionHopf Fun h G).1.2.2.2.1 φ) := by
  rw [← (functionHopf Fun h G).2.2.2.2.1 φ, hφ, map_whiskerRight_externalProduct,
    functionHopf_mul_externalProduct]
  rfl

end General

/-! ### Setting (a): sets with all maps -/

section Sets

variable (k : Type u) [CommRing k] (G : Type u) [Group G]

/-- The group object of the category of sets given by a group `G` has the multiplication, the
unit and the inversion of `G`. -/
theorem typeGrp_mul_one_inv (g h : G) :
    (μ[(typeGrp G).X] : (typeGrp G).X ⊗ (typeGrp G).X ⟶ (typeGrp G).X) (g, h) = g * h ∧
      (η[(typeGrp G).X] : 𝟙_ (Type u) ⟶ (typeGrp G).X) PUnit.unit = (1 : G) ∧
      (ι[(typeGrp G).X] : (typeGrp G).X ⟶ (typeGrp G).X) g = g⁻¹ :=
  ⟨rfl, rfl, rfl⟩

/-- A map `f` of sets induces the pullback `f^* ψ = ψ ∘ f` on all functions. -/
theorem mapFunctor_map_apply {X Y : Type u} (f : X ⟶ Y) (ψ : Y → k) (x : X) :
    ((mapFunctor k).map f.op).hom ψ x = ψ (f x) :=
  rfl

/-- The product of all functions on a group restricts a function of two variables to the
diagonal: `m F g = F (g, g)`. -/
theorem functionHopf_map_mul (F : G × G → k) (g : G) :
    (functionHopf (mapFunctor k) (bijective_algebraMap_mapFunctor k) (typeGrp G).X).1.1 F g =
      F (g, g) :=
  rfl

/-- The coproduct of all functions on a group: `Δ φ (g, h) = φ (g h)`. -/
theorem functionHopf_map_comul (φ : G → k) (g h : G) :
    (functionHopf (mapFunctor k) (bijective_algebraMap_mapFunctor k) (typeGrp G).X).1.2.1 φ (g, h) =
      φ (g * h) :=
  rfl

/-- The counit of all functions on a group evaluates at the identity element: `ε φ = φ e`. -/
theorem functionHopf_map_counit (φ : G → k) :
    (functionHopf (mapFunctor k) (bijective_algebraMap_mapFunctor k) (typeGrp G).X).1.2.2.2.1 φ =
      φ 1 :=
  (bijective_algebraMap_mapFunctor k).1 <|
    (algebraMap_functionHopf_counit (mapFunctor k) (bijective_algebraMap_mapFunctor k)
      (typeGrp G).X φ).trans rfl

/-- The antipode of all functions on a group: `S φ g = φ g⁻¹`. -/
theorem functionHopf_map_antipode (φ : G → k) (g : G) :
    (functionHopf (mapFunctor k) (bijective_algebraMap_mapFunctor k) (typeGrp G).X).1.2.2.2.2 φ g =
      φ g⁻¹ :=
  rfl

/-- The identities `Hopf.IsFunctionHopf` for all functions on a group, point by point: a tuple
`(m, Δ, i, ε, S)` has them exactly when `Δ φ (x y, z) = Δ φ (x, y z)`,
`Δ φ (e, g) = φ g = Δ φ (g, e)`, `m` sends both `(g, h) ↦ Δ φ (g⁻¹, h)` and
`(g, h) ↦ Δ φ (g, h⁻¹)` to `i (ε φ)`, `m` sends `(g, h) ↦ a g * b h` to `a b`, and
`S φ g = φ g⁻¹`. -/
theorem isFunctionHopf_map_iff
    (t : ((mapFunctor k).obj (op ((typeGrp G).X ⊗ (typeGrp G).X)) →ₐ[k]
        (mapFunctor k).obj (op (typeGrp G).X)) ×
      ((mapFunctor k).obj (op (typeGrp G).X) →ₐ[k]
        (mapFunctor k).obj (op ((typeGrp G).X ⊗ (typeGrp G).X))) ×
      (k →ₐ[k] (mapFunctor k).obj (op (typeGrp G).X)) ×
      ((mapFunctor k).obj (op (typeGrp G).X) →ₐ[k] k) ×
      ((mapFunctor k).obj (op (typeGrp G).X) →ₐ[k] (mapFunctor k).obj (op (typeGrp G).X))) :
    IsFunctionHopf (mapFunctor k) (typeGrp G).X t ↔
      (∀ (φ : G → k) (x y z : G), t.2.1 φ (x * y, z) = t.2.1 φ (x, y * z)) ∧
        (∀ (φ : G → k) (g : G), t.2.1 φ (1, g) = φ g) ∧
        (∀ (φ : G → k) (g : G), t.2.1 φ (g, 1) = φ g) ∧
        (∀ φ : G → k, t.1 (fun p : G × G => t.2.1 φ (p.1⁻¹, p.2)) = t.2.2.1 (t.2.2.2.1 φ)) ∧
        (∀ φ : G → k, t.1 (fun p : G × G => t.2.1 φ (p.1, p.2⁻¹)) = t.2.2.1 (t.2.2.2.1 φ)) ∧
        (∀ a b : G → k, t.1 (fun p : G × G => a p.1 * b p.2) = a * b) ∧
        ∀ (φ : G → k) (g : G), t.2.2.2.2 φ g = φ g⁻¹ :=
  ⟨fun H => ⟨fun φ x y z => congrFun (H.1 φ) ((x, y), z), fun φ g => congrFun (H.2.1 φ) g,
      fun φ g => congrFun (H.2.2.1 φ) g, H.2.2.2.1, H.2.2.2.2.1, H.2.2.2.2.2.1,
      fun φ g => congrFun (DFunLike.congr_fun H.2.2.2.2.2.2 φ) g⟩,
    fun H => ⟨fun φ => funext fun p => H.1 φ p.1.1 p.1.2 p.2, fun φ => funext (H.2.1 φ),
      fun φ => funext (H.2.2.1 φ), H.2.2.2.1, H.2.2.2.2.1, H.2.2.2.2.2.1,
      AlgHom.ext fun φ => funext (H.2.2.2.2.2.2 φ)⟩⟩

/-- The identities exclude a wrong coproduct: on the integers, written multiplicatively, the
tuple with the pullback along the first projection, `φ ↦ ((g, h) ↦ φ g)`, in the place of the
coproduct fails them. -/
theorem not_isFunctionHopf_map_fst :
    ¬ IsFunctionHopf (mapFunctor ℤ) (typeGrp (Multiplicative ℤ)).X
      ((functionHopf (mapFunctor ℤ) (bijective_algebraMap_mapFunctor ℤ)
          (typeGrp (Multiplicative ℤ)).X).1.1,
        ((mapFunctor ℤ).map (fst (typeGrp (Multiplicative ℤ)).X
          (typeGrp (Multiplicative ℤ)).X).op).hom,
        (functionHopf (mapFunctor ℤ) (bijective_algebraMap_mapFunctor ℤ)
          (typeGrp (Multiplicative ℤ)).X).1.2.2) := by
  intro H
  have h1 := ((isFunctionHopf_map_iff ℤ (Multiplicative ℤ) _).1 H).2.1
    (fun x => Multiplicative.toAdd x) (Multiplicative.ofAdd 1)
  exact absurd h1 (by decide)

/-- The identities exclude a wrong antipode: on the integers the tuple with the identity in the
place of the antipode fails them. -/
theorem not_isFunctionHopf_map_id :
    ¬ IsFunctionHopf (mapFunctor ℤ) (typeGrp (Multiplicative ℤ)).X
      ((functionHopf (mapFunctor ℤ) (bijective_algebraMap_mapFunctor ℤ)
          (typeGrp (Multiplicative ℤ)).X).1.1,
        (functionHopf (mapFunctor ℤ) (bijective_algebraMap_mapFunctor ℤ)
          (typeGrp (Multiplicative ℤ)).X).1.2.1,
        (functionHopf (mapFunctor ℤ) (bijective_algebraMap_mapFunctor ℤ)
          (typeGrp (Multiplicative ℤ)).X).1.2.2.1,
        (functionHopf (mapFunctor ℤ) (bijective_algebraMap_mapFunctor ℤ)
          (typeGrp (Multiplicative ℤ)).X).1.2.2.2.1,
        AlgHom.id ℤ _) := by
  intro H
  have h1 := ((isFunctionHopf_map_iff ℤ (Multiplicative ℤ) _).1 H).2.2.2.2.2.2
    (fun x => Multiplicative.toAdd x) (Multiplicative.ofAdd 1)
  exact absurd h1 (by decide)

/-- The form of Sawin for the functions on an additive group `Λ`: `Δ f (a, b) = f (a + b)`,
`ε f = f 0` and `S f a = f (-a)`. -/
theorem functionHopf_map_additive (Λ : Type u) [AddGroup Λ] (f : Multiplicative Λ → k)
    (a b : Λ) :
    (functionHopf (mapFunctor k) (bijective_algebraMap_mapFunctor k)
        (typeGrp (Multiplicative Λ)).X).1.2.1 f (Multiplicative.ofAdd a, Multiplicative.ofAdd b) =
        f (Multiplicative.ofAdd (a + b)) ∧
      (functionHopf (mapFunctor k) (bijective_algebraMap_mapFunctor k)
        (typeGrp (Multiplicative Λ)).X).1.2.2.2.1 f = f (Multiplicative.ofAdd 0) ∧
      (functionHopf (mapFunctor k) (bijective_algebraMap_mapFunctor k)
        (typeGrp (Multiplicative Λ)).X).1.2.2.2.2 f (Multiplicative.ofAdd a) =
        f (Multiplicative.ofAdd (-a)) :=
  ⟨rfl, functionHopf_map_counit k (Multiplicative Λ) f, rfl⟩

/-- The coproduct of the delta function at `x` is the delta function of the pairs with product
`x`: the sum of the `δ_g ⊗ δ_h` over `g h = x`, finite or not. -/
theorem functionHopf_map_comul_single [DecidableEq G] (x g h : G) :
    (functionHopf (mapFunctor k) (bijective_algebraMap_mapFunctor k) (typeGrp G).X).1.2.1
        (Pi.single x 1 : G → k) (g, h) = if g * h = x then 1 else 0 :=
  (functionHopf_map_comul k G (Pi.single x 1) g h).trans (Pi.single_apply x 1 (g * h))

/-- The algebraic tensor product of the functions on two sets maps into the functions on the
product by `a ⊗ b ↦ ((x, y) ↦ a x * b y)`. -/
theorem productMap_mapFunctor_tmul (X Y : Type u) (a : X → k) (b : Y → k) (x : X) (y : Y) :
    Algebra.TensorProduct.productMap ((mapFunctor k).map (fst X Y).op).hom
      ((mapFunctor k).map (snd X Y).op).hom (a ⊗ₜ[k] b) (x, y) = a x * b y := by
  rw [Algebra.TensorProduct.productMap_apply_tmul]
  rfl

/-- The map from the algebraic tensor product to the functions on the product, in terms of the
identification of the tensor product with a finite set of functions as the functions of two
variables. -/
theorem productMap_mapFunctor_apply (X Y : Type u) [Fintype Y] [DecidableEq Y]
    (t : (X → k) ⊗[k] (Y → k)) (x : X) (y : Y) :
    Algebra.TensorProduct.productMap ((mapFunctor k).map (fst X Y).op).hom
        ((mapFunctor k).map (snd X Y).op).hom t (x, y) =
      Algebra.TensorProduct.piScalarRight k k (X → k) Y t y x := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]; rfl
  | tmul a b =>
    rw [productMap_mapFunctor_tmul, Algebra.TensorProduct.piScalarRight_tmul_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm]
  | add s t hs ht =>
    rw [map_add, map_add]
    exact congrArg₂ (· + ·) hs ht

/-- On sets the map `Hopf.externalProduct` of the identities sends `a ⊗ b` to the function
`(x, y) ↦ a x * b y`. -/
theorem externalProduct_mapFunctor_tmul (X Y : Type u) (a : X → k) (b : Y → k) (x : X) (y : Y) :
    externalProduct k (mapFunctor k) X Y (a ⊗ₜ b) (x, y) = a x * b y :=
  productMap_mapFunctor_tmul k X Y a b x y

/-- For a finite group `G` the map from the algebraic tensor product `A ⊗ A` to
`Map (G × G, k)` is an isomorphism, so that all tensor products are the algebraic ones; more
generally the map from the algebraic tensor product of the functions on two sets to the
functions on the product is bijective when the second set is finite. -/
theorem bijective_productMap_mapFunctor (X Y : Type u) [Finite Y] :
    Function.Bijective (Algebra.TensorProduct.productMap ((mapFunctor k).map (fst X Y).op).hom
      ((mapFunctor k).map (snd X Y).op).hom) := by
  classical
  have := Fintype.ofFinite Y
  have e : (Algebra.TensorProduct.productMap ((mapFunctor k).map (fst X Y).op).hom
      ((mapFunctor k).map (snd X Y).op).hom : (X → k) ⊗[k] (Y → k) → (X × Y → k)) =
      (fun F p => F p.2 p.1) ∘ Algebra.TensorProduct.piScalarRight k k (X → k) Y :=
    funext fun t => funext fun p => productMap_mapFunctor_apply k X Y t p.1 p.2
  rw [e]
  refine Function.Bijective.comp ⟨fun F F' hF => ?_, fun f => ⟨fun y x => f (x, y), rfl⟩⟩
    (Algebra.TensorProduct.piScalarRight k k (X → k) Y).bijective
  funext y x
  exact congrFun hF (x, y)

/-- For a finite group the functions form an ordinary Hopf algebra, with the coproduct
`Δ f = ∑ f (x y) δ_x ⊗ δ_y` in the algebraic tensor product: the map to the functions on `G × G`
carries its coproduct to `Δ`, and its counit and antipode are `ε` and `S`. -/
theorem functionHopf_map_eq_hopfAlgebra (G : Type u) [Group G] [Fintype G] [DecidableEq G]
    (φ : G → k) :
    Algebra.TensorProduct.productMap ((mapFunctor k).map (fst G G).op).hom
        ((mapFunctor k).map (snd G G).op).hom
        ((Hadic.FunctionMonoid.hopfAlgebra k G).comul φ) =
        (functionHopf (mapFunctor k) (bijective_algebraMap_mapFunctor k) (typeGrp G).X).1.2.1 φ ∧
      (Hadic.FunctionMonoid.hopfAlgebra k G).counit φ =
        (functionHopf (mapFunctor k) (bijective_algebraMap_mapFunctor k)
          (typeGrp G).X).1.2.2.2.1 φ ∧
      (Hadic.FunctionMonoid.hopfAlgebra k G).antipode φ =
        (functionHopf (mapFunctor k) (bijective_algebraMap_mapFunctor k)
          (typeGrp G).X).1.2.2.2.2 φ := by
  refine ⟨?_, (functionHopf_map_counit k G φ).symm, rfl⟩
  funext p
  refine (productMap_mapFunctor_apply k G G _ p.1 p.2).trans ?_
  rw [← Hadic.FunctionMonoid.repr_eq]
  exact Hadic.FunctionMonoid.repr_comul φ p.1 p.2

/-- The rows of a function of two variables that comes from the algebraic tensor product span a
finitely generated module: there is a finite set of functions on the second set whose span
contains every row `y ↦ F (x, y)`. -/
theorem exists_finite_span_productMap_mapFunctor (X Y : Type u) (t : (X → k) ⊗[k] (Y → k)) :
    ∃ w : Set (Y → k), w.Finite ∧ ∀ x : X, (fun y =>
      Algebra.TensorProduct.productMap ((mapFunctor k).map (fst X Y).op).hom
        ((mapFunctor k).map (snd X Y).op).hom t (x, y)) ∈ Submodule.span k w := by
  induction t using TensorProduct.induction_on with
  | zero =>
    refine ⟨∅, Set.finite_empty, fun x => ?_⟩
    rw [map_zero]
    exact Submodule.zero_mem _
  | tmul a b =>
    refine ⟨{b}, Set.finite_singleton b, fun x => ?_⟩
    have e : (fun y => Algebra.TensorProduct.productMap ((mapFunctor k).map (fst X Y).op).hom
        ((mapFunctor k).map (snd X Y).op).hom (a ⊗ₜ[k] b) (x, y)) = a x • b :=
      funext fun y => productMap_mapFunctor_tmul k X Y a b x y
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  | add s t hs ht =>
    obtain ⟨w, hw, hws⟩ := hs
    obtain ⟨w', hw', hwt⟩ := ht
    refine ⟨w ∪ w', hw.union hw', fun x => ?_⟩
    rw [map_add]
    exact Submodule.add_mem _ (Submodule.span_mono Set.subset_union_left (hws x))
      (Submodule.span_mono Set.subset_union_right (hwt x))

/-- For an infinite group the coproduct takes values outside the algebraic tensor product: over
a ring `k ≠ 0` the coproduct of the delta function at the unit, the delta function of the pairs
`(g, g⁻¹)`, is not in the image of the algebraic tensor product. -/
theorem functionHopf_map_comul_single_notMem_range [Nontrivial k] [Infinite G] [DecidableEq G] :
    (functionHopf (mapFunctor k) (bijective_algebraMap_mapFunctor k) (typeGrp G).X).1.2.1
        (Pi.single 1 1 : G → k) ∉
      Set.range (Algebra.TensorProduct.productMap ((mapFunctor k).map (fst G G).op).hom
        ((mapFunctor k).map (snd G G).op).hom) := by
  rintro ⟨t, ht⟩
  obtain ⟨w, hw, hws⟩ := exists_finite_span_productMap_mapFunctor k G G t
  have := hw.to_subtype
  have hspan : Set.range (fun x : G => (Pi.single x 1 : G → k)) ≤ Submodule.span k w := by
    rintro _ ⟨x, rfl⟩
    have e : (fun y => Algebra.TensorProduct.productMap ((mapFunctor k).map (fst G G).op).hom
        ((mapFunctor k).map (snd G G).op).hom t (x⁻¹, y)) = Pi.single x 1 := by
      funext y
      refine (congrFun ht (x⁻¹, y)).trans ((functionHopf_map_comul_single k G 1 x⁻¹ y).trans ?_)
      rw [Pi.single_apply]
      exact if_congr (by rw [inv_mul_eq_one, eq_comm]) rfl rfl
    exact (e ▸ hws x⁻¹ : (Pi.single x 1 : G → k) ∈ Submodule.span k w)
  have := LinearIndependent.finite_of_le_span_finite _ (Pi.linearIndependent_single_one G k) w
    hspan
  exact not_finite G

/-- The coproduct of a group that is not abelian is not cocommutative: on the permutations of
three letters there is an integer function `φ` and a pair `(g, h)` with
`Δ φ (g, h) ≠ Δ φ (h, g)`. -/
theorem functionHopf_map_comul_perm_ne :
    ∃ (φ : Equiv.Perm (Fin 3) → ℤ) (g h : Equiv.Perm (Fin 3)),
      (functionHopf (mapFunctor ℤ) (bijective_algebraMap_mapFunctor ℤ)
          (typeGrp (Equiv.Perm (Fin 3))).X).1.2.1 φ (g, h) ≠
        (functionHopf (mapFunctor ℤ) (bijective_algebraMap_mapFunctor ℤ)
          (typeGrp (Equiv.Perm (Fin 3))).X).1.2.1 φ (h, g) := by
  refine ⟨Pi.single (Equiv.swap 0 1 * Equiv.swap 1 2) 1, Equiv.swap 0 1, Equiv.swap 1 2, ?_⟩
  rw [functionHopf_map_comul_single, functionHopf_map_comul_single]
  decide

/-- The antipode is not the identity: on the integers, written multiplicatively, the antipode
of the coordinate function takes the value `-1` at the generator. -/
theorem functionHopf_map_antipode_int :
    (functionHopf (mapFunctor ℤ) (bijective_algebraMap_mapFunctor ℤ)
        (typeGrp (Multiplicative ℤ)).X).1.2.2.2.2 (fun x => Multiplicative.toAdd x)
        (Multiplicative.ofAdd (1 : ℤ)) = (-1 : ℤ) :=
  (functionHopf_map_antipode ℤ (Multiplicative ℤ) (fun x => Multiplicative.toAdd x)
    (Multiplicative.ofAdd (1 : ℤ))).trans (toAdd_inv _)

/-- The counit is the value at no other point than the unit: for `g ≠ e` the delta function at
the unit has counit `1` and the value `0` at `g`. -/
theorem functionHopf_map_counit_single [DecidableEq G] (g : G) (hg : g ≠ 1) :
    (functionHopf (mapFunctor k) (bijective_algebraMap_mapFunctor k) (typeGrp G).X).1.2.2.2.1
        (Pi.single 1 1 : G → k) = 1 ∧ (Pi.single 1 1 : G → k) g = 0 :=
  ⟨(functionHopf_map_counit k G (Pi.single 1 1)).trans (Pi.single_eq_same 1 1),
    Pi.single_eq_of_ne hg 1⟩

end Sets

/-! ### Setting (b): affine group schemes and their coordinate rings -/

section Scheme

variable (k : Type u) [CommRing k]

/-- The coordinate ring of the point `Spec k` is `k`. -/
theorem bijective_algebraMap_unopUnop :
    Function.Bijective (algebraMap k
      ((unopUnop (CommAlgCat.{u} k)).obj (op (𝟙_ (CommAlgCat.{u} k)ᵒᵖ)))) :=
  Function.bijective_id

/-- The coordinate ring of a product of affine schemes over `k` is the algebraic tensor product
over `k` of the coordinate rings. -/
theorem unopUnop_obj_tensorObj (X Y : (CommAlgCat.{u} k)ᵒᵖ) :
    (unopUnop (CommAlgCat.{u} k)).obj (op (X ⊗ Y)) = CommAlgCat.of k (X.unop ⊗[k] Y.unop) :=
  rfl

/-- For affine schemes the map from the algebraic tensor product of the coordinate rings to the
coordinate ring of the product is the identity. -/
theorem productMap_unopUnop (X Y : (CommAlgCat.{u} k)ᵒᵖ) :
    Algebra.TensorProduct.productMap ((unopUnop (CommAlgCat.{u} k)).map (fst X Y).op).hom
      ((unopUnop (CommAlgCat.{u} k)).map (snd X Y).op).hom =
      AlgHom.id k (X.unop ⊗[k] Y.unop) := by
  refine Algebra.TensorProduct.ext' fun (a : X.unop) (b : Y.unop) => ?_
  rw [Algebra.TensorProduct.productMap_apply_tmul]
  change ((a ⊗ₜ[k] (1 : Y.unop) : X.unop ⊗[k] Y.unop) *
    ((1 : X.unop) ⊗ₜ[k] b : X.unop ⊗[k] Y.unop)) = a ⊗ₜ[k] b
  rw [Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul]

variable (G : (CommAlgCat.{u} k)ᵒᵖ) [GrpObj G]

/-- For an affine group scheme `G` over `k`, a group object of the opposite of the category of
commutative `k`-algebras, with coordinate ring `G.unop`, the coproduct is the coproduct of the
Hopf algebra of the coordinate ring, with values in the algebraic tensor product. -/
theorem functionHopf_scheme_comul :
    ((functionHopf (unopUnop (CommAlgCat.{u} k)) (bijective_algebraMap_unopUnop k) G).1.2.1 :
      G.unop →ₐ[k] G.unop ⊗[k] G.unop) = Bialgebra.comulAlgHom k G.unop :=
  rfl

/-- For an affine group scheme the product is the multiplication map `a ⊗ b ↦ a b` of the
coordinate ring. -/
theorem functionHopf_scheme_mul :
    ((functionHopf (unopUnop (CommAlgCat.{u} k)) (bijective_algebraMap_unopUnop k) G).1.1 :
      G.unop ⊗[k] G.unop →ₐ[k] G.unop) = Algebra.TensorProduct.lmul' k :=
  Algebra.TensorProduct.ext' fun (a b : G.unop) => by
    have e : (a ⊗ₜ[k] b : G.unop ⊗[k] G.unop) =
        ((a ⊗ₜ[k] (1 : G.unop) : G.unop ⊗[k] G.unop) *
          ((1 : G.unop) ⊗ₜ[k] b : G.unop ⊗[k] G.unop)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul]
    exact (congrArg _ e).trans ((functionHopf_mul_externalProduct (unopUnop (CommAlgCat.{u} k))
      (bijective_algebraMap_unopUnop k) G a b).trans
        (Algebra.TensorProduct.lmul'_apply_tmul a b).symm)

/-- For an affine group scheme the counit is the counit of the Hopf algebra of the coordinate
ring. -/
theorem functionHopf_scheme_counit :
    ((functionHopf (unopUnop (CommAlgCat.{u} k)) (bijective_algebraMap_unopUnop k) G).1.2.2.2.1 :
      G.unop →ₐ[k] k) = Bialgebra.counitAlgHom k G.unop :=
  AlgHom.ext fun φ => algebraMap_functionHopf_counit (unopUnop (CommAlgCat.{u} k))
    (bijective_algebraMap_unopUnop k) G φ

/-- For an affine group scheme the antipode is the antipode of the Hopf algebra of the
coordinate ring. -/
theorem functionHopf_scheme_antipode :
    ((functionHopf (unopUnop (CommAlgCat.{u} k)) (bijective_algebraMap_unopUnop k) G).1.2.2.2.2 :
      G.unop →ₐ[k] G.unop) = HopfAlgebra.antipodeAlgHom k G.unop :=
  rfl

/-- For the spectrum of a commutative Hopf algebra `H` over `k` the three maps are the
coproduct, the counit and the antipode of `H`: the Hopf algebra of functions on an affine group
scheme is an ordinary Hopf algebra. -/
theorem functionHopf_spec (H : Type u) [CommRing H] [HopfAlgebra k H] :
    ((functionHopf (unopUnop (CommAlgCat.{u} k)) (bijective_algebraMap_unopUnop k)
        (op (CommAlgCat.of k H))).1.2.1 : H →ₐ[k] H ⊗[k] H) = Bialgebra.comulAlgHom k H ∧
      ((functionHopf (unopUnop (CommAlgCat.{u} k)) (bijective_algebraMap_unopUnop k)
        (op (CommAlgCat.of k H))).1.2.2.2.1 : H →ₐ[k] k) = Bialgebra.counitAlgHom k H ∧
      ((functionHopf (unopUnop (CommAlgCat.{u} k)) (bijective_algebraMap_unopUnop k)
        (op (CommAlgCat.of k H))).1.2.2.2.2 : H →ₐ[k] H) = HopfAlgebra.antipodeAlgHom k H :=
  ⟨rfl, AlgHom.ext fun φ => algebraMap_functionHopf_counit (unopUnop (CommAlgCat.{u} k))
    (bijective_algebraMap_unopUnop k) (op (CommAlgCat.of k H)) φ, rfl⟩

/-- The coordinate ring `HopfAlgebra.FunctionAlgebra k G` of an affine group scheme `G` over
`k`, with its Hopf algebra structure: the three maps are its coproduct, its counit and its
antipode. -/
theorem functionHopf_functionAlgebra (G : Grp (CommAlgCat.{u} k)ᵒᵖ) :
    ((functionHopf (unopUnop (CommAlgCat.{u} k)) (bijective_algebraMap_unopUnop k) G.X).1.2.1 :
        HopfAlgebra.FunctionAlgebra k G →ₐ[k]
          HopfAlgebra.FunctionAlgebra k G ⊗[k] HopfAlgebra.FunctionAlgebra k G) =
        Bialgebra.comulAlgHom k (HopfAlgebra.FunctionAlgebra k G) ∧
      ((functionHopf (unopUnop (CommAlgCat.{u} k)) (bijective_algebraMap_unopUnop k)
          G.X).1.2.2.2.1 :
        HopfAlgebra.FunctionAlgebra k G →ₐ[k] k) =
        Bialgebra.counitAlgHom k (HopfAlgebra.FunctionAlgebra k G) ∧
      ((functionHopf (unopUnop (CommAlgCat.{u} k)) (bijective_algebraMap_unopUnop k)
          G.X).1.2.2.2.2 :
        HopfAlgebra.FunctionAlgebra k G →ₐ[k] HopfAlgebra.FunctionAlgebra k G) =
        HopfAlgebra.antipodeAlgHom k (HopfAlgebra.FunctionAlgebra k G) :=
  ⟨functionHopf_scheme_comul k G.X, functionHopf_scheme_counit k G.X,
    functionHopf_scheme_antipode k G.X⟩

open LaurentPolynomial in
/-- The multiplicative group, the spectrum of the Laurent polynomials: the powers of the
coordinate `T` are characters, so `Δ T^n = T^n ⊗ T^n`, `ε T^n = 1` and `S T^n = T^(-n)`. -/
theorem functionHopf_multiplicativeGroup (n : ℤ) :
    (functionHopf (unopUnop (CommAlgCat.{u} k)) (bijective_algebraMap_unopUnop k)
        (op (CommAlgCat.of k k[T;T⁻¹]))).1.2.1 (T n) = (T n : k[T;T⁻¹]) ⊗ₜ[k] (T n : k[T;T⁻¹]) ∧
      (functionHopf (unopUnop (CommAlgCat.{u} k)) (bijective_algebraMap_unopUnop k)
        (op (CommAlgCat.of k k[T;T⁻¹]))).1.2.2.2.1 (T n) = 1 ∧
      (functionHopf (unopUnop (CommAlgCat.{u} k)) (bijective_algebraMap_unopUnop k)
        (op (CommAlgCat.of k k[T;T⁻¹]))).1.2.2.2.2 (T n) = (T (-n) : k[T;T⁻¹]) := by
  obtain ⟨h1, h2, h3⟩ := functionHopf_spec k k[T;T⁻¹]
  refine ⟨?_, ?_, ?_⟩
  · exact (congrArg (fun f : k[T;T⁻¹] →ₐ[k] k[T;T⁻¹] ⊗[k] k[T;T⁻¹] => f (T n)) h1).trans
      (LaurentPolynomial.comul_T n)
  · exact (congrArg (fun f : k[T;T⁻¹] →ₐ[k] k => f (T n)) h2).trans
      (LaurentPolynomial.counit_T n)
  · exact (congrArg (fun f : k[T;T⁻¹] →ₐ[k] k[T;T⁻¹] => f (T n)) h3).trans
      (LaurentPolynomial.antipode_T n)

end Scheme

/-! ### Setting (c): real Lie groups and smooth functions -/

section Lie

variable (𝕜 : Type) [RCLike 𝕜] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (G : Type) [Group G] [TopologicalSpace G]
  [ChartedSpace H G] [LieGroup I ∞ G]

/-- The group object of the category of smooth manifolds given by a real Lie group `G` has the
multiplication, the unit and the inversion of `G`. -/
theorem grpObjOf_mul_one_inv (g h : G) :
    SmoothSpace.map μ[SmoothSpace.of I G] (g, h) = g * h ∧
      SmoothSpace.map η[SmoothSpace.of I G] PUnit.unit = (1 : G) ∧
      SmoothSpace.map ι[SmoothSpace.of I G] g = g⁻¹ :=
  ⟨rfl, rfl, rfl⟩

/-- A smooth map `f` induces the pullback `f^* ψ = ψ ∘ f` on smooth functions. -/
theorem smoothFunctor_map_apply {X Y : SmoothSpace} (f : X ⟶ Y) (ψ : SmoothFun 𝕜 Y) (x : X.M) :
    ((smoothFunctor 𝕜).map f.op).hom ψ x = ψ (SmoothSpace.map f x) :=
  rfl

/-- The product of the smooth functions on a real Lie group restricts a smooth function on
`G × G` to the diagonal: `m F g = F (g, g)`. -/
theorem functionHopf_smooth_mul (F : C^∞⟮I.prod I, G × G; 𝓘(ℝ, 𝕜), 𝕜⟯) (g : G) :
    (functionHopf (smoothFunctor 𝕜) (bijective_algebraMap_smoothFunctor 𝕜)
      (SmoothSpace.of I G)).1.1 F g = F (g, g) :=
  rfl

/-- The coproduct of the smooth functions on a real Lie group, with values in the smooth
functions on `G × G`: `Δ φ (g, h) = φ (g h)`. -/
theorem functionHopf_smooth_comul (φ : C^∞⟮I, G; 𝓘(ℝ, 𝕜), 𝕜⟯) (g h : G) :
    (functionHopf (smoothFunctor 𝕜) (bijective_algebraMap_smoothFunctor 𝕜)
      (SmoothSpace.of I G)).1.2.1 φ (g, h) = φ (g * h) :=
  rfl

/-- The counit of the smooth functions on a real Lie group evaluates at the identity element:
`ε φ = φ e`. -/
theorem functionHopf_smooth_counit (φ : C^∞⟮I, G; 𝓘(ℝ, 𝕜), 𝕜⟯) :
    (functionHopf (smoothFunctor 𝕜) (bijective_algebraMap_smoothFunctor 𝕜)
      (SmoothSpace.of I G)).1.2.2.2.1 φ = φ 1 :=
  (bijective_algebraMap_smoothFunctor 𝕜).1 <|
    (algebraMap_functionHopf_counit (smoothFunctor 𝕜) (bijective_algebraMap_smoothFunctor 𝕜)
      (SmoothSpace.of I G) φ).trans (SmoothFun.ext_apply fun _ => rfl)

/-- The antipode of the smooth functions on a real Lie group: `S φ g = φ g⁻¹`. -/
theorem functionHopf_smooth_antipode (φ : C^∞⟮I, G; 𝓘(ℝ, 𝕜), 𝕜⟯) (g : G) :
    (functionHopf (smoothFunctor 𝕜) (bijective_algebraMap_smoothFunctor 𝕜)
      (SmoothSpace.of I G)).1.2.2.2.2 φ g = φ g⁻¹ :=
  rfl

/-- The algebraic tensor product of the smooth functions on two manifolds maps into the smooth
functions on the product by `a ⊗ b ↦ ((x, y) ↦ a x * b y)`. -/
theorem productMap_smoothFunctor_tmul (X Y : SmoothSpace) (a : SmoothFun 𝕜 X)
    (b : SmoothFun 𝕜 Y) (x : X.M) (y : Y.M) :
    Algebra.TensorProduct.productMap ((smoothFunctor 𝕜).map (fst X Y).op).hom
      ((smoothFunctor 𝕜).map (snd X Y).op).hom (a ⊗ₜ[𝕜] b) (x, y) = a x * b y := by
  rw [Algebra.TensorProduct.productMap_apply_tmul]
  rfl

/-- On the circle, the Lie group of the complex numbers of modulus one, the coordinate function
`ζ` is group-like: `Δ ζ (z, w) = ζ z * ζ w`. -/
theorem functionHopf_circle_comul (z w : Circle) :
    (functionHopf (smoothFunctor ℂ) (bijective_algebraMap_smoothFunctor ℂ)
      (SmoothSpace.of (𝓡 1) Circle)).1.2.1 circleCoordinate (z, w) =
      circleCoordinate z * circleCoordinate w :=
  (functionHopf_smooth_comul ℂ (𝓡 1) Circle circleCoordinate z w).trans (Circle.coe_mul z w)

/-- On the circle the counit of the coordinate function is `1`. -/
theorem functionHopf_circle_counit :
    (functionHopf (smoothFunctor ℂ) (bijective_algebraMap_smoothFunctor ℂ)
      (SmoothSpace.of (𝓡 1) Circle)).1.2.2.2.1 circleCoordinate = 1 :=
  (functionHopf_smooth_counit ℂ (𝓡 1) Circle circleCoordinate).trans Circle.coe_one

/-- On the circle the antipode of the coordinate function is its complex conjugate. -/
theorem functionHopf_circle_antipode (z : Circle) :
    (functionHopf (smoothFunctor ℂ) (bijective_algebraMap_smoothFunctor ℂ)
      (SmoothSpace.of (𝓡 1) Circle)).1.2.2.2.2 circleCoordinate z =
      (starRingEnd ℂ) (circleCoordinate z) :=
  (functionHopf_smooth_antipode ℂ (𝓡 1) Circle circleCoordinate z).trans
    (Circle.coe_inv_eq_conj z)

/-- The coproduct is not the pullback along the first projection: at the pair `(1, -1)` of
points of the circle the coproduct of the coordinate function takes the value `-1`, and the
coordinate function the value `1` at the first point. -/
theorem functionHopf_circle_comul_one_exp_pi :
    (functionHopf (smoothFunctor ℂ) (bijective_algebraMap_smoothFunctor ℂ)
      (SmoothSpace.of (𝓡 1) Circle)).1.2.1 circleCoordinate ((1 : Circle), Circle.exp Real.pi) =
        -1 ∧ circleCoordinate 1 = 1 := by
  refine ⟨(functionHopf_smooth_comul ℂ (𝓡 1) Circle circleCoordinate 1 _).trans ?_,
    Circle.coe_one⟩
  rw [_root_.one_mul, circleCoordinate_apply, Circle.coe_exp, Complex.exp_pi_mul_I]

end Lie

end Hopf.FunctionHopfSanity
