/-
The Hopf algebra of functions on a group, in a setting of spaces and function algebras.
-/
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The Hopf algebra of functions on a group

Functions on a group `G` with values in a commutative ring `k` form a commutative algebra `A`,
and the group structure of `G` gives `A` a coproduct, a counit and an antipode:
`Δ φ (g, h) = φ (g h)`, `ε φ = φ e` and `S φ g = φ g⁻¹`. What a function is depends on the kind
of group: every map on an abstract group, a regular function on an affine group scheme, a smooth
function on a Lie group. In each case the functions on the spaces of the same kind form a
contravariant functor `Fun` to commutative `k`-algebras, the coproduct takes its values in the
functions on `G × G`, which stand for the tensor square of `A` that fits the case (the algebraic
one for group schemes and finite groups, a completed one otherwise), and the structure maps are
pullbacks: along the diagonal, the multiplication, the unit and the inversion of `G`.

This file states that once, for a group object `G` of a category of spaces with finite products
and a functor `Fun` on it:

* `Hopf.externalProduct Fun X Y`: the map `Fun X ⊗ Fun Y → Fun (X × Y)` from the algebraic
  tensor product, `a ⊗ b ↦ ((x, y) ↦ a x * b y)`;
* `Hopf.functionHopf Fun h G`: the product `Fun (G × G) → A`, the coproduct `A → Fun (G × G)`,
  the unit `k → A`, the counit `A → k` and the antipode `A → A` of the algebra `A = Fun G`,
  with the identities `Hopf.IsFunctionHopf`: coassociativity, the counit and antipode laws, and
  `m (a ⊗ b) = a b`.

The three cases (sets with all maps, affine schemes with their coordinate rings, manifolds with
smooth functions) and the agreement with Mathlib's Hopf algebras in the case of group schemes
are in the tests.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite TensorProduct

universe v u w

namespace Hopf

section Laws

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  (Fun : Cᵒᵖ ⥤ CommAlgCat.{w} k) (G : C) [GrpObj G]

/-- Associativity of the multiplication of a group object `G`, passed through a contravariant
functor `Fun` to commutative algebras: the pullbacks of `μ^* φ` along `μ × id` and along
`id × μ` agree. -/
theorem map_comul_coassoc (φ : Fun.obj (op G)) :
    (Fun.map (μ[G] ▷ G).op).hom ((Fun.map μ[G].op).hom φ) =
      (Fun.map ((α_ G G G).hom ≫ G ◁ μ[G]).op).hom ((Fun.map μ[G].op).hom φ) := by
  change ((Fun.map μ[G].op) ≫ Fun.map (μ[G] ▷ G).op).hom φ =
    ((Fun.map μ[G].op) ≫ Fun.map ((α_ G G G).hom ≫ G ◁ μ[G]).op).hom φ
  rw [← Fun.map_comp, ← Fun.map_comp, ← op_comp, ← op_comp, MonObj.mul_assoc, Category.assoc]

/-- The left unit law of a group object `G`, passed through a contravariant functor `Fun`: the
pullback of `μ^* φ` along `g ↦ (e, g)` is `φ`. -/
theorem map_comul_counit_left (φ : Fun.obj (op G)) :
    (Fun.map (lift (toUnit G ≫ η[G]) (𝟙 G)).op).hom ((Fun.map μ[G].op).hom φ) = φ := by
  change ((Fun.map μ[G].op) ≫ Fun.map (lift (toUnit G ≫ η[G]) (𝟙 G)).op).hom φ = φ
  rw [← Fun.map_comp, ← op_comp, lift_comp_one_left]
  simp

/-- The right unit law of a group object `G`, passed through a contravariant functor `Fun`: the
pullback of `μ^* φ` along `g ↦ (g, e)` is `φ`. -/
theorem map_comul_counit_right (φ : Fun.obj (op G)) :
    (Fun.map (lift (𝟙 G) (toUnit G ≫ η[G])).op).hom ((Fun.map μ[G].op).hom φ) = φ := by
  change ((Fun.map μ[G].op) ≫ Fun.map (lift (𝟙 G) (toUnit G ≫ η[G])).op).hom φ = φ
  rw [← Fun.map_comp, ← op_comp, lift_comp_one_right]
  simp

/-- The left inverse law of a group object `G`, passed through a contravariant functor `Fun`:
the pullback of `μ^* φ` along `g ↦ (g⁻¹, g)` is the pullback of `e^* φ` to `G`. -/
theorem map_comul_antipode_left (φ : Fun.obj (op G)) :
    (Fun.map (lift (𝟙 G) (𝟙 G)).op).hom
        ((Fun.map (ι[G] ▷ G).op).hom ((Fun.map μ[G].op).hom φ)) =
      (Fun.map (toUnit G).op).hom ((Fun.map η[G].op).hom φ) := by
  change ((Fun.map μ[G].op) ≫ Fun.map (ι[G] ▷ G).op ≫ Fun.map (lift (𝟙 G) (𝟙 G)).op).hom φ =
    (Fun.map η[G].op ≫ Fun.map (toUnit G).op).hom φ
  rw [← Fun.map_comp, ← Fun.map_comp, ← Fun.map_comp, ← op_comp, ← op_comp, ← op_comp,
    Category.assoc, lift_whiskerRight_assoc, Category.id_comp, GrpObj.left_inv]

/-- The right inverse law of a group object `G`, passed through a contravariant functor `Fun`:
the pullback of `μ^* φ` along `g ↦ (g, g⁻¹)` is the pullback of `e^* φ` to `G`. -/
theorem map_comul_antipode_right (φ : Fun.obj (op G)) :
    (Fun.map (lift (𝟙 G) (𝟙 G)).op).hom
        ((Fun.map (G ◁ ι[G]).op).hom ((Fun.map μ[G].op).hom φ)) =
      (Fun.map (toUnit G).op).hom ((Fun.map η[G].op).hom φ) := by
  change ((Fun.map μ[G].op) ≫ Fun.map (G ◁ ι[G]).op ≫ Fun.map (lift (𝟙 G) (𝟙 G)).op).hom φ =
    (Fun.map η[G].op ≫ Fun.map (toUnit G).op).hom φ
  rw [← Fun.map_comp, ← Fun.map_comp, ← Fun.map_comp, ← op_comp, ← op_comp, ← op_comp,
    Category.assoc, lift_whiskerLeft_assoc, Category.id_comp, GrpObj.right_inv]

variable {Fun} in
/-- A function on the point, pulled back to a space `X`, is the constant function of `X` given
by the scalar which it is on the point. -/
theorem map_toUnit_eq_algebraMap (h : Function.Bijective (algebraMap k (Fun.obj (op (𝟙_ C)))))
    (X : C) (c : Fun.obj (op (𝟙_ C))) :
    (Fun.map (toUnit X).op).hom c = algebraMap k (Fun.obj (op X))
      ((AlgEquiv.ofBijective (Algebra.ofId k (Fun.obj (op (𝟙_ C)))) h).symm c) := by
  conv_lhs =>
    rw [← (AlgEquiv.ofBijective (Algebra.ofId k (Fun.obj (op (𝟙_ C)))) h).apply_symm_apply c]
  exact AlgHom.commutes _ _

variable (k)

/-- The map from the algebraic tensor product of the functions on `X` and on `Y` to the
functions on `X × Y`: `a ⊗ b` goes to the product of the pullbacks of `a` and `b` along the two
projections, the function `(x, y) ↦ a x * b y`. -/
noncomputable def externalProduct (X Y : C) :
    Fun.obj (op X) ⊗[k] Fun.obj (op Y) →ₐ[k] Fun.obj (op (X ⊗ Y)) :=
  Algebra.TensorProduct.productMap (Fun.map (fst X Y).op).hom (Fun.map (snd X Y).op).hom

omit [GrpObj G] in
/-- The pullback along the diagonal sends the external product of `a` and `b` to `a * b`. -/
theorem map_diagonal_externalProduct (a b : Fun.obj (op G)) :
    (Fun.map (lift (𝟙 G) (𝟙 G)).op).hom (externalProduct k Fun G G (a ⊗ₜ[k] b)) = a * b := by
  rw [externalProduct, Algebra.TensorProduct.productMap_apply_tmul, map_mul]
  change (Fun.map (fst G G).op ≫ Fun.map (lift (𝟙 G) (𝟙 G)).op).hom a *
    (Fun.map (snd G G).op ≫ Fun.map (lift (𝟙 G) (𝟙 G)).op).hom b = a * b
  rw [← Fun.map_comp, ← Fun.map_comp, ← op_comp, ← op_comp, lift_fst, lift_snd]
  simp

end Laws

/-- The identities of a Hopf algebra for a tuple `(m, Δ, i, ε, S)` of maps on the algebra
`A = Fun G` of functions on a group object `G`, where `Fun (G × G)` stands for the tensor square
of `A` and a tensor product of structure maps is the pullback along the product map:
coassociativity `(Δ ⊗ id) Δ = (id ⊗ Δ) Δ`, read with the pullbacks along `μ × id` and `id × μ`
in `Fun (G × G × G)`; the counit laws `(ε ⊗ id) Δ = id = (id ⊗ ε) Δ`, read with the pullbacks
along `g ↦ (e, g)` and `g ↦ (g, e)`; the antipode laws `m (S ⊗ id) Δ = i ε = m (id ⊗ S) Δ`,
read with the pullbacks along `ι × id` and `id × ι`; `m (a ⊗ b) = a b`: the product is the
multiplication of `A` on the image of `A ⊗ A`; and `S` is the pullback along `ι`, so that the
pullbacks along `ι × id` and `id × ι` are `S ⊗ id` and `id ⊗ S`. -/
def IsFunctionHopf {k : Type w} [CommRing k] {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] (Fun : Cᵒᵖ ⥤ CommAlgCat.{w} k) (G : C) [GrpObj G]
    (t : (Fun.obj (op (G ⊗ G)) →ₐ[k] Fun.obj (op G)) ×
      (Fun.obj (op G) →ₐ[k] Fun.obj (op (G ⊗ G))) × (k →ₐ[k] Fun.obj (op G)) ×
      (Fun.obj (op G) →ₐ[k] k) × (Fun.obj (op G) →ₐ[k] Fun.obj (op G))) : Prop :=
  (∀ φ, (Fun.map (μ[G] ▷ G).op).hom (t.2.1 φ) =
      (Fun.map ((α_ G G G).hom ≫ G ◁ μ[G]).op).hom (t.2.1 φ)) ∧
    (∀ φ, (Fun.map (lift (toUnit G ≫ η[G]) (𝟙 G)).op).hom (t.2.1 φ) = φ) ∧
    (∀ φ, (Fun.map (lift (𝟙 G) (toUnit G ≫ η[G])).op).hom (t.2.1 φ) = φ) ∧
    (∀ φ, t.1 ((Fun.map (ι[G] ▷ G).op).hom (t.2.1 φ)) = t.2.2.1 (t.2.2.2.1 φ)) ∧
    (∀ φ, t.1 ((Fun.map (G ◁ ι[G]).op).hom (t.2.1 φ)) = t.2.2.1 (t.2.2.2.1 φ)) ∧
    (∀ a b : Fun.obj (op G), t.1 (externalProduct k Fun G G (a ⊗ₜ[k] b)) = a * b) ∧
    t.2.2.2.2 = (Fun.map ι[G].op).hom

/-- **The Hopf algebra of functions on a group.** Let `C` be a category with finite products,
the spaces of a setting, let `Fun : Cᵒᵖ ⥤ CommAlgCat k` send a space to its algebra of `k`-valued
functions and a map `f` to the pullback `ψ ↦ ψ ∘ f`, with `Fun (point) = k` (the hypothesis `h`),
and let `G` be a group object of `C`, with multiplication `μ : G × G → G`, unit `η : point → G`
and inversion `ι : G → G`. The algebra `Fun (G × G)` stands for the tensor square of the
commutative `k`-algebra `A = Fun G`: it is `Map (G × G, k)` for the maps on an abstract group,
the algebraic `A ⊗ A` for the coordinate ring of an affine group scheme, and the smooth functions
on `G × G` for a Lie group. The value is the tuple `(m, Δ, i, ε, S)` of

* the product `m : Fun (G × G) → A`, the pullback along the diagonal, so `m (a ⊗ b) = a b` for
  the image of `a ⊗ b` in `Fun (G × G)` under `Hopf.externalProduct`;
* the coproduct `Δ = Fun μ : A → Fun (G × G)`, so `Δ φ (g, h) = φ (g h)`;
* the unit `i : k → A`, the structure map `c ↦ c · 1`;
* the counit `ε : A → k`, the pullback `Fun η : A → Fun (point)` read in `k`, so `ε φ = φ e`;
* the antipode `S = Fun ι : A → A`, so `S φ g = φ g⁻¹`;

with the identities of a Hopf algebra, in which a tensor product of structure maps is the
pullback along the product map: coassociativity `(Δ ⊗ id) Δ = (id ⊗ Δ) Δ` with `μ × id` and
`id × μ`, the counit laws `(ε ⊗ id) Δ = id = (id ⊗ ε) Δ` with `g ↦ (e, g)` and `g ↦ (g, e)`, and
the antipode laws `m (S ⊗ id) Δ = i ε = m (id ⊗ S) Δ` with `ι × id` and `id × ι`; the last
identity but one is `m (a ⊗ b) = a b`, and the last says that `S` is the pullback along `ι`,
so that `ι × id` and `id × ι` give `S ⊗ id` and `id ⊗ S`.

See more: sawin-roots-of-unity p.7
See more: egno-tensor-categories p.113
Convention: a setting is a category with finite products and its function algebras `Fun`, `Fun (point) = k` (sets and all maps, affine schemes, manifolds and smooth functions; one group object covers the three). Its ⊗ is given by `Fun (G × G) = A ⊗ A`; `A ⊗_k A` maps there by `externalProduct`. -/
noncomputable def functionHopf {k : Type w} [CommRing k] {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] (Fun : Cᵒᵖ ⥤ CommAlgCat.{w} k)
    (h : Function.Bijective (algebraMap k (Fun.obj (op (𝟙_ C))))) (G : C) [GrpObj G] :
    {t : (Fun.obj (op (G ⊗ G)) →ₐ[k] Fun.obj (op G)) ×
        (Fun.obj (op G) →ₐ[k] Fun.obj (op (G ⊗ G))) × (k →ₐ[k] Fun.obj (op G)) ×
        (Fun.obj (op G) →ₐ[k] k) × (Fun.obj (op G) →ₐ[k] Fun.obj (op G)) //
      IsFunctionHopf Fun G t} :=
  ⟨((Fun.map (lift (𝟙 G) (𝟙 G)).op).hom, (Fun.map μ[G].op).hom, Algebra.ofId k _,
      ((AlgEquiv.ofBijective (Algebra.ofId k (Fun.obj (op (𝟙_ C)))) h).symm : _ →ₐ[k] k).comp
        (Fun.map η[G].op).hom,
      (Fun.map ι[G].op).hom),
    map_comul_coassoc Fun G, map_comul_counit_left Fun G, map_comul_counit_right Fun G,
    fun φ => (map_comul_antipode_left Fun G φ).trans (map_toUnit_eq_algebraMap h G _),
    fun φ => (map_comul_antipode_right Fun G φ).trans (map_toUnit_eq_algebraMap h G _),
    map_diagonal_externalProduct k Fun G, rfl⟩

end Hopf
