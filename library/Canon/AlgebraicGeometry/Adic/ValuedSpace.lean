import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Geometry.RingedSpace.LocallyRingedSpace
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Topology.Algebra.IsUniformGroup.Defs
import Mathlib.Topology.Algebra.Ring.Basic

/-!
# The category `(V)` of valued locally ringed spaces over a nonarchimedean field

Adic spaces over a complete nonarchimedean field `k` are objects of an ambient category `(V)`:
locally ringed spaces whose rings of sections are complete topological `k`-algebras and whose
stalks carry continuous valuations. This file defines that category.

## Main definitions

* `AlgebraicGeometry.ValuedSpaceOver k`: the objects of `(V)` over `k`.
* `AlgebraicGeometry.ValuedSpaceOver.category`: the category `(V)` over `k`, whose morphisms are
  the morphisms of locally ringed spaces satisfying `AlgebraicGeometry.ValuedSpaceOver.IsHom`.
-/

universe u v

open CategoryTheory TopologicalSpace Opposite Topology

namespace AlgebraicGeometry

/-- An object of the category `(V)` over a complete nonarchimedean field `k`: a triple
`(X, 𝒪_X, (|·(x)|)_{x ∈ X})` of a locally ringed space `(X, 𝒪_X)` whose structure sheaf is a sheaf
of complete topological `k`-algebras and, for every point `x`, a continuous valuation
`f ↦ |f(x)|` of the stalk `𝒪_{X,x}`, with values in `Γ₀ x`, a totally ordered commutative group
with a zero added.

See more: scholze-perfectoid-spaces p.10
Convention: a sheaf of complete topological `k`-algebras has complete Hausdorff rings of sections, continuous `k`-linear restrictions and, over a union, the coarsest topology making them continuous; a valuation is continuous when every `{f ∈ 𝒪_X(U) | |f(x)| < γ}`, `γ ∈ Γ_x`, is open. -/
structure ValuedSpaceOver (k : Type u) [NontriviallyNormedField k] [IsUltrametricDist k]
    [CompleteSpace k] extends LocallyRingedSpace.{u} where
  /-- The topology of the ring of sections over an open set. -/
  [topology : ∀ U : Opens carrier, TopologicalSpace ↑(presheaf.obj (op U))]
  [isTopologicalRing : ∀ U : Opens carrier, IsTopologicalRing ↑(presheaf.obj (op U))]
  /-- The `k`-algebra structure of the ring of sections over an open set. -/
  [algebra : ∀ U : Opens carrier, Algebra k ↑(presheaf.obj (op U))]
  [continuousSMul : ∀ U : Opens carrier, ContinuousSMul k ↑(presheaf.obj (op U))]
  [t2Space : ∀ U : Opens carrier, T2Space ↑(presheaf.obj (op U))]
  completeSpace (U : Opens carrier) :
    @CompleteSpace (presheaf.obj (op U)) (IsTopologicalAddGroup.rightUniformSpace _)
  continuous_map {U V : Opens carrier} (i : U ⟶ V) : Continuous (presheaf.map i.op).hom
  map_algebraMap {U V : Opens carrier} (i : U ⟶ V) (c : k) :
    presheaf.map i.op (algebraMap k (presheaf.obj (op V)) c) =
      algebraMap k (presheaf.obj (op U)) c
  topology_iSup {ι : Type u} (V : ι → Opens carrier) :
    topology (⨆ i, V i) =
      ⨅ i, (topology (V i)).induced (presheaf.map (homOfLE (le_iSup V i)).op).hom
  /-- The totally ordered group of values at a point, with a zero added. -/
  Γ₀ : carrier → Type v
  [linearOrderedCommGroupWithZero : ∀ x, LinearOrderedCommGroupWithZero (Γ₀ x)]
  /-- The valuation `f ↦ |f(x)|` of the stalk at a point `x`. -/
  valuation (x : carrier) : Valuation (presheaf.stalk x) (Γ₀ x)
  isOpen_valuation_lt (x : carrier) (U : Opens carrier) (hx : x ∈ U) (γ : (Γ₀ x)ˣ) :
    IsOpen {f : presheaf.obj (op U) | valuation x (presheaf.germ U x hx f) < γ}

namespace ValuedSpaceOver

variable {k : Type u} [NontriviallyNormedField k] [IsUltrametricDist k] [CompleteSpace k]
  {X Y Z : ValuedSpaceOver.{u, v} k}

instance instTopologicalSpace (U : Opens X.carrier) : TopologicalSpace (X.presheaf.obj (op U)) :=
  X.topology U

instance instIsTopologicalRing (U : Opens X.carrier) :
    IsTopologicalRing (X.presheaf.obj (op U)) :=
  X.isTopologicalRing U

instance instAlgebra (U : Opens X.carrier) : Algebra k (X.presheaf.obj (op U)) :=
  X.algebra U

instance instContinuousSMul (U : Opens X.carrier) : ContinuousSMul k (X.presheaf.obj (op U)) :=
  X.continuousSMul U

instance instT2Space (U : Opens X.carrier) : T2Space (X.presheaf.obj (op U)) :=
  X.t2Space U

instance instLinearOrderedCommGroupWithZero (x : X.carrier) :
    LinearOrderedCommGroupWithZero (X.Γ₀ x) :=
  X.linearOrderedCommGroupWithZero x

/-- The conditions on a morphism `f : (X, 𝒪_X) → (Y, 𝒪_Y)` of locally ringed spaces to be a
morphism of `(V)`: for every open `V ⊆ Y` the map `𝒪_Y(V) → 𝒪_X(f⁻¹ V)` is continuous and
commutes with the maps from `k`, and for every point `x` of `X` the valuation
`g ↦ |f^♯_x(g)(x)|` of the stalk `𝒪_{Y,f(x)}`, the valuation at `x` composed with the map of
stalks, is equivalent to the valuation `g ↦ |g(f(x))|` at `f(x)`. -/
def IsHom (f : X.toLocallyRingedSpace ⟶ Y.toLocallyRingedSpace) : Prop :=
  (∀ V : Opens Y.carrier,
      Continuous[Y.topology V, X.topology ((Opens.map f.base).obj V)] (f.c.app (op V)).hom) ∧
    (∀ (V : Opens Y.carrier) (c : k),
      f.c.app (op V) (algebraMap k (Y.presheaf.obj (op V)) c) =
        algebraMap k (X.presheaf.obj (op ((Opens.map f.base).obj V))) c) ∧
    ∀ x : X.carrier,
      ((X.valuation x).comap (f.stalkMap x).hom).IsEquiv (Y.valuation (f.base x))

theorem IsHom.id (X : ValuedSpaceOver.{u, v} k) : IsHom (𝟙 X.toLocallyRingedSpace) := by
  refine ⟨fun _ => continuous_id, fun _ _ => rfl, fun x r s => ?_⟩
  rw [Valuation.comap_apply, Valuation.comap_apply, LocallyRingedSpace.stalkMap_id]
  exact Iff.rfl

theorem IsHom.comp {f : X.toLocallyRingedSpace ⟶ Y.toLocallyRingedSpace}
    {g : Y.toLocallyRingedSpace ⟶ Z.toLocallyRingedSpace} (hf : IsHom f) (hg : IsHom g) :
    IsHom (f ≫ g) := by
  refine ⟨fun V => (hf.1 ((Opens.map g.base).obj V)).comp (hg.1 V), fun V c => ?_,
    fun x r s => ?_⟩
  · rw [LocallyRingedSpace.comp_c_app]
    exact (congrArg (f.c.app (op ((Opens.map g.base).obj V))) (hg.2.1 V c)).trans
      (hf.2.1 _ c)
  · rw [Valuation.comap_apply, Valuation.comap_apply, LocallyRingedSpace.stalkMap_comp]
    exact (hf.2.2 x (g.stalkMap (f.base x) r) (g.stalkMap (f.base x) s)).trans
      (hg.2.2 (f.base x) r s)

/-- The category `(V)` of valued locally ringed spaces over a complete nonarchimedean field `k`.
An object is a locally ringed space `(X, 𝒪_X)` whose structure sheaf is a sheaf of complete
topological `k`-algebras, with, for every point `x`, a continuous valuation `f ↦ |f(x)|` of the
stalk `𝒪_{X,x}` with values in `Γ_x ∪ {0}` for a totally ordered commutative group `Γ_x`
(`ValuedSpaceOver`). A morphism is a morphism `(φ, φ^♯)` of locally ringed spaces such that every
map `𝒪_Y(V) → 𝒪_X(φ⁻¹ V)` is a continuous homomorphism of `k`-algebras and, for every point
`x`, the valuation `g ↦ |φ^♯_x(g)(x)|` of `𝒪_{Y,φ(x)}` is equivalent to `g ↦ |g(φ(x))|`
(`ValuedSpaceOver.IsHom`). Composition and identities are those of locally ringed spaces.

See more: scholze-perfectoid-spaces p.10
See more: scholze-perfectoid-spaces p.10
Convention: a sheaf of complete topological `k`-algebras has complete Hausdorff rings of sections, continuous `k`-linear restrictions and, over a union, the coarsest topology making them continuous; a valuation is continuous when every `{f ∈ 𝒪_X(U) | |f(x)| < γ}`, `γ ∈ Γ_x`, is open. -/
instance category : Category (ValuedSpaceOver.{u, v} k) where
  Hom X Y := {f : X.toLocallyRingedSpace ⟶ Y.toLocallyRingedSpace // IsHom f}
  id X := ⟨𝟙 X.toLocallyRingedSpace, IsHom.id X⟩
  comp f g := ⟨f.1 ≫ g.1, f.2.comp g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

end ValuedSpaceOver

end AlgebraicGeometry
