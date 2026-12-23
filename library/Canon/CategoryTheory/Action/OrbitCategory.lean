import Canon.CategoryTheory.Groupoid.Basic
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.InducedCategory
import Mathlib.CategoryTheory.Types.Basic

universe w v u

namespace CategoryTheory

/-- The *orbit category* `O(G)` of a group `G`: one object for each subgroup `H` of `G`,
standing for the coset `G`-set `G/H`, and as morphisms `G/H ⟶ G/K` all `G`-maps of `G`-sets.
It is implemented as the full subcategory of the category `Action (Type u) G` of `G`-sets
induced by `H ↦ G ⧸ H`. Distinct conjugate subgroups give distinct, isomorphic objects, as in
May's orbits `G/H`. `G` is a discrete group; every subgroup is allowed.

Left G-sets: G/H is the set of left cosets gH, as in May. Lurie EC3 Notation 3.2.7 (p. 61)
takes right G-sets H\G. The two categories are isomorphic by `FurtherChecks.dictionary` (the
identity on subgroups); on underlying sets gH ↦ Hg⁻¹ (`toActionDictionaryIso_hom_app_mk`).

See more: May, A concise course in algebraic topology, chapter "Covering spaces", §4,
Definition, unnumbered (p. 24).
Catalogue: ht-def-orbit-category-3. -/
def OrbitCategory (G : Type u) [Group G] : Type u :=
  InducedCategory (Action (Type u) G) (fun H : Subgroup G => Action.ofMulAction G (G ⧸ H))

namespace OrbitCategory

variable {G : Type u} [Group G]

/-- The orbit category is a category of left `G`-sets, with the `G`-maps as morphisms.

See more: May, A concise course in algebraic topology, chapter "Covering spaces", §4,
Definition, unnumbered (p. 24).
Catalogue: ht-def-orbit-category-3. -/
instance : Category.{u} (OrbitCategory G) :=
  inferInstanceAs <| Category <|
    InducedCategory (Action (Type u) G) (fun H : Subgroup G => Action.ofMulAction G (G ⧸ H))

/-- The object `G/H` of the orbit category, for a subgroup `H` of `G`.

See more: May, A concise course in algebraic topology, chapter "Covering spaces", §4,
Definition, unnumbered (p. 24).
Catalogue: ht-def-orbit-category-3. -/
def of (H : Subgroup G) : OrbitCategory G := H

/-- The subgroup `H` indexing an object `G/H` of the orbit category.

A device, the inverse of `of`; not in May's Definition (it is the object part of May's Lemma
O(G) ≅ 𝒢, p. 24, in chapter "Covering spaces", §4); not invariant under isomorphism.
Catalogue: ht-def-orbit-category-3. -/
def subgroup (X : OrbitCategory G) : Subgroup G := X

/-- The inclusion of the orbit category into left `G`-sets, sending the object `G/H` to the
`G`-set `G ⧸ H`; it is full and faithful. It is compared with Lurie's inclusion by
`FurtherChecks.toActionDictionaryIso`.

See more: May, A concise course in algebraic topology, chapter "Covering spaces", §4,
Definition, unnumbered (p. 24).
Catalogue: ht-def-orbit-category-3. -/
def toAction : OrbitCategory G ⥤ Action (Type u) G :=
  inducedFunctor (fun H : Subgroup G => Action.ofMulAction G (G ⧸ H))

end OrbitCategory

namespace Functor

variable {B : Type u} [Groupoid.{v} B]

/-- A functor `T : B ⥤ Type w` on a groupoid restricts, at each object `b`, to an action of the
vertex group `π(B, b) = (b ⟶ b)` on `T(b)`, by `g · x = T(g)(x)`. The library's product on
`π(B, b)` is `g * h = g ≫ h`, so a covariant functor gives a *right* action of `π(B, b)`; it
is recorded as a left action of the opposite group, `op g • x = T(g)(x)`.
For `B = SingleObj G`, where `g ≫ h = h * g`, this is a left action of `G` itself, and it is
May's action of `G` on `T(*)`. This is a `def`, not an instance, so that it never competes with
an action already carried by the type `T.obj b`.

See more: May, A concise course in algebraic topology, Ch. 2 §4, prose, unnumbered (p. 24).
Catalogue: ht-def-action-of-a-groupoid-on-sets-transitive-functor. -/
@[instance_reducible]
def vertexAction (T : B ⥤ Type w) (b : B) : MulAction (b ⟶ b)ᵐᵒᵖ (T.obj b) where
  smul g x := T.map g.unop x
  one_smul x := T.map_id_apply b x
  mul_smul g h x := T.map_comp_apply h.unop g.unop x

/-- An action of a groupoid `B` on sets is a functor `T : B ⥤ Type w`; it is *transitive* if,
for every object `b`, the action of `π(B, b)` on `T(b)` is transitive: any `x, y : T(b)` are
related by `T(g)(x) = y` for some `g : b ⟶ b`. Objects with `T(b)` empty impose no condition,
as for group actions. May's remark that on a connected `B` one object suffices is a statement.

See more: May, A concise course in algebraic topology, Ch. 2 §4, prose, unnumbered (p. 24).
Catalogue: ht-def-action-of-a-groupoid-on-sets-transitive-functor. -/
def IsTransitive (T : B ⥤ Type w) : Prop :=
  ∀ b : B, @MulAction.IsPretransitive (b ⟶ b)ᵐᵒᵖ (T.obj b) (T.vertexAction b).toSMul

/-- The vertex action of `op g` is `T.map g`.

See more: May, A concise course in algebraic topology, Ch. 2 §4, prose, unnumbered (p. 24).
Catalogue: ht-def-action-of-a-groupoid-on-sets-transitive-functor. -/
@[simp]
lemma vertexAction_smul (T : B ⥤ Type w) {b : B} (g : b ⟶ b) (x : T.obj b) :
    (T.vertexAction b).toSMul.smul (MulOpposite.op g) x = T.map g x :=
  rfl

end Functor

end CategoryTheory
