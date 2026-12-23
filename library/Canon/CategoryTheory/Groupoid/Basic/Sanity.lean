import Canon.CategoryTheory.Groupoid.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.FintypeCat
import Mathlib.CategoryTheory.Limits.IsConnected
import Canon.Aliases.CategoryC

universe v u

open CategoryTheory Limits

namespace CategoryTheory.Groupoid.Basic.Sanity

/-- A group `G` is a one-object groupoid, the inverse of the arrow `g` being `g⁻¹`. Catches a
realisation of a group as a one-object groupoid with the wrong inverse (e.g. `g` itself) or
with no groupoid structure on `SingleObj G`. Compare May, Concise, §5, pdf p. 23, and
egno-tensor-categories, §4.13, example (1), pdf p. 99.
Catalogue: ht-def-groupoid. -/
theorem singleObj_groupoid_inv (G : Type u) [Group G] (g : G) :
    Groupoid.inv (show SingleObj.star G ⟶ SingleObj.star G from g) = (g⁻¹ : G) :=
  rfl

/-- In the symmetric group on three letters, seen as a one-object groupoid, the chosen inverse of
the three-cycle `c = (0 1)(1 2)` is the group inverse `c⁻¹`, and it differs from both `c` and the
identity. Catches, at a group with an element of order three, an inverse taken to be the arrow
itself or the identity. Catalogue: ht-def-groupoid. -/
theorem singleObj_groupoid_inv_perm_three :
    Groupoid.inv (show SingleObj.star (Equiv.Perm (Fin 3)) ⟶ SingleObj.star _ from
        Equiv.swap 0 1 * Equiv.swap 1 2) =
      ((Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹ : Equiv.Perm (Fin 3)) ∧
    ((Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹ : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1 * Equiv.swap 1 2 ∧
    ((Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹ : Equiv.Perm (Fin 3)) ≠ 1 :=
  ⟨rfl, by decide, by decide⟩

/-- A `Groupoid` structure makes every morphism an isomorphism (May's property, Mathlib's
`IsGroupoid`). Catches a carrier whose chosen inverse is one-sided only. Catalogue:
ht-def-groupoid. -/
theorem isIso_of_groupoid (C : Type u) [Groupoid.{v} C] {X Y : C} (f : X ⟶ Y) : IsIso f :=
  (inferInstance : IsGroupoid C).all_isIso f

/-- The poset `Fin 2` (one non-identity arrow `0 ⟶ 1`) is not a groupoid. Catches a definition
that only asks for some isomorphisms (e.g. the identities). Catalogue: ht-def-groupoid. -/
theorem not_isGroupoid_fin_two : ¬ IsGroupoid (Fin 2) := by
  intro h
  let f : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
  have : IsIso f := h.all_isIso f
  exact absurd (leOfHom (CategoryTheory.inv f) : (1 : Fin 2) ≤ 0) (by decide)

/-- The empty category is connected (degenerate case fixed by the conventions). Catches the
realisation by `IsConnected`, which also demands an object. Catalogue: ht-def-connected-category. -/
theorem isPreconnected_discrete_pEmpty : IsPreconnected (Discrete PEmpty.{u + 1}) :=
  inferInstance

/-- The empty category is not non-empty-and-connected (Riehl's `π₀ C` a singleton fails). Catches
merging `IsConnected` with `IsPreconnected`. Catalogue: ht-def-connected-category. -/
theorem not_isConnected_discrete_pEmpty : ¬ IsConnected (Discrete PEmpty.{u + 1}) :=
  fun h => (h.is_nonempty.some.as).elim

/-- The poset `0 < 1` is non-empty and connected, though it has no arrow `1 ⟶ 0`. Catches, at a
category with two objects, a reading that asks for arrows both ways between any two objects (a
connected groupoid) or that fails on non-empty categories. Catalogue: ht-def-connected-category. -/
theorem isConnected_fin_two : IsConnected (Fin 2) ∧ IsEmpty ((1 : Fin 2) ⟶ 0) :=
  ⟨isConnected_of_isTerminal (Fin 2) isTerminalTop,
    ⟨fun f => absurd (leOfHom f) (by decide)⟩⟩

/-- A category with a terminal object is connected. Catches a definition asking for a
morphism between every pair of objects instead of a zigzag. Catalogue: ht-def-connected-category. -/
theorem isPreconnected_of_isTerminal {C : Type u} [Category.{v} C] {x : C} (h : IsTerminal x) :
    IsPreconnected C :=
  (isConnected_of_isTerminal C h).toIsPreconnected

/-- The discrete category on two objects is not connected. Catches a definition that
does not constrain the objects (e.g. ⸢non-empty⸣), or zigzags allowed to jump between objects.
Catalogue: ht-def-connected-category. -/
theorem not_isPreconnected_discrete_bool : ¬ IsPreconnected (Discrete Bool) := by
  intro _
  exact absurd
    (congrArg Discrete.as (any_functor_const_on_obj (𝟭 (Discrete Bool)) ⟨true⟩ ⟨false⟩))
    (by decide)

/-- The skeleton is skeletal: isomorphic objects of `Skeleton C` are equal. Catches a carrier with
all objects of `C` (no identification up to isomorphism). Catalogue:
ht-def-skeleton-of-a-category. -/
theorem skeletal_skeleton (C : Type u) [Category.{v} C] : Skeletal (Skeleton C) :=
  skeleton_skeletal C

/-- The inclusion `J : skC ⥤ C` is full and an equivalence. Catches a non-full subcategory (e.g.
only the isomorphisms kept) or a skeleton missing isomorphism classes. Catalogue:
ht-def-skeleton-of-a-category. -/
theorem fromSkeleton_full_isEquivalence (C : Type u) [Category.{v} C] :
    (fromSkeleton C).Full ∧ (fromSkeleton C).IsEquivalence :=
  ⟨inferInstance, inferInstance⟩

/-- In the skeleton of finite sets (whose isomorphisms are the bijections) two finite sets
have the same object iff they have the same cardinality, so there is one object per cardinality.
Catches a carrier that keeps every object, or identifies non-isomorphic ones. Catalogue:
ht-def-skeleton-of-a-category. -/
theorem toSkeleton_fintypeCat_eq_iff (X Y : Type) [Fintype X] [Fintype Y] :
    toSkeleton (FintypeCat.of X) = toSkeleton (FintypeCat.of Y) ↔
      Fintype.card X = Fintype.card Y := by
  rw [toSkeleton_eq_toSkeleton_iff, Fintype.card_eq]
  exact ⟨fun ⟨e⟩ => ⟨FintypeCat.equivEquivIso.symm e⟩, fun ⟨e⟩ => ⟨FintypeCat.equivEquivIso e⟩⟩

/-- A morphism `γ : f ⟶ g` of `x\C` satisfies May's law `γ ∘ f = g` (`f ≫ γ = g`). Catches a
realisation by the slice `C/x` or a law on the wrong side. Catalogue: ht-def-coslice-category. -/
theorem under_comp_right {C : Type u} [Category.{v} C] {x y z : C} {f : x ⟶ y} {g : x ⟶ z}
    (γ : Under.mk f ⟶ Under.mk g) : f ≫ γ.right = g := by
  simpa using Under.w γ

/-- The identity `𝟙 x` is initial in `x\C` (degenerate case). Catches the slice `C/x`, where
`𝟙 x` is terminal instead. Catalogue: ht-def-coslice-category. -/
theorem nonempty_isInitial_under_id {C : Type u} [Category.{v} C] (x : C) :
    Nonempty (IsInitial (Under.mk (𝟙 x))) :=
  ⟨Under.mkIdInitial⟩

/-- In a groupoid, `γ = f⁻¹ ≫ g` (May's `γ = g ∘ f⁻¹`). Catches a morphism law with the composite
on the wrong side. Catalogue: ht-def-coslice-category. -/
theorem under_hom_right_eq {C : Type u} [Groupoid.{v} C] {x y z : C} {f : x ⟶ y} {g : x ⟶ z}
    (γ : Under.mk f ⟶ Under.mk g) : γ.right = Groupoid.inv f ≫ g := by
  rw [← cancel_epi f]
  simpa using Under.w γ

/-- In a groupoid there is at most one morphism between two objects of `x\C`, so the objects
determine the category. Catches morphisms of `x\C` not constrained by the triangle law.
Catalogue: ht-def-coslice-category. -/
theorem subsingleton_under_hom {C : Type u} [Groupoid.{v} C] {x y z : C} (f : x ⟶ y)
    (g : x ⟶ z) : Subsingleton (Under.mk f ⟶ Under.mk g) :=
  ⟨fun a b => Under.UnderMorphism.ext (by rw [under_hom_right_eq a, under_hom_right_eq b])⟩

/-- `St(x)` is the type of morphisms with source `x`. Catches the costar `Σ y, (y ⟶ x)`.
Catalogue: ht-def-star-st-x-and-automorphism-group-c-x-of-a-groupoid. -/
theorem star_eq {C : Type u} [Groupoid.{v} C] (x : C) : Quiver.Star x = Σ y : C, (x ⟶ y) :=
  rfl

/-- In the codiscrete category on `Bool` (a groupoid with two objects and one arrow between any
two), the arrow `false ⟶ true` is an element of `St(false)` lying over `true`, and every object is
the target of an element of `St(false)`. Catches, at a groupoid with two objects, a star holding
only the loops at `false`. Catalogue:
ht-def-star-st-x-and-automorphism-group-c-x-of-a-groupoid. -/
theorem star_codiscrete_bool :
    IsGroupoid (Codiscrete Bool) ∧
      (Quiver.Star.mk (default : (⟨false⟩ : Codiscrete Bool) ⟶ ⟨true⟩)).1 = ⟨true⟩ ∧
      Function.Surjective (fun s : Quiver.Star (⟨false⟩ : Codiscrete Bool) => s.1) :=
  ⟨⟨fun _ => ⟨⟨default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩, rfl,
    fun y => ⟨Quiver.Star.mk (default : (⟨false⟩ : Codiscrete Bool) ⟶ y), rfl⟩⟩

/-- In a connected groupoid the target map `St(x) → Ob C` is surjective. Catches a star
with only the loops at `x`. Catalogue: ht-def-star-st-x-and-automorphism-group-c-x-of-a-groupoid. -/
theorem surjective_star_fst {C : Type u} [Groupoid.{v} C] [IsPreconnected C] (x : C) :
    Function.Surjective (fun s : Quiver.Star x => s.1) :=
  fun y => ⟨Quiver.Star.mk (nonempty_hom_of_preconnected_groupoid x y).some, rfl⟩

/-- Given `f : x ⟶ y`, the fibre of `St(x)` over `y` is in bijection with `π(C, x)` via
`a ↦ a ≫ f`. Catches a star recording the objects only (one element per fibre). Catalogue:
ht-def-star-st-x-and-automorphism-group-c-x-of-a-groupoid. -/
theorem bijective_star_fibre {C : Type u} [Groupoid.{v} C] {x y : C} (f : x ⟶ y) :
    Function.Bijective
      (fun a : x ⟶ x => (⟨Quiver.Star.mk (a ≫ f), rfl⟩ : {s : Quiver.Star x // s.1 = y})) := by
  refine ⟨fun a b h => ?_, ?_⟩
  · have := eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val h)).2
    exact (cancel_mono f).mp this
  · rintro ⟨⟨z, g⟩, rfl⟩
    exact ⟨g ≫ Groupoid.inv f, by simp⟩

/-- `π(C, x)` multiplies as `a * b = a ≫ b` and inverts by `Groupoid.inv`. Catches
`End.group` (`a * b = b ≫ a`), the opposite convention. Catalogue:
ht-def-star-st-x-and-automorphism-group-c-x-of-a-groupoid. -/
theorem vertexGroup_mul_inv {C : Type u} [Groupoid.{v} C] {x : C} (a b : x ⟶ x) :
    a * b = a ≫ b ∧ a⁻¹ = Groupoid.inv a :=
  ⟨rfl, rfl⟩

/-- In the symmetric group on three letters, seen as a one-object groupoid, the transpositions
`a = (0 1)` and `b = (1 2)` multiply in `π(C, ⋆)` as `a ≫ b` (`a * b = a ≫ b`), which is not
`b ≫ a`, May's composite `a ∘ b` (p. 31). Catches, at a non-abelian vertex group, the opposite
convention `End.group`. Catalogue: ht-def-star-st-x-and-automorphism-group-c-x-of-a-groupoid. -/
theorem vertexGroup_mul_perm_three :
    (show SingleObj.star (Equiv.Perm (Fin 3)) ⟶ SingleObj.star _ from Equiv.swap 0 1) *
        (show SingleObj.star (Equiv.Perm (Fin 3)) ⟶ SingleObj.star _ from Equiv.swap 1 2) =
      (show SingleObj.star (Equiv.Perm (Fin 3)) ⟶ SingleObj.star _ from Equiv.swap 0 1) ≫
        (show SingleObj.star (Equiv.Perm (Fin 3)) ⟶ SingleObj.star _ from Equiv.swap 1 2) ∧
    (show SingleObj.star (Equiv.Perm (Fin 3)) ⟶ SingleObj.star _ from Equiv.swap 0 1) *
        (show SingleObj.star (Equiv.Perm (Fin 3)) ⟶ SingleObj.star _ from Equiv.swap 1 2) ≠
      (show SingleObj.star (Equiv.Perm (Fin 3)) ⟶ SingleObj.star _ from Equiv.swap 1 2) ≫
        (show SingleObj.star (Equiv.Perm (Fin 3)) ⟶ SingleObj.star _ from Equiv.swap 0 1) := by
  refine ⟨rfl, ?_⟩
  change (Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1 * Equiv.swap 1 2
  decide

/-- The chosen skeleton `Skeleton C`, with the inclusion `fromSkeleton C`, is a skeleton of `C` in
the abstract sense `IsSkeletonOf`: it is skeletal and the inclusion is an equivalence. Catches a
carrier of `Skeleton C` that is not skeletal or whose inclusion is not an equivalence.
Catalogue: ht-def-skeleton-of-a-category. -/
theorem isSkeletonOf_skeleton (C : Type u) [Category.{v} C] :
    IsSkeletonOf C (Skeleton C) (fromSkeleton C) :=
  ⟨skeleton_skeletal C, inferInstance⟩

/-- Every object is isomorphic to the image of its class under the inclusion of the skeleton, by
the chosen isomorphism `fromSkeletonToSkeletonIso` (May's `α`, only up to isomorphism here).
Catches a skeleton missing isomorphism classes. Catalogue: ht-def-skeleton-of-a-category. -/
theorem nonempty_fromSkeletonToSkeletonIso (C : Type u) [Category.{v} C] (X : C) :
    Nonempty ((fromSkeleton C).obj (toSkeleton X) ≅ X) :=
  ⟨fromSkeletonToSkeletonIso X⟩

/-- May's skeleton of a connected groupoid: for `x : C`, the one-object groupoid on the vertex
group `π(C, x)` is a skeleton of `C` via the functor sending the object to `x` and an arrow to
itself. The opposite group must be written in: over `vertexGroup` (`a * b = a ≫ b`) the one-object
groupoid `SingleObj (x ⟶ x)` composes as `f ≫ g = g ≫ f` of `C`, and `(x ⟶ x)ᵐᵒᵖ` restores May's
order. Catches the opposite product `End.group` on the vertex group. Catalogue:
ht-def-skeleton-of-a-category. -/
theorem isSkeletonOf_singleObj_vertexGroup_op {C : Type u} [Groupoid.{v} C] [IsPreconnected C]
    (x : C) :
    ∃ F : SingleObj (x ⟶ x)ᵐᵒᵖ ⥤ C, ∃ h : F.obj (SingleObj.star _) = x,
      (∀ a : x ⟶ x, F.map (MulOpposite.op a) = eqToHom h ≫ a ≫ eqToHom h.symm) ∧
      IsSkeletonOf C (SingleObj (x ⟶ x)ᵐᵒᵖ) F := by
  let F : SingleObj (x ⟶ x)ᵐᵒᵖ ⥤ C :=
    { obj := fun _ => x
      map := fun f => MulOpposite.unop f
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  have hfull : F.Full := ⟨fun {_ _} g => ⟨MulOpposite.op g, rfl⟩⟩
  have hfaith : F.Faithful := ⟨fun {_ _} a b h => MulOpposite.unop_injective h⟩
  have hess : F.EssSurj := ⟨fun y =>
    ⟨SingleObj.star _, ⟨asIso (nonempty_hom_of_preconnected_groupoid x y).some⟩⟩⟩
  refine ⟨F, rfl, fun a => by simp [F], ⟨fun _ _ _ => rfl, ?_⟩⟩
  exact { }

/-- Both composition orders of the symmetric group on three letters as a one-object groupoid, at
the transpositions `a = (0 1)` and `b = (1 2)`: composition in `SingleObj G` is `a ≫ b = b * a` of
`G`, and the vertex group `π(SingleObj G, ⋆)` multiplies `a` by `b` as `b * a` of `G` too, which
is not `a * b` of `G`. Catches `SingleObj G` composing as `a * b`, and the vertex group
multiplying as `End.group`. Catalogue: ht-def-star-st-x-and-automorphism-group-c-x-of-a-groupoid. -/
theorem singleObj_comp_and_vertexGroup_mul_perm_three :
    (show SingleObj.star (Equiv.Perm (Fin 3)) ⟶ SingleObj.star _ from Equiv.swap 0 1) ≫
        (show SingleObj.star (Equiv.Perm (Fin 3)) ⟶ SingleObj.star _ from Equiv.swap 1 2) =
      (show SingleObj.star (Equiv.Perm (Fin 3)) ⟶ SingleObj.star _ from
        Equiv.swap 1 2 * Equiv.swap 0 1) ∧
    (show SingleObj.star (Equiv.Perm (Fin 3)) ⟶ SingleObj.star _ from Equiv.swap 0 1) *
        (show SingleObj.star (Equiv.Perm (Fin 3)) ⟶ SingleObj.star _ from Equiv.swap 1 2) =
      (show SingleObj.star (Equiv.Perm (Fin 3)) ⟶ SingleObj.star _ from
        Equiv.swap 1 2 * Equiv.swap 0 1) ∧
    (Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1 * Equiv.swap 1 2 :=
  ⟨rfl, rfl, by decide⟩

/-- The vertex group of the symmetric group `G` on three letters as a one-object groupoid is
`Gᵐᵒᵖ`: the arrow `g` goes to `op g` multiplicatively. Catches the vertex group multiplying as
`End.group`, where the identity to `G` is multiplicative and `op` is not. Catalogue:
ht-def-star-st-x-and-automorphism-group-c-x-of-a-groupoid. -/
theorem vertexGroup_singleObj_mulEquiv_op_perm_three :
    ∃ e : (SingleObj.star (Equiv.Perm (Fin 3)) ⟶ SingleObj.star (Equiv.Perm (Fin 3))) ≃*
        (Equiv.Perm (Fin 3))ᵐᵒᵖ,
      ∀ g : Equiv.Perm (Fin 3),
        e (show SingleObj.star (Equiv.Perm (Fin 3)) ⟶ SingleObj.star _ from g) =
          MulOpposite.op g :=
  ⟨{ toFun := fun g => MulOpposite.op (show Equiv.Perm (Fin 3) from g)
     invFun := fun g => show SingleObj.star (Equiv.Perm (Fin 3)) ⟶ SingleObj.star _ from g.unop
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl
     map_mul' := fun _ _ => rfl }, fun _ => rfl⟩

/-- Agreement with Mathlib: `CategoryTheory.IsPreconnected C` holds iff any two objects of `C`
are joined by a finite chain of objects in which each is linked to the next by a morphism in one
direction or the other, which is May's zigzag written out. The empty category satisfies both
sides. See more: May, Concise, §5, unnumbered (p. 23). Catalogue: ht-def-connected-category. -/
theorem isPreconnected_iff (C : Type u) [Category.{v} C] :
    IsPreconnected C ↔
      ∀ x y : C, Relation.ReflTransGen (fun a b : C => Nonempty (a ⟶ b) ∨ Nonempty (b ⟶ a)) x y :=
  ⟨fun _ x y => isPreconnected_zigzag x y, fun h => zigzag_isPreconnected h⟩

/-- Agreement with Mathlib: `CategoryTheory.Skeleton C`, with the inclusion `fromSkeleton C`, is
a skeleton of `C` in May's sense: the inclusion is full, faithful and injective on objects, and
every object of `C` is isomorphic to the image of exactly one object of `Skeleton C`.
See more: May, Concise, §5, unnumbered (p. 23). Catalogue: ht-def-skeleton-of-a-category. -/
theorem skeleton_agreement (C : Type u) [Category.{v} C] :
    (fromSkeleton C).Full ∧ (fromSkeleton C).Faithful ∧
      Function.Injective (fromSkeleton C).obj ∧
      ∀ X : C, ∃! s : Skeleton C, Nonempty ((fromSkeleton C).obj s ≅ X) := by
  refine ⟨inferInstance, inferInstance, fun s t h => ?_, fun X =>
    ExistsUnique.intro (toSkeleton X) ⟨fromSkeletonToSkeletonIso X⟩ (fun s he => ?_)⟩
  · exact (toSkeleton_fromSkeleton_obj s).symm.trans
      ((congrArg toSkeleton h).trans (toSkeleton_fromSkeleton_obj t))
  · obtain ⟨e⟩ := he
    exact (toSkeleton_eq_iff.mpr ⟨e.symm⟩).symm

/-- Agreement with Mathlib: `CategoryTheory.Under x` is May's `x\C`. Its objects are the maps
`f : x ⟶ y`, its morphisms from `f` to `g` are the maps `γ` of `C` with `f ≫ γ = g` (May's
`γ ∘ f = g`), and identities and composition are those of `C`. See more: May, Concise,
Definition (i), §3, unnumbered (p. 30). Catalogue: ht-def-coslice-category. -/
theorem under_agreement {C : Type u} [Category.{v} C] (x : C) :
    Function.Bijective (fun f : Under x => (⟨f.right, f.hom⟩ : Σ y : C, x ⟶ y)) ∧
      (∀ f g : Under x, Function.Bijective (fun k : f ⟶ g =>
        (⟨k.right, Under.w k⟩ : {γ : f.right ⟶ g.right // f.hom ≫ γ = g.hom}))) ∧
      (∀ f : Under x, (𝟙 f : f ⟶ f).right = 𝟙 f.right) ∧
      ∀ (f g h : Under x) (a : f ⟶ g) (b : g ⟶ h), (a ≫ b).right = a.right ≫ b.right :=
  ⟨(Equiv.mk (fun f : Under x => (⟨f.right, f.hom⟩ : Σ y : C, x ⟶ y)) (fun p => Under.mk p.2)
      (fun _ => rfl) (fun _ => rfl)).bijective,
    fun f g => (Equiv.mk (fun k : f ⟶ g =>
        (⟨k.right, Under.w k⟩ : {γ : f.right ⟶ g.right // f.hom ≫ γ = g.hom}))
      (fun p => Under.homMk p.1 p.2) (fun _ => Under.UnderMorphism.ext rfl)
      (fun _ => rfl)).bijective,
    fun _ => rfl, fun _ _ _ _ _ => rfl⟩

/-- Agreement with Mathlib: for a groupoid `C`, `Quiver.Star x` is May's `St(x)`. It is the type
of morphisms with source `x`, `Quiver.Star.mk f` being the pair of the target and `f`, and it is
in bijection with the objects of `x\C` by sending an object to its structure map. See more: May,
Concise, Definition (ii), §3, unnumbered (p. 31). Catalogue:
ht-def-star-st-x-and-automorphism-group-c-x-of-a-groupoid. -/
theorem star_agreement {C : Type u} [Groupoid.{v} C] (x : C) :
    Quiver.Star x = (Σ y : C, (x ⟶ y)) ∧
      (∀ (y : C) (f : x ⟶ y), Quiver.Star.mk f = (⟨y, f⟩ : Σ y : C, (x ⟶ y))) ∧
      Function.Bijective (fun f : Under x => (⟨f.right, f.hom⟩ : Quiver.Star x)) :=
  ⟨rfl, fun _ _ => rfl,
    (Equiv.mk (fun f : Under x => (⟨f.right, f.hom⟩ : Quiver.Star x)) (fun s => Under.mk s.2)
      (fun _ => rfl) (fun _ => rfl)).bijective⟩

end CategoryTheory.Groupoid.Basic.Sanity

namespace AliasAgreement.CategoryC
open CategoryTheory MonoidalCategory
universe v₁ v₂ u₁ u₂

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: ht-def-groupoid. -/
theorem exists_groupoid_iff (C : Type u₁) [inst : Category.{v₁} C] :
    (∃ G : Groupoid.{v₁} C, G.toCategory = inst) ↔ ∀ {X Y : C} (f : X ⟶ Y), IsIso f := by
  first
  | exact Aliases.CategoryC.exists_groupoid_iff
      (C := C)
  | exact Aliases.CategoryC.exists_groupoid_iff
      (C := C) ..
  | (apply Aliases.CategoryC.exists_groupoid_iff <;> assumption)

end AliasAgreement.CategoryC
