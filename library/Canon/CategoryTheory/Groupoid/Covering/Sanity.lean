import Canon.CategoryTheory.Groupoid.Covering
import Mathlib.CategoryTheory.Action
import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.GroupAction.Quotient

universe v u

namespace CategoryTheory.Groupoid.Covering.Sanity

/-- `SingleObj G` is connected (it has exactly one object). -/
lemma isConnected_singleObj (G : Type*) [Group G] : IsConnected (SingleObj G) :=
  @isConnected_of_nonempty_and_subsingleton _ _ (inferInstanceAs (Nonempty Unit))
    (inferInstanceAs (Subsingleton Unit))

/-- The identity functor of a connected groupoid is a covering (`E(G/G) = B`). Catches a star
condition stated with the wrong direction or on costars only, and connectedness asked of something
other than `E` and `B`. Catalogue: ht-def-covering-of-groupoids. -/
theorem isCovering_id (B : Type u) [Groupoid.{v} B] [IsConnected B] : (𝟭 B).IsCovering where
  isConnected_source := inferInstance
  isConnected_target := inferInstance
  surjective_obj b := ⟨b, rfl⟩
  bijective_star _ := Function.bijective_id

/-- The projection of the action groupoid of a transitive action of `G` on a nonempty `X` onto
`SingleObj G` is a covering (May's covering with fibre `X`). Catches a definition that asks for
stars to be singletons or for `p` to be faithful on objects. Catalogue:
ht-def-covering-of-groupoids. -/
theorem isCovering_actionCategory_π (G X : Type u) [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] [Nonempty X] : (ActionCategory.π G X).IsCovering where
  isConnected_source := inferInstanceAs (IsConnected (ActionCategory G X))
  isConnected_target := isConnected_singleObj G
  surjective_obj _ := ⟨(Classical.arbitrary X : ActionCategory G X), rfl⟩
  bijective_star x := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨⟩, y⟩, g, hg⟩ ⟨⟨⟨⟩, y'⟩, g', hg'⟩ h
      obtain rfl : g = g' := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      obtain rfl : y = y' := hg.symm.trans hg'
      rfl
    · rintro ⟨⟨⟩, g⟩
      exact ⟨⟨⟨(), (show G from g) • (show X from x.2)⟩, g, rfl⟩, rfl⟩

/-- A covering needs a nonempty (connected) total space: no functor out of the empty groupoid is a
covering. Catches dropping May's standing connectedness assumption from the definition.
Catalogue: ht-def-covering-of-groupoids. -/
theorem not_isCovering_of_isEmpty {B : Type u} [Groupoid.{v} B]
    (p : Discrete PEmpty.{u + 1} ⥤ B) : ¬ Functor.IsCovering (E := Discrete PEmpty) p :=
  fun hp => (hp.isConnected_source.is_nonempty.some.as).elim

/-- The collapse `SingleObj G ⥤ SingleObj Unit` of a nontrivial group is not a covering: two
loops have the same image. Catches a star condition weakened to surjectivity (fullness on stars).
Catalogue: ht-def-covering-of-groupoids. -/
theorem not_isCovering_collapse (G : Type u) [Group G] [Nontrivial G] :
    ¬ (SingleObj.mapHom G Unit 1).IsCovering := by
  intro hp
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have h := (hp.bijective_star (SingleObj.star G)).1
    (a₁ := Quiver.Star.mk (show SingleObj.star G ⟶ SingleObj.star G from g))
    (a₂ := Quiver.Star.mk (show SingleObj.star G ⟶ SingleObj.star G from 1)) rfl
  exact hg (eq_of_heq (Sigma.mk.inj_iff.mp h).2)

/-- The monodromy functor transports `e` along `p g` to the target of `g`. Catches a transport
landing at the source of the lift, or along `f⁻¹` instead of `f`. Catalogue:
ht-con-monodromy-action-2. -/
theorem monodromy_map_map {E B : Type*} [Groupoid E] [Groupoid B] {p : E ⥤ B}
    (hp : p.IsCovering) {e e' : E} (g : e ⟶ e') :
    (hp.monodromy.map (p.map g) ⟨e, rfl⟩).1 = e' := by
  have H : (Equiv.ofBijective _ (hp.bijective_star e)).symm
      (Quiver.Star.mk (eqToHom (rfl : p.obj e = p.obj e) ≫ p.map g)) = Quiver.Star.mk g := by
    rw [Equiv.symm_apply_eq, Equiv.ofBijective_apply, Prefunctor.star_apply]
    exact congrArg Quiver.Star.mk (Category.id_comp (p.map g))
  exact congrArg Sigma.fst H

/-- For the action groupoid, the monodromy of `g ∈ G` on the fibre `X` is `x ↦ g • x`. Catches
the inverse action `x ↦ g⁻¹ • x`. Catalogue: ht-con-monodromy-action-2. -/
theorem monodromy_actionCategory {G X : Type u} [Group G] [MulAction G X]
    (hp : (ActionCategory.π G X).IsCovering) (g : G) (x : ActionCategory G X) :
    (hp.monodromy.map (show SingleObj.star G ⟶ SingleObj.star G from g) ⟨x, rfl⟩).1 =
      ((g • x.back : X) : ActionCategory G X) :=
  monodromy_map_map hp (show x ⟶ ((g • x.back : X) : ActionCategory G X) from ⟨g, rfl⟩)

/-- Test (May; `ℝ → S¹` with `π₁ = ℤ`): for `ℤ` acting on itself by translation, the loop of
winding number `1` carries the point `0` of the fibre to `1`. Catches the sign of the monodromy.
Catalogue: ht-con-monodromy-action-2. -/
theorem monodromy_int_one :
    ((isCovering_actionCategory_π (Multiplicative ℤ) (Multiplicative ℤ)).monodromy.map
      (show SingleObj.star _ ⟶ SingleObj.star _ from Multiplicative.ofAdd (1 : ℤ))
      ⟨((Multiplicative.ofAdd (0 : ℤ) : Multiplicative ℤ) : ActionCategory _ _), rfl⟩).1 =
      ((Multiplicative.ofAdd (1 : ℤ) : Multiplicative ℤ) : ActionCategory _ _) := by
  refine (monodromy_actionCategory _ _ _).trans ?_
  show ((Multiplicative.ofAdd (1 : ℤ) * Multiplicative.ofAdd (0 : ℤ) : Multiplicative ℤ) :
    ActionCategory (Multiplicative ℤ) (Multiplicative ℤ)) = _
  rw [ofAdd_zero, mul_one]

/-- The monodromy functor sends `b` to the fibre `{e // p e = b}`. Catches a fibre taken over the
wrong functor or as a set of stars. Catalogue: ht-con-monodromy-action-2. -/
theorem monodromy_obj {E B : Type*} [Groupoid E] [Groupoid B] {p : E ⥤ B}
    (hp : p.IsCovering) (b : B) : hp.monodromy.obj b = {e : E // p.obj e = b} :=
  rfl

/-- The identity covering of a connected `B`, as an object of `Cov(B)`. -/
def idCovering (B : Type u) [Groupoid.{u} B] [IsConnected B] : Covering B :=
  ⟨Over.mk (𝟙 (Grpd.of B)), isCovering_id B⟩

/-- A morphism `X ⟶ Y` of `Cov(B)` is a functor `g` with `g ⋙ p_Y = p_X` on the nose. Catches
morphisms that are arbitrary functors, or commute only up to isomorphism. Catalogue:
ht-def-morphism-of-covering-spaces-groupoids-over-a-fixed-base. -/
theorem hom_comp_eq {B : Type u} [Groupoid.{u} B] {X Y : Covering B} (f : X ⟶ Y) :
    (f.hom.left : X.obj.left ⥤ Y.obj.left) ⋙ (Y.obj.hom : Y.obj.left ⥤ B) = X.obj.hom :=
  Over.w f.hom

/-- The identity covering is terminal in `Cov(B)`: there is exactly one morphism into it, namely
`p` itself. Catches morphisms not required to commute with the projections. Catalogue:
ht-def-morphism-of-covering-spaces-groupoids-over-a-fixed-base. -/
theorem nonempty_unique_hom_idCovering {B : Type u} [Groupoid.{u} B] [IsConnected B]
    (X : Covering B) : Nonempty (Unique (X ⟶ idCovering B)) :=
  ⟨{ default := ObjectProperty.homMk (Over.homMk X.obj.hom (Category.comp_id _))
     uniq := fun f => by
       have h := Over.w f.hom
       erw [Category.comp_id] at h
       exact InducedCategory.hom_ext (Over.OverMorphism.ext h) }⟩

/-- For a nontrivial group `G`, the identity covering of `SingleObj G` has no map of coverings to
the regular covering `ActionCategory.π G G`: such a map would be a section, sending each loop `g`
to a loop over `g` at one point, so `g • x = x` and `g = 1`. Catches morphisms not required to make
the triangle commute (any functor `SingleObj G ⥤ ActionCategory G G` constant at a point exists).
Catalogue: ht-def-morphism-of-covering-spaces-groupoids-over-a-fixed-base. -/
theorem isEmpty_hom_idCovering_actionCategory (G : Type) [Group G] [Nontrivial G] :
    IsEmpty (idCovering (SingleObj G) ⟶
      ⟨Over.mk (X := Grpd.of (SingleObj G)) (Y := Grpd.of (ActionCategory G G))
        (ActionCategory.π G G), isCovering_actionCategory_π G G⟩) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have h := Over.w f.hom
  set s : SingleObj G ⥤ ActionCategory G G := f.hom.left
  let g' : SingleObj.star G ⟶ SingleObj.star G := g
  have hg' : (ActionCategory.π G G).map (s.map g') = g :=
    (Functor.congr_hom h g').trans
      ((congrArg _ (Category.comp_id _)).trans (Category.id_comp _))
  have hmem : g • (s.obj (SingleObj.star G)).back = (s.obj (SingleObj.star G)).back := by
    rw [← hg']
    exact (s.map g').2
  exact hg (mul_eq_right.mp hmem)

/-- The product of `Aut(E)` is composition as functions: `(g * g').hom = g'.hom ≫ g.hom`. Catches
the diagrammatic-order product. Catalogue: ht-def-deck-transformation-group-2. -/
theorem deckGroup_mul_hom {B : Type u} [Groupoid.{u} B] (X : Covering B)
    (g g' : Covering.DeckGroup X) : (g * g').hom = g'.hom ≫ g.hom :=
  rfl

/-- The deck group of the identity covering is trivial. Catches a carrier of all automorphisms of
the groupoid `E`, not only those over `B`. Catalogue: ht-def-deck-transformation-group-2. -/
theorem deckGroup_idCovering_eq_one {B : Type u} [Groupoid.{u} B] [IsConnected B]
    (g : Covering.DeckGroup (idCovering B)) : g = 1 := by
  have h := Over.w g.hom.hom
  erw [Category.comp_id] at h
  exact Iso.ext (InducedCategory.hom_ext (Over.OverMorphism.ext h))

/-- The regular covering `ActionCategory.π G G` of `SingleObj G`, as an object of
`Cov(SingleObj G)`. -/
def actionCovering (G : Type) [Group G] : Covering (SingleObj G) :=
  ⟨Over.mk (X := Grpd.of (SingleObj G)) (Y := Grpd.of (ActionCategory G G))
    (ActionCategory.π G G), isCovering_actionCategory_π G G⟩

/-- Right translation `x ↦ x * h` of the action groupoid of `G` on itself; it commutes with the
left action, so it is a functor over `SingleObj G`. -/
def rightMul {G : Type} [Group G] (h : G) : ActionCategory G G ⥤ ActionCategory G G where
  obj x := ((x.back * h : G) : ActionCategory G G)
  map {x y} f := ⟨f.1, by
    show f.1 • (x.back * h) = y.back * h
    rw [smul_eq_mul, ← mul_assoc]
    exact congrArg (· * h) f.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Right translation lies over `SingleObj G` on the nose. -/
lemma rightMul_comp_π {G : Type} [Group G] (h : G) :
    rightMul h ⋙ ActionCategory.π G G = ActionCategory.π G G :=
  Functor.ext (fun _ => rfl) (fun _ _ _ => by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)

/-- Right translations compose. -/
lemma rightMul_rightMul {G : Type} [Group G] (h h' : G) :
    rightMul h ⋙ rightMul h' = rightMul (h * h') := by
  refine Functor.ext (fun x => ?_) (fun x y f => ?_)
  · show (((x.back * h) * h' : G) : ActionCategory G G) =
      ((x.back * (h * h') : G) : ActionCategory G G)
    rw [mul_assoc]
  · have hv : ∀ {x y : ActionCategory G G} (e : x = y), (eqToHom e).val = 1 := by
      rintro x _ rfl; rfl
    apply Subtype.ext
    rw [ActionCategory.comp_val, ActionCategory.comp_val, hv, hv, one_mul, mul_one]
    rfl

/-- Right translation by `1` is the identity. -/
lemma rightMul_one {G : Type} [Group G] : rightMul (1 : G) = 𝟭 _ := by
  refine Functor.ext (fun x => ?_) (fun x y f => ?_)
  · show ((x.back * 1 : G) : ActionCategory G G) = x
    rw [mul_one, ActionCategory.back_coe]
  · have hv : ∀ {x y : ActionCategory G G} (e : x = y), (eqToHom e).val = 1 := by
      rintro x _ rfl; rfl
    apply Subtype.ext
    rw [ActionCategory.comp_val, ActionCategory.comp_val, hv, hv, one_mul, mul_one]
    rfl

/-- Right translation by `h` as a deck transformation of `ActionCategory.π G G`. -/
def rightMulDeck {G : Type} [Group G] (h : G) : Covering.DeckGroup (actionCovering G) where
  hom := ObjectProperty.homMk (Over.homMk (by exact rightMul h) (rightMul_comp_π h))
  inv := ObjectProperty.homMk (Over.homMk (by exact rightMul h⁻¹) (rightMul_comp_π h⁻¹))
  hom_inv_id := InducedCategory.hom_ext (Over.OverMorphism.ext
    (by exact (rightMul_rightMul h h⁻¹).trans (by rw [mul_inv_cancel, rightMul_one]; rfl)))
  inv_hom_id := InducedCategory.hom_ext (Over.OverMorphism.ext
    (by exact (rightMul_rightMul h⁻¹ h).trans (by rw [inv_mul_cancel, rightMul_one]; rfl)))

/-- For a nontrivial group `G`, the deck group of the regular covering `ActionCategory.π G G` of
`SingleObj G` is nontrivial: right translation by `h ≠ 1` is a deck transformation moving the
point `1` to `h`. Catches a carrier that is always trivial (e.g. functors equal to `𝟭` over `B`,
or automorphisms required to fix a point). Catalogue: ht-def-deck-transformation-group-2. -/
theorem nontrivial_deckGroup_actionCovering (G : Type) [Group G] [Nontrivial G] :
    Nontrivial (Covering.DeckGroup (actionCovering G)) := by
  obtain ⟨h, hh⟩ := exists_ne (1 : G)
  refine ⟨⟨rightMulDeck h, 1, fun e => hh ?_⟩⟩
  have := congrArg (fun g : Covering.DeckGroup (actionCovering G) =>
    ActionCategory.back (g.hom.hom.left.obj
      (show (actionCovering G).obj.left from ((1 : G) : ActionCategory G G)))) e
  exact (one_mul h).symm.trans this

/-- For the action groupoid, `p(π(E, x)) ≤ G` is the stabilizer of `x`. Catches the kernel of the
vertex-group map in place of its image. Catalogue: ht-def-regular-covering. -/
theorem mem_isotropySubgroup_actionCategory {G X : Type u} [Group G] [MulAction G X]
    (x : ActionCategory G X) (g : G) :
    (show SingleObj.star G ⟶ SingleObj.star G from g) ∈ (ActionCategory.π G X).isotropySubgroup x ↔
      g • x.back = x.back := by
  constructor
  · rintro ⟨f, rfl⟩
    exact f.2
  · intro h
    exact ⟨⟨g, h⟩, rfl⟩

/-- `p(π(E, e))` of the identity is the whole vertex group, so the identity covering of a
connected groupoid is regular (`E(G/G)`, `G ⊴ G`). Catches an isotropy subgroup computed as a
kernel. Catalogue: ht-def-regular-covering. -/
theorem isRegularCovering_id (B : Type u) [Groupoid.{v} B] [IsConnected B] :
    (𝟭 B).IsRegularCovering where
  toIsCovering := isCovering_id B
  normal := by
    obtain ⟨b⟩ := ‹IsConnected B›.is_nonempty
    have h : (𝟭 B).isotropySubgroup b = ⊤ := MonoidHom.range_eq_top.mpr fun g => ⟨g, rfl⟩
    exact ⟨b, h ▸ Subgroup.normal_top⟩

/-- `S₃` acting on `Fin 3 ≅ S₃/⟨(0 1)⟩` gives a covering that is not regular: the isotropy subgroup
at every point is the stabilizer of a point, which is not normal. Catches a normality field that
excludes nothing. Catalogue: ht-def-regular-covering. -/
theorem not_isRegularCovering_perm_fin_three :
    ¬ (ActionCategory.π (Equiv.Perm (Fin 3)) (Fin 3)).IsRegularCovering := by
  rintro ⟨-, e, he⟩
  have key : ∀ i : Fin 3, ∃ n g : Equiv.Perm (Fin 3), n i = i ∧ (g⁻¹ * n * g) i ≠ i := by
    intro i
    fin_cases i
    exacts [⟨Equiv.swap 1 2, Equiv.swap 0 1, by decide⟩,
      ⟨Equiv.swap 0 2, Equiv.swap 1 0, by decide⟩, ⟨Equiv.swap 0 1, Equiv.swap 2 0, by decide⟩]
  obtain ⟨n, g, hn, hg⟩ := key e.back
  have hn' := (mem_isotropySubgroup_actionCategory e n).mpr hn
  exact hg ((mem_isotropySubgroup_actionCategory e _).mp
    (he.conj_mem _ hn' (show SingleObj.star _ ⟶ SingleObj.star _ from g)))

/-- A universal covering is regular (`{1}` is normal). Catches incompatible isotropy subgroups in
the two definitions. Catalogue: ht-def-universal-covering. -/
theorem IsUniversalCovering.isRegularCovering {E B : Type*} [Groupoid E] [Groupoid B]
    {p : E ⥤ B} (hp : p.IsUniversalCovering) : p.IsRegularCovering where
  toIsCovering := hp.toIsCovering
  normal := hp.eq_bot.imp fun e (he : p.isotropySubgroup e = ⊥) => by
    rw [he]
    exact Subgroup.normal_bot

/-- The identity of the one-object, one-morphism groupoid is a universal covering. Catches a
triviality condition on `p(π(E, e))` stated wrongly (e.g. `= ⊤`). Catalogue:
ht-def-universal-covering. -/
theorem isUniversalCovering_id_punit :
    Functor.IsUniversalCovering (E := Discrete PUnit.{u + 1}) (𝟭 _) where
  toIsCovering := isCovering_id _
  eq_bot := ⟨⟨⟨⟩⟩, Subgroup.eq_bot_of_subsingleton _⟩

/-- The identity of `SingleObj G` for a nontrivial group is not universal (`π(B, b) ≠ 1`).
Catches a definition testing only the covering condition. Catalogue: ht-def-universal-covering. -/
theorem not_isUniversalCovering_id_singleObj (G : Type u) [Group G] [Nontrivial G] :
    ¬ (𝟭 (SingleObj G)).IsUniversalCovering := by
  rintro ⟨-, ⟨e, he⟩⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg ((@Subgroup.eq_bot_iff_forall _ (vertexGroup _)
    ((𝟭 (SingleObj G)).isotropySubgroup e)).mp he
    (show (𝟭 (SingleObj G)).obj e ⟶ (𝟭 (SingleObj G)).obj e from g) ⟨g, rfl⟩)

section Construction

variable {B : Type u} [Groupoid.{v} B] (b : B)

/-- The induced fibre at the base object `b` is `S` itself: `s ↦ [𝟙 b, s]` is a bijection. Catches
a balanced action with the wrong sign (`k ≫ g` for `k ≫ g⁻¹`) or a missing quotient. Catalogue:
ht-con-construction-of-the-covering-groupoid-e-g-h-from-a-subgroup. -/
theorem inducedFiber_obj_self_bijective (S : Action (Type v) (b ⟶ b)) :
    Function.Bijective
      (fun s : S.V => (Quot.mk _ (𝟙 b, s) : ((inducedFiber b).obj S).obj b)) := by
  refine ⟨fun s t h => ?_, ?_⟩
  · obtain ⟨g, hg⟩ := @Quotient.exact _ (@MulAction.orbitRel _ _ _ (balancedAction b S b)) _ _ h
    have h1 : 𝟙 b ≫ g⁻¹ = 𝟙 b := (Prod.ext_iff.mp hg).1
    have h2 : S.ρ g t = s := (Prod.ext_iff.mp hg).2
    rw [Category.id_comp] at h1
    obtain rfl : g = 1 := inv_eq_one.mp h1
    rw [← h2, map_one]
    rfl
  · rintro ⟨k, s⟩
    refine ⟨S.ρ k s, Quot.sound ⟨k, Prod.ext ?_ rfl⟩⟩
    show k ≫ k⁻¹ = 𝟙 b
    rw [vertexGroup_inv, inv_eq_inv, IsIso.hom_inv_id]

/-- For a one-point `π(B, b)`-set (`G/G`), every induced fibre is a subsingleton, so
`E(G/G) ⥤ B` is injective on objects. Catches a carrier `(c ⟶ b) × S` without the quotient.
Catalogue: ht-con-construction-of-the-covering-groupoid-e-g-h-from-a-subgroup. -/
theorem subsingleton_inducedFiber_obj (S : Action (Type v) (b ⟶ b)) [Subsingleton S.V] (c : B) :
    Subsingleton (((inducedFiber b).obj S).obj c) := by
  refine ⟨?_⟩
  rintro ⟨k, s⟩ ⟨k', s'⟩
  refine Quot.sound ⟨CategoryTheory.inv k ≫ k', Prod.ext ?_ (Subsingleton.elim _ _)⟩
  show k' ≫ (CategoryTheory.inv k ≫ k')⁻¹ = k
  rw [vertexGroup_inv, inv_eq_inv, IsIso.inv_comp, IsIso.inv_inv, IsIso.hom_inv_id_assoc]

end Construction

section SubgroupCovering

variable {B : Type u} [Groupoid.{u} B] [IsConnected B] (b : B)

/-- The base point `(b, [𝟙 b, H])` of `E(G/H)`, `G = π(B, b)`. -/
def basePoint (H : Subgroup (b ⟶ b)) :
    ((subgroupCovering b).obj (OrbitCategory.of H)).obj.left :=
  (⟨b, Quot.mk _ (𝟙 b, (QuotientGroup.mk 1 : (b ⟶ b) ⧸ H))⟩ :
    ((inducedFiber b).obj (OrbitCategory.toAction.obj (OrbitCategory.of H))).Elements)

/-- Test (May): `E(G/{e}) ⥤ B` is a universal covering. A loop `φ` at the base point satisfies
`[φ⁻¹, e] = [𝟙 b, e]`, which forces `φ = 𝟙 b`. Catches a wrong groupoid structure on `E(G/H)`
(e.g. morphisms not constrained by the fibre) or a balanced action with the wrong sign.
Catalogue: ht-con-construction-of-the-covering-groupoid-e-g-h-from-a-subgroup. -/
theorem isUniversalCovering_subgroupCovering_bot :
    Functor.IsUniversalCovering
      (((subgroupCovering b).obj (OrbitCategory.of ⊥)).obj.hom :
        ((subgroupCovering b).obj (OrbitCategory.of ⊥)).obj.left ⥤ B) := by
  refine ⟨((subgroupCovering b).obj (OrbitCategory.of ⊥)).property, basePoint b ⊥, ?_⟩
  rw [eq_bot_iff]
  rintro _ ⟨⟨φ, hφ⟩, rfl⟩
  obtain ⟨g, hg⟩ := @Quotient.exact _ (@MulAction.orbitRel _ _ _ (balancedAction b _ b)) _ _ hφ
  have h2 : ((g * 1 : b ⟶ b) : (b ⟶ b) ⧸ (⊥ : Subgroup (b ⟶ b))) = ((1 : b ⟶ b) : _ ⧸ ⊥) :=
    (Prod.ext_iff.mp hg).2
  rw [QuotientGroup.eq, Subgroup.mem_bot, mul_one, mul_one, inv_eq_one] at h2
  subst h2
  have key (ψ : b ⟶ b) (h : 𝟙 b ≫ (1 : b ⟶ b)⁻¹ = inv ψ ≫ 𝟙 b) : ψ = 𝟙 b := by
    rw [inv_one, Category.comp_id] at h
    have h' : Groupoid.inv ψ = 𝟙 b := h.symm.trans (Category.comp_id _)
    rw [Groupoid.inv_eq_inv] at h'
    simpa only [Groupoid.inv_eq_inv, IsIso.inv_id, IsIso.inv_inv] using
      congrArg (fun k : b ⟶ b => Groupoid.inv k) h'
  rw [Subgroup.mem_bot]
  exact key φ (Prod.ext_iff.mp hg).1

/-- `E(α)` for the projection `α : G/{e} ⟶ G/G` sends the base point of `E(G/{e})` to the base
point of `E(G/G)`; in particular it lies over `b`. Catches `E(−)` on morphisms not over `B` or
acting on the `π(B, b)` coordinate. Catalogue:
ht-con-construction-of-the-covering-groupoid-e-g-h-from-a-subgroup. -/
theorem subgroupCovering_map_basePoint
    (α : OrbitCategory.of (⊥ : Subgroup (b ⟶ b)) ⟶ OrbitCategory.of ⊤) :
    ((subgroupCovering b).map α).hom.left.obj (basePoint b ⊥) = basePoint b ⊤ :=
  Sigma.ext rfl (heq_of_eq (congrArg (Quot.mk _)
    (Prod.ext rfl (@Subsingleton.elim _ QuotientGroup.subsingleton_quotient_top _ _))))

end SubgroupCovering

/-- For a regular covering, `p(π(E, e))` at the chosen object `e` is normal, so it is the kernel of
the projection of `π(B, p e)` onto the quotient group `π(B, p e) ⧸ p(π(E, e))` (May's
`Aut(E) ≅ G/H`). Catches a normality condition put on the kernel of `π(E, e) → π(B, p e)` (always
normal) instead of its image. Catalogue: ht-def-regular-covering. -/
theorem IsRegularCovering.ker_mk' {E B : Type*} [Groupoid E] [Groupoid B] {p : E ⥤ B}
    (hp : p.IsRegularCovering) :
    haveI := hp.normal.choose_spec
    (QuotientGroup.mk' (p.isotropySubgroup hp.normal.choose)).ker =
      p.isotropySubgroup hp.normal.choose :=
  haveI := hp.normal.choose_spec
  QuotientGroup.ker_mk' _

/-- For a universal covering, `p(π(E, e))` is trivial at the chosen object `e` of `E`. Catches
triviality asked of a vertex group `π(B, b)` of the base instead of the image of `π(E, e)`.
Catalogue: ht-def-universal-covering. -/
theorem IsUniversalCovering.isotropySubgroup_choose_eq_bot {E B : Type*} [Groupoid E]
    [Groupoid B] {p : E ⥤ B} (hp : p.IsUniversalCovering) :
    p.isotropySubgroup hp.eq_bot.choose = ⊥ :=
  hp.eq_bot.choose_spec

/-- For a universal covering, every loop of `E` at the chosen object `e` maps to the identity of
`p e`. Catches triviality asked of a vertex group `π(B, b)` of the base instead of the image of
`π(E, e)`. Catalogue: ht-def-universal-covering. -/
theorem IsUniversalCovering.map_eq_id {E B : Type*} [Groupoid E] [Groupoid B] {p : E ⥤ B}
    (hp : p.IsUniversalCovering) (g : hp.eq_bot.choose ⟶ hp.eq_bot.choose) :
    p.map g = 𝟙 _ := by
  have hm : p.map g ∈ p.isotropySubgroup hp.eq_bot.choose := ⟨g, rfl⟩
  rw [hp.eq_bot.choose_spec] at hm
  exact (@Subgroup.mem_bot _ (Groupoid.vertexGroup _) _).mp hm

/-- The subgroup `2ℤ ≤ ℤ`, generated by the loop of winding number `2`. -/
def twoZ_prep : Subgroup (Multiplicative ℤ) := Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))

/-- The action groupoid of a group acting on itself covers `SingleObj G` universally: the
isotropy subgroup at `1` is the stabilizer of `1` under left translation, which is trivial. -/
theorem isUniversalCovering_self_prep (G : Type) [Group G] :
    (ActionCategory.π G G).IsUniversalCovering where
  toIsCovering := isCovering_actionCategory_π G G
  eq_bot := by
    refine ⟨((1 : G) : ActionCategory G G), ?_⟩
    refine (@Subgroup.eq_bot_iff_forall _ (Groupoid.vertexGroup _) _).mpr fun g hg => ?_
    have h : (g : G) * 1 = 1 := (mem_isotropySubgroup_actionCategory _ g).mp hg
    exact (mul_one (g : G)).symm.trans h

/-- For an abelian group, the covering given by a transitive action is regular: every subgroup
of an abelian vertex group is normal. -/
theorem isRegularCovering_comm_prep (G X : Type) [CommGroup G] [MulAction G X]
    [MulAction.IsPretransitive G X] [Nonempty X] :
    (ActionCategory.π G X).IsRegularCovering where
  toIsCovering := isCovering_actionCategory_π G X
  normal := by
    refine ⟨((Classical.arbitrary X : X) : ActionCategory G X), ?_⟩
    refine ⟨fun n hn g => ?_⟩
    have hc : g * n * g⁻¹ = n :=
      (@mul_inv_eq_iff_eq_mul _ (Groupoid.vertexGroup _) _ _ _).mpr
        (mul_comm (n : G) (g : G) :)
    rw [hc]
    exact hn

/-- The covering `ℝ → S¹` in groupoid form: `ActionCategory ℤ ℤ ⥤ SingleObj ℤ`, for `ℤ` acting
on itself by translation, is a covering of connected groupoids with infinite fibre `ℤ` over a base
with vertex group `ℤ` (May, Ch. 2 §3). Catalogue: ht-def-covering-of-groupoids. -/
theorem covZ_prep : (ActionCategory.π (Multiplicative ℤ) (Multiplicative ℤ)).IsCovering :=
  isCovering_actionCategory_π (Multiplicative ℤ) (Multiplicative ℤ)

/-- The universal covering `ℝ → S¹` in groupoid form, `E(ℤ/{0}) ⥤ SingleObj ℤ`: the isotropy
subgroup `p(π(E, 0))` is trivial although `π(SingleObj ℤ) = ℤ` is not (May, Ch. 2 §5).
Catalogue: ht-def-universal-covering. -/
theorem univZ_prep :
    (ActionCategory.π (Multiplicative ℤ) (Multiplicative ℤ)).IsUniversalCovering :=
  isUniversalCovering_self_prep _

/-- The double cover `z ↦ z²` of `S¹` in groupoid form, `E(ℤ/2ℤ) ⥤ SingleObj ℤ`: a regular
covering with isotropy subgroup `2ℤ ⊴ ℤ`, neither trivial nor all of `ℤ` (May, Ch. 2 §5).
Catalogue: ht-def-regular-covering. -/
theorem regZ2_prep :
    (ActionCategory.π (Multiplicative ℤ) (Multiplicative ℤ ⧸ twoZ_prep)).IsRegularCovering :=
  isRegularCovering_comm_prep _ _

end CategoryTheory.Groupoid.Covering.Sanity

