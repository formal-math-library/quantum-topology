import Canon.CategoryTheory.Groupoid.Basic
import Canon.CategoryTheory.Action.OrbitCategory
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

universe v₁ v₂ v u₁ u₂ u

namespace CategoryTheory

namespace Functor

variable {E : Type u₁} [Groupoid.{v₁} E] {B : Type u₂} [Groupoid.{v₂} B]

/-- A *covering* of connected groupoids is a functor `p : E ⥤ B` between connected groupoids `E`
and `B` that is surjective on objects and restricts, for every object `e` of `E`, to a bijection
`St(e) → St(p e)` of stars (morphisms with source `e`). May's decomposition of `p⁻¹(St(b))` as the
disjoint union of the `St(e)`, `p e = b`, is a consequence and is not part of the definition.

See more: May, A concise course in algebraic topology, Ch. 2 §3, Definition (iii), unnumbered (p. 31).
Catalogue: ht-def-covering-of-groupoids. -/
structure IsCovering (p : E ⥤ B) : Prop where
  /-- The source `E` is connected (May's standing assumption). -/
  isConnected_source : IsConnected E
  /-- The target `B` is connected (May's standing assumption). -/
  isConnected_target : IsConnected B
  /-- Every object of `B` is the image of an object of `E`. -/
  surjective_obj : Function.Surjective p.obj
  /-- `p` maps the star `St(e)` bijectively onto `St(p e)`. -/
  bijective_star : ∀ e : E, Function.Bijective (p.toPrefunctor.star e)

/-- The image `p(π(E, e)) ⊆ π(B, p e)` of the vertex group of `E` at `e`; for a covering it is the
isotropy group of `e` under the monodromy action.

See more: May, A concise course in algebraic topology, Ch. 2 §5, unnumbered (p. 33).
Catalogue: ht-def-regular-covering. -/
def isotropySubgroup (p : E ⥤ B) (e : E) : Subgroup (p.obj e ⟶ p.obj e) :=
  (p.mapVertexGroup e).range

/-- A covering `p` of connected groupoids is *regular* if, for a chosen object `e` of `E` (over
`b = p e`), the subgroup `p(π(E, e))` of `π(B, b)` is normal.

See more: May, A concise course in algebraic topology, Ch. 2 §5, unnumbered (p. 33).
Catalogue: ht-def-regular-covering. -/
structure IsRegularCovering (p : E ⥤ B) : Prop extends p.IsCovering where
  /-- The image of the vertex group at a chosen object is normal. -/
  normal : ∃ e : E, (p.isotropySubgroup e).Normal

/-- A covering `p` of connected groupoids is *universal* if, for a chosen object `e` of `E` (over
`b = p e`), the subgroup `p(π(E, e))` of `π(B, b)` is trivial.

See more: May, A concise course in algebraic topology, Ch. 2 §5, unnumbered (p. 33).
Catalogue: ht-def-universal-covering. -/
structure IsUniversalCovering (p : E ⥤ B) : Prop extends p.IsCovering where
  /-- The image of the vertex group at a chosen object is trivial. -/
  eq_bot : ∃ e : E, p.isotropySubgroup e = ⊥

namespace IsCovering

variable {p : E ⥤ B} (hp : p.IsCovering)

/-- For `e` over `b` and `f : b ⟶ b'`, the unique `g ∈ St(e)` with `p g = f`, as its target `e'`
(an element of the fibre over `b'`) together with `g : e ⟶ e'`.

See more: May, A concise course in algebraic topology, Ch. 2 §3, Definition, unnumbered (p. 31).
Catalogue: ht-con-monodromy-action-2. -/
noncomputable def liftStar {b b' : B} (f : b ⟶ b') (e : {e : E // p.obj e = b}) :
    Σ e' : {e' : E // p.obj e' = b'}, e.1 ⟶ e'.1 :=
  ⟨⟨((Equiv.ofBijective _ (hp.bijective_star e.1)).symm (Quiver.Star.mk (eqToHom e.2 ≫ f))).1,
    congrArg Sigma.fst ((Equiv.ofBijective _ (hp.bijective_star e.1)).apply_symm_apply _)⟩,
    ((Equiv.ofBijective _ (hp.bijective_star e.1)).symm (Quiver.Star.mk (eqToHom e.2 ≫ f))).2⟩

/-- The *fibre translation functor* `T(p) : B ⥤ Type`: `T(b)` is the fibre `F_b = {e | p e = b}`,
and `T(f)(e)` is the target of the unique `g ∈ St(e)` with `p g = f`.

See more: May, A concise course in algebraic topology, Ch. 2 §3, Definition, unnumbered (p. 31).
Catalogue: ht-con-monodromy-action-2. -/
noncomputable def monodromy : B ⥤ Type u₁ where
  obj b := {e : E // p.obj e = b}
  map {b b'} f := TypeCat.ofHom fun e => (hp.liftStar f e).1
  map_id b := by
    ext ⟨e, rfl⟩
    have uniq : ∀ {c c' : B} (φ : c ⟶ c') (x : {x : E // p.obj x = c}) {y : E} (k : x.1 ⟶ y)
        (h : p.obj y = c'), p.map k ≫ eqToHom h = eqToHom x.2 ≫ φ →
          (hp.liftStar φ x).1.1 = y := by
      intro c c' φ x y k h hk
      subst h
      have H : (Equiv.ofBijective _ (hp.bijective_star x.1)).symm
          (Quiver.Star.mk (eqToHom x.2 ≫ φ)) = Quiver.Star.mk k := by
        rw [Equiv.symm_apply_eq, Equiv.ofBijective_apply, Prefunctor.star_apply]
        exact (congrArg Quiver.Star.mk hk).symm.trans
          (by simp only [eqToHom_refl, Category.comp_id]; rfl)
      exact congrArg Sigma.fst H
    have H := uniq (𝟙 (p.obj e)) ⟨e, rfl⟩ (𝟙 e) rfl
      (by simp only [Functor.map_id, eqToHom_refl, Category.comp_id])
    exact H
  map_comp {b b' b''} f g := by
    ext ⟨e, rfl⟩
    have uniq : ∀ {c c' : B} (φ : c ⟶ c') (x : {x : E // p.obj x = c}) {y : E} (k : x.1 ⟶ y)
        (h : p.obj y = c'), p.map k ≫ eqToHom h = eqToHom x.2 ≫ φ →
          (hp.liftStar φ x).1.1 = y := by
      intro c c' φ x y k h hk
      subst h
      have H : (Equiv.ofBijective _ (hp.bijective_star x.1)).symm
          (Quiver.Star.mk (eqToHom x.2 ≫ φ)) = Quiver.Star.mk k := by
        rw [Equiv.symm_apply_eq, Equiv.ofBijective_apply, Prefunctor.star_apply]
        exact (congrArg Quiver.Star.mk hk).symm.trans
          (by simp only [eqToHom_refl, Category.comp_id]; rfl)
      exact congrArg Sigma.fst H
    have of_mk_eq : ∀ {A X Y : B} (φ : A ⟶ X) (ψ : A ⟶ Y),
        (Quiver.Star.mk φ : Quiver.Star A) = Quiver.Star.mk ψ → ∀ h : X = Y,
          φ ≫ eqToHom h = ψ := by
      rintro A X Y φ ψ hφψ h
      cases hφψ
      rw [eqToHom_refl, Category.comp_id]
    have spec : ∀ {c c' : B} (φ : c ⟶ c') (x : {x : E // p.obj x = c}),
        p.map (hp.liftStar φ x).2 ≫ eqToHom (hp.liftStar φ x).1.2 = eqToHom x.2 ≫ φ :=
      fun φ x => of_mk_eq _ _
        ((Equiv.ofBijective _ (hp.bijective_star x.1)).apply_symm_apply _) _
    have H := uniq (f ≫ g) ⟨e, rfl⟩
      ((hp.liftStar f ⟨e, rfl⟩).2 ≫ (hp.liftStar g (hp.liftStar f ⟨e, rfl⟩).1).2)
      (hp.liftStar g (hp.liftStar f ⟨e, rfl⟩).1).1.2
      (by rw [p.map_comp, Category.assoc, spec, ← Category.assoc, spec, Category.assoc])
    exact H

end IsCovering

end Functor

namespace Groupoid

section Covering

variable (B : Type u) [Groupoid.{u} B]

/-- The category `Cov(B)` of coverings of `B`: objects are coverings `p : E ⥤ B` (so `E` and `B`
are connected), morphisms `E ⟶ E'` are functors `g` with `g ⋙ p' = p`. It is the full subcategory
of `Over B` in `Grpd` on the coverings; `Cov(E, E')` is the hom type `E ⟶ E'`. The base has objects
and morphisms in one universe `u`, so that every connected covering `E` (objects `Σ b, G/H` with
`G : Type u`) lives in `Grpd.{u, u}` together with `B`.

See more: May, A concise course in algebraic topology, Ch. 2 §5, unnumbered definition (p. 34).
Catalogue: ht-def-morphism-of-covering-spaces-groupoids-over-a-fixed-base. -/
abbrev Covering := ObjectProperty.FullSubcategory fun X : Over (Grpd.of B) =>
  Functor.IsCovering (X.hom : (X.left : Type u) ⥤ B)

variable {B}

/-- The group `Aut(E)` of invertible elements of `Cov(E, E)`, with product `g * g' = g' ≫ g`.

See more: May, A concise course in algebraic topology, Ch. 2 §5, unnumbered definition (p. 34).
Catalogue: ht-def-deck-transformation-group-2. -/
abbrev Covering.DeckGroup (X : Covering B) : Type u := Aut X

end Covering

variable {B : Type u} [Groupoid.{v} B] (b : B)

/-- `π(B, b)` acts on `(c ⟶ b) × S` for a `π(B, b)`-set `S` by `g • (k, s) = (k ≫ g⁻¹, g • s)`.

See more: May, A concise course in algebraic topology, Ch. 2 §6, unnumbered construction (p. 35).
Catalogue: ht-con-construction-of-the-covering-groupoid-e-g-h-from-a-subgroup. -/
@[instance_reducible]
def balancedAction (S : Action (Type v) (b ⟶ b)) (c : B) : MulAction (b ⟶ b) ((c ⟶ b) × S.V) where
  smul g x := (x.1 ≫ g⁻¹, S.ρ g x.2)
  one_smul x := by
    show (x.1 ≫ (1 : b ⟶ b)⁻¹, S.ρ 1 x.2) = x; rw [inv_one, map_one]
    exact Prod.ext (Category.comp_id _) rfl
  mul_smul g h x := by
    show (x.1 ≫ (g * h)⁻¹, S.ρ (g * h) x.2) = ((x.1 ≫ h⁻¹) ≫ g⁻¹, S.ρ g (S.ρ h x.2))
    rw [mul_inv_rev, map_mul]
    simp only [vertexGroup_inv, inv_eq_inv, vertexGroup_mul, End.mul_def, comp_apply,
      Category.assoc]

/-- The functor `B ⥤ Type` induced by a `π(B, b)`-set `S`: `c ↦ ((c ⟶ b) × S)/π(B, b)`, with
`φ : c ⟶ c'` acting by `[k, s] ↦ [φ⁻¹ ≫ k, s]`. At `c = b` it is `S`, and for `S = G/H` the class
`[k, xH]` is May's coset `(k ≫ x)⁻¹H ∈ St(b)/H`.

See more: May, A concise course in algebraic topology, Ch. 2 §6, unnumbered construction (p. 35).
Catalogue: ht-con-construction-of-the-covering-groupoid-e-g-h-from-a-subgroup. -/
def inducedFiber : Action (Type v) (b ⟶ b) ⥤ (B ⥤ Type v) where
  obj S :=
    { obj c := _root_.Quotient (@MulAction.orbitRel _ ((c ⟶ b) × S.V) _ (balancedAction b S c))
      map φ := TypeCat.ofHom (_root_.Quotient.map' (fun x => (Groupoid.inv φ ≫ x.1, x.2))
        (by rintro _ x ⟨g, rfl⟩; exact ⟨g, Prod.ext (Category.assoc _ _ _) rfl⟩))
      map_id c := by
        ext ⟨x⟩
        exact congrArg (Quot.mk _)
          (Prod.ext (by simp only [inv_eq_inv, IsIso.inv_id, Category.id_comp]) rfl)
      map_comp φ ψ := by
        ext ⟨x⟩
        exact congrArg (Quot.mk _)
          (Prod.ext (by simp only [inv_eq_inv, IsIso.inv_comp, Category.assoc]) rfl) }
  map {S T} α :=
    { app c := TypeCat.ofHom (_root_.Quotient.map' (fun x => (x.1, α.hom x.2))
        (by rintro _ x ⟨g, rfl⟩
            exact ⟨g, Prod.ext rfl (ConcreteCategory.congr_hom (α.comm g) x.2).symm⟩))
      naturality c c' φ := by ext ⟨x⟩; rfl }
  map_id S := by ext c ⟨x⟩; rfl
  map_comp α β := by ext c ⟨x⟩; rfl

end Groupoid

namespace Groupoid

variable {B : Type u} [Groupoid.{u} B] (b : B)

/-- The groupoid of elements of a functor `F : B ⥤ Type`, over `B` by the projection.

See more: May, A concise course in algebraic topology, Ch. 2 §6, unnumbered construction (p. 35).
Catalogue: ht-con-construction-of-the-covering-groupoid-e-g-h-from-a-subgroup. -/
def elementsOver : (B ⥤ Type u) ⥤ Over (Grpd.of B) where
  obj F := Over.mk (X := Grpd.of B) (Y := Grpd.of F.Elements) (CategoryOfElements.π F)
  map α := Over.homMk (CategoryOfElements.map α) (CategoryOfElements.map_π α)
  map_id _ := Over.OverMorphism.ext rfl
  map_comp _ _ := Over.OverMorphism.ext rfl

/-- May's functor `E(−) : O(G) ⥤ Cov(B)`, `G = π(B, b)`, for connected `B`: `G/H` goes to the
covering `E(G/H) ⥤ B` of `B` by the groupoid of elements of `inducedFiber b (G/H)`, and a `G`-map
`G/H ⟶ G/K` to the induced functor over `B`. The proof obligation of the lift is that each
`E(G/H) ⥤ B` is a covering: `E(G/H)` is connected, every `c` has a point `[k, eH]` with
`k : c ⟶ b`, and the unique lift of `φ : c ⟶ c'` from `(c, x)` is `φ : (c, x) ⟶ (c', φ · x)`.

See more: May, A concise course in algebraic topology, Ch. 2 §6, unnumbered construction (p. 35).
Catalogue: ht-con-construction-of-the-covering-groupoid-e-g-h-from-a-subgroup. -/
def subgroupCovering [IsConnected B] : OrbitCategory (b ⟶ b) ⥤ Covering B :=
  ObjectProperty.lift _ (OrbitCategory.toAction ⋙ inducedFiber b ⋙ elementsOver) fun X => by
    show Functor.IsCovering
      ((elementsOver.obj ((inducedFiber b).obj (OrbitCategory.toAction.obj X))).hom :
        (elementsOver.obj ((inducedFiber b).obj (OrbitCategory.toAction.obj X))).left ⥤ B)
    set F := (inducedFiber b).obj (OrbitCategory.toAction.obj X)
    have hom (c c' : B) : Nonempty (c ⟶ c') := nonempty_hom_of_preconnected_groupoid c c'
    have pt (c : B) : F.obj c :=
      Quot.mk _ ((hom c b).some, (QuotientGroup.mk 1 : (b ⟶ b) ⧸ X.subgroup))
    refine ⟨?_, ‹IsConnected B›, fun c => ⟨⟨c, pt c⟩, rfl⟩, fun x => ⟨?_, ?_⟩⟩
    · have : Nonempty F.Elements := ⟨⟨b, pt b⟩⟩
      refine zigzag_isConnected (J := F.Elements) ?_
      rintro ⟨c, ⟨k, s⟩⟩ ⟨c', ⟨k', s'⟩⟩
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (α := (b ⟶ b) ⧸ X.subgroup) (b ⟶ b) s' s
      refine Zigzag.of_hom ⟨k ≫ Groupoid.inv (k' ≫ g⁻¹), Quot.sound ⟨g, ?_⟩⟩
      refine Prod.ext ?_ (by exact hg)
      simp only [Groupoid.inv_eq_inv, IsIso.inv_comp, IsIso.inv_inv, Category.assoc,
        IsIso.inv_hom_id, Category.comp_id]
      exact rfl
    · rintro ⟨⟨c₁, y₁⟩, f₁, hf₁⟩ ⟨⟨c₂, y₂⟩, f₂, hf₂⟩ h
      obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp h
      obtain rfl := eq_of_heq h
      obtain rfl : y₁ = y₂ := hf₁.symm.trans hf₂
      rfl
    · rintro ⟨c', f⟩
      exact ⟨⟨⟨c', F.map f x.2⟩, f, rfl⟩, rfl⟩

end Groupoid

end CategoryTheory
