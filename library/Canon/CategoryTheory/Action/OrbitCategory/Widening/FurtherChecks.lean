import Canon.CategoryTheory.Action.OrbitCategory

universe u

namespace CategoryTheory.OrbitCategory.FurtherChecks

open MulOpposite

variable {G : Type u} [Group G]

/-- The inclusion `toAction` of the orbit category into left `G`-sets is full: an instance, from
`InducedCategory.full`.

See more: May, A concise course in algebraic topology, Ch. 2 §4, Definition, unnumbered (p. 24).
Catalogue: ht-def-orbit-category-3. -/
instance toAction_full : (toAction (G := G)).Full :=
  InducedCategory.full _

/-- The inclusion `toAction` of the orbit category into left `G`-sets is faithful: an instance,
from `InducedCategory.faithful`.

See more: May, A concise course in algebraic topology, Ch. 2 §4, Definition, unnumbered (p. 24).
Catalogue: ht-def-orbit-category-3. -/
instance toAction_faithful : (toAction (G := G)).Faithful :=
  InducedCategory.faithful _

/-- A morphism `G/H ⟶ G/K` of the orbit category from a `G`-map `G ⧸ H → G ⧸ K`.

See more: May, A concise course in algebraic topology, Ch. 2 §4, Definition, unnumbered (p. 24).
Catalogue: ht-def-orbit-category-3. -/
def orbitHomMk {X Y : OrbitCategory G} (φ : toAction.obj X ⟶ toAction.obj Y) : X ⟶ Y :=
  InducedCategory.homMk φ

/-- The `G`-map underlying `orbitHomMk φ` is `φ`.

See more: May, A concise course in algebraic topology, Ch. 2 §4, Definition, unnumbered (p. 24).
Catalogue: ht-def-orbit-category-3. -/
@[simp]
theorem toAction_map_orbitHomMk {X Y : OrbitCategory G} (φ : toAction.obj X ⟶ toAction.obj Y) :
    toAction.map (orbitHomMk φ) = φ :=
  rfl

/-- The right action of `G` on the right cosets `H\G`, `Hx · g = H(xg)`, written as a left action
of `Gᵐᵒᵖ`: `op g • Hx = H(xg)`.

See more: Lurie, Elliptic Cohomology III, Notation 3.2.7 (p. 61).
Catalogue: ht-def-orbit-category-3. -/
instance rightCosetMulAction (H : Subgroup G) :
    MulAction Gᵐᵒᵖ (_root_.Quotient (QuotientGroup.rightRel H)) where
  smul g := _root_.Quotient.map' (· * g.unop) fun x y h ↦ by
    refine QuotientGroup.rightRel_apply.2 ?_
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
    exact QuotientGroup.rightRel_apply.1 h
  one_smul x := _root_.Quotient.inductionOn' x fun x ↦ congrArg _root_.Quotient.mk'' (mul_one x)
  mul_smul g h x := _root_.Quotient.inductionOn' x fun x ↦
    congrArg _root_.Quotient.mk'' (mul_assoc x h.unop g.unop).symm

/-- The right action on `H\G` is right multiplication: `op g • Hx = H(xg)`.

See more: Lurie, Elliptic Cohomology III, Notation 3.2.7 (p. 61).
Catalogue: ht-def-orbit-category-3. -/
theorem op_smul_mk (H : Subgroup G) (g x : G) :
    op g • (_root_.Quotient.mk'' x : _root_.Quotient (QuotientGroup.rightRel H)) =
      _root_.Quotient.mk'' (x * g) :=
  rfl

/-- The right `G`-set `H\G` of right cosets, as an object of `Action (Type u) Gᵐᵒᵖ`.

See more: Lurie, Elliptic Cohomology III, Notation 3.2.7 (p. 61).
Catalogue: ht-def-orbit-category-3. -/
abbrev rightCosets (H : Subgroup G) : Action (Type u) Gᵐᵒᵖ :=
  Action.ofMulAction Gᵐᵒᵖ (_root_.Quotient (QuotientGroup.rightRel H))

variable (G) in
/-- Lurie's orbit category `Orbit(G)`: one object for each subgroup `H` of `G`, standing for the
right `G`-set `H\G`, and as morphisms all `G`-equivariant maps: the full subcategory of right
`G`-sets (`Action (Type u) Gᵐᵒᵖ`) induced by `H ↦ H\G`.

See more: Lurie, Elliptic Cohomology III, Notation 3.2.7 (p. 61).
Catalogue: ht-def-orbit-category-3. -/
def RightOrbitCategory : Type u :=
  InducedCategory (Action (Type u) Gᵐᵒᵖ) (fun H : Subgroup G => rightCosets H)

/-- `RightOrbitCategory G` is a category, with the `G`-equivariant maps as morphisms.

See more: Lurie, Elliptic Cohomology III, Notation 3.2.7 (p. 61).
Catalogue: ht-def-orbit-category-3. -/
instance : Category.{u} (RightOrbitCategory G) :=
  inferInstanceAs <| Category <|
    InducedCategory (Action (Type u) Gᵐᵒᵖ) (fun H : Subgroup G => rightCosets H)

namespace RightOrbitCategory

/-- The object `H\G` of `RightOrbitCategory G`, for a subgroup `H` of `G`.

See more: Lurie, Elliptic Cohomology III, Notation 3.2.7 (p. 61).
Catalogue: ht-def-orbit-category-3. -/
def of (H : Subgroup G) : RightOrbitCategory G := H

/-- The subgroup `H` indexing an object `H\G` of `RightOrbitCategory G`.

See more: Lurie, Elliptic Cohomology III, Notation 3.2.7 (p. 61).
Catalogue: ht-def-orbit-category-3. -/
def subgroup (X : RightOrbitCategory G) : Subgroup G := X

/-- The object `H\G` of `RightOrbitCategory G` standing for the object `G/H` of the orbit
category.

See more: Lurie, Elliptic Cohomology III, Notation 3.2.7 (p. 61).
Catalogue: ht-def-orbit-category-3. -/
abbrev ofOrbit (X : OrbitCategory G) : RightOrbitCategory G := X

/-- The object `G/H` of the orbit category standing for the object `H\G` of
`RightOrbitCategory G`.

See more: Lurie, Elliptic Cohomology III, Notation 3.2.7 (p. 61).
Catalogue: ht-def-orbit-category-3. -/
abbrev toOrbit (X : RightOrbitCategory G) : OrbitCategory G := X

/-- The inclusion of `RightOrbitCategory G` into right `G`-sets, `H ↦ H\G`.

See more: Lurie, Elliptic Cohomology III, Notation 3.2.7 (p. 61).
Catalogue: ht-def-orbit-category-3. -/
def toAction : RightOrbitCategory G ⥤ Action (Type u) Gᵐᵒᵖ :=
  inducedFunctor (fun H : Subgroup G => rightCosets H)

/-- The inclusion of `RightOrbitCategory G` into right `G`-sets is full.

See more: Lurie, Elliptic Cohomology III, Notation 3.2.7 (p. 61).
Catalogue: ht-def-orbit-category-3. -/
instance toAction_full : (toAction (G := G)).Full :=
  InducedCategory.full _

/-- The inclusion of `RightOrbitCategory G` into right `G`-sets is faithful.

See more: Lurie, Elliptic Cohomology III, Notation 3.2.7 (p. 61).
Catalogue: ht-def-orbit-category-3. -/
instance toAction_faithful : (toAction (G := G)).Faithful :=
  InducedCategory.faithful _

/-- A morphism `H\G ⟶ K\G` of `RightOrbitCategory G` from a `G`-map `H\G → K\G`.

See more: Lurie, Elliptic Cohomology III, Notation 3.2.7 (p. 61).
Catalogue: ht-def-orbit-category-3. -/
def homMk {X Y : RightOrbitCategory G} (φ : toAction.obj X ⟶ toAction.obj Y) : X ⟶ Y :=
  InducedCategory.homMk φ

/-- The `G`-map underlying `homMk φ` is `φ`.

See more: Lurie, Elliptic Cohomology III, Notation 3.2.7 (p. 61).
Catalogue: ht-def-orbit-category-3. -/
@[simp]
theorem toAction_map_homMk {X Y : RightOrbitCategory G} (φ : toAction.obj X ⟶ toAction.obj Y) :
    toAction.map (homMk φ) = φ :=
  rfl

end RightOrbitCategory

variable (G) in
/-- The equivalence between left `G`-sets and right `G`-sets (left `Gᵐᵒᵖ`-sets) that turns a left
action into a right one by inversion, `x · g = g⁻¹ • x`: restriction along `Gᵐᵒᵖ ≃* G`,
`op g ↦ g⁻¹`.

See more: Lurie, Elliptic Cohomology III, Notation 3.2.7 (p. 61).
Catalogue: ht-def-orbit-category-3. -/
def leftToRight : Action (Type u) G ≌ Action (Type u) Gᵐᵒᵖ :=
  Action.resEquiv (Type u) (MulEquiv.inv' G).symm

/-- A map of right `G`-sets between left `G`-sets made right by inversion is a map of left
`G`-sets, with the same underlying function.

See more: Lurie, Elliptic Cohomology III, Notation 3.2.7 (p. 61).
Catalogue: ht-def-orbit-category-3. -/
def unres {M N : Action (Type u) G}
    (φ : (leftToRight G).functor.obj M ⟶ (leftToRight G).functor.obj N) : M ⟶ N where
  hom := φ.hom
  comm g := by
    have h : M.ρ (op g⁻¹).unop⁻¹ ≫ φ.hom = φ.hom ≫ N.ρ (op g⁻¹).unop⁻¹ := φ.comm (op g⁻¹)
    rwa [unop_op, inv_inv] at h

/-- `leftToRight` sends `unres φ` back to `φ`.

See more: Lurie, Elliptic Cohomology III, Notation 3.2.7 (p. 61).
Catalogue: ht-def-orbit-category-3. -/
@[simp]
theorem leftToRight_map_unres {M N : Action (Type u) G}
    (φ : (leftToRight G).functor.obj M ⟶ (leftToRight G).functor.obj N) :
    (leftToRight G).functor.map (unres φ) = φ :=
  rfl

/-- The isomorphism of right `G`-sets from `G/H`, made a right `G`-set by inversion, to `H\G`:
`gH ↦ Hg⁻¹`.

See more: Lurie, Elliptic Cohomology III, Notation 3.2.7 (p. 61).
Catalogue: ht-def-orbit-category-3. -/
def cosetIso (H : Subgroup G) :
    (leftToRight G).functor.obj (OrbitCategory.toAction.obj H) ≅
      RightOrbitCategory.toAction.obj (H : RightOrbitCategory G) :=
  Action.mkIso (Equiv.toIso (QuotientGroup.quotientRightRelEquivQuotientLeftRel H).symm)
    fun g ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective (show G ⧸ H from x)
      exact congrArg (_root_.Quotient.mk'' (s₁ := QuotientGroup.rightRel H))
        (show ((unop g)⁻¹ * x)⁻¹ = x⁻¹ * unop g by rw [mul_inv_rev, inv_inv])

/-- On underlying sets `cosetIso H` is `gH ↦ Hg⁻¹`.

See more: Lurie, Elliptic Cohomology III, Notation 3.2.7 (p. 61).
Catalogue: ht-def-orbit-category-3. -/
theorem cosetIso_hom_mk (H : Subgroup G) (g : G) :
    (cosetIso H).hom.hom (QuotientGroup.mk g : G ⧸ H) =
      (_root_.Quotient.mk'' g⁻¹ : _root_.Quotient (QuotientGroup.rightRel H)) :=
  rfl

/-- The dictionary from May's orbit category to Lurie's: the identity on subgroups, `G/H ↦ H\G`,
and on maps the conjugate of a `G`-map by the isomorphisms `gH ↦ Hg⁻¹` of `cosetIso`.

See more: Lurie, Elliptic Cohomology III, Notation 3.2.7 (p. 61).
Catalogue: ht-def-orbit-category-3. -/
abbrev dictionary : OrbitCategory G ⥤ RightOrbitCategory G where
  obj X := RightOrbitCategory.ofOrbit X
  map {X Y} f := RightOrbitCategory.homMk
    ((cosetIso X).inv ≫ (leftToRight G).functor.map (OrbitCategory.toAction.map f) ≫
      (cosetIso Y).hom)
  map_id X := RightOrbitCategory.toAction.map_injective (by
    simp only [Functor.map_id, Category.id_comp, Iso.inv_hom_id,
      RightOrbitCategory.toAction_map_homMk])
  map_comp f g := RightOrbitCategory.toAction.map_injective (by
    simp only [Functor.map_comp, Category.assoc, RightOrbitCategory.toAction_map_homMk,
      Iso.hom_inv_id_assoc])

/-- The dictionary is the identity on subgroups: it sends `G/H` to `H\G`.

See more: Lurie, Elliptic Cohomology III, Notation 3.2.7 (p. 61).
Catalogue: ht-def-orbit-category-3. -/
theorem dictionary_obj_of (H : Subgroup G) :
    dictionary.obj (of H) = RightOrbitCategory.of H :=
  rfl

/-- The `G`-map underlying `dictionary.map f` is the conjugate of `f` by `cosetIso`.

See more: Lurie, Elliptic Cohomology III, Notation 3.2.7 (p. 61).
Catalogue: ht-def-orbit-category-3. -/
theorem toAction_map_dictionary_map {X Y : OrbitCategory G} (f : X ⟶ Y) :
    RightOrbitCategory.toAction.map (dictionary.map f) =
      (cosetIso X).inv ≫ (leftToRight G).functor.map (OrbitCategory.toAction.map f) ≫
        (cosetIso Y).hom :=
  rfl

/-- The dictionary from Lurie's orbit category to May's: the identity on subgroups, `H\G ↦ G/H`,
and on maps the conjugate of a `G`-map by the inverses `Hg ↦ g⁻¹H` of `cosetIso`.

See more: Lurie, Elliptic Cohomology III, Notation 3.2.7 (p. 61).
Catalogue: ht-def-orbit-category-3. -/
abbrev dictionaryInv : RightOrbitCategory G ⥤ OrbitCategory G where
  obj X := RightOrbitCategory.toOrbit X
  map {X Y} f := orbitHomMk <| unres
    ((cosetIso X).hom ≫ RightOrbitCategory.toAction.map f ≫ (cosetIso Y).inv)
  map_id X := OrbitCategory.toAction.map_injective <|
    (leftToRight G).functor.map_injective (by
      simp only [Functor.map_id, Category.id_comp, Iso.hom_inv_id, toAction_map_orbitHomMk,
        leftToRight_map_unres])
  map_comp f g := OrbitCategory.toAction.map_injective <|
    (leftToRight G).functor.map_injective (by
      simp only [Functor.map_comp, Category.assoc, toAction_map_orbitHomMk,
        leftToRight_map_unres, Iso.inv_hom_id_assoc])

/-- `dictionaryInv` undoes `dictionary` on maps.

See more: Lurie, Elliptic Cohomology III, Notation 3.2.7 (p. 61).
Catalogue: ht-def-orbit-category-3. -/
theorem dictionaryInv_map_dictionary_map {X Y : OrbitCategory G} (f : X ⟶ Y) :
    dictionaryInv.map (dictionary.map f) = f :=
  OrbitCategory.toAction.map_injective <| (leftToRight G).functor.map_injective (by
    simp only [RightOrbitCategory.toAction_map_homMk, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, Iso.hom_inv_id_assoc, toAction_map_orbitHomMk, leftToRight_map_unres])

/-- `dictionary` undoes `dictionaryInv` on maps.

See more: Lurie, Elliptic Cohomology III, Notation 3.2.7 (p. 61).
Catalogue: ht-def-orbit-category-3. -/
theorem dictionary_map_dictionaryInv_map {X Y : RightOrbitCategory G} (f : X ⟶ Y) :
    dictionary.map (dictionaryInv.map f) = f :=
  RightOrbitCategory.toAction.map_injective (by
    simp only [toAction_map_orbitHomMk, leftToRight_map_unres, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Iso.inv_hom_id_assoc, RightOrbitCategory.toAction_map_homMk])

/-- The dictionary is an isomorphism of categories: `dictionary` followed by `dictionaryInv` is
the identity functor of the orbit category.

See more: Lurie, Elliptic Cohomology III, Notation 3.2.7 (p. 61).
Catalogue: ht-def-orbit-category-3. -/
theorem dictionary_comp_dictionaryInv :
    dictionary ⋙ dictionaryInv = 𝟭 (OrbitCategory G) :=
  Functor.hext (fun _ ↦ rfl) fun _ _ f ↦ heq_of_eq (dictionaryInv_map_dictionary_map f)

/-- The dictionary is an isomorphism of categories: `dictionaryInv` followed by `dictionary` is
the identity functor of `RightOrbitCategory G`.

See more: Lurie, Elliptic Cohomology III, Notation 3.2.7 (p. 61).
Catalogue: ht-def-orbit-category-3. -/
theorem dictionaryInv_comp_dictionary :
    dictionaryInv ⋙ dictionary = 𝟭 (RightOrbitCategory G) :=
  Functor.hext (fun _ ↦ rfl) fun _ _ f ↦ heq_of_eq (dictionary_map_dictionaryInv_map f)

/-- On underlying sets the dictionary conjugates by `gH ↦ Hg⁻¹`: for a `G`-map `f : G/H ⟶ G/K`,
`dictionary.map f` sends `Hg` to the image under `kK ↦ Kk⁻¹` of `f(g⁻¹H)`.

See more: Lurie, Elliptic Cohomology III, Notation 3.2.7 (p. 61).
Catalogue: ht-def-orbit-category-3. -/
theorem dictionary_map_mk {H K : Subgroup G} (f : of H ⟶ of K) (g : G) :
    (RightOrbitCategory.toAction.map (dictionary.map f)).hom
        (_root_.Quotient.mk'' g : _root_.Quotient (QuotientGroup.rightRel H)) =
      (QuotientGroup.quotientRightRelEquivQuotientLeftRel K).symm
        ((OrbitCategory.toAction.map f).hom (QuotientGroup.mk g⁻¹ : G ⧸ H)) :=
  rfl

/-- The dictionary carries the `G`-map `α : G/H ⟶ G/K`, `α(gH) = gγK`, to the map
`H\G ⟶ K\G`, `Hg ↦ Kγ⁻¹g`.

See more: Lurie, Elliptic Cohomology III, Notation 3.2.7 (p. 61).
Catalogue: ht-def-orbit-category-3. -/
theorem dictionary_map_mk_of_eq {H K : Subgroup G} (α : of H ⟶ of K) (γ : G)
    (hα : ∀ g : G, (OrbitCategory.toAction.map α).hom (QuotientGroup.mk g : G ⧸ H) =
      (QuotientGroup.mk (g * γ) : G ⧸ K)) (g : G) :
    (RightOrbitCategory.toAction.map (dictionary.map α)).hom
        (_root_.Quotient.mk'' g : _root_.Quotient (QuotientGroup.rightRel H)) =
      (_root_.Quotient.mk'' (γ⁻¹ * g) : _root_.Quotient (QuotientGroup.rightRel K)) := by
  rw [dictionary_map_mk, hα g⁻¹]
  exact congrArg (_root_.Quotient.mk'' (s₁ := QuotientGroup.rightRel K))
    (show (g⁻¹ * γ)⁻¹ = γ⁻¹ * g by rw [mul_inv_rev, inv_inv])

/-- The natural isomorphism between `toAction` followed by `leftToRight` (left `G`-sets made right
by inversion) and `dictionary` followed by Lurie's inclusion `H ↦ H\G`; its components are the
isomorphisms `gH ↦ Hg⁻¹` of `cosetIso`.

See more: Lurie, Elliptic Cohomology III, Notation 3.2.7 (p. 61).
Catalogue: ht-def-orbit-category-3. -/
def toActionDictionaryIso :
    OrbitCategory.toAction ⋙ (leftToRight G).functor ≅
      dictionary ⋙ RightOrbitCategory.toAction :=
  NatIso.ofComponents (fun X ↦ cosetIso X) fun f ↦ by
    simp only [Functor.comp_obj, Functor.comp_map, RightOrbitCategory.toAction_map_homMk,
      Iso.hom_inv_id_assoc]

/-- The component of `toActionDictionaryIso` at `G/H` is `gH ↦ Hg⁻¹`.

See more: Lurie, Elliptic Cohomology III, Notation 3.2.7 (p. 61).
Catalogue: ht-def-orbit-category-3. -/
theorem toActionDictionaryIso_hom_app_mk (H : Subgroup G) (g : G) :
    ((toActionDictionaryIso (G := G)).hom.app (of H)).hom (QuotientGroup.mk g : G ⧸ H) =
      (_root_.Quotient.mk'' g⁻¹ : _root_.Quotient (QuotientGroup.rightRel H)) :=
  rfl

end CategoryTheory.OrbitCategory.FurtherChecks
