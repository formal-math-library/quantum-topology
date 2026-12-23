import Canon.Bridge.Proofs.FactorizationHomology.Beta.Components
import Canon.Bridge.Proofs.FactorizationHomology.Families.Morphisms
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.PlaneLifts
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pseudo
import Canon.Bridge.Proofs.FactorizationHomology.StandardAlgebra.StandardValues

/-!
# The components of families of unions of planes

A family of unions of planes gives the family of the finite sets of its planes, and a morphism of
such families the morphism that sends a plane to the plane containing its image.  Families of at
most three members with one plane each are sent to the standard objects.

* `FactorizationHomology.Bridge.DiskCover.index_eq_of_joined`: the map of planes is an invariant
  of the class of paths;
* `compOf`, `compMap`: the families of sets and their morphisms;
* `tagOf`, `tagMap`: the objects and morphisms of the completed category.
-/

universe w

open CategoryTheory Set InfinityCat OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

namespace DiskCover

variable {D D' : Surface.{w} false} (c : DiskCover D) (c' : DiskCover D')

/-- A member and the image of the origin in it. -/
theorem index_eq_iff (f : D ⟶ D') (a : Fin c.card) (b : Fin c'.card) :
    c.index c' f a = b ↔
      Surface.Hom.toContinuousMap (c.emb a ≫ f) (ModelDisk.ofPlane 0) ∈
        range (Surface.Hom.toContinuousMap (c'.emb b)) :=
  ⟨fun h => h ▸ c.range_subset_index c' f a (mem_range_self _),
    fun ⟨_, hq⟩ => c.index_eq_of_apply_eq c' f hq⟩

/-- The map of planes is locally constant. -/
theorem isLocallyConstant_index (a : Fin c.card) :
    IsLocallyConstant fun f : D ⟶ D' => c.index c' f a := by
  refine IsLocallyConstant.iff_isOpen_fiber.2 fun b => ?_
  have hev : Continuous fun f : D ⟶ D' => Surface.Hom.toContinuousMap (c.emb a ≫ f)
      (ModelDisk.ofPlane 0) :=
    (continuous_eval_const _).comp (continuous_subtype_val.comp
      (InfinityCat.continuous_precomp (Surface.continuous_comp.{w} false) (c.emb a) D'))
  convert hev.isOpen_preimage _ (c'.isClopen_range b).isOpen using 1
  exact Set.ext fun f => c.index_eq_iff c' f a b

/-- Morphisms joined by a path have one map of planes. -/
theorem index_eq_of_joined {f g : D ⟶ D'} (h : Joined f g) :
    c.index c' f = c.index c' g := by
  obtain ⟨γ⟩ := h
  funext a
  have := ((c.isLocallyConstant_index c' a).comp_continuous γ.continuous
    ).apply_eq_of_preconnectedSpace 0 1
  simpa using this

end DiskCover

/-! ### Families of sets -/

/-- The families of unions of planes. -/
abbrev PlaneFam : Type (w + 2) :=
  FamIn (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false)
    (Surface.IsDiskUnion false)

/-- A chosen cover of a member by planes. -/
def memberCover (X : PlaneFam.{w}) (i : Fin X.1.1) : DiskCover (X.1.2 i) :=
  (nonempty_diskCover (X.2 i)).some

/-- The sets of planes of the members. -/
def compOf (X : PlaneFam.{w}) : CompFam.{w} :=
  ⟨X.1.1, fun i => ULift.{w} (Fin (memberCover X i).card), fun _ => inferInstance⟩

variable {X Y Z : PlaneFam.{w}}

/-- The maps of planes of a morphism of families. -/
def compMap (f : X.1 ⟶ Y.1) : compOf X ⟶ compOf Y where
  index := Fam.Hom.index f
  map i j h x := ⟨(memberCover X i).index (memberCover Y j) (slot f h) x.down⟩

theorem compMap_id (X : PlaneFam.{w}) : compMap (𝟙 X.1) = 𝟙 (compOf X) :=
  CompFam.Hom.ext rfl fun i j hf _ x => by
    obtain rfl : i = j := Option.some_injective _ hf
    refine ULift.ext _ _ ?_
    change (memberCover X i).index (memberCover X i) (slot (𝟙 X.1) hf) x.down = x.down
    rw [slot_id hf, DiskCover.index_id]
    rfl

theorem compMap_comp (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1) :
    compMap (f ≫ g) = compMap f ≫ compMap g :=
  CompFam.Hom.ext (funext fun i => Fam.Hom.index_comp f g i) fun i l hf hg x => by
    obtain ⟨j, hj, hj'⟩ := CompFam.Hom.exists_of_bind_eq_some (X := compOf X) (Y := compOf Y) hg
    refine ULift.ext _ _ (Eq.trans ?_
      (congrArg ULift.down (CompFam.Hom.comp_map (compMap f) (compMap g) hg hj hj' x)).symm)
    change (memberCover X i).index (memberCover Z l) (slot (f ≫ g) hf) x.down = _
    rw [slot_comp f g hj hj' hf, DiskCover.index_comp _ (memberCover Y j)]
    rfl

/-- Morphisms of families joined by a path have one map of planes. -/
theorem compMap_eq_of_joined {f g : X.1 ⟶ Y.1} (h : Joined f g) : compMap f = compMap g := by
  obtain ⟨γ⟩ := h
  have hidx : ∀ t, Fam.Hom.index (γ t) = Fam.Hom.index f := fun t => by
    have := ((Fam.isLocallyConstant_hom_index X.1 Y.1).comp_continuous γ.continuous
      ).apply_eq_of_preconnectedSpace t 0
    simpa using this
  have h1 : Fam.Hom.index g = Fam.Hom.index f := by simpa using hidx 1
  refine CompFam.Hom.ext h1.symm fun i j hf hg x => ULift.ext _ _ ?_
  have hs : ∀ t, Fam.Hom.index (γ t) i = some j := fun t => (congrFun (hidx t) i).trans hf
  have hj : Joined (slot (γ 0) (hs 0)) (slot (γ 1) (hs 1)) :=
    ⟨⟨⟨fun t => slot (γ t) (hs t), continuous_slot γ.continuous hs⟩, rfl, rfl⟩⟩
  change (memberCover X i).index (memberCover Y j) (slot f hf) x.down =
    (memberCover X i).index (memberCover Y j) (slot g hg) x.down
  refine congrFun ((congrArg ((memberCover X i).index (memberCover Y j))
    (slot_congr γ.source (hs 0) hf)).symm.trans ?_) x.down
  exact ((memberCover X i).index_eq_of_joined (memberCover Y j) hj).trans
    (congrArg ((memberCover X i).index (memberCover Y j)) (slot_congr γ.target (hs 1) hg))

/-! ### Standard objects -/

/-- At most three members with one plane each. -/
def IsStandard (X : PlaneFam.{w}) : Prop :=
  X.1.1 < 4 ∧ ∀ i, (memberCover X i).card = 1

/-- The sets of planes of a standard family have one point each. -/
def standardIso (h : IsStandard X) : stdComp.{w} X.1.1 ≅ compOf X where
  hom := ⟨some, fun _ j _ _ => ⟨⟨0, by rw [h.2 j]; exact Nat.one_pos⟩⟩⟩
  inv := ⟨some, fun _ _ _ _ => PUnit.unit⟩
  hom_inv_id := CompFam.Hom.ext rfl fun _ _ _ _ _ => rfl
  inv_hom_id := CompFam.Hom.ext rfl fun i j _ hg x => by
    obtain rfl : i = j := Option.some_injective _ hg
    have : Subsingleton (Fin (memberCover X i).card) := by rw [h.2 i]; infer_instance
    exact ULift.ext _ _ (Subsingleton.elim _ _)

open scoped Classical in
/-- The object of a family in the completed category. -/
def tagOf (X : PlaneFam.{w}) : Tagged.{w} :=
  if h : IsStandard X then Sum.inr ⟨X.1.1, h.1⟩ else Sum.inl (compOf X)

theorem tagOf_of_isStandard (h : IsStandard X) : tagOf X = stdTag ⟨X.1.1, h.1⟩ :=
  dif_pos h

theorem tagOf_of_not_isStandard (h : ¬ IsStandard X) : tagOf X = Sum.inl (compOf X) :=
  dif_neg h

open scoped Classical in
/-- The sets of the object of a family. -/
def tagIso (X : PlaneFam.{w}) : tagComp (tagOf X) ≅ compOf X :=
  if h : IsStandard X then eqToIso (congrArg tagComp (tagOf_of_isStandard h)) ≪≫ standardIso h
  else eqToIso (congrArg tagComp (tagOf_of_not_isStandard h))

theorem index_eqToHom {A B : CompFam.{w}} (e : A = B) (i : Fin A.card) :
    (eqToHom e).index i = some (Fin.cast (congrArg CompFam.card e) i) := by
  subst e
  rfl

theorem card_tagOf (X : PlaneFam.{w}) : (tagComp (tagOf X)).card = X.1.1 := by
  by_cases h : IsStandard X
  · rw [tagOf_of_isStandard h]
    rfl
  · rw [tagOf_of_not_isStandard h]
    rfl

theorem index_tagIso_hom (X : PlaneFam.{w}) (i : Fin (tagComp (tagOf X)).card) :
    (tagIso X).hom.index i = some (Fin.cast (card_tagOf X) i) := by
  unfold tagIso
  split_ifs with h
  · change ((eqToHom (congrArg tagComp (tagOf_of_isStandard h))).index i).bind some = _
    rw [index_eqToHom]
    rfl
  · exact index_eqToHom (congrArg tagComp (tagOf_of_not_isStandard h)) i

theorem index_tagIso_inv (X : PlaneFam.{w}) (i : Fin X.1.1) :
    (tagIso X).inv.index i = some (Fin.cast (card_tagOf X).symm i) := by
  unfold tagIso
  split_ifs with h
  · change (some i).bind (eqToHom (congrArg tagComp (tagOf_of_isStandard h)).symm).index = _
    exact index_eqToHom (congrArg tagComp (tagOf_of_isStandard h)).symm i
  · exact index_eqToHom (congrArg tagComp (tagOf_of_not_isStandard h)).symm i

/-- The morphism of a morphism of families. -/
def tagMap (f : X.1 ⟶ Y.1) : tagOf X ⟶ tagOf Y :=
  InducedCategory.homMk ((tagIso X).hom ≫ compMap f ≫ (tagIso Y).inv)

theorem tagMap_id (X : PlaneFam.{w}) : tagMap (𝟙 X.1) = 𝟙 (tagOf X) :=
  InducedCategory.hom_ext (by
    change (tagIso X).hom ≫ compMap (𝟙 X.1) ≫ (tagIso X).inv = 𝟙 (tagComp (tagOf X))
    rw [compMap_id, Category.id_comp, Iso.hom_inv_id])

theorem tagMap_comp (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1) : tagMap (f ≫ g) = tagMap f ≫ tagMap g :=
  InducedCategory.hom_ext (by
    change _ = ((tagIso X).hom ≫ compMap f ≫ (tagIso Y).inv) ≫
      (tagIso Y).hom ≫ compMap g ≫ (tagIso Z).inv
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    change (tagIso X).hom ≫ compMap (f ≫ g) ≫ (tagIso Z).inv = _
    rw [compMap_comp, Category.assoc])

theorem tagMap_eq_of_joined {f g : X.1 ⟶ Y.1} (h : Joined f g) : tagMap f = tagMap g := by
  unfold tagMap
  rw [compMap_eq_of_joined h]

theorem index_tagMap (f : X.1 ⟶ Y.1) (i : Fin (tagComp (tagOf X)).card) :
    (tagMap f).hom.index i =
      (Fam.Hom.index f (Fin.cast (card_tagOf X) i)).map (Fin.cast (card_tagOf Y).symm) := by
  change ((tagIso X).hom.index i).bind (fun a => ((compMap f).index a).bind
    (tagIso Y).inv.index) = _
  refine (congrArg (Option.bind · _) (index_tagIso_hom X i)).trans ?_
  change (Fam.Hom.index f _).bind _ = _
  cases Fam.Hom.index f (Fin.cast (card_tagOf X) i) with
  | none => rfl
  | some j => exact index_tagIso_inv Y j

end FactorizationHomology.Bridge

end
