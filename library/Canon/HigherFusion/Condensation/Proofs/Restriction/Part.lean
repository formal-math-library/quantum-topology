import Canon.HigherFusion.Condensation.Proofs.FullSub.EssentialImage
import Canon.HigherFusion.Condensation.Proofs.Locality.InclusionMono
import Canon.HigherFusion.Condensation.Proofs.Presheaves.SliceNaturality
import Canon.HigherFusion.Condensation.Proofs.Presheaves.Yoneda
import Canon.HigherFusion.Condensation.Proofs.Restriction.Pairs

/-!
# Parts of families over a full subobject

The part over a full subobject of a diagram over `T` consists of its simplices whose objects lie
over the chosen components. Morphisms over `T` restrict to parts, so a family over `T` acts on the
family of parts, also when these are read over `T`, compatibly with their inclusions. The part of
the slice at a chosen object is the slice of the full subobject, so its inclusion restricts
trivially over every right fibration.

## Main definitions

* `HigherFusion.Condensation.part S x` with its inclusion `partι S x`.
* `HigherFusion.Condensation.mapsAlongLevels.push h x y`, `mapsAlongLevels.restrict S x y`.
* `HigherFusion.Condensation.FamilyAction.self x`, `FamilyAction.push`, `FamilyAction.parts S x`.
* `HigherFusion.Condensation.slicePartIso T S w hw`.

## Main results

* `HigherFusion.Condensation.IsRightFibration.restrictsTrivially_partι_whiskerRight`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace HigherFusion.Condensation

open Canon HigherCat HigherCat.NUpleSimplicialSpace

section FullSub

variable {N : ℕ} {X : NUpleSimplicialSpace.{u} N} (S : Set (SSet.π₀ (X.obj (op (zeroIndex N)))))

/-- The objects of a full subobject lie in the chosen components. -/
theorem π₀_mk_objMap_fullSubι_mem (b : (fullSub X S).Obj) :
    SSet.π₀.mk (objMap (fullSubι X S) b) ∈ S := by
  have h := b.2 (𝟙 _)
  rw [op_id, X.map_id] at h
  exact mem_componentsSubcomplex_zero.1 h

end FullSub

/-- Two composable squares give one for the composite along a diagonal. -/
theorem lift_snd_comp_of_squares {V : Type*} [Category V] [CartesianMonoidalCategory V]
    {X x y z x' y' z' : V} {f : x ⊗ X ⟶ y} {g : y ⊗ X ⟶ z} {f' : x' ⊗ X ⟶ y'} {g' : y' ⊗ X ⟶ z'}
    (a : x' ⟶ x) (b : y' ⟶ y) {c : z' ⟶ z} (hf : f' ≫ b = a ▷ X ≫ f)
    (hg : g' ≫ c = b ▷ X ≫ g) :
    a ▷ X ≫ lift f (snd x X) ≫ g = (lift f' (snd x' X) ≫ g') ≫ c := by
  rw [Category.assoc, hg, ← Category.assoc (lift f' _), CartesianMonoidalCategory.lift_whiskerRight,
    hf, ← Category.assoc, CartesianMonoidalCategory.comp_lift,
    CartesianMonoidalCategory.whiskerRight_snd]

variable {n : ℕ} {B B' T : MultiSimplicialSpace.{u} (n + 1)}

namespace mapsAlongLevels

/-- The maps over a base as maps over a further one. -/
def pushAlong (h : B ⟶ B') (x y : Over B) :
    mapsAlong x y ⟶ mapsAlong ((Over.map h).obj x) ((Over.map h).obj y) where
  app X := ↾fun f => ⟨f.1, by
    change f.1 ≫ y.hom ≫ h = fst _ _ ≫ x.hom ≫ h
    rw [← Category.assoc, f.2, Category.assoc]⟩
  naturality _ _ _ := by
    ext f
    rfl

/-- Morphisms over a base as morphisms over a further one. -/
def push (h : B ⟶ B') (x y : Over B) :
    mapsAlongLevels x y ⟶ mapsAlongLevels ((Over.map h).obj x) ((Over.map h).obj y) :=
  Functor.curry.map (Functor.whiskerLeft _ (Functor.whiskerLeft _ (pushAlong h x y)))

/-- Pushing keeps identities. -/
theorem id_push (h : B ⟶ B') (x : Over B) :
    id x ≫ push h x x = id ((Over.map h).obj x) :=
  rfl

/-- Pushing keeps composites. -/
theorem comp_push (h : B ⟶ B') (x y z : Over B) :
    comp x y z ≫ push h x z = (push h x y ⊗ₘ push h y z) ≫ comp _ _ _ :=
  rfl

end mapsAlongLevels

variable (S : Set (SSet.π₀ (T.obj (op (zeroIndex (n + 1))))))

/-- The components of objects lying over the chosen ones. -/
abbrev partSet (x : Over T) : Set (SSet.π₀ (x.left.obj (op (zeroIndex (n + 1))))) :=
  SSet.mapπ₀ (x.hom.app (op (zeroIndex (n + 1)))) ⁻¹' S

/-- Objects over the chosen components go into them. -/
theorem partSet_le (x : Over T) (a : NUpleSimplicialSpace.Obj (n := n + 1) x.left)
    (h : SSet.π₀.mk a ∈ partSet S x) : SSet.π₀.mk (objMap x.hom a) ∈ S := by
  rwa [Set.mem_preimage, SSet.mapπ₀_mk] at h

/-- The part over the full subobject. -/
def part (x : Over T) : Over (fullSub T S : MultiSimplicialSpace.{u} (n + 1)) :=
  Over.mk (Y := fullSub x.left (partSet S x))
    (fullSubMap x.hom (partSet_le S x))

/-- The inclusion of the part, over `T`. -/
def partι (x : Over T) : (Over.map (fullSubι T S)).obj (part S x) ⟶ x :=
  Over.homMk (fullSubι x.left (partSet S x)) (fullSubMap_comp_fullSubι x.hom (partSet_le S x)).symm

instance mono_partι_left (x : Over T) : Mono (partι S x).left :=
  mono_fullSubι (x.left : NUpleSimplicialSpace.{u} (n + 1)) (partSet S x)

/-- The inclusion of the part lies over that of the full subobject. -/
theorem part_hom_fullSubι (x : Over T) :
    (part S x).hom ≫ fullSubι T S = (partι S x).left ≫ x.hom :=
  fullSubMap_comp_fullSubι x.hom (partSet_le S x)

/-- A map over `T` out of a product, restricted to the parts: it exists. -/
theorem exists_restrictAlong {x y : Over T} {X : MultiSimplicialSpace.{u} (n + 1)}
    (f : (mapsAlong x y).obj (op X)) : ∃ g : (part S x).left ⊗ X ⟶ (part S y).left,
      g ≫ (partι S y).left = (partι S x).left ▷ X ≫ f.1 := by
  refine exists_comp_fullSubι y.left (partSet S y) ((partι S x).left ▷ X ≫ f.1) fun m => ?_
  have e : ((partι S x).left ▷ X ≫ f.1) ≫ y.hom =
      fst _ _ ≫ fullSubι x.left (partSet S x) ≫ x.hom := by
    rw [Category.assoc, f.2, CartesianMonoidalCategory.whiskerRight_fst_assoc]
    rfl
  change SSet.mapπ₀ _ _ ∈ S
  rw [SSet.mapπ₀_mk]
  have h := π₀_mk_objMap_fullSubι_mem (partSet S x) (objMap (fst _ _) m)
  rw [Set.mem_preimage, SSet.mapπ₀_mk] at h
  exact (congrArg (fun t => SSet.π₀.mk (objMap t m) ∈ S) e).mpr h

namespace mapsAlongLevels

/-- The maps over `T`, restricted to the parts. -/
noncomputable def restrictAlong (x y : Over T) :
    mapsAlong x y ⟶ mapsAlong (part S x) (part S y) where
  app X := ↾fun f => ⟨(exists_restrictAlong S f).choose, by
    rw [← cancel_mono (fullSubι T S), Category.assoc, Category.assoc,
      part_hom_fullSubι, part_hom_fullSubι,
      ← Category.assoc, (exists_restrictAlong S f).choose_spec, Category.assoc, f.2,
      CartesianMonoidalCategory.whiskerRight_fst_assoc]
    rfl⟩
  naturality X X' φ := by
    ext f
    refine Subtype.ext ?_
    change (exists_restrictAlong S ((mapsAlong x y).map φ f)).choose =
      (part S x).left ◁ φ.unop ≫ (exists_restrictAlong S f).choose
    rw [← cancel_mono (partι S y).left, Category.assoc,
      (exists_restrictAlong S f).choose_spec,
      (exists_restrictAlong S ((mapsAlong x y).map φ f)).choose_spec]
    exact (whisker_exchange_assoc _ _ _).symm

/-- A restricted map agrees with the given one on the part. -/
theorem restrictAlong_partι (x y : Over T) {X : (MultiSimplicialSpace.{u} (n + 1))ᵒᵖ}
    (f : (mapsAlong x y).obj X) :
    ((restrictAlong S x y).app X f).1 ≫ (partι S y).left =
      (partι S x).left ▷ X.unop ≫ f.1 :=
  (exists_restrictAlong S f).choose_spec

/-- Morphisms over `T`, restricted to the parts. -/
noncomputable def restrict (x y : Over T) :
    mapsAlongLevels x y ⟶ mapsAlongLevels (part S x) (part S y) :=
  Functor.curry.map (Functor.whiskerLeft _ (Functor.whiskerLeft _ (restrictAlong S x y)))

/-- Restriction keeps identities. -/
theorem id_restrict (x : Over T) : id x ≫ restrict S x x = id (part S x) := by
  ext k l p
  refine Subtype.ext ((cancel_mono (partι S x).left).1 ?_)
  refine (restrictAlong_partι S x x _).trans ?_
  exact CartesianMonoidalCategory.whiskerRight_fst _ _

/-- Restriction keeps composites. -/
theorem comp_restrict (x y z : Over T) :
    comp x y z ≫ restrict S x z = (restrict S x y ⊗ₘ restrict S y z) ≫ comp _ _ _ := by
  ext k l ⟨f, g⟩
  refine Subtype.ext ((cancel_mono (partι S z).left).1 ?_)
  refine (restrictAlong_partι S x z _).trans ?_
  exact lift_snd_comp_of_squares _ (partι S y).left (restrictAlong_partι S x y f)
    (restrictAlong_partι S y z g)

end mapsAlongLevels

namespace FamilyAction

variable {C : Type u} [EnrichedCategory (NUpleSimplicialSpace.{u} n) C]

/-- A family acts on itself. -/
noncomputable def self {ι : Type u} (x : ι → Over B) :
    FamilyAction (FamilyOver x) (fun i => x i) where
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := by
    rw [Category.comp_id, id_tensorHom_id]
    exact (Category.id_comp _).symm

/-- An action over a base as an action over a further one. -/
noncomputable def push {x : C → Over B} (φ : FamilyAction C x) (h : B ⟶ B') :
    FamilyAction C (fun i => (Over.map h).obj (x i)) where
  map i j := φ.map i j ≫ mapsAlongLevels.push h (x i) (x j)
  map_id i := by rw [← Category.assoc, φ.map_id, mapsAlongLevels.id_push]
  map_comp i j l := by
    rw [← Category.assoc, φ.map_comp, Category.assoc, mapsAlongLevels.comp_push,
      ← Category.assoc, tensorHom_comp_tensorHom]

/-- A family over `T` acts on the family of its parts. -/
noncomputable def parts {ι : Type u} (x : ι → Over T) :
    FamilyAction (FamilyOver x) (fun i => part S (x i)) where
  map i j := mapsAlongLevels.restrict S (x i) (x j)
  map_id i := mapsAlongLevels.id_restrict S (x i)
  map_comp i j l := mapsAlongLevels.comp_restrict S (x i) (x j) (x l)

end FamilyAction

section Slice

variable (w : (T.obj (op fun _ => ⦋0⦌)) _⦋0⦌) (hw : SSet.π₀.mk w ∈ S)

/-- An object of a chosen component, as an object of the full subobject. -/
def fullSubPoint : ((fullSub T S).obj (op fun _ => ⦋0⦌)) _⦋0⦌ :=
  ⟨w, fun v => mem_componentsSubcomplex_zero.2 (by
    rw [hom_zeroIndex_ext v (𝟙 _), op_id, T.map_id]
    exact hw)⟩

include hw

/-- A simplex of the part of a slice has all objects in the chosen components. -/
theorem mem_fullSubLevel_of_slice {K : MultiSimplex (n + 1)} {L : SimplexCategoryᵒᵖ}
    (σ : ((part S (sliceOver T w)).left.obj (op K)).obj L) :
    σ.1.1 ∈ (fullSubLevel T S (shiftFirst.obj K)).obj L := fun v i => by
  by_cases hv : LandsOnTop v
  · refine (congrArg (fun t => SSet.π₀.mk t ∈ S) ?_).mpr hw
    refine (congrArg ((T.obj _).map _) (σ.1.2 _ v hv)).trans
      ((degenerateAt_simplexMap T w _ _).trans ?_)
    refine (congrArg (fun g => (T.obj _).map g _) (Quiver.Hom.unop_inj
      (Subsingleton.elim _ _ : _ = 𝟙 (⦋0⦌ : SimplexCategory)))).trans
      ((ConcreteCategory.congr_hom ((T.obj _).map_id _) _).trans ?_)
    refine (congrArg (fun g => (T.map g).app (op ⦋0⦌) w) (Quiver.Hom.unop_inj
      (funext fun _ => Subsingleton.elim _ _) : _ = 𝟙 _)).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (T.map_id _) _) w
  · obtain ⟨j, hj⟩ : ∃ j : Fin ((K 0).len + 1), (v 0).toOrderHom 0 = j.castSucc := by
      refine ⟨((v 0).toOrderHom 0).castPred fun h => hv fun i => ?_,
        (Fin.castSucc_castPred _ _).symm⟩
      rw [Subsingleton.elim (α := Fin 1) i 0, h]
      rfl
    let v' : zeroIndex (n + 1) ⟶ K :=
      Fin.cases (SimplexCategory.const ⦋0⦌ (K 0) j) fun i => v i.succ
    have e : v = v' ≫ frontFirst K := funext fun a => by
      induction a using Fin.cases with
      | zero =>
        exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
          rw [Subsingleton.elim (α := Fin 1) i 0]
          exact hj))
      | succ a => exact (Category.comp_id _).symm
    have h := σ.2 v' i
    rw [Set.mem_preimage, SSet.mapπ₀_mk] at h
    refine (congrArg (fun t => SSet.π₀.mk t ∈ S) ?_).mp h
    rw [e]
    have hn : ∀ {p : SimplexCategoryᵒᵖ} (θ : L ⟶ p) (τ : ((slice T w).obj (op _)).obj L),
        ((sliceProj T w).app (op (zeroIndex (n + 1)))).app p
          (((slice T w).obj _).map θ τ) = (T.obj _).map θ
            (((sliceProj T w).app (op (zeroIndex (n + 1)))).app L τ) := fun θ τ =>
      NatTrans.naturality_apply ((sliceProj T w).app _) θ τ
    refine (hn _ _).trans (congrArg ((T.obj _).map _) ?_)
    exact congrArg (fun t => t.app L σ.1) ((sliceProj T w).naturality v'.op) |>.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (T.map_comp (frontFirst K).op v'.op) L) σ.1.1).symm

/-- The simplices of the part of the slice, in the slice of the full subobject. -/
def slicePartInv : (part S (sliceOver T w)).left ⟶ slice (fullSub T S) (fullSubPoint S w hw) where
  app _ :=
    { app := fun _ => ↾fun σ => ⟨⟨σ.1.1, mem_fullSubLevel_of_slice S w hw σ⟩,
        fun c g hg => Subtype.ext (σ.1.2 c g hg)⟩
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- The slice of the full subobject goes into the part of the slice. -/
theorem sliceMapTo_mem
    (m : NUpleSimplicialSpace.Obj (n := n + 1) (slice (fullSub T S) (fullSubPoint S w hw))) :
    SSet.π₀.mk (objMap (sliceMapTo (fullSubι T S) (y := fullSubPoint S w hw) (y' := w) rfl) m) ∈
      partSet S (sliceOver T w) := by
  change SSet.mapπ₀ _ _ ∈ S
  rw [SSet.mapπ₀_mk]
  exact (congrArg (fun t => SSet.π₀.mk (objMap t m) ∈ S)
    (sliceMapTo_sliceProj (fullSubι T S) (y := fullSubPoint S w hw) (y' := w) rfl)).mpr
    (π₀_mk_objMap_fullSubι_mem S (objMap (sliceProj _ _) m))

/-- The slice of the full subobject, into the part of the slice. -/
noncomputable def slicePartHom :
    slice (fullSub T S) (fullSubPoint S w hw) ⟶ (part S (sliceOver T w)).left :=
  (exists_comp_fullSubι (slice T w) (partSet S (sliceOver T w))
    (sliceMapTo (fullSubι T S) (y := fullSubPoint S w hw) (y' := w) rfl)
    (sliceMapTo_mem S w hw)).choose

/-- Followed by the inclusion it is the map of slices. -/
theorem slicePartHom_partι : slicePartHom S w hw ≫ (partι S (sliceOver T w)).left =
    sliceMapTo (fullSubι T S) (y := fullSubPoint S w hw) (y' := w) rfl :=
  (exists_comp_fullSubι (slice T w) (partSet S (sliceOver T w))
    (sliceMapTo (fullSubι T S) (y := fullSubPoint S w hw) (y' := w) rfl)
    (sliceMapTo_mem S w hw)).choose_spec

/-- **The part of a slice at a chosen object is the slice of the full subobject.** -/
noncomputable def slicePartIso :
    slice (fullSub T S) (fullSubPoint S w hw) ≅ (part S (sliceOver T w)).left where
  hom := slicePartHom S w hw
  inv := slicePartInv S w hw
  hom_inv_id := by
    ext k m σ
    refine Subtype.ext (Subtype.ext ?_)
    exact congrArg (fun t : slice (fullSub T S) (fullSubPoint S w hw) ⟶ slice T w =>
      ((t.app k).app m σ).1) (slicePartHom_partι S w hw)
  inv_hom_id := by
    rw [← cancel_mono (partι S (sliceOver T w)).left, Category.assoc, slicePartHom_partι,
      Category.id_comp]
    ext k m σ
    rfl

/-- The comparison lies over the full subobject. -/
theorem slicePartIso_hom_part :
    (slicePartIso S w hw).hom ≫ (part S (sliceOver T w)).hom =
      sliceProj (fullSub T S) (fullSubPoint S w hw) := by
  rw [← cancel_mono (fullSubι T S), Category.assoc,
    part_hom_fullSubι,
    ← Category.assoc]
  exact (congrArg (· ≫ _) (slicePartHom_partι S w hw)).trans (sliceMapTo_sliceProj _ rfl)

include hw

/-- **Trivial restriction at chosen objects.** Over a right fibration restriction along the part
of a slice at a chosen object, times any diagram, is trivial. -/
theorem IsRightFibration.restrictsTrivially_partι_whiskerRight
    {E : MultiSimplicialSpace.{u} (n + 1)}
    {p : E ⟶ B} (hp : IsRightFibration p) (hB : IsInjectivelyFibrant B)
    (R : MultiSimplicialSpace.{u} (n + 1)) :
    RestrictsTrivially p ((partι S (sliceOver T w)).left ▷ R) := by
  have : Mono ((partι S (sliceOver T w)).left ▷ R) := by
    have : ∀ K, Mono (((partι S (sliceOver T w)).left ▷ R).app K) := fun K => by
      have : ∀ m, Mono ((((partι S (sliceOver T w)).left ▷ R).app K).app m) := fun m =>
        (mono_iff_injective _).2 fun a b h => Prod.ext
          (Subtype.ext (congrArg Prod.fst h :)) (congrArg Prod.snd h :)
      exact NatTrans.mono_of_mono_app _
    exact NatTrans.mono_of_mono_app _
  let e := whiskerRightIso (slicePartIso S w hw) R
  refine RestrictsTrivially.of_comp hp.isInjectiveFibration hB
    (f := slicePoint (fullSub T S) (fullSubPoint S w hw) ▷ R ≫ e.hom) ?_ ?_
  · exact (hp.restrictsTrivially_slicePoint_whiskerRight hB _ R).comp
      (RestrictsTrivially.of_levelwise hp.isInjectiveFibration
        fun c => IsWeakEquivalence.of_isIso (e.hom.app c))
  · have h : (slicePoint (fullSub T S) (fullSubPoint S w hw) ▷ R ≫ e.hom) ≫
        (partι S (sliceOver T w)).left ▷ R = slicePoint T w ▷ R := by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (comp_whiskerRight _ _ _).symm).trans
        ((comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ R) ?_)))
      refine (congrArg (slicePoint _ _ ≫ ·) (slicePartHom_partι S w hw)).trans ?_
      ext k m a
      exact Subtype.ext (app_degenerateAt (fullSubι T S) rfl _ m)
    rw [h]
    exact hp.restrictsTrivially_slicePoint_whiskerRight hB w R

end Slice

end HigherFusion.Condensation
