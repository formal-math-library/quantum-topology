import Canon.Lemmas.ComplementaryLemmas.FactorizationCategory.Witnesses.Unions

/-!
# The unit functor of a system of commutative monoids

A functor from the finite sets of points to commutative monoids gives a lax factorization category
over the subsets of the monoid of the empty set: its value at `S` is the infinity-category of
subsets of the monoid of `S`.  The functor of images in these monoids is a lax unital functor from
the constant factorization category, and the functor of preimages is right adjoint to it over the
morphisms that join disjoint sets.

## Main definitions and results

* `ComplementaryLemmas.ofMonoids`: the lax factorization category.
* `ComplementaryLemmas.unitFunctor` and `ComplementaryLemmas.unitRightAdjoint`
* `ComplementaryLemmas.isRelativeLeftAdjoint_unitRightAdjoint`
-/

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace ComplementaryLemmas

open OrderedDiagram

variable {P : Type}

/-- The morphism from a family of empty sets to a family. -/
def PointFamily.fromEmpty : PointFamily.index P ⋙ PointFamily.empty P ⟶ 𝟭 (PointFamily P) where
  app _ := ⟨some, fun _ => Finset.empty_subset _, fun _ _ _ => Finset.disjoint_empty_left _⟩
  naturality _ _ f := PointFamily.Hom.ext (funext fun i => Option.bind_fun_some (f.map i))

variable (A : Finset P ⥤ CommMonCat.{0})

/-- The presentable infinity-category of subsets of the monoid of the empty set. -/
abbrev monoidBase : PresentableBase.{0, 0} :=
  baseOfPresentable (monoidSubsets A) (monoidSubsets_proj A) (isCoCartesianEdge_monoidSubsets A)

/-- The lax factorization category of the subsets of a system of commutative monoids. -/
def ofMonoids : LaxFactorizationCategory P (monoidBase A) :=
  ofPresentable (monoidSubsets A) (monoidSubsets_proj A) (isCoCartesianEdge_monoidSubsets A)

/-- Its infinity-categories are those of subsets. -/
theorem toPresentable_ofMonoids :
    (ofMonoids A).toPresentable = setsMap (monoidFamilies A) ≫ PowerSets.map :=
  toPresentable_ofPresentable _ _ _

/-- The constant factorization category at the subsets of the monoid of the empty set. -/
theorem toPresentable_vect : (LaxFactorizationCategory.vect P (monoidBase A)).toPresentable =
    setsMap ((PointFamily.index P ⋙ PointFamily.empty P) ⋙ monoidFamilies A) ≫
      PowerSets.map := by
  have h := (ofMonoids A).toPresentable_empty
  rw [toPresentable_ofMonoids] at h
  exact congrArg (SSet.uliftFunctor.{1, 0}.map (PointFamily.toNFin P) ≫ ·) h.symm

/-- The images of subsets of the monoid of the empty set. -/
def unitImages : LaxMap
    (((PointFamily.index P ⋙ PointFamily.empty P) ⋙ monoidFamilies A) ⋙ subsetsOrder)
    (monoidFamilies A ⋙ subsetsOrder) :=
  LaxMap.ofNatTrans (Functor.whiskerRight PointFamily.fromEmpty (monoidFamilies A ⋙ subsetsOrder))

/-- The map from the monoid of the empty set. -/
def unitHom (S : Finset P) : A.obj ∅ →* A.obj S :=
  (A.map (homOfLE (Finset.empty_subset S))).hom

/-- The images are formed for each member of a family. -/
theorem unitImages_app (S : PointFamily P) (s : (((PointFamily.index P ⋙ PointFamily.empty P) ⋙
    monoidFamilies A) ⋙ subsetsOrder).obj S) (c : Fin S.card) :
    (show Set (A.obj (S.set c)) from (unitImages A).app S s c) =
      unitHom A (S.set c) '' (show Set (A.obj ∅) from s c) := by
  have key (x : ∀ i : Fin S.card, some i = some c → A.obj ∅) :
      (show A.obj (S.set c) from ((monoidFamilies A).map (PointFamily.fromEmpty.app S)).map c x) =
        unitHom A (S.set c) (x c rfl) :=
    (Finset.prod_eq_single c (fun i _ hne => dif_neg fun h => hne (Option.some.inj h))
      fun h => absurd (Finset.mem_univ c) h).trans (dif_pos rfl)
  refine Set.ext fun m => ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x c rfl, hx c rfl, (key x).symm⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨fun _ _ => a, fun i hi => ?_, key _⟩
    obtain rfl := Option.some.inj hi
    exact ha

/-- Preimages of subsets in the monoid of the empty set are right adjoint to images. -/
theorem gc_unitImages (S : PointFamily P) : GaloisConnection ((unitImages A).app S)
    fun t (c : Fin S.card) => unitHom A (S.set c) ⁻¹' (show Set (A.obj (S.set c)) from t c) :=
  fun s _ => forall_congr' fun c : Fin S.card =>
    (unitImages_app A S s c ▸ Set.image_subset_iff :
      (show Set (A.obj (S.set c)) from (unitImages A).app S s c) ⊆ _ ↔ _)

/-- The preimages of subsets in the monoid of the empty set. -/
def unitPreimages : LaxMap (monoidFamilies A ⋙ subsetsOrder)
    (((PointFamily.index P ⋙ PointFamily.empty P) ⋙ monoidFamilies A) ⋙ subsetsOrder) :=
  LaxMap.ofRightAdjoints (LaxMap.map_ofNatTrans _) (gc_unitImages A)

/-- Preimages have a further right adjoint. -/
theorem gc_unitPreimages (S : PointFamily P) : GaloisConnection ((unitPreimages A).app S)
    fun s (c : Fin S.card) => Set.kernImage (unitHom A (S.set c)) (show Set (A.obj ∅) from s c) :=
  fun _ _ => forall_congr' fun _ => Set.preimage_kernImage _ _

/-- Nothing happens at families of empty sets. -/
theorem unitHom_empty : unitHom A ∅ = MonoidHom.id (A.obj ∅) :=
  congrArg CommMonCat.Hom.hom (A.map_id ∅)

open LaxFactorizationCategory in
/-- **The unit functor** of the factorization category of a system of commutative monoids: at a
finite set it takes a set of elements of the monoid of the empty set to its image. -/
def unitFunctor : LaxUnitalFunctor (vect P (monoidBase A)) (ofMonoids A) where
  toMap := ofLaxMap (toPresentable_vect A) (toPresentable_ofMonoids A) (unitImages A)
  toMap_proj := ofLaxMap_proj _ _ _
  isCoCartesianEdge := isCoCartesianEdge_ofLaxMap _ _ _ fun f _ => LaxMap.map_ofNatTrans _ f
  toMap_base := base_ofLaxMap _ _ _ fun n s => congrArg (Sigma.mk _) (funext fun c => by
    refine Eq.trans ?_ (unitImages_app A ((PointFamily.empty P).obj n) s c).symm
    change _ = unitHom A ∅ '' _
    rw [unitHom_empty]
    exact (Set.image_id _).symm)
  preservesSmallColimits S := preservesSmallColimits_ofLaxMap _ _ _ _ (gc_unitImages A _)

section RightAdjoint

open LaxFactorizationCategory

/-- The functor of preimages in the monoid of the empty set. -/
def unitRightAdjoint : ((ofMonoids A).unions : SSet.{0}) ⟶ (vect P (monoidBase A)).unions :=
  restrictUnions (ofLaxMap (toPresentable_ofMonoids A) (toPresentable_vect A) (unitPreimages A))
    (ofLaxMap_proj _ _ _)

/-- It lies over the families of finite sets. -/
theorem unitRightAdjoint_proj : unitRightAdjoint A ≫ (vect P (monoidBase A)).unions.ι ≫
    (vect P (monoidBase A)).proj = (ofMonoids A).unions.ι ≫ (ofMonoids A).proj :=
  restrictUnions_proj _ _

/-- It is the identity on the base. -/
theorem base_unitRightAdjoint :
    Subcomplex.lift (ofMonoids A).base (ofMonoids A).range_base_le ≫ unitRightAdjoint A =
      Subcomplex.lift (vect P (monoidBase A)).base (vect P (monoidBase A)).range_base_le := by
  rw [← cancel_mono (vect P (monoidBase A)).unions.ι, Category.assoc, unitRightAdjoint,
    restrictUnions, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, Subcomplex.lift_ι]
  refine base_ofLaxMap _ _ _ fun n s => congrArg (Sigma.mk _) (funext fun c => ?_)
  change _ = unitHom A ∅ ⁻¹' _
  rw [unitHom_empty]
  rfl

/-- It preserves unions of subsets. -/
theorem preservesSmallColimits_unitRightAdjoint (S : Finset P) : PreservesSmallColimits.{0}
    (unionsApp (unitRightAdjoint A) (unitRightAdjoint_proj A) S).hom := by
  have h := preservesSmallColimits_ofLaxMap (toPresentable_ofMonoids A) (toPresentable_vect A) _ _
    (gc_unitPreimages A (PointFamily.single S))
  rwa [← unionsApp_restrictUnions] at h

/-- **The functor of preimages is right adjoint to the unit functor**, over the families of finite
sets. -/
theorem isRelativeLeftAdjoint_unitRightAdjoint : IsRelativeLeftAdjoint
    (C := ⟨(vect P (monoidBase A)).unions, inferInstance⟩)
    (D := ⟨(ofMonoids A).unions, inferInstance⟩)
    ((vect P (monoidBase A)).unions.ι ≫ (vect P (monoidBase A)).proj)
    ((ofMonoids A).unions.ι ≫ (ofMonoids A).proj) (ObjectProperty.homMk (unitRightAdjoint A))
    (ObjectProperty.homMk (unitFunctor A).toFactorizationFunctor.toMap) := by
  rw [toFactorizationFunctor_toMap]
  exact isRelativeLeftAdjoint_ofLaxMap _ _ (gc_unitImages A) fun f => LaxMap.map_ofNatTrans _ f

end RightAdjoint

end ComplementaryLemmas

end
