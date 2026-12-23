/-
Tests for fiberwise geometric structures, their local objects and their weak equivalences.
-/
import Canon.Geometry.Manifold.Bordism.Local.GeometricStructure
import Canon.Geometry.Manifold.StructuredManifold.EnrichedFamilySite.Sanity
import Canon.Lemmas.Manifold.StructuredOverlap
import Canon.Lemmas.Manifold.StructuredPlane
import Canon.Lemmas.Manifold.StructuredSiteComparison
import Canon.Lemmas.SimplicialPresheaf.SheafDescent
import Canon.Lemmas.SSet.KanHomotopy

/-!
# Tests for fiberwise geometric structures

* The structure with one point over the families with empty total space and none over the others
  is local (`isLocal_emptyTotal`), and so is every sheaf of sets made levelwise discrete
  (`isLocal_disc_of_isSheafFor`).
* The smooth maps of the total spaces into a fixed manifold are a local structure
  (`isLocal_mapsTo`), with different points over the plane (`mapsTo_plane_ne`).
* The structure without points is injectively fibrant and is not local
  (`injectiveFibrations_noPoints`, `not_isLocal_noPoints`): over the empty part of the plane it
  has no point, while descent along the empty cover asks for exactly one.
* The Čech augmentations of covering families are weak equivalences
  (`weakEquivalences_cechNerveAugmentation`), and so are isomorphisms and composites.
* The map from the structure without points to the one represented by a family is a weak
  equivalence for the empty part of the plane (`weakEquivalences_fromEmpty_emptyOverPoint`),
  although it is none objectwise (`not_injectiveWeakEquivalences_fromEmpty`), and it is not one
  for the plane over the point (`not_weakEquivalences_fromEmpty_planeOverPoint`).
* There is a geometric structure that receives at most one map from every other and is neither
  terminal nor initial (`exists_subterminal`).
* Every site has an embedding of the cartesian spaces (`cartesianEmbedding`), any two are isomorphic
  and give isomorphic smooth sets of morphisms (`cartesianEmbedding_unique`); every embedding is
  faithful and none is constant.
* The morphisms of families give constant `L`-points, compatibly with identities, composition and
  restriction, faithfully where `L` has points, and all the points if `L` is terminal
  (`toBarPoint_bijective`). The translations of the plane along a line of parameters are a point
  that is not constant (`exists_barPoint_not_constant`), constant maps of the plane are no points
  (`barPoint_total_ne_const`), and the plane has no point into its empty part.
* The points are those of `Manifold.StructuredSite.fembBar`, the other presentation of the enriched
  site (`isPoint_iff_exists_point`).
-/

namespace StructuredManifoldSite.GeometricStructureSanity

open CategoryTheory Limits Opposite Simplicial DiscretePresheaf SimplicialPresheaf
open scoped Manifold ContDiff
open StructuredManifoldSite.Sanity SmallSmoothManifoldCat.Sanity
open Manifold.StructuredSite.EnrichedFamilySiteTest (planeShift planeShiftIso pt_lift_apply)

noncomputable section

variable {S : StructuredManifoldSite} {d : ℕ}

/-- The presheaf of sets with one element over the families with empty total space and none over
the others. -/
def emptyTotalSet (S : StructuredManifoldSite) (d : ℕ) : (S.FEmb d)ᵒᵖ ⥤ Type where
  obj X := PLift (IsEmpty (S.reduction.obj X.unop.arrow.left))
  map f := ↾fun h => ⟨⟨fun y => h.down.false (S.reduction.map f.unop.hom.hom.left y)⟩⟩
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- The presheaf of sets without elements. -/
abbrev noPointsSet (S : StructuredManifoldSite) (d : ℕ) : (S.FEmb d)ᵒᵖ ⥤ Type :=
  (Functor.const _).obj PEmpty

/-- The unique map from the structure without points to a geometric structure. -/
def elimEmpty (F : S.GeometricStructure d) : discFunctor (noPointsSet S d) ⟶ F where
  app _ :=
    { app := fun _ => ↾fun e => PEmpty.elim e
      naturality := fun _ _ _ => by ext e; exact PEmpty.elim e }
  naturality _ _ _ := by ext _ e; exact PEmpty.elim e

/-- The map from the structure without points to the one represented by a family. -/
abbrev fromEmpty (X : S.FEmb d) :
    discFunctor (noPointsSet S d) ⟶ yoneda.obj X ⋙ Functor.const SimplexCategoryᵒᵖ :=
  elimEmpty _

/-- The empty part of the plane, as a family over the point. -/
def emptyOverPoint : manSite.FEmb 2 :=
  ⟨⟨Arrow.mk (subIncl planeMan ⊥ ≫ planeToPoint),
    ⟨generate_mem_topology _ (fun _ _ h => h.1) fun x => ((subDiffeo planeMan ⊥ x).2).elim,
      ⟨0, point_isDiffeomorphicEuclidean_zero⟩⟩⟩⟩

/-- The empty family covers the empty part of the plane. -/
theorem bot_mem_precoverage_emptyOverPoint :
    (⊥ : Presieve emptyOverPoint) ∈ (FEmb.precoverage manSite 2).coverings emptyOverPoint :=
  ⟨fun _ _ h => h.elim, generate_mem_topology _
    (fun _ _ h => by obtain ⟨h⟩ := h; exact h.elim) fun x => ((subDiffeo planeMan ⊥ x).2).elim⟩

/-- A geometric structure pulls back along the morphisms of families, contravariantly. -/
theorem geometricStructure_map_comp (F : S.GeometricStructure d) {X Y Z : S.FEmb d} (f : X ⟶ Y)
    (g : Y ⟶ Z) : F.map (f ≫ g).op = F.map g.op ≫ F.map f.op :=
  F.map_comp g.op f.op

/-- The structure represented by a family has as simplices over another one, in every degree,
the morphisms between the two. -/
theorem geometricStructure_representable (X Y : S.FEmb d) (n : SimplexCategoryᵒᵖ) :
    ((yoneda.obj X ⋙ Functor.const SimplexCategoryᵒᵖ : S.GeometricStructure d).obj (op Y)).obj n
      = (Y ⟶ X) :=
  rfl

/-- A sheaf of sets for the covering families, made levelwise discrete, is local. -/
theorem isLocal_disc_of_isSheafFor (Z₀ : (S.FEmb d)ᵒᵖ ⥤ Type)
    (h : ∀ V, ∀ R ∈ (FEmb.precoverage S d).coverings V, Presieve.IsSheafFor Z₀ R) :
    GeometricStructure.IsLocal (discFunctor Z₀) :=
  ⟨injectiveFibrations_disc _, isInfinitySheaf_disc_of_isSheafFor _ h⟩

/-- The structure with one point over the families with empty total space and none over the
others is local. -/
theorem isLocal_emptyTotal : GeometricStructure.IsLocal (discFunctor (emptyTotalSet S d)) := by
  refine isLocal_disc_of_isSheafFor _ fun V R hR x _ => ?_
  have hV : IsEmpty (S.reduction.obj V.arrow.left) := ⟨fun v => by
    obtain ⟨Z, a, ha, z, -⟩ := StructuredManifoldSite.Sanity.exists_mem_range_of_mem hR.2 v
    obtain ⟨_, h, g, ⟨hg⟩, -⟩ := ha
    exact (x _ hg).down.false (S.reduction.map h z)⟩
  exact ⟨⟨hV⟩, fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- The members of a covering family reach every point of the total space. -/
theorem exists_mem_total {V : S.FEmb d} {R : Presieve V}
    (hR : R ∈ (FEmb.precoverage S d).coverings V) (x : S.reduction.obj V.arrow.left) :
    ∃ (W : S.FEmb d) (f : W ⟶ V), R f ∧ x ∈ Set.range (S.reduction.map f.hom.hom.left) := by
  obtain ⟨Z, a, ha, z, rfl⟩ := StructuredManifoldSite.Sanity.exists_mem_range_of_mem hR.2 x
  obtain ⟨W, h, g, ⟨hg⟩, rfl⟩ := ha
  exact ⟨_, _, hg, S.reduction.map h z, by rw [S.reduction.map_comp]; rfl⟩

/-- The fields with values in a manifold `Y`: over a family, the smooth maps from its total space
to `Y`, pulled back along the maps of total spaces. -/
def mapsTo (d : ℕ) (Y : SmallSmoothManifoldCat) : (manSite.FEmb d)ᵒᵖ ⥤ Type :=
  (FEmb.total manSite d ⋙ manSite.reduction).op ⋙ yoneda.obj Y

/-- Smooth maps into a manifold glue along the covering families: the fields with values in a
manifold are a local structure. -/
theorem isLocal_mapsTo (d : ℕ) (Y : SmallSmoothManifoldCat) :
    GeometricStructure.IsLocal (S := manSite) (d := d) (discFunctor (mapsTo d Y)) := by
  refine isLocal_disc_of_isSheafFor _ fun V R hR x hx => ?_
  choose W g hg w hw using fun v => exists_mem_total hR v
  let val : manSite.reduction.obj V.arrow.left → Y := fun v =>
    (show manSite.reduction.obj (W v).arrow.left ⟶ Y from x (g v) (hg v)) (w v)
  have agree : ∀ ⦃Z : manSite.FEmb d⦄ (f : Z ⟶ V) (hf : R f)
      (z : manSite.reduction.obj Z.arrow.left),
      val (manSite.reduction.map f.hom.hom.left z) =
        (show manSite.reduction.obj Z.arrow.left ⟶ Y from x f hf) z := fun Z f hf z => by
    obtain ⟨T, g₁, g₂, t, he, h₁, h₂⟩ := Overlap.exists_overlap (g _) f (hR.1 _ (hg _))
      (hR.1 _ hf) (w (manSite.reduction.map f.hom.hom.left z)) z (hw _)
    have h := congrArg (fun φ : manSite.reduction.obj T.arrow.left ⟶ Y => φ t)
      (hx g₁ g₂ (hg _) hf he)
    change (show manSite.reduction.obj _ ⟶ Y from x (g _) (hg _))
        (manSite.reduction.map g₁.hom.hom.left t) =
      (show manSite.reduction.obj _ ⟶ Y from x f hf)
        (manSite.reduction.map g₂.hom.hom.left t) at h
    rw [h₁, h₂] at h
    exact h
  have smooth : ContMDiff (𝓡 (manSite.reduction.obj V.arrow.left).dim) (𝓡 Y.dim) ∞ val :=
    fun v => by
      rw [← hw v]
      exact contMDiffAt_of_comp_eq ((hR.1 _ (hg v)).2.2 (w v))
        (show manSite.reduction.obj (W v).arrow.left ⟶ Y from x (g v) (hg v)) (agree _ (hg v))
  refine ⟨⟨val, smooth⟩, fun Z f hf => ContMDiffMap.ext (agree f hf), fun t ht => ?_⟩
  refine ContMDiffMap.ext fun v => ?_
  exact (congrArg (fun y => (show manSite.reduction.obj V.arrow.left ⟶ Y from t) y)
    (hw v)).symm.trans
      (congrArg (fun φ : manSite.reduction.obj (W v).arrow.left ⟶ Y => φ (w v)) (ht (g v) (hg v)))

/-- The fields with values in the plane are not subterminal: over the plane, the identity and a
constant map differ. -/
theorem mapsTo_plane_ne : ∃ a b : (mapsTo 2 planeMan).obj (op planeOverPoint), a ≠ b := by
  refine ⟨(𝟙 planeMan : planeMan ⟶ planeMan),
    (⟨fun _ => planePoint 0 0, contMDiff_const⟩ : planeMan ⟶ planeMan), fun h => ?_⟩
  have := congrArg (fun φ : planeMan ⟶ planeMan => planeCoord 0 (φ (planePoint 1 0))) h
  change planeCoord 0 (planePoint 1 0) = planeCoord 0 (planePoint 0 0) at this
  rw [planeCoord_planePoint_zero, planeCoord_planePoint_zero] at this
  exact one_ne_zero this

/-- The underlying arrow of the plane over the point is the projection of the plane. -/
theorem arrow_planeOverPoint : FEmb.arrow planeOverPoint = Arrow.mk planeToPoint :=
  rfl

/-- The maps of total spaces and of bases of a morphism of families commute with the arrows. -/
theorem arrow_w {X Y : S.FEmb d} (f : X ⟶ Y) :
    f.hom.hom.left ≫ (FEmb.arrow Y).hom = (FEmb.arrow X).hom ≫ f.hom.hom.right :=
  Arrow.w f.hom.hom

/-- There is a geometric structure with at most one map into it from every other that is neither
terminal nor initial. -/
theorem exists_subterminal : ∃ Z : manSite.GeometricStructure 2,
    (∀ (W : manSite.GeometricStructure 2) (f g : W ⟶ Z), f = g) ∧
      (∃ W : manSite.GeometricStructure 2, IsEmpty (W ⟶ Z)) ∧
      ∃ W : manSite.GeometricStructure 2, IsEmpty (Z ⟶ W) := by
  refine ⟨discFunctor (emptyTotalSet manSite 2), fun W f g => ?_,
    ⟨yoneda.obj planeOverPoint ⋙ Functor.const SimplexCategoryᵒᵖ, ⟨fun f => ?_⟩⟩,
    ⟨discFunctor (noPointsSet manSite 2), ⟨fun f => ?_⟩⟩⟩
  · ext X n x
    exact Subsingleton.elim (α := PLift _) _ _
  · exact ((f.app (op planeOverPoint)).app (op ⦋0⦌) (𝟙 planeOverPoint)).down.false (planePoint 0 0)
  · exact PEmpty.elim ((f.app (op emptyOverPoint)).app (op ⦋0⦌)
      ⟨⟨fun x => (subDiffeo planeMan ⊥ x).2.elim⟩⟩)

/-- The structure without points is injectively fibrant. -/
theorem injectiveFibrations_noPoints :
    injectiveFibrations _ (terminal.from (discFunctor (noPointsSet S d))) :=
  injectiveFibrations_disc _

/-- The structure without points is not local: it has no point over the empty part of the plane,
which the empty family covers. -/
theorem not_isLocal_noPoints :
    ¬ GeometricStructure.IsLocal (discFunctor (noPointsSet manSite 2)) := by
  intro h
  have hw := h.2 _ (𝟙 _) (fun _ => weakEquivalences_of_isIso _) h.1 emptyOverPoint ⊥
    bot_mem_precoverage_emptyOverPoint
  let f := fun i : (⊥ : Presieve emptyOverPoint).uncurry => i.1.2
  have : IsEmpty (⊥ : Presieve emptyOverPoint).uncurry := ⟨fun i => i.2.elim⟩
  let e : Presheaf.cechNerve f ⟶ discFunctor (noPointsSet manSite 2) :=
    { app := fun W =>
        { app := fun n => ↾fun x => (isEmpty_cechNerve f W n).elim x
          naturality := fun n _ _ => by ext x; exact (isEmpty_cechNerve f W n).elim x }
      naturality := fun W _ _ => by ext n x; exact (isEmpty_cechNerve f W n).elim x }
  obtain ⟨φ, -⟩ := ((weakEquivalences_mappingSpacePrecomp_iff _ _).1 hw).2 e
  exact PEmpty.elim ((φ.app (op emptyOverPoint)).app (op ⦋0⦌) (𝟙 emptyOverPoint))

/-- The Čech augmentation of every covering family is a weak equivalence. -/
theorem weakEquivalences_cechNerveAugmentation {V : S.FEmb d} {R : Presieve V}
    (hR : R ∈ (FEmb.precoverage S d).coverings V) :
    GeometricStructure.weakEquivalences S d
      (Presheaf.cechNerveAugmentation fun i : R.uncurry => i.1.2) :=
  fun Z hZ => hZ.2 Z (𝟙 Z) (fun _ => weakEquivalences_of_isIso _) hZ.1 V R hR

/-- For the empty part of the plane the map from the structure without points is a weak
equivalence. -/
theorem weakEquivalences_fromEmpty_emptyOverPoint :
    GeometricStructure.weakEquivalences manSite 2 (fromEmpty emptyOverPoint) := by
  intro Z hZ
  let f := fun i : (⊥ : Presieve emptyOverPoint).uncurry => i.1.2
  have : IsEmpty (⊥ : Presieve emptyOverPoint).uncurry := ⟨fun i => i.2.elim⟩
  let e : discFunctor (noPointsSet manSite 2) ⟶ Presheaf.cechNerve f := elimEmpty _
  have : ∀ c n, IsIso ((e.app c).app n) := fun c n =>
    (isIso_iff_bijective _).2 ⟨fun a => PEmpty.elim a,
      fun b => (isEmpty_cechNerve f c n).elim b⟩
  have : ∀ c, IsIso (e.app c) := fun c => NatIso.isIso_of_isIso_app _
  have : IsIso e := NatIso.isIso_of_isIso_app _
  have he : fromEmpty emptyOverPoint = e ≫ Presheaf.cechNerveAugmentation f := by
    ext _ _ x; exact PEmpty.elim x
  rw [he]
  have : IsIso (mappingSpacePrecomp e Z) := ⟨mappingSpacePrecomp (inv e) Z,
    by rw [← SSet.KanHomotopy.mappingSpacePrecomp_comp, IsIso.inv_hom_id,
      SSet.KanHomotopy.mappingSpacePrecomp_id],
    by rw [← SSet.KanHomotopy.mappingSpacePrecomp_comp, IsIso.hom_inv_id,
      SSet.KanHomotopy.mappingSpacePrecomp_id]⟩
  rw [SSet.KanHomotopy.mappingSpacePrecomp_comp]
  exact SSet.KanHomotopy.weakEquivalences_comp
    (weakEquivalences_cechNerveAugmentation bot_mem_precoverage_emptyOverPoint Z hZ)
    (SSet.KanHomotopy.weakEquivalences_isIso _)

/-- The map from the structure without points to a represented one is never an objectwise weak
equivalence. -/
theorem not_injectiveWeakEquivalences_fromEmpty (X : S.FEmb d) :
    ¬ injectiveWeakEquivalences (S.FEmb d)ᵒᵖ (fromEmpty X) := fun h => by
  obtain ⟨φ, -⟩ := exists_comp_eq (h (op X)) (𝟙 _)
  exact PEmpty.elim (φ.app (op ⦋0⦌) (𝟙 X))

/-- For the plane over the point the map from the structure without points is not a weak
equivalence. -/
theorem not_weakEquivalences_fromEmpty_planeOverPoint :
    ¬ GeometricStructure.weakEquivalences manSite 2 (fromEmpty planeOverPoint) := by
  intro h
  obtain ⟨φ, -⟩ := ((weakEquivalences_mappingSpacePrecomp_iff (fromEmpty planeOverPoint)
    (emptyTotalSet manSite 2)).1 (h _ isLocal_emptyTotal)).2 (elimEmpty _)
  exact ((φ.app (op planeOverPoint)).app (op ⦋0⦌) (𝟙 planeOverPoint)).down.false (planePoint 0 0)

/-- An isomorphism of manifolds is a diffeomorphism. -/
def isoDiffeo {M N : SmallSmoothManifoldCat} (e : M ≅ N) :
    Diffeomorph (𝓡 M.dim) (𝓡 N.dim) M N ∞ where
  toFun := e.hom
  invFun := e.inv
  left_inv := DFunLike.congr_fun e.hom_inv_id
  right_inv := DFunLike.congr_fun e.inv_hom_id
  contMDiff_toFun := e.hom.contMDiff
  contMDiff_invFun := e.inv.contMDiff

/-- Every site has an embedding of the cartesian spaces: its embedding functor on the cartesian
spaces, seen as manifolds. -/
def cartesianEmbedding (S : StructuredManifoldSite) : S.CartesianEmbedding where
  toFunctor := CartesianSpace.toManifolds ⋙ S.embedding
  realise := CartesianSpace.toManifolds
  iso := Iso.refl _
  diffeo L := (isoDiffeo ((eqToIso S.embedding_comp_reduction).app L.toManifold)).trans
    L.toManifoldDiffeo
  diffeo_map {_ L'} a x :=
    (congrArg L'.toManifoldDiffeo (DFunLike.congr_fun ((eqToIso
      S.embedding_comp_reduction).hom.naturality (CartesianSpace.toManifolds.map a)) x)).trans
      (L'.toManifoldDiffeo.apply_symm_apply _)

/-- Any two embeddings are isomorphic, and give the same smooth sets of morphisms of families up
to isomorphism. -/
theorem cartesianEmbedding_unique (j j' : S.CartesianEmbedding) :
    Nonempty (j.toFunctor ≅ j'.toFunctor) ∧
      ∀ X Y : S.FEmb d, Nonempty (j.toFunctor.op ⋙ FEmb.barHom X Y ≅
        j'.toFunctor.op ⋙ FEmb.barHom X Y) := by
  have key (i : S.CartesianEmbedding) :
      Nonempty (i.toFunctor ≅ CartesianSpace.toManifolds ⋙ S.embedding) := by
    let r : i.toFunctor ⋙ S.reduction ≅ CartesianSpace.toManifolds := NatIso.ofComponents
      (fun L =>
        { hom := ⟨_, ((i.diffeo L).trans L.toManifoldDiffeo.symm).contMDiff⟩
          inv := ⟨_, (L.toManifoldDiffeo.trans (i.diffeo L).symm).contMDiff⟩
          hom_inv_id := ContMDiffMap.ext fun x =>
            (congrArg (i.diffeo L).symm (L.toManifoldDiffeo.apply_symm_apply _)).trans
              ((i.diffeo L).symm_apply_apply x)
          inv_hom_id := ContMDiffMap.ext fun x =>
            (congrArg L.toManifoldDiffeo.symm ((i.diffeo L).apply_symm_apply _)).trans
              (L.toManifoldDiffeo.symm_apply_apply x) })
      fun {L L'} a => ContMDiffMap.ext fun x => congrArg L'.toManifoldDiffeo.symm
        ((i.diffeo_map a x).trans (congrArg a (L.toManifoldDiffeo.apply_symm_apply _).symm))
    exact ⟨i.iso ≪≫ Functor.isoWhiskerRight (i.realise.rightUnitor.symm ≪≫
      Functor.isoWhiskerLeft i.realise (eqToIso S.embedding_comp_reduction.symm) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i.iso.symm _ ≪≫ r) S.embedding⟩
  obtain ⟨e⟩ := key j
  obtain ⟨e'⟩ := key j'
  exact ⟨⟨e ≪≫ e'.symm⟩, fun X Y =>
    ⟨Functor.isoWhiskerRight (NatIso.op (e' ≪≫ e.symm)) (FEmb.barHom X Y)⟩⟩

/-- An embedding is the given map in the coordinates of its diffeomorphisms. -/
theorem cartesianEmbedding_reduction_map (j : S.CartesianEmbedding) {L L' : CartesianSpace}
    (a : L ⟶ L') (y : L.carrier) :
    j.diffeo L' (S.reduction.map (j.map a) ((j.diffeo L).symm y)) = a y :=
  (j.diffeo_map a _).trans (congrArg a ((j.diffeo L).apply_symm_apply y))

/-- An embedding is faithful. -/
theorem cartesianEmbedding_map_injective (j : S.CartesianEmbedding) {L L' : CartesianSpace}
    {a b : L ⟶ L'} (h : j.map a = j.map b) : a = b :=
  ContMDiffMap.ext fun y => by
    refine (cartesianEmbedding_reduction_map j a y).symm.trans ?_
    rw [h]
    exact cartesianEmbedding_reduction_map j b y

/-- No constant functor is an embedding. -/
theorem cartesianEmbedding_ne_const (j : S.CartesianEmbedding) (X : S.C) :
    j.toFunctor ≠ (Functor.const CartesianSpace).obj X := by
  intro h
  let c : ℝ → (ExtendedSimplex.cartesianSpace 0 ⟶ ExtendedSimplex.cartesianSpace 1) := fun t =>
    (⟨fun _ => ⟨EuclideanSpace.single 0 t, trivial⟩, contMDiff_const⟩ :
      C^∞⟮𝓡 0, (ExtendedSimplex.cartesianSpace 0).carrier; 𝓡 1,
        (ExtendedSimplex.cartesianSpace 1).carrier⟯)
  have hc : j.map (c 0) = j.map (c 1) :=
    (Functor.congr_hom h (c 0)).trans (Functor.congr_hom h (c 1)).symm
  have h01 := congrArg (fun f : ExtendedSimplex.cartesianSpace 0 ⟶ ExtendedSimplex.cartesianSpace 1
      => (f (⟨0, trivial⟩ : (ExtendedSimplex.cartesianSpace 0).carrier)).1 0)
    (cartesianEmbedding_map_injective j hc)
  change EuclideanSpace.single (0 : Fin 1) (0 : ℝ) 0 =
    EuclideanSpace.single (0 : Fin 1) (1 : ℝ) 0 at h01
  simp at h01

/-- The identity gives the identity point. -/
theorem toBarPoint_id (X : S.FEmb d) (L : S.C) :
    FEmb.toBarPoint (𝟙 X) L = FEmb.BarPoint.id X L :=
  FEmb.BarPoint.ext rfl (Category.comp_id _)

/-- A composite gives the composite point. -/
theorem toBarPoint_comp {X Y Z : S.FEmb d} (f : X ⟶ Y) (g : Y ⟶ Z) (L : S.C) :
    (FEmb.toBarPoint f L).comp (FEmb.toBarPoint g L) = FEmb.toBarPoint (f ≫ g) L :=
  FEmb.BarPoint.ext rfl ((prod.lift_fst_assoc _ _ _).trans (Category.assoc _ _ _))

/-- A morphism of families gives a constant family of points. -/
theorem restrict_toBarPoint {X Y : S.FEmb d} (f : X ⟶ Y) {L L' : S.C} (a : L' ⟶ L) :
    (FEmb.toBarPoint f L).restrict a = FEmb.toBarPoint f L' :=
  FEmb.BarPoint.ext rfl ((prod.map_fst_assoc _ _ _).trans
    (congrArg (CategoryStruct.comp prod.fst) (Category.id_comp _)))

/-- The enriched category has the presheaves of points as its objects of morphisms. -/
theorem fembBar_hom (X Y : FEmbBar S d) (L : S.C) :
    ((X ⟶[S.Cᵒᵖ ⥤ Type] Y).obj (op L) : Type) = FEmb.BarPoint (S := S) (d := d) X Y L :=
  rfl

/-- Where `L` has a point, different morphisms of families give different `L`-points. -/
theorem toBarPoint_injective {X Y : S.FEmb d} {L : S.C} (σ : X.arrow.left ⟶ L) {f g : X ⟶ Y}
    (h : FEmb.toBarPoint f L = FEmb.toBarPoint g L) :
    f.hom.hom.left = g.hom.hom.left ∧ f.hom.hom.right = g.hom.hom.right := by
  have h1 : (prod.fst : X.arrow.left ⨯ L ⟶ _) ≫ f.hom.hom.left = prod.fst ≫ g.hom.hom.left :=
    congrArg FEmb.BarPoint.total h
  have h2 := congrArg (fun k => prod.lift (𝟙 X.arrow.left) σ ≫ k) h1
  simp only [prod.lift_fst_assoc, Category.id_comp] at h2
  exact ⟨h2, congrArg FEmb.BarPoint.base h⟩

/-- Over a terminal parameter space the points are the morphisms of families. -/
theorem toBarPoint_bijective (X Y : S.FEmb d) {L : S.C} (hL : IsTerminal L) :
    Function.Bijective fun f : X ⟶ Y => FEmb.toBarPoint f L := by
  refine ⟨fun f g h => ?_, fun φ => ?_⟩
  · obtain ⟨h₁, h₂⟩ := toBarPoint_injective (hL.from _) h
    exact InducedWideCategory.Hom.ext (InducedCategory.hom_ext (Arrow.hom_ext _ _ h₁ h₂))
  · let s (A : S.C) : A ⟶ A ⨯ L := prod.lift (𝟙 A) (hL.from A)
    have hs (A : S.C) : prod.fst ≫ s A = 𝟙 (A ⨯ L) := prod.hom_ext
      (by rw [Category.assoc, prod.lift_fst, Category.comp_id, Category.id_comp]) (hL.hom_ext _ _)
    have (A : S.C) : IsIso (s A) := ⟨prod.fst, prod.lift_fst _ _, hs A⟩
    obtain ⟨w, hφ⟩ := φ.isPoint
    have hw : s X.arrow.left ≫ prod.map X.arrow.hom (𝟙 L) = X.arrow.hom ≫ s X.arrow.right :=
      prod.hom_ext (by simp [s, prod.lift_fst]) (hL.hom_ext _ _)
    have hp : IsPullback (s X.arrow.left) X.arrow.hom (prod.map X.arrow.hom (𝟙 L))
      (s X.arrow.right) := IsPullback.of_horiz_isIso ⟨hw⟩
    let ψ : X ⟶ Y := ⟨⟨Arrow.homMk' _ _ hw ≫ Arrow.homMk φ.total (prod.fst ≫ φ.base) w⟩,
      S.openEmbeddingSquare.comp_mem _ _
        (openEmbeddingSquare_of_isPullback _ hp) hφ⟩
    refine ⟨ψ, FEmb.BarPoint.ext ?_ ?_⟩
    · exact (prod.lift_fst_assoc _ _ _).trans (Category.id_comp _)
    · change prod.fst ≫ s _ ≫ φ.total = φ.total
      rw [← Category.assoc, hs, Category.id_comp]

/-- A point is determined by its map of total spaces and by the projection of the source: a point
of a fibre of `W × L → U × L` is known when its image is. -/
theorem barPoint_eq_of_comp_eq {X Y : S.FEmb d} {L Z : S.C} (φ : FEmb.BarPoint X Y L)
    {f g : Z ⟶ X.arrow.left ⨯ L} (h : f ≫ φ.total = g ≫ φ.total)
    (h' : f ≫ prod.map X.arrow.hom (𝟙 L) = g ≫ prod.map X.arrow.hom (𝟙 L)) : f = g := by
  obtain ⟨w, hφ⟩ := φ.isPoint
  obtain ⟨P, a, b, ha, -, -, huniv⟩ := hφ (f ≫ prod.map X.arrow.hom (𝟙 L)) (f ≫ φ.total)
    (by rw [Category.assoc, w, Category.assoc]; rfl)
  obtain ⟨u, hu, rfl⟩ := huniv (𝟙 Z) f (Category.id_comp _) (Category.id_comp _)
  obtain ⟨v, hv, rfl⟩ := huniv (𝟙 Z) g ((Category.id_comp _).trans h')
    ((Category.id_comp _).trans h)
  have := ha.mono
  rw [(cancel_mono a).1 (hu.trans hv.symm)]

/-- Constant maps of the plane are no points. -/
theorem barPoint_total_ne_const (φ : FEmb.BarPoint planeOverPoint planeOverPoint point)
    (x : planeMan) : φ.total ≠ prod.fst ≫ planeToPoint ≫ pt x := by
  intro h
  let f (y : planeMan) : (point : manSite.C) ⟶ planeOverPoint.arrow.left ⨯ point :=
    prod.lift (pt y) (𝟙 point)
  have hf (y : planeMan) :
      (f y ≫ φ.total : (point : SmallSmoothManifoldCat) ⟶ planeMan) = pt x :=
    (f y ≫= h).trans (((Category.assoc _ _ _).symm.trans
      (Category.assoc _ _ _).symm).trans ((isTerminalPoint.hom_ext _ (𝟙 point) =≫
        pt x).trans (Category.id_comp _)))
  have e := barPoint_eq_of_comp_eq φ ((hf (planePoint 0 0)).trans (hf (planePoint 1 0)).symm)
    (prod.hom_ext (isTerminalPoint.hom_ext _ _) (isTerminalPoint.hom_ext _ _))
  have e' : pt (planePoint 0 0) = pt (planePoint 1 0) :=
    (prod.lift_fst _ _).symm.trans ((e =≫ prod.fst).trans (prod.lift_fst _ _))
  have h01 := congrArg (planeCoord 0) (DFunLike.congr_fun e' default)
  change planeCoord 0 (planePoint 0 0) = planeCoord 0 (planePoint 1 0) at h01
  rw [planeCoord_planePoint_zero, planeCoord_planePoint_zero] at h01
  exact zero_ne_one h01

/-- The translations of the plane along a line of parameters are a point, which comes from no
morphism of families. -/
theorem exists_barPoint_not_constant :
    ∃ φ : FEmb.BarPoint planeOverPoint planeOverPoint line, φ.total = planeShift ∧
      ∀ f : planeOverPoint ⟶ planeOverPoint, φ ≠ FEmb.toBarPoint f line := by
  let q : (planeMan ⨯ line : SmallSmoothManifoldCat) ⟶ point ⨯ line :=
    prod.map planeToPoint (𝟙 line)
  have hq : planeShiftIso.hom ≫ q = q ≫ 𝟙 _ := prod.hom_ext (isTerminalPoint.hom_ext _ _)
    (by rw [Category.assoc, prod.map_snd, Category.comp_id, Category.comp_id, prod.map_snd,
      Category.comp_id]; exact prod.lift_snd _ _)
  have hp : IsPullback (planeShiftIso.hom ≫ prod.fst) q planeToPoint (𝟙 _ ≫ prod.fst) :=
    (IsPullback.of_horiz_isIso ⟨hq⟩).paste_horiz
      (isPullback_prodFst (S := manSite) planeToPoint line)
  have hs : planeShiftIso.hom ≫ prod.fst = planeShift := prod.lift_fst _ _
  rw [hs, Category.id_comp, ← Category.comp_id prod.fst] at hp
  refine ⟨⟨𝟙 _, planeShift, hp.w, openEmbeddingSquare_of_isPullback (S := manSite) _ hp⟩, rfl,
    fun f h => ?_⟩
  let f₀ : planeMan ⟶ planeMan := f.hom.hom.left
  have h₀ : planeShift = prod.fst ≫ f₀ := congrArg FEmb.BarPoint.total h
  have hval (t : ℝ) : planePoint t 0 = f₀ (planePoint 0 0) := by
    have e := DFunLike.congr_fun h₀
      ((prod.lift (pt (planePoint 0 0)) (pt (linePoint t)) : point ⟶ planeMan ⨯ line) default)
    change planePoint _ _ = f₀ ((prod.fst : planeMan ⨯ line ⟶ planeMan) _) at e
    obtain ⟨e₁, e₂⟩ := pt_lift_apply (planePoint 0 0) (linePoint t)
    rwa [e₁, e₂, planeCoord_planePoint_zero, planeCoord_planePoint_one, lineCoord_linePoint,
      zero_add] at e
  have h01 := congrArg (planeCoord 0) ((hval 0).trans (hval 1).symm)
  rw [planeCoord_planePoint_zero, planeCoord_planePoint_zero] at h01
  exact zero_ne_one h01

/-- Over a structured cartesian space the points are those of the other presentation of the
site. -/
theorem isPoint_iff_exists_point {X Y : S.FEmb d} (L : S.toStructuredSite.StCart)
    (u : X.arrow.right ⟶ Y.arrow.right) (f : X.arrow.left ⨯ L.obj ⟶ Y.arrow.left) :
    FEmb.IsPoint u f ↔
      ∃ φ : Manifold.StructuredSite.FEmb.Point (toFamily X.obj) (toFamily Y.obj) L,
        φ.1.total = f ∧ φ.1.base = prod.fst ≫ u := by
  constructor
  · rintro ⟨w, h⟩
    exact ⟨⟨⟨f, prod.fst ≫ u, (openEmbeddingSquare_iff_toStructuredSite _).1 h⟩, u, rfl⟩, rfl, rfl⟩
  · rintro ⟨⟨⟨f', u', h⟩, hu⟩, rfl, rfl⟩
    exact ⟨h.1, (openEmbeddingSquare_iff_toStructuredSite (S := S)
      (Arrow.homMk f' (prod.fst ≫ u) h.1 :
        Arrow.mk (prod.map X.arrow.hom (𝟙 L.obj)) ⟶ Y.arrow)).2 h⟩

/-- The plane has no point of maps into its empty part over the point. -/
theorem isEmpty_barPoint_emptyOverPoint :
    IsEmpty (FEmb.BarPoint planeOverPoint emptyOverPoint point) :=
  ⟨fun φ => ((subDiffeo planeMan ⊥
    ((show planeMan ⟶ subObj planeMan ⊥ from
      prod.lift (𝟙 planeMan) planeToPoint ≫ φ.total) (planePoint 0 0))).2).elim⟩

end

end StructuredManifoldSite.GeometricStructureSanity
