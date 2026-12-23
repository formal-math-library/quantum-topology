/-
Tests for the good open covers of the site of trivial fiberwise projections.
-/
import Canon.Geometry.Manifold.Bordism.Local.Locality
import Canon.Lemmas.Manifold.StructuredPlaneCover
import Canon.Lemmas.Manifold.StructuredOverlap
import Canon.Lemmas.SimplicialPresheaf.SheafDescent

/-!
# Tests for the good open covers of trivial projections and for the flc weak equivalences

The objects of `FEmbCart` are the objects of `FEmb_d` whose projection is isomorphic to the
projection `D × U → U` of a product, with `D` a euclidean space of dimension `d` and `U` a
cartesian space (`FEmb.trivialProjection`).  A good open cover of such an object
(`FEmbCart.goodOpenCover`) is an open cover of the total space by such objects in which the images
of finitely many members, at least one, have a common part that is empty or the image of an open
embedding of another such object.

* Over every site: an object of `FEmb_d` isomorphic to a trivial projection is one
  (`trivialProjection_of_iso`); the members of a good open cover are open embeddings of the
  total spaces (`isOpenEmbedding_of_mem`) and their images cover the total
  space (`exists_mem_range_of_mem`); the identity of an object is a good open cover
  (`singleton_id_mem`); a family of open embeddings is a good open cover as soon as it covers
  the total space and the common parts of its finite subfamilies are empty or images of open
  embeddings of trivial projections (`ofArrows_mem`).
* Over the site of ordinary manifolds the plane over the point is a trivial projection
  (`trivialProjection_planeOverPoint`), the total space of a trivial projection is connected
  (`connectedSpace_total`), and so the images of finitely many members of a good open cover meet
  in a connected set (`isPreconnected_iInter_range`).
* The half planes `0 < x`, `x < 1` and `x < 0` are a good open cover of the plane over the point
  (`halfPlanes_mem`): the first two meet in a strip, the first and the third do not meet.
* The empty family and a single half plane are not good open covers (`bot_notMem`,
  `planeFamily_rightOf_notMem`): they do not cover the plane.
* The region below the parabola `y = x ^ 2`, the half plane `1 < y` and the whole plane are an
  open cover of the plane over the point by trivial projections
  (`parabolaCover_map_mem_precoverage`) which is not good (`parabolaCover_notMem`): the first two
  members meet in a set with two components.
* The plane over the line, by the second coordinate, is a trivial projection
  (`trivialProjection_planeOverLine`).  The strips `0 < y`, `y < 1` and `y < 0`, the parts of the
  plane over three half lines of the base, are a good open cover of it (`strips_mem`): the maps
  of their bases are open embeddings of the line that are not surjective
  (`range_strips_zero_right`), and the first two meet in the strip over the interval `0 < u < 1`.
  The first and the third alone are not a good open cover (`strips_zero_two_notMem`): they miss
  the fibre over `0`.  The map `(x, y) ↦ (x, y ^ 3 - y)` reaches the whole plane
  (`range_fold`) and is no good open cover (`fold_notMem`): it is not an open embedding.

For the weak equivalences of the fiberwise locally constant localization
(`GeometricStructure.flcWeakEquivalences`):

* the maps of representables of the flc generators, the Čech augmentations of the covering
  families and all Čech weak equivalences are among them, and they compose and contain the
  isomorphisms;
* an object with empty total space is covered by no members, and the map from the empty presheaf
  to its representable is one (`flcWeakEquivalences_empty_emptyOverPoint`); for the plane over
  the point it is not (`not_flcWeakEquivalences_empty_planeOverPoint`). The local object that
  tells the two apart has one point over the objects with empty total space and none elsewhere
  (`isFlcLocal_emptyTotal`);
* the localization is a proper one: the inclusion of a half plane into the plane over the point
  gives an flc weak equivalence of representables that is not a Čech weak equivalence
  (`rightOf_flc_and_not_cech`), as the functions on the points of the total spaces show.

For the simplicially natural transformations (`SimplicialCopresheaf.Hom`):

* they commute with all simplices of the hom-objects (`app_comm`) and are determined on a
  representable by the value at the identity (`hom_ext_representable`);
* they are Mathlib's transformations graded by the unit (`exists_equiv_gradedNatTrans`), and not
  all transformations of the underlying functors (`not_full_restrictUnderlying`).
-/

namespace StructuredManifoldSite

namespace FEmbCart

namespace CoverSanity

open CategoryTheory Limits Set Topology
open StructuredManifoldSite.Sanity SmallSmoothManifoldCat.Sanity

section General

variable {S : StructuredManifoldSite} {d : ℕ}

/-- An object of `FEmb_d` that is isomorphic to a trivial projection is a trivial projection. -/
theorem trivialProjection_of_iso {X Y : S.FEmb d} (e : X ≅ Y)
    (h : FEmb.trivialProjection S d X) : FEmb.trivialProjection S d Y := by
  obtain ⟨D, U, hD, hU, ⟨φ⟩⟩ := h
  exact ⟨D, U, hD, hU,
    ⟨((wideSubcategoryInclusion _ ⋙ ObjectProperty.ι _).mapIso e).symm ≪≫ φ⟩⟩

/-- The members of a good open cover are open embeddings of the total spaces. -/
theorem isOpenEmbedding_of_mem {X : S.FEmbCart d} {R : Presieve X}
    (hR : R ∈ (goodOpenCover S d).coverings X) {Y : S.FEmbCart d} {f : Y ⟶ X} (hf : R f) :
    StructuredManifoldSite.IsOpenEmbedding f.hom.hom.hom.left :=
  hR.1.1 f hf

/-- The members of a good open cover cover the total space. -/
theorem exists_mem_range_of_mem {X : S.FEmbCart d} {R : Presieve X}
    (hR : R ∈ (goodOpenCover S d).coverings X) (x : S.reduction.obj X.obj.obj.obj.left) :
    ∃ (Y : S.FEmbCart d) (f : Y ⟶ X), R f ∧
      x ∈ Set.range (S.reduction.map f.hom.hom.hom.left) :=
  hR.1.2 x

/-- The identity of an object is a good open cover of it. -/
theorem singleton_id_mem (X : S.FEmbCart d) :
    Presieve.singleton (𝟙 X) ∈ (goodOpenCover S d).coverings X := by
  have key : ∀ {W : S.FEmbCart d} (g : W ⟶ X), Presieve.singleton (𝟙 X) g →
      Set.range (S.reduction.map g.hom.hom.hom.left) = univ := by
    rintro W g ⟨⟩
    have e : (𝟙 X : X ⟶ X).hom.hom.hom.left = 𝟙 _ := rfl
    rw [e, S.reduction.map_id]
    exact range_id
  have hid : StructuredManifoldSite.IsOpenEmbedding (𝟙 X : X ⟶ X).hom.hom.hom.left ∧
      StructuredManifoldSite.IsOpenEmbedding (𝟙 X : X ⟶ X).hom.hom.hom.right :=
    ⟨isOpenEmbedding_of_isIso (𝟙 _), isOpenEmbedding_of_isIso (𝟙 _)⟩
  refine ⟨⟨?_, fun x => ⟨X, 𝟙 X, Presieve.singleton.mk, ?_⟩⟩,
    fun k Y f hf => Or.inr ⟨X, 𝟙 X, hid.1, hid.2, ?_⟩⟩
  · rintro Y φ ⟨⟩
    exact hid.1
  · rw [key (𝟙 X) Presieve.singleton.mk]
    exact mem_univ x
  · rw [key (𝟙 X) ⟨⟩]
    exact (iInter_eq_univ.2 fun i => key _ (hf i)).symm

/-- A family of open embeddings of the total spaces that cover the total space is an open cover
of `FEmb_d`. -/
theorem ofArrows_map_mem_precoverage {X : S.FEmbCart d} {ι : Type} (Y : ι → S.FEmbCart d)
    (f : ∀ i, Y i ⟶ X)
    (hl : ∀ i, StructuredManifoldSite.IsOpenEmbedding (f i).hom.hom.hom.left)
    (hcov : ∀ x : S.reduction.obj X.obj.obj.obj.left,
      ∃ i, x ∈ Set.range (S.reduction.map (f i).hom.hom.hom.left)) :
    (Presieve.ofArrows Y f).map (ObjectProperty.ι _) ∈ (FEmb.precoverage S d).coverings X.obj := by
  refine ⟨?_, generate_mem_topology _ ?_ fun x => ?_⟩
  · rintro W φ ⟨⟨i⟩⟩
    exact hl i
  · rintro W φ ⟨⟨⟨i⟩⟩⟩
    exact hl i
  · obtain ⟨i, hi⟩ := hcov x
    exact ⟨_, _, Presieve.map.of (Presieve.map.of (Presieve.ofArrows.mk i)), hi⟩

/-- A family of open embeddings of the total spaces that cover the total space
is a good open cover when the common part of the images of finitely many members, at least one, is
empty or the image of an open embedding of a trivial projection. -/
theorem ofArrows_mem {X : S.FEmbCart d} {ι : Type} (Y : ι → S.FEmbCart d) (f : ∀ i, Y i ⟶ X)
    (hl : ∀ i, StructuredManifoldSite.IsOpenEmbedding (f i).hom.hom.hom.left)
    (hcov : ∀ x : S.reduction.obj X.obj.obj.obj.left,
      ∃ i, x ∈ Set.range (S.reduction.map (f i).hom.hom.hom.left))
    (hint : ∀ J : Finset ι, J.Nonempty →
      (⋂ i ∈ J, Set.range (S.reduction.map (f i).hom.hom.hom.left)) = ∅ ∨
        ∃ (Z : S.FEmbCart d) (g : Z ⟶ X),
          StructuredManifoldSite.IsOpenEmbedding g.hom.hom.hom.left ∧
          StructuredManifoldSite.IsOpenEmbedding g.hom.hom.hom.right ∧
          Set.range (S.reduction.map g.hom.hom.hom.left) =
            ⋂ i ∈ J, Set.range (S.reduction.map (f i).hom.hom.hom.left)) :
    Presieve.ofArrows Y f ∈ (goodOpenCover S d).coverings X := by
  classical
  refine ⟨⟨?_, fun x => ?_⟩, fun k Y' f' hf' => ?_⟩
  · rintro W g ⟨i⟩
    exact hl i
  · obtain ⟨i, hi⟩ := hcov x
    exact ⟨Y i, f i, Presieve.ofArrows.mk i, hi⟩
  have key : ∀ {W : S.FEmbCart d} (g : W ⟶ X), Presieve.ofArrows Y f g →
      ∃ i, Set.range (S.reduction.map g.hom.hom.hom.left) =
        Set.range (S.reduction.map (f i).hom.hom.hom.left) := by
    rintro W g ⟨i⟩
    exact ⟨i, rfl⟩
  choose σ hσ using fun j => key _ (hf' j)
  have e : (⋂ j, Set.range (S.reduction.map (f' j).hom.hom.hom.left)) =
      ⋂ i ∈ Finset.univ.image σ, Set.range (S.reduction.map (f i).hom.hom.hom.left) := by
    ext x
    simp only [mem_iInter, Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, hσ]
  rw [e]
  exact hint _ (Finset.image_nonempty.2 Finset.univ_nonempty)

end General

section Plane

/-- The plane over the point is a trivial projection: the projection of the product of the plane
and the point. -/
theorem trivialProjection_planeOverPoint : FEmb.trivialProjection manSite 2 planeOverPoint :=
  ⟨planeMan, point, ⟨planeDiffeo⟩, ⟨0, point_isDiffeomorphicEuclidean_zero⟩,
    ⟨Arrow.isoMk planeProdPoint (Iso.refl _) (isTerminalPoint.hom_ext _ _)⟩⟩

/-- Over the site of ordinary manifolds the total space of a trivial projection is connected. -/
theorem connectedSpace_total {d : ℕ} (Z : manSite.FEmbCart d) :
    ConnectedSpace (manSite.reduction.obj Z.obj.obj.obj.left) := by
  obtain ⟨D, U, hD, hU, ⟨e⟩⟩ := Z.property
  exact connectedSpace_left_of_iso_prod_snd hD hU e

/-- The plane over the point, as an object of the site of trivial projections. -/
noncomputable def planeCart : manSite.FEmbCart 2 :=
  ⟨planeOverPoint, trivialProjection_planeOverPoint⟩

/-- The endomorphism of the plane over the point, in the site of trivial projections, given by an
open embedding of the plane into itself. -/
noncomputable def planeCartEmb (f : planeMan ⟶ planeMan)
    (hf : Manifold.IsSmoothOpenEmbedding f) : planeCart ⟶ planeCart :=
  ObjectProperty.homMk (planeEmb f hf)

theorem planeCartEmb_left (f : planeMan ⟶ planeMan)
    (hf : Manifold.IsSmoothOpenEmbedding f) :
    manSite.reduction.map (planeCartEmb f hf).hom.hom.hom.left = f := rfl

/-- The family of endomorphisms of the plane over the point given by a family of open embeddings
of the plane into itself. -/
noncomputable def planeFamily {ι : Type} (φ : ι → (planeMan ⟶ planeMan))
    (hφ : ∀ i, Manifold.IsSmoothOpenEmbedding (φ i)) : Presieve planeCart :=
  Presieve.ofArrows (fun _ => planeCart) fun i => planeCartEmb (φ i) (hφ i)

/-- A family of open subsets of the plane that cover it, given as the images of open embeddings of
the plane, is an open cover of the plane over the point. -/
theorem planeFamily_map_mem_precoverage {ι : Type} (φ : ι → (planeMan ⟶ planeMan))
    (hφ : ∀ i, Manifold.IsSmoothOpenEmbedding (φ i))
    (hcov : ∀ z : planeMan, ∃ i, z ∈ Set.range (φ i)) :
    (planeFamily φ hφ).map (ObjectProperty.ι _) ∈
      (FEmb.precoverage manSite 2).coverings planeOverPoint :=
  ofArrows_map_mem_precoverage (fun _ => planeCart) (fun i => planeCartEmb (φ i) (hφ i))
    (fun i => (manSite_isOpenEmbedding_iff _).2 (hφ i)) hcov

/-- A family of open subsets of the plane that cover it is a good open cover of the plane over the
point when the common part of finitely many members, at least one, is empty or the image of an
open embedding of the plane. -/
theorem planeFamily_mem {ι : Type} (φ : ι → (planeMan ⟶ planeMan))
    (hφ : ∀ i, Manifold.IsSmoothOpenEmbedding (φ i))
    (hcov : ∀ z : planeMan, ∃ i, z ∈ Set.range (φ i))
    (hint : ∀ J : Finset ι, J.Nonempty → (⋂ i ∈ J, Set.range (φ i)) = ∅ ∨
      ∃ g : planeMan ⟶ planeMan, Manifold.IsSmoothOpenEmbedding g ∧
        Set.range g = ⋂ i ∈ J, Set.range (φ i)) :
    planeFamily φ hφ ∈ (goodOpenCover manSite 2).coverings planeCart := by
  refine ofArrows_mem (fun _ => planeCart) (fun i => planeCartEmb (φ i) (hφ i))
    (fun i => (manSite_isOpenEmbedding_iff _).2 (hφ i)) hcov fun J hJ => ?_
  rcases hint J hJ with h | ⟨g, hg, hr⟩
  · exact Or.inl h
  · exact Or.inr ⟨planeCart, planeCartEmb g hg, (manSite_isOpenEmbedding_iff _).2 hg,
      (manSite_isOpenEmbedding_iff _).2 (isOpenEmbedding_id point), hr⟩

/-- The members of a good open cover of the plane over the point cover the plane. -/
theorem exists_mem_range_of_planeFamily_mem {ι : Type} {φ : ι → (planeMan ⟶ planeMan)}
    {hφ : ∀ i, Manifold.IsSmoothOpenEmbedding (φ i)}
    (h : planeFamily φ hφ ∈ (goodOpenCover manSite 2).coverings planeCart) (z : planeMan) :
    ∃ i, z ∈ Set.range (φ i) := by
  obtain ⟨Y, f, ⟨i⟩, hz⟩ := exists_mem_range_of_mem h z
  exact ⟨i, hz⟩

/-- Over the site of ordinary manifolds the common part of the images of finitely many members
of a good open cover is connected or empty. -/
theorem isPreconnected_iInter_range {d : ℕ} {X : manSite.FEmbCart d} {R : Presieve X}
    (hR : R ∈ (goodOpenCover manSite d).coverings X) {k : ℕ}
    (Y : Fin (k + 1) → manSite.FEmbCart d) (f : ∀ i, Y i ⟶ X) (hf : ∀ i, R (f i)) :
    IsPreconnected (⋂ i, Set.range (manSite.reduction.map (f i).hom.hom.hom.left)) := by
  rcases hR.2 k Y f hf with h | ⟨Z, g, -, -, hg⟩
  · rw [h]
    exact isPreconnected_empty
  · rw [← hg]
    have := connectedSpace_total Z
    exact isPreconnected_range (ContMDiffMap.contMDiff _).continuous

/-- Two members of a good open cover of the plane over the point meet in a connected set. -/
theorem isPreconnected_inter_of_planeFamily_mem {ι : Type} {φ : ι → (planeMan ⟶ planeMan)}
    {hφ : ∀ i, Manifold.IsSmoothOpenEmbedding (φ i)}
    (h : planeFamily φ hφ ∈ (goodOpenCover manSite 2).coverings planeCart) (i j : ι) :
    IsPreconnected (Set.range (φ i) ∩ Set.range (φ j)) := by
  have hp := isPreconnected_iInter_range h (k := 1) (fun _ => planeCart)
    (fun t => planeCartEmb (φ (![i, j] t)) (hφ _)) (fun t => Presieve.ofArrows.mk _)
  have e : (⋂ t : Fin 2, Set.range (φ (![i, j] t))) = Set.range (φ i) ∩ Set.range (φ j) := by
    ext z
    simp only [mem_iInter, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mem_inter_iff]
  rw [← e]
  exact hp

/-- The three open half planes `0 < x`, `x < 1` and `x < 0`, as images of open embeddings of the
plane. -/
noncomputable def halfPlanes : Fin 3 → (planeMan ⟶ planeMan) :=
  ![planeRightOf 0, planeLeftOf 1, planeLeftOf 0]

theorem isOpenEmbedding_halfPlanes (i : Fin 3) :
    Manifold.IsSmoothOpenEmbedding (halfPlanes i) := by
  fin_cases i
  exacts [isOpenEmbedding_planeRightOf 0, isOpenEmbedding_planeLeftOf 1,
    isOpenEmbedding_planeLeftOf 0]

theorem range_halfPlanes_zero : Set.range (halfPlanes 0) = {w | 0 < planeCoord 0 w} :=
  range_planeRightOf 0

theorem range_halfPlanes_one : Set.range (halfPlanes 1) = {w | planeCoord 0 w < 1} :=
  range_planeLeftOf 1

theorem range_halfPlanes_two : Set.range (halfPlanes 2) = {w | planeCoord 0 w < 0} :=
  range_planeLeftOf 0

/-- The half planes `0 < x`, `x < 1` and `x < 0` are a good open cover of the plane over the
point: the first two meet in a strip, which is the image of an open embedding of the plane, the
last two in the third, and the first and the third do not meet. -/
theorem halfPlanes_mem : planeFamily halfPlanes isOpenEmbedding_halfPlanes ∈
    (goodOpenCover manSite 2).coverings planeCart := by
  refine planeFamily_mem _ _ (fun z => ?_) fun J hJ => ?_
  · rcases lt_or_ge 0 (planeCoord 0 z) with h | h
    · exact ⟨0, by rw [range_halfPlanes_zero]; exact h⟩
    · exact ⟨1, by rw [range_halfPlanes_one]; exact lt_of_le_of_lt h one_pos⟩
  · rw [biInter_finset_fin_three, range_halfPlanes_zero, range_halfPlanes_one,
      range_halfPlanes_two]
    by_cases h0 : 0 ∈ J
    · by_cases h2 : 2 ∈ J
      · exact Or.inl (eq_empty_of_forall_notMem fun z hz =>
          lt_asymm (show 0 < planeCoord 0 z from hz.1 h0) (show planeCoord 0 z < 0 from hz.2.2 h2))
      · by_cases h1 : 1 ∈ J
        · refine Or.inr ⟨logisticShear 0, (isOpenEmbedding_logisticShear 0).1, ?_⟩
          rw [(isOpenEmbedding_logisticShear 0).2]
          ext z
          exact ⟨fun hz => ⟨fun _ => hz.1, fun _ => hz.2, fun h => absurd h h2⟩,
            fun hz => ⟨hz.1 h0, hz.2.1 h1⟩⟩
        · refine Or.inr ⟨planeRightOf 0, isOpenEmbedding_planeRightOf 0, ?_⟩
          rw [range_planeRightOf]
          ext z
          exact ⟨fun hz => ⟨fun _ => hz, fun h => absurd h h1, fun h => absurd h h2⟩,
            fun hz => hz.1 h0⟩
    · by_cases h2 : 2 ∈ J
      · refine Or.inr ⟨planeLeftOf 0, isOpenEmbedding_planeLeftOf 0, ?_⟩
        rw [range_planeLeftOf]
        ext z
        exact ⟨fun hz => ⟨fun h => absurd h h0,
            fun _ => show planeCoord 0 z < 1 from
              lt_trans (show planeCoord 0 z < 0 from hz) one_pos, fun _ => hz⟩,
          fun hz => hz.2.2 h2⟩
      · have h1 : 1 ∈ J := by
          obtain ⟨j, hj⟩ := hJ
          fin_cases j
          · exact absurd hj h0
          · exact hj
          · exact absurd hj h2
        refine Or.inr ⟨planeLeftOf 1, isOpenEmbedding_planeLeftOf 1, ?_⟩
        rw [range_planeLeftOf]
        ext z
        exact ⟨fun hz => ⟨fun h => absurd h h0, fun _ => hz, fun h => absurd h h2⟩,
          fun hz => hz.2.1 h1⟩

/-- The empty family is not a good open cover of the plane over the point. -/
theorem bot_notMem :
    (⊥ : Presieve planeCart) ∉ (goodOpenCover manSite 2).coverings planeCart := by
  intro h
  obtain ⟨Y, f, hf, -⟩ := exists_mem_range_of_mem h (planePoint 0 0)
  exact hf

/-- One half plane is not a good open cover of the plane over the point. -/
theorem planeFamily_rightOf_notMem :
    planeFamily (fun _ : Unit => planeRightOf 0) (fun _ => isOpenEmbedding_planeRightOf 0) ∉
      (goodOpenCover manSite 2).coverings planeCart := by
  intro h
  obtain ⟨-, hz⟩ := exists_mem_range_of_planeFamily_mem h (planePoint 0 0)
  rw [range_planeRightOf] at hz
  have h0 : (0 : ℝ) < planeCoord 0 (planePoint 0 0) := hz
  rw [planeCoord_planePoint_zero] at h0
  exact lt_irrefl _ h0

/-- The region `y < x ^ 2` below a parabola, the half plane `1 < y` and the whole plane, as images
of open embeddings of the plane. -/
noncomputable def parabolaCover : Fin 3 → (planeMan ⟶ planeMan) :=
  ![planeBelowParabola, planeAbove 1, 𝟙 planeMan]

theorem isOpenEmbedding_parabolaCover (i : Fin 3) :
    Manifold.IsSmoothOpenEmbedding (parabolaCover i) := by
  fin_cases i
  exacts [isOpenEmbedding_planeBelowParabola, isOpenEmbedding_planeAbove 1,
    isOpenEmbedding_id planeMan]

/-- The region below the parabola, the half plane and the whole plane are an open cover of the
plane over the point, by trivial projections. -/
theorem parabolaCover_map_mem_precoverage :
    (planeFamily parabolaCover isOpenEmbedding_parabolaCover).map (ObjectProperty.ι _) ∈
      (FEmb.precoverage manSite 2).coverings planeOverPoint :=
  planeFamily_map_mem_precoverage _ _ fun z => ⟨2, z, rfl⟩

/-- The open cover of the plane by the region below the parabola, the half plane and the whole
plane is not good: the part of the half plane below the parabola has two components. -/
theorem parabolaCover_notMem : planeFamily parabolaCover isOpenEmbedding_parabolaCover ∉
    (goodOpenCover manSite 2).coverings planeCart := by
  intro h
  have hp := isPreconnected_inter_of_planeFamily_mem h 0 1
  have e0 : Set.range (parabolaCover 0) = {w | planeCoord 1 w < planeCoord 0 w ^ 2} :=
    range_planeBelowParabola
  have e1 : Set.range (parabolaCover 1) = {w | 1 < planeCoord 1 w} := range_planeAbove 1
  rw [e0, e1] at hp
  have hm : ∀ a : ℝ, 2 < a ^ 2 → planePoint a 2 ∈
      {w | planeCoord 1 w < planeCoord 0 w ^ 2} ∩ {w | 1 < planeCoord 1 w} := by
    intro a ha
    refine ⟨?_, ?_⟩
    · show planeCoord 1 (planePoint a 2) < planeCoord 0 (planePoint a 2) ^ 2
      rw [planeCoord_planePoint_zero, planeCoord_planePoint_one]
      exact ha
    · show 1 < planeCoord 1 (planePoint a 2)
      rw [planeCoord_planePoint_one]
      exact one_lt_two
  refine not_isPreconnected_of_planeCoord_zero ⟨planePoint (-2) 2, hm (-2) (by norm_num), ?_⟩
    ⟨planePoint 2 2, hm 2 (by norm_num), ?_⟩ ?_ hp
  · rw [planeCoord_planePoint_zero]
    norm_num
  · rw [planeCoord_planePoint_zero]
    norm_num
  · rintro w ⟨h1, h2⟩ h0
    have h1' : planeCoord 1 w < planeCoord 0 w ^ 2 := h1
    have h2' : 1 < planeCoord 1 w := h2
    rw [h0] at h1'
    norm_num at h1'
    linarith

end Plane

section Line

/-- The plane over the line, by the second coordinate, is a trivial projection: the projection of
the product of the line with itself onto the second factor. -/
theorem trivialProjection_planeOverLine : FEmb.trivialProjection manSite 1 planeOverLine :=
  ⟨line, line, line_isDiffeomorphicEuclidean, ⟨1, line_isDiffeomorphicEuclidean⟩,
    ⟨Arrow.isoMk planeProdLine (Iso.refl _)
      ((prod.lift_snd (planeToLine 0) (planeToLine 1)).trans (Category.comp_id _).symm)⟩⟩

/-- The plane over the line, as an object of the site of trivial projections. -/
noncomputable def lineCart : manSite.FEmbCart 1 :=
  ⟨planeOverLine, trivialProjection_planeOverLine⟩

/-- The three strips `0 < y`, `y < 1` and `y < 0` of the plane over the line, the parts of the
plane over three half lines of the base: as endomorphisms of the plane over the line whose maps
of the bases are open embeddings of the line onto these half lines. -/
noncomputable def strips : Fin 3 → (lineCart ⟶ lineCart) :=
  ![ObjectProperty.homMk (stripExp 0 1), ObjectProperty.homMk (stripExp 1 (-1)),
    ObjectProperty.homMk (stripExp 0 (-1))]

theorem range_strips_zero :
    Set.range (manSite.reduction.map (strips 0).hom.hom.hom.left) = {w | 0 < planeCoord 1 w} :=
  range_planeAbove 0

theorem range_strips_one :
    Set.range (manSite.reduction.map (strips 1).hom.hom.hom.left) = {w | planeCoord 1 w < 1} := by
  change Set.range (expShear 1 (fun _ => (1 : ℝ)) contDiff_const (-1)) = _
  rw [(isOpenEmbedding_expShear 1 _ _ (neg_ne_zero.2 one_ne_zero)).2]
  ext w
  simp only [div_neg, div_one, neg_sub, sub_pos, mem_ofPred_eq]

theorem range_strips_two :
    Set.range (manSite.reduction.map (strips 2).hom.hom.hom.left) = {w | planeCoord 1 w < 0} := by
  change Set.range (expShear 1 (fun _ => (0 : ℝ)) contDiff_const (-1)) = _
  rw [(isOpenEmbedding_expShear 1 _ _ (neg_ne_zero.2 one_ne_zero)).2]
  ext w
  simp only [div_neg, div_one, neg_sub, sub_pos, mem_ofPred_eq]

/-- The base of the strip `0 < y` is the half line `0 < u` of the base: the map of the bases is
not surjective. -/
theorem range_strips_zero_right :
    Set.range (manSite.reduction.map (strips 0).hom.hom.hom.right) = {u | 0 < lineCoord u} := by
  change Set.range (lineExp 0 1) = _
  rw [(isOpenEmbedding_lineExp 0 one_ne_zero).2]
  ext u
  simp only [div_one, sub_zero, mem_ofPred_eq]

theorem isOpenEmbedding_strips (i : Fin 3) :
    StructuredManifoldSite.IsOpenEmbedding (strips i).hom.hom.hom.left ∧
      StructuredManifoldSite.IsOpenEmbedding (strips i).hom.hom.hom.right := by
  fin_cases i
  · exact ⟨(manSite_isOpenEmbedding_iff _).2 (isOpenEmbedding_expShear 1 _ _ one_ne_zero).1,
      (manSite_isOpenEmbedding_iff _).2 (isOpenEmbedding_lineExp 0 one_ne_zero).1⟩
  · exact ⟨(manSite_isOpenEmbedding_iff _).2
        (isOpenEmbedding_expShear 1 _ _ (neg_ne_zero.2 one_ne_zero)).1,
      (manSite_isOpenEmbedding_iff _).2 (isOpenEmbedding_lineExp 1 (neg_ne_zero.2 one_ne_zero)).1⟩
  · exact ⟨(manSite_isOpenEmbedding_iff _).2
        (isOpenEmbedding_expShear 1 _ _ (neg_ne_zero.2 one_ne_zero)).1,
      (manSite_isOpenEmbedding_iff _).2 (isOpenEmbedding_lineExp 0 (neg_ne_zero.2 one_ne_zero)).1⟩

/-- The strips `0 < y`, `y < 1` and `y < 0` are a good open cover of the plane over the line.
Their maps of the bases are open embeddings of the line onto proper open subsets; the first two
meet in the strip `0 < y < 1`, a trivial projection over the interval `0 < u < 1` of the base,
the last two in the third, and the first and the third do not meet. -/
theorem strips_mem : Presieve.ofArrows (fun _ => lineCart) strips ∈
    (goodOpenCover manSite 1).coverings lineCart := by
  refine ofArrows_mem (fun _ => lineCart) strips (fun i => (isOpenEmbedding_strips i).1)
    (fun z => ?_) fun J hJ => ?_
  · rcases lt_or_ge 0 (planeCoord 1 z) with h | h
    · exact ⟨0, by rw [range_strips_zero]; exact h⟩
    · exact ⟨1, by rw [range_strips_one]; exact lt_of_le_of_lt h one_pos⟩
  · rw [biInter_finset_fin_three, range_strips_zero, range_strips_one, range_strips_two]
    by_cases h0 : 0 ∈ J
    · by_cases h2 : 2 ∈ J
      · exact Or.inl (eq_empty_of_forall_notMem fun z hz =>
          lt_asymm (show 0 < planeCoord 1 z from hz.1 h0) (show planeCoord 1 z < 0 from hz.2.2 h2))
      · by_cases h1 : 1 ∈ J
        · refine Or.inr ⟨lineCart, ObjectProperty.homMk stripLogistic,
            (manSite_isOpenEmbedding_iff _).2 (isOpenEmbedding_logisticShear 1).1,
            (manSite_isOpenEmbedding_iff _).2 isOpenEmbedding_lineLogistic.1, ?_⟩
          change Set.range (logisticShear 1) = _
          rw [(isOpenEmbedding_logisticShear 1).2]
          ext z
          exact ⟨fun hz => ⟨fun _ => hz.1, fun _ => hz.2, fun h => absurd h h2⟩,
            fun hz => ⟨hz.1 h0, hz.2.1 h1⟩⟩
        · refine Or.inr ⟨lineCart, strips 0, (isOpenEmbedding_strips 0).1,
            (isOpenEmbedding_strips 0).2, ?_⟩
          rw [range_strips_zero]
          ext z
          exact ⟨fun hz => ⟨fun _ => hz, fun h => absurd h h1, fun h => absurd h h2⟩,
            fun hz => hz.1 h0⟩
    · by_cases h2 : 2 ∈ J
      · refine Or.inr ⟨lineCart, strips 2, (isOpenEmbedding_strips 2).1,
          (isOpenEmbedding_strips 2).2, ?_⟩
        rw [range_strips_two]
        ext z
        exact ⟨fun hz => ⟨fun h => absurd h h0,
            fun _ => show planeCoord 1 z < 1 from
              lt_trans (show planeCoord 1 z < 0 from hz) one_pos, fun _ => hz⟩,
          fun hz => hz.2.2 h2⟩
      · have h1 : 1 ∈ J := by
          obtain ⟨j, hj⟩ := hJ
          fin_cases j
          · exact absurd hj h0
          · exact hj
          · exact absurd hj h2
        refine Or.inr ⟨lineCart, strips 1, (isOpenEmbedding_strips 1).1,
          (isOpenEmbedding_strips 1).2, ?_⟩
        rw [range_strips_one]
        ext z
        exact ⟨fun hz => ⟨fun h => absurd h h0, fun _ => hz, fun h => absurd h h2⟩,
          fun hz => hz.2.1 h1⟩

/-- The strips `0 < y` and `y < 0` are not a good open cover of the plane over the line: they
miss the fibre over the point `0` of the base. -/
theorem strips_zero_two_notMem :
    Presieve.ofArrows (fun _ : Fin 2 => lineCart) ![strips 0, strips 2] ∉
      (goodOpenCover manSite 1).coverings lineCart := by
  intro h
  obtain ⟨Y, f, ⟨i⟩, hz⟩ := exists_mem_range_of_mem h (planePoint 0 0)
  fin_cases i
  · have h0 : planePoint 0 0 ∈ Set.range (manSite.reduction.map (strips 0).hom.hom.hom.left) := hz
    rw [range_strips_zero] at h0
    have h1 : (0 : ℝ) < planeCoord 1 (planePoint 0 0) := h0
    rw [planeCoord_planePoint_one] at h1
    exact lt_irrefl _ h1
  · have h0 : planePoint 0 0 ∈ Set.range (manSite.reduction.map (strips 2).hom.hom.hom.left) := hz
    rw [range_strips_two] at h0
    have h1 : planeCoord 1 (planePoint 0 0) < 0 := h0
    rw [planeCoord_planePoint_one] at h1
    exact lt_irrefl _ h1

open scoped Manifold ContDiff

/-- The endomorphism `(x, y) ↦ (x, y ^ 3 - y)` of the plane over the line, over the map
`y ↦ y ^ 3 - y` of the line, which is onto but not one to one. -/
noncomputable def fold : lineCart ⟶ lineCart :=
  ObjectProperty.homMk (planeOverLineEmb
    ((⟨fun z => planePoint (planeCoord 0 z) (planeCoord 1 z ^ 3 - planeCoord 1 z),
      contMDiff_planePoint_comp (contMDiff_planeCoord 0)
        (((contDiff_id.pow 3).sub contDiff_id).contMDiff.comp (contMDiff_planeCoord 1))⟩ :
      C^∞⟮𝓡 2, planeMan; 𝓡 2, planeMan⟯) : planeMan ⟶ planeMan)
    (fun t => t ^ 3 - t) ((contDiff_id.pow 3).sub contDiff_id)
    (fun _ => planeCoord_planePoint_zero _ _) (fun _ => planeCoord_planePoint_one _ _))

/-- A map onto the total space that is not an open embedding is not a good open cover by itself,
although it is a fiberwise open embedding: `(x, y) ↦ (x, y ^ 3 - y)` takes `(0, 0)` and `(0, 1)`
to the same point. -/
theorem fold_notMem :
    Presieve.singleton fold ∉ (goodOpenCover manSite 1).coverings lineCart := by
  intro h
  have he : Manifold.IsSmoothOpenEmbedding
      (show planeMan ⟶ planeMan from manSite.reduction.map fold.hom.hom.hom.left) :=
    (manSite_isOpenEmbedding_iff _).1
      (isOpenEmbedding_of_mem h (Presieve.singleton.mk (f := fold)))
  have e : planePoint 0 0 = planePoint 0 1 := he.1.injective (by
    change planePoint (planeCoord 0 (planePoint 0 0))
        (planeCoord 1 (planePoint 0 0) ^ 3 - planeCoord 1 (planePoint 0 0)) =
      planePoint (planeCoord 0 (planePoint 0 1))
        (planeCoord 1 (planePoint 0 1) ^ 3 - planeCoord 1 (planePoint 0 1))
    simp [planeCoord_planePoint_zero, planeCoord_planePoint_one])
  have h1 := congrArg (planeCoord 1) e
  rw [planeCoord_planePoint_one, planeCoord_planePoint_one] at h1
  exact zero_ne_one h1

/-- The map `(x, y) ↦ (x, y ^ 3 - y)` reaches every point of the plane: it is excluded only for
not being an open embedding. -/
theorem range_fold :
    Set.range (manSite.reduction.map fold.hom.hom.hom.left) = univ := by
  refine eq_univ_of_forall fun w => ?_
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t ^ 3 - t = planeCoord 1 w := by
    have hc : Continuous fun t : ℝ => t ^ 3 - t := by fun_prop
    refine intermediate_value_univ (-(|planeCoord 1 w| + 2)) (|planeCoord 1 w| + 2) hc ⟨?_, ?_⟩
    all_goals
      have h2 := abs_nonneg (planeCoord 1 w)
      have h3 := mul_nonneg h2 (sq_nonneg |planeCoord 1 w|)
      have h4 := neg_abs_le (planeCoord 1 w)
      have h5 := le_abs_self (planeCoord 1 w)
      nlinarith [sq_nonneg |planeCoord 1 w|]
  refine ⟨planePoint (planeCoord 0 w) t, ?_⟩
  change planePoint (planeCoord 0 (planePoint (planeCoord 0 w) t))
      (planeCoord 1 (planePoint (planeCoord 0 w) t) ^ 3 -
        planeCoord 1 (planePoint (planeCoord 0 w) t)) = w
  rw [planeCoord_planePoint_zero, planeCoord_planePoint_one, ht]
  exact planePoint_planeCoord w

end Line

end CoverSanity

end FEmbCart

end StructuredManifoldSite

namespace StructuredManifoldSite.GeometricStructure.FlcSanity

open CategoryTheory Limits Opposite SimplicialPresheaf DiscretePresheaf
open StructuredManifoldSite.Sanity SmallSmoothManifoldCat.Sanity

variable {S : StructuredManifoldSite} {d : ℕ}

/-- The map of representables of every flc generator is an flc weak equivalence. -/
theorem flcWeakEquivalences_generator {X Y : S.FEmb d} (f : X ⟶ Y)
    (hf : FEmb.flcGenerators S d f) : flcWeakEquivalences S d
      (Functor.whiskerRight (yoneda.map f) (Functor.const SimplexCategoryᵒᵖ)) :=
  fun _ hZ => hZ.2 f hf

/-- The localization is a further one: Čech weak equivalences are flc weak equivalences. -/
theorem weakEquivalences_le_flcWeakEquivalences :
    weakEquivalences S d ≤ flcWeakEquivalences S d :=
  fun _ _ _ hf Z hZ => hf Z hZ.1

/-- The augmentation of the Čech nerve of every covering family is an flc weak equivalence. -/
theorem flcWeakEquivalences_cechNerveAugmentation {V : S.FEmb d} {R : Presieve V}
    (hR : R ∈ (FEmb.precoverage S d).coverings V) :
    flcWeakEquivalences S d (Presheaf.cechNerveAugmentation fun i : R.uncurry => i.1.2) :=
  fun Z hZ => hZ.1.2 Z (𝟙 Z)
    (fun X => SSet.KanHomotopy.weakEquivalences_isIso ((𝟙 Z : Z ⟶ Z).app X)) hZ.1.1 V R hR

/-- Isomorphisms are flc weak equivalences. -/
theorem flcWeakEquivalences_of_isIso {F G : S.GeometricStructure d} (f : F ⟶ G) [IsIso f] :
    flcWeakEquivalences S d f := fun Z _ => by
  have : IsIso (mappingSpacePrecomp f Z) := ⟨mappingSpacePrecomp (inv f) Z,
    by rw [← SSet.KanHomotopy.mappingSpacePrecomp_comp, IsIso.inv_hom_id,
      SSet.KanHomotopy.mappingSpacePrecomp_id],
    by rw [← SSet.KanHomotopy.mappingSpacePrecomp_comp, IsIso.hom_inv_id,
      SSet.KanHomotopy.mappingSpacePrecomp_id]⟩
  exact SSet.KanHomotopy.weakEquivalences_isIso _

/-- Flc weak equivalences compose. -/
theorem flcWeakEquivalences_comp {F G H : S.GeometricStructure d} {f : F ⟶ G} {g : G ⟶ H}
    (hf : flcWeakEquivalences S d f) (hg : flcWeakEquivalences S d g) :
    flcWeakEquivalences S d (f ≫ g) := fun Z hZ => by
  rw [SSet.KanHomotopy.mappingSpacePrecomp_comp]
  exact SSet.KanHomotopy.weakEquivalences_comp (hg Z hZ) (hf Z hZ)

/-- Whether the total space of an object of `FEmb_d` is empty. -/
abbrev HasEmptyTotal (X : S.FEmb d) : Prop :=
  IsEmpty (S.reduction.obj X.arrow.left)

/-- An object that maps to one with empty total space has empty total space. -/
theorem hasEmptyTotal_of_hom {X Y : S.FEmb d} (f : Y ⟶ X) (h : HasEmptyTotal X) :
    HasEmptyTotal Y :=
  ⟨fun y => h.elim (S.reduction.map f.hom.hom.left y)⟩

/-- The presheaf of sets with one element over the objects with empty total space and none over
the others. -/
def emptyTotalSet (S : StructuredManifoldSite) (d : ℕ) : (S.FEmb d)ᵒᵖ ⥤ Type where
  obj X := PLift (HasEmptyTotal X.unop)
  map f := ↾fun h => ⟨hasEmptyTotal_of_hom f.unop h.down⟩

/-- The levelwise discrete geometric structure on `emptyTotalSet`. -/
abbrev emptyTotal (S : StructuredManifoldSite) (d : ℕ) : S.GeometricStructure d :=
  discFunctor (emptyTotalSet S d)

/-- Any two maps into `emptyTotal` are equal. -/
theorem hom_emptyTotal_ext {F : S.GeometricStructure d} (φ ψ : F ⟶ emptyTotal S d) : φ = ψ := by
  ext X n x
  exact @Subsingleton.elim _ (inferInstanceAs (Subsingleton (PLift _))) _ _

/-- The members of a covering family reach every point of the total space. -/
theorem exists_mem_total {V : S.FEmb d} {R : Presieve V}
    (hR : R ∈ (FEmb.precoverage S d).coverings V) (x : S.reduction.obj V.arrow.left) :
    ∃ (W : S.FEmb d) (f : W ⟶ V), R f ∧ x ∈ Set.range (S.reduction.map f.hom.hom.left) := by
  obtain ⟨Z, a, ha, z, rfl⟩ := StructuredManifoldSite.Sanity.exists_mem_range_of_mem hR.2 x
  obtain ⟨W, h, g, ⟨hg⟩, rfl⟩ := ha
  exact ⟨_, _, hg, S.reduction.map h z, by rw [S.reduction.map_comp]; rfl⟩

/-- The structure with one point over the objects with empty total space, and none over the
others, is Čech local: all members of a covering family are empty exactly when the covered total
space is. -/
theorem isLocal_emptyTotal : (emptyTotal S d).IsLocal := by
  refine ⟨injectiveFibrations_disc _, isInfinitySheaf_disc_of_isSheafFor _ fun V R hR x _ => ?_⟩
  have hV : HasEmptyTotal V := ⟨fun v => by
    obtain ⟨W, f, hf, w, -⟩ := exists_mem_total hR v
    exact (x f hf).down.elim w⟩
  exact ⟨⟨hV⟩, fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- The total space of a trivial projection is not empty. -/
theorem not_hasEmptyTotal_of_trivialProjection {X : S.FEmb d}
    (hX : FEmb.trivialProjection S d X) : ¬ HasEmptyTotal X := by
  obtain ⟨D, U, ⟨eD⟩, ⟨n, ⟨eU⟩⟩, ⟨φ⟩⟩ := hX
  intro h
  let i : S.reduction.obj (S.embedding.obj D ⨯ U) ≅
      (D ⨯ S.reduction.obj U : SmallSmoothManifoldCat) :=
    asIso (prodComparison S.reduction _ _) ≪≫
      prod.mapIso (eqToIso (Functor.congr_obj S.embedding_comp_reduction D)) (Iso.refl _)
  exact h.elim (S.reduction.map φ.inv.left (i.inv
    ((prod.lift (pt (eD.symm 0)) (pt (eU.symm 0)) : point ⟶ _) ⟨0, rfl⟩)))

/-- `emptyTotal` is local for the flc generators as well: both ends of a generator have
nonempty total space, so it has no point over either. -/
theorem isFlcLocal_emptyTotal : (emptyTotal S d).IsFlcLocal := by
  refine ⟨isLocal_emptyTotal, fun X Y f hf => ?_⟩
  refine (weakEquivalences_mappingSpacePrecomp_iff _ (emptyTotalSet S d)).2
    ⟨fun φ ψ _ => hom_emptyTotal_ext φ ψ, fun φ => ?_⟩
  exact (not_hasEmptyTotal_of_trivialProjection hf.1
    ((φ.app (op X)).app (op (SimplexCategory.mk 0)) (𝟙 X)).down).elim

/-- The presheaf of sets without elements. -/
abbrev noPoints (S : StructuredManifoldSite) (d : ℕ) : (S.FEmb d)ᵒᵖ ⥤ Type :=
  (Functor.const _).obj PEmpty

/-- The unique map from the empty structure to a geometric structure. -/
def elimEmpty (F : S.GeometricStructure d) : discFunctor (noPoints S d) ⟶ F where
  app _ :=
    { app := fun _ => ↾fun e => PEmpty.elim e
      naturality := fun _ _ _ => by ext e; exact PEmpty.elim e }
  naturality _ _ _ := by ext _ e; exact PEmpty.elim e

/-- The map from the empty presheaf to the representable of `X`. -/
abbrev fromEmpty (X : S.FEmb d) :
    discFunctor (noPoints S d) ⟶ yoneda.obj X ⋙ Functor.const SimplexCategoryᵒᵖ :=
  elimEmpty _

/-- If `X` has nonempty total space, `∅ ⟶ y X` is not an flc weak equivalence: maps `y X ⟶ Z`
into the local object `Z = emptyTotal` would correspond to the one map `∅ ⟶ Z`. -/
theorem not_flcWeakEquivalences_fromEmpty {X : S.FEmb d} (hX : ¬ HasEmptyTotal X) :
    ¬ flcWeakEquivalences S d (fromEmpty X) := by
  intro h
  obtain ⟨φ, -⟩ := ((weakEquivalences_mappingSpacePrecomp_iff (fromEmpty X)
    (emptyTotalSet S d)).1 (h _ isFlcLocal_emptyTotal)).2 (elimEmpty _)
  exact hX ((φ.app (op X)).app (op (SimplexCategory.mk 0)) (𝟙 X)).down

/-- An object covered by the empty family has `∅ ⟶ y X` among the flc weak equivalences. -/
theorem flcWeakEquivalences_fromEmpty {X : S.FEmb d}
    (hX : (⊥ : Presieve X) ∈ (FEmb.precoverage S d).coverings X) :
    flcWeakEquivalences S d (fromEmpty X) := by
  let f := fun i : (⊥ : Presieve X).uncurry => i.1.2
  have : IsEmpty (⊥ : Presieve X).uncurry := ⟨fun i => i.2.elim⟩
  let e : discFunctor (noPoints S d) ⟶ Presheaf.cechNerve f := elimEmpty _
  have : ∀ c n, IsIso ((e.app c).app n) := fun c n =>
    (isIso_iff_bijective _).2 ⟨fun a => PEmpty.elim a,
      fun b => (isEmpty_cechNerve f c n).elim b⟩
  have : ∀ c, IsIso (e.app c) := fun c => NatIso.isIso_of_isIso_app _
  have : IsIso e := NatIso.isIso_of_isIso_app _
  have he : fromEmpty X = e ≫ Presheaf.cechNerveAugmentation f := by
    ext _ _ x; exact PEmpty.elim x
  rw [he]
  exact flcWeakEquivalences_comp (flcWeakEquivalences_of_isIso e)
    (flcWeakEquivalences_cechNerveAugmentation hX)

/-- The empty part of the plane, as a family over the point. -/
noncomputable def emptyOverPoint : manSite.FEmb 2 :=
  ⟨⟨Arrow.mk (subIncl planeMan ⊥ ≫ planeToPoint),
    ⟨generate_mem_topology _ (fun _ _ h => h.1) fun x =>
        ((subDiffeo planeMan ⊥ x).2).elim,
      ⟨0, point_isDiffeomorphicEuclidean_zero⟩⟩⟩⟩

/-- An object with empty total space: the map from the empty presheaf to its representable is an
flc weak equivalence, by the empty covering family. -/
theorem flcWeakEquivalences_empty_emptyOverPoint :
    flcWeakEquivalences manSite 2 (fromEmpty emptyOverPoint) :=
  flcWeakEquivalences_fromEmpty ⟨fun _ _ h => h.elim, generate_mem_topology _
    (fun _ _ h => by obtain ⟨h⟩ := h; exact h.elim) fun x => ((subDiffeo planeMan ⊥ x).2).elim⟩

/-- The plane over the point: the map from the empty presheaf to its representable is not an flc
weak equivalence. -/
theorem not_flcWeakEquivalences_empty_planeOverPoint :
    ¬ flcWeakEquivalences manSite 2 (fromEmpty planeOverPoint) :=
  not_flcWeakEquivalences_fromEmpty fun h => h.elim (planePoint 0 0)

/-- The functions from the points of the total space to two values, as a presheaf of sets on
`FEmb_d` over the ordinary manifolds. -/
noncomputable def pointFunctions (d : ℕ) : (manSite.FEmb d)ᵒᵖ ⥤ Type where
  obj X := manSite.reduction.obj X.unop.arrow.left → Bool
  map f := ↾fun F => F ∘ manSite.reduction.map f.unop.hom.hom.left

/-- Functions on points glue along the covering families: the structure is Čech local. -/
theorem isLocal_pointFunctions (d : ℕ) :
    GeometricStructure.IsLocal (S := manSite) (d := d) (discFunctor (pointFunctions d)) := by
  refine ⟨injectiveFibrations_disc _, isInfinitySheaf_disc_of_isSheafFor _ fun V R hR x hx => ?_⟩
  choose W g hg w hw using fun v => exists_mem_total hR v
  refine ⟨fun v => x (g v) (hg v) (w v), fun Y f hf => funext fun y => ?_, fun F hF => ?_⟩
  · obtain ⟨T, g₁, g₂, t, he, h₁, h₂⟩ := Overlap.exists_overlap (g _) f (hR.1 _ (hg _)) (hR.1 _ hf)
      (w (manSite.reduction.map f.hom.hom.left y)) y (hw _)
    have h := congrFun (hx g₁ g₂ (hg _) hf he) t
    change x (g _) (hg _) (manSite.reduction.map g₁.hom.hom.left t) =
      x f hf (manSite.reduction.map g₂.hom.hom.left t) at h
    rw [h₁, h₂] at h
    exact h
  · refine funext fun v => ?_
    exact (congrArg F (hw v)).symm.trans (congrFun (hF (g v) (hg v)) (w v))

/-- The inclusion of the half plane `0 < x` into the plane over the point: its map of
representables is an flc weak equivalence and not a Čech one. -/
theorem rightOf_flc_and_not_cech :
    let s := Functor.whiskerRight
      (yoneda.map (planeEmb (planeRightOf 0) (isOpenEmbedding_planeRightOf 0)))
      (Functor.const SimplexCategoryᵒᵖ)
    flcWeakEquivalences manSite 2 s ∧ ¬ weakEquivalences manSite 2 s := by
  refine ⟨flcWeakEquivalences_generator _ ⟨FEmbCart.CoverSanity.trivialProjection_planeOverPoint,
    FEmbCart.CoverSanity.trivialProjection_planeOverPoint, ?_⟩, fun h => ?_⟩
  · rw [planeEmb_right]
    exact IsIso.id (point : manSite.C)
  have hb := (weakEquivalences_mappingSpacePrecomp_iff _ (pointFunctions 2)).1
    (h _ (isLocal_pointFunctions 2))
  classical
  let F : manSite.reduction.obj planeOverPoint.arrow.left → Bool := fun x =>
    decide (x ∈ Set.range (planeRightOf 0))
  have e := @hb.1 (homOfElement (pointFunctions 2) F)
    (homOfElement (pointFunctions 2) fun _ => true) <| by
    refine NatTrans.ext <| funext fun X => hom_ext_vertices fun g => funext fun y => ?_
    exact decide_eq_true ⟨_, rfl⟩
  have e0 := congrArg (fun χ => (χ.app (op planeOverPoint)).app (op (SimplexCategory.mk 0))
    (𝟙 planeOverPoint) (planePoint 0 0)) e
  have h0 : planePoint 0 0 ∈ Set.range (planeRightOf 0) := of_decide_eq_true e0
  rw [range_planeRightOf] at h0
  have h1 : (0 : ℝ) < planeCoord 0 (planePoint 0 0) := h0
  rw [planeCoord_planePoint_zero] at h1
  exact lt_irrefl _ h1

end StructuredManifoldSite.GeometricStructure.FlcSanity

namespace CategoryTheory.SimplicialCopresheaf.EnrichedSanity

open Opposite MonoidalCategory Simplicial

variable {C : Type} [EnrichedCategory SSet.{0} C]

/-- A simplex of a hom-object carries simplices of the value at its source to simplices of the
value at its target, so a copresheaf cannot be nonempty at a source and empty at a target. -/
theorem nonempty_obj_of_hom (F : SimplicialCopresheaf C) {X Y : C} {n : SimplexCategoryᵒᵖ}
    (φ : (X ⟶[SSet.{0}] Y).obj n) (h : Nonempty ((F.toEnrichedFunctor.obj X).obj n)) :
    Nonempty ((F.toEnrichedFunctor.obj Y).obj n) :=
  h.map fun x => ((F.toEnrichedFunctor.map X Y).app n φ).app n (𝟙 n) x

/-- A transformation commutes with the map induced by a simplex of a hom-object. -/
theorem app_comm {F G : SimplicialCopresheaf C} (α : Hom F G) {X Y : C} {n : SimplexCategoryᵒᵖ}
    (φ : (X ⟶[SSet.{0}] Y).obj n) (x : (F.toEnrichedFunctor.obj X).obj n) :
    (α.app Y).app n (((F.toEnrichedFunctor.map X Y).app n φ).app n (𝟙 n) x) =
      ((G.toEnrichedFunctor.map X Y).app n φ).app n (𝟙 n) ((α.app X).app n x) :=
  congrArg (fun χ => χ.app n (𝟙 n) x)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (α.comm X Y) n) φ)

/-- The simplices of a representable act by composition. -/
theorem representable_map_apply (X : C) {Y Z : Cᵒᵖ} {n : SimplexCategoryᵒᵖ}
    (φ : (Z.unop ⟶[SSet.{0}] Y.unop).obj n) (y : (Y.unop ⟶[SSet.{0}] X).obj n) :
    (((representable X).toEnrichedFunctor.map Y Z).app n φ).app n (𝟙 n) y =
      (eComp SSet.{0} Z.unop Y.unop X).app n
        ((φ, y) : ((Z.unop ⟶[SSet.{0}] Y.unop) ⊗ (Y.unop ⟶[SSet.{0}] X)).obj n) := by
  change (eComp SSet.{0} Z.unop Y.unop X).app n
    (((Z.unop ⟶[SSet.{0}] Y.unop).map (𝟙 n) φ, y) :
      ((Z.unop ⟶[SSet.{0}] Y.unop) ⊗ (Y.unop ⟶[SSet.{0}] X)).obj n) = _
  rw [(Z.unop ⟶[SSet.{0}] Y.unop).map_id]
  rfl

/-- The enriched Yoneda lemma, the uniqueness half: a map out of a representable is determined
by where it sends the identity. -/
theorem hom_ext_representable {X : C} {F : SimplicialCopresheaf Cᵒᵖ}
    (α β : Hom (representable X) F)
    (h : ∀ n, (α.app (op X)).app n ((eId SSet.{0} X).app n PUnit.unit) =
      (β.app (op X)).app n ((eId SSet.{0} X).app n PUnit.unit)) : α = β := by
  refine Hom.ext (funext fun Y => ?_)
  ext n φ
  have key : ∀ γ : Hom (representable X) F, (γ.app Y).app n φ =
      ((F.toEnrichedFunctor.map (op X) Y).app n φ).app n (𝟙 n)
        ((γ.app (op X)).app n ((eId SSet.{0} X).app n PUnit.unit)) := fun γ => by
    have hc := app_comm γ (X := op X) (Y := Y) φ ((eId SSet.{0} X).app n PUnit.unit)
    refine Eq.trans (congrArg ((γ.app Y).app n) ?_) hc
    exact ((representable_map_apply X (Y := op X) (Z := Y) φ _).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (e_comp_id SSet.{0} Y.unop X) n) φ)).symm
  show (α.app Y).app n φ = (β.app Y).app n φ
  rw [key α, key β, h n]

/-- The one object of a category with two arrows. -/
inductive TwoArrows
  | pt

/-- The two booleans as a constant simplicial set. -/
abbrev bools : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj Bool

/-- Two arrows, `true` the identity and composed by conjunction, in every simplicial degree. -/
local instance twoArrows : EnrichedCategory SSet.{0} TwoArrows where
  Hom _ _ := bools
  id _ := { app _ := ↾fun _ => true }
  comp _ _ _ := { app _ := ↾fun p => p.1 && p.2 }
  id_comp _ _ := by ext n x; exact Bool.true_and x
  comp_id _ _ := by ext n x; exact Bool.and_true x
  assoc _ _ _ _ := by ext n ⟨a, b, c⟩; exact Bool.and_assoc a b c

/-- Example. The representable of the category with two arrows has two values in every degree
and admits the identity transformation. -/
theorem exists_hom_representable_twoArrows :
    ∃ α : Hom (representable TwoArrows.pt) (representable TwoArrows.pt),
      ∀ n, (α.app (op TwoArrows.pt)).app n (false : Bool) ≠
        (α.app (op TwoArrows.pt)).app n (true : Bool) :=
  ⟨(𝟙 (representable TwoArrows.pt) : Hom _ _), fun _ => Bool.false_ne_true⟩

/-- Non-example. The componentwise constant map at the identity arrow is no transformation: it
does not commute with composition by the other arrow. -/
theorem hom_app_ne_const (α : Hom (representable TwoArrows.pt) (representable TwoArrows.pt))
    (n : SimplexCategoryᵒᵖ) :
    ¬ ∀ b : Bool, (α.app (op TwoArrows.pt)).app n b = (true : Bool) := fun h => by
  have hc := app_comm α (X := op TwoArrows.pt) (Y := op TwoArrows.pt) (n := n) (false : Bool)
    (true : Bool)
  have h' : (true : Bool) = (false && (true : Bool)) :=
    (h _).symm.trans (hc.trans ((representable_map_apply TwoArrows.pt (Y := op TwoArrows.pt)
      (Z := op TwoArrows.pt) (n := n) (false : Bool) _).trans (congrArg (false && ·) (h true))))
  exact Bool.noConfusion h'

/-- The simplicially natural transformations are Mathlib's transformations of enriched functors
graded by the unit. -/
theorem exists_equiv_gradedNatTrans (F G : SimplicialCopresheaf C) :
    ∃ e : Hom F G ≃ GradedNatTrans (𝟙_ (Center SSet.{0})) F.toEnrichedFunctor G.toEnrichedFunctor,
      ∀ α X, (e α).app X = eHomEquiv SSet.{0} (α.app X) := by
  have key (a : ∀ X : C, F.toEnrichedFunctor.obj X ⟶ G.toEnrichedFunctor.obj X) (X Y : C) :
      F.toEnrichedFunctor.map X Y ≫ eHomWhiskerLeft SSet.{0} (F.toEnrichedFunctor.obj X) (a Y) =
        G.toEnrichedFunctor.map X Y ≫
          eHomWhiskerRight SSet.{0} (a X) (G.toEnrichedFunctor.obj Y) ↔
      (λ_ (X ⟶[SSet.{0}] Y) ≪≫ (ρ_ (X ⟶[SSet.{0}] Y)).symm).hom ≫
          (F.toEnrichedFunctor.map X Y ⊗ₘ eHomEquiv SSet.{0} (a Y)) ≫ eComp SSet.{0} _ _ _ =
        (eHomEquiv SSet.{0} (a X) ⊗ₘ G.toEnrichedFunctor.map X Y) ≫ eComp SSet.{0} _ _ _ := by
    rw [← cancel_epi (λ_ (X ⟶[SSet.{0}] Y)).hom, eHomWhiskerLeft, eHomWhiskerRight,
      rightUnitor_inv_naturality_assoc, leftUnitor_inv_naturality_assoc, Iso.hom_inv_id_assoc,
      tensorHom_def, tensorHom_def']
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  refine ⟨Equiv.ofBijective (fun α => ⟨fun X => eHomEquiv SSet.{0} (α.app X), fun X Y =>
    (key α.app X Y).1 (α.comm X Y)⟩) ⟨fun α β h => ?_, fun β => ?_⟩, fun _ _ => rfl⟩
  · exact Hom.ext (funext fun X =>
      (eHomEquiv SSet.{0}).injective (congrFun (congrArg GradedNatTrans.app h) X))
  · let b : ∀ X : C, 𝟙_ SSet.{0} ⟶ EnrichedCategory.Hom (F.toEnrichedFunctor.obj X)
      (G.toEnrichedFunctor.obj X) := β.app
    have hb : ∀ X Y : C, (λ_ (X ⟶[SSet.{0}] Y) ≪≫ (ρ_ (X ⟶[SSet.{0}] Y)).symm).hom ≫
        (F.toEnrichedFunctor.map X Y ⊗ₘ b Y) ≫ eComp SSet.{0} _ _ _ =
          (b X ⊗ₘ G.toEnrichedFunctor.map X Y) ≫ eComp SSet.{0} _ _ _ := β.naturality
    choose a ha using fun X => (eHomEquiv SSet.{0}).surjective (b X)
    refine ⟨⟨a, fun X Y => (key a X Y).2 ?_⟩, GradedNatTrans.ext (funext ha)⟩
    rw [ha, ha]
    exact hb X Y

/-- The one object of the category of reflexive relations. -/
inductive ReflexiveObject
  | pt

/-- The reflexive relations on the vertices of the simplices. -/
def reflexive : SSet.{0} where
  obj n := {r : Fin (n.unop.len + 1) → Fin (n.unop.len + 1) → Bool // ∀ i, r i i = true}
  map f := ↾fun r => ⟨fun i j => r.1 (f.unop.toOrderHom i) (f.unop.toOrderHom j), fun _ => r.2 _⟩

/-- The reflexive relations as morphisms of one object, composed by intersection. -/
local instance reflexiveCategory : EnrichedCategory SSet.{0} ReflexiveObject where
  Hom _ _ := reflexive
  id _ := { app _ := ↾fun _ => ⟨fun _ _ => true, fun _ => rfl⟩ }
  comp _ _ _ := { app _ := ↾fun p => ⟨fun i j => p.1.1 i j && p.2.1 i j, fun i =>
    congrArg₂ and (p.1.2 i) (p.2.2 i)⟩ }
  id_comp _ _ := by ext n x; exact Subtype.ext (funext₂ fun _ _ => Bool.true_and _)
  comp_id _ _ := by ext n x; exact Subtype.ext (funext₂ fun _ _ => Bool.and_true _)
  assoc _ _ _ _ := by ext n ⟨a, b, c⟩; exact Subtype.ext (funext₂ fun _ _ => Bool.and_assoc _ _ _)

/-- Non-example. A transformation of the underlying functors need not be simplicially natural.
The only vertex of the reflexive relations is the identity, so that the map constant at the full
relation commutes with all vertices; it does not commute with intersections. -/
theorem not_full_restrictUnderlying :
    ¬ (restrictUnderlying (𝟭 (ForgetEnrichment SSet.{0} ReflexiveObject))).Full := fun _ => by
  let R := restrictUnderlying (𝟭 (ForgetEnrichment SSet.{0} ReflexiveObject))
  let β : R.obj (representable ReflexiveObject.pt) ⟶ R.obj (representable ReflexiveObject.pt) :=
    { app _ := { app _ := ↾fun _ => ⟨fun _ _ => true, fun _ => rfl⟩ }
      naturality X Y v := by
        ext n x
        have key : ∀ (f : 𝟙_ SSet.{0} ⟶ reflexive) (n : SimplexCategoryᵒᵖ) (i j),
            (f.app n PUnit.unit).1 i j = true := by
          intro f n i j
          have h := ConcreteCategory.congr_hom
            (f.naturality (SimplexCategory.const n.unop ⦋0⦌ 0).op) PUnit.unit
          exact (congrFun₂ (congrArg Subtype.val h) i j).trans ((f.app (op ⦋0⦌) PUnit.unit).2 0)
        refine Subtype.ext (funext₂ fun i j => ?_)
        exact (congrArg (· && true) (key (ForgetEnrichment.homTo SSet.{0} v.unop) n i j)).symm }
  obtain ⟨α, hα⟩ := R.map_surjective β
  have h := app_comm α (X := op ReflexiveObject.pt) (Y := op ReflexiveObject.pt) (n := op ⦋1⦌)
    (⟨fun i j => decide (i = j), fun i => by simp⟩ : reflexive.obj (op ⦋1⦌))
    (⟨fun _ _ => true, fun _ => rfl⟩ : reflexive.obj (op ⦋1⦌))
  have h₁ : α.app (op ReflexiveObject.pt) =
      β.app (op (ForgetEnrichment.of SSet.{0} ReflexiveObject.pt)) :=
    congrArg (fun γ => NatTrans.app γ (op (ForgetEnrichment.of SSet.{0} ReflexiveObject.pt))) hα
  rw [h₁] at h
  have h' : true = (decide ((0 : Fin 2) = 1) && true) := congrFun₂ (congrArg Subtype.val h) 0 1
  simp at h'

end CategoryTheory.SimplicialCopresheaf.EnrichedSanity
