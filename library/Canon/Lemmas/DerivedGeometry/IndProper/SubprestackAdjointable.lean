import Canon.Lemmas.DerivedGeometry.BaseChange.OpenSubprestack
import Canon.Lemmas.DerivedGeometry.IndProper.AdjointablePoints
import Canon.Lemmas.DerivedGeometry.IntegralTransform.MonoidalPullback
import Canon.Lemmas.InfinityCat.EquivalencePreimage

/-!
# Left adjointability of inclusions of subprestacks

The strict pullback of the subprestack on a set of points closed under targets of edges is the
subprestack on the preimage, and has the sheaves of the fibre product.  So the inclusion is left
adjointable at a point as soon as the restrictions to the preimages are.

## Main definitions and results

* `DerivedGeometry.Prestack.subprestack.map`: maps of subprestacks, with `subprestack.change`.
* `DerivedGeometry.Prestack.hasKeptUniversalArrows_subprestackMap`: the criterion.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {Y : Prestack k} {S : Set (Y.points _⦋0⦌)}
  (hS : ∀ a b, SSet.Edge a b → a ∈ S → b ∈ S)

namespace subprestack

variable {U : Prestack k} (t : U ⟶ Y)

include hS in
/-- The preimage of a set closed under targets of edges is closed under them. -/
theorem preimage_closed (a b : U.points _⦋0⦌) (g : SSet.Edge a b)
    (ha : a ∈ (Hom.points t).app _ ⁻¹' S) : b ∈ (Hom.points t).app _ ⁻¹' S :=
  hS _ _ (g.map (Hom.points t)) ha

variable {S' : Set (U.points _⦋0⦌)} (hS' : ∀ a b, SSet.Edge a b → a ∈ S' → b ∈ S')
  (h : ∀ x ∈ S', (Hom.points t).app _ x ∈ S)

/-- A map carrying one set into the other gives a map of the spanned prestacks. -/
def map : subprestack _ hS' ⟶ subprestack _ hS :=
  ObjectProperty.homMk (Over.homMk (InfinityCat.fullMap (Hom.points t) h) (by
    change InfinityCat.fullMap (Hom.points t) h ≫ (InfinityCat.fullSubcomplex _ S).ι ≫ Y.proj =
      (InfinityCat.fullSubcomplex _ _).ι ≫ U.proj
    rw [← Category.assoc, InfinityCat.fullMap_ι, Category.assoc, Hom.points_proj]))

/-- The map of spanned prestacks covers the map. -/
@[reassoc]
theorem map_ι : map hS t hS' h ≫ subprestackMap _ hS = subprestackMap _ hS' ≫ t :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (InfinityCat.fullMap_ι (Hom.points t) h))

/-- The preimage is the strict pullback. -/
theorem isPullback_map :
    IsPullback (map hS t (preimage_closed hS t) fun _ hx => hx).hom.left
      (subprestackMap _ (preimage_closed hS t)).hom.left (subprestackMap _ hS).hom.left
      t.hom.left :=
  InfinityCat.isPullback_fullMap (Hom.points t) rfl

end subprestack

open subprestack

variable {U U' : Prestack k} (t : U ⟶ Y)

/-- The points of a composite followed by a map of simplicial sets. -/
theorem hom_left_comp_assoc {A B C : Prestack k} (a : A ⟶ B) (b : B ⟶ C) {W : SSet.{u + 1}}
    (c : C.obj.left ⟶ W) : (a ≫ b).hom.left ≫ c = a.hom.left ≫ b.hom.left ≫ c :=
  Category.assoc _ _ _

/-- The inclusion of the constant paths. -/
theorem pathReplacement.incl_path {V : Prestack k} (g : U ⟶ V) :
    (pathReplacement.incl g).hom.left ≫ fibreProduct.path (𝟙 V) g =
      g.hom.left ≫ SSet.VerticalPath.refl V.obj.hom :=
  (pullback.lift_snd _ _ _).trans (congrArg (· ≫ _) (Category.comp_id _))

/-- The strict pullback as fibre product. -/
def subprestack.toFibreProduct :
    subprestack _ (preimage_closed hS t) ⟶ fibreProduct (subprestackMap _ hS) t :=
  fibreProduct.lift (map hS t (preimage_closed hS t) fun _ hx => hx)
    (subprestackMap _ (preimage_closed hS t)) (map_ι hS t _ _)

/-- The strict pullback maps to the path replacement by constant paths. -/
theorem subprestack.toFibreProduct_toPathReplacement :
    toFibreProduct hS t ≫ fibreProduct.toPathReplacement (subprestackMap _ hS) t =
      subprestackMap _ (preimage_closed hS t) ≫ pathReplacement.incl t := by
  refine fibreProduct.hom_ext ?_ ?_ ?_
  · rw [Category.assoc, fibreProduct.toPathReplacement_fst, toFibreProduct,
      fibreProduct.lift_fst_assoc, Category.assoc, map_ι]
    exact congrArg (subprestackMap _ (preimage_closed hS t) ≫ ·)
      (pathReplacement.incl_proj t).symm
  · rw [Category.assoc, fibreProduct.toPathReplacement_snd, toFibreProduct,
      fibreProduct.lift_snd, Category.assoc, pathReplacement.incl_snd, Category.comp_id]
  · rw [hom_left_comp_assoc, fibreProduct.toPathReplacement_path, toFibreProduct,
      fibreProduct.lift_path, map_ι, hom_left_comp_assoc]
    refine Eq.trans ?_ (hom_left_comp_assoc _ _ _).symm
    rw [pathReplacement.incl_path]

/-- The change of the point on strict pullbacks. -/
def subprestack.change (r : U' ⟶ U) :
    subprestack _ (preimage_closed hS (r ≫ t)) ⟶ subprestack _ (preimage_closed hS t) :=
  map (preimage_closed hS t) r (preimage_closed hS (r ≫ t)) fun _ hx => hx

/-- The change of the point covers the change. -/
theorem subprestack.change_ι (r : U' ⟶ U) :
    change hS t r ≫ subprestackMap _ (preimage_closed hS t) =
      subprestackMap _ (preimage_closed hS (r ≫ t)) ≫ r :=
  map_ι _ _ _ _

/-- Strict pullbacks to the fibre products are natural in the point. -/
theorem subprestack.toFibreProduct_mapRight (r : U' ⟶ U) :
    toFibreProduct hS (r ≫ t) ≫ fibreProduct.mapRight (subprestackMap _ hS) r rfl =
      change hS t r ≫ toFibreProduct hS t := by
  refine fibreProduct.hom_ext ?_ ?_ ?_
  · rw [Category.assoc, fibreProduct.mapRight_fst, Category.assoc, toFibreProduct, toFibreProduct,
      fibreProduct.lift_fst, fibreProduct.lift_fst]
    exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl)
  · rw [Category.assoc, fibreProduct.mapRight_snd, Category.assoc, toFibreProduct, toFibreProduct,
      fibreProduct.lift_snd_assoc, fibreProduct.lift_snd, change_ι]
  · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (fibreProduct.mapRight_path _ _))).trans ((fibreProduct.lift_path _ _ _).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (fibreProduct.lift_path _ _ _))).symm
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact congrArg (· ≫ SSet.VerticalPath.refl Y.obj.hom) rfl

/-- Constant paths are natural in the point. -/
theorem pathReplacement.incl_mapRight {V : Prestack k} (g : U ⟶ V) (r : U' ⟶ U) :
    pathReplacement.incl (r ≫ g) ≫ fibreProduct.mapRight (𝟙 V) r rfl =
      r ≫ pathReplacement.incl g := by
  refine fibreProduct.hom_ext ?_ ?_ ?_
  · rw [Category.assoc, fibreProduct.mapRight_fst, Category.assoc]
    exact (pathReplacement.incl_proj (r ≫ g)).trans
      (congrArg (r ≫ ·) (pathReplacement.incl_proj g)).symm
  · rw [Category.assoc, fibreProduct.mapRight_snd, reassoc_of% pathReplacement.incl_snd,
      Category.assoc, pathReplacement.incl_snd, Category.comp_id]
  · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (fibreProduct.mapRight_path _ _))).trans ((pathReplacement.incl_path _).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (pathReplacement.incl_path g))).symm
    exact Category.assoc _ _ _

variable [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (moduleFamily k)]

/-- **Left adjointability of an inclusion of points, read on strict pullbacks.** -/
theorem hasKeptUniversalArrows_subprestackMap
    (H : ∀ M : qcohHo.obj (op (subprestack _ (preimage_closed hS t))),
      ∃ (N : qcohHo.obj (op U))
        (η : M ⟶ (sheafPullback (subprestackMap _ (preimage_closed hS t))).obj N),
        (sheafPullback (subprestackMap _ (preimage_closed hS t))).IsUniversalArrowTo η ∧
          ∀ (A' : (animatedAlgebras k) _⦋0⦌) (r : Spec A' ⟶ U),
            IsKeptUniversal (change_ι hS t r) η) :
    HasKeptUniversalArrows (subprestackMap _ hS) t := by
  intro M
  have hκ : ∀ {U : Prestack k} (t : U ⟶ Y),
      (sheafPullback (toFibreProduct hS t)).IsEquivalence := fun t =>
    isEquivalence_qcohHo_map_lift_left _ _ (InfinityCat.leftFibrations_fullSubcomplex_ι S hS)
      (isPullback_map hS t) _
  have hi : ∀ {U : Prestack k} (t : U ⟶ Y),
      (sheafPullback (pathReplacement.incl t)).IsEquivalence := fun t =>
    isEquivalence_qcohHo_map_incl t
  have := hκ t
  have := hi t
  obtain ⟨N₁, η₁, hη₁, hk⟩ := H ((sheafPullback (toFibreProduct hS t)).obj M)
  obtain ⟨N, η, hη, hc⟩ := exists_universalArrow_of_equivalence_right
    (toFibreProduct_toPathReplacement hS t) M hη₁
  refine ⟨N, η, hη, fun A' r t' h => ?_⟩
  subst h
  exact (hc _ _ _ _ _ _ _ _ _ _ (toFibreProduct hS (r ≫ t)) (pathReplacement.incl (r ≫ t))
    (hκ _) (hi _) (toPathReplacement_mapRight (subprestackMap _ hS) r rfl).symm
    (change_ι hS t r) (toFibreProduct_toPathReplacement hS (r ≫ t))
    (toFibreProduct_mapRight hS t r) (pathReplacement.incl_mapRight t r)).2 (hk A' r)

end DerivedGeometry.Prestack

end
