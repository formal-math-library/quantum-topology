/-
Rational points of a projective scheme that sits in a functor as a closed subfunctor.
-/
import Canon.ClassicalLanglands.PointsDimension
import Canon.Lemmas.AlgebraicGeometry.RationalPoints.ClosedPointsDimension
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.RationalImage
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.TwistedScheme

/-!
# Closed pieces of a functor that are schemes

Let a closed subfunctor `B` of a functor `F` on algebras over an algebraically closed field be the
functor of points of a scheme `G` locally of finite type.  The closed points of `G` are then a
closed subspace of the `k`-points of `F` in the Zariski topology, so irreducible components and
dimensions agree, and the reduced closure of a set of points in `B` is a reduced closed subscheme
of `G`, in which a set that is open in its closure is an open subscheme.

## Main definitions

* `AlgebraicGeometry.closedPointEmbedding`: the map from closed points of `G` to points of `F`.

## Main results

* `AlgebraicGeometry.exists_iso_of_range_eq`: a scheme with injective image `B` represents `B`.
* `AlgebraicGeometry.isClosedEmbedding_closedPointEmbedding`: a closed embedding.
* `AlgebraicGeometry.pointsDimension_image_closedPointEmbedding`: dimensions agree.
* `AlgebraicGeometry.exists_scheme_pointsClosure`: reduced closures are projective schemes.
* `AlgebraicGeometry.exists_opens_of_isClosed_closure_diff`: the open subscheme.
-/

noncomputable section

universe u w

open CategoryTheory Opposite Topology

namespace AlgebraicGeometry

section Represent

variable {k : Type u} [CommRing k] {F : CommAlgCat.{u} k ⥤ Type (max u w)}
  {G : Over (Spec (CommRingCat.of k))}

/-- An injective map of the points of a scheme with image `B` is an isomorphism with `B`. -/
theorem exists_iso_of_range_eq {B : Subfunctor F} (α : schemePointsUlift.{u, w} G ⟶ F)
    (hinj : ∀ R, Function.Injective (α.app R)) (hrange : ∀ R, Set.range (α.app R) = B.obj R) :
    ∃ e : schemePointsUlift.{u, w} G ≅ B.toFunctor, ∀ R y, (e.hom.app R y).1 = α.app R y := by
  let t : schemePointsUlift.{u, w} G ⟶ B.toFunctor :=
    Subfunctor.lift α fun R => (hrange R).le
  have : ∀ R, IsIso (t.app R) := fun R => (isIso_iff_bijective _).2
    ⟨fun y y' h => hinj R (congrArg Subtype.val h), fun c => by
      obtain ⟨y, hy⟩ := (hrange R).ge c.2
      exact ⟨y, Subtype.ext hy⟩⟩
  have := NatIso.isIso_of_isIso_app t
  exact ⟨asIso t, fun R y => rfl⟩

end Represent

variable {k : Type u} [Field k] [IsAlgClosed k] {F : CommAlgCat.{u} k ⥤ Type (max u w)}
  {G : Over (Spec (CommRingCat.of k))}

omit [IsAlgClosed k] in
/-- The only point of the spectrum of the field decides whether a rational point lies in an open. -/
theorem range_subset_iff_rationalImage_mem
    (y : (schemePointsUlift.{u, w} G).obj (CommAlgCat.of k k)) (U : Set G.left) :
    Set.range y.down.left ⊆ U ↔ rationalImage y ∈ U :=
  ⟨fun h => h ⟨_, rfl⟩, fun h => by
    rintro _ ⟨a, rfl⟩
    exact (congrArg (fun a => y.down.left a) (Subsingleton.elim (α := PrimeSpectrum k) a
      (IsLocalRing.closedPoint k))).symm ▸ h⟩

variable [LocallyOfFiniteType G.hom]

/-- Rational points and closed points correspond. -/
def rationalImageEquiv :
    (schemePointsUlift.{u, w} G).obj (CommAlgCat.of k k) ≃ closedPoints G.left :=
  (Equiv.ofInjective _ rationalImage_injective).trans (Equiv.setCongr range_rationalImage)

theorem coe_rationalImageEquiv (y : (schemePointsUlift.{u, w} G).obj (CommAlgCat.of k k)) :
    (rationalImageEquiv y : G.left) = rationalImage y :=
  rfl

variable {B : Subfunctor F} (e : schemePointsUlift.{u, w} G ≅ B.toFunctor)

/-- The point of `F` of a closed point of a scheme representing a subfunctor. -/
def closedPointEmbedding (x : closedPoints G.left) : F.obj (CommAlgCat.of k k) :=
  (e.hom.app _ (rationalImageEquiv.symm x)).1

theorem closedPointEmbedding_rationalImageEquiv
    (y : (schemePointsUlift.{u, w} G).obj (CommAlgCat.of k k)) :
    closedPointEmbedding e (rationalImageEquiv y) = (e.hom.app _ y).1 := by
  rw [closedPointEmbedding, Equiv.symm_apply_apply]

theorem range_closedPointEmbedding :
    Set.range (closedPointEmbedding e) = B.obj (CommAlgCat.of k k) := by
  refine Set.Subset.antisymm ?_ fun a ha => ?_
  · rintro _ ⟨x, rfl⟩
    exact (e.hom.app _ _).2
  · obtain ⟨y, hy⟩ := ((isIso_iff_bijective _).1
      (inferInstance : IsIso (e.hom.app (CommAlgCat.of k k)))).2 ⟨a, ha⟩
    exact ⟨rationalImageEquiv y,
      (closedPointEmbedding_rationalImageEquiv e y).trans (congrArg Subtype.val hy)⟩

theorem closedPointEmbedding_injective : Function.Injective (closedPointEmbedding e) :=
  fun _ _ h => rationalImageEquiv.symm.injective
    (((isIso_iff_bijective _).1 (inferInstance : IsIso (e.hom.app _))).1 (Subtype.ext h))

attribute [local instance] zariskiTopologyPoints

theorem continuous_closedPointEmbedding : Continuous (closedPointEmbedding e) := by
  refine continuous_iff_isClosed.2 fun s hs => ?_
  obtain ⟨W, hW, rfl⟩ := isClosed_zariskiTopologyPoints_iff.1 hs
  obtain ⟨V, hV, hV'⟩ := hW.exists_comap (fun R y => (e.hom.app R y).1)
    fun φ y => congrArg Subtype.val (NatTrans.naturality_apply e.hom φ y)
  obtain ⟨X, i, hi, hX⟩ := exists_isClosedImmersion_range_points_eq V hV
  refine isClosed_induced_iff.2
    ⟨Set.range i.left, i.left.isClosedEmbedding.isClosed_range, ?_⟩
  ext x
  obtain ⟨y, rfl⟩ := rationalImageEquiv.surjective x
  rw [Set.mem_preimage, Set.mem_preimage, closedPointEmbedding_rationalImageEquiv]
  refine Iff.trans ?_ (show y ∈ V.obj _ ↔ _ by rw [hV']; rfl)
  refine Iff.trans ⟨fun h => ?_, fun ⟨z, hz⟩ => ?_⟩ (hX _ y).symm
  · obtain ⟨z, hz⟩ := exists_rationalPoint_of_mem_range i h
    exact ⟨z, congrArg ULift.down hz⟩
  · exact ⟨rationalImage z, (rationalImage_map i z).symm.trans
      (congrArg rationalImage (ULift.down_injective hz :
        (schemePointsMap.{u, w} i).app _ z = y))⟩

variable (hB : IsClosedSubfunctor B)
include hB

/-- **The closed points of `G` are a closed subspace of the points of `F`.** -/
theorem isClosedEmbedding_closedPointEmbedding :
    IsClosedEmbedding (closedPointEmbedding e) := by
  refine .of_continuous_injective_isClosedMap (continuous_closedPointEmbedding e)
    (closedPointEmbedding_injective e) fun A hA => ?_
  obtain ⟨Z, hZ, rfl⟩ := isClosed_induced_iff.1 hA
  obtain ⟨X, i, W, -, -, -, hW, -, hW'⟩ := exists_isClosedSubfunctor_mem_iff hB e hZ
  refine isClosed_zariskiTopologyPoints_iff.2 ⟨W ⊓ B, ?_, ?_⟩
  · rw [show W ⊓ B = sInf {W, B} by rw [sInf_pair]]
    exact IsClosedSubfunctor.sInf fun V hV => by
      rcases hV with rfl | rfl
      exacts [hW, hB]
  · ext a
    refine ⟨fun ⟨haW, haB⟩ => ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := (range_closedPointEmbedding e).ge haB
      obtain ⟨y, rfl⟩ := rationalImageEquiv.surjective x
      exact ⟨_, (hW' y).1 (by rwa [← closedPointEmbedding_rationalImageEquiv]), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, rfl⟩ := rationalImageEquiv.surjective x
      refine ⟨?_, (range_closedPointEmbedding e).le ⟨_, rfl⟩⟩
      rw [closedPointEmbedding_rationalImageEquiv]
      exact (hW' y).2 hx

/-- A locally closed set of `G` has the dimension of its points in `F`. -/
theorem pointsDimension_image_closedPointEmbedding {T : Set G.left} (hT : IsLocallyClosed T) :
    pointsDimension F (closedPointEmbedding e '' (Subtype.val ⁻¹' T)) =
      topologicalKrullDim T := by
  have : JacobsonSpace G.left := LocallyOfFiniteType.jacobsonSpace G.hom
  rw [pointsDimension, ← JacobsonSpace.topologicalKrullDim_inter_closedPoints hT]
  have h₁ := IsHomeomorph.topologicalKrullDim_eq _
    ((isClosedEmbedding_closedPointEmbedding e hB).isEmbedding.homeomorphImage
      (Subtype.val ⁻¹' T)).isHomeomorph
  have h₂ := IsHomeomorph.topologicalKrullDim_eq _
    ((IsEmbedding.subtypeVal (p := (· ∈ closedPoints G.left))).homeomorphImage
      (Subtype.val ⁻¹' T)).isHomeomorph
  rw [← h₁, h₂, Set.image_preimage_eq_inter_range, Subtype.range_coe]

variable {s : Set (F.obj (CommAlgCat.of k k))}

/-- **The reduced closure of a set of points in `B` is a reduced closed subscheme of `G`**,
projective if `G` is. -/
theorem exists_scheme_pointsClosure (hs : s ⊆ B.obj (CommAlgCat.of k k))
    (hG : IsProjectiveOver (Over.homMk G.hom : G ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))))) :
    ∃ (Y : Over (Spec (CommRingCat.of k))) (eY : schemePointsUlift.{u, w} Y ≅
        (pointsClosure F s).toFunctor) (i : Y ⟶ G),
      IsClosedImmersion i.left ∧ IsReduced Y.left ∧ LocallyOfFiniteType Y.hom ∧
        IsProjectiveOver (Over.homMk Y.hom : Y ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k)))) ∧
        ∀ R y, (eY.hom.app R y).1 = (e.hom.app R ((schemePointsMap.{u, w} i).app R y)).1 := by
  have hinj : ∀ R, Function.Injective ((e.hom ≫ Subfunctor.ι B).app R) := fun R y y' h =>
    ((isIso_iff_bijective _).1 (inferInstance : IsIso (e.hom.app R))).1 (Subtype.ext h)
  obtain ⟨Y, i, eY, hi, hY⟩ := exists_scheme_of_closed_subset_range (e.hom ≫ Subfunctor.ι B) hinj
    (isClosedSubfunctor_pointsClosure s) fun R c hc => by
      obtain ⟨y, hy⟩ := ((isIso_iff_bijective _).1 (inferInstance : IsIso (e.hom.app R))).2
        ⟨c, pointsClosure_le hB hs R hc⟩
      exact ⟨y, congrArg Subtype.val hy⟩
  have : LocallyOfFiniteType Y.hom :=
    Over.w i ▸ inferInstanceAs (LocallyOfFiniteType (i.left ≫ G.hom))
  refine ⟨Y, eY, i, hi, isReduced_of_iso_pointsClosure eY, this, ?_, fun R y =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app hY R) y :)⟩
  obtain ⟨n, j, hj, hjG⟩ := hG
  exact ⟨n, i.left ≫ j, inferInstance,
    (Category.assoc _ _ _).trans ((congrArg (i.left ≫ ·) hjG).trans (Over.w i))⟩

omit hB e [LocallyOfFiniteType G.hom]

/-- A set that is open in its closure is the set of points of an open subscheme. -/
theorem exists_opens_of_isClosed_closure_diff {Y : Over (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType Y.hom]
    (eY : schemePointsUlift.{u, w} Y ≅ (pointsClosure F s).toFunctor)
    (hs : IsClosed (closure s \ s)) :
    ∃ U : Y.left.Opens, ∀ y, rationalImage y ∈ U ↔ (eY.hom.app (CommAlgCat.of k k) y).1 ∈ s := by
  obtain ⟨Z, hZ, hZ'⟩ := isClosed_induced_iff.1 (hs.preimage (continuous_closedPointEmbedding eY))
  refine ⟨⟨Zᶜ, hZ.isOpen_compl⟩, fun y => ?_⟩
  have hy : (eY.hom.app _ y).1 ∈ closure s := by
    rw [← pointsClosure_obj_eq_closure]
    exact (eY.hom.app _ y).2
  have := congrArg (fun t : Set (closedPoints Y.left) => rationalImageEquiv y ∈ t) hZ'
  simp only [Set.mem_preimage, closedPointEmbedding_rationalImageEquiv, coe_rationalImageEquiv,
    Set.mem_sdiff, hy, true_and] at this
  show rationalImage y ∉ Z ↔ _
  rw [this, not_not]

end AlgebraicGeometry
