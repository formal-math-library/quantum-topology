import Canon.DerivedGeometry.ClosedSupport
import Canon.Lemmas.DerivedGeometry.AffineSheaves.InitialPoint
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.DerivedGeometry.ReducedPoints.Algebra
import Canon.Lemmas.InfinityCat.DiscreteSpacesEquivalence
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverBaseChange
import Canon.Lemmas.InfinityCat.EquivalencePreimage
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.NerveEquivalent
import Canon.Lemmas.InfinityCat.NerveFullSubcategory
import Canon.Lemmas.InfinityCat.UpwardClosed
import Canon.Lemmas.AlgebraicGeometry.ReducedPointLocus

/-!
# Points of de Rham prestacks over the loci of a closed immersion

A dg point of `X_dR` gives a point of the underlying scheme of `X` in a reduced algebra.  The dg
points whose image lies in a given subset of the scheme form a set closed under targets of edges,
and for a closed or open immersion `Z ⟶ X` those with image in `Z` are equivalent to the dg points
of `Z_dR`.

## Main definitions and results

* `DerivedGeometry.ClosedSupport.dgClassicalPoint`: the classical point of a dg point of `X_dR`.
* `DerivedGeometry.ClosedSupport.pointLocus`: the dg points with image in a subset.
* `DerivedGeometry.ClosedSupport.locusMap`: the dg points of `Z_dR` as dg points of `X_dR` in the
  image of `Z`, with `isEquivalence_locusMap_of_isClosedImmersion` and
  `isEquivalence_locusMap_of_isOpenImmersion`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits SSet
  AlgebraicGeometry InfinityCat

noncomputable section

namespace DerivedGeometry.ClosedSupport

variable {k : Type u} [CommRing k]

open Prestack

/-! ### Classical points of de Rham points -/

/-- The point over the reduced quotient of the components under a point of `Y_dR`. -/
def deRhamClassicalPoint (Y : Prestack k) :
    (deRham Y).points ⟶ (classicalPoints Y.obj).left :=
  Subcomplex.lift ((fibreProduct Y.proj (animatedAlgebras.reducedPoints k)).ι ≫
    Y.points ◁ animatedAlgebras.reducedPiZero k) (by
      rintro d _ ⟨⟨x, hx⟩, rfl⟩
      exact hx)

/-- A point of `Y_dR` over `A` is a point of `Y` over the reduced quotient of `π₀ A`. -/
theorem isPullback_deRhamClassicalPoint (Y : Prestack k) :
    IsPullback (deRhamClassicalPoint Y) (deRham Y).proj (classicalPointsAlgebra Y.obj)
      (animatedAlgebras.reducedPiZero k) := by
  refine IsPullback.of_right ?_ (by ext d x; rfl)
    (isPullback_fibreProduct Y.proj (animatedAlgebras.ofAlgebraFunctor k))
  exact isPullback_fibreProduct Y.proj (animatedAlgebras.reducedPoints k)

/-- The classical point under a dg point of `Y_dR`. -/
def dgClassicalPoint (Y : Prestack k) :
    (dgPoints (deRham Y) : SSet.{u + 1}) ⟶ (classicalPoints Y.obj).left :=
  ((dgPoints (deRham Y)).ι ≫ fst _ _) ≫ deRhamClassicalPoint Y

/-- The reduced quotient of the components of a dg algebra. -/
abbrev dgReducedPiZero (k : Type u) [CommRing k] :
    DGAlgebra k ⟶ (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) :=
  toAnimated k ≫ animatedAlgebras.reducedPiZero k

/-- The dg points of `Y_dR` are the classical points of `Y` over the reduced quotients of the
components. -/
theorem isPullback_dgClassicalPoint (Y : Prestack k) :
    IsPullback (dgClassicalPoint Y) (dgPoints.algebra (deRham Y))
      (classicalPointsAlgebra Y.obj) (dgReducedPiZero k) :=
  (isPullback_dgPoints (deRham Y)).paste_horiz (isPullback_deRhamClassicalPoint Y)

/-- The classical points of a prestack form a left fibration over algebras. -/
theorem leftFibrations_classicalPointsAlgebra (Y : Prestack k) :
    leftFibrations (classicalPointsAlgebra Y.obj) :=
  MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (isPullback_fibreProduct Y.proj (animatedAlgebras.ofAlgebraFunctor k)) Y.property

/-- Maps of prestacks act on classical points of de Rham points. -/
theorem dgPointsMap_dgClassicalPoint {Y Y' : Prestack k} (f : Y ⟶ Y') :
    dgPointsMap (deRhamMap f) ≫ dgClassicalPoint Y' =
      dgClassicalPoint Y ≫ classicalPointsMap f.hom := by
  ext d x
  rfl

/-! ### Loci -/

variable {X₀ : Over (Spec (CommRingCat.of k))}

/-- The image of a point of a scheme in an algebra. -/
def pointRange (z : ((Scheme.schemePoints (CommRingCat.of k)).obj X₀).Elements) :
    Set X₀.left :=
  Set.range (z.2 : _ ⟶ X₀).left

/-- The image of a point shrinks along a map of algebras. -/
theorem pointRange_subset {z w : ((Scheme.schemePoints (CommRingCat.of k)).obj X₀).Elements}
    (g : z ⟶ w) : pointRange w ⊆ pointRange z := by
  intro x hx
  rw [pointRange, ← g.property] at hx
  obtain ⟨y, rfl⟩ := hx
  exact ⟨((algSpec (CommRingCat.of k)).map g.val.op).left y, rfl⟩

/-- The points of a scheme with image in a subset. -/
def schemeLocus (T : Set X₀.left) : Set ((schemePointsNerve X₀) _⦋0⦌) :=
  nerveVertices fun z => pointRange z ⊆ T

/-- The points with image in a subset are closed under targets of edges. -/
theorem schemeLocus_closed (T : Set X₀.left) (a b : (schemePointsNerve X₀) _⦋0⦌)
    (g : Edge a b) (ha : a ∈ schemeLocus T) : b ∈ schemeLocus T :=
  (pointRange_subset (nerve.homEquiv g)).trans ha

variable {X : Prestack k} (eX : (classicalPoints X.obj).left ⟶ schemePointsNerve X₀)

/-- The image in the underlying scheme of a dg point of `X_dR`. -/
def dgPointRange (b : (dgPoints (deRham X) : SSet.{u + 1}) _⦋0⦌) : Set X₀.left :=
  pointRange (nerveEquiv (eX.app _ ((dgClassicalPoint X).app _ b)))

/-- The classical points with image in a subset. -/
def classicalLocus (T : Set X₀.left) : Set ((classicalPoints X.obj).left _⦋0⦌) :=
  eX.app _ ⁻¹' schemeLocus T

/-- The dg points of `X_dR` with image in a subset. -/
def pointLocus (T : Set X₀.left) : Set ((dgPoints (deRham X) : SSet.{u + 1}) _⦋0⦌) :=
  (dgClassicalPoint X).app _ ⁻¹' classicalLocus eX T

/-- A dg point is in a locus exactly when its image is in the subset. -/
theorem mem_pointLocus_iff (T : Set X₀.left)
    (b : (dgPoints (deRham X) : SSet.{u + 1}) _⦋0⦌) :
    b ∈ pointLocus eX T ↔ dgPointRange eX b ⊆ T :=
  Iff.rfl

/-- The classical locus is closed under targets of edges. -/
theorem classicalLocus_closed (T : Set X₀.left) (a b : (classicalPoints X.obj).left _⦋0⦌)
    (g : Edge a b) (ha : a ∈ classicalLocus eX T) : b ∈ classicalLocus eX T :=
  schemeLocus_closed T _ _ (g.map eX) ha

/-- The dg locus is closed under targets of edges. -/
theorem pointLocus_closed (T : Set X₀.left) (a b : (dgPoints (deRham X) : SSet.{u + 1}) _⦋0⦌)
    (g : Edge a b) (ha : a ∈ pointLocus eX T) : b ∈ pointLocus eX T :=
  classicalLocus_closed eX T _ _ (g.map (dgClassicalPoint X)) ha

/-- The dg points in a locus are a left fibration in those of `X_dR`. -/
theorem leftFibrations_pointLocus_ι (T : Set X₀.left) :
    leftFibrations (InfinityCat.fullSubcomplex _ (pointLocus eX T)).ι :=
  leftFibrations_fullSubcomplex_ι _ (pointLocus_closed eX T)

/-! ### The locus of a subscheme -/

variable {Z₀ : Over (Spec (CommRingCat.of k))} {Z : Prestack k}
  {eZ : (classicalPoints Z.obj).left ⟶ schemePointsNerve Z₀} {i : Z ⟶ X} {i₀ : Z₀ ⟶ X₀}
  (hi : IsUnderlyingMap i.hom eZ eX i₀)

include hi in
/-- The classical points of `Z` land in the locus of `Z` of those of `X`. -/
theorem classicalPointsMap_mem_classicalLocus (z : (classicalPoints Z.obj).left _⦋0⦌) :
    (classicalPointsMap i.hom).app _ z ∈ classicalLocus eX (Set.range i₀.left) := by
  show eX.app _ ((classicalPointsMap i.hom).app _ z) ∈ schemeLocus _
  rw [show eX.app _ ((classicalPointsMap i.hom).app _ z) = _ from
    congrArg (fun m : (classicalPoints Z.obj).left ⟶ schemePointsNerve X₀ => m.app _ z) hi]
  rintro _ ⟨y, rfl⟩
  exact ⟨((nerveEquiv (eZ.app _ z)).2 : _ ⟶ Z₀).left y, rfl⟩

/-- The dg points of `Z_dR` as dg points of `X_dR` in the locus of `Z`. -/
def locusMap : (dgPoints (deRham Z) : SSet.{u + 1}) ⟶
    (InfinityCat.fullSubcomplex _ (pointLocus eX (Set.range i₀.left)) : SSet.{u + 1}) :=
  Subcomplex.lift (dgPointsMap (deRhamMap i)) (range_le_fullSubcomplex _ fun z => by
    exact classicalPointsMap_mem_classicalLocus eX hi ((dgClassicalPoint Z).app _ z))

/-- The dg points of `Z_dR` go to the locus of `Z` by the map of dg points. -/
theorem locusMap_ι :
    locusMap eX hi ≫ (InfinityCat.fullSubcomplex _ _).ι = dgPointsMap (deRhamMap i) :=
  rfl

/-- The locus map keeps the dg algebra. -/
theorem locusMap_algebra :
    locusMap eX hi ≫ (InfinityCat.fullSubcomplex _ _).ι ≫ dgPoints.algebra (deRham X) =
      dgPoints.algebra (deRham Z) := by
  rw [reassoc_of% locusMap_ι eX hi, dgPointsMap_algebra]

/-! ### The equivalence over reduced algebras -/

/-- The algebras that are reduced, as vertices of the nerve. -/
def reducedVertices (k : Type u) [CommRing k] :
    Set ((nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌) :=
  nerveVertices fun A : CommAlgCat.{u} k => _root_.IsReduced A

/-- The reduced quotients of the components, as reduced algebras. -/
def dgToReduced (k : Type u) [CommRing k] :
    DGAlgebra k ⟶ (InfinityCat.fullSubcomplex _ (reducedVertices k) : SSet.{u + 1}) :=
  Subcomplex.lift (dgReducedPiZero k)
    (range_le_fullSubcomplex _ fun _ => ReducedPoints.isReduced_quotient_nilradical)

/-- The classical points over reduced algebras. -/
abbrev reducedPointsSet (Y : Prestack k) : Set ((classicalPoints Y.obj).left _⦋0⦌) :=
  (classicalPointsAlgebra Y.obj).app _ ⁻¹' reducedVertices k

/-- The projection to reduced algebras of a set of classical points over reduced algebras. -/
def reducedProj (Y : Prestack k) {C : Set ((classicalPoints Y.obj).left _⦋0⦌)}
    (hC : C ⊆ reducedPointsSet Y) :
    (InfinityCat.fullSubcomplex _ C : SSet.{u + 1}) ⟶
      (InfinityCat.fullSubcomplex _ (reducedVertices k) : SSet.{u + 1}) :=
  InfinityCat.fullMap (classicalPointsAlgebra Y.obj) fun _ hx => hC hx

/-- The classical points over reduced algebras form a left fibration over them. -/
theorem leftFibrations_reducedProj (Y : Prestack k) :
    leftFibrations (reducedProj Y (subset_refl (reducedPointsSet Y))) :=
  MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (InfinityCat.isPullback_fullMap (Q := reducedVertices k) (classicalPointsAlgebra Y.obj)
      rfl).flip (leftFibrations_classicalPointsAlgebra Y)

/-- Those in a locus do as well. -/
theorem leftFibrations_reducedProj_inter (T : Set X₀.left) :
    leftFibrations (reducedProj X
      (C := classicalLocus eX T ∩ reducedPointsSet X) Set.inter_subset_right) := by
  have h₁ : leftFibrations (InfinityCat.fullMap (P := classicalLocus eX T ∩ reducedPointsSet X)
      (Q := reducedPointsSet X) (𝟙 _) fun _ hx => hx.2) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (InfinityCat.isPullback_fullMap_inter _)
      (leftFibrations_fullSubcomplex_ι _ (classicalLocus_closed eX T))
  exact MorphismProperty.comp_mem leftHornInclusions.rlp _ _ h₁ (leftFibrations_reducedProj X)

/-- A dg point of a de Rham prestack lies over a reduced algebra. -/
theorem dgClassicalPoint_mem_reduced (Y : Prestack k)
    (z : (dgPoints (deRham Y) : SSet.{u + 1}) _⦋0⦌) :
    (dgClassicalPoint Y).app _ z ∈ reducedPointsSet Y := by
  show (classicalPointsAlgebra Y.obj).app _ ((dgClassicalPoint Y).app _ z) ∈ reducedVertices k
  rw [show (classicalPointsAlgebra Y.obj).app _ ((dgClassicalPoint Y).app _ z) = _ from
    congrArg (fun m : (dgPoints (deRham Y) : SSet.{u + 1}) ⟶ _ => m.app _ z)
      (isPullback_dgClassicalPoint Y).w]
  exact ReducedPoints.isReduced_quotient_nilradical

/-- The dg points of a de Rham prestack in a locus, as classical points over reduced algebras. -/
def locusClassicalPoint (T : Set X₀.left) :
    (InfinityCat.fullSubcomplex _ (pointLocus eX T) : SSet.{u + 1}) ⟶
      (InfinityCat.fullSubcomplex _ (classicalLocus eX T ∩ reducedPointsSet X) :
        SSet.{u + 1}) :=
  InfinityCat.fullMap (dgClassicalPoint X) fun z hz => ⟨hz, dgClassicalPoint_mem_reduced X z⟩

/-- The dg points in a locus are the classical points in it over the reduced quotients. -/
theorem isPullback_locusClassicalPoint (T : Set X₀.left) :
    IsPullback (locusClassicalPoint eX T)
      ((InfinityCat.fullSubcomplex _ (pointLocus eX T)).ι ≫ dgPoints.algebra (deRham X))
      (reducedProj X (C := classicalLocus eX T ∩ reducedPointsSet X) Set.inter_subset_right)
      (dgToReduced k) := by
  have hP : pointLocus eX T =
      (dgClassicalPoint X).app _ ⁻¹' (classicalLocus eX T ∩ reducedPointsSet X) := by
    ext z
    exact ⟨fun hz => ⟨hz, dgClassicalPoint_mem_reduced X z⟩, fun hz => hz.1⟩
  exact isPullback_of_comp_mono (m := (InfinityCat.fullSubcomplex _ (reducedVertices k)).ι)
    ((InfinityCat.isPullback_fullMap (dgClassicalPoint X) hP).paste_vert
      (isPullback_dgClassicalPoint X))

/-- The dg points of a de Rham prestack, as classical points over reduced algebras. -/
def reducedClassicalPoint (Y : Prestack k) :
    (dgPoints (deRham Y) : SSet.{u + 1}) ⟶
      (InfinityCat.fullSubcomplex _ (reducedPointsSet Y) : SSet.{u + 1}) :=
  Subcomplex.lift (dgClassicalPoint Y)
    (range_le_fullSubcomplex _ (dgClassicalPoint_mem_reduced Y))

/-- The dg points of a de Rham prestack are the classical points over the reduced quotients. -/
theorem isPullback_reducedClassicalPoint (Y : Prestack k) :
    IsPullback (reducedClassicalPoint Y) (dgPoints.algebra (deRham Y))
      (reducedProj Y (subset_refl (reducedPointsSet Y))) (dgToReduced k) := by
  have h := InfinityCat.isPullback_fullMap (Q := reducedVertices k)
    (classicalPointsAlgebra Y.obj) (P := reducedPointsSet Y) rfl
  refine IsPullback.of_right (h₁₂ := (InfinityCat.fullSubcomplex _ _).ι)
    (h₂₂ := (InfinityCat.fullSubcomplex _ _).ι) ?_ ?_ h.flip
  · exact isPullback_dgClassicalPoint Y
  · exact (cancel_mono (InfinityCat.fullSubcomplex _ _).ι).1 (isPullback_dgClassicalPoint Y).w

/-- The points of a scheme over reduced algebras. -/
abbrev reducedElements (Y₀ : Over (Spec (CommRingCat.of k))) :
    ObjectProperty ((Scheme.schemePoints (CommRingCat.of k)).obj Y₀).Elements :=
  fun z => _root_.IsReduced z.1

/-- The points over reduced algebras with image in a subset. -/
abbrev reducedLocus (T : Set X₀.left) :
    ObjectProperty ((Scheme.schemePoints (CommRingCat.of k)).obj X₀).Elements :=
  fun z => pointRange z ⊆ T ∧ _root_.IsReduced z.1

/-- Composition with `i₀` lands in the points with image in the image of `i₀`. -/
def pushPoints (i₀ : Z₀ ⟶ X₀) :
    (reducedElements Z₀).FullSubcategory ⥤ (reducedLocus (Set.range i₀.left)).FullSubcategory :=
  ObjectProperty.lift _ ((reducedElements Z₀).ι ⋙
      CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map i₀))
    fun z => ⟨by
      rintro _ ⟨y, rfl⟩
      exact ⟨(z.obj.2 : _ ⟶ Z₀).left y, rfl⟩, z.property⟩

/-- Every map into `X₀` from a reduced affine scheme with image in that of `i₀` factors through
`i₀`. -/
def LiftsReducedPoints (i₀ : Z₀ ⟶ X₀) : Prop :=
  ∀ (R : CommAlgCat.{u} k), _root_.IsReduced R →
    ∀ s : (algSpec (CommRingCat.of k)).obj (op R) ⟶ X₀,
      Set.range s.left ⊆ Set.range i₀.left → ∃ t, t ≫ i₀ = s

/-- A closed immersion lifts reduced points with image in it. -/
theorem liftsReducedPoints_of_isClosedImmersion (i₀ : Z₀ ⟶ X₀) [IsClosedImmersion i₀.left] :
    LiftsReducedPoints i₀ := fun R hR s hs => by
  have : AlgebraicGeometry.IsReduced ((algSpec (CommRingCat.of k)).obj (op R)).left :=
    inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of R)))
  exact exists_lift_over_of_range_subset i₀ s hs

/-- An open immersion lifts reduced points with image in it. -/
theorem liftsReducedPoints_of_isOpenImmersion (i₀ : Z₀ ⟶ X₀) [IsOpenImmersion i₀.left] :
    LiftsReducedPoints i₀ := fun _ _ s hs =>
  ⟨Over.homMk (IsOpenImmersion.lift i₀.left s.left hs)
    (by rw [← Over.w i₀, IsOpenImmersion.lift_fac_assoc, Over.w s]),
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)⟩

/-- The points of a scheme in reduced algebras with image in a subscheme are its points. -/
theorem isEquivalence_pushPoints (i₀ : Z₀ ⟶ X₀) [Mono i₀.left] (hl : LiftsReducedPoints i₀) :
    (pushPoints i₀).IsEquivalence := by
  have : Mono i₀ := Over.mono_of_mono_left i₀
  have : (pushPoints i₀).Faithful := ⟨fun h => ObjectProperty.hom_ext _
    (CategoryOfElements.ext _ _ _ (congrArg (fun m => m.hom.val) h))⟩
  have : (pushPoints i₀).Full := ⟨fun {z w} g =>
    ⟨ObjectProperty.homMk ⟨g.hom.val, (cancel_mono i₀).1
      ((Category.assoc _ _ _).trans g.hom.property)⟩, rfl⟩⟩
  have : (pushPoints i₀).EssSurj := ⟨fun x => by
    obtain ⟨t, ht⟩ := hl x.obj.1 x.property.2 x.obj.2 x.property.1
    refine ⟨⟨⟨x.obj.1, t⟩, x.property.2⟩, ⟨ObjectProperty.isoMk _ (eqToIso ?_)⟩⟩
    exact Functor.Elements.ext _ _ rfl ((Functor.map_id_apply _ _ _).trans ht)⟩
  exact {}

/-- Invertible edges of a nerve keep reduced points with image in a subset. -/
theorem reducedLocus_closed (T : Set X₀.left) (a b : (schemePointsNerve X₀) _⦋0⦌)
    (g : Edge a b) (hg : InfinityCat.IsInvertibleEdge g)
    (hb : b ∈ nerveVertices (reducedLocus T)) : a ∈ nerveVertices (reducedLocus T) := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective a
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective b
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective g
  have : IsIso f := isIso_of_isInvertibleEdge_edgeMk f hg
  refine ⟨(pointRange_subset (inv f)).trans hb.1, ?_⟩
  have hy : _root_.IsReduced y.1 := hb.2
  have : IsIso f.val := inferInstanceAs (IsIso ((CategoryOfElements.π _).map f))
  exact @isReduced_of_injective _ _ _ _ _ _ _ f.val.hom
    (ConcreteCategory.bijective_of_isIso f.val).1 hy

/-- Invertible edges of a nerve keep reduced points. -/
theorem reducedElements_closed (Y₀ : Over (Spec (CommRingCat.of k)))
    (a b : (schemePointsNerve Y₀) _⦋0⦌) (g : Edge a b) (hg : InfinityCat.IsInvertibleEdge g)
    (hb : b ∈ nerveVertices (reducedElements Y₀)) : a ∈ nerveVertices (reducedElements Y₀) :=
  (reducedLocus_closed Set.univ a b g hg ⟨Set.subset_univ _, hb⟩).2

/-- An identification with scheme points keeps the algebra. -/
theorem mem_reducedPointsSet_iff {Y : Prestack k} {Y₀ : Over (Spec (CommRingCat.of k))}
    {e : (classicalPoints Y.obj).left ⟶ schemePointsNerve Y₀}
    (he : IsUnderlyingScheme Y.obj Y₀ e) (v : (classicalPoints Y.obj).left _⦋0⦌) :
    v ∈ reducedPointsSet Y ↔ e.app _ v ∈ nerveVertices (reducedElements Y₀) := by
  show (classicalPointsAlgebra Y.obj).app _ v ∈ reducedVertices k ↔ _
  rw [← he.1]
  exact Iff.rfl

variable (hX : IsUnderlyingScheme X.obj X₀ eX) (hZ : IsUnderlyingScheme Z.obj Z₀ eZ)

/-- The classical points of `Z` over reduced algebras as points of `X` in the locus of `Z`. -/
def reducedPointsMap : (InfinityCat.fullSubcomplex _ (reducedPointsSet Z) : SSet.{u + 1}) ⟶
    (InfinityCat.fullSubcomplex _
      (classicalLocus eX (Set.range i₀.left) ∩ reducedPointsSet X) : SSet.{u + 1}) :=
  InfinityCat.fullMap (classicalPointsMap i.hom) fun z hz =>
    ⟨classicalPointsMap_mem_classicalLocus eX hi z, hz⟩

include hX hZ in
/-- The classical points of `Z` over reduced algebras are those of `X` in the locus of `Z`, over
reduced algebras. -/
theorem isEquivalenceOver_reducedPointsMap [Mono i₀.left] (hl : LiftsReducedPoints i₀) :
    IsEquivalenceOver (reducedProj Z (subset_refl (reducedPointsSet Z)))
      (reducedProj X (C := classicalLocus eX (Set.range i₀.left) ∩ reducedPointsSet X)
        Set.inter_subset_right) (reducedPointsMap eX hi) := by
  let T := Set.range i₀.left
  have hZset : reducedPointsSet Z = eZ.app _ ⁻¹' nerveVertices (reducedElements Z₀) :=
    Set.ext fun v => mem_reducedPointsSet_iff hZ v
  have hXset : classicalLocus eX T ∩ reducedPointsSet X =
      eX.app _ ⁻¹' nerveVertices (reducedLocus T) :=
    Set.ext fun v => and_congr_right fun _ => mem_reducedPointsSet_iff hX v
  let toX := fullToNerve (reducedElements Z₀) ≫ nerveMap (pushPoints i₀) ≫
    nerveToFull (reducedLocus T)
  have hE : IsEquivalence toX := by
    have := isEquivalence_pushPoints i₀ hl
    have : IsIso (fullToNerve (reducedElements Z₀)) :=
      ⟨nerveToFull _, fullToNerve_nerveToFull _, nerveToFull_fullToNerve _⟩
    have : IsIso (nerveToFull (reducedLocus T)) :=
      ⟨fullToNerve _, nerveToFull_fullToNerve _, fullToNerve_nerveToFull _⟩
    exact (isEquivalence_of_isIso_map _).comp ((isEquivalence_nerveMap_of_isEquivalence _).comp
      (isEquivalence_of_isIso_map _))
  have hcomp : reducedPointsMap eX hi ≫ InfinityCat.fullMap eX (fun x hx => hXset.subset hx) =
      InfinityCat.fullMap eZ (fun x hx => hZset.subset hx) ≫ toX := by
    refine (cancel_mono (InfinityCat.fullSubcomplex _ _).ι).1 ?_
    change (InfinityCat.fullSubcomplex _ (reducedPointsSet Z)).ι ≫ classicalPointsMap i.hom ≫ eX =
      (InfinityCat.fullSubcomplex _ (reducedPointsSet Z)).ι ≫ eZ ≫
        nerveMap (CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map i₀))
    rw [show classicalPointsMap i.hom ≫ eX = _ from hi]
  have he : IsEquivalence (reducedPointsMap eX hi) := by
    refine IsEquivalence.of_comp_right (hX.2.fullMap hXset (reducedLocus_closed T)) ?_
    rw [hcomp]
    exact (hZ.2.fullMap hZset (reducedElements_closed Z₀)).comp hE
  exact he.isEquivalenceOver
    (isCoCartesianFibration_of_leftFibrations (leftFibrations_reducedProj Z))
    (isCoCartesianFibration_of_leftFibrations (leftFibrations_reducedProj_inter eX T))
    ((cancel_mono (InfinityCat.fullSubcomplex _ _).ι).1 rfl)

include hX hZ in
/-- The dg points of `Z_dR` are those of `X_dR` in the locus of `Z`. -/
theorem isEquivalence_locusMap [Quasicategory (DGAlgebra k)] [Mono i₀.left]
    (hl : LiftsReducedPoints i₀) :
    IsEquivalence (locusMap eX hi) := by
  have := (leftFibrations_reducedProj Z).innerFibration
  have := (leftFibrations_reducedProj_inter eX (Set.range i₀.left)).innerFibration
  exact (isEquivalenceOver_reducedPointsMap eX hi hX hZ hl).isEquivalence_baseChange
    (isPullback_reducedClassicalPoint Z) (isPullback_locusClassicalPoint eX (Set.range i₀.left))
    ((cancel_mono (InfinityCat.fullSubcomplex _ _).ι).1 (dgPointsMap_dgClassicalPoint i))
    (locusMap_algebra eX hi)

include hX hZ in
/-- For a closed immersion, the dg points of `Z_dR` are those of `X_dR` in `Z`. -/
theorem isEquivalence_locusMap_of_isClosedImmersion [Quasicategory (DGAlgebra k)]
    [IsClosedImmersion i₀.left] : IsEquivalence (locusMap eX hi) :=
  isEquivalence_locusMap eX hi hX hZ (liftsReducedPoints_of_isClosedImmersion i₀)

include hX hZ in
/-- For an open immersion, the dg points of the open are those of `X_dR` in it. -/
theorem isEquivalence_locusMap_of_isOpenImmersion [Quasicategory (DGAlgebra k)]
    [IsOpenImmersion i₀.left] : IsEquivalence (locusMap eX hi) :=
  isEquivalence_locusMap eX hi hX hZ (liftsReducedPoints_of_isOpenImmersion i₀)

end DerivedGeometry.ClosedSupport

end
