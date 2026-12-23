import Canon.DerivedGeometry.ArtinStack
import Canon.DerivedGeometry.Etale.Sanity
import Canon.DerivedGeometry.LocallyAlmostFiniteType
import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.SmoothPoints
import Canon.Lemmas.DerivedGeometry.AffineMorphism.AnyBaseChange
import Canon.Lemmas.DerivedGeometry.AffineMorphism.OverAffine
import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.ArtinStack.AffineDiagonal
import Canon.Lemmas.DerivedGeometry.ArtinStack.DerivedSchemes
import Canon.Lemmas.DerivedGeometry.BaseChange.PointSlice
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.FiniteGroup
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.DerivedGeometry.QCohSmall.DGPointOpens
import Canon.Lemmas.DerivedGeometry.SliceTriangle
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothPointInvariance
import Canon.Lemmas.DerivedGeometry.SmoothPoints.AffineOpens
import Canon.Lemmas.DerivedGeometry.SmoothPoints.CommonRefinement
import Canon.Lemmas.DerivedGeometry.SmoothPoints.FiniteType
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SmoothCoverDescent
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SmoothEdgeBaseChange
import Canon.Lemmas.DerivedGeometry.SmoothPointsInitial
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscreteAlgebras
import Canon.Lemmas.InfinityCat.AltSliceQuasicategory
import Canon.Lemmas.InfinityCat.EdgeSubcomplexEquivalence
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.FurtherNotions.DerivedSchemes.DoubledLine
import Canon.Lemmas.FurtherNotions.DerivedSchemes.DoubledPlane
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Tests for the affines smooth over a prestack

* Over an affine, a point is smooth exactly when its map of algebras is: so the affine line is
  smooth over the point, infinite-dimensional affine space and the origin of the line are not.
* Smooth points compose, are stable under base change along every map of prestacks, and are found
  locally for étale coverings of the affine points.
* Affine opens are smooth.  So the line with doubled origin, which is not affine, is covered by two
  affines smooth over it.
* The trivial torsor is a smooth point of the stack of torsors under a finite group, which is no
  scheme.
* In the prestack with two points over every algebra and no maps between them no point is
  smooth, the fibre product with the other point being empty: so no affine is smooth over it.
* A smooth map of algebras between two affines smooth over `Y` is an edge, and other maps are not:
  the origin is a map between two affines smooth over the point.
* In characteristic zero the presentation by dg algebras is harmless: the smooth dg points are
  equivalent to the affines smooth over `Y` given by animated algebras.
* Over a prestack locally almost of finite type they are of finite type.
* Over an Artin stack with affine diagonal the vertices are all affines smooth over it. Where the
  diagonal is not affine there are fewer: the plane with doubled origin has a chart, a copy of the
  plane, that is no vertex.
-/

namespace DerivedGeometry.SmoothPointsSanity

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  animatedAlgebras
open SSet.Truncated.HomotopyCategory (homMk)

variable {k : Type u} [CommRing k]

/-! ### Smooth points -/

/-- A smooth point has an affine map from its affine. -/
theorem IsSmoothPoint.isAffineMorphism {Y : Prestack k} {y : Y.points _⦋0⦌}
    (h : Prestack.IsSmoothPoint Y y) :
    IsAffineMorphism (altSlice.forget (SSet.const y : Δ[0] ⟶ Y.points)) :=
  fun z => (h.exists_initial z).imp fun _ hc => hc.1

/-- An initial point is smooth: its base changes are identities. -/
theorem isSmoothPoint_of_isHomInitial (Y : Prestack k) [Quasicategory Y.points]
    {a : Y.points _⦋0⦌} (ha : IsHomInitial Y.points a) : Prestack.IsSmoothPoint Y a :=
  Prestack.isSmoothPoint_of_isHomInitial Y ha

/-- Example: the identity point of `Spec A` is smooth, `Spec A` being smooth over itself. -/
theorem isSmoothPoint_identityPoint (A : (animatedAlgebras k) _⦋0⦌) :
    Prestack.IsSmoothPoint (Prestack.Spec A) (Prestack.Spec.identityPoint A) :=
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (Prestack.Spec A).points :=
    inferInstanceAs (Quasicategory (altSlice (SSet.const A : Δ[0] ⟶ animatedAlgebras k)))
  isSmoothPoint_of_isHomInitial (Prestack.Spec A)
    (HomInitial.isStronglyInitial_identity A).isHomInitial

/-- A smooth point of an affine is a smooth map of algebras. -/
theorem isSmooth_of_isSmoothPoint_edgePoint {e : (animatedAlgebras k) _⦋1⦌}
    (h : Prestack.IsSmoothPoint (Prestack.Spec ((animatedAlgebras k).δ 1 e)) (edgePoint e)) :
    IsSmooth e := by
  have := animatedAlgebras.quasicategory k
  have hi := HomInitial.isStronglyInitial_identity ((animatedAlgebras k).δ 1 e)
  obtain ⟨m⟩ := hi.nonempty_edge (edgePoint e)
  exact (slice_edge_mem_iff (S := {e | IsSmooth e}) Prestack.isSmooth_δ_one
    isSmooth_of_isInvertibleEdge e m).1 (IsAffineMorphismWith.edge_mem
      (q := (Prestack.Spec _).proj) (Prestack.Spec _).property Prestack.isSmooth_δ_one
      isSmooth_of_isInvertibleEdge hi h m)

/-- **Composition**: an affine smooth over an affine smooth over `Y` is smooth over `Y`. -/
theorem isSmoothPoint_of_isSmooth [Algebra ℚ k] {Y : Prestack k} {y y' : Y.points _⦋0⦌}
    (hy : Prestack.IsSmoothPoint Y y) (e : Edge y y') (he : IsSmooth (Y.proj.app _ e.edge)) :
    Prestack.IsSmoothPoint Y y' :=
  hy.of_isSmooth_edge (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) e he

/-- **Over an affine the smooth points are the smooth maps of algebras**, in characteristic zero. -/
theorem isSmoothPoint_edgePoint_iff [Algebra ℚ k] (e : (animatedAlgebras k) _⦋1⦌) :
    Prestack.IsSmoothPoint (Prestack.Spec ((animatedAlgebras k).δ 1 e)) (edgePoint e) ↔
      IsSmooth e := by
  refine ⟨isSmooth_of_isSmoothPoint_edgePoint, fun h => ?_⟩
  have := animatedAlgebras.quasicategory k
  obtain ⟨m⟩ := (HomInitial.isStronglyInitial_identity
    ((animatedAlgebras k).δ 1 e)).nonempty_edge (edgePoint e)
  exact isSmoothPoint_of_isSmooth (isSmoothPoint_identityPoint _) m
    ((slice_edge_mem_iff (S := {e | IsSmooth e}) Prestack.isSmooth_δ_one
      isSmooth_of_isInvertibleEdge e m).2 h)

/-- Example: the affine line is smooth over the point, and not étale. -/
theorem isSmoothPoint_affineLine [Nontrivial k] [Algebra ℚ k] :
    Prestack.IsSmoothPoint (Prestack.Spec ((animatedAlgebras k).δ 1
        (DiscreteValues.discreteEdge (EtaleSanity.adjoinVariable (k := k)))))
      (edgePoint (DiscreteValues.discreteEdge (EtaleSanity.adjoinVariable (k := k)))) ∧
    ¬ IsEtale (DiscreteValues.discreteEdge (EtaleSanity.adjoinVariable (k := k))) :=
  ⟨(isSmoothPoint_edgePoint_iff _).2 EtaleSanity.isSmooth_adjoinVariable,
    EtaleSanity.not_isEtale_adjoinVariable⟩

/-- A flat point that is not smooth: affine space with infinitely many coordinates. -/
theorem not_isSmoothPoint_adjoinVariables [Nontrivial k] :
    ¬ Prestack.IsSmoothPoint (Prestack.Spec ((animatedAlgebras k).δ 1
        (DiscreteValues.discreteEdge (CommAlgCat.ofHom (Algebra.ofId k
          (MvPolynomial (ULift.{u} ℕ) k)) : CommAlgCat.of k k ⟶ _))))
      (edgePoint (DiscreteValues.discreteEdge (CommAlgCat.ofHom (Algebra.ofId k
          (MvPolynomial (ULift.{u} ℕ) k)) : CommAlgCat.of k k ⟶ _))) := fun h =>
  EtaleSanity.not_isSmooth_adjoinVariables (isSmooth_of_isSmoothPoint_edgePoint h)

/-- A point that is not smooth although its algebra is nonzero: the origin of the affine line. -/
theorem not_isSmoothPoint_evalZero [Nontrivial k] :
    ¬ Prestack.IsSmoothPoint (Prestack.Spec ((animatedAlgebras k).δ 1
        (DiscreteValues.discreteEdge (EtaleSanity.evalZero (k := k)))))
      (edgePoint (DiscreteValues.discreteEdge (EtaleSanity.evalZero (k := k)))) := fun h =>
  EtaleSanity.not_isSmooth_evalZero (isSmooth_of_isSmoothPoint_edgePoint h)

/-- A point that is not smooth: in the prestack with two points the affine of either does not meet
the other point, so the fibre product there is empty. -/
theorem not_isSmoothPoint_twoPoints (v : (Prestack.twoPoints k).points _⦋0⦌) :
    ¬ Prestack.IsSmoothPoint (Prestack.twoPoints k) v := by
  intro h
  obtain ⟨w, hw⟩ := Prestack.twoPoints.exists_ne v
  obtain ⟨c, -⟩ := h.exists_initial w
  refine hw ((Prestack.twoPoints.label_eq_of_edge (slicePointEdge c.1.1)).trans ?_)
  exact (congrArg (fun p => p.2) c.2).trans
    (Prestack.twoPoints.label_eq_of_edge (slicePointEdge c.1.2)).symm

/-- **Base change**: when the base change to `Z` of an affine smooth over `Y` is affine, it is
smooth over `Z`. -/
theorem isSmoothPoint_baseChange {Y Z : Prestack k} (G : Z ⟶ Y) {y : Y.points _⦋0⦌}
    (hy : Prestack.IsSmoothPoint Y y)
    {c : (Limits.pullback (altSlice.forget (SSet.const y : Δ[0] ⟶ Y.points))
      (Prestack.Hom.points G) : SSet.{u + 1}) _⦋0⦌} (hc : IsStronglyInitial c) :
    Prestack.IsSmoothPoint Z
      ((Limits.pullback.snd (altSlice.forget _) (Prestack.Hom.points G)).app _ c) := by
  have := animatedAlgebras.quasicategory k
  have := Prestack.pointSlice.quasicategory_base Y
  have := Prestack.pointSlice.quasicategory_base Z
  have hl := altSlice.leftFibrations_forget (SSet.const y : Δ[0] ⟶ Y.points)
  exact (IsAffineMorphismWith.baseChange Prestack.isSmooth_δ_one isSmooth_of_isInvertibleEdge
    Y.property Z.property (Prestack.Hom.points_proj G) hl hy
    (IsPullback.of_hasPullback _ _)).of_isStronglyInitial Prestack.isSmooth_δ_one
      isSmooth_of_isInvertibleEdge Z.property
      (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hl)
      (altSlice.leftFibrations_forget _) hc (HomInitial.isStronglyInitial_identity _)
      (SSet.yonedaEquiv_const _)

/-- **Locality**: a point with affine map to `Y` is smooth if its base change to an étale covering
of each affine point is. -/
theorem isSmoothPoint_of_etaleCoverings [Algebra ℚ k] {Y : Prestack k} {y : Y.points _⦋0⦌}
    (ha : IsAffineMorphism (altSlice.forget (SSet.const y : Δ[0] ⟶ Y.points)))
    (h : ∀ z : Y.points _⦋0⦌, ∃ (z' : Y.points _⦋0⦌) (e : SSet.Edge z z')
      (c : (pointFibreProduct (altSlice.forget (SSet.const y : Δ[0] ⟶ Y.points)) z' :
        SSet.{u + 1}) _⦋0⦌), Y.proj.app _ e.edge ∈ etaleCoverings k ∧ IsStronglyInitial c ∧
          IsSmooth (Y.proj.app _ (pointFibreProduct.edge c))) :
    Prestack.IsSmoothPoint Y y := by
  have := animatedAlgebras.quasicategory k
  have := Prestack.pointSlice.quasicategory_base Y
  refine isAffineMorphismWith_of_locally_smooth
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) Y.property
    (altSlice.leftFibrations_forget _) ha fun z => ?_
  obtain ⟨z', e, c, he, hc, hS⟩ := h z
  obtain ⟨v, i, hv, hi⟩ := exists_edge_slice_of_pointFibreProduct (S := {e | IsSmooth e}) Y.property
    Prestack.isSmooth_δ_one isSmooth_of_isInvertibleEdge hc hS
  exact ⟨z', e, he, _, altSlice.forget _, sliceIdentity z', altSlice.leftFibrations_forget _,
    HomInitial.isStronglyInitial_identity z', SSet.yonedaEquiv_const z', v, i, hv, hi⟩

/-- **Affine opens are smooth** over a prestack with affine diagonal, in characteristic zero. -/
theorem isSmoothPoint_of_isAffineOpenPoint [Algebra ℚ k] {Y : Prestack k}
    (hY : HasAffineDiagonal Y.proj) {y : Y.points _⦋0⦌} (hy : Prestack.IsAffineOpenPoint Y y) :
    Prestack.IsSmoothPoint Y y :=
  Prestack.isSmoothPoint_of_isAffineOpenPoint
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) hY hy

/-- Example: two copies of `Spec k` glued where `x` is invertible, for `k = K[x]` the line with
doubled origin.  This is not affine, and the two copies are smooth over it and cover it. -/
theorem exists_isSmoothPoint_doubledLine [IsDomain k] [Algebra ℚ k] {x : k} (hx : x ≠ 0)
    (hu : ¬ IsUnit x) :
    (¬ ∃ v : (FurtherNotions.doubledPrestack (PrimeSpectrum.basicOpen x)).points _⦋0⦌,
      IsStronglyInitial v) ∧
    ∃ y : Fin 2 → (FurtherNotions.doubledPrestack (PrimeSpectrum.basicOpen x)).points _⦋0⦌,
      (∀ i, Prestack.IsSmoothPoint _ (y i)) ∧
        ∀ z, IsField (pointRing (animatedAlgebras.piZero k)
          (FurtherNotions.doubledPrestack (PrimeSpectrum.basicOpen x)).proj z) →
            ∃ i, Nonempty (Edge (y i) z) := by
  obtain ⟨M, hM, hxM⟩ := exists_max_ideal_of_mem_nonunits hu
  refine ⟨FurtherNotions.not_exists_isStronglyInitial_doubledPrestack hx le_rfl fun h =>
    h.ge (Set.mem_univ (⟨M, hM.isPrime⟩ : PrimeSpectrum k)) hxM, ?_⟩
  let U : (AlgebraicGeometry.Spec (CommRingCat.of k)).Opens := PrimeSpectrum.basicOpen x
  have key : ∀ (i : Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))) ⟶
      FurtherNotions.doubledScheme U) [AlgebraicGeometry.IsOpenImmersion i.left],
      ∃ y, Prestack.IsSmoothPoint (FurtherNotions.doubledPrestack U) y ∧
        ∀ z, z ∈ FurtherNotions.elementsIn (fun R => {FurtherNotions.sectionPoint i R}) →
          Nonempty (Edge y z) := fun i _ => by
    obtain ⟨y, hy⟩ := FurtherNotions.isAffineSubprestack_elementsIn (FurtherNotions.map_sectionPoint i)
    refine ⟨y.1, isSmoothPoint_of_isAffineOpenPoint
      (FurtherNotions.hasAffineDiagonal_doubledPrestack rfl)
      ⟨_, FurtherNotions.isZariskiOpen_elementsIn (FurtherNotions.exists_opens_sectionPoint i), y.2, hy⟩,
      fun z hz => ?_⟩
    obtain ⟨e⟩ := hy.nonempty_edge ⟨z, (vertex_mem_fullSubcomplex_iff _).2 hz⟩
    exact ⟨e.map (InfinityCat.fullSubcomplex _ _).ι⟩
  obtain ⟨y₀, h₀, h₀'⟩ := key (FurtherNotions.firstCopy U)
  obtain ⟨y₁, h₁, h₁'⟩ := key (FurtherNotions.secondCopy U)
  refine ⟨![y₀, y₁], fun i => ?_, fun z hz => ?_⟩
  · fin_cases i
    exacts [h₀, h₁]
  · let := hz.toField
    exact (FurtherNotions.eq_sectionPoint_or U (FurtherNotions.elementAt z)).elim
      (fun h => ⟨0, h₀' z h⟩) fun h => ⟨1, h₁' z h⟩

/-- Example: the torsors under a finite group `Γ` form a stack that is no scheme unless `Γ` is
trivial, and the trivial torsor, its map from the point, is a smooth point. -/
theorem isSmoothPoint_trivialTorsor (K : Type u) [Field K] [Algebra ℚ K] (Γ : Type) [Fintype Γ]
    [DecidableEq Γ] [Group Γ] [Nontrivial Γ] :
    ¬ Prestack.IsQuasiCompactScheme (finiteGroupTorsors K Γ) ∧
      Prestack.IsSmoothPoint (finiteGroupTorsors K Γ) (torsorPrestack.trivialPoint K _) :=
  ⟨not_isQuasiCompactScheme_finiteGroupTorsors K Γ,
    torsorPrestack.isSmoothPoint (torsorPrestack.isStronglyInitial_trivialPoint K _)⟩

/-! ### The category of affines smooth over a prestack -/

/-- A vertex is an affine smooth over `Y` exactly when its point is smooth. -/
theorem mem_smoothPoints_vertex_iff (Y : Prestack k)
    (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    y ∈ (Prestack.smoothPoints Y).obj (op ⦋0⦌) ↔
      Prestack.IsSmoothPoint Y ((Prestack.dgPoints.point Y).app _ y) := by
  have h₁ : (Prestack.dgPoints Y : SSet.{u + 1}).δ 1
      ((Prestack.dgPoints Y : SSet.{u + 1}).σ 0 y) = y :=
    SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) y
  have h₀ : (Prestack.dgPoints Y : SSet.{u + 1}).δ 0
      ((Prestack.dgPoints Y : SSet.{u + 1}).σ 0 y) = y :=
    SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) y
  refine ⟨fun h => ?_, fun h e => ?_⟩
  · have := (h (SimplexCategory.σ 0)).1
    exact h₁ ▸ this
  · obtain rfl : e = SimplexCategory.σ 0 := Subsingleton.elim _ _
    refine ⟨h₁.symm ▸ h, h₀.symm ▸ h, ?_⟩
    rw [NatTrans.naturality_apply (Prestack.dgPoints.point Y ≫ Y.proj) _ y]
    exact isSmooth_σ _

/-- The edges are the smooth maps of algebras between affines smooth over `Y`. -/
theorem mem_smoothPoints_edge_iff (Y : Prestack k)
    {x y : (Prestack.smoothPoints Y : SSet.{u + 1}) _⦋0⦌} (e : Edge x.1 y.1) :
    e.edge ∈ (Prestack.smoothPoints Y).obj (op ⦋1⦌) ↔
      IsSmooth ((Prestack.dgPoints.point Y ≫ Y.proj).app _ e.edge) := by
  have hv : ∀ {v w : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌}, v = w →
      w ∈ (Prestack.smoothPoints Y).obj (op ⦋0⦌) →
        Prestack.IsSmoothPoint Y ((Prestack.dgPoints.point Y).app _ v) := fun h hw =>
    (mem_smoothPoints_vertex_iff Y _).1 (h ▸ hw)
  exact ⟨fun he => (edge_mem_of_mem_edgeSubcomplex he).2.2, fun h =>
    edge_mem_edgeSubcomplex e ⟨hv e.src_eq x.2, hv e.tgt_eq y.2, h⟩⟩

/-- Example: so the dg identity point of `Spec` of a semifree algebra is an affine smooth over
it. -/
theorem dgIdentityPoint_mem_smoothPoints (R : (DGAlgebra k) _⦋0⦌) :
    Prestack.Spec.dgIdentityPoint R ∈
      (Prestack.smoothPoints (Prestack.Spec ((toAnimated k).app _ R))).obj (op ⦋0⦌) :=
  (mem_smoothPoints_vertex_iff _ _).2 (isSmoothPoint_identityPoint _)

/-- No affine is smooth over the prestack with two points. -/
theorem not_mem_smoothPoints_twoPoints
    (y : (Prestack.dgPoints (Prestack.twoPoints k) : SSet.{u + 1}) _⦋0⦌) :
    y ∉ (Prestack.smoothPoints (Prestack.twoPoints k)).obj (op ⦋0⦌) := fun h =>
  not_isSmoothPoint_twoPoints _ ((mem_smoothPoints_vertex_iff _ _).1 h)

/-- **Over an Artin stack with affine diagonal** the vertices are all affines smooth over it. -/
theorem mem_smoothPoints_iff_isSmoothOver {Y : Prestack k} (hY : Prestack.IsArtinStack Y)
    (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    y ∈ (Prestack.smoothPoints Y).obj (op ⦋0⦌) ↔
      Prestack.IsSmoothOver Y ((Prestack.dgPoints.point Y).app _ y) :=
  (mem_smoothPoints_vertex_iff Y y).trans hY.isSmoothOver_iff.symm

/-- Two affine parts meet in an affine part if the affine of the second is affine over the
prestack. -/
theorem isAffineSubprestack_inter {Y : SSet.{u + 1}} [Quasicategory Y] {P Q : Set (Y _⦋0⦌)}
    (hP : ∀ x y, Edge x y → x ∈ P → y ∈ P) (hQ : ∀ x y, Edge x y → x ∈ Q → y ∈ Q)
    (hPa : IsAffineSubprestack P) {d : (InfinityCat.fullSubcomplex Y Q : SSet.{u + 1}) _⦋0⦌}
    (hd : IsStronglyInitial d)
    (h : IsAffineMorphism (altSlice.forget (SSet.const d.1 : Δ[0] ⟶ Y))) :
    IsAffineSubprestack (P ∩ Q) := by
  obtain ⟨c, hc⟩ := hPa
  refine (exists_isStronglyInitial_iff_of_iso
    (isPullback_fullSubcomplex_inter P Q).isoPullback).2
      ((exists_isStronglyInitial_pullback_iff (leftFibrations_fullSubcomplex_ι Q hQ) hd _).2 ?_)
  obtain ⟨s, hs, hsd⟩ := exists_slice_vertex d.1
  have h' := (exists_isStronglyInitial_iff_of_iso (Limits.pullbackSymmetry _ _)).2
    ((exists_isStronglyInitial_pullback_iff (leftFibrations_fullSubcomplex_ι P hP) hc _).2
      (isAffineMorphism_iff_forall_underObjects.1 h _))
  have := (exists_isStronglyInitial_pullback_iff (altSlice.leftFibrations_forget _) hs _).1 h'
  rwa [hsd] at this

/-- **Where the diagonal is not affine the source has more objects**: the plane with doubled origin
has an affine smooth over it, a copy of the plane, which no vertex presents. -/
theorem exists_isSmoothOver_forall_not_isInvertibleEdge :
    ∃ x, Prestack.IsSmoothOver (FurtherNotions.doubledPrestack FurtherNotions.awayFromOrigin) x ∧
      ∀ (y : (Prestack.smoothPoints (FurtherNotions.doubledPrestack FurtherNotions.awayFromOrigin) :
        SSet.{1}) _⦋0⦌) (e : Edge ((Prestack.dgPoints.point _).app _ y.1) x),
          ¬ IsInvertibleEdge e := by
  let Y := FurtherNotions.doubledPrestack FurtherNotions.awayFromOrigin
  have := animatedAlgebras.quasicategory (MvPolynomial (Fin 2) ℚ)
  have : Quasicategory Y.points := quasicategory_of_leftFibrations Y.property
  obtain ⟨hD, n, hn⟩ := Prestack.isHigherArtinStack_doubledPrestack FurtherNotions.awayFromOrigin
  obtain ⟨m, P, hP, hcov⟩ :=
    FurtherNotions.hasFiniteAffineOpenCover_doubledPrestack FurtherNotions.awayFromOrigin
  obtain ⟨i, j, hij⟩ := FurtherNotions.exists_not_isAffineSubprestack_inter_doubledPlane hP hcov
  obtain ⟨d, hd⟩ := (hP j).2
  have hup : ∀ i (x y : Y.points _⦋0⦌), Edge x y → x ∈ P i → y ∈ P i :=
    fun i _ _ e => (hP i).1.mem_of_edge e
  refine ⟨d.1, (Prestack.isSmoothOver_iff hD (hn.succ n Y.property)).2
    (Prestack.IsAffineOpenPoint.isSmoothOfLevel ⟨P j, (hP j).1, d.2, hd⟩ n), fun y e he => hij ?_⟩
  have h : Prestack.IsSmoothPoint Y d.1 :=
    Prestack.IsSmoothPoint.of_isInvertibleEdge ((mem_smoothPoints_vertex_iff Y y.1).1 y.2) e he
  exact isAffineSubprestack_inter (hup i) (hup j) (hP i).2 hd fun z =>
    (h.exists_initial z).imp fun _ hc => hc.1

/-- Example: an affine smooth over `k` is smooth over the point. -/
theorem isSmoothPoint_point_discreteVertex [Algebra ℚ k] {A : CommAlgCat.{u} k}
    (h : (algebraMap k A).Smooth) :
    Prestack.IsSmoothPoint (Prestack.point k) (discreteVertex A) := by
  have : Quasicategory (Prestack.point k).points := animatedAlgebras.quasicategory k
  let m : Edge ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm (CommAlgCat.of k k)))
    (discreteVertex A) := discreteEdge (CommAlgCat.ofHom (Algebra.ofId k A))
  have hk : IsStronglyInitial ((animatedAlgebras.ofAlgebraFunctor k).app _
      (nerveEquiv.symm (CommAlgCat.of k k))) :=
    Eq.mpr (congrArg IsStronglyInitial (congrArg
      ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)))
      (isStronglyInitial_ofAlgebraFunctor_ground k)
  exact isSmoothPoint_of_isSmooth (Y := Prestack.point k)
    (isSmoothPoint_of_isHomInitial (Prestack.point k) hk.isHomInitial) m (isSmooth_discreteEdge h)

/-- **Not every map between affines smooth over `Y` is an edge**: the origin of the affine line is a
map of affines smooth over the point, and is not smooth. -/
theorem exists_edge_notMem_smoothPoints [Nontrivial k] [Algebra ℚ k] :
    ∃ e : (Prestack.dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋1⦌,
      (Prestack.dgPoints (Prestack.point k) : SSet.{u + 1}).δ 1 e ∈
          (Prestack.smoothPoints (Prestack.point k)).obj (op ⦋0⦌) ∧
        (Prestack.dgPoints (Prestack.point k) : SSet.{u + 1}).δ 0 e ∈
          (Prestack.smoothPoints (Prestack.point k)).obj (op ⦋0⦌) ∧
        e ∉ (Prestack.smoothPoints (Prestack.point k)).obj (op ⦋1⦌) := by
  have : Quasicategory (Prestack.point k).points := animatedAlgebras.quasicategory k
  have := animatedAlgebras.quasicategory k
  have hP := Prestack.isEquivalence_dgPoints_fst
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) (Prestack.point k)
  let V := (truncation 2).obj (Prestack.point k).points
  let line : (Prestack.point k).points _⦋0⦌ := discreteVertex (CommAlgCat.of k (Polynomial k))
  let origin : (Prestack.point k).points _⦋0⦌ := discreteVertex (CommAlgCat.of k k)
  let c : Edge line origin := discreteEdge (EtaleSanity.evalZero (k := k))
  have hl : Prestack.IsSmoothPoint (Prestack.point k) line :=
    isSmoothPoint_point_discreteVertex (RingHom.smooth_algebraMap.2 {})
  have ho : Prestack.IsSmoothPoint (Prestack.point k) origin :=
    isSmoothPoint_point_discreteVertex (RingHom.smooth_algebraMap.2 inferInstance)
  -- a map of dg points that is the origin up to invertible maps
  obtain ⟨s, i, hi⟩ := hP.exists_invertible_edge_to line
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq
    (homMk (V := V) i.toTruncated ≫ homMk (V := V) c.toTruncated)
  obtain ⟨t, j, e, hj, ⟨τ⟩⟩ := hP.exists_edge_comp g
  obtain ⟨I⟩ := hi.nonempty_invStruct
  obtain ⟨J⟩ := hj.nonempty_invStruct
  have hI : IsInvertibleEdge I.inv := ⟨_, _, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩
  have hJ : IsInvertibleEdge J.inv := ⟨_, _, ⟨J.invHomId⟩, ⟨J.homInvId⟩⟩
  refine ⟨e.edge, ?_, ?_, fun he => ?_⟩
  · rw [e.src_eq]
    exact (mem_smoothPoints_vertex_iff _ _).2 (hl.of_isInvertibleEdge I.inv hI)
  · rw [e.tgt_eq]
    exact (mem_smoothPoints_vertex_iff _ _).2 (ho.of_isInvertibleEdge j hj)
  · have hs : IsSmooth (e.map ((Prestack.dgPoints (Prestack.point k)).ι ≫ fst _ _)).edge :=
      (edge_mem_of_mem_edgeSubcomplex he).2.2
    have h₁ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨τ⟩
    have h₂ := ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨I.invHomId⟩).trans
      (Truncated.HomotopyCategory.homMk_id _)
    have h₃ := ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨J.homInvId⟩).trans
      (Truncated.HomotopyCategory.homMk_id _)
    have h : homMk (V := V) c.toTruncated = homMk I.inv.toTruncated ≫
        homMk (e.map ((Prestack.dgPoints (Prestack.point k)).ι ≫ fst _ _)).toTruncated ≫
          homMk J.inv.toTruncated := by
      rw [← h₁, hg, Category.assoc, Category.assoc, h₃, Category.comp_id, reassoc_of% h₂]
    have hc : IsSmooth c.edge := hs.of_homMk_eq (e' := c) hI hJ h
    exact EtaleSanity.not_isSmooth_evalZero (k := k) hc

/-- **The presentation by dg algebras is harmless**, in characteristic zero: the smooth dg points
are equivalent to the affines smooth over `Y`, given by animated algebras, with the smooth maps. -/
theorem exists_isEquivalence_smoothAffinesSmoothMaps [Algebra ℚ k] (Y : Prestack k) :
    ∃ F : (Prestack.smoothPoints Y : SSet.{u + 1}) ⟶
        ((Prestack.smoothAffinesSmoothMaps Y).unop : SSet.{u + 1}),
      F ≫ (Prestack.smoothAffinesSmoothMaps Y).ι =
          (Prestack.smoothPoints Y).ι ≫ Prestack.dgPoints.point Y ∧
        InfinityCat.IsEquivalence F := by
  have := animatedAlgebras.quasicategory k
  have := Prestack.pointSlice.quasicategory_base Y
  refine (Prestack.isEquivalence_dgPoints_fst
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) Y).exists_restrict_edgeSubcomplex
      (Set.ext fun e => ?_) (fun t h₂ h₀ => ⟨?_, ?_, ?_⟩) fun {a b} e he ha => ?_
  · rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← SSet.δ_naturality_apply,
      ← SSet.δ_naturality_apply]
    rfl
  · exact (congrArg (Prestack.IsSmoothPoint Y)
      (Y.points.δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl t)).mp h₂.1
  · exact (congrArg (Prestack.IsSmoothPoint Y)
      (Y.points.δ_comp_δ_self_apply (i := (0 : Fin 2)) t)).mp h₀.2.1
  · have h := Prestack.isSmooth_δ_one (Y.proj.app _ t)
    simp only [← SSet.δ_naturality_apply] at h
    exact h h₂.2.2 h₀.2.2
  · have hS : ∀ {x y : Y.points _⦋0⦌} (h : x = y), Prestack.IsSmoothPoint Y x =
        Prestack.IsSmoothPoint Y y := fun h => congrArg _ h
    have ha' := (hS (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) a)).mp ha.1
    have hb := ha'.of_isInvertibleEdge e he
    exact ⟨⟨(hS e.src_eq).mpr ha', (hS e.tgt_eq).mpr hb,
      isSmooth_of_isInvertibleEdge (e.map Y.proj) (he.map Y.proj)⟩,
      ⟨(hS (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) b)).mpr hb,
        (hS (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) b)).mpr hb,
        isSmooth_of_isInvertibleEdge ((Edge.id b).map Y.proj)
          ((isInvertibleEdge_id b).map Y.proj)⟩⟩

/-- Over a prestack locally almost of finite type the affines smooth over it are of finite type. -/
theorem finiteType_zeroHomology [Algebra ℚ k] {Y : Prestack k}
    (hY : Prestack.IsLocallyAlmostOfFiniteType Y)
    (y : (Prestack.smoothPoints Y : SSet.{u + 1}) _⦋0⦌) : Algebra.FiniteType k
      (CommDGAlgCat.zeroHomology (algebraOf ((Prestack.smoothPoints.algebra Y).app _ y)).1) :=
  Prestack.finiteType_zeroHomology_smoothPoints hY y

end DerivedGeometry.SmoothPointsSanity
