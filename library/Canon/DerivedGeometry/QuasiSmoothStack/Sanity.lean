import Canon.DerivedGeometry.ArtinStack.Levels.Sanity
import Canon.DerivedGeometry.DG.AlgebraOf.Sanity
import Canon.DerivedGeometry.LocallyAlmostFiniteType.Sanity
import Canon.DerivedGeometry.QuasiSmooth.Basic.Sanity
import Canon.DerivedGeometry.QuasiSmoothStack
import Canon.DerivedGeometry.SmoothStack.Sanity
import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.ArtinStack.OneAtlas
import Canon.Lemmas.DerivedGeometry.ArtinStack.OpenPoints
import Canon.Lemmas.DerivedGeometry.ArtinStack.QuasiSmooth
import Canon.Lemmas.DerivedGeometry.ArtinStack.QuasiSmoothCovers
import Canon.Lemmas.DerivedGeometry.DGExamples.OddClosedGenerator
import Canon.Lemmas.DerivedGeometry.Laft.DoubledScheme
import Canon.Lemmas.DerivedGeometry.Laft.KoszulSpec
import Canon.Lemmas.DerivedGeometry.Laft.TorsorStack
import Canon.Lemmas.DerivedGeometry.SmoothPoints.IdentityPoint
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.SpecSheaves

/-!
# Tests for quasi-smooth stacks

Equivalent forms:
* `isQuasiSmoothStack_of_atlas`, `isQuasiSmoothStack_iff_of_atlas`: one atlas decides.
* `isQuasiSmoothStack_iff_of_isArtinStack`: when the diagonal is affine, it is enough to test the
  affines whose base changes to affines are affine.
* `isQuasiSmoothAlgebra_of_isQuasiSmoothStack`: the affine opens of a quasi-smooth stack are
  quasi-smooth, also when the diagonal is not affine.
* `isQuasiSmoothStack_iff_isQuasiSmooth`: for derived schemes the notion is that for schemes.
* `isQuasiSmoothStack_spec_iff`: an affine scheme is a quasi-smooth stack exactly when its algebra
  is quasi-smooth.

Quasi-smooth stacks:
* `isQuasiSmoothStack_zeroLocus`: derived zero loci in affine spaces, for instance
  `isQuasiSmoothStack_selfIntersection`, the derived self-intersection of the origin in the line,
  which is not smooth.
* `isQuasiSmoothStack_of_isSmoothStack`: smooth stacks, for instance
  `isQuasiSmoothStack_finiteGroupTorsors`, the torsors under a finite group, which form no scheme,
  and `isQuasiSmoothStack_doubledPlane`, the plane with doubled origin: its diagonal is not affine.

Prestacks that are no quasi-smooth stacks: the affine of one closed generator of degree two, which
is not quasi-smooth; affines not of finite type; a prestack without points and one with two points
over every algebra, which are no Artin stacks.
-/

namespace DerivedGeometry.QuasiSmoothStackSanity

universe u

open CategoryTheory Simplicial Opposite SSet CommDGAlgCat
open InfinityCat (IsStronglyInitial)

noncomputable section

variable {k : Type u} [CommRing k]

/-! ### Equivalent forms -/

/-- **Artin stacks with affine diagonal** are quasi-smooth when they are laft and the affines whose
base changes to affines are affine and smooth are quasi-smooth. -/
theorem isQuasiSmoothStack_iff_of_isArtinStack {Y : Prestack k} (h : Prestack.IsArtinStack Y) :
    Prestack.IsQuasiSmoothStack Y ↔ Prestack.IsLocallyAlmostOfFiniteType Y ∧
      ∀ y : (Prestack.smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
        DG.IsQuasiSmoothAlgebra (algebraOf ((Prestack.smoothPoints.algebra Y).app _ y)) :=
  h.isQuasiSmoothStack_iff

/-- **Affine opens** of a quasi-smooth stack are quasi-smooth, whatever its diagonal: they are smooth
over the stack even if their base changes to affines are not affine. -/
theorem isQuasiSmoothAlgebra_of_isQuasiSmoothStack [Algebra ℚ k] {Y : Prestack k}
    (h : Prestack.IsQuasiSmoothStack Y) (y : Prestack.AffineChart Y) :
    DG.IsQuasiSmoothAlgebra y.algebra := by
  obtain ⟨⟨hD, n, hn⟩, -, hq⟩ := h
  exact hq y.1 ((Prestack.isSmoothOver_iff hD (hn.succ n Y.property)).2 (y.2.isSmoothOfLevel n))

/-- **One atlas decides**: a laft Artin stack is quasi-smooth if the members of an atlas are
quasi-smooth and of finite type. -/
theorem isQuasiSmoothStack_of_atlas [Algebra ℚ k] [IsNoetherianRing k] {Y : Prestack k}
    (hY : Prestack.IsHigherArtinStack Y) (hl : Prestack.IsLocallyAlmostOfFiniteType Y)
    {ι : Type (u + 1)} {v : ι → (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hv : ∀ i, Prestack.IsSmoothOver Y (v i).1.1)
    (hs : IsJointlySurjective (animatedAlgebras.piZero k) Y.proj fun i => (v i).1.1)
    (hq : ∀ i, Algebra.FiniteType k
        (algebraOf ((Prestack.dgPoints.algebra Y).app _ (v i))).1.zeroHomology ∧
      DG.IsQuasiSmoothAlgebra (algebraOf ((Prestack.dgPoints.algebra Y).app _ (v i)))) :
    Prestack.IsQuasiSmoothStack Y := by
  refine ⟨hY, hl, fun y hy => ?_⟩
  obtain ⟨hD, n, hn⟩ := hY
  choose i z f f' hf hf' hp using hn.exists_smooth_edges Y.property
    (fun i => (Prestack.isSmoothOver_iff hD hn).1 (hv i)) hs
    ((Prestack.isSmoothOver_iff hD hn).1 hy)
  exact (Prestack.finiteType_isQuasiSmooth_of_smooth_cover
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) (x := y) (u := fun p => v (i p))
    (e := f) (f := f') hf hf' (fun p => ⟨p, hp p⟩) fun p => hq (i p)).2

/-- With an atlas of affines of finite type, a laft Artin stack is quasi-smooth exactly when all
members of the atlas are. -/
theorem isQuasiSmoothStack_iff_of_atlas [Algebra ℚ k] [IsNoetherianRing k] {Y : Prestack k}
    (hY : Prestack.IsHigherArtinStack Y) (hl : Prestack.IsLocallyAlmostOfFiniteType Y)
    {ι : Type (u + 1)} {v : ι → (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hv : ∀ i, Prestack.IsSmoothOver Y (v i).1.1)
    (hs : IsJointlySurjective (animatedAlgebras.piZero k) Y.proj fun i => (v i).1.1)
    (hf : ∀ i, Algebra.FiniteType k
      (algebraOf ((Prestack.dgPoints.algebra Y).app _ (v i))).1.zeroHomology) :
    Prestack.IsQuasiSmoothStack Y ↔
      ∀ i, DG.IsQuasiSmoothAlgebra (algebraOf ((Prestack.dgPoints.algebra Y).app _ (v i))) :=
  ⟨fun h i => h.2.2 _ (hv i), fun hq =>
    isQuasiSmoothStack_of_atlas hY hl hv hs fun i => ⟨hf i, hq i⟩⟩

/-- **Derived schemes**: a laft quasi-compact derived scheme with affine diagonal is a quasi-smooth
stack exactly when it is a quasi-smooth scheme. -/
theorem isQuasiSmoothStack_iff_isQuasiSmooth [Algebra ℚ k] [IsNoetherianRing k] {Y : Prestack k}
    (hY : Y.IsQuasiCompactScheme) (hd : HasAffineDiagonal Y.proj)
    (hl : Y.IsLocallyAlmostOfFiniteType) : Y.IsQuasiSmoothStack ↔ Y.IsQuasiSmooth := by
  have hA := hY.isHigherArtinStack
  refine ⟨fun h => QuasiSmoothSanity.isQuasiSmooth_of_isQuasiSmoothStack h hd fun x hx => ?_,
    fun h => ?_⟩
  · obtain ⟨-, n, P, hP, hcov⟩ := hY
    obtain ⟨i, hi⟩ := hcov x hx
    obtain ⟨v, hv⟩ := (hP i).2
    obtain ⟨d⟩ := hv.nonempty_edge ⟨x, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hi⟩
    exact ⟨v.1, ⟨P i, (hP i).1, v.2, hv⟩, ⟨d.map (InfinityCat.fullSubcomplex Y.points (P i)).ι⟩⟩
  · obtain ⟨hD, n, hn⟩ := id hA
    refine isQuasiSmoothStack_of_atlas hA hl
      (v := fun y : {y : Prestack.AffineChart Y // DG.IsQuasiSmoothAlgebra y.algebra} => y.1.1)
      (fun y => (Prestack.isSmoothOver_iff hD (hn.succ n Y.property)).2 (y.1.2.isSmoothOfLevel n))
      (fun y p => ?_) fun y => ⟨?_, y.2⟩
    · obtain ⟨z, e, hz, he⟩ := Prestack.exists_edge_field_point y p
      obtain ⟨c, hc, ⟨d⟩⟩ := h.2 z hz
      exact ⟨⟨c, hc⟩, z, e, d, he ▸ rfl⟩
    · exact Prestack.finiteType_zeroHomology_smoothPoints hl ⟨y.1.1,
        (SmoothPointsSanity.mem_smoothPoints_vertex_iff _ y.1.1).2
          (Prestack.isSmoothPoint_of_isAffineOpenPoint
            (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) hd y.1.2)⟩

/-! ### Affine schemes -/

/-- The affine of an algebra that is not quasi-smooth is no quasi-smooth stack, as its identity
point is smooth over it. -/
theorem not_isQuasiSmoothStack_spec (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (hR : ¬DG.IsQuasiSmoothAlgebra R) :
    ¬Prestack.IsQuasiSmoothStack (Prestack.Spec ((toAnimated k).app _ (algebraVertex R))) :=
  fun h => hR (AlgebraOfSanity.algebraOf_algebraVertex R ▸ h.isQuasiSmoothAlgebra
    ⟨_, Prestack.Spec.dgIdentityPoint_mem_smoothPoints (algebraVertex R)⟩)

/-- **Affine schemes**: the affine of an algebra is a quasi-smooth stack exactly when the algebra is
quasi-smooth, provided that it is laft. -/
theorem isQuasiSmoothStack_spec_iff [Algebra ℚ k] [IsNoetherianRing k]
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (hl : (Prestack.Spec
      ((toAnimated k).app _ (algebraVertex R))).IsLocallyAlmostOfFiniteType) :
    Prestack.IsQuasiSmoothStack (Prestack.Spec ((toAnimated k).app _ (algebraVertex R))) ↔
      DG.IsQuasiSmoothAlgebra R := by
  let A := (toAnimated k).app _ (algebraVertex R)
  have hR : algebraOf ((Prestack.dgPoints.algebra (Prestack.Spec A)).app _
      (Prestack.Spec.dgIdentityPoint (algebraVertex R))) = R :=
    AlgebraOfSanity.algebraOf_algebraVertex R
  refine ⟨fun h => not_not.1 fun h' => not_isQuasiSmoothStack_spec R h' h, fun h =>
    ⟨ArtinLevelsSanity.isHigherArtinStack_spec A, hl, fun y ⟨_, n, _, hy⟩ => ?_⟩⟩
  obtain ⟨E⟩ := (SatakeTheory.AnimatedEquivalence.isStronglyInitial_dgIdentityPoint
    (algebraVertex R)).nonempty_edge y
  refine (Prestack.finiteType_isQuasiSmooth_of_edge E ((isSmoothOfLevel_of_isStronglyInitial (n + 1)
    (Prestack.Spec A).property (InfinityCat.HomInitial.isStronglyInitial_identity A)).2 hy
      (E.map (Prestack.dgPoints.point _))) ⟨?_, hR.symm ▸ h⟩).2
  exact Prestack.finiteType_zeroHomology_smoothPoints hl
    ⟨_, Prestack.Spec.dgIdentityPoint_mem_smoothPoints _⟩

/-- The algebra of the derived zero locus of finitely many equations in affine space. -/
abbrev zeroLocus [Algebra ℚ k] {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) k) :
    {R : CommDGAlgCat.{u} k // IsSemifree R} :=
  ⟨Koszul.algebra f, CellExtension.isSemifree_total _
    (CellExtension.isSemifree_total _ (isSemifree_groundAlgebra k))⟩

/-- Example: the derived zero locus of finitely many equations in affine space is a quasi-smooth
stack, whether or not the equations form a regular sequence. -/
theorem isQuasiSmoothStack_zeroLocus [Algebra ℚ k] [IsNoetherianRing k] {n m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) k) :
    Prestack.IsQuasiSmoothStack
      (Prestack.Spec ((toAnimated k).app _ (algebraVertex (zeroLocus f)))) :=
  (isQuasiSmoothStack_spec_iff _ (Koszul.isLocallyAlmostOfFiniteType_spec_algebra f _)).2
    (QuasiSmoothSanity.isQuasiSmoothAlgebra_koszul f)

/-! ### Smooth stacks -/

/-- The ground algebra is quasi-smooth. -/
theorem isQuasiSmoothAlgebra_ground [Algebra ℚ k] :
    DG.IsQuasiSmoothAlgebra ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩ :=
  have : Finite (groundGenerators k).Index := inferInstanceAs (Finite PEmpty)
  (groundGenerators k).isPerfectOfTorAmplitude_differentials fun i => (i : PEmpty).elim

/-- `H₀` of the ground algebra is of finite type. -/
instance : Algebra.FiniteType k (groundAlgebra k).zeroHomology :=
  Algebra.FiniteType.of_surjective (Algebra.ofId k _) fun t => by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective t
    exact ⟨z.1, ((groundAlgebra k).toZeroHomology.commutes z.1).symm.trans
      (congrArg (groundAlgebra k).toZeroHomology (Subtype.ext rfl))⟩

/-- An algebra smooth over the ground ring is quasi-smooth. -/
theorem isQuasiSmoothAlgebra_of_isSmoothOverBase [Algebra ℚ k] [IsNoetherianRing k]
    (v : (DGAlgebra k) _⦋0⦌) (h : animatedAlgebras.IsSmoothOverBase ((toAnimated k).app _ v)) :
    DG.IsQuasiSmoothAlgebra (algebraOf v) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨e, he⟩ := h
  have hk := isStronglyInitial_toAnimated_ground k
  obtain ⟨i⟩ := hk.nonempty_edge (animatedAlgebras.ofAlgebra k)
  let R : {R : CommDGAlgCat.{u} k // IsSemifree R} := ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩
  let g : SSet.Edge (algebraVertex R) v := (algebraEdge (R := R) (S := algebraOf v)
    (fromGround (algebraOf v).1)).ofEq rfl (AlgebraOfSanity.algebraVertex_algebraOf v)
  obtain ⟨s⟩ := hk.nonempty_compStruct i e (g.map (toAnimated k))
  have hs := Prestack.isSmooth_δ_one s.simplex (s.d₂.symm ▸
    animatedAlgebras.isSmooth_of_isInvertibleEdge i
      (hk.isInvertibleEdge animatedAlgebras.isStronglyInitial_ofAlgebra i)) (s.d₀.symm ▸ he)
  let σ : DGAlgebra k ⟶ (Prestack.dgPoints (Prestack.point k) : SSet.{u + 1}) :=
    Subcomplex.lift (CartesianMonoidalCategory.lift (toAnimated k) (𝟙 _)) (by
      rintro _ _ ⟨v, rfl⟩
      exact rfl)
  have hR : algebraOf ((Prestack.dgPoints.algebra (Prestack.point k)).app _
      (σ.app _ (algebraVertex R))) = R := AlgebraOfSanity.algebraOf_algebraVertex R
  exact (Prestack.finiteType_isQuasiSmooth_of_edge (g.map σ)
    ((congrArg animatedAlgebras.IsSmooth s.d₁).mp hs)
    (hR.symm ▸ ⟨inferInstance, isQuasiSmoothAlgebra_ground⟩)).2

/-- **Smooth stacks** that are laft are quasi-smooth. -/
theorem isQuasiSmoothStack_of_isSmoothStack [Algebra ℚ k] [IsNoetherianRing k] {Y : Prestack k}
    (h : Prestack.IsSmoothStack Y) (hl : Prestack.IsLocallyAlmostOfFiniteType Y) :
    Prestack.IsQuasiSmoothStack Y :=
  ⟨h.1, hl, fun y hy => isQuasiSmoothAlgebra_of_isSmoothOverBase y.1.2 (y.2 ▸ h.2 _ hy)⟩

/-- Example: in characteristic zero the torsors under a finite group form a quasi-smooth stack,
which is no scheme unless the group is trivial. -/
theorem isQuasiSmoothStack_finiteGroupTorsors (K : Type u) [Field K] [Algebra ℚ K] (Γ : Type)
    [Fintype Γ] [DecidableEq Γ] [Group Γ] [Nontrivial Γ] :
    Prestack.IsQuasiSmoothStack (finiteGroupTorsors K Γ) ∧
      ¬ Prestack.IsQuasiCompactScheme (finiteGroupTorsors K Γ) :=
  ⟨isQuasiSmoothStack_of_isSmoothStack (SmoothStackSanity.isSmoothStack_torsorPrestack K _)
    (torsorPrestack.isLocallyAlmostOfFiniteType K _),
    not_isQuasiCompactScheme_finiteGroupTorsors K Γ⟩

/-- Example: two copies of `Spec k` glued along an open part form a quasi-smooth stack. -/
theorem isQuasiSmoothStack_doubledPrestack [Algebra ℚ k] [IsNoetherianRing k]
    (U : (AlgebraicGeometry.Spec (CommRingCat.of k)).Opens) :
    Prestack.IsQuasiSmoothStack (FurtherNotions.doubledPrestack U) :=
  isQuasiSmoothStack_of_isSmoothStack (SmoothStackSanity.isSmoothStack_doubledPrestack U)
    (FurtherNotions.isLocallyAlmostOfFiniteType_doubledPrestack U)

/-- Example: the plane with doubled origin, over the functions on the plane, is a quasi-smooth stack
whose diagonal is not affine. -/
theorem isQuasiSmoothStack_doubledPlane :
    Prestack.IsQuasiSmoothStack (FurtherNotions.doubledPrestack FurtherNotions.awayFromOrigin) ∧
      ¬HasAffineDiagonal (FurtherNotions.doubledPrestack FurtherNotions.awayFromOrigin).proj :=
  ⟨isQuasiSmoothStack_doubledPrestack _, FurtherNotions.not_hasAffineDiagonal_doubledPlane⟩

/-- The derived zero locus of the equation `0` in the point has a class of degree one, and so it is
not smooth. -/
theorem not_isSmoothOverBase_zeroLocus_zero :
    ¬animatedAlgebras.IsSmoothOverBase ((toAnimated ℚ).app _
      (algebraVertex (zeroLocus (0 : Fin 1 → MvPolynomial (Fin 0) ℚ)))) := by
  rintro ⟨e, he⟩
  let f : Fin 1 → MvPolynomial (Fin 0) ℚ := 0
  let R : {R : CommDGAlgCat.{0} ℚ // IsSemifree R} := zeroLocus f
  have h : Subsingleton (R.1.homologyModule ((1 : ℕ) : ℤ)) :=
    (homotopyGroupEquiv (algebraVertex R : (DGAlgebra ℚ).obj (op ⦋0⦌)) (0 : Fin 1) 1).toEquiv
      |>.subsingleton_congr.2 (isTruncated_of_isFlat e he.1
        (isTruncated_discreteVertex (CommAlgCat.of ℚ ℚ)) 1 one_pos)
  obtain ⟨φ, -, hφ⟩ := Koszul.exists_hom f (A := DGExamples.closedOddDual) Fin.elim0
    (fun _ => (DualNumber.eps : DualNumber ℚ)) (fun _ => DGExamples.oddEps_mem)
    fun _ => (DGExamples.closedOdd_d _).trans (map_zero (Presentation.substitution _)).symm
  let c : homogeneousCycles R.1 ((1 : ℕ) : ℤ) := ⟨(Koszul.generators f).gen (Koszul.eqIndex f 0),
    (Koszul.generators f).gen_mem (Koszul.eqIndex f 0),
    (Koszul.d_gen_eq f 0).trans (map_zero (Presentation.substitution _))⟩
  obtain ⟨w, -, hw⟩ := (toHomologyModule_eq_zero_iff c).1 (Subsingleton.elim _ _)
  have h₁ := (hφ 0).symm.trans ((congrArg φ.hom.toAlgHom hw).symm.trans (φ.hom.map_d w))
  exact one_ne_zero (α := ℚ) (congrArg TrivSqZeroExt.snd h₁)

/-- Example: the derived self-intersection of the origin in the line, the zero locus of the equation
`0` in the point, is a quasi-smooth stack that is not smooth. -/
theorem isQuasiSmoothStack_selfIntersection :
    let R : {R : CommDGAlgCat.{0} ℚ // IsSemifree R} :=
      zeroLocus (0 : Fin 1 → MvPolynomial (Fin 0) ℚ)
    Prestack.IsQuasiSmoothStack (Prestack.Spec ((toAnimated ℚ).app _ (algebraVertex R))) ∧
      ¬animatedAlgebras.IsSmoothOverBase ((toAnimated ℚ).app _ (algebraVertex R)) :=
  ⟨isQuasiSmoothStack_zeroLocus _, not_isSmoothOverBase_zeroLocus_zero⟩

/-! ### Prestacks that are no quasi-smooth stacks -/

/-- Non-example: the affine of one closed generator of degree two over the rationals has a
smooth chart that is not quasi-smooth. -/
theorem not_isQuasiSmoothStack_spec_degreeTwo :
    ¬Prestack.IsQuasiSmoothStack (Prestack.Spec ((toAnimated ℚ).app _ (algebraVertex
      ⟨QuasiSmoothSanity.degreeTwoCells.total,
        QuasiSmoothSanity.degreeTwoCells.isSemifree_total (isSemifree_groundAlgebra ℚ)⟩))) :=
  not_isQuasiSmoothStack_spec _ QuasiSmoothSanity.not_isQuasiSmoothAlgebra_degreeTwo

/-- Non-example: the affine of a commutative algebra that is not of finite presentation. -/
theorem not_isQuasiSmoothStack_spec_ofAlgebra (R : Type u) [CommRing R] [Algebra k R]
    (hR : ¬Algebra.FinitePresentation k R) :
    ¬Prestack.IsQuasiSmoothStack (Prestack.Spec (animatedAlgebras.ofAlgebra (k := k) R)) :=
  fun h => LocallyAlmostFiniteTypeSanity.spec_not_isLocallyAlmostOfFiniteType R hR h.2.1

/-- Non-example: a prestack without points. -/
theorem not_isQuasiSmoothStack_of_isEmpty (Y : Prestack k) (hY : IsEmpty (Y.points _⦋0⦌)) :
    ¬Prestack.IsQuasiSmoothStack Y :=
  fun h => ArtinLevelsSanity.not_isHigherArtinStack_of_isEmpty Y hY h.1

/-- Non-example: two separate points over every algebra. -/
theorem not_isQuasiSmoothStack_twoPoints : ¬Prestack.IsQuasiSmoothStack (Prestack.twoPoints k) :=
  fun h => ArtinLevelsSanity.not_isHigherArtinStack_twoPoints h.1

end

end DerivedGeometry.QuasiSmoothStackSanity
