import Canon.DerivedGeometry.SmoothStack
import Canon.Lemmas.DerivedGeometry.AnimatedInitial
import Canon.Lemmas.DerivedGeometry.ArtinStack.DerivedSchemes
import Canon.Lemmas.DerivedGeometry.ArtinStack.FormalCompletion
import Canon.Lemmas.DerivedGeometry.ArtinStack.OneAtlas
import Canon.Lemmas.DerivedGeometry.ArtinStack.Smooth
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.EtaleGroup
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.DiscreteEdges
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscreteAlgebras
import Canon.Lemmas.DerivedGeometry.ZeroAlgebra
import Canon.Lemmas.FurtherTheory.HomotopyAlgebra.AcyclicVertex
import Canon.Lemmas.FurtherNotions.DerivedSchemes.DoubledPlane
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.SpecSheaves

/-!
# Tests for smooth stacks

* A discrete algebra is smooth over `k` exactly when it is so as a commutative algebra
  (`isSmoothOverBase_ofAlgebra_iff`), so a polynomial algebra is smooth, while `𝔽₂` is not smooth
  over `ℤ`, and neither are polynomials in infinitely many variables, although they are flat.
* Up to invertible maps these are all: an algebra smooth over `k` has no homotopy in positive
  degrees, so `ℚ` with a closed generator in degree one is not smooth over `ℚ`, although its `π₀`
  is.  It does not matter which map from `k` is taken.
* The spectrum of an algebra is a smooth stack exactly when the algebra is smooth over `k`, so the
  affine line is one, and the empty scheme, while `Spec 𝔽₂` over `ℤ` is none.
* One atlas decides whether an Artin stack is smooth, `isSmoothStack_iff_of_isJointlySurjective`,
  and for schemes a cover by affine opens does.  So the plane with doubled origin is a smooth stack,
  and so are the torsors under an étale group in characteristic zero.
* Stacks that are no Artin stacks are not smooth, for example formal completions.
-/

namespace DerivedGeometry.SmoothStackSanity

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat animatedAlgebras DiscreteValues
  MonoidalCategory CartesianMonoidalCategory MonoidalClosed

noncomputable section

variable {k : Type u} [CommRing k]

/-- Example: the discrete algebra of a smooth commutative algebra is smooth over `k`. -/
theorem isSmoothOverBase_ofAlgebra (A : Type u) [CommRing A] [Algebra k A] [Algebra.Smooth k A] :
    IsSmoothOverBase (animatedAlgebras.ofAlgebra (k := k) A) :=
  ⟨DiscreteValues.ofAlgebraEdge (Algebra.ofId k A),
    isSmooth_discreteEdge (φ := CommAlgCat.ofHom (Algebra.ofId k A))
      (RingHom.smooth_algebraMap.2 ‹_›)⟩

/-- The discrete algebra of a commutative algebra is smooth over `k` exactly when the algebra is:
whatever edge from `k` is taken, `π₀` of it is the structure map. -/
theorem isSmoothOverBase_ofAlgebra_iff (A : Type u) [CommRing A] [Algebra k A] :
    IsSmoothOverBase (animatedAlgebras.ofAlgebra (k := k) A) ↔ Algebra.Smooth k A := by
  refine ⟨?_, fun h => isSmoothOverBase_ofAlgebra (k := k) A⟩
  rintro ⟨e, -, he⟩
  exact RingHom.smooth_algebraMap.1
    (DiscreteValues.algebraMap_of_piZeroMap RingHom.Smooth.respectsIso e he)

/-- Example: a polynomial algebra is smooth over `k`. -/
theorem isSmoothOverBase_polynomial :
    IsSmoothOverBase (animatedAlgebras.ofAlgebra (k := k) (Polynomial k)) :=
  have : Algebra.Smooth k (Polynomial k) := {}
  isSmoothOverBase_ofAlgebra _

/-- The ring `𝔽₂` is not flat over `ℤ`, and so not smooth. -/
theorem not_smooth_zmod_two : ¬ Algebra.Smooth ℤ (ZMod 2) := by
  intro h
  have hr := (IsRegular.of_ne_zero (two_ne_zero : (2 : ℤ) ≠ 0)).left
  have h2 : IsSMulRegular ℤ (2 : ℤ) := fun p q hpq => hr hpq
  exact one_ne_zero (α := ZMod 2) (h2.of_flat (S := ZMod 2) (by decide))

/-- Non-example: over `ℤ` the algebra `𝔽₂` is not smooth. -/
theorem not_isSmoothOverBase_zmod_two :
    ¬ IsSmoothOverBase (animatedAlgebras.ofAlgebra (k := ℤ) (ZMod 2)) :=
  fun h => not_smooth_zmod_two ((isSmoothOverBase_ofAlgebra_iff _).1 h)

/-- Polynomials in infinitely many variables are not smooth. -/
theorem not_smooth_infinitelyMany [Nontrivial k] :
    ¬ Algebra.Smooth k (MvPolynomial (ULift.{u} ℕ) k) := fun h => by
  have : Algebra.FiniteType k (MvPolynomial (ULift.{u} ℕ) k) :=
    @Algebra.FiniteType.of_finitePresentation _ _ _ _ _ h.finitePresentation
  obtain ⟨⟨S, hS⟩⟩ : AddMonoid.FG (ULift.{u} ℕ →₀ ℕ) := AddMonoidAlgebra.finiteType_iff_fg.1 this
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset (S.biUnion Finsupp.support)
  have hle : AddSubmonoid.closure (S : Set (ULift.{u} ℕ →₀ ℕ)) ≤
      AddMonoidHom.mker (Finsupp.applyAddHom i) := AddSubmonoid.closure_le.2 fun f hf =>
    Finsupp.notMem_support_iff.1 fun hfi => hi (Finset.mem_biUnion.2 ⟨f, hf, hfi⟩)
  have h1 := hle (hS ▸ AddSubmonoid.mem_top (Finsupp.single i 1))
  exact one_ne_zero (Finsupp.single_eq_same.symm.trans h1)

/-- Non-example: polynomials in infinitely many variables, flat but of infinite type, are not
smooth over `k`. -/
theorem not_isSmoothOverBase_infinitelyMany [Nontrivial k] :
    ¬ IsSmoothOverBase (animatedAlgebras.ofAlgebra (k := k)
      (MvPolynomial (ULift.{u} ℕ) k)) :=
  fun h => not_smooth_infinitelyMany ((isSmoothOverBase_ofAlgebra_iff _).1 h)

/-- It does not matter which map from `k` is taken: all of them are homotopic. -/
theorem isSmoothOverBase_iff_forall_edge {A : (animatedAlgebras k) _⦋0⦌} :
    IsSmoothOverBase A ↔
      ∀ e : Edge (animatedAlgebras.ofAlgebra (k := k) k) A, IsSmooth e.edge := by
  have hk := isStronglyInitial_ofAlgebra (k := k)
  refine ⟨fun ⟨e, he⟩ e' => ?_, fun h => ?_⟩
  · obtain ⟨σ, hσ, hs⟩ := exists_boundary_two e (Edge.id A) e'
    exact he.comp (hs.1 (hk 1 σ hσ)).some (isSmooth_σ A)
  · obtain ⟨e⟩ := hk.nonempty_edge A
    exact ⟨e, h e⟩

/-- Property: an algebra smooth over `k` is classical, its homotopy groups in positive degrees
vanish. -/
theorem subsingleton_homotopyGroup_of_isSmoothOverBase {A : (animatedAlgebras k) _⦋0⦌}
    (h : IsSmoothOverBase A) {n : ℕ} (hn : 0 < n) :
    Subsingleton (homotopyGroup n A (0 : Fin 1)) :=
  isTruncated_of_isFlat h.choose h.choose_spec.1
    (isTruncated_discreteVertex (CommAlgCat.of k k)) n hn

/-- Property: the algebras smooth over `k` are, up to invertible maps, the discrete algebras of
smooth commutative algebras. -/
theorem isSmoothOverBase_iff_exists_smooth {A : (animatedAlgebras k) _⦋0⦌} :
    IsSmoothOverBase A ↔ ∃ (R : CommAlgCat.{u} k)
      (e : Edge (animatedAlgebras.ofAlgebra (k := k) R) A),
        IsInvertibleEdge e ∧ Algebra.Smooth k R := by
  have := animatedAlgebras.quasicategory k
  refine ⟨exists_edge_ofAlgebraFunctor_of_isSmoothOverBase, fun ⟨R, e, he, hR⟩ => ?_⟩
  obtain ⟨f, hf⟩ := isSmoothOverBase_ofAlgebra (k := k) R
  obtain ⟨g, ⟨s⟩⟩ := InfinityCat.exists_compStruct f e
  exact ⟨g, hf.comp s (isSmooth_of_isInvertibleEdge e he)⟩

/-- Non-example: with a closed generator in degree one, `ℚ` keeps its components `ℚ`, which are
smooth, but it is not smooth over `ℚ`. -/
theorem bijective_piZero_and_not_isSmoothOverBase :
    Function.Bijective
        (algebraMap ℚ ((piZeroChain DGExamples.closedOddVertex).obj (0 : Fin 1))) ∧
      ¬ IsSmoothOverBase DGExamples.closedOddVertex :=
  ⟨FurtherTheory.HomotopyAlgebra.bijective_algebraMap_piZero_closedOdd, fun h =>
    have := DGExamples.nontrivial_homotopyGroup_one
    not_subsingleton _ (subsingleton_homotopyGroup_of_isSmoothOverBase h one_pos)⟩

/-- **Artin stacks with affine diagonal.** Such a stack is smooth exactly when the affines whose
maps to it are smooth and affine are smooth over `k`. -/
theorem isSmoothStack_iff_of_isArtinStack {Y : Prestack k} (h : Prestack.IsArtinStack Y) :
    Prestack.IsSmoothStack Y ↔ ∀ y : Y.points _⦋0⦌, Prestack.IsSmoothPoint Y y →
      IsSmoothOverBase (Y.proj.app _ y) :=
  h.isSmoothStack_iff

/-- The spectrum of an algebra is a smooth stack only if the algebra is smooth over `k`. -/
theorem isSmoothOverBase_of_isSmoothStack_spec {A : (animatedAlgebras k) _⦋0⦌}
    (h : Prestack.IsSmoothStack (Prestack.Spec A)) : IsSmoothOverBase A :=
  have hi := HomInitial.isStronglyInitial_identity A
  Prestack.Spec.proj_identityPoint A ▸
    h.2 _ ((Prestack.isSmoothOver_iff h.1.1 (n := 0) ⟨_, hi⟩).2
      (isSmoothOfLevel_of_isStronglyInitial 0 (Prestack.Spec A).property hi).1)

/-- **Affines.** The spectrum of an algebra is a smooth stack exactly when the algebra is smooth
over `k`. -/
theorem isSmoothStack_spec_iff [Algebra ℚ k] {A : (animatedAlgebras k) _⦋0⦌} :
    Prestack.IsSmoothStack (Prestack.Spec A) ↔ IsSmoothOverBase A := by
  refine ⟨isSmoothOverBase_of_isSmoothStack_spec, fun ⟨e, he⟩ => ?_⟩
  have := animatedAlgebras.quasicategory k
  have hi := HomInitial.isStronglyInitial_identity A
  have hA := SatakeTheory.AnimatedEquivalence.isDerivedStack_spec A
  refine ⟨⟨hA, 0, _, hi⟩, fun y hy => ?_⟩
  obtain ⟨m⟩ := hi.nonempty_edge y
  obtain ⟨g, ⟨s⟩⟩ := InfinityCat.exists_compStruct e
    ((m.map (Prestack.Spec A).proj).ofEq (Prestack.Spec.proj_identityPoint A) rfl)
  exact ⟨g, he.comp s ((isSmoothOfLevel_of_isStronglyInitial 0 (Prestack.Spec A).property hi).2
    ((Prestack.isSmoothOver_iff hA (n := 0) ⟨_, hi⟩).1 hy) m)⟩

/-- Example: the affine line is a smooth stack. -/
theorem isSmoothStack_affineLine [Algebra ℚ k] :
    Prestack.IsSmoothStack (Prestack.Spec (animatedAlgebras.ofAlgebra (k := k) (Polynomial k))) :=
  isSmoothStack_spec_iff.2 isSmoothOverBase_polynomial

/-- Example: the empty scheme `Spec 0` is a smooth stack. -/
theorem isSmoothStack_spec_zero [Algebra ℚ k] :
    Prestack.IsSmoothStack (Prestack.Spec
      (animatedAlgebras.ofAlgebra (k := k) PUnit.{u + 1})) :=
  have : IsLocalization.Away (0 : k) PUnit.{u + 1} :=
    (isLocalization_iff _ _).2 ⟨fun _ => isUnit_of_subsingleton _,
      fun _ => ⟨(0, 1), Subsingleton.elim _ _⟩, fun _ => ⟨⟨0, 1, pow_one _⟩, by simp⟩⟩
  have : Algebra.Smooth k PUnit.{u + 1} := Algebra.Smooth.of_isLocalization_Away (0 : k)
  isSmoothStack_spec_iff.2 (isSmoothOverBase_ofAlgebra _)

/-- Non-example: `Spec 𝔽₂` is not a smooth stack over `ℤ`. -/
theorem not_isSmoothStack_spec_zmod_two :
    ¬ Prestack.IsSmoothStack (Prestack.Spec
      (animatedAlgebras.ofAlgebra (k := ℤ) (ZMod 2))) :=
  fun h => not_isSmoothOverBase_zmod_two (isSmoothOverBase_of_isSmoothStack_spec h)

/-- Non-example: the spectrum of polynomials in infinitely many variables is not a smooth
stack. -/
theorem not_isSmoothStack_spec_infinitelyMany [Nontrivial k] :
    ¬ Prestack.IsSmoothStack (Prestack.Spec (animatedAlgebras.ofAlgebra (k := k)
      (MvPolynomial (ULift.{u} ℕ) k))) :=
  fun h => not_isSmoothOverBase_infinitelyMany (isSmoothOverBase_of_isSmoothStack_spec h)

/-- Non-example: the derived affine of a closed generator in degree one is not a smooth stack over
`ℚ`, although its classical affine is the point. -/
theorem not_isSmoothStack_spec_closedOdd :
    ¬ Prestack.IsSmoothStack (Prestack.Spec DGExamples.closedOddVertex) :=
  fun h => bijective_piZero_and_not_isSmoothOverBase.2 (isSmoothOverBase_of_isSmoothStack_spec h)

/-- Non-example: a prestack without points is not a smooth stack, as a stack has a point over the
zero algebra. -/
theorem not_isSmoothStack_of_isEmpty {Y : Prestack k} (hY : IsEmpty (Y.points _⦋0⦌)) :
    ¬ Prestack.IsSmoothStack Y := fun h => by
  obtain ⟨Z, hZ⟩ := exists_isStronglyFinal_animatedAlgebras k
  obtain ⟨y, -⟩ := IsDerivedStack.exists_point_over h.1.1 hZ
  exact hY.false y

/-- Non-example: the completion of `Spec k` along `c = 0` is not a smooth stack, as it is no Artin
stack, for every non-zero-divisor `c` that is not a unit. -/
theorem not_isSmoothStack_nilpotentLocus {c : k} (hc : c ∈ nonZeroDivisors k) (hu : ¬ IsUnit c) :
    ¬ Prestack.IsSmoothStack (FurtherTheory.nilpotentLocus c) :=
  fun h => Prestack.not_isArtinStack_nilpotentLocus hc hu
    (Prestack.isArtinStack_iff.2 ⟨h.1, FurtherTheory.hasAffineDiagonal_nilpotentLocus c⟩)

/-- **One atlas decides.** An Artin stack is smooth exactly when the members of one atlas, a jointly
surjective family of affines smooth over it, are smooth over `k`. -/
theorem isSmoothStack_iff_of_isJointlySurjective {Y : Prestack k}
    (h : Prestack.IsHigherArtinStack Y) {ι : Type (u + 1)} {v : ι → Y.points _⦋0⦌}
    (hv : ∀ i, Prestack.IsSmoothOver Y (v i)) (hs : IsJointlySurjective (piZero k) Y.proj v) :
    Prestack.IsSmoothStack Y ↔ ∀ i, IsSmoothOverBase (Y.proj.app _ (v i)) := by
  refine ⟨fun hY i => hY.2 _ (hv i), fun ha => ⟨h, fun y hy => ?_⟩⟩
  obtain ⟨hd, n, hn⟩ := h
  choose i z f f' hf hf' hp using hn.exists_smooth_edges Y.property
    (fun i => (Prestack.isSmoothOver_iff hd hn).1 (hv i)) hs
    ((Prestack.isSmoothOver_iff hd hn).1 hy)
  have := animatedAlgebras.quasicategory k
  have hk := isStronglyInitial_ofAlgebra (k := k)
  choose a ha using ha
  choose c hc using fun p => InfinityCat.exists_compStruct (a (i p)) ((f' p).map Y.proj)
  obtain ⟨g⟩ := hk.nonempty_edge (Y.proj.app _ y)
  have r := fun p => (hk.nonempty_compStruct g ((f p).map Y.proj) (c p)).some
  exact ⟨g, IsSmooth.of_smooth_cover r hf (fun p => ⟨p, hp p⟩) fun p =>
    (ha (i p)).comp (hc p).some (hf' p)⟩

/-- **Schemes.** A derived stack covered by affine opens is a smooth stack exactly when these are
smooth over `k`. -/
theorem isSmoothStack_iff_of_affineOpens [Algebra ℚ k] {Y : Prestack k} (hY : IsDerivedStack Y.obj)
    {ι : Type (u + 1)} [Small.{u} ι] {P : ι → Set (Y.points _⦋0⦌)}
    (hP : ∀ i, IsZariskiOpen (piZero k) Y.proj (P i))
    {v : ∀ i, (InfinityCat.fullSubcomplex Y.points (P i) : SSet.{u + 1}) _⦋0⦌}
    (hv : ∀ i, IsStronglyInitial (v i))
    (hcov : ∀ x, IsField (pointRing (piZero k) Y.proj x) → ∃ i, x ∈ P i) :
    Prestack.IsSmoothStack Y ↔ ∀ i, IsSmoothOverBase (Y.proj.app _ (v i).1) := by
  have h := Prestack.isHigherArtinStack_of_affineOpens hY hP (fun i => ⟨v i, hv i⟩) hcov
  obtain ⟨-, n, hn⟩ := id h
  exact isSmoothStack_iff_of_isJointlySurjective h
    (fun i => (Prestack.isSmoothOver_iff hY (hn.succ n Y.property)).2
      (Prestack.IsAffineOpenPoint.isSmoothOfLevel ⟨P i, hP i, (v i).2, hv i⟩ n))
    (Prestack.isJointlySurjective_of_opens hv hcov)

/-- Example: two copies of `Spec k` glued along an open part form a smooth stack. -/
theorem isSmoothStack_doubledPrestack [Algebra ℚ k]
    (U : (AlgebraicGeometry.Spec (CommRingCat.of k)).Opens) :
    Prestack.IsSmoothStack (FurtherNotions.doubledPrestack U) := by
  let i : ULift.{u + 1} (Fin 2) → (_ ⟶ FurtherNotions.doubledScheme U) := fun b =>
    ![FurtherNotions.firstCopy U, FurtherNotions.secondCopy U] b.down
  have : ∀ b, AlgebraicGeometry.IsOpenImmersion (i b).left := by
    rintro ⟨b⟩
    fin_cases b
    · exact inferInstanceAs (AlgebraicGeometry.IsOpenImmersion (FurtherNotions.firstCopy U).left)
    · exact inferInstanceAs (AlgebraicGeometry.IsOpenImmersion (FurtherNotions.secondCopy U).left)
  choose v hv hk using fun b =>
    FurtherNotions.exists_isStronglyInitial_elementsIn (FurtherNotions.map_sectionPoint (i b))
  refine (isSmoothStack_iff_of_affineOpens (isDerivedStack_nerveElements_schemePoints _
    (areNaturallyEquivalent_refl _)) (fun b => FurtherNotions.isZariskiOpen_elementsIn
      (FurtherNotions.exists_opens_sectionPoint (i b))) hv fun x hx => ?_).2 fun b => ?_
  · let := hx.toField
    exact (FurtherNotions.eq_sectionPoint_or U (FurtherNotions.elementAt x)).elim
      (fun h => ⟨⟨0⟩, h⟩) fun h => ⟨⟨1⟩, h⟩
  · rw [hk b]
    exact isSmoothOverBase_ofAlgebra k

/-- Example: the plane with doubled origin, over the functions on the plane, is a smooth stack whose
diagonal is not affine. -/
theorem isSmoothStack_doubledPlane :
    Prestack.IsSmoothStack (FurtherNotions.doubledPrestack FurtherNotions.awayFromOrigin) ∧
      ¬ HasAffineDiagonal (FurtherNotions.doubledPrestack FurtherNotions.awayFromOrigin).proj :=
  ⟨isSmoothStack_doubledPrestack _, FurtherNotions.not_hasAffineDiagonal_doubledPlane⟩

/-- Example: in characteristic zero the torsors under an étale group, such as a finite group, form a
smooth stack. -/
theorem isSmoothStack_torsorPrestack (K H : Type u) [Field K] [Algebra ℚ K] [CommRing H]
    [HopfAlgebra K H] [Algebra.Etale K H] : Prestack.IsSmoothStack (torsorPrestack K H) := by
  have hx := torsorPrestack.isStronglyInitial_trivialPoint K H
  have h := torsorPrestack.isArtinStack K H
  refine (isSmoothStack_iff_of_isJointlySurjective (Prestack.isArtinStack_iff.1 h).1
    (fun i => h.isSmoothOver_iff.2 ((torsorPrestack.isSmoothAtlas hx).1 i))
    (torsorPrestack.isSmoothAtlas hx).2).2 fun _ => ?_
  have hk := isStronglyInitial_ofAlgebra (k := K)
  obtain ⟨e⟩ := hk.nonempty_edge _
  exact ⟨e, isSmooth_of_isInvertibleEdge e (hk.isInvertibleEdge hx e)⟩

end

end DerivedGeometry.SmoothStackSanity
