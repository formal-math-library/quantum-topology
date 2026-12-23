import Canon.DerivedGeometry.AlmostFiniteType.Sanity
import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.QuasiCompactScheme.Sanity
import Canon.DerivedGeometry.SchemeAlmostFiniteType
import Canon.Lemmas.AlgebraicGeometry.PlaneMinusOrigin
import Canon.Lemmas.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.DerivedGeometry.AlgebraLocus
import Canon.Lemmas.DerivedGeometry.ClassicalStacks.Charts
import Canon.Lemmas.DerivedGeometry.EmptyDMod
import Canon.Lemmas.DerivedGeometry.EmptyStack
import Canon.Lemmas.DerivedGeometry.Laft.OddClosedSpec
import Canon.Lemmas.DerivedGeometry.Laft.OrdinaryColimits
import Canon.Lemmas.DerivedGeometry.Laft.PolynomialSpec
import Canon.Lemmas.DerivedGeometry.PointZeroRing
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.Invariance
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.Point
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.Unique
import Canon.Lemmas.FurtherNotions.DerivedAlgebras.AffineSchemeFinite
import Canon.Lemmas.FurtherNotions.DerivedAlgebras.DoubledLine
import Canon.Lemmas.FurtherNotions.DerivedAlgebras.EtaleSpec
import Canon.Lemmas.FurtherNotions.DerivedAlgebras.OpenSubscheme

/-!
# Tests for schemes almost of finite type

* The point `Spec k` is a scheme almost of finite type.
* The empty scheme, given by the animated algebras with zero components, is a separated scheme
  almost of finite type.
* Infinitely many copies of the point, the prestack without points and affine space of infinite
  dimension are not such schemes.
* Over a `ℚ`-algebra, `Spec A` is such a scheme exactly when it is locally almost of finite type as
  a prestack, for instance affine spaces, spectra of étale algebras and derived zero loci of
  finitely many equations in finitely many variables.
* The plane without the origin is such a scheme, which is not affine.
* The line with two origins is no such scheme, as it is not separated, and neither is the origin in
  infinitely many directions, which is of finite type, but not of finite presentation.
-/

namespace DerivedGeometry.SchemeAlmostFiniteTypeSanity

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat AlgebraicGeometry

noncomputable section

variable {k : Type u} [CommRing k]

/-! ### The point -/

/-- Example: the point `Spec k` is a scheme almost of finite type. -/
theorem isSchemeAlmostFiniteType_point (k : Type u) [CommRing k] :
    Prestack.IsSchemeAlmostFiniteType (Prestack.point k) :=
  ⟨QuasiCompactSchemeSanity.isQuasiCompactScheme_point, Prestack.isLocallyAlmostOfFiniteType_point,
    Over.mk (𝟙 _), _, isUnderlyingScheme_point k, inferInstanceAs (IsSeparated (𝟙 _))⟩

/-! ### The empty scheme -/

/-- Zero components pass along maps of algebras. -/
theorem subsingleton_of_hom :
    ∀ ⦃R S : CommAlgCat.{u} k⦄, (R ⟶ S) → Subsingleton R → Subsingleton S :=
  fun _ _ g h => subsingleton_of_zero_eq_one
    ((map_zero g.hom).symm.trans ((congrArg g.hom (@Subsingleton.elim _ h 0 1)).trans (map_one _)))

variable (k) in
/-- The empty scheme: the animated algebras with zero components. -/
abbrev emptyScheme : Prestack k :=
  algebraLocus (fun R => Subsingleton R) subsingleton_of_hom

/-- The empty scheme is a derived stack. -/
theorem isDerivedStack_emptyScheme : IsDerivedStack (emptyScheme k).obj :=
  isDerivedStack_zeroLocus

/-- The components of a point of the empty scheme form the zero ring. -/
theorem subsingleton_point (y : (emptyScheme k).points _⦋0⦌) :
    Subsingleton ((animatedAlgebras.piZeroChain ((emptyScheme k).proj.app _ y)).obj (0 : Fin 1)) :=
  (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 y.2

/-- It is quasi-compact: no point lies over a field. -/
theorem isQuasiCompactScheme_emptyScheme : Prestack.IsQuasiCompactScheme (emptyScheme k) :=
  ⟨isDerivedStack_emptyScheme, 0, Fin.elim0, fun i => i.elim0,
    fun x h => absurd h.nontrivial (not_nontrivial_iff_subsingleton.2 (subsingleton_point x))⟩

/-- All its points are initial. -/
theorem isStronglyInitial_emptyScheme (y : (emptyScheme k).points _⦋0⦌) : IsStronglyInitial y := by
  intro n σ hσ
  obtain ⟨τ, hτ⟩ := isStronglyFinal_of_subsingleton_piZero
    (subsingleton_point (σ.app _ (boundaryVertex n (Fin.last _)))) n
    (σ ≫ (emptyScheme k).proj) rfl
  exact AffineOpens.exists_extension_of_mem σ τ hτ

/-- It is the spectrum of the zero algebra, so it is almost of finite type. -/
theorem isLocallyAlmostFiniteType_emptyScheme [Algebra ℚ k] :
    Prestack.IsLocallyAlmostFiniteType (emptyScheme k) := by
  have := animatedAlgebras.quasicategory k
  let A := animatedAlgebras.ofAlgebra (k := k) PUnit.{u + 1}
  obtain ⟨i⟩ := DiscreteValues.nonempty_piZero_ofAlgebra (k := k) PUnit.{u + 1}
  let x : (emptyScheme k).points _⦋0⦌ := ⟨A, (vertex_mem_fullSubcomplex_iff _).2
    (CommAlgCat.algEquivOfIso i).toEquiv.subsingleton⟩
  obtain ⟨f, hf, hfx⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial
    (Prestack.Spec A).property (emptyScheme k).proj (isStronglyInitial_emptyScheme x)
    (Prestack.Spec.identityPoint A) (Prestack.Spec.proj_identityPoint A)
  exact FurtherNotions.DerivedAlgebras.isLocallyAlmostOfFiniteType_of_isEquivalence
    (ObjectProperty.homMk (Over.homMk f hf) : emptyScheme k ⟶ Prestack.Spec A)
    (SSet.leftFibrations.isEquivalence_of_isStronglyInitial (emptyScheme k).property
      (Prestack.Spec A).property f hf (isStronglyInitial_emptyScheme x)
      (hfx.symm ▸ HomInitial.isStronglyInitial_identity A))
    (FurtherNotions.DerivedAlgebras.isLocallyAlmostOfFiniteType_spec_etale PUnit.{u + 1})

variable (k) in
/-- The spectrum of the zero algebra. -/
abbrev zeroSpec : Over (Spec (CommRingCat.of k)) :=
  (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k PUnit.{u + 1}))

/-- It has one point over the zero algebras and none over the others. -/
theorem points_zeroSpec (R : CommAlgCat.{u} k) :
    (Nonempty (((Scheme.schemePoints (CommRingCat.of k)).obj (zeroSpec k)).obj R) ↔
      Subsingleton R) ∧
      Subsingleton (((Scheme.schemePoints (CommRingCat.of k)).obj (zeroSpec k)).obj R) := by
  let e := affinePointsEquiv (CommAlgCat.of k PUnit.{u + 1}) R
  have h : ∀ g : (CommAlgCat.of k PUnit.{u + 1}) ⟶ R, Subsingleton R := fun g =>
    subsingleton_of_hom g (inferInstanceAs (Subsingleton PUnit))
  refine ⟨⟨fun ⟨a⟩ => h (e.symm a), fun hR => ⟨e (CommAlgCat.ofHom (AlgHom.ofLinearMap 0
    (Subsingleton.elim _ _) fun _ _ => Subsingleton.elim _ _))⟩⟩,
    ⟨fun a b => e.symm.injective ?_⟩⟩
  have := h (e.symm a)
  ext x
  exact Subsingleton.elim _ _

/-- Example: the empty scheme is a scheme almost of finite type. -/
theorem isSchemeAlmostFiniteType_emptyScheme [Algebra ℚ k] :
    Prestack.IsSchemeAlmostFiniteType (emptyScheme k) :=
  ⟨isQuasiCompactScheme_emptyScheme, isLocallyAlmostFiniteType_emptyScheme, zeroSpec k,
    algebraLocusPoints subsingleton_of_hom (fun R => (points_zeroSpec R).1)
      (fun R => (points_zeroSpec R).2),
    isUnderlyingScheme_algebraLocus subsingleton_of_hom _ _,
    have : IsAffine (zeroSpec k).left :=
      inferInstanceAs (IsAffine (Spec (CommRingCat.of PUnit.{u + 1})))
    inferInstance⟩

/-! ### Prestacks that are no such schemes -/

/-- Non-example: over a field infinitely many copies of the point are no such scheme. -/
theorem not_isSchemeAlmostFiniteType_copies (hk : IsField k) :
    ¬ Prestack.IsSchemeAlmostFiniteType (QuasiCompactSchemeSanity.copies k) := fun h =>
  QuasiCompactSchemeSanity.not_isQuasiCompactScheme_copies hk h.1

/-- Non-example: the prestack without points is no such scheme. -/
theorem not_isSchemeAlmostFiniteType_noPoints :
    ¬ Prestack.IsSchemeAlmostFiniteType (emptyLocus k) := fun h => by
  obtain ⟨Z, hZ⟩ := exists_isStronglyFinal_animatedAlgebras k
  obtain ⟨y, -⟩ := h.1.1.exists_point_over hZ
  exact (isEmpty_points_emptyLocus _).false y

/-- Non-example: affine space of infinite dimension. -/
theorem not_isSchemeAlmostFiniteType_mvPolynomial [Nontrivial k] :
    ¬ (Prestack.Spec (AlmostFiniteTypeSanity.discreteVertex
      (CommAlgCat.of k (MvPolynomial (ULift.{u} ℕ) k)))).IsSchemeAlmostFiniteType :=
  fun h =>
  have := (Prestack.preservesFilteredColimitsOfTruncated_spec_iff _).1 (h.2.1.2 0)
  AlmostFiniteTypeSanity.not_isAlmostFiniteType_mvPolynomial (k := k)
    ((AlmostFiniteTypeSanity.isAlmostFiniteType_discreteVertex _).2
      (Algebra.FiniteType.equiv inferInstance (AlmostFiniteTypeSanity.componentsEquiv _)))

/-! ### Affine schemes -/

section Affine

variable [Algebra ℚ k]

/-- Over a `ℚ`-algebra, in particular in the case of the source, an affine scheme is almost of
finite type exactly when it is locally almost of finite type as a prestack. -/
theorem isSchemeAlmostFiniteType_spec_iff (A : (animatedAlgebras k) _⦋0⦌) :
    (Prestack.Spec A).IsSchemeAlmostFiniteType ↔
      (Prestack.Spec A).IsLocallyAlmostOfFiniteType :=
  FurtherNotions.DerivedAlgebras.isSchemeAlmostFiniteType_spec_iff A

/-- Example: affine spaces. -/
theorem isSchemeAlmostFiniteType_affineSpace (n : ℕ) :
    (Prestack.Spec (AlmostFiniteTypeSanity.discreteVertex
      (CommAlgCat.of k (MvPolynomial (Fin n) k)))).IsSchemeAlmostFiniteType :=
  (isSchemeAlmostFiniteType_spec_iff _).2
    (Koszul.isLocallyAlmostOfFiniteType_spec_mvPolynomial k n)

/-- Example: spectra of étale algebras. -/
theorem isSchemeAlmostFiniteType_etale (R : Type u) [CommRing R] [Algebra k R] [Algebra.Etale k R] :
    (Prestack.Spec (animatedAlgebras.ofAlgebra (k := k) R)).IsSchemeAlmostFiniteType :=
  (isSchemeAlmostFiniteType_spec_iff _).2
    (FurtherNotions.DerivedAlgebras.isLocallyAlmostOfFiniteType_spec_etale R)

open CommDGAlgCat in
/-- Example: the derived zero locus of finitely many polynomials in finitely many variables. -/
theorem isSchemeAlmostFiniteType_zeroLocus [IsNoetherianRing k] {n m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) k) (hf : IsSemifree (Koszul.algebra f)) :
    (Prestack.Spec ((toAnimated k).app _
      (algebraVertex ⟨Koszul.algebra f, hf⟩))).IsSchemeAlmostFiniteType :=
  (isSchemeAlmostFiniteType_spec_iff _).2
    (Koszul.isLocallyAlmostOfFiniteType_spec_algebra f hf)

end Affine

/-- Example: the self-intersection of the origin in the affine line, the spectrum of the free
algebra on one generator of degree one. It is not classical. -/
theorem isSchemeAlmostFiniteType_closedOdd :
    (Prestack.Spec DGExamples.closedOddVertex).IsSchemeAlmostFiniteType ∧
      ¬ (Prestack.Spec DGExamples.closedOddVertex).IsClassical := by
  refine ⟨(isSchemeAlmostFiniteType_spec_iff _).2
    Koszul.isLocallyAlmostOfFiniteType_spec_closedOdd, fun h => ?_⟩
  have h₁ := h.isTruncated _
    (AffineOpenPoints.isAffineOpenPoint_identityPoint DGExamples.closedOddVertex)
  rw [Prestack.Spec.proj_identityPoint] at h₁
  exact AlmostFiniteTypeSanity.not_subsingleton_homotopyGroup_closedOdd (h₁ 1 one_pos)

/-! ### Open subschemes and the line with two origins -/

variable (k) in
/-- The plane. -/
abbrev plane : Over (Spec (CommRingCat.of k)) :=
  (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k (MvPolynomial (Fin 2) k)))

open PlaneMinusOrigin in
/-- Example: the plane without the origin, whose underlying scheme is not affine. -/
theorem exists_isSchemeAlmostFiniteType_punctured (k : Type u) [Field k] [CharZero k] :
    ∃ (Z : Prestack k) (e : (classicalPoints Z.obj).left ⟶
      schemePointsNerve (Over.mk ((punctured k).ι ≫ (plane k).hom))),
        Z.IsSchemeAlmostFiniteType ∧ IsUnderlyingScheme Z.obj _ e ∧
          ¬ IsAffine (punctured k : Scheme) := by
  let A := CommAlgCat.of k (MvPolynomial (Fin 2) k)
  obtain ⟨e, he⟩ := exists_isUnderlyingScheme_spec (AlmostFiniteTypeSanity.discreteVertex A)
  have hA := (FurtherNotions.DerivedAlgebras.isAlmostFiniteType_spec_iff _).2
    ((AlmostFiniteTypeSanity.isAlmostFiniteType_discreteVertex A).2
      (inferInstanceAs (Algebra.FiniteType k (MvPolynomial (Fin 2) k))))
  let i := (algSpec (CommRingCat.of k)).mapIso
    (CommAlgCat.isoMk (AlmostFiniteTypeSanity.componentsEquiv A).symm).op
  obtain ⟨Z, -, e', hZ, he', -⟩ :=
    (isSchemeAlmostFiniteType_affineSpace 2).exists_open hA (he.comp_iso i) (punctured k)
  exact ⟨Z, e', hZ, he', not_isAffine_punctured k⟩

/-- Non-example: the line with two origins. It underlies a quasi-compact derived scheme locally
almost of finite type, but it is not separated. -/
theorem exists_not_isSchemeAlmostFiniteType_doubledLine (k : Type) [Field k] [CharZero k] :
    ∃ (Z : Prestack k)
      (e : (classicalPoints Z.obj).left ⟶ schemePointsNerve (WebsterWilliamson.doubledLine k)),
      Z.IsQuasiCompactScheme ∧ Z.IsLocallyAlmostFiniteType ∧ IsUnderlyingScheme Z.obj _ e ∧
        ¬ Z.IsSchemeAlmostFiniteType := by
  obtain ⟨Z, e, hq, hf, he⟩ := FurtherNotions.DerivedAlgebras.exists_isUnderlyingScheme_doubledLine k
  refine ⟨Z, e, hq, hf, he, fun ⟨_, _, X₀, e', he', hs⟩ => ?_⟩
  obtain ⟨i, -⟩ := he.exists_iso he'
  have : IsIso i.hom.left := inferInstanceAs (IsIso ((Over.forget _).map i.hom))
  refine FurtherNotions.DerivedAlgebras.not_isSeparated_doubledLine k ?_
  rw [← Over.w i.hom]
  infer_instance

/-! ### The origin in infinitely many directions -/

/-- Their quotient by all directions. -/
abbrev originAlgebra : Algebra (TrivSqZeroExt ℚ (ℕ →₀ ℚ)) ℚ :=
  (TrivSqZeroExt.fstHom ℚ ℚ (ℕ →₀ ℚ)).toRingHom.toAlgebra

attribute [local instance] originAlgebra

open TrivSqZeroExt in
/-- The quotient is not of finite presentation. -/
theorem not_finitePresentation_origin :
    ¬ Algebra.FinitePresentation (TrivSqZeroExt ℚ (ℕ →₀ ℚ)) ℚ := by
  intro h
  obtain ⟨s, hs⟩ := Algebra.FinitePresentation.ker_fG_of_surjective
    (Algebra.ofId (TrivSqZeroExt ℚ (ℕ →₀ ℚ)) ℚ) fun q => ⟨inl q, rfl⟩
  have key : ∀ x ∈ Ideal.span (s : Set (TrivSqZeroExt ℚ (ℕ →₀ ℚ))),
      x.snd ∈ Submodule.span ℚ (snd '' (s : Set (TrivSqZeroExt ℚ (ℕ →₀ ℚ)))) := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul r a h ha =>
      have h0 : a.fst = 0 :=
        show a ∈ RingHom.ker (Algebra.ofId (TrivSqZeroExt ℚ (ℕ →₀ ℚ)) ℚ).toRingHom from hs ▸ h
      rw [smul_eq_mul, snd_mul, h0]
      simpa using Submodule.smul_mem _ r.fst ha
  have : Module.Finite ℚ (ℕ →₀ ℚ) := by
    classical
    refine ⟨⟨s.image snd, eq_top_iff.2 fun m _ => ?_⟩⟩
    rw [Finset.coe_image]
    exact key (inr m) (hs.symm ▸ (rfl : (inr m : (TrivSqZeroExt ℚ (ℕ →₀ ℚ))).fst = 0))
  exact not_finite_iff_infinite.2 inferInstance
    (Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ)))

/-- Non-example: the origin in infinitely many directions.  The underlying scheme is separated and
of finite type over the ground ring, but not of finite presentation. -/
theorem exists_not_isSchemeAlmostFiniteType_origin :
    ∃ (Z : Prestack (TrivSqZeroExt ℚ (ℕ →₀ ℚ)))
      (X₀ : Over (Spec (CommRingCat.of (TrivSqZeroExt ℚ (ℕ →₀ ℚ)))))
      (e : (classicalPoints Z.obj).left ⟶ schemePointsNerve X₀),
      Z.IsQuasiCompactScheme ∧ IsUnderlyingScheme Z.obj X₀ e ∧ IsSeparated X₀.hom ∧
        LocallyOfFiniteType X₀.hom ∧ ¬ Z.IsSchemeAlmostFiniteType := by
  let A := animatedAlgebras.ofAlgebra (k := (TrivSqZeroExt ℚ (ℕ →₀ ℚ))) ℚ
  obtain ⟨e, he⟩ := exists_isUnderlyingScheme_spec A
  let R := (animatedAlgebras.piZeroChain A).obj (0 : Fin 1)
  have : IsAffine ((algSpec (CommRingCat.of (TrivSqZeroExt ℚ (ℕ →₀ ℚ)))).obj (op R)).left :=
    inferInstanceAs (IsAffine (Spec _))
  obtain ⟨i⟩ := DiscreteValues.nonempty_piZero_ofAlgebra (k := (TrivSqZeroExt ℚ (ℕ →₀ ℚ))) ℚ
  have hQ : Algebra.FiniteType (TrivSqZeroExt ℚ (ℕ →₀ ℚ)) ℚ :=
    Algebra.FiniteType.of_surjective (Algebra.ofId (TrivSqZeroExt ℚ (ℕ →₀ ℚ)) ℚ)
      fun q => ⟨TrivSqZeroExt.inl q, rfl⟩
  have hR : (algebraMap (TrivSqZeroExt ℚ (ℕ →₀ ℚ)) R).FiniteType :=
    RingHom.finiteType_algebraMap.2 (Algebra.FiniteType.equiv hQ (CommAlgCat.algEquivOfIso i).symm)
  exact ⟨_, _, e, QuasiCompactSchemeSanity.isQuasiCompactScheme_affine A, he, inferInstance,
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2 hR,
    fun h => not_finitePresentation_origin <|
      have := (Prestack.preservesFilteredColimitsOfTruncated_spec_iff A).1 (h.2.1.2 0)
      Algebra.FinitePresentation.equiv (CommAlgCat.algEquivOfIso i)⟩

end

end DerivedGeometry.SchemeAlmostFiniteTypeSanity
