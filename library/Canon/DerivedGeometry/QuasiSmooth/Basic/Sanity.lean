import Canon.DerivedGeometry.AffineOpenCover.Sanity
import Canon.DerivedGeometry.QuasiSmooth.Basic
import Canon.DerivedGeometry.QuasiSmoothStack
import Canon.Lemmas.DerivedGeometry.AffineStack.Products
import Canon.Lemmas.DerivedGeometry.ArtinStack.QuasiSmooth
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ZeroHomologyIso
import Canon.Lemmas.DerivedGeometry.PointZeroRing
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.BasicOpen
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Inputs
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.Finite
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Fibre.Local
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Fibre.Presentation
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Koszul.Algebra
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Localisation.NearPrimes
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.SingularLocus.Kaehler
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Smooth.Conditions
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Tangent.Trivial
import Canon.Lemmas.DerivedGeometry.ReducedPoints.IdealTower
import Canon.Lemmas.DerivedGeometry.SmoothPoints.AffineOpens
import Canon.Lemmas.DerivedGeometry.SmoothPointsInitial
import Canon.Lemmas.DerivedGeometry.ZeroAlgebra
import Canon.Lemmas.FurtherTheory.QuasiSmooth.BasicOpenCovers
import Canon.Lemmas.FurtherTheory.QuasiSmooth.ClassifyingOpens
import Canon.Lemmas.FurtherTheory.QuasiSmooth.CompletionOpens
import Canon.Lemmas.FurtherTheory.QuasiSmooth.CopyCharts
import Canon.Lemmas.FurtherTheory.QuasiSmooth.FieldFibres
import Canon.Lemmas.FurtherTheory.QuasiSmooth.SectionCharts
import Canon.Lemmas.FurtherTheory.QuasiSmooth.VectorBundle
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Module

/-!
# Tests for quasi-smooth algebras and derived schemes

* Derived zero loci in affine space are quasi-smooth, as algebras and as affine derived schemes,
  for any equations; so is the disjoint union of countably many points, which is not quasi-compact.
* One closed generator of degree two is not quasi-smooth; neither is a model of the field of
  rational functions in infinitely many variables, whose differentials are infinite, and the affine
  derived scheme on it is covered by an affine open without being quasi-smooth.
* Derived stacks that are no derived schemes are not quasi-smooth: the formal completion of the
  line and the classifying stack of an affine group.  Neither are prestacks without descent, as
  countably many copies of an affine derived scheme that agree over zero algebras only, even when
  quasi-smooth charts cover them.
* Every affine open has a chart, and quasi-smoothness on one cover gives it on every chart: the
  condition is Zariski local.
* Quasi-smoothness does not depend on the semifree presentation up to quasi-isomorphism, is local
  for the smooth topology, and is seen on the fibres of the cotangent complex over fields.
* The constant prestacks with two points and with the classifying space of a group with two
  elements have no chart, and the dual numbers have none at their closed point.
* Basic opens of an affine derived scheme cover it exactly when their functions generate the unit
  ideal: the complements of two points cover the line, and neither does so alone.
* The copies above have a chart for each copy; the copies cover, those at one copy do not.
* Quasi-smooth algebras of finite type are locally derived fibres of maps of affine spaces; those
  with a vector bundle as cotangent complex are the smooth classical algebras; every finitely
  presented algebra is the classical algebra of a quasi-smooth one.
* For stacks with affine diagonal covered by affine opens the notion for stacks implies that for
  schemes.
-/

namespace DerivedGeometry.QuasiSmoothSanity

universe u

open CategoryTheory CommDGAlgCat DG Simplicial Opposite

noncomputable section

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Example: the derived zero locus of finitely many equations in affine space is quasi-smooth,
whether or not the equations form a regular sequence. -/
theorem isQuasiSmoothAlgebra_koszul {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) k) :
    IsQuasiSmoothAlgebra ⟨Koszul.algebra f, CellExtension.isSemifree_total _
      (CellExtension.isSemifree_total _ (isSemifree_groundAlgebra k))⟩ := by
  have : Finite (Koszul.generators f).Index :=
    Finite.of_surjective (Sum.elim (Koszul.varIndex f) (Koszul.eqIndex f)) fun i => by
      rcases Koszul.index_cases f i with ⟨l, rfl⟩ | ⟨j, rfl⟩
      exacts [⟨Sum.inl l, rfl⟩, ⟨Sum.inr j, rfl⟩]
  refine (Koszul.generators f).isPerfectOfTorAmplitude_differentials fun i => ?_
  rcases Koszul.index_cases f i with ⟨l, rfl⟩ | ⟨j, rfl⟩
  · simp [Koszul.degree_varIndex]
  · simp [Koszul.degree_eqIndex]

/-- One closed generator of degree two over the rationals. -/
abbrev degreeTwoCells : CellExtension (groundAlgebra ℚ) :=
  CellExtension.ofCycles (groundAlgebra ℚ) (ι := PUnit.{1}) (fun _ => 2) (fun _ => 0)
    (fun _ => zero_mem _) fun _ => map_zero _

/-- Non-example: one closed generator of degree two is finitely presented, and its algebra is not
quasi-smooth. -/
theorem not_isQuasiSmoothAlgebra_degreeTwo : ¬ IsQuasiSmoothAlgebra
    ⟨degreeTwoCells.total, CellExtension.isSemifree_total _ (isSemifree_groundAlgebra ℚ)⟩ := by
  rintro ⟨Q, hQ, -, hamp⟩
  let φ : degreeTwoCells.total ⟶ groundAlgebra ℚ :=
    CellExtension.liftCycles (fun _ => 2) (fun _ => 0) (fun _ => zero_mem _)
      (fun _ => map_zero _) (𝟙 _) (y := fun _ => 0) (fun _ => zero_mem _)
      fun _ => by rw [map_zero, map_zero]
  have h := (degreeTwoCells.generators (groundGenerators ℚ)).degree_mem_Icc_of_resolution hQ hamp
    φ (i := degreeTwoCells.cellIndex (groundGenerators ℚ) PUnit.unit)
    (by rw [CellExtension.gen_cellIndex, CellExtension.ofCycles_d_gen, map_zero])
    fun j => by
      rcases degreeTwoCells.generators_cases (groundGenerators ℚ) j with ⟨e, rfl⟩ | ⟨l, rfl⟩
      · exact (e : PEmpty).elim
      · simp [CellExtension.degree_cellIndex]
  exact absurd h.2 (by simp [CellExtension.degree_cellIndex])

/-- The Kähler differentials of the classical algebra under a quasi-smooth one are finitely
generated when it is Noetherian. -/
theorem finite_kaehler_of_isQuasiSmoothAlgebra {A : CommDGAlgCat.{u} k} (hA : IsSemifree A)
    [IsNoetherianRing A.zeroHomology] (h : IsQuasiSmoothAlgebra ⟨A, hA⟩) :
    Module.Finite A.zeroHomology Ω[A.zeroHomology⁄k] := by
  classical
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree hA
  obtain ⟨Q, hQ, hfin, -⟩ := h
  obtain ⟨s, -, hspan⟩ := G.exists_finset_linearD hQ hfin 0
  refine ⟨⟨s.image G.kaehlerMap, eq_top_iff.2 fun ω _ => ?_⟩⟩
  obtain ⟨z, rfl⟩ := G.surjective_kaehlerMap ω
  let z₀ := z.filter fun i => G.degree i = 0
  have hz : G.kaehlerMap z = G.kaehlerMap z₀ := by
    rw [← sub_eq_zero, ← map_sub]
    refine (G.exact_kaehlerRelations _).2 ⟨(0, ⟨z - z₀, (Finsupp.mem_supported' _ _).2 ?_⟩), ?_⟩
    · intro i hi
      simp [z₀, not_not.1 hi]
    · simp [FreeGenerators.kaehlerRelations]
  have hd : G.linearD z₀ = 0 := by
    rw [← z₀.sum_single, map_finsuppSum]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi : G.degree i = 0 := by
      by_contra hne
      exact Finsupp.mem_support_iff.1 hi (by simp [z₀, hne])
    dsimp only
    rw [G.linearD_single, G.eq_zero_of_neg (m := (G.degree i : ℤ) - 1) (by omega)
      (A.obj.d_mem (G.gen_mem i)), map_zero, smul_zero]
  obtain ⟨w, -, hw⟩ := hspan z₀ (fun i hi => Finsupp.filter_apply_neg _ _ hi) hd
  have := Submodule.mem_map_of_mem (f := G.kaehlerMap) hw
  rw [Submodule.map_span, map_sub, G.kaehlerMap_linearD, sub_zero, ← hz,
    ← Finset.coe_image] at this
  exact this

/-- The field of rational functions in infinitely many variables. -/
abbrev manyVariables : Type := FractionRing (MvPolynomial ℕ ℚ)

/-- Its differentials are not finitely generated. -/
theorem not_finite_kaehler_manyVariables :
    ¬ Module.Finite manyVariables Ω[manyVariables⁄ℚ] := by
  intro h
  let P := MvPolynomial ℕ ℚ
  have : Algebra.FormallyEtale P manyVariables :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  have b := ((KaehlerDifferential.mvPolynomialBasis ℚ ℕ).baseChange manyVariables).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℚ P manyVariables)
  have := Module.Finite.finite_basis b
  exact not_finite ℕ

/-- An algebra with that field as classical algebra is not quasi-smooth. -/
theorem not_isQuasiSmoothAlgebra_of_algEquiv {A : CommDGAlgCat.{0} ℚ} (hA : IsSemifree A)
    (h : IsQuasiSmoothAlgebra ⟨A, hA⟩) (e : A.zeroHomology ≃ₐ[ℚ] manyVariables) : False := by
  have : IsNoetherianRing A.zeroHomology :=
    isNoetherianRing_of_ringEquiv manyVariables e.symm.toRingEquiv
  have := finite_kaehler_of_isQuasiSmoothAlgebra hA h
  let := e.toRingHom.toAlgebra
  have : IsScalarTower ℚ A.zeroHomology manyVariables :=
    ⟨fun q a c => by
      show e (q • a) * c = q • (e a * c)
      rw [show e (q • a) = q • e a from map_rat_smul e q a, smul_mul_assoc]⟩
  refine not_finite_kaehler_manyVariables
    (Module.Finite.of_surjective
      (KaehlerDifferential.mapBaseChange ℚ A.zeroHomology manyVariables) ?_)
  exact KaehlerDifferential.mapBaseChange_surjective ℚ A.zeroHomology manyVariables e.surjective

/-- A semifree algebra with that field as classical algebra. -/
abbrev manyVariablesModel : {R : CommDGAlgCat.{0} ℚ // IsSemifree R} :=
  resolutionObj ℚ (CommAlgCat.of ℚ manyVariables)

/-- Non-example: that algebra is not quasi-smooth, its classical differentials being infinite. -/
theorem not_isQuasiSmoothAlgebra_manyVariables :
    ¬ IsQuasiSmoothAlgebra manyVariablesModel := by
  intro h
  let e := ReducedPoints.zeroHomologyEquiv (CommAlgCat.of ℚ manyVariables)
  exact not_isQuasiSmoothAlgebra_of_algEquiv manyVariablesModel.2 h e

/-- The affine prestack of a semifree algebra. -/
abbrev spec (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) : Prestack k :=
  Prestack.Spec ((toAnimated k).app _ (algebraVertex R))

/-- Its chart: the identity point with the algebra. -/
def identityChart (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    Prestack.AffineChart (spec R) :=
  ⟨⟨(Prestack.Spec.identityPoint _, algebraVertex R),
      Prestack.Spec.proj_identityPoint ((toAnimated k).app _ (algebraVertex R))⟩,
    AffineOpenPoints.isAffineOpenPoint_identityPoint _⟩

/-- The affine derived scheme of a quasi-smooth algebra is quasi-smooth. -/
theorem isQuasiSmooth_spec (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (h : IsQuasiSmoothAlgebra R) : (spec R).IsQuasiSmooth :=
  ⟨Prestack.isDerivedStack_spec (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) _,
    fun x _ => ⟨identityChart R, h,
      (AffineOpenPoints.isStronglyInitial_identityPoint _).nonempty_edge x⟩⟩

/-- Example: derived zero loci in affine space are quasi-smooth derived schemes. -/
theorem isQuasiSmooth_spec_koszul {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) k) :
    (spec ⟨Koszul.algebra f, let G := Koszul.generators f
      ⟨G.Index, G.order, G.gen, G.degree, G.gen_mem, fun i hi =>
        mul_self_eq_zero_of_odd hi (G.gen_mem i), G.basis, G.basis_eq⟩⟩).IsQuasiSmooth :=
  isQuasiSmooth_spec _ (isQuasiSmoothAlgebra_koszul f)

/-- Example: the disjoint union of countably many copies of `Spec k` is a quasi-smooth derived
scheme. It is not affine, nor quasi-compact, when `k` is a field. -/
theorem isQuasiSmooth_manyPoints :
    let Y := FurtherTheory.QuasiSmoothSections.schemePrestack
      (FurtherTheory.QuasiSmoothSections.manyPoints k)
    Y.IsQuasiSmooth ∧
      (IsField k → ¬ HasFiniteAffineOpenCover (animatedAlgebras.piZero k) Y.proj) := by
  refine ⟨⟨isDerivedStack_nerveElements_schemePoints _ (InfinityCat.areNaturallyEquivalent_refl _),
    fun x hx => ?_⟩, FurtherTheory.QuasiSmoothSections.not_hasFiniteAffineOpenCover_manyPoints⟩
  obtain ⟨_, ⟨n, rfl⟩, he⟩ := FurtherTheory.QuasiSmoothSections.isCoveredByCharts_range _
    FurtherTheory.QuasiSmoothSections.exists_mem_range_copy x hx
  have : Finite (groundGenerators k).Index := inferInstanceAs (Finite PEmpty)
  exact ⟨_, (groundGenerators k).isPerfectOfTorAmplitude_differentials fun i => (i : PEmpty).elim,
    he⟩

omit [Algebra ℚ k] in
/-- A quasi-smooth prestack has a cover by affine opens. -/
theorem hasAffineOpenCover_of_isQuasiSmooth {Y : Prestack k} (h : Y.IsQuasiSmooth) :
    Y.HasAffineOpenCover := fun x hx =>
  let ⟨y, _, he⟩ := h.2 x hx
  ⟨_, y.2, he⟩

omit [Algebra ℚ k] in
/-- Non-example: over a field the constant prestack with two points has no charts. -/
theorem not_isQuasiSmooth_twoPoint (hk : IsField k) :
    ¬ (twoPointPrestack k).IsQuasiSmooth := fun h =>
  AffineOpenCoverSanity.not_hasAffineOpenCover_twoPoint hk (hasAffineOpenCover_of_isQuasiSmooth h)

/-- Non-example: the classifying stack of an affine group with a rational point other than the
unit, for instance of the multiplicative group, is no derived scheme, as points in affine opens have
no automorphisms. -/
theorem not_isQuasiSmooth_classifyingStack {K H : Type u} [Field K] [CommRing H] [HopfAlgebra K H]
    {BG : Prestack K} {η : classifyingPoints K H ⟶ BG.obj} (hη : IsClassifyingStack K H η)
    {g : HopfAlgebra.Points K H K} (hg : g ≠ 1) : ¬ BG.IsQuasiSmooth := fun h =>
  not_hasAffineOpenCover_classifyingStack hη hg (hasAffineOpenCover_of_isQuasiSmooth h)

/-- Non-example: the formal completion of the line at the origin is a derived stack whose affine
opens are all empty, so its charts are quasi-smooth and do not cover. -/
theorem not_isQuasiSmooth_completion :
    IsDerivedStack FurtherTheory.lineCompletion.obj ∧
      ¬ FurtherTheory.lineCompletion.IsQuasiSmooth := by
  refine ⟨FurtherTheory.isDerivedStack_nilpotentLocus _, fun h => ?_⟩
  have hfield := FurtherTheory.isField_completionPoint (FurtherTheory.isNilpotent_truncated 1)
    FurtherTheory.isField_truncated_one
  obtain ⟨y, -, ⟨e⟩⟩ := h.2 _ hfield
  have := hfield.nontrivial
  have := (pointMap (animatedAlgebras.piZero _) FurtherTheory.lineCompletion.proj
    e).hom.toRingHom.domain_nontrivial
  exact not_subsingleton _ (FurtherTheory.subsingleton_of_isAffineOpenPoint_completion y.2)

/-- `π₀` at the identity point is `H₀`. -/
def zeroHomologyEquivIdentityPoint (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    R.1.zeroHomology ≃ₐ[k] pointRing (animatedAlgebras.piZero k) (spec R).proj
      (Prestack.Spec.identityPoint ((toAnimated k).app _ (algebraVertex R))) :=
  (zeroHomologyEquiv (algebraVertex R) (0 : Fin 1)).trans (CommAlgCat.algEquivOfIso (eqToIso
    (congrArg (fun a => nerveEquiv ((animatedAlgebras.piZero k).app _ a))
      (Prestack.Spec.proj_identityPoint ((toAnimated k).app _ (algebraVertex R))).symm)))

/-- The identity point of the affine scheme of the field is a point over a field. -/
theorem isField_pointRing_manyVariables :
    IsField (pointRing (animatedAlgebras.piZero ℚ) (spec manyVariablesModel).proj
      (Prestack.Spec.identityPoint ((toAnimated ℚ).app _ (algebraVertex manyVariablesModel)))) :=
  MulEquiv.isField (Field.toIsField manyVariables)
    ((zeroHomologyEquivIdentityPoint manyVariablesModel).symm.trans
      (ReducedPoints.zeroHomologyEquiv
        (CommAlgCat.of ℚ manyVariables))).toRingEquiv.toMulEquiv

/-- Non-example: the affine derived scheme of the field of rational functions in infinitely many
variables is covered by an affine open and is not quasi-smooth. -/
theorem not_isQuasiSmooth_spec_manyVariables : ¬ (spec manyVariablesModel).IsQuasiSmooth := by
  intro h
  let R := manyVariablesModel
  let π := animatedAlgebras.piZero ℚ
  let p := (spec R).proj
  let x := Prestack.Spec.identityPoint ((toAnimated ℚ).app _ (algebraVertex R))
  have hx := AffineOpenPoints.isStronglyInitial_identityPoint
    ((toAnimated ℚ).app _ (algebraVertex R))
  have E : R.1.zeroHomology ≃ₐ[ℚ] pointRing π p x := zeroHomologyEquivIdentityPoint R
  have hfield : IsField (pointRing π p x) := isField_pointRing_manyVariables
  obtain ⟨y, hy, ⟨e⟩⟩ := h.2 x hfield
  obtain ⟨e'⟩ := hx.nonempty_edge y.1.1.1
  have := hfield.nontrivial
  have : Subsingleton (PrimeSpectrum (pointRing π p x)) :=
    @Equiv.subsingleton _ _ (PrimeSpectrum.comapEquiv (E.symm.trans (ReducedPoints.zeroHomologyEquiv
        (CommAlgCat.of ℚ manyVariables))).toRingEquiv).toEquiv
      (inferInstanceAs (Subsingleton (PrimeSpectrum manyVariables)))
  have : Nontrivial (pointRing π p y.1.1.1) :=
    (pointMap π p e).hom.toRingHom.domain_nontrivial
  have hy' := AffineOpenPoints.isStronglyInitial_of_isAffineOpenPoint _ y.2
  let i : pointRing π p y.1.1.1 ≅ pointRing π p x :=
    { hom := pointMap π p e
      inv := pointMap π p e'
      hom_inv_id := AffineOpenPoints.pointMap_comp_of_isStronglyInitial π p hy' e e'
      inv_hom_id := AffineOpenPoints.pointMap_comp_of_isStronglyInitial π p hx e' e }
  have F : y.algebra.1.zeroHomology ≃ₐ[ℚ] pointRing π p y.1.1.1 :=
    (zeroHomologyEquiv y.1.1.2 (0 : Fin 1)).trans (CommAlgCat.algEquivOfIso (eqToIso
      (congrArg (fun a => nerveEquiv ((animatedAlgebras.piZero ℚ).app _ a)) y.1.2.symm)))
  exact not_isQuasiSmoothAlgebra_of_algEquiv
    y.algebra.2 hy
    (((F.trans (CommAlgCat.algEquivOfIso i)).trans E.symm).trans
      (ReducedPoints.zeroHomologyEquiv (CommAlgCat.of ℚ manyVariables)))

omit [Algebra ℚ k] in
/-- The identity chart has the algebra it was made from. -/
theorem algebra_identityChart (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    (identityChart R).algebra = R :=
  rfl

omit [Algebra ℚ k] in
/-- The identity chart alone covers an affine prestack. -/
theorem isCoveredByCharts_spec (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    (spec R).IsCoveredByCharts {identityChart R} := fun x _ =>
  ⟨identityChart R, rfl, (AffineOpenPoints.isStronglyInitial_identityPoint _).nonempty_edge x⟩

/-- The basic opens of an affine derived scheme are charts with the localised algebras; they cover
exactly when their functions generate the unit ideal. -/
theorem exists_basicOpens_spec (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    ∃ D : R.1.zeroCycles → Prestack.AffineChart (spec R),
      (∀ a, (D a).algebra.1 = Localisation.algebra a) ∧
        ∀ s, (spec R).IsCoveredByCharts (D '' s) ↔ Ideal.span (R.1.toZeroHomology '' s) = ⊤ :=
  Prestack.exists_basicOpens (identityChart R) (AffineOpenPoints.isStronglyInitial_identityPoint _)

/-- A semifree algebra of the affine line. -/
abbrev lineModel (k : Type u) [CommRing k] [Algebra ℚ k] :
    {R : CommDGAlgCat.{u} k // IsSemifree R} :=
  ⟨Koszul.algebra (Fin.elim0 : Fin 0 → MvPolynomial (Fin 1) k), CellExtension.isSemifree_total _
    (CellExtension.isSemifree_total _ (isSemifree_groundAlgebra k))⟩

/-- Example: the affine line is covered by the complements of the points `0` and `1`, and by neither
alone. -/
theorem exists_cover_line [Nontrivial k] :
    ∃ y z : Prestack.AffineChart (spec (lineModel k)),
      (spec (lineModel k)).IsCoveredByCharts {y, z} ∧
        ¬ (spec (lineModel k)).IsCoveredByCharts {y} ∧
        ¬ (spec (lineModel k)).IsCoveredByCharts {z} := by
  obtain ⟨D, -, hD⟩ := exists_basicOpens_spec (lineModel k)
  let f : Fin 0 → MvPolynomial (Fin 1) k := Fin.elim0
  let e := AlgEquiv.ofBijective (Presentation.classMap (Koszul.coordinate f))
    ⟨(RingHom.injective_iff_ker_eq_bot _).2 ((Koszul.ker_classMap f).trans
      (by rw [Set.range_eq_empty, Ideal.span_empty])), Koszul.classMap_surjective f⟩
  have key (p : MvPolynomial (Fin 1) k) (x : k) (hp : MvPolynomial.eval (fun _ => x) p = 0) :
      ¬ IsUnit (e p) := fun h =>
    not_isUnit_zero (hp ▸ ((isUnit_map_iff e p).1 h).map (MvPolynomial.eval fun _ => x))
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (e (MvPolynomial.X 0))
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (e (1 - MvPolynomial.X 0))
  refine ⟨D a, D b, ?_, ?_, ?_⟩
  · rw [← Set.image_pair, hD, Set.image_pair, Ideal.eq_top_iff_one, Ideal.mem_span_pair]
    refine ⟨1, 1, ?_⟩
    rw [one_mul, one_mul]
    exact (congrArg₂ (· + ·) ha hb).trans
      ((map_add e _ _).symm.trans ((congrArg e (add_sub_cancel _ _)).trans (map_one e)))
  · rw [← Set.image_singleton, hD, Set.image_singleton, Ideal.span_singleton_eq_top]
    exact fun h => key _ 0 (by simp) (ha ▸ h)
  · rw [← Set.image_singleton, hD, Set.image_singleton, Ideal.span_singleton_eq_top]
    exact fun h => key _ 1 (by simp) (hb ▸ h)

omit [Algebra ℚ k] in
/-- A larger set of charts covers as well. -/
theorem isCoveredByCharts_mono {Y : Prestack k} {S T : Set (Prestack.AffineChart Y)}
    (hST : S ⊆ T) (h : Y.IsCoveredByCharts S) : Y.IsCoveredByCharts T := fun x hx =>
  let ⟨y, hy, he⟩ := h x hx
  ⟨y, hST hy, he⟩

omit [Algebra ℚ k] in
/-- Non-example: no charts at all do not cover the constant prestack with two points over a
field. -/
theorem not_isCoveredByCharts_empty (hk : IsField k) :
    ¬ (twoPointPrestack k).IsCoveredByCharts ∅ := fun h =>
  let ⟨_, hy, _⟩ := h _ (AffineOpenPoints.isField_twoPoint hk false)
  hy

/-- Non-example: no charts at all do not cover the affine scheme of a field, though its identity
chart does. -/
theorem not_isCoveredByCharts_spec_empty :
    ¬ (spec manyVariablesModel).IsCoveredByCharts ∅ := fun h =>
  let ⟨_, hy, _⟩ := h _ isField_pointRing_manyVariables
  hy

omit [Algebra ℚ k] in
/-- Over the zero ring no charts are needed to cover. -/
theorem isCoveredByCharts_empty_of_subsingleton [Subsingleton k] :
    (twoPointPrestack k).IsCoveredByCharts ∅ := fun x hx => by
  have := hx.nontrivial
  have := Module.subsingleton k (pointRing (animatedAlgebras.piZero k) (twoPointPrestack k).proj x)
  exact (not_subsingleton _ this).elim

omit [Algebra ℚ k] in
/-- Why the two points are no opens: a constant prestack does not agree over zero algebras, so its
two points over the zero algebra lie together in every open, and no edge joins them.  Copies
that agree there are each a chart. -/
theorem twoPoint_zeroAlgebra {P : Set ((twoPointPrestack k).points _⦋0⦌)}
    (hP : IsZariskiOpen (animatedAlgebras.piZero k) (twoPointPrestack k).proj P) :
    (∀ b, AffineOpenPoints.twoPoint
        (AffineOpenPoints.discrete (CommAlgCat.of k PUnit.{u + 1})) b ∈ P) ∧
      IsEmpty (SSet.Edge
        (AffineOpenPoints.twoPoint
          (AffineOpenPoints.discrete (CommAlgCat.of k PUnit.{u + 1})) false)
        (AffineOpenPoints.twoPoint
          (AffineOpenPoints.discrete (CommAlgCat.of k PUnit.{u + 1})) true)) := by
  refine ⟨fun b => ?_, twoPointPrestack.isEmpty_edge rfl rfl⟩
  obtain ⟨E⟩ := AffineOpenPoints.nonempty_algEquiv_of_proj_eq (twoPointPrestack k)
    (AffineOpenPoints.twoPoint (AffineOpenPoints.discrete (CommAlgCat.of k PUnit.{u + 1})) b)
    (CommAlgCat.of k PUnit.{u + 1}) rfl
  have := @Equiv.subsingleton _ _ E.toEquiv (inferInstanceAs (Subsingleton PUnit.{u + 1}))
  exact AffineOpenPoints.mem_of_subsingleton _ _ hP _

omit [Algebra ℚ k] in
/-- The constant prestack with two points has no chart. -/
theorem isEmpty_affineChart_twoPoint : IsEmpty (Prestack.AffineChart (twoPointPrestack k)) :=
  ⟨fun y => AffineOpenPoints.not_isAffineOpenPoint_twoPoint y.1.1.1 y.2⟩

/-- Every affine open is that of a chart. -/
theorem exists_affineChart {Y : Prestack k} {x : Y.points _⦋0⦌}
    (hx : Prestack.IsAffineOpenPoint Y x) :
    ∃ y : Prestack.AffineChart Y, ∃ e : SSet.Edge x y.1.1.1, InfinityCat.IsInvertibleEdge e :=
  Prestack.exists_chart_of_isAffineOpenPoint
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) hx

/-- Every chart of a quasi-smooth derived scheme almost of finite type over a Noetherian ring is
quasi-smooth: one cover decides. -/
theorem isQuasiSmoothAlgebra_of_isQuasiSmooth [IsNoetherianRing k] {Y : Prestack k}
    (hfin : ∀ y, Prestack.IsAffineOpenPoint Y y →
      animatedAlgebras.IsAlmostFiniteType (Y.proj.app _ y)) (h : Y.IsQuasiSmooth)
    (y : Prestack.AffineChart Y) : IsQuasiSmoothAlgebra y.algebra :=
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  y.isQuasiSmoothAlgebra_of_basicOpen hT hfin (Prestack.exists_basicOpen hT) h

omit [Algebra ℚ k] in
/-- The algebra of a chart presents the animated algebra of its affine open. -/
theorem proj_eq_toAnimated_algebra {Y : Prestack k} (y : Prestack.AffineChart Y) :
    Y.proj.app _ y.1.1.1 = (toAnimated k).app _ (algebraVertex y.algebra) :=
  y.1.2.trans (congrArg ((toAnimated k).app _) (algebraVertex_algebraOf _).symm)

omit [Algebra ℚ k] in
/-- The constant prestack with two points is no derived stack: over the zero algebra a derived
stack has one point and this prestack has two. The derived scheme with two rational points is the
affine scheme of `k × k`. -/
theorem not_isDerivedStack_twoPoint : ¬ IsDerivedStack (twoPointPrestack k).obj := fun h => by
  obtain ⟨Z, hZ⟩ := exists_isStronglyFinal_animatedAlgebras k
  obtain ⟨e⟩ := h.nonempty_edge_over hZ (y₀ := AffineOpenPoints.twoPoint Z false)
    (y₁ := AffineOpenPoints.twoPoint Z true) rfl rfl
  exact (twoPointPrestack.isEmpty_edge rfl rfl).false e

/-- A prestack is covered by all its charts exactly when it has a cover by affine opens. -/
theorem isCoveredByCharts_univ_iff {Y : Prestack k} :
    Y.IsCoveredByCharts Set.univ ↔ Y.HasAffineOpenCover := by
  refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · obtain ⟨y, -, he⟩ := h x hx
    exact ⟨_, y.2, he⟩
  · obtain ⟨z, hz, ⟨g⟩⟩ := h x hx
    have : SSet.Quasicategory Y.points := (Prestack.isEquivalence_dgPoints_fst
      (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) Y).2.1
    obtain ⟨y, e, he⟩ := exists_affineChart hz
    obtain ⟨i⟩ := (InfinityCat.isInvertibleEdge_iff_edge e).1 he
    obtain ⟨P, hP, hmem, hinit⟩ := id y.2
    have hxP := hP.mem_of_edge g (hP.mem_of_edge (SSet.Edge.mk i.inv.edge
      (i.inv.src_eq.trans e.tgt_eq) (i.inv.tgt_eq.trans e.src_eq))
        ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 hmem))
    exact ⟨y, trivial, (hinit.nonempty_edge
      ⟨x, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hxP⟩).map
        fun e' => e'.map (InfinityCat.fullSubcomplex Y.points _).ι⟩

/-- A resolution of the dual numbers. -/
abbrev dualModel : {R : CommDGAlgCat.{0} ℚ // IsSemifree R} :=
  resolutionObj ℚ AffineOpenPoints.dual

/-- The closed point of the dual numbers gives no chart: no chart of their affine scheme has a
field as classical algebra, although there is a point over `ℚ`. -/
theorem not_isField_chart_dual (y : Prestack.AffineChart (spec dualModel)) :
    ¬ IsField y.algebra.1.zeroHomology := by
  intro hy
  let π := animatedAlgebras.piZero ℚ
  let p := (spec dualModel).proj
  let x := Prestack.Spec.identityPoint ((toAnimated ℚ).app _ (algebraVertex dualModel))
  have E : dualModel.1.zeroHomology ≃ₐ[ℚ] pointRing π p x := zeroHomologyEquivIdentityPoint _
  let D := ReducedPoints.zeroHomologyEquiv AffineOpenPoints.dual
  have : Subsingleton (PrimeSpectrum (pointRing π p x)) :=
    @Equiv.subsingleton _ _ (PrimeSpectrum.comapEquiv (E.symm.trans D).toRingEquiv).toEquiv
      AffineOpenPoints.subsingleton_primeSpectrum_dual
  have hfield : IsField (pointRing π p y.1.1.1) :=
    MulEquiv.isField hy y.piZeroEquiv.symm.toMulEquiv
  have := hfield.nontrivial
  have hx := AffineOpenPoints.isStronglyInitial_identityPoint
    ((toAnimated ℚ).app _ (algebraVertex dualModel))
  have hy' := AffineOpenPoints.isStronglyInitial_of_isAffineOpenPoint _ y.2
  obtain ⟨e⟩ := hx.nonempty_edge y.1.1.1
  obtain ⟨e'⟩ := hy'.nonempty_edge x
  let i : pointRing π p y.1.1.1 ≅ pointRing π p x :=
    { hom := pointMap π p e'
      inv := pointMap π p e
      hom_inv_id := AffineOpenPoints.pointMap_comp_of_isStronglyInitial π p hy' e' e
      inv_hom_id := AffineOpenPoints.pointMap_comp_of_isStronglyInitial π p hx e e' }
  have hdual : IsField AffineOpenPoints.dual := MulEquiv.isField hfield
    (((CommAlgCat.algEquivOfIso i).trans E.symm).trans D).symm.toMulEquiv
  have := hdual.isDomain
  have h : (DualNumber.eps : DualNumber ℚ) = 0 := mul_self_eq_zero.1 DualNumber.eps_mul_eps
  exact one_ne_zero (α := ℚ) ((DualNumber.snd_eps).symm.trans
    ((congrArg TrivSqZeroExt.snd h).trans TrivSqZeroExt.snd_zero))

/-- Quasi-smoothness is seen on the fibres of the cotangent complex: with finitely many generators
in each degree, an algebra is quasi-smooth exactly when the base changes of the cotangent complex to
fields, taken on any semifree resolution, have no homology above degree one. -/
theorem isQuasiSmoothAlgebra_iff_field_fibres {A : CommDGAlgCat.{u} k} (hA : IsSemifree A)
    (G : FreeGenerators A) (hG : ∀ d, {i | G.degree i = d}.Finite) {Q : SemifreeModule A.obj}
    (hQ : DGModule.IsSemifreeResolution Q (differentials A)) :
    IsQuasiSmoothAlgebra ⟨A, hA⟩ ↔
      ∀ (K : Type u) [CommRing K] [Algebra k K], IsField K → ∀ (x : A ⟶ ofAlgebra k K) (n : ℤ),
        1 < n → (Q.baseChange x.hom).toDGModule.HomologyVanishes n :=
  G.isPerfectOfTorAmplitude_iff_field_fibres hG hQ

section Noetherian

variable [IsNoetherianRing k]

/-- Quasi-smoothness is local for the smooth topology. -/
theorem isQuasiSmoothAlgebra_iff_smooth_cover {A : CommDGAlgCat.{u} k} {ι : Type*}
    {B : ι → CommDGAlgCat.{u} k} {f : ∀ i, A ⟶ B i} (hflat : ∀ i, IsFlatMap (f i))
    (hsmooth : ∀ i, (mapZeroHomology (f i)).toRingHom.Smooth)
    (hcover : ∀ p, ∃ i, p ∈ Set.range (PrimeSpectrum.comap (mapZeroHomology (f i)).toRingHom))
    (hA : IsSemifree A) (hB : ∀ i, IsSemifree (B i)) [Algebra.FiniteType k A.zeroHomology]
    [∀ i, Algebra.FiniteType k (B i).zeroHomology] :
    IsQuasiSmoothAlgebra ⟨A, hA⟩ ↔ ∀ i, IsQuasiSmoothAlgebra ⟨B i, hB i⟩ :=
  ⟨fun h i => isQuasiSmoothAlgebra_of_smooth (hflat i) (hsmooth i) hA (hB i) h,
    isQuasiSmoothAlgebra_of_smooth_cover hflat hsmooth hcover hA hB⟩

/-- An algebra with classical algebra of finite type is smooth and classical exactly when its
cotangent complex is a vector bundle, that is, perfect of Tor amplitude zero. -/
theorem isPerfectOfTorAmplitude_zero_iff_smooth {A : CommDGAlgCat.{u} k} (hA : IsSemifree A)
    [Algebra.FiniteType k A.zeroHomology] :
    (differentials A).IsPerfectOfTorAmplitude 0 0 ↔ Algebra.Smooth k A.zeroHomology ∧
      ∀ n : ℤ, n ≠ 0 → (DGModule.self A.obj).HomologyVanishes n :=
  FreeGenerators.isPerfectOfTorAmplitude_zero_iff hA

/-- Smooth classical algebras are quasi-smooth. -/
theorem isQuasiSmoothAlgebra_of_classical_smooth {A : CommDGAlgCat.{u} k} (hA : IsSemifree A)
    [Algebra.Smooth k A.zeroHomology]
    (h : ∀ n : ℤ, n ≠ 0 → (DGModule.self A.obj).HomologyVanishes n) :
    IsQuasiSmoothAlgebra ⟨A, hA⟩ :=
  isQuasiSmoothAlgebra_of_smooth_zeroHomology hA fun q hq _ hz hdz => h q (by omega) ⟨hz, hdz⟩

/-- A quasi-smooth algebra of finite type has no classes of degree two exactly when it is smooth
and classical. -/
theorem subsingleton_degreeTwoClass_iff_of_isQuasiSmoothAlgebra
    (A : {A : CommDGAlgCat.{u} k // IsSemifree A}) [Algebra.FiniteType k A.1.zeroHomology]
    (h : IsQuasiSmoothAlgebra A) :
    Subsingleton (DegreeTwoClass A.1) ↔ Algebra.Smooth k A.1.zeroHomology ∧
      ∀ q : ℤ, q ≠ 0 → (DGModule.self A.1.obj).HomologyVanishes q :=
  let ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree A.2
  subsingleton_degreeTwoClass_iff_smooth G h

/-- An algebra with classical algebra of finite type is quasi-smooth exactly when near every prime
it is the derived fibre over `0` of a map between affine spaces. -/
theorem isQuasiSmoothAlgebra_iff_fibre_near
    (A : {A : CommDGAlgCat.{u} k // IsSemifree A}) [Algebra.FiniteType k A.1.zeroHomology] :
    IsQuasiSmoothAlgebra A ↔ ∀ p : Ideal A.1.zeroHomology, p.IsPrime →
      ∃ a : A.1.zeroCycles, CommDGAlgCat.toZeroHomology A.1 a ∉ p ∧
        ∃ (n m : ℕ) (f : Fin m → MvPolynomial (Fin n) k)
          (θ : MvPolynomial (Fin n) k →ₐ[k] (Localisation.algebra a).zeroHomology),
          Nonempty (DerivedFibrePresentation f
            ⟨Localisation.algebra a, Localisation.isSemifree_algebra a A.2⟩ θ) := by
  refine ⟨fun h p hp => Localisation.exists_derivedFibrePresentation_near A h p, fun h => ?_⟩
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree A.2
  refine (isQuasiSmoothAlgebra_iff G).2 (Localisation.conditions_of_forall_prime G fun p hp => ?_)
  obtain ⟨a, ha, n, m, f, θ, ⟨P⟩⟩ := h p hp
  have : Algebra.Smooth k (MvPolynomial (Fin n) k) :=
    ⟨inferInstance, inferInstance⟩
  exact ⟨a, ha, P.isExactAfterTensor_and_isFiniteDegreeOne _⟩

/-- Quasi-smoothness does not depend on the semifree presentation: presentations joined by a map
bijective on homology are quasi-smooth together, when `H₀` is of finite type. -/
theorem isQuasiSmoothAlgebra_iff_of_isHomologyBijective
    (A B : {A : CommDGAlgCat.{u} k // IsSemifree A}) [Algebra.FiniteType k B.1.zeroHomology]
    (φ : B.1 ⟶ A.1) (hφ : IsHomologyBijective φ) :
    IsQuasiSmoothAlgebra B ↔ IsQuasiSmoothAlgebra A := by
  obtain ⟨GA⟩ := FreeGenerators.nonempty_of_isSemifree A.2
  obtain ⟨GB⟩ := FreeGenerators.nonempty_of_isSemifree B.2
  exact isQuasiSmoothAlgebra_iff_of_quasiIso GA GB
    (fun n b hb hdb => hφ.exists_deg_primitive n b hb hdb)
    (fun n a ha hda => hφ.exists_deg_preimage n a ha hda)

end Noetherian

/-- The classical algebra of a quasi-smooth algebra need not be a complete intersection: every
finitely presented algebra occurs, as that of the derived zero locus of its relations. -/
theorem exists_isQuasiSmoothAlgebra_zeroHomology {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) k) :
    ∃ R : {R : CommDGAlgCat.{u} k // IsSemifree R}, IsQuasiSmoothAlgebra R ∧
      Nonempty (R.1.zeroHomology ≃ₐ[k]
        MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range f)) := by
  refine ⟨⟨Koszul.algebra f, CellExtension.isSemifree_total _
    (CellExtension.isSemifree_total _ (isSemifree_groundAlgebra k))⟩,
    isQuasiSmoothAlgebra_koszul f, ⟨?_⟩⟩
  exact (Ideal.quotientKerAlgEquivOfSurjective (Koszul.classMap_surjective f)).symm.trans
    (Ideal.quotientEquivAlgOfEq k (Koszul.ker_classMap f))

/-- A quasi-smooth stack with affine diagonal that is covered by affine opens is a quasi-smooth
derived scheme: affine opens are among the smooth charts that decide for stacks. -/
theorem isQuasiSmooth_of_isQuasiSmoothStack {Y : Prestack k} (h : Y.IsQuasiSmoothStack)
    (hd : HasAffineDiagonal Y.proj) (hcover : Y.HasAffineOpenCover) : Y.IsQuasiSmooth :=
  ⟨h.1.1, fun x hx => by
    obtain ⟨y, -, he⟩ := isCoveredByCharts_univ_iff.2 hcover x hx
    exact ⟨y, h.isQuasiSmoothAlgebra ⟨y.1, Prestack.mem_smoothPoints_of_isSmoothPoint
      (Prestack.isSmoothPoint_of_isAffineOpenPoint
        (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) hd y.2)⟩, he⟩⟩

/-- Non-example: the constant prestack with value the classifying space of a group with two
elements has no chart, as its points have loops. -/
theorem isEmpty_affineChart_loops :
    IsEmpty (Prestack.AffineChart AffineOpenCoverSanity.loopsPrestack) :=
  ⟨fun y => AffineOpenCoverSanity.not_isAffineOpenPoint y.1.1.1 y.2⟩

omit [Algebra ℚ k] in
/-- A chart given by an affine open and a presentation of its algebra has that presentation as
its algebra. -/
theorem algebra_of_presentation {Y : Prestack k} (x : Y.points _⦋0⦌)
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (h : Y.proj.app _ x = (toAnimated k).app _ (algebraVertex R))
    (ho : Prestack.IsAffineOpenPoint Y x) :
    Prestack.AffineChart.algebra (⟨⟨(x, algebraVertex R), h⟩, ho⟩ : Prestack.AffineChart Y) = R :=
  rfl

/-- Non-example: countably many copies of a derived zero locus with a point, agreeing over zero
algebras only, are covered by quasi-smooth charts and are no derived scheme: over a product of two
fields the points do not glue. -/
theorem isCoveredByCharts_and_not_isQuasiSmooth_copies {n m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) k)
    (hf : Ideal.span (Set.range f) ≠ ⊤) :
    let Y := FurtherTheory.QuasiSmoothCopies.copies ⟨Koszul.algebra f,
      CellExtension.isSemifree_total _
        (CellExtension.isSemifree_total _ (isSemifree_groundAlgebra k))⟩
    Y.IsCoveredByCharts {y | IsQuasiSmoothAlgebra y.algebra} ∧ ¬ Y.IsQuasiSmooth := by
  refine ⟨FurtherTheory.QuasiSmoothCopies.isCoveredByCharts_copies _
      (isQuasiSmoothAlgebra_koszul f),
    fun h => FurtherTheory.QuasiSmoothCopies.not_isDerivedStack_copies _ ?_ h.1⟩
  have := Ideal.Quotient.nontrivial_iff.2 hf
  exact ((Ideal.quotientEquivAlgOfEq k (Koszul.ker_classMap f)).symm.trans
    ((Ideal.quotientKerAlgEquivOfSurjective (Koszul.classMap_surjective f)).trans
      (zeroHomologyEquivIdentityPoint ⟨Koszul.algebra f, _⟩))).toEquiv.symm.nontrivial

omit [Algebra ℚ k] in
/-- Each copy gives a chart with the algebra that was copied, and these cover. -/
theorem isCoveredByCharts_copies (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    (∀ n, (FurtherTheory.QuasiSmoothCopies.chart R n).algebra = R) ∧
      (FurtherTheory.QuasiSmoothCopies.copies R).IsCoveredByCharts
        (Set.range (FurtherTheory.QuasiSmoothCopies.chart R)) :=
  ⟨fun _ => rfl, FurtherTheory.QuasiSmoothCopies.isCoveredByCharts_range R⟩

/-- Non-example: for copies of the spectrum of a field the charts at one copy are not none and do
not cover: covering is more than having a chart. -/
theorem not_isCoveredByCharts_one_copy :
    ({y | y.1.1.1 = AffineOpenCopies.copyPoint _ 0} : Set (Prestack.AffineChart
        (AffineOpenCopies.copiesPrestack ((toAnimated ℚ).app _ (algebraVertex (resolutionObj ℚ
          (CommAlgCat.of ℚ (FractionRing (MvPolynomial ℕ ℚ))))))))).Nonempty ∧
      ¬ (AffineOpenCopies.copiesPrestack ((toAnimated ℚ).app _ (algebraVertex (resolutionObj ℚ
          (CommAlgCat.of ℚ (FractionRing (MvPolynomial ℕ ℚ))))))).IsCoveredByCharts
        {y | y.1.1.1 = AffineOpenCopies.copyPoint _ 0} :=
  FurtherTheory.QuasiSmoothCopies.not_isCoveredByCharts_copy manyVariablesModel
    isField_pointRing_manyVariables 0

end

end DerivedGeometry.QuasiSmoothSanity
