import Canon.DerivedGeometry.AffineOpenCover.Sanity
import Canon.DerivedGeometry.AlmostFiniteType.Sanity
import Canon.DerivedGeometry.ClassicalAmong.Sanity
import Canon.DerivedGeometry.CoherentSheaves
import Canon.DerivedGeometry.DG.CoherentModules
import Canon.DerivedGeometry.LocallyAlmostFiniteType.Sanity
import Canon.DerivedGeometry.PointPrestack
import Canon.Lemmas.DerivedGeometry.AffineOpens
import Canon.Lemmas.DerivedGeometry.AffineZariskiOpens
import Canon.Lemmas.DerivedGeometry.AlgebraLocus
import Canon.Lemmas.DerivedGeometry.ClassicalStacks.Charts
import Canon.Lemmas.DerivedGeometry.CoherentAffine
import Canon.Lemmas.DerivedGeometry.CoherentSheavesIso
import Canon.Lemmas.DerivedGeometry.DG.FreeCoherent
import Canon.Lemmas.DerivedGeometry.DGExamples.EvenClosedGenerator
import Canon.Lemmas.DerivedGeometry.DGExamples.GroundFree
import Canon.Lemmas.DerivedGeometry.FreeFamilySheaf
import Canon.Lemmas.DerivedGeometry.FreeSheaf
import Canon.Lemmas.DerivedGeometry.FunctorPrestackPoints
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.DiscreteGroups
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.BasicOpen
import Canon.Lemmas.DerivedGeometry.SchemeStacks.Unit
import Canon.Lemmas.DerivedGeometry.StructureSheafHomology
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.ChartLocality
import Canon.Lemmas.DerivedGeometry.ZeroAlgebra
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.FurtherNotions.AffineLine.SpecLaft
import Canon.Lemmas.FurtherNotions.DerivedSchemes.PuncturedPlane
import Canon.Lemmas.FurtherNotions.LoopSequences.Colimit
import Mathlib.Data.Complex.Basic

/-!
# Tests for affine opens and coherent sheaves

* The identity point of an affine is an affine open; the point `ℂ` of the terminal prestack over
  `ℚ` is not, as the smallest open containing it contains `ℚ`.  An affine open is a monomorphism,
  and its point determines it.  The origin of a line is a monomorphism that is no open.
* In characteristic zero the basic opens of an affine are affine opens; the affine line without its
  origin is one that is neither empty nor the line.
* A derived scheme is classical exactly when the algebras of all its affine opens are discrete, and
  exactly when those of affine opens that cover are.  The stacks of ordinary schemes are classical.
  An affine is classical exactly when its algebra is discrete, so the spectrum of a closed odd
  generator is not; neither is the prestack without points, which is no stack.
* The affine line is locally almost of finite type, and an affine that is so has components of
  finite presentation, so that of polynomials in infinitely many variables is not.  Neither are the
  prestack under the rational numbers, which is convergent, that of germs of homotopy, which
  commutes with filtered colimits, and that of sequences of loops, which is convergent and commutes
  with filtered colimits of ordinary algebras.
* The inclusion of the coherent sheaves is fully faithful and its objects are exactly these.  Over
  the spectrum of the ground ring the shifts of `O` are among them.
* On the spectrum of a semifree algebra the coherent and the connective sheaves are those with a
  coherent or connective module of global sections; perfect sheaves are coherent if the algebra is
  coherent over itself.
* On the point `O[l]` is connective exactly for `l ≥ 0`.
* The structure sheaf is connective.  It is coherent on a classical scheme and on the spectrum of
  a closed generator of degree one, but not on that of one of degree two, its homology being
  unbounded.
* A sheaf on any prestack is connective exactly when its pullbacks to affines are.
* Over the spectrum of the ground ring a sum of shifts of `O` is coherent exactly when it is finite,
  and connective exactly when no shift is negative.
* A sheaf is coherent exactly when it is so on finitely many affine opens that cover.  An infinite
  sum of copies of `O` is not coherent on the plane without its origin, which is not affine.
-/

namespace DerivedGeometry.CoherentSheavesSanity

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat Prestack animatedAlgebras
open FurtherNotions.LoopSequences (loopPrestack)

noncomputable section

variable {k : Type u} [CommRing k]

/-! ### Affine open points -/

/-- The identity point of an affine is an affine open. -/
theorem isAffineOpenPoint_identityPoint (A : (animatedAlgebras k) _⦋0⦌) :
    IsAffineOpenPoint (Spec A) (Spec.identityPoint A) :=
  AffineOpens.identityPoint_initial_univ A

/-- The points of an affine open are those to which its point has an edge, an essentially unique
one: the affine is a subprestack. -/
theorem isAffineOpenPoint_iff {Y : Prestack k} {y : Y.points _⦋0⦌} :
    IsAffineOpenPoint Y y ↔ IsZariskiOpen (piZero k) Y.proj {z | Nonempty (Edge y z)} ∧
      IsStronglyInitial (X := (InfinityCat.fullSubcomplex Y.points {z | Nonempty (Edge y z)} :
        SSet.{u + 1})) ⟨y, (vertex_mem_fullSubcomplex_iff _).2 ⟨Edge.id y⟩⟩ := by
  refine ⟨fun ⟨P, hP, hy, h⟩ => ?_, fun h => ⟨_, h.1, _, h.2⟩⟩
  have e : P = {z | Nonempty (Edge y z)} := Set.ext fun z =>
    ⟨fun hz => (h.nonempty_edge ⟨z, (vertex_mem_fullSubcomplex_iff _).2 hz⟩).map fun a =>
        a.map (InfinityCat.fullSubcomplex Y.points P).ι,
      fun ⟨a⟩ => hP.mem_of_edge a ((vertex_mem_fullSubcomplex_iff _).1 hy)⟩
  subst e
  exact ⟨hP, h⟩

/-- The ground field as an animated algebra. -/
abbrev rationals : (animatedAlgebras ℚ) _⦋0⦌ :=
  DiscreteValues.discreteSimplex (m := op ⦋0⦌) (ComposableArrows.mk₀ (CommAlgCat.of ℚ ℚ))

/-- The complex numbers as an animated algebra over the rationals. -/
abbrev complexNumbers : (animatedAlgebras ℚ) _⦋0⦌ :=
  DiscreteValues.discreteSimplex (m := op ⦋0⦌) (ComposableArrows.mk₀ (CommAlgCat.of ℚ ℂ))

/-- The components of the rationals are the rationals. -/
def rationalsEquiv : (piZeroChain rationals).obj (0 : Fin 1) ≃ₐ[ℚ] ℚ :=
  CommAlgCat.algEquivOfIso ((DiscreteValues.componentsAlgebraIso (m := op ⦋0⦌)
    (ComposableArrows.mk₀ (CommAlgCat.of ℚ ℚ))).app (0 : Fin 1))

/-- The components of the complex numbers are the complex numbers. -/
def complexEquiv : (piZeroChain complexNumbers).obj (0 : Fin 1) ≃ₐ[ℚ] ℂ :=
  CommAlgCat.algEquivOfIso ((DiscreteValues.componentsAlgebraIso (m := op ⦋0⦌)
    (ComposableArrows.mk₀ (CommAlgCat.of ℚ ℂ))).app (0 : Fin 1))

/-- The terminal prestack over the rationals. -/
abbrev terminalPrestack : Prestack ℚ :=
  ⟨Over.mk (𝟙 _), MorphismProperty.rlp_of_isIso _ (𝟙 (animatedAlgebras ℚ))⟩

/-- An open of the spectrum of a field is empty or everything. -/
theorem opens_eq {R : Type} [CommRing R] (e : R ≃+* ℚ)
    (W : TopologicalSpace.Opens (PrimeSpectrum R))
    (q : PrimeSpectrum R) (hq : q ∈ W) (p : PrimeSpectrum R) : p ∈ W := by
  have hR : IsField R := e.toMulEquiv.isField (Field.toIsField ℚ)
  let := hR.toField
  rwa [Subsingleton.elim p q]

/-- The point `ℂ` of the terminal prestack is not an affine open. -/
theorem not_isAffineOpenPoint_complexNumbers :
    ¬IsAffineOpenPoint terminalPrestack complexNumbers := by
  rintro ⟨P, hP, hy, hinit⟩
  have hyP : complexNumbers ∈ P := by simpa using hy (𝟙 _)
  obtain ⟨W, hW⟩ := hP rationals
  let f : CommAlgCat.of ℚ ℚ ⟶ CommAlgCat.of ℚ ℂ := CommAlgCat.ofHom (Algebra.ofId ℚ ℂ)
  let e : Edge rationals complexNumbers :=
    (nerve.edgeMk f).map (animatedAlgebras.ofAlgebraFunctor ℚ)
  have : Nontrivial (pointRing (piZero ℚ) terminalPrestack.proj complexNumbers) :=
    complexEquiv.toEquiv.nontrivial
  obtain ⟨q, hq⟩ : ∃ q, q ∈ W :=
    ⟨_, (hW complexNumbers e).1 hyP
      ⟨Classical.arbitrary
        (PrimeSpectrum (pointRing (piZero ℚ) terminalPrestack.proj complexNumbers)), rfl⟩⟩
  have hx : rationals ∈ P := (hW rationals (Edge.id _)).2
    fun p _ => opens_eq rationalsEquiv.toRingEquiv W q hq p
  obtain ⟨a⟩ := hinit.nonempty_edge ⟨rationals, fun w => by
    rw [Subsingleton.elim w (𝟙 _), op_id, Functor.map_id_apply]; exact hx⟩
  let g := nerve.homEquiv (a.map ((InfinityCat.fullSubcomplex terminalPrestack.points P).ι ≫
    terminalPrestack.proj ≫ piZero ℚ))
  let c : ℂ →ₐ[ℚ] ℚ := rationalsEquiv.toAlgHom.comp
    (AlgHom.comp (show (piZeroChain complexNumbers).obj (0 : Fin 1) →ₐ[ℚ]
      (piZeroChain rationals).obj (0 : Fin 1) from g.hom) complexEquiv.symm.toAlgHom)
  have h := congrArg c Complex.I_mul_I
  rw [map_mul, map_neg, map_one] at h
  nlinarith [mul_self_nonneg (c Complex.I)]

/-- A ring isomorphic to `ℤ/4` has only one prime ideal. -/
theorem subsingleton_primeSpectrum {R : Type} [CommRing R] (e : R ≃+* ZMod 4) :
    Subsingleton (PrimeSpectrum R) := by
  have h (a : R) : a * a = 0 ∨ a * a = 1 := by
    have h4 : ∀ b : ZMod 4, b * b = 0 ∨ b * b = 1 := by decide
    simpa only [← map_mul, map_eq_zero_iff e e.injective, map_eq_one_iff e e.injective] using
      h4 (e a)
  have hp (p : PrimeSpectrum R) (a : R) : a ∈ p.asIdeal ↔ a * a = 0 := by
    refine ⟨fun ha => (h a).resolve_right fun h1 => p.2.ne_top ((Ideal.eq_top_iff_one _).2
      (h1 ▸ p.asIdeal.mul_mem_left a ha)), fun ha => ?_⟩
    exact (p.2.mem_or_mem (ha ▸ p.asIdeal.zero_mem : a * a ∈ p.asIdeal)).elim id id
  exact ⟨fun p q => PrimeSpectrum.ext (Ideal.ext fun a => (hp p a).trans (hp q a).symm)⟩

/-- The origin of the line of elements of `π₀` is no affine open, though it is initial among its
images, the points that vanish: as `2` vanishes in `ℤ/2`, an open would contain the only prime ideal
of `ℤ/4`, where `2` does not vanish. -/
theorem not_isAffineOpenPoint_zero : ¬IsAffineOpenPoint
    (functorPrestack (forget (CommAlgCat.{0} ℤ))) ((elementsInclusion _).app (op ⦋0⦌)
      (ComposableArrows.mk₀ ((forget (CommAlgCat.{0} ℤ)).elementsMk (.of ℤ ℤ) (0 : ℤ)))) := by
  let F := forget (CommAlgCat.{0} ℤ)
  let pt (a : F.Elements) : (functorPrestack F).points _⦋0⦌ :=
    (elementsInclusion F).app (op ⦋0⦌) (ComposableArrows.mk₀ a)
  let edge {a b : F.Elements} (f : a ⟶ b) : Edge (pt a) (pt b) :=
    (nerve.edgeMk f).map (elementsInclusion F)
  let x : F.Elements := F.elementsMk (.of ℤ (ZMod 4)) (2 : ZMod 4)
  let z : F.Elements := F.elementsMk (.of ℤ (ZMod 2)) (0 : ZMod 2)
  intro h
  obtain ⟨W, hW⟩ := (isAffineOpenPoint_iff.1 h).1 (pt x)
  let f : x ⟶ z := CategoryOfElements.homMk _ _
    (CommAlgCat.ofHom (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toIntAlgHom) (by decide)
  let g : F.elementsMk (.of ℤ ℤ) (0 : ℤ) ⟶ z := CategoryOfElements.homMk _ _
    (CommAlgCat.ofHom (Algebra.ofId ℤ (ZMod 2))) (map_zero (Algebra.ofId ℤ (ZMod 2)))
  have hx : Subsingleton (PrimeSpectrum (pointRing (piZero ℤ) (functorPrestack F).proj (pt x))) :=
    subsingleton_primeSpectrum
      (CommAlgCat.algEquivOfIso (piZeroOfAlgebraIso (.of ℤ (ZMod 4)))).toRingEquiv
  have hz : Nontrivial (pointRing (piZero ℤ) (functorPrestack F).proj (pt z)) :=
    (CommAlgCat.algEquivOfIso (piZeroOfAlgebraIso (.of ℤ (ZMod 2)))).toEquiv.nontrivial
  have hq := (hW _ (edge f)).1 ⟨edge g⟩ ⟨Classical.arbitrary _, rfl⟩
  obtain ⟨e⟩ := (hW _ (Edge.id _)).2 fun q _ => hx.elim _ q ▸ hq
  let c : (discreteElements F).obj (F.elementsMk (.of ℤ ℤ) (0 : ℤ)) ⟶ (discreteElements F).obj x :=
    nerve.homEquiv (e.map ((fibreProduct (ClassicalPrestack.ofFunctor F).pointsProjection
      (piZero ℤ)).ι ≫ CartesianMonoidalCategory.fst _ _))
  let i := (CommAlgCat.algEquivOfIso ((discretePiZeroIso ℤ).app (.of ℤ (ZMod 4)))).symm
  have h2 : i (2 : ZMod 4) = 0 :=
    c.2.symm.trans ((congrArg c.1.hom (map_zero
      ((discretePiZeroIso ℤ).inv.app (.of ℤ ℤ)).hom)).trans (map_zero c.1.hom))
  exact (by decide : (2 : ZMod 4) ≠ 0) ((map_eq_zero_iff i i.injective).1 h2)

/-- An affine open of the spectrum of the rationals is empty or the rationals. -/
theorem affineOpen_rationals {y : (Spec rationals).points _⦋0⦌}
    (hy : IsAffineOpenPoint (Spec rationals) y) :
    Subsingleton ((piZeroChain ((Spec rationals).proj.app _ y)).obj (0 : Fin 1)) ∨
      ∃ e : Edge rationals ((Spec rationals).proj.app _ y), IsInvertibleEdge e := by
  have := animatedAlgebras.quasicategory ℚ
  obtain ⟨P, hP, hyP, hinit⟩ := hy
  have h := AffineOpens.empty_or_invertible (Y := Spec rationals)
    (x := Spec.identityPoint rationals)
    (HomInitial.isStronglyInitial_identity rationals)
    (by rw [Spec.proj_identityPoint]
        exact rationalsEquiv.toMulEquiv.isField (Field.toIsField ℚ)) hP hyP hinit
  rwa [Spec.proj_identityPoint] at h

/-- Affines are covered by their affine opens: every point comes from the identity point. -/
theorem hasAffineOpenCover_spec (A : (animatedAlgebras k) _⦋0⦌) : (Spec A).HasAffineOpenCover :=
  fun x _ => ⟨_, isAffineOpenPoint_identityPoint A,
    (AffineOpenPoints.isStronglyInitial_identityPoint A).nonempty_edge x⟩

/-! ### Classical stacks -/

/-- The prestack without points is not classical, as it is no stack. -/
theorem not_isClassical_noPoints :
    ¬IsClassical (algebraLocus (k := k) (fun _ => False) fun _ _ _ h => h) := fun h => by
  obtain ⟨A, hA⟩ := exists_isStronglyFinal_animatedAlgebras k
  obtain ⟨y, -⟩ := (ClassicalAmongSanity.isDerivedStack_of_isClassicalAmong h).exists_point_over hA
  exact y.2 (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)

/-! ### Finite type -/

/-- A scheme is locally almost of finite type when it is so as a prestack: it is convergent, and its
points on `n`-truncated algebras commute with filtered colimits. -/
theorem isLocallyAlmostFiniteType_iff (Y : Prestack k) :
    IsLocallyAlmostFiniteType Y ↔
      IsConvergent Y ∧ ∀ n, PreservesFilteredColimitsOfTruncated n Y :=
  Iff.rfl

/-- The affine line is locally almost of finite type. -/
theorem isLocallyAlmostFiniteType_line :
    IsLocallyAlmostFiniteType (Spec (ofAlgebra (k := k) (MvPolynomial (Fin 1) k))) :=
  FurtherNotions.isLocallyAlmostOfFiniteType_spec_polynomials k

/-- The components of an affine scheme locally almost of finite type are of finite presentation. -/
theorem finitePresentation_of_isLocallyAlmostFiniteType {A : (animatedAlgebras k) _⦋0⦌}
    (h : IsLocallyAlmostFiniteType (Spec A)) :
    Algebra.FinitePresentation k ((piZeroChain A).obj (0 : Fin 1)) :=
  (preservesFilteredColimitsOfTruncated_spec_iff A).1 (h.2 0)

/-- The spectrum of polynomials in infinitely many variables is not locally almost of finite
type. -/
theorem not_isLocallyAlmostFiniteType_spec_mvPolynomial [Nontrivial k] :
    ¬IsLocallyAlmostFiniteType (Spec (AlmostFiniteTypeSanity.discreteVertex
      (CommAlgCat.of k (MvPolynomial (ULift.{u} ℕ) k)))) := fun h =>
  have := finitePresentation_of_isLocallyAlmostFiniteType h
  AlmostFiniteTypeSanity.not_isAlmostFiniteType_mvPolynomial (k := k)
    ((AlmostFiniteTypeSanity.isAlmostFiniteType_discreteVertex _).2
      (Algebra.FiniteType.equiv inferInstance (AlmostFiniteTypeSanity.componentsEquiv _)))

/-- The prestack under the rational numbers is convergent, but over the integers it is not locally
almost of finite type. -/
theorem not_isLocallyAlmostFiniteType_underPrestack :
    ¬IsLocallyAlmostFiniteType (underPrestack RationalExamples.rationals) :=
  LocallyAlmostFiniteTypeSanity.underPrestack_rationals_not_laft

/-- The prestack of germs of homotopy commutes with filtered colimits of truncated algebras, but it
is not convergent, so it is not locally almost of finite type. -/
theorem not_isLocallyAlmostFiniteType_germPrestack :
    ¬IsLocallyAlmostFiniteType (germPrestack CocycleAlgebra.F₂) :=
  LocallyAlmostFiniteTypeSanity.germPrestack_not_laft

/-- The prestack of sequences of loops is convergent and commutes with filtered colimits of
`0`-truncated algebras. -/
theorem isConvergent_loopPrestack : IsConvergent (loopPrestack k) ∧
    PreservesFilteredColimitsOfTruncated 0 (loopPrestack k) :=
  ⟨FurtherNotions.LoopSequences.loopPrestack.isConvergent k,
    FurtherNotions.LoopSequences.loopPrestack.preserves_zero k⟩

/-- Over the field with two elements this prestack does not commute with filtered colimits of
`1`-truncated algebras, so it is not locally almost of finite type. -/
theorem not_isLocallyAlmostFiniteType_loopPrestack :
    ¬IsLocallyAlmostFiniteType (loopPrestack CocycleAlgebra.F₂) :=
  fun h => FurtherNotions.LoopSequences.loopPrestack.not_preserves_one (h.2 1)

/-! ### Covers and affine schemes over a `ℚ`-algebra -/

variable [Algebra ℚ k]

section Covers

variable {Z : Prestack k} {ι : Type*} {y : ι → Z.points _⦋0⦌}

/-- Over a `ℚ`-algebra affine opens that cover have charts that cover. -/
theorem exists_charts (hy : ∀ i, IsAffineOpenPoint Z (y i))
    (hc : ∀ x, IsField (pointRing (piZero k) Z.proj x) → ∃ i, Nonempty (Edge (y i) x)) :
    ∃ c : ι → AffineChart Z, (∀ i, ∃ e : Edge (Z.proj.app _ (y i)) (Z.proj.app _ (c i).1.1.1),
      IsInvertibleEdge e) ∧
      ∀ x, IsField (pointRing (piZero k) Z.proj x) → ∃ i, Nonempty (Edge (c i).1.1.1 x) := by
  have := animatedAlgebras.quasicategory k
  have := Z.2.innerFibration
  have : Quasicategory Z.points := quasicategory_of_innerFibration Z.proj
  choose c e he using fun i => exists_chart_of_isAffineOpenPoint
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) (hy i)
  refine ⟨c, fun i => ⟨(e i).map Z.proj, (he i).map _⟩, fun x hx => ?_⟩
  obtain ⟨i, ⟨f⟩⟩ := hc x hx
  obtain ⟨I⟩ := (he i).nonempty_invStruct
  exact ⟨i, ⟨(exists_compStruct I.inv f).choose⟩⟩

/-- **A derived scheme is classical** exactly when its affine opens that cover have discrete
algebras. -/
theorem isClassical_iff_of_cover (hZ : IsDerivedStack Z.obj) (hy : ∀ i, IsAffineOpenPoint Z (y i))
    (hc : ∀ x, IsField (pointRing (piZero k) Z.proj x) → ∃ i, Nonempty (Edge (y i) x)) :
    IsClassical Z ↔ ∀ i, IsTruncated 0 (Z.proj.app _ (y i)) :=
  ⟨fun h i => h.isTruncated _ (hy i), isUniversalMapTo_classicalPointsInclusion_of_cover hZ hy hc⟩

/-- So it is classical exactly when all its affine opens have discrete algebras. -/
theorem isClassical_iff_of_hasAffineOpenCover (hZ : IsDerivedStack Z.obj)
    (hc : Z.HasAffineOpenCover) :
    IsClassical Z ↔ ∀ y, IsAffineOpenPoint Z y → IsTruncated 0 (Z.proj.app _ y) :=
  (isClassical_iff_of_cover (y := fun y : {y // IsAffineOpenPoint Z y} => y.1) hZ (fun y => y.2)
    fun x hx => let ⟨y, hy, e⟩ := hc x hx; ⟨⟨y, hy⟩, e⟩).trans Subtype.forall

end Covers

/-- The basic open of an affine where `r` is invertible is an affine open: from its point there is
an edge to exactly those points at which `r` is invertible. -/
theorem exists_isAffineOpenPoint_basicOpen (A : (animatedAlgebras k) _⦋0⦌)
    (r : pointRing (piZero k) (Spec A).proj (Spec.identityPoint A)) :
    ∃ y, IsAffineOpenPoint (Spec A) y ∧ ∀ (z : (Spec A).points _⦋0⦌)
      (d : Edge (Spec.identityPoint A) z),
      Nonempty (Edge y z) ↔ IsUnit ((pointMap (piZero k) (Spec A).proj d).hom r) := by
  obtain ⟨P, hP, hr, x, e, hx, -⟩ :=
    exists_isEtale_basicOpen (AffineOpenPoints.isStronglyInitial_identityPoint A) r
  have hxP : x.1 ∈ P := (vertex_mem_fullSubcomplex_iff _).1 x.2
  refine ⟨x.1, ⟨P, hP, x.2, hx⟩, fun z d =>
    ⟨fun ⟨g⟩ => (hr z d).1 (hP.mem_of_edge g hxP), fun h => ?_⟩⟩
  obtain ⟨g⟩ := hx.nonempty_edge ⟨z, (vertex_mem_fullSubcomplex_iff _).2 ((hr z d).2 h)⟩
  exact ⟨g.map (InfinityCat.fullSubcomplex (Spec A).points P).ι⟩

/-- The affine line without its origin: an affine open that is neither empty nor the line. -/
theorem exists_isAffineOpenPoint_line [Nontrivial k] :
    ∃ y, IsAffineOpenPoint (Spec (AlmostFiniteTypeSanity.discreteVertex
        (CommAlgCat.of k (Polynomial k)))) y ∧
      Nontrivial (pointRing (piZero k) (Spec _).proj y) ∧
      IsEmpty (Edge y (Spec.identityPoint _)) := by
  let A := AlmostFiniteTypeSanity.discreteVertex (CommAlgCat.of k (Polynomial k))
  obtain ⟨φ⟩ := AffineOpenPoints.nonempty_algEquiv_of_proj_eq (Spec A) (Spec.identityPoint A)
    (CommAlgCat.of k (Polynomial k)) (Spec.proj_identityPoint A)
  obtain ⟨y, hy, h⟩ := exists_isAffineOpenPoint_basicOpen A (φ.symm Polynomial.X)
  obtain ⟨q, γ, hγ⟩ := exists_isPointLocalisation
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) (Spec.identityPoint A)
    (φ.symm Polynomial.X)
  obtain ⟨g⟩ := (h q γ).2 hγ.isUnit
  refine ⟨y, hy, ?_, ⟨fun e => ?_⟩⟩
  · obtain ⟨f, -⟩ := hγ.exists_comp_eq (CommAlgCat.of k k)
      (CommAlgCat.ofHom ((Polynomial.aeval (1 : k)).comp φ.toAlgHom)) (by
        change IsUnit (Polynomial.aeval (1 : k) (φ (φ.symm (Polynomial.X : Polynomial k))))
        rw [φ.apply_symm_apply, Polynomial.aeval_X]
        exact isUnit_one)
    have := f.hom.toRingHom.domain_nontrivial
    exact (pointMap (piZero k) (Spec A).proj g).hom.toRingHom.domain_nontrivial
  · have h' := (h _ (Edge.id _)).1 ⟨e⟩
    rw [pointMap_id] at h'
    exact Polynomial.not_isUnit_X (by simpa using h'.map φ)

/-- **Affine derived schemes**: an affine is classical exactly when its algebra is discrete. -/
theorem isClassical_spec_iff (A : (animatedAlgebras k) _⦋0⦌) :
    IsClassical (Spec A) ↔ IsTruncated 0 A := by
  rw [IsClassical, ClassicalAmongSanity.isClassicalAmong_spec_iff, mem_discreteAnimatedObjects_iff,
    isTruncated_zero_iff]
  exact and_iff_right ((vertex_mem_fullSubcomplex_iff _).1 A.2)

/-- The spectrum of a closed odd generator is not classical. -/
theorem not_isClassical_spec_closedOdd :
    ¬IsClassical (Spec DGExamples.closedOddVertex) := fun h =>
  AlmostFiniteTypeSanity.not_subsingleton_homotopyGroup_closedOdd
    ((isClassical_spec_iff _).1 h 1 one_pos)

/-- **The derived stack of a scheme is classical**: the universal one under its points on
algebras. -/
theorem isClassical_of_scheme {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    {Y : Prestack k} {η : (schemeAnimatedPoints k).obj X ⟶ Y.obj}
    (hη : IsUniversalMapTo IsDerivedStack η) : IsClassical Y :=
  let ⟨_, hu⟩ := exists_toSchemeAnimatedPoints k
  isUniversalMapTo_classicalPointsInclusion ((hu X).comp hη)

/-- **All derived stacks**, schemes or not: the classical ones are the universal ones under
prestacks on ordinary algebras. -/
theorem isClassical_iff_exists (Y : Prestack k) :
    IsClassical Y ↔ ∃ X : Over (nerve (CommAlgCat.{u} k) : SSet.{u + 1}), leftFibrations X.hom ∧
      ∃ η : (Over.map (ofAlgebraFunctor k)).obj X ⟶ Y.obj, IsUniversalMapTo IsDerivedStack η :=
  ClassicalAmongSanity.isClassicalAmong_iff_exists Y.obj

/-- The spectrum of the rationals is classical. -/
theorem isClassical_spec_rationals : IsClassical (Spec rationals) :=
  (isClassical_spec_iff _).2 fun m hm => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    exact DiscreteValues.subsingleton_homotopyGroup m (m := op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of ℚ ℚ)) (0 : Fin 1)

/-! ### Sheaves -/

/-- The structure sheaf is connective. -/
theorem structureSheaf_mem_connectiveSheaves (Y : Prestack k) :
    structureSheaf Y ∈ connectiveSheaves Y :=
  fun y a _ hn => homologyVanishes_structureSheaf_of_neg Y y hn a

/-- The structure sheaf of the spectrum of a closed odd generator is connective. -/
theorem structureSheaf_closedOdd_mem_connectiveSheaves :
    structureSheaf (Spec DGExamples.closedOddVertex) ∈
      connectiveSheaves (Spec DGExamples.closedOddVertex) :=
  structureSheaf_mem_connectiveSheaves _

/-- Pullbacks of connective sheaves are connective. -/
theorem underlyingPullback_mem_connectiveSheaves {X Y : Prestack k} (f : X ⟶ Y)
    {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hF : F ∈ connectiveSheaves Y) :
    (underlyingPullback f).app _ F ∈ connectiveSheaves X := fun x => by
  rw [valueTuple_pullback]
  exact hF _

/-- **Connectivity is read on affines**: a sheaf on any prestack is connective exactly when all its
pullbacks to affines are. -/
theorem mem_connectiveSheaves_iff {Y : Prestack k} {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌} :
    F ∈ connectiveSheaves Y ↔ ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (f : Spec ((toAnimated k).app _ (algebraVertex R)) ⟶ Y),
        (underlyingPullback f).app _ F ∈ connectiveSheaves _ := by
  refine ⟨fun h _ f => underlyingPullback_mem_connectiveSheaves f h, fun h y => ?_⟩
  have := animatedAlgebras.quasicategory k
  obtain ⟨⟨⟨x, S⟩, hx⟩, rfl⟩ : ∃ y', y' = y := ⟨y, rfl⟩
  obtain ⟨R, rfl⟩ : ∃ R, algebraVertex R = S := ⟨_, algebraVertex_algebraOf S⟩
  obtain ⟨g, hg, hgx⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial Y.2
    (Spec ((toAnimated k).app _ (algebraVertex R))).proj (HomInitial.isStronglyInitial_identity _) x
      (hx.trans (Spec.proj_identityPoint _).symm)
  let f : Spec ((toAnimated k).app _ (algebraVertex R)) ⟶ Y :=
    ObjectProperty.homMk (Over.homMk g hg)
  have hf : (dgPointsMap f).app _ (Spec.dgIdentityPoint (algebraVertex R)) =
      ⟨(x, algebraVertex R), hx⟩ := Subtype.ext (Prod.ext hgx rfl)
  have h' := h R f (Spec.dgIdentityPoint (algebraVertex R))
  rwa [valueTuple_pullback, hf] at h'

/-- The structure sheaf of a classical scheme is coherent. -/
theorem structureSheaf_mem_coherentObjects {Y : Prestack k} (hY : IsClassical Y) :
    structureSheaf Y ∈ coherentObjects Y := by
  refine ⟨⟨0, 0, fun y hy a n hn => ?_⟩,
    fun y hy a => (isCoherent_structureSheaf Y y (hY.isTruncated _ hy) a).2⟩
  rcases hn with hn | hn
  · exact homologyVanishes_structureSheaf_of_neg Y y hn a
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn.le
    exact homologyVanishes_structureSheaf_of_subsingleton Y y
      (hY.isTruncated _ hy m (by omega)) a

/-- The structure sheaf of the spectrum of the rationals is a coherent sheaf. -/
theorem structureSheaf_rationals_mem :
    structureSheaf (Spec rationals) ∈ coherentObjects (Spec rationals) :=
  structureSheaf_mem_coherentObjects isClassical_spec_rationals

/-- On the spectrum of a closed generator of degree two the structure sheaf is not coherent. -/
theorem structureSheaf_even_not_mem :
    structureSheaf (Spec ((toAnimated ℚ).app _ (algebraVertex DGExamples.evenAlgebra))) ∉
      coherentObjects (Spec ((toAnimated ℚ).app _ (algebraVertex DGExamples.evenAlgebra))) := by
  rintro ⟨⟨b, c, hbc⟩, -⟩
  let y := Spec.dgIdentityPoint (algebraVertex DGExamples.evenAlgebra)
  have hc : c < (2 * (c.toNat + 1) : ℕ) := by push_cast; omega
  have h : ∀ a, ((tupleOf ((evaluation _ y).app _ (structureSheaf _).1).1).obj
      a).toDGModule.HomologyVanishes ((2 * (c.toNat + 1) : ℕ) : ℤ) :=
    fun a => hbc y (isAffineOpenPoint_identityPoint _) a _ (Or.inr hc)
  rw [tupleOf_structureSheaf] at h
  obtain ⟨z, hz, hdz, hnz⟩ := DGExamples.exists_cycle_evenAlgebra (c.toNat + 1)
  obtain ⟨w, -, hw⟩ := (SemifreeModule.homologyVanishes_unit_iff _).1 (h (0 : Fin 1)) z
    (by push_cast; exact hz) hdz
  exact hnz w hw

/-- On the point the shift `O[l]` of the structure sheaf is connective exactly for `l ≥ 0`. -/
theorem freeSheaf_mem_connectiveSheaves_iff [Nontrivial k] (l : ℤ) :
    freeSheaf (Prestack.point k) l ∈ connectiveSheaves (Prestack.point k) ↔ 0 ≤ l := by
  refine ⟨fun h => not_lt.1 fun hl => ?_,
    fun hl y a _ hn => homologyVanishes_freeSheaf_of_lt _ l y (lt_of_lt_of_le hn hl) a⟩
  refine not_homologyVanishes_freeSheaf (Prestack.point k) l
    (⟨((toAnimated k).app _ (algebraVertex (groundSemifree k)), algebraVertex (groundSemifree k)),
      rfl⟩ : (dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌) ?_ fun a => h _ a l hl
  intro e he hde
  obtain rfl : e = 0 := eq_zero_of_mem_groundDeg k one_ne_zero he
  exact zero_ne_one (α := k) ((map_zero _).symm.trans hde)

/-- The category of coherent sheaves on the spectrum of the rationals has the structure sheaf as
an object. -/
theorem exists_coherentSheaves_structureSheaf :
    ∃ x : (coherentSheaves (Spec rationals) : SSet.{1}) _⦋0⦌,
      (coherentSheavesIncl (Spec rationals)).app _ x = structureSheaf (Spec rationals) :=
  ⟨⟨_, (vertex_mem_fullSubcomplex_iff _).2 structureSheaf_rationals_mem⟩, rfl⟩

/-- That of the spectrum of a closed generator of degree two does not. -/
theorem not_exists_coherentSheaves_structureSheaf_even :
    ¬∃ x : (coherentSheaves (Spec ((toAnimated ℚ).app _
        (algebraVertex DGExamples.evenAlgebra))) : SSet.{1}) _⦋0⦌,
      (coherentSheavesIncl (Spec ((toAnimated ℚ).app _
        (algebraVertex DGExamples.evenAlgebra)))).app _ x = structureSheaf _ :=
  fun ⟨x, hx⟩ => structureSheaf_even_not_mem (hx ▸ (vertex_mem_fullSubcomplex_iff _).1 x.2)

/-- The coherent sheaves form a full subcategory: the inclusion is fully faithful. -/
theorem isFullyFaithful_coherentSheavesIncl (Y : Prestack k) :
    InfinityCat.IsFullyFaithful (coherentSheavesIncl Y) :=
  haveI := quasicategory_qcoh Y
  isFullyFaithful_fullSubcomplex_ι _

/-- It takes each coherent sheaf, and each simplex of coherent sheaves, to itself. -/
theorem coherentSheavesIncl_apply (Y : Prestack k) {d : SimplexCategoryᵒᵖ}
    (x : (coherentSheaves Y : SSet.{u + 1}).obj d) : (coherentSheavesIncl Y).app d x = x.1 :=
  rfl

/-- The objects of this subcategory are exactly the coherent sheaves. -/
theorem exists_coherentSheavesIncl_iff (Y : Prestack k)
    (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    (∃ x : (coherentSheaves Y : SSet.{u + 1}) _⦋0⦌, (coherentSheavesIncl Y).app _ x = F) ↔
      F ∈ coherentObjects Y :=
  ⟨fun ⟨x, hx⟩ => hx ▸ (vertex_mem_fullSubcomplex_iff _).1 x.2,
    fun h => ⟨⟨_, (vertex_mem_fullSubcomplex_iff _).2 h⟩, rfl⟩⟩

/-- On the spectrum of a semifree algebra `R` the coherent sheaves are those with a coherent module
of global sections, and the connective sheaves those with a connective one. -/
theorem mem_iff_underlyingEvaluation_mem (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (F : (QCoh (Spec ((toAnimated k).app _ (algebraVertex R))) : SSet.{u + 1}) _⦋0⦌) :
    (F ∈ coherentObjects _ ↔
        (underlyingEvaluation _ (Spec.dgIdentityPoint (algebraVertex R))).app _ F
          ∈ coherentModuleObjects R) ∧
      (F ∈ connectiveSheaves _ ↔
        (underlyingEvaluation _ (Spec.dgIdentityPoint (algebraVertex R))).app _ F
          ∈ connectiveModuleObjects R) :=
  ⟨mem_coherentObjects_spec_iff R F, mem_connectiveSheaves_spec_iff R F⟩

/-- In particular `F` is connective exactly when its module of global sections is. -/
theorem mem_connectiveSheaves_iff_underlyingEvaluation_mem
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (F : (QCoh (Spec ((toAnimated k).app _ (algebraVertex R))) : SSet.{u + 1}) _⦋0⦌) :
    F ∈ connectiveSheaves _ ↔ (underlyingEvaluation _ (Spec.dgIdentityPoint
      (algebraVertex R))).app _ F ∈ connectiveModuleObjects R :=
  mem_connectiveSheaves_spec_iff R F

/-- And `F` is coherent exactly when its module of global sections is. -/
theorem mem_coherentObjects_iff_underlyingEvaluation_mem
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (F : (QCoh (Spec ((toAnimated k).app _ (algebraVertex R))) : SSet.{u + 1}) _⦋0⦌) :
    F ∈ coherentObjects _ ↔ (underlyingEvaluation _ (Spec.dgIdentityPoint
      (algebraVertex R))).app _ F ∈ coherentModuleObjects R :=
  mem_coherentObjects_spec_iff R F

/-- So a coherent sheaf gives a coherent module over `R` and a connective sheaf a connective one. -/
theorem underlyingEvaluation_mem (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (F : (QCoh (Spec ((toAnimated k).app _ (algebraVertex R))) : SSet.{u + 1}) _⦋0⦌) :
    (F ∈ coherentObjects _ →
        (underlyingEvaluation _ (Spec.dgIdentityPoint (algebraVertex R))).app _ F
          ∈ coherentModuleObjects R) ∧
      (F ∈ connectiveSheaves _ →
        (underlyingEvaluation _ (Spec.dgIdentityPoint (algebraVertex R))).app _ F
          ∈ connectiveModuleObjects R) :=
  (mem_iff_underlyingEvaluation_mem R F).imp Iff.mp Iff.mp

/-- If `R` is coherent over itself and `H₀(R)` Noetherian, perfect sheaves on the spectrum of `R`
are coherent. -/
theorem mem_coherentObjects_of_isPerfectObject_spec (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    [IsNoetherianRing R.1.zeroHomology] (hR : (DGModule.self R.1.obj).IsCoherent)
    (F : (QCoh (Spec ((toAnimated k).app _ (algebraVertex R))) : SSet.{u + 1}) _⦋0⦌)
    (hF : IsPerfectObject _ F) : F ∈ coherentObjects _ :=
  mem_coherentObjects_of_isPerfectObject R hR hF

/-- The structure sheaf of the spectrum of a closed generator of degree one, which is not classical,
is coherent. -/
theorem structureSheaf_closedOdd_mem :
    structureSheaf (Spec DGExamples.closedOddVertex) ∈
      coherentObjects (Spec DGExamples.closedOddVertex) :=
  structureSheaf_closedOdd_mem_coherentObjects

/-- On the spectrum of the ground ring a sum of shifts of the structure sheaf is coherent exactly
when it is finite. -/
theorem freeFamilySheaf_mem_coherentObjects_iff [Nontrivial k] {ι : Type u} (m : ι → ℤ) :
    freeFamilySheaf m (Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k)))) ∈
      coherentObjects (Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k)))) ↔
        Finite ι := by
  refine (mem_coherentObjects_spec_iff _ _).trans ?_
  change (∀ a, ((tupleOf ((evaluation _ (Spec.dgIdentityPoint (algebraVertex
    (groundSemifree k)))).app _ (freeFamilySheaf m _).1).1).obj a).toDGModule.IsCoherent) ↔ _
  rw [tupleOf_freeFamilySheaf, ← DGExamples.groundFree_isCoherent_iff k m]
  exact ⟨fun h => h (0 : Fin 1), fun h _ => h⟩

/-- There each shift `O[l]` is an object of the category of coherent sheaves: its objects are
complexes, not only sheaves in degree zero. -/
theorem exists_coherentSheaves_shift [Nontrivial k] (l : ℤ) :
    ∃ x : (coherentSheaves (Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k)))) :
        SSet.{u + 1}) _⦋0⦌,
      (coherentSheavesIncl _).app _ x = freeFamilySheaf (fun _ : PUnit.{u + 1} => l) _ :=
  (exists_coherentSheavesIncl_iff _ _).2
    ((freeFamilySheaf_mem_coherentObjects_iff _).2 inferInstance)

/-- There such a sum of shifts is connective exactly when none of them is negative. -/
theorem freeFamilySheaf_mem_connectiveSheaves_iff [Nontrivial k] {ι : Type u} (m : ι → ℤ) :
    freeFamilySheaf m (Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k)))) ∈
      connectiveSheaves (Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k)))) ↔
        ∀ i, 0 ≤ m i := by
  refine (mem_connectiveSheaves_spec_iff _ _).trans ?_
  change (∀ a, ∀ n : ℤ, n < 0 → ((tupleOf ((evaluation _ (Spec.dgIdentityPoint (algebraVertex
    (groundSemifree k)))).app _ (freeFamilySheaf m _).1).1).obj
      a).toDGModule.HomologyVanishes n) ↔ _
  rw [tupleOf_freeFamilySheaf]
  refine ⟨fun h i => not_lt.1 fun hi => (DGExamples.groundFree_homologyVanishes_iff k m _).1
    (h (0 : Fin 1) _ hi) i rfl, fun h _ n hn =>
      (DGExamples.groundFree_homologyVanishes_iff k m n).2 fun i hi => ?_⟩
  have := h i
  omega

/-- The sum of the shifts `O[-m]` over all natural `m` is not coherent there: its homology is
unbounded below, though finitely generated in each degree. -/
theorem freeFamilySheaf_unbounded_not_mem [Nontrivial k] :
    freeFamilySheaf (fun m : ULift.{u} ℕ => -(m.down : ℤ))
        (Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k)))) ∉
      coherentObjects (Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k)))) := by
  rw [freeFamilySheaf_mem_coherentObjects_iff, not_finite_iff_infinite]
  infer_instance

/-- The sum of infinitely many copies of the structure sheaf is not coherent there. -/
theorem freeFamilySheaf_infiniteRank_not_mem [Nontrivial k] :
    freeFamilySheaf (fun _ : ULift.{u} ℕ => (0 : ℤ))
        (Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k)))) ∉
      coherentObjects (Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k)))) := by
  rw [freeFamilySheaf_mem_coherentObjects_iff, not_finite_iff_infinite]
  infer_instance

/-- **A coherent sheaf restricts to a coherent one on every affine open**: its pullback to the
spectrum of an algebra that is an affine open is coherent. -/
theorem underlyingPullback_mem_coherentObjects {Y : Prestack k} {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hF : F ∈ coherentObjects Y) {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (f : Spec ((toAnimated k).app _ (algebraVertex R)) ⟶ Y)
    (hf : IsAffineOpenPoint Y ((Hom.points f).app _ (Spec.identityPoint _))) :
    (underlyingPullback f).app _ F ∈ coherentObjects _ := by
  have h : ∀ a, ((valueTuple _ ((underlyingPullback f).app _ F)
      (Spec.dgIdentityPoint (algebraVertex R))).obj a).toDGModule.IsCoherent := by
    rw [valueTuple_pullback]
    obtain ⟨⟨b, c, hbc⟩, hfin⟩ := hF
    exact fun a => ⟨⟨b, c, fun n hn => hbc _ hf a n hn⟩, hfin _ hf a⟩
  exact (mem_coherentObjects_spec_iff R _).2 h

omit [Algebra ℚ k] in
/-- The point of `Y` that a map from the spectrum of a semifree algebra gives. -/
abbrev pointOf {Y : Prestack k} {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (f : Spec ((toAnimated k).app _ (algebraVertex R)) ⟶ Y) : Y.points _⦋0⦌ :=
  (Hom.points f).app _ (Spec.identityPoint _)

/-- **Coherence is local**: a sheaf is coherent exactly when it is so on finitely many affine opens
that cover. -/
theorem mem_coherentObjects_iff_of_cover {Y : Prestack k} {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    {ι : Type*} [Finite ι] {R : ι → {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (f : ∀ i, Spec ((toAnimated k).app _ (algebraVertex (R i))) ⟶ Y)
    (hf : ∀ i, IsAffineOpenPoint Y (pointOf (f i)))
    (hc : ∀ x, IsField (pointRing (piZero k) Y.proj x) → ∃ i, Nonempty (Edge (pointOf (f i)) x)) :
    F ∈ coherentObjects Y ↔ ∀ i, (underlyingPullback (f i)).app _ F ∈ coherentObjects _ := by
  refine ⟨fun h i => underlyingPullback_mem_coherentObjects h (f i) (hf i), fun h => ?_⟩
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  let c : ι → AffineChart Y := fun i =>
    ⟨(dgPointsMap (f i)).app _ (Spec.dgIdentityPoint (algebraVertex (R i))), hf i⟩
  have hcoh : ∀ i a, ((valueTuple Y F (c i).1).obj a).toDGModule.IsCoherent := fun i => by
    have h : ∀ a, ((valueTuple _ ((underlyingPullback (f i)).app _ F)
        (Spec.dgIdentityPoint (algebraVertex (R i)))).obj a).toDGModule.IsCoherent :=
      (mem_coherentObjects_spec_iff (R i) _).1 (h i)
    rwa [valueTuple_pullback] at h
  choose lo hi hlh using fun q : Σ i, Fin (valueTuple Y F (c i).1).index.card => (hcoh q.1 q.2).1
  obtain ⟨b, hb⟩ := Finite.exists_ge lo
  obtain ⟨d, hd⟩ := Finite.exists_le hi
  refine ⟨⟨b, d, fun p hp a n hn => homologyVanishes_of_charts hT hc (exists_basicOpen hT) F n
    (fun i a => hlh ⟨i, a⟩ n ?_) ⟨p, hp⟩ a⟩, fun p hp a n => hasFiniteHomology_of_charts hT hc
      (exists_basicOpen hT) F n (fun i a' => (hcoh i a').2 n) ⟨p, hp⟩ a⟩
  have := hb ⟨i, a⟩
  have := hd ⟨i, a⟩
  omega

/-- On a prestack with an affine open that is not empty, affine or not, a coherent sum of shifts of
the structure sheaf is finite. -/
theorem finite_of_freeFamilySheaf_mem_coherentObjects {Y : Prestack k} {y : Y.points _⦋0⦌}
    (hy : IsAffineOpenPoint Y y) (hn : Nontrivial (pointRing (piZero k) Y.proj y)) {ι : Type u}
    {m : ι → ℤ} (h : freeFamilySheaf m Y ∈ coherentObjects Y) : Finite ι := by
  obtain ⟨c, e, he⟩ := exists_chart_of_isAffineOpenPoint
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) hy
  obtain ⟨I⟩ := he.nonempty_invStruct
  have : Nontrivial c.algebra.1.zeroHomology :=
    ((pointMap (piZero k) Y.proj I.inv).hom.toRingHom.comp
      c.piZeroEquiv.toRingEquiv.toRingHom).domain_nontrivial
  obtain ⟨⟨a, b, hab⟩, hfin⟩ := h
  have h : ∀ j, ((valueTuple Y (freeFamilySheaf m Y) c.1).obj j).toDGModule.IsCoherent :=
    fun j => ⟨⟨a, b, fun n hn => hab _ c.2 j n hn⟩, hfin _ c.2 j⟩
  unfold valueTuple at h
  rw [tupleOf_freeFamilySheaf] at h
  exact finite_of_isCoherent_free (fun b hb hd => one_ne_zero (α := c.algebra.1.zeroHomology)
    ((map_one c.algebra.1.toZeroHomology).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.2 ⟨b, hb, hd⟩))) (h (0 : Fin 1))

/-- On the plane without its origin, which is not affine, the sum of infinitely many copies of the
structure sheaf is not coherent. -/
theorem freeFamilySheaf_puncturedPlane_not_mem [IsDomain k] :
    freeFamilySheaf (fun _ : ULift.{u} ℕ => (0 : ℤ)) (FurtherNotions.puncturedPlane k) ∉
      coherentObjects (FurtherNotions.puncturedPlane k) := fun h => by
  let R := MvPolynomial (Fin 2) k
  let K := CommAlgCat.of R (FractionRing R)
  have hK : Set.range (PrimeSpectrum.comap (algebraMap R K)) ⊆
      FurtherNotions.nonvanishing (MvPolynomial.X 0 : R) (MvPolynomial.X 1) :=
    FurtherNotions.range_subset_nonvanishing_iff.2
      ⟨(algebraMap R (FractionRing R) (MvPolynomial.X 0))⁻¹, 0, by
        rw [zero_mul, add_zero]
        exact inv_mul_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective R _)).2
          (MvPolynomial.X_ne_zero 0))⟩
  have hf : IsField (pointRing (piZero R) (FurtherNotions.puncturedPlane k).proj
      (FurtherNotions.openPoint hK)) :=
    (CommAlgCat.algEquivOfIso (FurtherNotions.openPointRing hK)).toMulEquiv.isField
      (Field.toIsField (FractionRing R))
  obtain ⟨-, n, P, hP, hc⟩ := FurtherNotions.isQuasiCompactScheme_puncturedPlane k
  obtain ⟨i, hi⟩ := hc _ hf
  obtain ⟨hZ, ⟨v, hv⟩, hinit⟩ := hP i
  obtain ⟨e⟩ := hinit.nonempty_edge ⟨_, (vertex_mem_fullSubcomplex_iff _).2 hi⟩
  let f := pointMap (piZero R) (FurtherNotions.puncturedPlane k).proj
    (e.map (InfinityCat.fullSubcomplex _ (P i)).ι)
  have := finite_of_freeFamilySheaf_mem_coherentObjects
    (⟨_, hZ, hv, hinit⟩ : IsAffineOpenPoint _ v)
    (@RingHom.domain_nontrivial _ _ _ _ f.hom.toRingHom hf.nontrivial) h
  exact not_finite (ULift.{u} ℕ)

end

end DerivedGeometry.CoherentSheavesSanity
