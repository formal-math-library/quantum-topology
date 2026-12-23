/-
Tests for generators and admissibility of a diagram with a Spin^c structure.
-/
import Canon.HeegaardFloer.Invariance
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram.Sanity
import Canon.HeegaardFloer.SpinAdmissible.Sanity
import Canon.Lemmas.FloerTheory.HatBoundary.LensGenerators
import Canon.Lemmas.FloerAnalysis.Diagram.AnalyticAdmissible
import Canon.Lemmas.HeegaardFloer.SphereSpinClass
import Canon.Lemmas.EulerStructure.SphereField
import Canon.Lemmas.HeegaardFloer.FlavourValues
import Canon.Lemmas.HeegaardFloer.GeneratorPairing
import Canon.Lemmas.HeegaardFloer.GenusZeroDiagram
import Canon.Lemmas.HeegaardFloer.PointModel
import Canon.Models.FurtherTheory.OrientationSystems.SphereCircleDiagram
import Canon.Models.FurtherTheory.SpinClass.SphereCircleBasepoints
import Canon.Models.FloerAnalysis.CliffordSpinClass
import Canon.Models.FloerAnalysis.SphereCircleFingerAdmissible
import Canon.Models.FloerAnalysis.SphereCircleFingerData
import Canon.Models.FloerAnalysis.SphereCircleFingerSpinClass
import Mathlib.Tactic
import Canon.Lemmas.Supplements.HeegaardFloer.ExchangedBodies
import Canon.FloerAnalysis.Naturality.Based
import Canon.Lemmas.FloerAnalysis.SpinClass.JoinedOfFrame
import Canon.Lemmas.StatementNotions.LensInvolution.ConjugateClass
import Canon.Lemmas.StatementNotions.LensInvolution.SlopedDisks
import Canon.Models.FurtherNotions.LensField.CompatibleField

/-!
# Tests for the generators and the admissibility of a `Spin^c` structure

* The flavours hat and `+` ask weak admissibility, `-` and `∞` strong admissibility.
* The standard diagram of genus one of the sphere is admissible for every flavour and structure.
* A diagram with positive areas in the regions that give every periodic domain area zero is
  admissible for hat and `+` and every structure, and every diagram with the admissibility of all
  periodic domains has such areas (Lemma 4.12 of Ozsváth and Szabó).
* The diagram of `S² × S¹` of two circles with two crossings is admissible for every flavour and
  the class of the frame with the basepoint outside the bigons, and for none with it in a bigon.
  For the class of the radial field it is admissible for hat and `+` and not for `-` and `∞`.
* On the diagram of genus zero of the sphere the one generator is a generator of the class of a
  constant field in the quaternion frame.
* On the diagram of genus one of the sphere the one generator is a generator of every structure.
* With the basepoint in a bigon the diagram of `S² × S¹` has a generator, and none is a generator
  of the class of the frame.
* On the diagram of `S² × S¹` all generators belong to one structure, whose first Chern class
  changes by two, with the sign, when the basepoint moves into a bigon.
* The first Chern class of a structure pairs with a periodic domain to its Euler measure plus twice
  its point measure at any generator of the structure (Ozsváth and Szabó, Proposition 7.5), and on
  some diagram of `S² × S¹` this is not zero.
* A periodic domain without negative multiplicity and with pairing zero makes a diagram fail for
  every flavour; where all pairings vanish the flavours agree, and then the diagram is admissible
  for every structure.
* The group of that structure on the diagram of genus zero is free of rank one over the
  polynomials in `U` for `-`: with the generators of one structure it is `HF⁻(S³, s)`.
* On a diagram of the lens space `L(2, 1)` with two generators each is the only one of its structure.
* Membership does not depend on the numbering of the points of a generator.
* A generator of a structure is a tuple of distinct points none of which is the basepoint, and a
  generator through the basepoint has no structure.
-/

namespace HeegaardFloer

namespace InvarianceSanity

open scoped Manifold ContDiff
open Set AnalyticDiagramSanity

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)
  (s : Manifold.VectorFieldClass (𝓡 3) M)

/-- Hat and `+` ask for weak admissibility. -/
theorem isAdmissibleFor_hat_plus :
    (D.IsAdmissibleFor .hat s ↔ IsWeaklyAdmissible o D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
      (D.inclusion D.basepoint) s) ∧
    (D.IsAdmissibleFor .plus s ↔ D.IsAdmissibleFor .hat s) := by
  simp [AnalyticDiagram.IsAdmissibleFor, Flavour.hat, Flavour.plus]

/-- `-` and `∞` ask for strong admissibility. -/
theorem isAdmissibleFor_minus_infinity :
    (D.IsAdmissibleFor .minus s ↔ IsStronglyAdmissible o D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
      (D.inclusion D.basepoint) s) ∧
    (D.IsAdmissibleFor .infinity s ↔ D.IsAdmissibleFor .minus s) := by
  simp [AnalyticDiagram.IsAdmissibleFor, Flavour.minus, Flavour.infinity]

/-- A diagram without a non-zero periodic domain is admissible in every sense. -/
theorem isAdmissibleFor_of_eq_zero
    (h : ∀ φ : M → ℤ, Manifold3.IsPeriodicDomain (D.lowerBody ∩ D.upperBody)
      (Manifold3.circleSet fun i => D.inclusion ∘ D.lower i)
      (Manifold3.circleSet fun i => D.inclusion ∘ D.upper i) {D.inclusion D.basepoint} φ →
      ∀ y ∈ (D.lowerBody ∩ D.upperBody) \
        (Manifold3.circleSet (fun i => D.inclusion ∘ D.lower i) ∪
          Manifold3.circleSet fun i => D.inclusion ∘ D.upper i), φ y = 0) (f : Flavour) :
    D.IsAdmissibleFor f s :=
  ⟨fun _ φ hφ ⟨y, hy, hne⟩ => absurd (h φ hφ y hy) hne,
    fun _ φ hφ ⟨y, hy, hne⟩ => absurd (h φ hφ y hy) hne⟩

/-- A non-zero periodic domain without negative multiplicity and with `⟨c₁(s), H(φ)⟩ = 0`, as the
annulus of the diagram of `S¹ × S²` for the torsion structure, makes the diagram fail for every
flavour. -/
theorem not_isAdmissibleFor_of_nonneg (f : Flavour) {φ : M → ℤ}
    (hφ : Manifold3.IsPeriodicDomain (D.lowerBody ∩ D.upperBody)
      (Manifold3.circleSet fun i => D.inclusion ∘ D.lower i)
      (Manifold3.circleSet fun i => D.inclusion ∘ D.upper i) {D.inclusion D.basepoint} φ)
    (hne : ∃ y ∈ (D.lowerBody ∩ D.upperBody) \
      (Manifold3.circleSet (fun i => D.inclusion ∘ D.lower i) ∪
        Manifold3.circleSet fun i => D.inclusion ∘ D.upper i), φ y ≠ 0)
    (hk : HasChernPairing o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) φ s 0)
    (hpos : ∀ y ∈ (D.lowerBody ∩ D.upperBody) \
      (Manifold3.circleSet (fun i => D.inclusion ∘ D.lower i) ∪
        Manifold3.circleSet fun i => D.inclusion ∘ D.upper i), 0 ≤ φ y) :
    ¬ D.IsAdmissibleFor f s := by
  intro h
  by_cases hf : (-1 : ℤ) ∈ f.levels
  · obtain ⟨y, hy, hy'⟩ :=
      (SpinAdmissibleSanity.isWeaklyAdmissible_of_isStronglyAdmissible (h.1 hf) φ hφ hne hk).2
    exact absurd (hpos y hy) (not_le.2 hy')
  · obtain ⟨y, hy, hy'⟩ := (h.2 hf φ hφ hne hk).2
    exact absurd (hpos y hy) (not_le.2 hy')

/-- Where every pairing of `s` vanishes, as for torsion `c₁(s)`, hat and `-` ask the same
(Ozsváth–Szabó, Remark 4.11). -/
theorem isAdmissibleFor_minus_iff_hat_of_torsion
    (ht : ∀ φ k, HasChernPairing o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) φ s k → k = 0) :
    D.IsAdmissibleFor .minus s ↔ D.IsAdmissibleFor .hat s := by
  rw [(isAdmissibleFor_hat_plus D s).1, (isAdmissibleFor_minus_infinity D s).1]
  refine ⟨SpinAdmissibleSanity.isWeaklyAdmissible_of_isStronglyAdmissible,
    fun h φ hφ hne n hk => ?_⟩
  obtain rfl : n = 0 := by have := ht _ _ hk; omega
  simpa using (h φ hφ hne (by simpa using hk)).1

/-- A diagram strongly admissible for a structure all whose pairings are zero is weakly admissible
for every structure (Ozsváth–Szabó, Remark 4.11). -/
theorem isAdmissibleFor_hat_of_minus_torsion
    (ht : ∀ φ, HasChernPairing o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) φ s 0)
    (h : D.IsAdmissibleFor .minus s) (s' : Manifold.VectorFieldClass (𝓡 3) M) :
    D.IsAdmissibleFor .hat s' := by
  rw [(isAdmissibleFor_minus_infinity D s).1] at h
  rw [(isAdmissibleFor_hat_plus D s').1]
  intro φ hφ hne _
  exact SpinAdmissibleSanity.isWeaklyAdmissible_of_isStronglyAdmissible h φ hφ hne (ht φ)

omit [CompactSpace M] in
/-- **Lemma 4.12 of Ozsváth and Szabó.**  Admissibility of all periodic domains is the existence
of positive areas at the marked points, which meet every region, for which every periodic domain
has total area zero. -/
theorem isAdmissible_iff_exists_area :
    D.IsAdmissible ↔ ∃ a : D.Surface → ℝ, (∀ m ∈ D.marked, 0 < a m) ∧ ∀ φ : M → ℤ,
      Manifold3.IsPeriodicDomain (D.lowerBody ∩ D.upperBody)
        (Manifold3.circleSet fun i => D.inclusion ∘ D.lower i)
        (Manifold3.circleSet fun i => D.inclusion ∘ D.upper i) {D.inclusion D.basepoint} φ →
      ∑ m ∈ (FloerAnalysis.AnalyticAdmissible.marked_finite_and_off D).1.toFinset,
        a m * (φ (D.inclusion m) : ℝ) = 0 :=
  FloerAnalysis.AnalyticAdmissible.isAdmissible_iff_exists_area D

/-- A diagram with such areas is admissible for hat and `+` and every structure: its periodic
domains have multiplicities of both signs, whatever their pairings. -/
theorem isAdmissibleFor_of_isAdmissible (h : D.IsAdmissible) :
    D.IsAdmissibleFor .hat s ∧ D.IsAdmissibleFor .plus s := by
  rw [(isAdmissibleFor_hat_plus D s).2, (isAdmissibleFor_hat_plus D s).1, and_self]
  exact FloerAnalysis.AnalyticAdmissible.isWeaklyAdmissible_of_isAdmissible h s

omit [CompactSpace M] in
/-- The points of a generator of a structure are distinct and none is the basepoint. -/
theorem exists_of_mem_spinGenerators {x : D.Generator} (h : x ∈ D.spinGenerators s) :
    ∃ p : Fin (D.genus + 1 - 1) → D.Surface, SymmetricProductSpace.mk p = x.1 ∧
      Function.Injective p ∧ ∀ k, p k ≠ D.basepoint := by
  obtain ⟨p, hp, w, -, B₀, B, γ₀, γ, -, -, hd, hd', ⟨-, h0, hB0⟩, hγ, -⟩ := h
  have hin : ∀ k, D.inclusion (p k) ∈ B k := fun k =>
    interior_subset ((hγ k).2.2 (subset_closure ⟨0, (hγ k).2.1⟩))
  refine ⟨p, hp, fun k l e => ?_, fun k e => ?_⟩
  · by_contra hkl
    exact Set.disjoint_left.1 (hd' hkl) (hin k) (e ▸ hin l)
  · exact Set.disjoint_left.1 (hd k) (interior_subset (hB0 (subset_closure ⟨0, h0⟩)))
      (e ▸ hin k)

omit [CompactSpace M] in
/-- The set does not depend on the numbering of the points: for any numbering `p` of a generator,
the generator belongs to the structure exactly when `p` has its class. -/
theorem mem_spinGenerators_iff {x : D.Generator} {p : Fin (D.genus + 1 - 1) → D.Surface}
    (hp : SymmetricProductSpace.mk p = x.1) :
    x ∈ D.spinGenerators s ↔ IsGeneratorSpinClass D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
      (D.inclusion D.basepoint) (D.inclusion ∘ p) s := by
  refine ⟨?_, fun h => ⟨p, hp, h⟩⟩
  rintro ⟨q, hq, w, hw, B₀, B, γ₀, γ, h₀, hB, hd, hd', hγ₀, hγ, v, hv, hvw, hs⟩
  obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff q p).1 (hq.trans hp.symm)
  refine ⟨w, hw, B₀, B ∘ σ, γ₀, γ ∘ σ, h₀, fun k => hB (σ k), fun k => hd (σ k),
    fun k l hkl => hd' (σ.injective.ne hkl), hγ₀, fun k => hγ (σ k), v, hv, fun z hz => hvw z ?_,
    hs⟩
  simp only [Function.comp_def, σ.surjective.iUnion_comp B] at hz ⊢
  exact hz

/-- **Proposition 7.5 of Ozsváth and Szabó.**  On every diagram the first Chern class of a structure
pairs with a periodic domain to its Euler measure plus twice its point measure at any generator of
the structure. The manifold is given with a positive frame. -/
theorem exists_hasChernPairing_of_mem_spinGenerators {e : Fin 3 → (q : M) → TangentSpace (𝓡 3) q}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ q, ((he.toBasisAt (mem_univ q)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun q) {x : D.Generator}
    (hx : x ∈ D.spinGenerators s) {P : D.Surface → ℤ}
    (hP : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
      (Manifold3.circleSet D.upper) {D.basepoint} P) :
    ∃ k : ℤ, HasChernPairing o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
        (fun i => D.inclusion ∘ D.upper i) (Function.extend D.inclusion P 0) s k ∧
      (k : ℚ) = FloerAnalysis.eulerMeasure (range ∘ D.lower) (range ∘ D.upper) P +
        2 * FloerAnalysis.pointMeasure (range ∘ D.lower) (range ∘ D.upper) P x.1 := by
  obtain ⟨p, hpx, hp⟩ := hx
  exact FurtherNotions.GeneratorPairing.exists_hasChernPairing he ho D hpx hp hP

/-- Example: the standard diagram of genus one of the sphere is admissible for every flavour and
structure. -/
theorem exists_isAdmissibleFor_sphere :
    ∃ D : AnalyticDiagram (Manifold.sphereOrientation 3), D.genus = 1 ∧
      ∀ f s, D.IsAdmissibleFor f s := by
  obtain ⟨ι, -, -, -, hι, -⟩ := exists_isComplexHeegaardDiagram_clifford
  exact ⟨cliffordDiagram hι, rfl, fun f s =>
    isAdmissibleFor_of_eq_zero _ s (periodicDomain_eq_zero_cliffordDiagram hι) f⟩

/-- Example: on the diagram of genus zero of the sphere there is one generator, and it is a
generator of the class of a constant field in the quaternion frame. -/
theorem spinGenerators_sphereDiagram :
    Nonempty (Unique SphereDiagram.analyticDiagram.Generator) ∧
      SphereDiagram.analyticDiagram.spinGenerators (Manifold.VectorFieldClass.mk _
        Manifold3.isRelativeVectorField_quatFrame_single) = Set.univ := by
  have he : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 1 ↔ x ∈ Manifold3.UnknotDiagram.lower) ∧
        ((x : EuclideanSpace ℝ (Fin 4)) 1 ≤ 0 ↔ x ∈ Manifold3.UnknotDiagram.upper) := fun x => by
    simp [Manifold3.UnknotDiagram.lower, Manifold3.UnknotDiagram.upper,
      EuclideanSpace.inner_single_right]
  have hsub := SphereDiagram.subsingleton_symmetricProduct (OnePoint ℂ)
  have hmem : ∀ y, y ∈ torus (Set.range ∘ SphereDiagram.analyticDiagram.lower) ∧
      y ∈ torus (Set.range ∘ SphereDiagram.analyticDiagram.upper) := fun y =>
    ⟨⟨fun k => k.elim0, fun k => k.elim0, hsub.elim _ _⟩,
      fun k => k.elim0, fun k => k.elim0, hsub.elim _ _⟩
  have hU : SpinClassSanity.upperHemisphere = Manifold3.UnknotDiagram.lower :=
    Set.ext fun x => (he x).1
  have hL : SpinClassSanity.lowerHemisphere = Manifold3.UnknotDiagram.upper :=
    Set.ext fun x => (he x).2
  have hb : SpinClassSanity.basepoint = SphereDiagram.embed ((0 : ℂ) : OnePoint ℂ) := by
    rw [SphereDiagram.embed_zero]
    refine Subtype.ext ?_
    rw [SphereDiagram.coe_wPt]
    ext i
    fin_cases i <;> simp [SpinClassSanity.basepoint, SpinClassSanity.pole]
  refine ⟨
    ⟨⟨⟨⟨SymmetricProductSpace.mk fun k => k.elim0, hmem _⟩⟩, fun x => Subtype.ext (hsub.elim _ _)⟩⟩,
    eq_univ_of_forall fun x => ⟨fun k => k.elim0, hsub.elim _ _, ?_⟩⟩
  have h := SpinClassSanity.sphere_isGeneratorSpinClass
    (fun i => SphereDiagram.analyticDiagram.inclusion ∘ SphereDiagram.analyticDiagram.lower i)
    (fun i => SphereDiagram.analyticDiagram.inclusion ∘ SphereDiagram.analyticDiagram.upper i)
    (SphereDiagram.analyticDiagram.inclusion ∘ fun k : Fin 0 => k.elim0)
    (c := fun _ => EuclideanSpace.single 0 (1 : ℝ)) continuous_const (fun _ => by simp)
    Manifold3.isRelativeVectorField_quatFrame_single
  rw [hU, hL, hb] at h
  exact h

/-- Example: on the standard diagram of genus one of the sphere there is one generator, and it is
a generator of every structure. -/
theorem spinGenerators_cliffordDiagram
    {ι : AngleTorus → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hι : IsCliffordEmbedding ι)
    (s : Manifold.VectorFieldClass (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    Nonempty (Unique (cliffordDiagram hι).Generator) ∧
      (cliffordDiagram hι).spinGenerators s = Set.univ := by
  obtain ⟨hU⟩ := nonempty_unique_generator hι
  refine ⟨⟨hU⟩, eq_univ_of_forall fun y => ?_⟩
  have hy : y.1 = SymmetricProductSpace.mk
      fun _ : Fin 1 => AngleTorus.mk (Circle.exp Real.pi) (Circle.exp Real.pi) := by
    have h : y.1 ∈ torus (Set.range ∘ TorusSphereMaps.lowerCircle) ∩
        torus (Set.range ∘ TorusSphereMaps.upperCircle) := y.2
    rw [TorusSphereMaps.range_lowerCircle, TorusSphereMaps.range_upperCircle,
      TorusModel.torus_inter_torus] at h
    exact h
  refine ⟨fun _ => AngleTorus.mk (Circle.exp Real.pi) (Circle.exp Real.pi), hy.symm, ?_⟩
  exact SpinClassSanity.isGeneratorSpinClass_torus
    (fun u => by
      show (ι (AngleTorus.mk u (Circle.exp Real.pi)) : EuclideanSpace ℝ (Fin 4)) = _
      rw [hι]; simp [Circle.coe_exp, neg_div])
    (fun u => by
      show (ι (AngleTorus.mk (Circle.exp Real.pi) u) : EuclideanSpace ℝ (Fin 4)) = _
      rw [hι]; simp [Circle.coe_exp, neg_div])
    (by
      show (ι (AngleTorus.mk 1 (Circle.exp (-(Real.pi / 2)))) : EuclideanSpace ℝ (Fin 4)) = _
      rw [hι]; simp [Circle.coe_exp, neg_div])
    (by
      show (ι (AngleTorus.mk (Circle.exp Real.pi) (Circle.exp Real.pi)) :
        EuclideanSpace ℝ (Fin 4)) = _
      rw [hι]; simp [Circle.coe_exp, neg_div])
    s

/-- Value: the group of the structure on the diagram of genus zero, formed on its generators
`spinGenerators s`, is for `-` free of rank one over the polynomials in `U`, as `HF⁻(S³, s)`. -/
theorem homology_spinGenerators_sphereDiagram (J : SphereDiagram.analyticDiagram.StructurePath) :
    Nonempty (SphereDiagram.analyticDiagram.homology J .minus
      (SphereDiagram.analyticDiagram.spinGenerators (Manifold.VectorFieldClass.mk _
        Manifold3.isRelativeVectorField_quatFrame_single)) ≃ₗ[Polynomial (ZMod 2)]
          Polynomial (ZMod 2)) := by
  rw [spinGenerators_sphereDiagram.2]
  obtain ⟨hU⟩ := spinGenerators_sphereDiagram.1
  let _ : Unique ↥(Set.univ : Set SphereDiagram.analyticDiagram.Generator) :=
    { default := ⟨hU.default, trivial⟩, uniq := fun x => Subtype.ext (hU.uniq x.1) }
  refine FlavourValues.exists_linearEquiv_minus
    (G := ↥(Set.univ : Set SphereDiagram.analyticDiagram.Generator)) fun x y n => ?_
  unfold levelCount
  split_ifs
  · rfl
  · have key : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
        (a b : Fin 0 → Set S) (u v : SymmetricProductSpace S 0)
        (φ : WhitneyClass (torus a) (torus b) u v),
        ¬ HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 :=
      fun S _ _ _ _ a b u v φ h => by
        have := SphereDiagram.subsingleton_symmetricProduct S
        exact one_ne_zero ((PointModel.hasClassMaslovIndex_iff _ a b φ 1).mp h)
    exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h =>
      key SphereDiagram.analyticDiagram.Surface _ _ _ _ φ h.1

section SphereCircle

open FloerAnalysis.SphereCircleFinger

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- Both are diagrams of `S² × S¹` on the two circles of the example. -/
theorem sphereCircle_data :
    ((fun i => (diagram inclusion_torusBasepoint_mem).inclusion ∘
        (diagram inclusion_torusBasepoint_mem).lower i) = lowerCircle ∧
      (fun i => (diagram inclusion_torusBasepoint_mem).inclusion ∘
        (diagram inclusion_torusBasepoint_mem).upper i) = upperCircle ∧
      (diagram inclusion_torusBasepoint_mem).inclusion
        (diagram inclusion_torusBasepoint_mem).basepoint = outerPoint) ∧
    ((fun i => (diagram inclusion_bigonBasepoint_mem).inclusion ∘
        (diagram inclusion_bigonBasepoint_mem).lower i) = lowerCircle ∧
      (fun i => (diagram inclusion_bigonBasepoint_mem).inclusion ∘
        (diagram inclusion_bigonBasepoint_mem).upper i) = upperCircle ∧
      (diagram inclusion_bigonBasepoint_mem).inclusion
        (diagram inclusion_bigonBasepoint_mem).basepoint = bigonPoint) :=
  ⟨⟨funext inclusion_comp_lowerCurve, funext inclusion_comp_upperCurve, inclusion_torusBasepoint⟩,
    funext inclusion_comp_lowerCurve, funext inclusion_comp_upperCurve, inclusion_bigonBasepoint⟩

/-- Example with a periodic domain that is not zero: for the class of the frame, whose first Chern
class is torsion, the diagram is admissible for every flavour. -/
theorem isAdmissibleFor_sphereCircle_frame (f : Flavour) :
    (diagram inclusion_torusBasepoint_mem).IsAdmissibleFor f SphereCircleModel.frameClass := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := sphereCircle_data
  unfold AnalyticDiagram.IsAdmissibleFor
  rw [h1, h2, h3]
  exact ⟨fun _ => isStronglyAdmissible_frame, fun _ => isWeaklyAdmissible_frame⟩

/-- Non-example: with the basepoint in a bigon it is admissible for no flavour and the class of
the frame. -/
theorem not_isAdmissibleFor_sphereCircle_bigon (f : Flavour) :
    ¬ (diagram inclusion_bigonBasepoint_mem).IsAdmissibleFor f SphereCircleModel.frameClass := by
  obtain ⟨-, h1, h2, h3⟩ := sphereCircle_data
  unfold AnalyticDiagram.IsAdmissibleFor
  rw [h1, h2, h3]
  rintro ⟨hs, hw⟩
  by_cases hf : (-1 : ℤ) ∈ f.levels
  · exact not_isWeaklyAdmissible_frame_bigonPoint fun φ hφ hne hk =>
      SpinAdmissibleSanity.isWeaklyAdmissible_of_isStronglyAdmissible (hs hf) φ hφ hne hk
  · exact not_isWeaklyAdmissible_frame_bigonPoint (hw hf)

/-- For the class of the radial field, whose first Chern class is not torsion, the diagram is
admissible for hat and `+` and not for `-` and `∞`. -/
theorem isAdmissibleFor_sphereCircle_radial :
    ((diagram inclusion_torusBasepoint_mem).IsAdmissibleFor .hat SphereCircleModel.radialClass ∧
      (diagram inclusion_torusBasepoint_mem).IsAdmissibleFor .plus SphereCircleModel.radialClass) ∧
    (¬ (diagram inclusion_torusBasepoint_mem).IsAdmissibleFor .minus SphereCircleModel.radialClass ∧
      ¬ (diagram inclusion_torusBasepoint_mem).IsAdmissibleFor .infinity
        SphereCircleModel.radialClass) := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := sphereCircle_data
  rw [(isAdmissibleFor_hat_plus _ _).2, (isAdmissibleFor_minus_infinity _ _).2, and_self, and_self,
    (isAdmissibleFor_hat_plus _ _).1, (isAdmissibleFor_minus_infinity _ _).1, h1, h2, h3]
  exact isWeaklyAdmissible_not_isStronglyAdmissible_radial

/-- With the basepoint in a bigon it is admissible for `-` and the class of the radial field, with
a periodic domain of pairing two. -/
theorem isAdmissibleFor_sphereCircle_radial_bigon :
    (diagram inclusion_bigonBasepoint_mem).IsAdmissibleFor .minus
      SphereCircleModel.radialClass := by
  obtain ⟨-, h1, h2, h3⟩ := sphereCircle_data
  rw [(isAdmissibleFor_minus_infinity _ _).1, h1, h2, h3]
  exact isStronglyAdmissible_radial_bigonPoint

/-- Weak admissibility does not give strong admissibility: some diagram of `S² × S¹` is admissible
for hat and not for `-`, for the class of the radial field. -/
theorem exists_isAdmissibleFor_hat_not_minus :
    ∃ D : AnalyticDiagram SphereCircleModel.orientation,
      D.IsAdmissibleFor .hat SphereCircleModel.radialClass ∧
        ¬ D.IsAdmissibleFor .minus SphereCircleModel.radialClass :=
  ⟨_, isAdmissibleFor_sphereCircle_radial.1.1, isAdmissibleFor_sphereCircle_radial.2.1⟩

/-- With the basepoint in a bigon the diagram has a generator, and none is a generator of the
class of the frame. -/
theorem spinGenerators_sphereCircle_bigon :
    Nonempty (diagram inclusion_bigonBasepoint_mem).Generator ∧
      (diagram inclusion_bigonBasepoint_mem).spinGenerators SphereCircleModel.frameClass = ∅ := by
  have hinj : Function.Injective FloerAnalysis.SphereCircleFinger.inclusion := fun p q h =>
    congrArg Prod.fst (collar_injective (a₁ := (p, 0)) (a₂ := (q, 0))
      (((collar_zero p).trans h).trans (collar_zero q).symm))
  constructor
  · refine ⟨⟨SymmetricProductSpace.mk fun _ : Fin 1 => lowerCurve 0 1,
      ⟨_, fun (k : Fin 1) => ⟨1,
        congrFun (congrArg lowerCurve (Subsingleton.elim k 0)) 1⟩, rfl⟩,
      ⟨_, fun (k : Fin 1) => ⟨1,
        (congrFun (congrArg upperCurve (Subsingleton.elim k 0)) 1).trans
        (hinj ?_)⟩, rfl⟩⟩⟩
    refine (congrFun (inclusion_comp_upperCurve 0) 1).trans
      (Eq.trans ?_ (congrFun (inclusion_comp_lowerCurve 0) 1).symm)
    show Manifold3.SphereCircle.equator (Circle.exp ((1 : Circle) : ℂ).im) 1 = _
    simp
  · refine eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨p, hp, hgen⟩ := hy
    obtain ⟨-, h1, h2, h3⟩ := sphereCircle_data
    rw [h1, h2, h3] at hgen
    obtain ⟨⟨q, hq, hqy⟩, ⟨q', hq', hqy'⟩⟩ := y.2
    obtain ⟨π₁, e⟩ := (SymmetricProductSpace.mk_eq_mk_iff p q).1 (hp.trans hqy.symm)
    obtain ⟨π₂, e'⟩ := (SymmetricProductSpace.mk_eq_mk_iff p q').1 (hp.trans hqy'.symm)
    refine not_isGeneratorSpinClass_frame
      (x := FloerAnalysis.SphereCircleFinger.inclusion ∘ p) ?_ ?_ hgen
    · obtain ⟨u, hu⟩ := hq (0 : Fin 1)
      refine ⟨u, (congrFun (inclusion_comp_lowerCurve 0) u).symm.trans
        (congrArg FloerAnalysis.SphereCircleFinger.inclusion ?_)⟩
      exact hu.trans ((congrFun e _).trans (congrArg p (Subsingleton.elim (α := Fin 1) _ _)))
    · obtain ⟨u, hu⟩ := hq' (0 : Fin 1)
      refine ⟨u, (congrFun (inclusion_comp_upperCurve 0) u).symm.trans
        (congrArg FloerAnalysis.SphereCircleFinger.inclusion ?_)⟩
      exact hu.trans ((congrFun e' _).trans (congrArg p (Subsingleton.elim (α := Fin 1) _ _)))

/-- Not every generator belongs to every structure: some diagram of `S² × S¹` has a generator,
and none of the class of the frame. -/
theorem exists_spinGenerators_frame_eq_empty :
    ∃ D : AnalyticDiagram SphereCircleModel.orientation,
      Nonempty D.Generator ∧ D.spinGenerators SphereCircleModel.frameClass = ∅ :=
  ⟨_, spinGenerators_sphereCircle_bigon⟩

/-- Value, with the sign. On the diagram of `S² × S¹` every point of `T_α ∩ T_β` is a generator of
one structure. When the basepoint moves from outside the bigons into the bigon where their
difference is `-1`, the pairing of the first Chern class of this structure with that difference
rises by two. With the handlebodies and the families of circles exchanged it would fall. -/
theorem exists_pairings_spinGenerators_sphereCircle :
    ∃ s t, (diagram inclusion_bigonBasepoint_mem).spinGenerators s = univ ∧
      (diagram inclusion_torusBasepoint_mem).spinGenerators t = univ ∧
      ∃ l, HasChernPairing SphereCircleModel.orientation Manifold3.SphereCircle.lower
          Manifold3.SphereCircle.upper lowerCircle upperCircle bigons s (l + 2) ∧
        HasChernPairing SphereCircleModel.orientation Manifold3.SphereCircle.lower
          Manifold3.SphereCircle.upper lowerCircle upperCircle bigons t l := by
  obtain ⟨s, hs⟩ := FurtherTheory.OrientationSystems.SphereCircle.exists_spinGenerators_eq_univ
    inclusion_bigonBasepoint_mem
  obtain ⟨t, ht⟩ := FurtherTheory.OrientationSystems.SphereCircle.exists_spinGenerators_eq_univ
    inclusion_torusBasepoint_mem
  refine ⟨s, t, hs, ht, ?_⟩
  obtain ⟨⟨y⟩, -⟩ := FurtherTheory.OrientationSystems.SphereCircle.nonempty_generator_and_diskClass
    inclusion_bigonBasepoint_mem
  obtain ⟨⟨e1, e2, e3⟩, e4, e5, e6⟩ := sphereCircle_data
  obtain ⟨p, hp, hgen⟩ := hs.ge (mem_univ y)
  have hgen' := (mem_spinGenerators_iff (diagram inclusion_torusBasepoint_mem) t
    (x := y) hp).1 (ht.ge (mem_univ _))
  rw [e4, e5, e6] at hgen
  rw [e1, e2, e3] at hgen'
  obtain ⟨⟨q, hq, hqy⟩, ⟨q', hq', hqy'⟩⟩ := y.2
  obtain ⟨π₁, e⟩ := (SymmetricProductSpace.mk_eq_mk_iff p q).1 (hp.trans hqy.symm)
  obtain ⟨π₂, e'⟩ := (SymmetricProductSpace.mk_eq_mk_iff p q').1 (hp.trans hqy'.symm)
  obtain ⟨k, l, hk, hl, rfl⟩ := FurtherTheory.SpinClassSign.exists_pairings
    (x := FloerAnalysis.SphereCircleFinger.inclusion ∘ p) (by
      obtain ⟨u, hu⟩ := hq (0 : Fin 1)
      refine ⟨u, (congrFun (inclusion_comp_lowerCurve 0) u).symm.trans
        (congrArg FloerAnalysis.SphereCircleFinger.inclusion ?_)⟩
      exact hu.trans ((congrFun e _).trans (congrArg p (Subsingleton.elim (α := Fin 1) _ _))))
    (by
      obtain ⟨u, hu⟩ := hq' (0 : Fin 1)
      refine ⟨u, (congrFun (inclusion_comp_upperCurve 0) u).symm.trans
        (congrArg FloerAnalysis.SphereCircleFinger.inclusion ?_)⟩
      exact hu.trans ((congrFun e' _).trans (congrArg p (Subsingleton.elim (α := Fin 1) _ _))))
    hgen hgen'
  exact ⟨l, hk, hl⟩

/-- Value, with the sign: on some diagram of `S² × S¹` the first Chern class of the structure of a
generator pairs with a periodic domain to its Euler measure plus twice its point measure at the
generator, and this is not zero. With the handlebodies and the families of circles exchanged it
would be the opposite number. -/
theorem exists_pairing_spinGenerators_ne_zero :
    ∃ (D : AnalyticDiagram SphereCircleModel.orientation) (s : _) (x : D.Generator)
      (P : D.Surface → ℤ) (k : ℤ), x ∈ D.spinGenerators s ∧
      Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower) (Manifold3.circleSet D.upper)
        {D.basepoint} P ∧
      HasChernPairing SphereCircleModel.orientation D.lowerBody D.upperBody
        (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
        (Function.extend D.inclusion P 0) s k ∧
      (k : ℚ) = FloerAnalysis.eulerMeasure (range ∘ D.lower) (range ∘ D.upper) P +
        2 * FloerAnalysis.pointMeasure (range ∘ D.lower) (range ∘ D.upper) P x.1 ∧ k ≠ 0 := by
  obtain ⟨z, hz, s, l, hs, h0, hl⟩ : ∃ (z : AngleTorus)
      (hz : FloerAnalysis.SphereCircleFinger.inclusion z ∈ offCircles) (s : _) (l : ℤ),
      (diagram hz).spinGenerators s = univ ∧ l ≠ 0 ∧
        HasChernPairing SphereCircleModel.orientation Manifold3.SphereCircle.lower
          Manifold3.SphereCircle.upper lowerCircle upperCircle bigons s l := by
    obtain ⟨s, t, hs, ht, l, hk, hl⟩ := exists_pairings_spinGenerators_sphereCircle
    by_cases h : l = 0
    · exact ⟨_, inclusion_bigonBasepoint_mem, s, _, hs, by omega, hk⟩
    · exact ⟨_, inclusion_torusBasepoint_mem, t, l, ht, h, hl⟩
  obtain ⟨⟨x⟩, -⟩ :=
    FurtherTheory.OrientationSystems.SphereCircle.nonempty_generator_and_diskClass hz
  have hx := hs.ge (mem_univ x)
  have hP := FurtherTheory.OrientationSystems.SphereCircle.isPeriodic_mul hz 1
  obtain ⟨k, hk, hke⟩ := exists_hasChernPairing_of_mem_spinGenerators _ s
    SphereCircleModel.isLocalFrameOn_frame (fun _ => rfl) hx hP
  refine ⟨_, s, x, _, k, hx, hP, hk, hke, fun e => h0 ?_⟩
  have hι := (diagram hz).isDiagram.complexStructure
  obtain ⟨e1, e2⟩ := FurtherTheory.OrientationSystems.SphereCircle.inclusion_comp_curves hz
  rw [e1, e2, e] at hk
  refine hasChernPairing_unique bigons_outerPoint.1 hl
    (FurtherTheory.SpinClassSign.hasChernPairing_add_int
      (bigons (FloerAnalysis.SphereCircleFinger.inclusion z)) (fun y hy => ?_) hk)
  obtain ⟨q, rfl⟩ := hι.range_eq.ge hy.1
  rw [hι.isEmbedding.injective.extend_apply, one_mul]
  exact (sub_add_cancel _ _).symm

end SphereCircle

section LensSpace

open FloerAnalysis FloerAnalysis.LensDiagram Manifold3 StatementNotions.LensInvolution

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

/-- Example: on some diagram of the lens space `L(2, 1)` there are two generators, and each is the
only one of its structure. -/
theorem exists_spinGenerators_eq_singleton :
    ∃ (X : BasedThreeManifold) (D : AnalyticDiagram X.orientation),
      Nontrivial D.Generator ∧ ∀ x, ∃ s, D.spinGenerators s = {x} := by
  obtain ⟨cs, hM, hloc⟩ := LensSpace.exists_chartedSpace_isManifold_smooth 2 two_pos 1
    isCoprime_one_right
  have h : IsLensSpaceProjection (𝓡 3) 2 1 (LensSpace.mk 2 1) :=
    ⟨hloc, Quotient.mk_surjective, fun _ _ => Iff.rfl⟩
  obtain ⟨o, ho⟩ := h.exists_orientation
  have := h.compactSpace
  have := h.connectedSpace
  have := h.t2Space two_pos
  obtain ⟨e, he⟩ := exists_isLocalFrameOn h
  have hcard := FloerTheory.HatBoundary.natCard_generator_lensDiagram h two_pos ho
  have : Finite (lensDiagram h two_pos ho).Generator :=
    Nat.finite_of_card_ne_zero (hcard.trans_ne two_ne_zero)
  have hα : range (FramedUnknot.curveA 0) ⊆ slopedCircle 0 1 1 := by
    rintro _ ⟨u, rfl⟩
    exact (one_mul _).trans (zpow_one _)
  have hβ : range (FramedUnknot.curveC (-2) 0) ⊆ slopedCircle 2 1 (Circle.exp (Real.pi / 2)) := by
    rintro _ ⟨u, rfl⟩
    show u ^ (2 : ℤ) * (Circle.exp (Real.pi / 2) * u ^ (-2 : ℤ)) ^ (1 : ℤ) = _
    rw [zpow_one, mul_left_comm, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
  refine ⟨{ carrier := LensSpace 2 1, orientation := o,
            basepoint := inclusion (lensMap (LensSpace.mk 2 1) 2 1) FramedUnknot.point },
    lensDiagram h two_pos ho, Finite.one_lt_card_iff_nontrivial.1 (one_lt_two.trans_eq hcard.symm),
    fun x => ?_⟩
  obtain ⟨s, hs⟩ := FurtherNotions.LensField.exists_mem_spinGenerators_lensDiagram h two_pos ho x
  refine ⟨s, eq_singleton_iff_unique_mem.2 ⟨hs, fun y hy => ?_⟩⟩
  obtain ⟨φ⟩ := SpinClass.joined_of_isLocalFrameOn he _ hy hs
  obtain ⟨u, rfl⟩ := Quot.exists_rep φ
  exact Subtype.ext (eq_of_isWhitneyDisk_symmetric (by norm_num) hα hβ u.2)

end LensSpace

end InvarianceSanity

end HeegaardFloer
