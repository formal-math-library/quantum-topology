import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DG.PrescribedSupport
import Canon.DerivedGeometry.SupportedCoherent
import Canon.Lemmas.DerivedGeometry.DGExamples.GroundValue
import Canon.Lemmas.DerivedGeometry.GroundModules
import Canon.Lemmas.DerivedGeometry.ReducedPoints.StageSemifree
import Canon.Lemmas.DerivedGeometry.SingularSupport.HomogeneousLocus
import Canon.Lemmas.DerivedGeometry.SingularSupport.ParameterClass
import Canon.Lemmas.DerivedGeometry.SingularSupport.SingularityMap
import Canon.Lemmas.DerivedGeometry.SupportConditions.ParameterValue

/-!
# Natural support conditions

Two kinds of subsets of the singularities are compatible with all maps of algebras: the points
whose contraction to the ground ring lies in a given set, and, for a derivation of the ground
ring, the points at which its class of degree two takes a given value.  Over `ℚ[t]` the algebra
`ℚ[t, ε]` with `dε = t` has a point at which the class of `d/dt` is `-1`.

## Main definitions

* `DerivedGeometry.Prestack.contractionSupport Y Z`.
* `DerivedGeometry.Prestack.parameterSupport Y D c`.
* `DerivedGeometry.DG.originAlgebra`: the algebra `ℚ[t, ε]`.
-/

universe u

open CategoryTheory Simplicial Opposite CommDGAlgCat DerivedGeometry.DGModule

namespace DerivedGeometry

namespace DG

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{u} k}

/-- The map of the ground ring to the singularity ring. -/
noncomputable def baseMap (A : CommDGAlgCat.{u} k) [Fact (IsSemifree A)] :
    k →+* SingularityRing A :=
  (algebraMap (zeroHomology A) (SingularityRing A)).comp (algebraMap k (zeroHomology A))

variable [Fact (IsSemifree B)]

/-- The scalars of the two rings have the same pullback along every map. -/
theorem singularCodifferential_baseMap [Fact (IsSemifree A)] (φ : A ⟶ B) (c : k) :
    singularCodifferential φ (baseMap B c) = singularityProjection φ (baseMap A c) :=
  ((singularCodifferential φ).commutes _).trans (Eq.trans (congrArg (algebraMap _ _)
    ((zeroHomologyMap φ).commutes c).symm) (singularityProjection_algebraMap φ _).symm)

theorem contraction_eq_of_liesOver [Fact (IsSemifree A)] {φ : A ⟶ B}
    {q : PrimeSpectrum (SingularityRing B)} {p : PrimeSpectrum (SingularityRing A)}
    (h : LiesOver φ q p) :
    PrimeSpectrum.comap (baseMap A) p = PrimeSpectrum.comap (baseMap B) q :=
  PrimeSpectrum.ext (Ideal.ext fun c =>
    mem_iff_of_liesOver h (singularCodifferential_baseMap φ c))

/-- Related classes take a value of the ground ring at corresponding points together. -/
theorem ι_sub_mem_iff_of_liesOver [Fact (IsSemifree A)] {φ : A ⟶ B}
    {q : PrimeSpectrum (SingularityRing B)} {p : PrimeSpectrum (SingularityRing A)}
    (h : LiesOver φ q p) {ξ : DegreeTwoClass A} {ξ' : DegreeTwoClass B} (hξ : IsRelatedClass φ ξ ξ')
    (c : k) :
    SymmetricAlgebra.ι _ _ ξ - baseMap A c ∈ p.asIdeal ↔
      SymmetricAlgebra.ι _ _ ξ' - baseMap B c ∈ q.asIdeal :=
  mem_iff_of_liesOver h (by rw [map_sub, map_sub, hξ, singularCodifferential_baseMap])

variable [Algebra ℚ k]

/-- The class of a derivation of the ground ring on a semifree algebra, in some generators. -/
noncomputable def baseClass (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (D : Derivation ℤ k k) : DegreeTwoClass R.1 :=
  (FreeGenerators.nonempty_of_isSemifree R.2).some.parameterClass D

/-- These classes are related along every map. -/
theorem isRelatedClass_baseClass {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (D : Derivation ℤ k k) (φ : R.1 ⟶ S.1) :
    IsRelatedClass φ (baseClass R D) (baseClass S D) :=
  FreeGenerators.isRelatedClass_parameterClass _ _ D φ

/-- At an element `e` of degree one with `de = c` the class of a derivation `D` takes the value
`- D c`, linearly in the class. -/
theorem exists_linearMap_parameterClass [Fact (IsSemifree A)] (G : FreeGenerators A)
    (D : Derivation ℤ k k) {e : A.obj.carrier} (he : e ∈ A.obj.deg 1) {c : k}
    (hde : A.obj.d e = algebraMap k A.obj.carrier c) :
    ∃ l : DegreeTwoClass A →ₗ[zeroHomology A] zeroHomology A,
      l (G.parameterClass D) = - algebraMap k (zeroHomology A) (D c) :=
  ⟨parameterValue ⟨G.Index, G.order, G.gen, G.degree, G.gen_mem,
      fun i hi => mul_self_eq_zero_of_odd hi (G.gen_mem i), G.basis, G.basis_eq⟩ he hde,
    parameterValue_parameterClass _ he hde G D⟩

/-- The algebra `ℚ[t, ε]` over `ℚ[t]` with `|ε| = 1` and `dε = t`: the origin of the line. -/
noncomputable def originAlgebra :
    {R : CommDGAlgCat.{0} (Polynomial ℚ) // IsSemifree R} :=
  ⟨CommDGAlgCat.adjoinOdd
      (algebraMap (Polynomial ℚ) (zeroCycles (groundAlgebra (Polynomial ℚ))) Polynomial.X),
    IsSemifree.adjoinOdd (isSemifree_groundAlgebra _) _⟩

/-- The derivation `d/dt` of `ℚ[t]`. -/
noncomputable def parameterDerivative : Derivation ℤ (Polynomial ℚ) (Polynomial ℚ) :=
  (Polynomial.derivative' (R := ℚ)).restrictScalars ℤ

theorem nontrivial_zeroHomology_originAlgebra :
    Nontrivial (zeroHomology originAlgebra.1) := by
  refine Ideal.Quotient.nontrivial_iff.2 fun ht => ?_
  obtain ⟨(y : CommDGAlgCat.OddExtension (groundAlgebra (Polynomial ℚ))), -, hy⟩ :=
    (ht ▸ Submodule.mem_top : (1 : zeroCycles originAlgebra.1) ∈ zeroBoundaries originAlgebra.1)
  let s : Polynomial ℚ := CommDGAlgCat.degreeSign (groundAlgebra (Polynomial ℚ)) y.snd
  have h : (0 : Polynomial ℚ) + s * Polynomial.X = 1 := congrArg CommDGAlgCat.OddExtension.fst hy
  simpa using congrArg (Polynomial.eval 0) h

/-- On `ℚ[t, ε]` the class of `d/dt` takes the value `-1` at a point, off the zero section. -/
theorem exists_mem_ι_sub_originAlgebra :
    ∃ q : PrimeSpectrum (SingularityRing originAlgebra.1),
      SymmetricAlgebra.ι _ _ (baseClass originAlgebra parameterDerivative) -
          baseMap originAlgebra.1 (-1) ∈ q.asIdeal ∧
        q ∉ zeroSectionLocus originAlgebra.1 := by
  have := nontrivial_zeroHomology_originAlgebra
  obtain ⟨l, hl⟩ := exists_linearMap_parameterClass
    (FreeGenerators.nonempty_of_isSemifree originAlgebra.2).some parameterDerivative
    (CommDGAlgCat.oddGenerator_mem _) (c := Polynomial.X) ((CommDGAlgCat.d_oddGenerator _).trans
      ((CommDGAlgCat.toAdjoinOdd _).hom.toAlgHom.commutes Polynomial.X))
  have hl' : l (baseClass originAlgebra parameterDerivative) = -1 := by
    exact hl.trans ((congrArg (fun x => -algebraMap (Polynomial ℚ) (zeroHomology originAlgebra.1) x)
      Polynomial.derivative_X).trans (congrArg Neg.neg (map_one _)))
  obtain ⟨P⟩ := (inferInstance : Nonempty (PrimeSpectrum (zeroHomology originAlgebra.1)))
  refine ⟨PrimeSpectrum.comap (SymmetricAlgebra.lift l).toRingHom P, ?_, fun h => ?_⟩
  · change SymmetricAlgebra.lift l _ ∈ P.asIdeal
    rw [map_sub, SymmetricAlgebra.lift_ι_apply, hl', baseMap, RingHom.comp_apply, AlgHom.commutes,
      map_neg, map_one]
    simp
  · have h' : SymmetricAlgebra.lift l (SymmetricAlgebra.ι _ _
        (baseClass originAlgebra parameterDerivative)) ∈ P.asIdeal := h ⟨_, rfl⟩
    rw [SymmetricAlgebra.lift_ι_apply, hl', neg_mem_iff] at h'
    exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h')

omit [Algebra ℚ k] in
/-- Over a conic closed set lie the points of the zero section below its points. -/
theorem zeroSection_mem_of_isConicClosed {A : CommDGAlgCat.{u} k} [Fact (IsSemifree A)]
    {N : Set (PrimeSpectrum (SingularityRing A))} (h : IsConicClosed N)
    {q : PrimeSpectrum (SingularityRing A)} (hq : q ∈ N) :
    PrimeSpectrum.comap ((algebraMap _ (SingularityRing A)).comp
      (SymmetricAlgebra.algebraMapInv : SingularityRing A →ₐ[_] zeroHomology A).toRingHom) q ∈
        N := by
  rw [← h.1.closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
    PrimeSpectrum.mem_zeroLocus]
  intro f hf
  have hle : Ideal.span {f | f ∈ PrimeSpectrum.vanishingIdeal N ∧ ∃ p, f ∈ degreePart A p} ≤
      (PrimeSpectrum.comap ((algebraMap _ (SingularityRing A)).comp
        (SymmetricAlgebra.algebraMapInv :
          SingularityRing A →ₐ[_] zeroHomology A).toRingHom) q).asIdeal := by
    refine Ideal.span_le.2 ?_
    rintro g ⟨hg, p, hp⟩
    show algebraMap _ (SingularityRing A) (SymmetricAlgebra.algebraMapInv g) ∈ q.asIdeal
    cases p with
    | zero =>
      rw [degreePart, pow_zero, Submodule.mem_one] at hp
      obtain ⟨r, rfl⟩ := hp
      rw [AlgHom.commutes]
      exact (PrimeSpectrum.mem_vanishingIdeal _ _).1 hg q hq
    | succ p =>
      have h0 : SymmetricAlgebra.algebraMapInv g = (0 : zeroHomology A) := by
        clear hg
        rw [degreePart, pow_succ] at hp
        induction hp using Submodule.mul_induction_on' with
        | mem_mul_mem a _ b hb =>
          obtain ⟨ξ, rfl⟩ := hb
          rw [map_mul, SymmetricAlgebra.algebraMapInv_ι, mul_zero]
        | add x _ y _ hx hy => rw [map_add, hx, hy, add_zero]
      rw [h0, map_zero]
      exact zero_mem _
  exact hle (h.2 hf)

/-- The points whose contraction to the ground ring lies in `Z`. -/
noncomputable def contractionLocus (A : CommDGAlgCat.{u} k) [Fact (IsSemifree A)]
    (Z : Set (PrimeSpectrum k)) :
    Set (PrimeSpectrum (SingularityRing A)) :=
  PrimeSpectrum.comap (baseMap A) ⁻¹' Z

/-- The points at which the class of `D` has the value `c`. -/
noncomputable def classLocus (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (D : Derivation ℤ k k)
    (c : k) : Set (PrimeSpectrum (SingularityRing R.1)) :=
  PrimeSpectrum.zeroLocus {SymmetricAlgebra.ι _ _ (baseClass R D) - baseMap _ c}

omit [Algebra ℚ k] in
theorem mem_contractionLocus_iff_of_liesOver [Fact (IsSemifree A)] {φ : A ⟶ B}
    (Z : Set (PrimeSpectrum k)) {q : PrimeSpectrum (SingularityRing B)}
    {p : PrimeSpectrum (SingularityRing A)} (h : LiesOver φ q p) :
    q ∈ contractionLocus B Z ↔ p ∈ contractionLocus A Z := by
    show _ ∈ Z ↔ _ ∈ Z
    rw [contraction_eq_of_liesOver h]

theorem mem_classLocus_iff_of_liesOver {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {φ : R.1 ⟶ S.1} (D : Derivation ℤ k k) (c : k) {q : PrimeSpectrum (SingularityRing S.1)}
    {p : PrimeSpectrum (SingularityRing R.1)} (h : LiesOver φ q p) :
    q ∈ classLocus S D c ↔ p ∈ classLocus R D c := by
    simp only [classLocus, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, SetLike.mem_coe]
    exact (ι_sub_mem_iff_of_liesOver h (isRelatedClass_baseClass D φ) c).symm

omit [Algebra ℚ k] in
theorem isConicClosed_contractionLocus [Fact (IsSemifree A)] {Z : Set (PrimeSpectrum k)}
    (hZ : IsClosed Z) :
    IsConicClosed (contractionLocus A Z) := by
  obtain ⟨S, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus _).1 hZ
  rw [contractionLocus, PrimeSpectrum.preimage_comap_zeroLocus]
  refine isConicClosed_zeroLocus _ ?_
  rintro _ ⟨c, -, rfl⟩
  refine ⟨0, ?_⟩
  rw [degreePart, pow_zero, Submodule.one_eq_range]
  exact LinearMap.mem_range_self _ _

omit [Algebra ℚ k] in
/-- The ideal of the points over any set is generated by homogeneous functions. -/
theorem vanishingIdeal_contractionLocus_le (A : CommDGAlgCat.{u} k) [Fact (IsSemifree A)]
    (Z : Set (PrimeSpectrum k)) :
    PrimeSpectrum.vanishingIdeal (contractionLocus A Z) ≤
      Ideal.span {f | f ∈ PrimeSpectrum.vanishingIdeal (contractionLocus A Z) ∧
        ∃ p, f ∈ degreePart A p} := by
  refine vanishingIdeal_le_span_degreePart A fun q hq => ?_
  have h : PrimeSpectrum.comap (baseMap A) (genericScaling A q) =
      PrimeSpectrum.comap (baseMap A) q := by
    refine PrimeSpectrum.ext (Ideal.ext fun c => ?_)
    show baseMap A c ∈ (genericScaling A q).asIdeal ↔ baseMap A c ∈ q.asIdeal
    rw [mem_genericScaling_iff, baseMap, RingHom.comp_apply, AlgHom.commutes,
      Polynomial.algebraMap_apply]
    refine ⟨fun h => by simpa using h 0, fun h n => ?_⟩
    rw [Polynomial.coeff_C]
    split_ifs
    exacts [h, zero_mem _]
  show _ ∈ Z
  rw [h]
  exact hq

theorem isConicClosed_classLocus_zero (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (D : Derivation ℤ k k) : IsConicClosed (classLocus R D 0) := by
  rw [classLocus, map_zero, sub_zero]
  refine isConicClosed_zeroLocus _ fun f hf => ⟨1, ?_⟩
  rw [Set.mem_singleton_iff.1 hf, degreePart, pow_one]
  exact LinearMap.mem_range_self _ _

omit [Algebra ℚ k] in
theorem isConicClosed_univ_locus [Fact (IsSemifree A)] :
    IsConicClosed (Set.univ : Set (PrimeSpectrum (SingularityRing A))) := by
  rw [← PrimeSpectrum.zeroLocus_empty]
  exact isConicClosed_zeroLocus _ fun _ hf => hf.elim

omit [Algebra ℚ k] in
theorem isConicClosed_empty_locus [Fact (IsSemifree A)] :
    IsConicClosed (∅ : Set (PrimeSpectrum (SingularityRing A))) := by
  rw [← PrimeSpectrum.zeroLocus_singleton_one]
  refine isConicClosed_zeroLocus _ fun f hf => ⟨0, ?_⟩
  rw [Set.mem_singleton_iff.1 hf, degreePart, pow_zero]
  exact Submodule.one_le.1 le_rfl

/-- On `ℚ[t, ε]` the zeros of the class of `d/dt` are neither empty nor everything. -/
theorem classLocus_zero_originAlgebra :
    (classLocus originAlgebra parameterDerivative 0).Nonempty ∧
      classLocus originAlgebra parameterDerivative 0 ≠ Set.univ := by
  obtain ⟨q, hq, -⟩ := exists_mem_ι_sub_originAlgebra
  refine ⟨⟨_, (PrimeSpectrum.mem_zeroLocus
    (PrimeSpectrum.comap ((algebraMap (zeroHomology originAlgebra.1) (SingularityRing _)).comp
      (SymmetricAlgebra.algebraMapInv :
        SingularityRing originAlgebra.1 →ₐ[_] zeroHomology _).toRingHom) q) _).2
      (Set.singleton_subset_iff.2 ?_)⟩, fun h => ?_⟩
  · rw [SetLike.mem_coe, map_zero, sub_zero, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
    simp [SymmetricAlgebra.algebraMapInv_ι]
  · have h0 : q ∈ classLocus originAlgebra parameterDerivative 0 := h ▸ Set.mem_univ q
    have := sub_mem hq (Set.singleton_subset_iff.1 ((PrimeSpectrum.mem_zeroLocus _ _).1 h0))
    refine q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    simpa using this

/-- On `ℚ[t, ε]` the points where the class of `d/dt` is `-1` are closed and not conic. -/
theorem not_isConicClosed_classLocus_originAlgebra :
    IsClosed (classLocus originAlgebra parameterDerivative (-1)) ∧
      ¬ IsConicClosed (classLocus originAlgebra parameterDerivative (-1)) := by
  refine ⟨PrimeSpectrum.isClosed_zeroLocus _, fun h => ?_⟩
  obtain ⟨q, hq, -⟩ := exists_mem_ι_sub_originAlgebra
  have h1 := Set.singleton_subset_iff.1 ((PrimeSpectrum.mem_zeroLocus _ _).1
    (zeroSection_mem_of_isConicClosed h
      ((PrimeSpectrum.mem_zeroLocus _ _).2 (Set.singleton_subset_iff.2 hq))))
  refine q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  simpa [baseMap, SymmetricAlgebra.algebraMapInv_ι] using h1

/-- Over the ground algebra of `ℚ[t]` the points over the generic point are not closed. -/
theorem not_isClosed_contractionLocus_genericPoint :
    ¬ IsClosed (contractionLocus (groundAlgebra (Polynomial ℚ))
      {⟨⊥, Ideal.isPrime_bot⟩}) := by
  intro hc
  let R := groundAlgebra (Polynomial ℚ)
  let σ : SingularityRing R →+* Polynomial ℚ :=
    (DGExamples.groundValue (Polynomial ℚ)).comp
      (SymmetricAlgebra.algebraMapInv : SingularityRing R →ₐ[_] zeroHomology R).toRingHom
  have hσ : σ.comp (baseMap R) = RingHom.id _ := RingHom.ext fun c => by
    show DGExamples.groundValue _ (SymmetricAlgebra.algebraMapInv
      (algebraMap (zeroHomology R) (SingularityRing R) _)) = c
    rw [AlgHom.commutes]
    rfl
  have h2 := hc.preimage (PrimeSpectrum.continuous_comap σ)
  rw [contractionLocus, ← Set.preimage_comp, ← PrimeSpectrum.comap_comp, hσ,
    PrimeSpectrum.comap_id, Set.preimage_id', PrimeSpectrum.isClosed_singleton_iff_isMaximal] at h2
  exact Polynomial.not_isField ℚ (Ring.isField_iff_maximal_bot.2 h2)

end DG

namespace Prestack

variable {k : Type u} [CommRing k] (Y : Prestack k)

/-- The points whose contraction to the ground ring lies in `Z`. -/
noncomputable def contractionSupport (Z : Set (PrimeSpectrum k)) : SupportCondition Y :=
  .ofCharts fun y => DG.contractionLocus (algebraOf ((smoothPoints.algebra Y).app _ y)).1 Z

theorem contractionSupport_apply (Z : Set (PrimeSpectrum k))
    (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) : contractionSupport Y Z y =
      DG.contractionLocus (algebraOf ((smoothPoints.algebra Y).app _ y)).1 Z :=
  SupportCondition.ofCharts_apply
    (fun _ _ _ _ _ _ _ => DG.mem_contractionLocus_iff_of_liesOver Z) y

variable [Algebra ℚ k]

/-- The points at which the class of a derivation of the ground ring has the value `c`. -/
noncomputable def parameterSupport (D : Derivation ℤ k k) (c : k) : SupportCondition Y :=
  .ofCharts fun y => DG.classLocus (algebraOf ((smoothPoints.algebra Y).app _ y)) D c

theorem parameterSupport_apply (D : Derivation ℤ k k) (c : k)
    (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) : parameterSupport Y D c y =
      DG.classLocus (algebraOf ((smoothPoints.algebra Y).app _ y)) D c :=
  SupportCondition.ofCharts_apply (fun _ _ _ _ _ _ _ => DG.mem_classLocus_iff_of_liesOver D c) y

end Prestack

end DerivedGeometry
