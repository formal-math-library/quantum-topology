import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Holonomic
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Dimension
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Symbols
import Canon.Lemmas.Topology.KrullDimensionCover

/-!
# Dimension of the characteristic locus in a chart

On an affine open with `n` coordinates the characteristic locus of a finitely generated module
over `D_X(U)` is empty only for the zero module, all its components have dimension at least `n`,
and it has dimension at most `d` exactly when the module has this bound for the frame.

## Main results

* `ClassicalLanglands.le_topologicalKrullDim_of_mem_irreducibleComponents`: Bernstein's inequality.
* `ClassicalLanglands.topologicalKrullDim_characteristicLocus_le_iff`: the two bounds agree.
-/

universe u

noncomputable section

namespace PrimeSpectrum

variable {R : Type u} [CommRing R]

/-- A zero locus has dimension at most `d` when the quotient by each of its primes does. -/
theorem topologicalKrullDim_zeroLocus_le_iff (I : Ideal R) {d : WithBot ℕ∞} :
    topologicalKrullDim (zeroLocus (I : Set R)) ≤ d ↔
      ∀ P : Ideal R, P.IsPrime → I ≤ P → ringKrullDim (R ⧸ P) ≤ d := by
  rw [topologicalKrullDim_zeroLocus]
  refine ⟨fun h P _ hP => (ringKrullDim_le_of_surjective (Ideal.Quotient.factor hP)
    (Ideal.Quotient.factor_surjective hP)).trans h, fun h => ?_⟩
  rw [ringKrullDim_quotient]
  refine iSup_le fun p => le_trans ?_ (h p.head.1.asIdeal p.head.1.2 p.head.2)
  rw [ringKrullDim_quotient]
  let q : LTSeries (zeroLocus (p.head.1.asIdeal : Set R)) := LTSeries.mk p.length
    (fun j => ⟨(p j).1, fun x hx => p.monotone (Fin.zero_le j) hx⟩)
    fun a b hab => p.strictMono hab
  exact le_iSup_of_le q le_rfl

end PrimeSpectrum

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry MvPolynomial TopologicalSpace Topology

attribute [local instance] sectionsAlgebra operatorsRing
attribute [local instance low] Pi.nonAssocSemiring Pi.nonAssocRing SubmonoidClass.instPow
  OneMemClass.one ZeroMemClass.zero AddSubgroupClass.sub

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The functions on an affine open of a smooth scheme form a smooth algebra. -/
theorem smooth_sections [Smooth X.hom] {U : X.left.Opens} (hU : IsAffineOpen U) :
    Algebra.Smooth k Γ(X.left, U) := by
  have hsm : (algebraMap k Γ(X.left, U)).Smooth :=
    (RingHom.Smooth.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv)).comp
      (X.hom.smooth_appLE (isAffineOpen_top _) hU _)
  exact RingHom.smooth_algebraMap.1 hsm

variable [CharZero k] {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
  (c : CoordinateSystem k Γ(X.left, U) (Fin n))

/-- The frame of `D_X(U)` is one of coordinates. -/
theorem isCoordinate_differentialFrameOn : (differentialFrameOn X hU c).IsCoordinate k :=
  ⟨fun i r => (c.deriv i).map_algebraMap r, c.span_range_deriv⟩

/-- In coordinates `Spec gr D_X(U)` is the affine space over `Spec Γ(U)`. -/
def symbolHomeomorph :
    PrimeSpectrum (MvPolynomial (Fin n) Γ(X.left, U)) ≃ₜ PrimeSpectrum (SymbolRing X U) :=
  PrimeSpectrum.homeomorphOfRingEquiv (RingEquiv.ofBijective _ (symbolHom_bijective hU c))

theorem symbolHomeomorph_symm_apply (𝔭 : PrimeSpectrum (SymbolRing X U)) :
    (symbolHomeomorph hU c).symm 𝔭 = PrimeSpectrum.comap (symbolHom hU c) 𝔭 :=
  rfl

variable {N : Type u} [AddCommGroup N] [Module (differentialOperatorsOn X U) N]

/-- The characteristic locus in the coordinates of the cotangent chart. -/
def locusHomeomorph {G : (differentialFrameOn X hU c).Filtration N} (hG : G.IsGood) :
    characteristicLocus X U N ≃ₜ PrimeSpectrum.zeroLocus
      (Module.annihilator (MvPolynomial (Fin n) Γ(X.left, U)) G.Gr :
        Set (MvPolynomial (Fin n) Γ(X.left, U))) :=
  (symbolHomeomorph hU c).symm.subtype fun 𝔭 => by
    rw [characteristicLocus_eq_zeroLocus hU c hG, Set.mem_preimage, symbolHomeomorph_symm_apply]

variable [Smooth X.hom] [Module.Finite (differentialOperatorsOn X U) N]

include hU c

/-- **Bernstein's inequality in a chart.** Each component of the characteristic locus has
dimension at least `n`. -/
theorem le_topologicalKrullDim_of_mem_irreducibleComponents
    {C : Set (characteristicLocus X U N)}
    (hC : C ∈ irreducibleComponents (characteristicLocus X U N)) :
    (n : WithBot ℕ∞) ≤ topologicalKrullDim C := by
  have := smooth_sections (k := k) hU
  have : IsRegularRing Γ(X.left, U) := (Algebra.smooth_iff_isRegularRing k _).1 inferInstance
  obtain ⟨G, hG⟩ := DifferentialFrame.exists_isGood (differentialFrameOn X hU c) N
  let e := (locusHomeomorph hU c hG).symm
  obtain ⟨x, hx⟩ := hC.1.nonempty
  obtain ⟨P, hP, hdim⟩ := PrimeSpectrum.exists_minimalPrime_topologicalKrullDim_eq _
    (preimage_mem_irreducibleComponents hC e.isOpenEmbedding ⟨x, hx, e.symm x, e.apply_symm_apply x⟩)
  have := Ideal.IsMinimalPrime.isPrime hP
  rw [← IsHomeomorph.topologicalKrullDim_eq _
    (e.subtype (p := fun y => y ∈ e ⁻¹' C) (q := fun y => y ∈ C) fun y => Iff.rfl).isHomeomorph]
  refine le_of_le_of_eq ?_ hdim.symm
  exact (differentialFrameOn X hU c).le_ringKrullDim_quotient_of_mem_minimalPrimes
    (isCoordinate_differentialFrameOn hU c) (fun Q _ => inferInstance)
    (fun Q _ => c.height_add_ringKrullDim_quotient_mvPolynomial Q) hG hP

omit [Smooth X.hom] in
/-- The bound on the dimension of the characteristic locus is the bound for the frame. -/
theorem topologicalKrullDim_characteristicLocus_le_iff {d : ℕ} :
    topologicalKrullDim (characteristicLocus X U N) ≤ d ↔
      (differentialFrameOn X hU c).HasCharDimLE N d := by
  obtain ⟨G, hG⟩ := DifferentialFrame.exists_isGood (differentialFrameOn X hU c) N
  rw [IsHomeomorph.topologicalKrullDim_eq _ (locusHomeomorph hU c hG).isHomeomorph,
    PrimeSpectrum.topologicalKrullDim_zeroLocus_le_iff]
  exact ⟨fun h => DifferentialFrame.hasCharDimLE_of_isGood hG h, fun h => h.2 G hG⟩

/-- The characteristic locus of a non-zero module is not empty. -/
theorem characteristicLocus_nonempty [Nontrivial N] :
    (characteristicLocus X U N).Nonempty := by
  have := smooth_sections (k := k) hU
  obtain ⟨G, hG⟩ := DifferentialFrame.exists_isGood (differentialFrameOn X hU c) N
  obtain ⟨P, hP, hle, -⟩ := (differentialFrameOn X hU c).exists_prime_annihilator_le_dim
    (isCoordinate_differentialFrameOn hU c) hG
  obtain ⟨x, hx⟩ := (locusHomeomorph hU c hG).symm ⟨⟨P, hP⟩, hle⟩
  exact ⟨x, hx⟩

omit [CharZero k] [Smooth X.hom] [Module.Finite (differentialOperatorsOn X U) N] hU c in
/-- The characteristic locus of the zero module is empty. -/
theorem characteristicLocus_eq_empty [Subsingleton N] :
    characteristicLocus X U N = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun 𝔭 ⟨F, hF, hle⟩ => 𝔭.2.ne_top (top_le_iff.1 ?_)
  have h1 : (1 : SymbolRing X U) ∈ symbolAnnihilator (X := X) (U := U) F :=
    Ideal.subset_span ⟨0, 1, one_mem_orderFiltration, fun q x _ => by
      rw [Subsingleton.elim ((1 : differentialOperatorsOn X U) • x) 0]
      exact zero_mem _,
      (congrArg (Ideal.Quotient.mk _) (Subtype.ext Polynomial.monomial_zero_one)).symm⟩
  exact ((Ideal.eq_top_iff_one _).2 h1).ge.trans hle

end ClassicalLanglands
