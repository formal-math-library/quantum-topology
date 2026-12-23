import Canon.Lemmas.DerivedGeometry.DGExamples.AffineSpacePoint
import Canon.Lemmas.DerivedGeometry.DGExamples.GroundValue
import Canon.Lemmas.DerivedGeometry.SingularSupport.ZeroLocusFunctionals
import Canon.Lemmas.DerivedGeometry.SmoothPoints.PointCharts
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SingularityFibre
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SingularityFibreOnCharts
import Canon.Lemmas.DerivedGeometry.SupportConditions.AffineSmoothPoints

/-!
# The singularities of an affine over its points

Over the point of `φ : R ⟶ S` and a point of `Spec S` the singularities of a quasi-smooth affine
`Spec R` are the functionals of `R`; for a derived zero locus over a field they are the linear
relations between the gradients of the equations.

See more: Arinkin and Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, 2.3 and 8.1.5.

## Main results

* `DerivedGeometry.Prestack.nonempty_singularityFibre_spec_equiv`
* `DerivedGeometry.Prestack.nonempty_singularityFibre_equiv_relations`
* `DerivedGeometry.Prestack.exists_singularityFibre_crossing_ne_zero`
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite CommDGAlgCat

namespace DerivedGeometry.Prestack

open DG

section

variable {k : Type u} [CommRing k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (φ : R.1 ⟶ S.1)

/-- The point of `Spec R` given by a map of algebras `φ : R ⟶ S` passes through `Spec R`. -/
def Spec.mapChart :
    SmoothChartAt (Spec ((toAnimated k).app _ (algebraVertex R))) (Spec.algebraPoint φ) where
  chart := ⟨Spec.dgIdentityPoint (algebraVertex R),
    mem_smoothPoints_of_isSmoothPoint (Spec.isSmoothPoint_identityPoint _)⟩
  edge := Spec.algebraPointEdge φ
  map := φ
  map_edge := rfl

variable {K : Type u} [CommRing K] (ev : zeroHomology S.1 →+* K)

/-- A map of `H₀` of the algebra `S`, as one of the algebra of the point of `φ : R ⟶ S`. -/
abbrev Spec.atAlgebraPoint :
    zeroHomology (algebraOf ((dgPoints.algebra _).app _ (Spec.algebraPoint φ))).1 →+* K :=
  ev

/-- The functional at a chart, as a linear map. -/
private def atChart {Y : Prestack k} {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (ev : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K) (c : SmoothChartAt Y w) :
    chartFunctionals Y w ev →ₗ[K] singularityFunctionals (c.eval ev) :=
  (LinearMap.proj c).comp (chartFunctionals Y w ev).subtype

/-- Functionals at equal points of equal algebras. -/
private theorem nonempty_functionals_equiv_of_heq {A A' : CommDGAlgCat.{u} k} [Fact (IsSemifree A)]
    [Fact (IsSemifree A')] (h : A = A') {v : A.zeroHomology →+* K} {v' : A'.zeroHomology →+* K}
    (hv : HEq v v') : Nonempty (singularityFunctionals v ≃ₗ[K] singularityFunctionals v') := by
  subst h
  obtain rfl := eq_of_heq hv
  exact ⟨LinearEquiv.refl _ _⟩

/-- **The singularities of a quasi-smooth affine** `Spec R` of finite type, over the point of
`φ : R ⟶ S`, are the functionals of `R` there. -/
theorem nonempty_singularityFibre_spec_equiv [Algebra ℚ k] [IsNoetherianRing k]
    [Algebra.FiniteType k R.1.zeroHomology] (hR : IsQuasiSmoothAlgebra R) :
    Nonempty (singularityFibre _ (Spec.algebraPoint φ) (Spec.atAlgebraPoint φ ev) ≃ₗ[K]
      singularityFunctionals (ev.comp (zeroHomologyMap φ).toRingHom)) := by
  have h := finiteType_isQuasiSmooth_smoothPoints_spec ⟨‹_›, hR⟩
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  have hb := bijective_singularityFibre_chart hT (fun y => (h y).1) (fun y => (h y).2)
    (Spec.atAlgebraPoint φ ev) (Spec.mapChart φ)
  have hA : (algebraOf ((dgPoints.algebra _).app _ (Spec.mapChart φ).chart.1)).1 = R.1 := rfl
  have hv : HEq ((Spec.mapChart φ).eval (Spec.atAlgebraPoint φ ev))
    (ev.comp (zeroHomologyMap φ).toRingHom) := HEq.rfl
  obtain ⟨e, -⟩ := exists_linearEquiv_onCharts hT (fun y => (h y).1) (fun y => (h y).2)
    ⟨Spec.mapChart φ⟩
    (LinearEquiv.ofBijective (atChart (Spec.atAlgebraPoint φ ev) (Spec.mapChart φ)) hb).symm
  exact (nonempty_functionals_equiv_of_heq hA hv).map e.symm.trans

end

open MvPolynomial DGExamples

/-- The derived locus of finitely many polynomials is quasi-smooth. -/
theorem isQuasiSmoothAlgebra_zeroLocus {k : Type u} [CommRing k] [Algebra ℚ k] {n m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) k) : IsQuasiSmoothAlgebra (zeroLocus f) := by
  have : Finite (Koszul.generators f).Index :=
    Finite.of_surjective (Sum.elim (Koszul.varIndex f) (Koszul.eqIndex f)) fun i => by
      rcases Koszul.index_cases f i with ⟨l, rfl⟩ | ⟨j, rfl⟩
      exacts [⟨Sum.inl l, rfl⟩, ⟨Sum.inr j, rfl⟩]
  refine (Koszul.generators f).isPerfectOfTorAmplitude_differentials fun i => ?_
  rcases Koszul.index_cases f i with ⟨l, rfl⟩ | ⟨j, rfl⟩
  · simp [Koszul.degree_varIndex]
  · simp [Koszul.degree_eqIndex]

/-- Over a common zero `a` of polynomials the points of the singularities of their derived locus are
the linear relations between their gradients at `a`. -/
theorem nonempty_singularityFibre_equiv_relations {k : Type u} [Field k] [CharZero k] {n m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) k) (a : Fin n → k) (ha : ∀ j, aeval a (f j) = 0)
    (φ : (zeroLocus f).1 ⟶ (groundSemifree k).1) (ev : (groundSemifree k).1.zeroHomology →+* k)
    (h : ∀ p, ev (zeroHomologyMap φ (Presentation.classMap (Koszul.coordinate f) p)) = aeval a p) :
    Nonempty (singularityFibre _ (Spec.algebraPoint φ) (Spec.atAlgebraPoint φ ev) ≃ₗ[k]
      LinearMap.ker (Fintype.linearCombination k fun j l => aeval a (pderiv l (f j)))) := by
  have : Algebra.FiniteType k (zeroLocus f).1.zeroHomology :=
    Algebra.FiniteType.of_surjective _ (Koszul.classMap_surjective f)
  have hv : ev.comp (zeroHomologyMap φ).toRingHom = zeroLocusEval f a ha := RingHom.ext fun r => by
    obtain ⟨p, rfl⟩ := Koszul.classMap_surjective f r
    exact (h p).trans (zeroLocusEval_classMap f a ha p).symm
  have e' : Nonempty (singularityFunctionals (ev.comp (zeroHomologyMap φ).toRingHom) ≃ₗ[k] _) :=
    hv.symm ▸ exists_singularityFunctionals_equiv_relations f a ha
  exact (nonempty_singularityFibre_spec_equiv φ ev (isQuasiSmoothAlgebra_zeroLocus f)).elim
    fun e => e'.map e.trans

/-- The equation of two lines that cross. -/
def crossing (k : Type u) [Field k] (_ : Fin 1) : MvPolynomial (Fin 2) k :=
  X 0 * X 1

/-- **Over the crossing of two lines some point of the singularities is not zero.** -/
theorem exists_singularityFibre_crossing_ne_zero (k : Type u) [Field k] [CharZero k] :
    ∃ (φ : (zeroLocus (crossing k)).1 ⟶ (groundSemifree k).1) (A : singularityFibre _
      (Spec.algebraPoint φ) (Spec.atAlgebraPoint φ (groundValue k))), A ≠ 0 := by
  have h0 (j : Fin 1) : aeval (0 : Fin 2 → k) (crossing k j) = 0 := by simp [crossing]
  obtain ⟨φ, hφ⟩ := exists_pointMap _ 0 h0
  obtain ⟨e⟩ := nonempty_singularityFibre_equiv_relations _ 0 h0 φ (groundValue k) fun p =>
    (congrArg (groundValue k) (hφ p)).trans rfl
  refine ⟨φ, e.symm ⟨1, LinearMap.mem_ker.2 (funext fun l => ?_)⟩, fun h => ?_⟩
  · fin_cases l <;> simp [Fintype.linearCombination_apply, pderiv_X, crossing]
  · exact one_ne_zero (congrFun (congrArg Subtype.val (e.symm.map_eq_zero_iff.1 h)) 0)

end DerivedGeometry.Prestack

end
