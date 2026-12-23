import Canon.DerivedGeometry.DG.ModuleObjects.Sanity
import Canon.DerivedGeometry.DG.SingularSupport.Sanity
import Canon.DerivedGeometry.SingularityFunctional.Sanity.Witnesses
import Canon.DerivedGeometry.SmoothPoints.Sanity
import Canon.Lemmas.DerivedGeometry.ArtinStack.QuasiSmooth
import Canon.Lemmas.DerivedGeometry.DGExamples.AffineSpacePoint
import Canon.Lemmas.DerivedGeometry.DGExamples.GroundValue
import Canon.Lemmas.DerivedGeometry.DGExamples.OddQuasiSmooth
import Canon.Lemmas.DerivedGeometry.PointZeroRing
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Tangent.Trivial
import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.ConstantAlgebras
import Canon.Lemmas.DerivedGeometry.SingularSupport.FunctionalScaling
import Canon.Lemmas.DerivedGeometry.SingularSupport.ZeroLocusFunctionals
import Canon.Lemmas.DerivedGeometry.SmoothPoints.InverseImageEquiv
import Canon.Lemmas.DerivedGeometry.SmoothPoints.PointCharts
import Canon.Lemmas.DerivedGeometry.SmoothPoints.PointsAbove
import Canon.Lemmas.DerivedGeometry.SmoothPoints.RootLocus
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SingularityFibre
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SingularityFibreCotangent
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SingularityFibreOnCharts
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SingularityFibreSpec
import Canon.Lemmas.DerivedGeometry.SupportConditions.QuasiSmoothPoints
import Canon.Lemmas.DerivedGeometry.SupportConditions.QuasiSmoothSections
import Canon.Lemmas.DerivedGeometry.SupportConditions.TwoPointAlgebra
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.LanglandsSpectral.LS.SmoothChartExistence
import Canon.DerivedGeometry.SingularityFunctional

/-!
# Tests of the points of the singularities with values in a field

* For two lines that cross there is a functional that is not zero at the crossing alone, where they
  form a line; at the points of a smooth scheme there is only zero.  A functional that is not zero
  is one at a single point.
* The functionals are the points of the singularities over the given point.  That of a functional is
  in the zero section exactly when the functional is zero.  Scaling functionals is the scaling of
  the singularities, and conic closed sets are stable under it.
* A map `φ : R ⟶ S` is a point of `Spec R` with a chart `Spec R`, whose edge has the map `φ`; its
  own affine `Spec S` is a chart exactly when `φ` is flat and smooth on `H₀`, which fails for the
  origin of the line.  Where no affine is smooth over the prestack no point has a chart, and the
  conditions ask nothing of it.
  There is a rational point that passes through a smooth affine over `ℂ` alone, and its functionals
  there count.
* The points over a point of the prestack with values in `K` are the same for all affines through
  which it is given.
* Evaluation at the chart of a point `a` of a derived zero locus takes a polynomial `p` to `p(a)`,
  and is compatible with maps of charts.
* In the prestack with two identity points a family that is not zero at one identity chart and zero
  at the other is no point of the singularities, and points agree at the two.
* Over a point `σ` of a quasi-smooth stack the points of the singularities are `H⁻¹` of the
  cotangent space at `σ`, and the functionals on any one chart.  For a derived zero locus they are
  the linear relations between the gradients of the equations.
* Where the affines smooth over the prestack are quasi-smooth the zero section is that of each of
  them, it is closed and conical, and a point lies in it exactly when it is zero.  For `ℚ[ε]`,
  `|ε| = 1`, it is not everything; over the crossing of two lines there is a point outside it.
* A point lies in a subset of the singularities when it does so on one chart.  All points of
  `Spec K` count: `t A` leaves the complement of the zero section where `t = 0`.
-/

namespace DerivedGeometry.SingularityFunctionalSanity

universe u

open CategoryTheory Simplicial Opposite CommDGAlgCat DG Prestack

noncomputable section

section Values

open MvPolynomial

/-- The equation of two lines in the plane that cross at the origin. -/
abbrev crossingLines (_ : Fin 1) : MvPolynomial (Fin 2) ℚ :=
  X 0 * X 1

/-- A coordinate of a point of the two lines. -/
abbrev coordinate (ev : (Koszul.algebra crossingLines).zeroHomology →+* ℚ) (i : Fin 2) : ℚ :=
  ev (Presentation.classMap (Koszul.coordinate crossingLines) (X i))

/-- Example: at the crossing of the lines, and at none of their other points, a functional is not
zero. -/
theorem exists_functional_ne_zero_iff (ev : (Koszul.algebra crossingLines).zeroHomology →+* ℚ) :
    (∃ A : singularityFunctionals ev, A ≠ 0) ↔ ∀ i, coordinate ev i = 0 := by
  obtain ⟨ha, h⟩ := exists_eq_zeroLocusEval crossingLines ev (RingHom.ext_rat _ _)
  have key := (subsingleton_singularityFunctionals_iff crossingLines _ ha).not
  rw [← h, subsingleton_iff_forall_eq 0, not_forall, linearIndependent_unique_iff, not_not,
    funext_iff, Fin.forall_fin_two] at key
  rw [key, Fin.forall_fin_two]
  simp [pderiv_X, and_comm]

/-- At the crossing the functionals form a line. -/
theorem finrank_functionals_crossing (ev : (Koszul.algebra crossingLines).zeroHomology →+* ℚ)
    (h : ∀ i, coordinate ev i = 0) : Module.finrank ℚ (singularityFunctionals ev) = 1 := by
  obtain ⟨ha, h'⟩ := exists_eq_zeroLocusEval crossingLines ev (RingHom.ext_rat _ _)
  obtain ⟨e⟩ := exists_singularityFunctionals_equiv_relations crossingLines _ ha
  have ht : LinearMap.ker (Fintype.linearCombination ℚ fun (j : Fin 1) (l : Fin 2) =>
      aeval (coordinate ev) (pderiv l (crossingLines j))) = ⊤ := by
    refine LinearMap.ker_eq_top.2 (LinearMap.ext fun x => funext fun l => ?_)
    fin_cases l <;> simp [Fintype.linearCombination_apply, pderiv_X, h]
  rw [h', e.finrank_eq, ht, finrank_top, Module.finrank_fin_fun]

/-- At the points of a smooth scheme there is only the zero functional. -/
theorem functional_eq_zero_of_smooth {k : Type u} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k]
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) [Algebra.Smooth k R.1.zeroHomology]
    (hR : ∀ q ≠ 0, (DGModule.self R.1.obj).HomologyVanishes q) {K : Type u} [CommRing K]
    (ev : zeroHomology R.1 →+* K) (A : singularityFunctionals ev) : A = 0 := by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree R.2
  have h := (subsingleton_degreeTwoClass_iff_smooth G
    (isQuasiSmoothAlgebra_of_smooth_zeroHomology R.2 fun q hq z hz hdz =>
      hR q (by omega) ⟨hz, hdz⟩)).2 ⟨inferInstance, hR⟩
  exact Subtype.ext (AddMonoidHom.ext fun ξ =>
    (congrArg A.1 (Subsingleton.elim ξ 0)).trans (map_zero A.1))

end Values

section Functionals

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} [Fact (IsSemifree R)] {K : Type u}
  [CommRing K] (ev : zeroHomology R →+* K)

/-- The functionals are the maps of modules over `H₀` to the values. -/
theorem nonempty_functionals_equiv :
    letI := ev.toAlgebra
    Nonempty (singularityFunctionals ev ≃ (DegreeTwoClass R →ₗ[zeroHomology R] K)) :=
  letI := ev.toAlgebra
  ⟨{ toFun := fun A => { toFun := A.1, map_add' := map_add A.1, map_smul' := A.2 }
     invFun := fun l => ⟨l.toAddMonoidHom, fun r ξ => l.map_smul r ξ⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }⟩

variable [IsDomain K]

/-- A functional that is not zero is one at a single point. -/
theorem disjoint_functionals {ev' : zeroHomology R →+* K} (h : ev ≠ ev') :
    Disjoint (singularityFunctionals ev) (singularityFunctionals ev') := by
  obtain ⟨r, hr⟩ := DFunLike.exists_ne h
  refine Submodule.disjoint_def.2 fun A hA hA' => AddMonoidHom.ext fun ξ => ?_
  exact (mul_eq_mul_right_iff.1 ((hA r ξ).symm.trans (hA' r ξ))).resolve_left hr

/-- The functionals are the points of the singularities over `ev` with values in `K`: maps from the
functions on the singularities to `K`.  The point of a functional is that of its map. -/
theorem exists_functionals_equiv :
    ∃ e : singularityFunctionals ev ≃
        {φ : SingularityRing R →+* K // φ.comp (algebraMap (zeroHomology R) _) = ev},
      ∀ A, functionalPoint ev A = PrimeSpectrum.comap (e A).1 ⊥ ∧
        ∀ ξ, (e A).1 (SymmetricAlgebra.ι _ _ ξ) = A.1 ξ := by
  let _ := ev.toAlgebra
  let l (A : singularityFunctionals ev) : DegreeTwoClass R →ₗ[zeroHomology R] K :=
    { toFun := A.1, map_add' := map_add A.1, map_smul' := A.2 }
  refine ⟨{ toFun := fun A => ⟨(SymmetricAlgebra.lift (l A)).toRingHom, RingHom.ext fun r =>
              (SymmetricAlgebra.lift (l A)).commutes r⟩
            invFun := fun φ => ⟨φ.1.toAddMonoidHom.comp (SymmetricAlgebra.ι _ _).toAddMonoidHom,
              fun r ξ => ?_⟩
            left_inv := fun A => Subtype.ext (AddMonoidHom.ext fun ξ =>
              SymmetricAlgebra.lift_ι_apply (l A) ξ)
            right_inv := fun φ => Subtype.ext ?_ },
    fun A => ⟨rfl, SymmetricAlgebra.lift_ι_apply (l A)⟩⟩
  · show φ.1 (SymmetricAlgebra.ι _ _ (r • ξ)) = ev r * φ.1 (SymmetricAlgebra.ι _ _ ξ)
    rw [map_smul, Algebra.smul_def, map_mul]
    exact congrArg (· * _) (RingHom.congr_fun φ.2 r)
  · let φ' : SingularityRing R →ₐ[zeroHomology R] K :=
      { φ.1 with commutes' := DFunLike.congr_fun φ.2 }
    exact congrArg AlgHom.toRingHom (SymmetricAlgebra.algHom_ext (G := φ') (LinearMap.ext fun ξ =>
      SymmetricAlgebra.lift_ι_apply _ ξ))

variable (A : singularityFunctionals ev)

/-- The point of a functional is in the zero section exactly when the functional is zero. -/
theorem functionalPoint_mem_zeroSectionLocus_iff :
    functionalPoint ev A ∈ zeroSectionLocus R ↔ A = 0 := by
  obtain ⟨e, he⟩ := exists_functionals_equiv ev
  have h (B : singularityFunctionals ev) (ξ) :
      SymmetricAlgebra.ι _ _ ξ ∈ (functionalPoint ev B).asIdeal ↔ B.1 ξ = 0 := by
    rw [(he B).1, ← (he B).2]
    rfl
  constructor
  · exact fun hA => Subtype.ext (AddMonoidHom.ext fun ξ => (h A ξ).1 (hA ⟨ξ, rfl⟩))
  · rintro rfl _ ⟨ξ, rfl⟩
    exact (h 0 ξ).2 rfl

/-- Example: over the points of the two lines other than the crossing there is only the zero
section. -/
theorem functionalPoint_crossing (ev : (Koszul.algebra crossingLines).zeroHomology →+* ℚ) :
    (∀ A, functionalPoint ev A ∈ zeroSectionLocus _) ↔ ∃ i, coordinate ev i ≠ 0 := by
  simp only [functionalPoint_mem_zeroSectionLocus_iff]
  rw [← not_forall, ← exists_functional_ne_zero_iff ev, not_exists_not]

/-- Functionals at a point with all of `K` as residue field are determined by their points. -/
theorem injective_functionalPoint (hev : Function.Surjective ev) :
    Function.Injective (functionalPoint ev) := by
  intro A B h
  obtain ⟨e, he⟩ := exists_functionals_equiv ev
  refine Subtype.ext (AddMonoidHom.ext fun ξ => ?_)
  obtain ⟨r, hr⟩ := hev (A.1 ξ)
  let x : SingularityRing R := SymmetricAlgebra.ι _ _ ξ - algebraMap _ _ r
  have key (C : singularityFunctionals ev) : x ∈ (functionalPoint ev C).asIdeal ↔ C.1 ξ = ev r := by
    have hC : (e C).1 (algebraMap _ _ r) = ev r := RingHom.congr_fun (e C).2 r
    rw [(he C).1, ← (he C).2, ← hC, ← sub_eq_zero, ← map_sub]
    rfl
  have hB := (key A).2 hr.symm
  rw [h, key B] at hB
  rw [hB, hr]

/-- Scaling a functional by the value of a function `r` moves its point along the map of the
singularities that scales the classes by `r`. -/
theorem functionalPoint_smul (r : zeroHomology R) :
    functionalPoint ev (ev r • A) = PrimeSpectrum.comap
      (SymmetricAlgebra.lift (r • SymmetricAlgebra.ι _ (DegreeTwoClass R))).toRingHom
      (functionalPoint ev A) := by
  obtain ⟨e, he⟩ := exists_functionals_equiv ev
  let m := SymmetricAlgebra.lift (r • SymmetricAlgebra.ι (zeroHomology R) (DegreeTwoClass R))
  let B := e.symm ⟨(e A).1.comp m.toRingHom, RingHom.ext fun s =>
    (congrArg (e A).1 (m.commutes s)).trans (RingHom.congr_fun (e A).2 s)⟩
  have hB : (e B).1 = (e A).1.comp m.toRingHom := congrArg Subtype.val (e.apply_symm_apply _)
  have hm (ξ) : m (SymmetricAlgebra.ι _ _ ξ) = algebraMap _ _ r * SymmetricAlgebra.ι _ _ ξ :=
    (SymmetricAlgebra.lift_ι_apply _ ξ).trans
      (Algebra.smul_def r (SymmetricAlgebra.ι (zeroHomology R) (DegreeTwoClass R) ξ))
  have h : B = ev r • A := Subtype.ext (AddMonoidHom.ext fun ξ => by
    rw [← (he B).2, hB]
    refine (congrArg (e A).1 (hm ξ)).trans ((map_mul _ _ _).trans ?_)
    exact congrArg₂ (· * ·) (RingHom.congr_fun (e A).2 r) ((he A).2 ξ))
  rw [← h, (he B).1, hB, (he A).1]
  rfl

/-- The point of a functional that factors through a ring `K'` is the image of a point of `Spec K'`
under the map of spectra which the functional with values in `K'` gives. -/
theorem functionalPoint_eq_comap {K' : Type u} [CommRing K'] {v : zeroHomology R →+* K'}
    {B : singularityFunctionals v} {γ : K' →+* K} (hγ : ∀ r, γ (v r) = ev r)
    (h : ∀ ξ, A.1 ξ = γ (B.1 ξ)) :
    functionalPoint ev A =
      PrimeSpectrum.comap (ringPoint v B) ⟨RingHom.ker γ, RingHom.ker_isPrime γ⟩ :=
  PrimeSpectrum.ext ((congrArg RingHom.ker ((ringPoint_eq_comp_iff hγ B A).2 h)).trans
    (RingHom.comap_ker γ (ringPoint v B)).symm)

/-- A conic closed set contains with the point of a functional those of its multiples. -/
theorem functionalPoint_smul_mem_iff {c : K} (hc : c ≠ 0)
    {N : Set (PrimeSpectrum (SingularityRing R))} (hN : IsConicClosed N) :
    functionalPoint ev (c • A) ∈ N ↔ functionalPoint ev A ∈ N :=
  DG.functionalPoint_smul_mem_iff A hc hN

end Functionals

section Charts

variable {k : Type u} [CommRing k]

/-- Where no affine is smooth over the prestack, no point has a chart. -/
theorem isEmpty_chart_twoPoints (w : (dgPoints (twoPoints k) : SSet.{u + 1}) _⦋0⦌) :
    IsEmpty (SmoothChartAt (twoPoints k) w) :=
  ⟨fun c => SmoothPointsSanity.not_mem_smoothPoints_twoPoints c.chart.1 c.chart.2⟩

/-- The point of `Spec R` given by a map `φ : R ⟶ S` passes through its own affine `Spec S` as a
chart exactly when `φ` is flat and smooth on `H₀`. -/
theorem exists_chart_eq_self_iff [Algebra ℚ k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (φ : R.1 ⟶ S.1) :
    (∃ c : SmoothChartAt _ (Spec.algebraPoint φ), c.chart.1 = Spec.algebraPoint φ) ↔
      IsFlatMap φ ∧ (zeroHomologyMap φ).toRingHom.Smooth := by
  rw [← Spec.algebraPoint_mem_smoothPoints_iff]
  exact ⟨fun ⟨c, hc⟩ => hc ▸ c.chart.2, fun h =>
    ⟨⟨⟨_, h⟩, SSet.Edge.id _, 𝟙 _, algebraEdge_id_dgPoints _⟩, rfl⟩⟩

/-- The map of dg algebras of the edge to the point `φ : R ⟶ S` of `Spec R` is `φ`. -/
theorem edgeMap_algebraPointEdge {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (φ : R.1 ⟶ S.1) : Prestack.edgeMap (Spec.algebraPointEdge φ) = φ :=
  (eq_edgeMap (g := Spec.algebraPointEdge φ) (φ := φ) rfl).symm

open MvPolynomial DGExamples in
/-- Non-example: the origin of the line is not smooth over the line, so it is no chart at itself. -/
theorem exists_origin_not_chart : ∃ φ : rationalLine.1 ⟶ (groundSemifree ℚ).1,
    (∀ p, zeroHomologyMap φ (Presentation.classMap (Koszul.coordinate _) p) =
      algebraMap ℚ (groundAlgebra ℚ).zeroHomology (eval 0 p)) ∧
        ∀ c : SmoothChartAt _ (Spec.algebraPoint φ), c.chart.1 ≠ Spec.algebraPoint φ := by
  obtain ⟨φ, hφ⟩ := exists_pointMap (k := ℚ) (n := 1) Fin.elim0 0 fun j => j.elim0
  exact ⟨φ, hφ, fun c hc => origin_notMem_smoothPoints hφ (hc ▸ c.chart.2)⟩

variable {Y : Prestack k} {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}

/-- A chart is determined by its affine and its edge. -/
theorem chart_ext (c c' : SmoothChartAt Y w) (h : c.chart = c'.chart) (he : HEq c.edge c'.edge) :
    c = c' := by
  obtain ⟨x, e, φ, hφ⟩ := c
  obtain ⟨x', e', φ', hφ'⟩ := c'
  obtain rfl : x = x' := h
  obtain rfl : e = e' := eq_of_heq he
  obtain rfl : φ = φ' := ModuleObjectsSanity.algebraEdge_injective (hφ.trans hφ'.symm)
  rfl

/-- Along a map of charts over the point evaluation at one is that at the other. -/
theorem eval_eq_comp [Algebra ℚ k] {K : Type u} [CommRing K] (ev : zeroHomology (algebraAt w) →+* K)
    {c c' : SmoothChartAt Y w} {e : SSet.Edge c.chart.1 c'.chart.1}
    (t : SSet.Edge.CompStruct e c'.edge c.edge) {ψ : algebraAt c.chart.1 ⟶ algebraAt c'.chart.1}
    (hψ : (algebraEdge ψ).edge = (dgPoints.algebra Y).app _ e.edge) :
    c.eval ev = (c'.eval ev).comp (zeroHomologyMap ψ).toRingHom :=
  RingHom.ext fun r => congrArg ev (zeroHomologyMap_apply_of_triangle t hψ c'.map_edge c.map_edge r)

open MvPolynomial in
/-- The derived locus of polynomials `f` is a chart at each common zero `a`; there evaluation takes
a polynomial `p` to `p(a)`. -/
theorem exists_eval_mapChart [Algebra ℚ k] {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) k)
    (a : Fin n → k) (ha : ∀ j, eval a (f j) = 0) :
    ∃ φ : (DGExamples.zeroLocus f).1 ⟶ (groundSemifree k).1, ∀ (K : Type u) [CommRing K]
      [Algebra k K] (ev : (groundSemifree k).1.zeroHomology →ₐ[k] K) (p : MvPolynomial (Fin n) k),
        (Spec.mapChart φ).eval ev.toRingHom (Presentation.classMap (Koszul.coordinate f) p) =
          algebraMap k K (eval a p) := by
  obtain ⟨φ, hφ⟩ := DGExamples.exists_pointMap f a ha
  exact ⟨φ, fun K _ _ ev p => (congrArg ev (hφ p)).trans (ev.commutes _)⟩

variable {K : Type u} [CommRing K]
  (ev : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K)
  (A : singularityFibre Y w ev)

/-- Every point lies in the whole singularities. -/
theorem liesIn_univ : LiesInCondition Y w ev ⊤ A := fun _ _ _ => trivial

/-- The point `ev` of `w` with values in a quotient of `K`. -/
abbrev atQuotient [Algebra ℚ k] (I : Ideal K) : PointAbove Y w ev :=
  ⟨.of K (K ⧸ I), w, .id w, (Ideal.Quotient.mk I).comp ev, carriesEvaluation_iff.2 fun _ hψ x =>
    congrArg (fun x => Ideal.Quotient.mk I (ev x)) (zeroHomologyMap_apply_of_id hψ x).symm⟩

/-- With values in a ring that is not zero no point with a chart lies in the empty subset. -/
theorem not_liesIn_empty [Algebra ℚ k] [Nontrivial K] (c : SmoothChartAt Y w) :
    ¬ LiesInCondition Y w ev ⟨∅⟩ A := fun h =>
  (Ideal.exists_maximal K).elim fun I _ => h (atQuotient ev I) c

/-- On every prestack zero lies in the zero section. -/
theorem zero_liesIn_zeroSection : LiesInCondition Y w ev (zeroSectionCondition Y) 0 := fun v _ c =>
  SupportCondition.subset_ofCharts _
    ((functionalPoint_mem_zeroSectionLocus_iff (c.eval v.eval) 0).2 rfl)

/-- Where no affine is smooth over the prestack there is only zero, which lies in every subset. -/
theorem liesIn_twoPoints {w : (dgPoints (twoPoints k) : SSet.{u + 1}) _⦋0⦌}
    (ev : zeroHomology (algebraAt w) →+* K) (N : SupportCondition (twoPoints k))
    (A : singularityFibre (twoPoints k) w ev) : A = 0 ∧ LiesInCondition (twoPoints k) w ev N A :=
  ⟨singularityFibre.ext (funext fun v => funext fun c =>
      ((isEmpty_chart_twoPoints v.point).false c).elim),
    fun v _ c => ((isEmpty_chart_twoPoints v.point).false c).elim⟩

/-- **A point may pass through a smooth affine only over a larger field.**  No smooth affine of
`rootLocus` has a rational point, but over its origin no point of the singularities lies in the
empty subset, because over `ℂ` the origin passes through the line with a square root of `-1`. -/
theorem exists_rational_not_liesIn_empty :
    ∃ (w : (dgPoints rootLocus : SSet.{1}) _⦋0⦌) (ev : zeroHomology (algebraAt w) →+* ℚ),
      IsEmpty (SmoothChartAt rootLocus w) ∧
        ∀ A : singularityFibre rootLocus w ev, ¬ LiesInCondition rootLocus w ev ⟨∅⟩ A := by
  obtain ⟨w, ev, v, _, ⟨c⟩⟩ := exists_pointAbove_rootLocus
  exact ⟨w, ev, ⟨fun c => (isEmpty_zeroHomology_ringHom_rootLocus c.chart).false (c.eval ev)⟩,
    fun _ h => h v c⟩

/-- **The points of the singularities over a point of `Y` with values in `K` are the same for all
affines over `Y` through which it is given**, and they lie in the same subsets. -/
theorem exists_equiv_of_carriesEvaluation [Algebra ℚ k] {w' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {g : SSet.Edge w w'} {ev : zeroHomology (algebraAt w) →+* K}
    {ev' : zeroHomology (algebraAt w') →+* K} (hev : CarriesEvaluation g (RingHom.id K) ev ev') :
    ∃ Φ : singularityFibre Y w ev ≃ₗ[K] singularityFibre Y w' ev', ∀ A,
      (∀ (v : PointAbove Y w ev) (v' : PointAbove Y w' ev') (f : SSet.Edge v.point v'.point)
        (δ : v.value →ₐ[K] v'.value) (d : SSet.Edge w v'.point),
          Nonempty (SSet.Edge.CompStruct v.edge f d) → Nonempty (SSet.Edge.CompStruct g v'.edge d) →
            CarriesEvaluation f δ v.eval v'.eval → AgreeAlong f δ (A.1 v) ((Φ A).1 v')) ∧
        ∀ N, LiesInCondition Y w' ev' N (Φ A) ↔ LiesInCondition Y w ev N A :=
  (exists_linearEquiv_inverseImage hev).imp fun Φ h A => by
    rw [h]
    exact ⟨fun v v' f δ d t t' => (isInverseImage_inverseImage hev A).2 v v' f δ d t t' δ.commutes,
      fun N => liesInCondition_inverseImage_iff hev⟩

end Charts

section ZeroSection

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}
  (hft : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, Algebra.FiniteType k
    (zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
  (hqs : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
    IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y).app _ y)))

include hft hqs

/-- If the affines smooth over the prestack are quasi-smooth and of finite type, the zero section is
that of each of them. -/
theorem zeroSectionCondition_eq (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) :
    zeroSectionCondition Y y = zeroSectionLocus (algebraOf ((smoothPoints.algebra Y).app _ y)).1 :=
  zeroSectionCondition_apply Y hft hqs y

/-- Then over a point with a chart a point lies in the zero section exactly when it is zero. -/
theorem liesIn_zeroSection_iff {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hw : Nonempty (SmoothChartAt Y w)) {K : Type u} [CommRing K] [IsDomain K]
    (ev : zeroHomology (algebraAt w) →+* K) (A : singularityFibre Y w ev) :
    LiesInCondition Y w ev (zeroSectionCondition Y) A ↔ A = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ zero_liesIn_zeroSection ev⟩
  obtain ⟨e, he⟩ := exists_linearEquiv_onCharts (ev := ev)
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) hft hqs hw (.refl K _)
  obtain ⟨B, rfl⟩ := e.surjective A
  have hB : B = 0 := Subtype.ext (funext fun c =>
    (functionalPoint_mem_zeroSectionLocus_iff (c.eval ev) (B.1 c)).1
      ((zeroSectionCondition_eq hft hqs c.chart).subset ((he B ▸ h.onCharts :) c)))
  rw [hB, map_zero]

/-- Then the zero section is closed and conical. -/
theorem isConicalSupportCondition_zeroSectionCondition :
    IsConicalSupportCondition Y (zeroSectionCondition Y) :=
  isConicalSupportCondition_zeroSection Y hft hqs

/-- **All points of `Spec K` count.**  A point of the singularities with values in a ring `K` gives
a map of `Spec K` to those of each affine through which it passes.  It lies in a subset when this
map takes every point of `Spec K` there. -/
theorem liesInCondition_iff_forall_prime (N : SupportCondition Y)
    {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {K : Type u} [CommRing K]
    (ev : zeroHomology (algebraAt w) →+* K) (A : singularityFibre Y w ev)
    (c : SmoothChartAt Y w) :
    LiesInCondition Y w ev N A ↔
      ∀ p, PrimeSpectrum.comap (ringPoint (c.eval ev) ((onCharts A).1 c)) p ∈ N c.chart := by
  have key (v : PointAbove Y w ev) [IsDomain v.value] {d : SSet.Edge c.chart.1 v.point}
      {ψ : algebraAt c.chart.1 ⟶ algebraAt v.point}
      (hψ : (algebraEdge ψ).edge = (dgPoints.algebra Y).app _ d.edge)
      (t : Nonempty (SSet.Edge.CompStruct c.edge v.edge d)) :
      functionalPoint ((⟨c.chart, d, ψ, hψ⟩ : SmoothChartAt Y v.point).eval v.eval)
          (A.1 v ⟨c.chart, d, ψ, hψ⟩) =
        PrimeSpectrum.comap (ringPoint (c.eval ev) ((onCharts A).1 c))
          ⟨RingHom.ker (algebraMap K v.value), RingHom.ker_isPrime _⟩ :=
    have hA := isChartPullback_onCharts A v
    functionalPoint_eq_comap _ _ (apply_eval_eq_of_push hA.1 hψ t) (hA.2 c d ψ hψ t)
  refine ⟨fun h p => ?_, fun h v _ c' => ?_⟩
  · have : IsDomain (atQuotient ev p.asIdeal).value := Ideal.Quotient.isDomain p.asIdeal
    have hp : (⟨RingHom.ker (algebraMap K (atQuotient ev p.asIdeal).value),
      RingHom.ker_isPrime _⟩ : PrimeSpectrum K) = p := PrimeSpectrum.ext Ideal.mk_ker
    rw [← hp, ← key (atQuotient ev p.asIdeal) c.map_edge ⟨.compId _⟩]
    exact h (atQuotient ev p.asIdeal) c
  · obtain ⟨d, ψ, hψ, t⟩ := exists_pushChart c v.edge
    refine (liesInCondition_iff_functionalPoint_mem hft hqs v.eval
      (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) (functionalsAt v A)
        ⟨c.chart, d, ψ, hψ⟩).2 ?_ c'
    exact (key v hψ t).symm ▸ h _

/-- Let `A` be a point that is not zero, with values in a domain `K`.  Then `t A`, with values in
`K[t]`, is in the zero section over `t = 0`, but not over the generic point.  So it lies neither in
the zero section nor in its complement. -/
theorem exists_not_liesIn_compl_zeroSection {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {K : Type u}
    [CommRing K] [IsDomain K] {ev : zeroHomology (algebraAt w) →+* K} {A : singularityFibre Y w ev}
    (hA : A ≠ 0) (c : SmoothChartAt Y w) :
    ∃ B : singularityFibre Y w ((Polynomial.C (R := K)).comp ev),
      ¬ LiesInCondition Y w _ (zeroSectionCondition Y) B ∧
        ¬ LiesInCondition Y w _ ⟨(zeroSectionCondition Y).pointsᶜ⟩ B := by
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  have hc {K : Type u} [CommRing K] (ev : zeroHomology (algebraAt w) →+* K) :
      Function.Bijective fun A : singularityFibre Y w ev => (onCharts A).1 c :=
    (bijective_singularityFibre_chart hT hft hqs ev c).comp (bijective_onCharts hT hft hqs ⟨c⟩)
  obtain ⟨Λ, hΛ⟩ := exists_singularityFunctionals_map (v' := c.eval (Polynomial.C.comp ev))
    (Polynomial.C (R := K)) (fun _ => rfl) ((onCharts A).1 c)
  obtain ⟨B, hB⟩ := (hc _).2 (Polynomial.X (R := K) • Λ)
  replace hB (ξ) : ((onCharts B).1 c).1 ξ = Polynomial.X * Polynomial.C (((onCharts A).1 c).1 ξ) :=
    (DFunLike.congr_fun (congrArg Subtype.val hB) ξ).trans (congrArg (Polynomial.X * ·) (hΛ ξ))
  refine ⟨B, fun h => hA ((hc ev).1 (Subtype.ext (AddMonoidHom.ext fun ξ => ?_))), fun h => ?_⟩
  · have h' := hB ξ
    rw [(liesIn_zeroSection_iff hft hqs ⟨c⟩ _ B).1 h] at h'
    exact Polynomial.C_eq_zero.1 ((mul_eq_zero.1 h'.symm).resolve_left Polynomial.X_ne_zero)
  · refine (liesInCondition_iff_forall_prime hft hqs _ _ B c).1 h ⟨Ideal.span {Polynomial.X},
      (Ideal.span_singleton_prime Polynomial.X_ne_zero).2 Polynomial.prime_X⟩
        (SupportCondition.subset_ofCharts _ ?_)
    rintro _ ⟨ξ, rfl⟩
    exact Ideal.mem_span_singleton.2 ⟨_, (ringPoint_ι _ _ ξ).trans (hB ξ)⟩

end ZeroSection

open DGExamples in
/-- Example: the zero section of `ℚ[ε]`, `|ε| = 1`, is not everything. -/
theorem zeroSectionCondition_ne_univ {o : (smoothPoints (Spec ((toAnimated ℚ).app _
      (algebraVertex ⟨closedOddDual, isSemifree_closedOddDual⟩))) : SSet.{1}) _⦋0⦌}
    (ho : o.1 = Spec.dgIdentityPoint _) : zeroSectionCondition _ o ≠ Set.univ := fun h => by
  obtain ⟨_, ho'⟩ := o
  subst ho
  have hy := finiteType_isQuasiSmooth_smoothPoints_spec
    (R := ⟨closedOddDual, isSemifree_closedOddDual⟩) isQuasiSmooth_closedOdd
  exact SingularSupportSanity.not_singularSupport_residueField_subset ((Set.subset_univ _).trans_eq
    (h.symm.trans (zeroSectionCondition_eq (fun y => (hy y).1) (fun y => (hy y).2) _)))

section Affines

open MvPolynomial DGExamples

/-- The singularities of a quasi-smooth affine `Spec R` of finite type, over the point of
`φ : R ⟶ S`, are the functionals of `R` there. -/
theorem nonempty_singularityFibre_equiv_functionals {k : Type u} [CommRing k] [Algebra ℚ k]
    [IsNoetherianRing k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    [Algebra.FiniteType k R.1.zeroHomology] (hR : IsQuasiSmoothAlgebra R) (φ : R.1 ⟶ S.1)
    {K : Type u} [CommRing K] (ev : zeroHomology S.1 →+* K) :
    Nonempty (singularityFibre _ (Spec.algebraPoint φ) (Spec.atAlgebraPoint φ ev) ≃ₗ[K]
      singularityFunctionals (ev.comp (zeroHomologyMap φ).toRingHom)) :=
  nonempty_singularityFibre_spec_equiv φ ev hR

/-- Over a common zero `a` of polynomials the points of the singularities of their derived locus are
the linear relations between their gradients at `a`. -/
theorem nonempty_singularityFibre_equiv_gradients {k : Type u} [Field k] [CharZero k] {n m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) k) (a : Fin n → k) (ha : ∀ j, aeval a (f j) = 0)
    (φ : (zeroLocus f).1 ⟶ (groundSemifree k).1) (ev : (groundSemifree k).1.zeroHomology →+* k)
    (h : ∀ p, ev (zeroHomologyMap φ (Presentation.classMap (Koszul.coordinate f) p)) = aeval a p) :
    Nonempty (singularityFibre _ (Spec.algebraPoint φ) (Spec.atAlgebraPoint φ ev) ≃ₗ[k]
      LinearMap.ker (Fintype.linearCombination k fun j l => aeval a (pderiv l (f j)))) :=
  nonempty_singularityFibre_equiv_relations f a ha φ ev h

/-- Over a point of a quasi-smooth affine the zero section consists of zero. -/
theorem liesIn_zeroSection_spec_iff {k : Type u} [Field k] [CharZero k]
    {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} [Algebra.FiniteType k R.1.zeroHomology]
    (hR : IsQuasiSmoothAlgebra R) (φ : R.1 ⟶ S.1) {K : Type u} [CommRing K] [IsDomain K]
    (ev : zeroHomology S.1 →+* K)
    (A : singularityFibre _ (Spec.algebraPoint φ) (Spec.atAlgebraPoint φ ev)) :
    LiesInCondition _ _ _ (zeroSectionCondition _) A ↔ A = 0 :=
  have h := finiteType_isQuasiSmooth_smoothPoints_spec ⟨‹_›, hR⟩
  liesIn_zeroSection_iff (fun y => (h y).1) (fun y => (h y).2) ⟨Spec.mapChart φ⟩ _ A

/-- Over a common zero `a` of polynomials every point of the singularities of their derived locus
lies in the zero section exactly when their gradients at `a` are linearly independent. -/
theorem forall_liesIn_zeroSection_iff {k : Type u} [Field k] [CharZero k] {n m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) k) (a : Fin n → k) (ha : ∀ j, aeval a (f j) = 0)
    (φ : (zeroLocus f).1 ⟶ (groundSemifree k).1) (ev : (groundSemifree k).1.zeroHomology →+* k)
    (h : ∀ p, ev (zeroHomologyMap φ (Presentation.classMap (Koszul.coordinate f) p)) = aeval a p) :
    (∀ A : singularityFibre _ (Spec.algebraPoint φ) (Spec.atAlgebraPoint φ ev),
      LiesInCondition _ _ _ (zeroSectionCondition _) A) ↔
        LinearIndependent k fun j l => aeval a (pderiv l (f j)) := by
  have : Algebra.FiniteType k (zeroLocus f).1.zeroHomology :=
    Algebra.FiniteType.of_surjective _ (Koszul.classMap_surjective f)
  refine (forall_congr' fun A =>
    liesIn_zeroSection_spec_iff (isQuasiSmoothAlgebra_zeroLocus f) φ ev A).trans ?_
  have hl {v : Fin m → Fin n → k} : (∀ x ∈ LinearMap.ker (Fintype.linearCombination k v), x = 0) ↔
      LinearIndependent k v := by
    rw [linearIndependent_iff_injective_fintypeLinearCombination, ← LinearMap.ker_eq_bot,
      Submodule.eq_bot_iff]
  exact (nonempty_singularityFibre_equiv_relations f a ha φ ev h).elim fun e => Iff.trans
    ⟨fun H x hx => congrArg Subtype.val (e.symm.map_eq_zero_iff.1 (H (e.symm ⟨x, hx⟩))),
      fun H A => e.map_eq_zero_iff.1 (Subtype.ext (H _ (e A).2))⟩ hl

/-- Example: over the crossing of two lines there is a point of the singularities outside the zero
section. -/
theorem exists_not_liesIn_zeroSection {k : Type u} [Field k] [CharZero k] :
    ∃ (φ : (zeroLocus (crossing k)).1 ⟶ (groundSemifree k).1)
      (A : singularityFibre _ (Spec.algebraPoint φ) (Spec.atAlgebraPoint φ (groundValue k))),
      ¬ LiesInCondition _ _ _ (zeroSectionCondition _) A := by
  obtain ⟨φ, A, hA⟩ := exists_singularityFibre_crossing_ne_zero k
  have : Algebra.FiniteType k (zeroLocus (crossing k)).1.zeroHomology :=
    Algebra.FiniteType.of_surjective _ (Koszul.classMap_surjective _)
  exact ⟨φ, A, fun h =>
    hA ((liesIn_zeroSection_spec_iff (isQuasiSmoothAlgebra_zeroLocus _) φ _ A).1 h)⟩

end Affines

section Stacks

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}

/-- Over an algebraically closed field an Artin stack has a chart at each of its points. -/
theorem nonempty_chart_of_isArtinStack [IsAlgClosed k] (hY : IsArtinStack Y) {σ : Y.points _⦋0⦌}
    (hσ : Y.proj.app _ σ = (animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (constantSimplicialAlgebra (.of k k))))
    (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (a : SSet.hoObj w.1.1 ≅ SSet.hoObj σ) :
    Nonempty (SmoothChartAt Y w) := by
  have := animatedAlgebras.quasicategory k
  have : SSet.Quasicategory Y.points := quasicategory_of_leftFibrations Y.2
  obtain ⟨e, he⟩ := (areNaturallyEquivalent_ofAlgebraFunctor_const k).symm.exists_edge
    (ComposableArrows.mk₀ (.of k k))
  obtain ⟨σ', l, hσ', hl⟩ := Y.2.exists_edge_lift σ (e.ofEq hσ.symm rfl)
  obtain ⟨y, hy, ⟨d⟩⟩ := exists_isSmoothPoint_edge hY (x := ⟨σ', CommAlgCat.of k k, hσ'⟩) rfl
  have he' : SSet.IsInvertibleEdge _ e.edge := (InfinityCat.isInvertibleEdge_iff_edge e).1 he
  have hl' := (SSet.isInvertibleEdge_iff_isIso_homMk l).1
    (SSet.leftFibrations.isInvertibleEdge_of_map Y.2 (hl ▸ he'))
  exact LanglandsSpectral.nonempty_smoothChartAt
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) hy
      (SSet.edgeClass (X := Y.points) d ≫ @inv _ _ _ _ _ hl' ≫ a.inv)

/-- **The singularities of a quasi-smooth stack** over a point `σ` are `H⁻¹` of the cotangent space
at `σ`. -/
theorem nonempty_homology_cotangentSpace_equiv [IsAlgClosed k] (hY : IsQuasiSmoothStack Y)
    (hd : HasAffineDiagonal Y.proj) {σ : Y.points _⦋0⦌}
    {L : ChainComplex (ModuleCat.{u} (CommAlgCat.of k k)) ℤ} (hL : IsCotangentSpace (.of k k) Y σ L)
    (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (a : SSet.hoObj w.1.1 ≅ SSet.hoObj σ)
    (θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →ₐ[k] k)
    (ha : dgPoints.IsEvaluationAlong (K := .of k k) a.hom θ) :
    Nonempty (L.homology 1 ≃ₗ[k] singularityFibre Y w (θ : _ →+* k)) :=
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  have hft := finiteType_zeroHomology_smoothPoints hY.2.1
  have hw := nonempty_chart_of_isArtinStack (hY.isArtinStack hd) hL.1 w a
  (nonempty_linearEquiv_singularityFibre (K := .of k k) (Field.toIsField k) hL ha hT hft
    hY.isQuasiSmoothAlgebra hw).elim fun Φ =>
      (exists_linearEquiv_onCharts hT hft hY.isQuasiSmoothAlgebra hw Φ).elim fun Φ' _ => ⟨Φ'⟩

/-- A point of the singularities of a quasi-smooth stack is a functional on any one chart. -/
theorem bijective_singularityFibre (hY : IsQuasiSmoothStack Y)
    {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {K : Type u} [CommRing K]
    (ev : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K)
    (c : SmoothChartAt Y w) :
    Function.Bijective fun A : singularityFibre Y w ev => A.1 (.self ev) c := by
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  have hft := finiteType_zeroHomology_smoothPoints hY.2.1
  exact (bijective_singularityFibre_chart hT hft hY.isQuasiSmoothAlgebra ev c).comp
    (bijective_onCharts hT hft hY.isQuasiSmoothAlgebra ⟨c⟩)

/-- A point of the singularities of a quasi-smooth stack lies in the zero section exactly when it is
zero, and the zero section is closed and conical. -/
theorem liesIn_zeroSection_iff_of_isQuasiSmoothStack (hY : IsQuasiSmoothStack Y) :
    IsConicalSupportCondition Y (zeroSectionCondition Y) ∧
      ∀ {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (_ : Nonempty (SmoothChartAt Y w)) {K : Type u}
        [CommRing K] [IsDomain K]
        (ev : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K)
        (A : singularityFibre Y w ev),
        LiesInCondition Y w ev (zeroSectionCondition Y) A ↔ A = 0 :=
  have hft := finiteType_zeroHomology_smoothPoints hY.2.1
  ⟨isConicalSupportCondition_zeroSectionCondition hft hY.isQuasiSmoothAlgebra,
    liesIn_zeroSection_iff hft hY.isQuasiSmoothAlgebra⟩

/-- A point of the singularities of a quasi-smooth stack with values in a field lies in a subset of
them when it does so on one chart. -/
theorem liesInCondition_iff (hY : IsQuasiSmoothStack Y) (N : SupportCondition Y)
    {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {K : Type u} [Field K]
    (ev : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K)
    (A : singularityFibre Y w ev) (c : SmoothChartAt Y w) :
    LiesInCondition Y w ev N A ↔
      functionalPoint (c.eval ev) ((onCharts A).1 c) ∈ N c.chart :=
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  have hft := finiteType_zeroHomology_smoothPoints hY.2.1
  (liesInCondition_iff_onCharts hT hft hY.isQuasiSmoothAlgebra (Field.toIsField K) ⟨c⟩ rfl).trans
    (liesInCondition_iff_functionalPoint_mem hft hY.isQuasiSmoothAlgebra ev hT _ c)

end Stacks

/-- A class is related to itself along the identity. -/
theorem isRelatedClass_id {k : Type u} [CommRing k] [Algebra ℚ k] (R : CommDGAlgCat.{u} k)
    [Fact (IsSemifree R)] (ξ : DegreeTwoClass R) : IsRelatedClass (𝟙 R) ξ ξ := by
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective ξ
  exact isRelatedClass_of_cycles (𝟙 R) f f (zero_mem _) fun a => (add_zero _).symm

/-- A family that is none of the compatible ones on the charts at `w` is no point. -/
theorem exists_not_mem_of_not_mem {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}
    {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {K : Type u} [CommRing K]
    {ev : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K}
    {B : ∀ c : SmoothChartAt Y w, singularityFunctionals (c.eval ev)}
    (hB : B ∉ chartFunctionals Y w ev) :
    ∃ A : FunctionalsAbove Y w ev, ∀ B : singularityFibre Y w ev, B.1 ≠ A := by
  classical
  let B₀ (v : PointAbove Y w ev) (c : SmoothChartAt Y v.point) :
      singularityFunctionals (c.eval v.eval) := 0
  have key (v : PointAbove Y w ev) {C : ∀ c : SmoothChartAt Y v.point,
      singularityFunctionals (c.eval v.eval)} (hC : C ∉ chartFunctionals Y v.point v.eval) :
      ∃ A : FunctionalsAbove Y w ev, ∀ B : singularityFibre Y w ev, B.1 ≠ A :=
    ⟨Function.update B₀ v C, fun B h => hC (by
      have h' : B.1 v ∈ chartFunctionals Y v.point v.eval := (functionalsAt v B).2
      rwa [h, Function.update_self] at h')⟩
  with_reducible exact key (.self ev) hB

section Doubled

variable {k : Type u} [CommRing k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- Example: each of two isomorphic points has both for charts. -/
theorem exists_chart_doubledPoint (b b' : Bool) :
    ∃ c : SmoothChartAt (doubledSpec R) (doubledPoint R b), c.chart = doubledVertex R b' :=
  (exists_edge_doubledVertex R b' b).elim fun e he =>
    ⟨⟨_, e.map (smoothPoints (doubledSpec R)).ι, 𝟙 R.1, he⟩, rfl⟩

/-- The identity chart of a point. -/
def idChart : SmoothChartAt (doubledSpec R) (doubledPoint R true) where
  chart := doubledVertex R true
  edge := SSet.Edge.id _
  map := 𝟙 R.1
  map_edge := algebraEdge_id_doubledPoint R true

/-- The identity chart through the other point. -/
def otherChart : SmoothChartAt (doubledSpec R) (doubledPoint R true) where
  chart := doubledVertex R false
  edge := (exists_triangle_doubledVertex R).choose.map (smoothPoints (doubledSpec R)).ι
  map := 𝟙 R.1
  map_edge := (exists_triangle_doubledVertex R).choose_spec.1

variable {K : Type u} [CommRing K] (ev : zeroHomology R.1 →+* K)

/-- A map of `H₀` of the algebra, as one of the algebra of the doubled point. -/
abbrev atPoint :
    zeroHomology (algebraOf ((dgPoints.algebra (doubledSpec R)).app _ (doubledPoint R true))).1
      →+* K :=
  ev

/-- At an identity chart evaluation is that at the point. -/
theorem eval_idChart :
    (idChart R).eval (atPoint R ev) = ev ∧ (otherChart R).eval (atPoint R ev) = ev := by
  have h : zeroHomologyMap (𝟙 R.1) = AlgHom.id k _ := AlgHom.ext fun r => by
    obtain ⟨a, rfl⟩ := toZeroHomology_surjective r
    rw [zeroHomologyMap_toZeroHomology]
    exact congrArg _ (Subtype.ext rfl)
  constructor <;>
  · refine RingHom.ext fun r => ?_
    show ev (zeroHomologyMap (𝟙 R.1) r) = ev r
    rw [h]
    rfl

/-- Over each point over `ev` a point of the singularities has the same functional at the two
identity charts. -/
theorem singularityFibre_agree [Algebra ℚ k]
    (A : chartFunctionals (doubledSpec R) (doubledPoint R true) (atPoint R ev))
    (ξ : DegreeTwoClass R.1) : (A.1 (otherChart R)).1 ξ = (A.1 (idChart R)).1 ξ :=
  (agreeAlong_iff.1 A.2 (otherChart R) (idChart R) (exists_triangle_doubledVertex R).choose
    (otherChart R).edge (𝟙 R.1) ⟨.compId _⟩ ⟨.compId _⟩
    (exists_triangle_doubledVertex R).choose_spec.1 ξ ξ (isRelatedClass_id R.1 ξ)).symm

/-- A family not zero at one identity chart and zero at the other is no point. -/
theorem exists_not_mem_of_ne_zero [Algebra ℚ k] {g : DegreeTwoClass R.1 →+ K}
    (hg : g ∈ singularityFunctionals ev) {ξ : DegreeTwoClass R.1} (hξ : g ξ ≠ 0) :
    ∃ A : FunctionalsAbove (doubledSpec R) (doubledPoint R true) (atPoint R ev),
      ∀ B : singularityFibre (doubledSpec R) (doubledPoint R true) (atPoint R ev), B.1 ≠ A := by
  classical
  have hg₀ : g ∈ singularityFunctionals ((otherChart R).eval (atPoint R ev)) := by
    rw [(eval_idChart R ev).2]
    exact hg
  refine exists_not_mem_of_not_mem (B := Pi.single (otherChart R) ⟨g, hg₀⟩) fun h => hξ ?_
  have e := singularityFibre_agree R ev ⟨_, h⟩ ξ
  have hne : idChart R ≠ otherChart R := fun hc => Bool.false_ne_true
    (congrArg (fun c : SmoothChartAt _ _ => doubledLabel R c.chart) hc).symm
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne] at e
  exact e

end Doubled

/-- Non-example: over the two points of the line some family is no point of the singularities. -/
theorem exists_not_mem_singularityFibre :
    ∃ (R : {R : CommDGAlgCat.{0} (Polynomial ℚ) // IsSemifree R}) (ev : zeroHomology R.1 →+* ℚ)
      (A : FunctionalsAbove (doubledSpec R) (doubledPoint R true) (atPoint R ev)),
      ∀ B : singularityFibre (doubledSpec R) (doubledPoint R true) (atPoint R ev), B.1 ≠ A :=
  (exists_functional_twoPointAlgebra 1 (by norm_num)).elim fun _ h => h.elim fun _ h' =>
    ⟨twoPointAlgebra, twoPointEval 1 (by norm_num),
      exists_not_mem_of_ne_zero twoPointAlgebra (twoPointEval 1 (by norm_num)) h'.1 h'.2⟩

end

end DerivedGeometry.SingularityFunctionalSanity
