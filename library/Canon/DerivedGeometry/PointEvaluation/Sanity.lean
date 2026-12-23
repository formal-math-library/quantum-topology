import Canon.DerivedGeometry.PointEvaluation
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Koszul.Algebra
import Canon.Lemmas.LanglandsSpectral.LS.DeformationPairing
import Canon.Lemmas.LanglandsSpectral.LS.EvaluationChange
import Canon.Lemmas.LanglandsSpectral.LS.PointLifts

/-!
# Tests for evaluation along maps of points

* `isEvaluationAlong_iff_map`: evaluation along `a` is the map of rings that the functor `π₀` on the
  homotopy category of points assigns to `a`.
* `proj_eq_constantVertex`: it ends at a point over the constant simplicial algebra of `K`.
* `exists_edge`, `isEvaluationAlong_homMk_iff`: every map of points is the class of an edge, and
  evaluation along it is read through any one such edge.
* `existsUnique_isEvaluationAlong`: along each map to a point over `K` there is one evaluation.
* `existsUnique_map`, `exists_isEvaluationAlong`: each map from `H₀` to `K` is evaluation along
  exactly one map of animated algebras, and along some map out of any dg point.
* `isEvaluationAlong_comp`, `isEvaluationAlong_constantEdge`, `exists_algEquiv`: composites with
  maps of dg points and of the values; isomorphisms.
* `existsUnique_map_zeroLocus`: the points of a derived zero locus are the solutions of its
  equations, and evaluation at a solution takes a polynomial to its value there.
* `exists_forall_eq_doublePoint`: the double point has one point with values in a reduced algebra.
* `isEvaluationAlong_evaluationEdge_iff`, `not_isEvaluationAlong_evaluationEdge`: along the edge of
  a map `f` from a polynomial algebra, evaluation is `f`, and no other map is one.
* `nonempty_algEquiv_of_isEvaluationAlong`: there is none along a map to a point over another
  algebra.
-/

namespace DerivedGeometry.PointEvaluationSanity

universe u

open CategoryTheory Simplicial Opposite SSet CommDGAlgCat
open DerivedGeometry.Prestack DerivedGeometry.PointEvaluation
open LanglandsSpectral (constantVertex isEvaluationAlong_iff)

noncomputable section

variable {k : Type u} [CommRing k]

/-- Every map of points of a prestack is the class of an edge. -/
theorem exists_edge (Y : Prestack k) {x y : Y.points _⦋0⦌} (a : hoObj x ⟶ hoObj y) :
    ∃ g : SSet.Edge x y, SSet.Truncated.HomotopyCategory.homMk g.toTruncated = a :=
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  InfinityCat.TwoCells.exists_homMk_eq a

/-- A map of algebras read through identifications of its ends. -/
theorem exists_algHom {A : Type u} [CommRing A] [Algebra k A] {R S K : CommAlgCat.{u} k}
    (e : A ≃ₐ[k] R) (M : R ⟶ S) (c : K ≃ₐ[k] S) :
    ∃ θ : A →ₐ[k] K, ∀ z, M.hom (e z) = c (θ z) :=
  ⟨c.symm.toAlgHom.comp (M.hom.comp e.toAlgHom), fun _ => (c.apply_symm_apply _).symm⟩

variable [Algebra ℚ k] {K K' : CommAlgCat.{u} k} {Y : Prestack k}
  {v w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {σ σ' : Y.points _⦋0⦌}

/-- **Evaluation is the map on `π₀`**: the rings of the points are a functor on the homotopy
category of points, and evaluation along `a` is the map of rings of `a`, read from `H₀` to `K`. -/
theorem isEvaluationAlong_iff_map (hσ : Y.proj.app _ σ = constantVertex K)
    {a : hoObj w.1.1 ⟶ hoObj σ}
    {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →ₐ[k] K} :
    dgPoints.IsEvaluationAlong a θ ↔ ∀ z,
      ((pointRingFunctor (animatedAlgebras.piZero k) Y.proj).map a).hom
        (dgPoints.pointRingEquiv w z) = constantEquiv hσ (θ z) :=
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  isEvaluationAlong_iff hσ

/-- There is evaluation only along maps to points over the constant simplicial algebra of `K`. -/
theorem proj_eq_constantVertex {a : hoObj w.1.1 ⟶ hoObj σ}
    {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →ₐ[k] K}
    (h : dgPoints.IsEvaluationAlong a θ) : Y.proj.app _ σ = constantVertex K :=
  h.fst

/-- Evaluation along the class of an edge is read through that edge. -/
theorem isEvaluationAlong_homMk_iff (hσ : Y.proj.app _ σ = constantVertex K)
    (g : SSet.Edge w.1.1 σ)
    {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →ₐ[k] K} :
    dgPoints.IsEvaluationAlong (SSet.Truncated.HomotopyCategory.homMk g.toTruncated) θ ↔
      ∀ x, (pointMap (animatedAlgebras.piZero k) Y.proj g).hom (dgPoints.cycleComponent w x) =
        Prestack.constantComponent hσ (θ (CommDGAlgCat.toZeroHomology _ x)) := by
  have hg : ∀ z, ((pointRingFunctor (animatedAlgebras.piZero k) Y.proj).map
      (SSet.Truncated.HomotopyCategory.homMk g.toTruncated)).hom z =
        (pointMap (animatedAlgebras.piZero k) Y.proj g).hom z := fun z =>
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (pointRingFunctor_map_homMk _ _ g)) z
  exact ⟨fun ⟨_, h⟩ x => (hg _).symm.trans (h x), fun h => ⟨hσ, fun x => (hg _).trans (h x)⟩⟩

/-- Along each map to a point over `K` there is exactly one evaluation. -/
theorem existsUnique_isEvaluationAlong (hσ : Y.proj.app _ σ = constantVertex K)
    (a : hoObj w.1.1 ⟶ hoObj σ) :
    ∃! θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →ₐ[k] K,
      dgPoints.IsEvaluationAlong a θ := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  obtain ⟨e, rfl⟩ := exists_edge Y a
  obtain ⟨θ, hθ⟩ := exists_algHom (dgPoints.pointRingEquiv w)
    (pointMap (animatedAlgebras.piZero k) Y.proj e) (constantEquiv hσ)
  have h := (isEvaluationAlong_homMk_iff (θ := θ) hσ e).2 fun x =>
    (congrArg (pointMap (animatedAlgebras.piZero k) Y.proj e).hom
      (dgPoints.pointRingEquiv_toZeroHomology w x).symm).trans
        ((hθ _).trans (constantEquiv_apply hσ _))
  exact ⟨θ, h, fun _ h' => LanglandsSpectral.eq_of_isEvaluationAlong h' h⟩

/-- **Maps to an ordinary algebra** are maps out of `H₀`: each of these is evaluation along exactly
one map of animated algebras. -/
theorem existsUnique_map (w : (dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌)
    (θ : zeroHomology (algebraOf ((dgPoints.algebra (Prestack.point k)).app _ w)).1 →ₐ[k] K) :
    ∃! a : hoObj w.1.1 ⟶ hoObj (X := (Prestack.point k).points) (constantVertex K),
      dgPoints.IsEvaluationAlong a θ := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations (Prestack.point k).property
  have hσ : (Prestack.point k).proj.app _ (constantVertex K) = constantVertex K := rfl
  obtain ⟨M, hM, -⟩ := LanglandsSpectral.exists_hom_of_algEquiv (dgPoints.pointRingEquiv w) θ
    (constantEquiv hσ)
  obtain ⟨β, hβ⟩ := LanglandsSpectral.exists_edgeMap_eq_constant (a := w.1.1) hσ M
  have hβθ : dgPoints.IsEvaluationAlong (SSet.edgeClass (X := (Prestack.point k).points) β) θ :=
    (isEvaluationAlong_iff hσ).2 fun z => Eq.trans (congrArg
      (fun f : pointRing (animatedAlgebras.piZero k) (Prestack.point k).proj w.1.1 ⟶
          pointRing (animatedAlgebras.piZero k) (Prestack.point k).proj (constantVertex K) =>
        f.hom (dgPoints.pointRingEquiv w z))
      ((LanglandsSpectral.map_edgeClass_eq β).trans hβ)) (hM z)
  refine ⟨SSet.edgeClass β, hβθ, fun a' h => ?_⟩
  obtain ⟨e, rfl⟩ := exists_edge _ a'
  exact LanglandsSpectral.edgeClass_eq_of_piZero hσ e β
    ((LanglandsSpectral.map_edgeClass_eq e).symm.trans
      ((LanglandsSpectral.map_eq_of_isEvaluationAlong h hβθ).trans
        (LanglandsSpectral.map_edgeClass_eq β)))

/-- A map of the algebra under a point lifts to the point. -/
theorem exists_isEvaluationAlong_of_edge
    {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →ₐ[k] K}
    {b : (animatedAlgebras k) _⦋0⦌} (hb : b = constantVertex K)
    (g : SSet.Edge (Y.proj.app _ w.1.1) b)
    (hg : ∀ x, (pointMap (animatedAlgebras.piZero k) (Prestack.point k).proj g).hom
      (dgPoints.cycleComponent w x) = Prestack.constantComponent (Y := Prestack.point k) hb
        (θ (CommDGAlgCat.toZeroHomology _ x))) :
    ∃ (σ : Y.points _⦋0⦌) (a : hoObj w.1.1 ⟶ hoObj σ), dgPoints.IsEvaluationAlong a θ := by
  obtain ⟨σ, e, rfl, he⟩ := Y.property.exists_edge_lift w.1.1 g
  obtain rfl : e.map Y.proj = g := SSet.Edge.ext he
  exact ⟨σ, SSet.edgeClass e, (isEvaluationAlong_homMk_iff hb e).2 hg⟩

/-- Every map from `H₀` of the algebra of a dg point to `K` is evaluation along a map to a point
over `K`, the point under the dg point pushed forward to `K`. -/
theorem exists_isEvaluationAlong (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →ₐ[k] K) :
    ∃ (σ : Y.points _⦋0⦌) (a : hoObj w.1.1 ⟶ hoObj σ), dgPoints.IsEvaluationAlong a θ := by
  obtain ⟨a, ha, -⟩ := existsUnique_map
    (⟨(Y.proj.app _ w.1.1, w.1.2), w.2⟩ : (dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌) θ
  obtain ⟨g, rfl⟩ := exists_edge _ a
  exact exists_isEvaluationAlong_of_edge rfl g ((isEvaluationAlong_homMk_iff rfl g).1 ha)

/-- After a map of dg points, evaluation is composed with its map on `H₀`. -/
theorem isEvaluationAlong_comp {a : hoObj w.1.1 ⟶ hoObj σ}
    {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →ₐ[k] K}
    (h : dgPoints.IsEvaluationAlong a θ)
    {f : (algebraOf ((dgPoints.algebra Y).app _ v)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ w)).1}
    (E : SSet.Edge (X := (dgPoints Y : SSet.{u + 1})) v w)
    (hE : (dgPoints.algebra Y).app _ E.edge = (algebraEdge f).edge) :
    dgPoints.IsEvaluationAlong (SSet.edgeClass (E.map (dgPoints.point Y)) ≫ a)
      (θ.comp (zeroHomologyMap f)) :=
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  LanglandsSpectral.isEvaluationAlong_comp_edge h E hE

/-- Before an edge of points over the map of constants of `γ`, evaluation is composed with `γ`. -/
theorem isEvaluationAlong_constantEdge (hσ' : Y.proj.app _ σ' = constantVertex K')
    (r : SSet.Edge σ σ') (γ : K ⟶ K')
    (hr : Y.proj.app _ r.edge = (animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋1⦌)
      (ComposableArrows.mk₁ ((Functor.const SimplexCategoryᵒᵖ).map γ)))
    {a : hoObj w.1.1 ⟶ hoObj σ}
    {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →ₐ[k] K}
    (h : dgPoints.IsEvaluationAlong a θ) :
    dgPoints.IsEvaluationAlong (a ≫ SSet.edgeClass r) (γ.hom.comp θ) :=
  LanglandsSpectral.isEvaluationAlong_comp_constantEdge hσ' r γ hr h

/-- Along an isomorphism, evaluation identifies `H₀` with `K`. -/
theorem exists_algEquiv (hσ : Y.proj.app _ σ = constantVertex K) (a : hoObj w.1.1 ≅ hoObj σ) :
    ∃ e : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 ≃ₐ[k] K,
      dgPoints.IsEvaluationAlong a.hom e.toAlgHom :=
  dgPoints.exists_isEvaluationAlong_equiv hσ a

/-- There is no evaluation in `K` along a map to a point over an algebra that is not `K`. -/
theorem nonempty_algEquiv_of_isEvaluationAlong (hσ : Y.proj.app _ σ = constantVertex K')
    {a : hoObj w.1.1 ⟶ hoObj σ}
    {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →ₐ[k] K}
    (h : dgPoints.IsEvaluationAlong a θ) : Nonempty (K ≃ₐ[k] K') :=
  ⟨(constantEquiv h.choose).trans (constantEquiv hσ).symm⟩

section ZeroLocus

open MvPolynomial

variable {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) k)

/-- The derived zero locus of the polynomials `f`, as a dg point of the point. -/
def zeroLocus : (dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌ :=
  let A : {R : CommDGAlgCat.{u} k // IsSemifree R} := ⟨Koszul.algebra f,
    (Koszul.equationCells f).isSemifree_total
      ((Koszul.variableCells k n).isSemifree_total (isSemifree_groundAlgebra k))⟩
  ⟨((toAnimated k).app _ (algebraVertex A), algebraVertex A), rfl⟩

/-- The class of a polynomial in `H₀` of the zero locus. -/
def polynomialClass : MvPolynomial (Fin n) k →ₐ[k]
    zeroHomology (algebraOf ((dgPoints.algebra (Prestack.point k)).app _ (zeroLocus f))).1 :=
  Presentation.classMap (Koszul.coordinate f)

/-- A map from `H₀` takes the class of a polynomial to its value at a solution of the equations. -/
theorem exists_solution (θ : zeroHomology (algebraOf
      ((dgPoints.algebra (Prestack.point k)).app _ (zeroLocus f))).1 →ₐ[k] K) :
    ∃ c : Fin n → K, (∀ j, aeval c (f j) = 0) ∧ ∀ p, θ (polynomialClass f p) = aeval c p := by
  have h : ∀ p, θ (polynomialClass f p) = aeval (fun i => θ (polynomialClass f (X i))) p := fun p =>
    DFunLike.congr_fun (MvPolynomial.aeval_unique (θ.comp (polynomialClass f))) p
  have h0 : ∀ j, polynomialClass f (f j) = 0 := fun j =>
    RingHom.mem_ker.1 ((Koszul.ker_classMap f).symm ▸ Ideal.subset_span (Set.mem_range_self j))
  exact ⟨_, fun j => by rw [← h, h0, map_zero], h⟩

/-- **Points of a derived zero locus**: for each solution of the equations in `K` there is exactly
one map along which evaluation takes the class of a polynomial to its value at the solution. -/
theorem existsUnique_map_zeroLocus (c : Fin n → K) (hc : ∀ j, aeval c (f j) = 0) :
    ∃! a : hoObj (zeroLocus f).1.1 ⟶ hoObj (X := (Prestack.point k).points) (constantVertex K),
      ∃ θ, dgPoints.IsEvaluationAlong a θ ∧ ∀ p, θ (polynomialClass f p) = aeval c p := by
  have hsurj : Function.Surjective (polynomialClass f) := Koszul.classMap_surjective f
  have hle : RingHom.ker (polynomialClass f) ≤
      RingHom.ker (aeval c : MvPolynomial (Fin n) k →ₐ[k] K) :=
    (Koszul.ker_classMap f).le.trans (Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hc j))
  have hθ := AlgHom.liftOfSurjective_apply (polynomialClass f) hsurj (aeval c) hle
  obtain ⟨a, ha, huniq⟩ := existsUnique_map (zeroLocus f) (AlgHom.liftOfSurjective _ hsurj _ hle)
  refine ⟨a, ⟨_, ha, hθ⟩, ?_⟩
  rintro a' ⟨θ', ha', hθ'⟩
  have h : θ' = AlgHom.liftOfSurjective _ hsurj _ hle := AlgHom.ext fun z => by
    obtain ⟨p, rfl⟩ := hsurj z
    exact (hθ' p).trans (hθ p).symm
  exact huniq a' (h ▸ ha')

/-- **The double point** `x² = 0` has exactly one point with values in a reduced algebra, and
evaluation there takes a polynomial to its value at the origin. -/
theorem exists_forall_eq_doublePoint [IsReduced K] :
    ∃ a : hoObj (zeroLocus fun _ : Fin 1 => (X 0 ^ 2 : MvPolynomial (Fin 1) k)).1.1 ⟶
        hoObj (X := (Prestack.point k).points) (constantVertex K),
      (∀ a', a' = a) ∧ ∃ θ, dgPoints.IsEvaluationAlong a θ ∧
        ∀ p, θ (polynomialClass _ p) = aeval (fun _ => (0 : K)) p := by
  obtain ⟨a, ha, huniq⟩ := existsUnique_map_zeroLocus
    (fun _ : Fin 1 => (X 0 ^ 2 : MvPolynomial (Fin 1) k)) (fun _ => (0 : K)) (by simp)
  refine ⟨a, fun a' => ?_, ha⟩
  obtain ⟨θ, hθ, -⟩ := existsUnique_isEvaluationAlong (K := K) (Y := Prestack.point k) rfl a'
  obtain ⟨c, hc, hp⟩ := exists_solution _ θ
  have h0 : c = fun _ => 0 := funext fun i => by
    have := hc 0
    rw [map_pow, aeval_X] at this
    rw [Subsingleton.elim i 0, pow_eq_zero_iff two_ne_zero |>.1 this]
  exact huniq a' ⟨θ, hθ, h0 ▸ hp⟩

end ZeroLocus

section Polynomials

variable (a : PolynomialAlgebraCat k) (f : a.Ring →ₐ[k] K)

/-- Along the edge of a map from a polynomial algebra, evaluation is that map. -/
theorem isEvaluationAlong_evaluationEdge_iff
    (θ : zeroHomology (algebraOf ((dgPoints.algebra (Prestack.point k)).app _
      (polynomialPoint a))).1 →ₐ[k] K) :
    dgPoints.IsEvaluationAlong
        (SSet.Truncated.HomotopyCategory.homMk (evaluationEdge a f).toTruncated) θ ↔
      ∀ x, θ (CommDGAlgCat.toZeroHomology _ x) = f (show a.Ring from x.1) := by
  have hf : ∀ x, (pointMap (animatedAlgebras.piZero k) (Prestack.point k).proj
      (evaluationEdge a f)).hom (dgPoints.cycleComponent (polynomialPoint a) x) =
        Prestack.constantComponent (Y := Prestack.point k) rfl (f (show a.Ring from x.1)) :=
    fun x => eq_of_heq ((pointMap_evaluationEdge a f x).trans (cast_heq _ _).symm)
  refine ⟨fun h x => ?_, fun h => ?_⟩
  · exact (bijective_constantComponent (Y := Prestack.point k) rfl).1
      (((isEvaluationAlong_homMk_iff rfl (evaluationEdge a f)).1 h x).symm.trans (hf x))
  · refine (isEvaluationAlong_homMk_iff rfl (evaluationEdge a f)).2 fun x => ?_
    rw [h]
    exact hf x

/-- Example: the value of a map is evaluation along its edge. -/
theorem isEvaluationAlong_evaluationHom :
    dgPoints.IsEvaluationAlong
      (SSet.Truncated.HomotopyCategory.homMk (evaluationEdge a f).toTruncated)
      (evaluationHom a f) :=
  (isEvaluationAlong_evaluationEdge_iff a f _).2 fun _ => rfl

/-- Non-example: the values of another map are no evaluation along the edge of `f`. -/
theorem not_isEvaluationAlong_evaluationEdge (f' : a.Ring →ₐ[k] K) (h : f ≠ f') :
    ¬ dgPoints.IsEvaluationAlong
      (SSet.Truncated.HomotopyCategory.homMk (evaluationEdge a f).toTruncated)
      (evaluationHom a f') := fun he =>
  h (AlgHom.ext fun x => ((isEvaluationAlong_evaluationEdge_iff a f _).1 he
    ⟨x, mem_degreeZeroDeg_zero x, rfl⟩).symm)

end Polynomials

end

end DerivedGeometry.PointEvaluationSanity
