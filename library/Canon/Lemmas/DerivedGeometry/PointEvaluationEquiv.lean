import Canon.DerivedGeometry.PointEvaluation
import Canon.Lemmas.DerivedGeometry.PointEvaluation
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartPointArrows
import Canon.Lemmas.DerivedGeometry.SmoothDescent.DGPointRing

/-!
# Evaluation along isomorphisms of points

At a point over the constant simplicial algebra of an algebra `K` the ring of the point is `K`,
so along an isomorphism from the point under a dg point to such a point there is an evaluation,
and it identifies `H₀` of the dg algebra with `K`.

## Main results

* `DerivedGeometry.Prestack.constantEquiv`: the ring of a point over `K` is `K`;
* `DerivedGeometry.Prestack.dgPoints.evaluationEquiv`: `H₀` is `K` along an isomorphism;
* `DerivedGeometry.Prestack.dgPoints.isEvaluationAlong_evaluationEquiv`: it is evaluation.
-/

universe u

open CategoryTheory SSet Simplicial Opposite CommDGAlgCat
open DerivedGeometry.PointEvaluation

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {K : CommAlgCat.{u} k}

/-- An element of a polynomial algebra, as a cycle of its dg algebra. -/
def polynomialCycle (a : PolynomialAlgebraCat k) (x : a.Ring) :
    zeroCycles (algebraOf ((dgPoints.algebra (point k)).app _ (polynomialPoint a))).1 :=
  ⟨x, mem_degreeZeroDeg_zero x, rfl⟩

omit [Algebra ℚ k] in
/-- The map of rings of an edge depends on the edge alone. -/
theorem pointMap_hom_congr {B X : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k)) (q : X ⟶ B)
    {x x' y : X _⦋0⦌} (hx : x = x') {e : SSet.Edge x y} {e' : SSet.Edge x' y}
    (he : e.edge = e'.edge) {z : pointRing π q x} {z' : pointRing π q x'} (hz : z ≍ z') :
    (pointMap π q e).hom z = (pointMap π q e').hom z' := by
  subst hx hz
  rw [SSet.Edge.ext he]

/-- Along the edge of `f` the component of an element goes to the constant at its value. -/
theorem pointMap_polynomialCycle (a : PolynomialAlgebraCat k) (f : a.Ring →ₐ[k] K) (x : a.Ring) :
    (pointMap (animatedAlgebras.piZero k) (point k).proj
        (x := (dgPoints.point (point k)).app _ (polynomialPoint a)) (evaluationEdge a f)).hom
        (dgPoints.pointRingEquiv (polynomialPoint a) (toZeroHomology _ (polynomialCycle a x))) =
      constantComponent (Y := point k) (K := K) rfl (f x) := by
  rw [dgPoints.pointRingEquiv_toZeroHomology]
  refine Eq.trans ?_ (eq_of_heq
    ((pointMap_evaluationEdge a f (polynomialCycle a x)).trans (cast_heq _ _).symm))
  exact pointMap_hom_congr _ _ (x := (dgPoints.point (point k)).app _ (polynomialPoint a))
    (x' := (polynomialPoint a).1.1) rfl (e := evaluationEdge a f) (e' := evaluationEdge a f) rfl
    HEq.rfl

omit [Algebra ℚ k] in
/-- A function out of `K` which is a map of algebras after every map from polynomials to `K` is
a map of algebras. -/
theorem exists_algHom_of_polynomial {P : Type u} [CommRing P] [Algebra k P] (c : K → P)
    (h : ∀ (a : PolynomialAlgebraCat k) (f : a.Ring →ₐ[k] K),
      ∃ g : a.Ring →ₐ[k] P, ∀ x, g x = c (f x)) : ∃ φ : K →ₐ[k] P, ⇑φ = c := by
  obtain ⟨g₀, hg₀⟩ := h ⟨0⟩ (MvPolynomial.aeval Fin.elim0)
  refine ⟨AlgHom.mk ⟨⟨⟨c, ?_⟩, fun b d => ?_⟩, ?_, fun b d => ?_⟩ (fun r => ?_), rfl⟩
  · simpa using (hg₀ 1).symm
  · obtain ⟨g, hg⟩ := h ⟨2⟩ (MvPolynomial.aeval ![b, d])
    simpa [hg] using map_mul g (MvPolynomial.X (0 : Fin 2)) (MvPolynomial.X (1 : Fin 2))
  · simpa using (hg₀ 0).symm
  · obtain ⟨g, hg⟩ := h ⟨2⟩ (MvPolynomial.aeval ![b, d])
    simpa [hg] using map_add g (MvPolynomial.X (0 : Fin 2)) (MvPolynomial.X (1 : Fin 2))
  · simpa using (hg₀ (MvPolynomial.C r)).symm.trans (g₀.commutes r)

/-- The elements of a polynomial algebra as cycles, as a map of algebras. -/
def polynomialAlgebraCycleHom (a : PolynomialAlgebraCat k) :
    a.Ring →ₐ[k]
      zeroCycles (algebraOf ((dgPoints.algebra (point k)).app _ (polynomialPoint a))).1 where
  toFun := polynomialCycle a
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  commutes' _ := Subtype.ext rfl

omit [Algebra ℚ k] in
/-- A composite of maps of algebras is given by the composite of their values. -/
theorem exists_algHom_eq_comp {A C : Type u} [CommRing A] [CommRing C] [Algebra k A] [Algebra k C]
    {D E : CommAlgCat.{u} k} (f : A →ₐ[k] C) (e : C ≃ₐ[k] D) (h : D ⟶ E) {c : A → E}
    (hc : ∀ x, ∃ y, f x = y ∧ h.hom (e y) = c x) : ∃ φ : A →ₐ[k] E, ∀ x, φ x = c x :=
  ⟨(h.hom.comp e.toAlgHom).comp f, fun x =>
    have ⟨_, hy, hx⟩ := hc x
    (congrArg (fun y => h.hom (e y)) hy).trans hx⟩

/-- The constant component, as a map of algebras to the ring of the point of the point. -/
theorem exists_constantHom (K : CommAlgCat.{u} k) :
    ∃ φ : K →ₐ[k] pointRing (animatedAlgebras.piZero k) (point k).proj
        ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌)
          (ComposableArrows.mk₀ ((Functor.const SimplexCategoryᵒᵖ).obj K))),
      ⇑φ = constantComponent (Y := point k) rfl :=
  exists_algHom_of_polynomial _ fun a f =>
    exists_algHom_eq_comp ((toZeroHomology _).comp (polynomialAlgebraCycleHom a)) _ _
      fun x => ⟨toZeroHomology _ (polynomialCycle a x), rfl, pointMap_polynomialCycle a f x⟩

omit [Algebra ℚ k] in
/-- Every component of the constant simplicial algebra is a constant one. -/
theorem bijective_constantComponent {Y : Prestack k} {σ : Y.points _⦋0⦌}
    (hσ : Y.proj.app _ σ = (animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ ((Functor.const SimplexCategoryᵒᵖ).obj K))) :
    Function.Bijective (constantComponent (K := K) hσ) := by
  refine (cast_bijective _).comp ⟨injective_mk_constant K, fun z => ?_⟩
  induction z using π₀.rec with
  | mk v => exact ⟨(show Fin 1 → K from v) 0, congrArg π₀.mk (funext fun i : Fin 1 =>
      congrArg (show Fin 1 → K from v) (Subsingleton.elim 0 i))⟩

/-- The ring of a point over the constant simplicial algebra of `K` is `K`. -/
def constantEquiv {Y : Prestack k} {σ : Y.points _⦋0⦌}
    (hσ : Y.proj.app _ σ = (animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ ((Functor.const SimplexCategoryᵒᵖ).obj K))) :
    K ≃ₐ[k] pointRing (animatedAlgebras.piZero k) Y.proj σ :=
  (AlgEquiv.ofBijective (exists_constantHom K).choose
    ((exists_constantHom K).choose_spec.symm ▸
      bijective_constantComponent (Y := point k) rfl)).trans
    (CommAlgCat.algEquivOfIso (eqToIso
      (congrArg (fun z => nerveEquiv ((animatedAlgebras.piZero k).app (op ⦋0⦌) z)) hσ.symm)))

/-- It sends an element to its constant component. -/
theorem constantEquiv_apply {Y : Prestack k} {σ : Y.points _⦋0⦌}
    (hσ : Y.proj.app _ σ = (animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ ((Functor.const SimplexCategoryᵒᵖ).obj K))) (c : K) :
    constantEquiv hσ c = constantComponent hσ c :=
  eq_of_heq (((trans_algEquivOfEq_heq _ _ _).trans
    ((heq_of_eq (congrFun (exists_constantHom K).choose_spec c)).trans (cast_heq _ _))).trans
      (cast_heq _ _).symm)

/-- Isomorphic objects of the homotopy category of points have isomorphic rings. -/
def ringEquivOfHoIso {B X : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k)) (q : X ⟶ B)
    {y z : X _⦋0⦌} (a : SSet.hoObj y ≅ SSet.hoObj z) :
    pointRing π q y ≃ₐ[k] pointRing π q z :=
  CommAlgCat.algEquivOfIso ((pointRingFunctor π q).mapIso a)

omit [Algebra ℚ k] in
theorem evaluation_aux {A R S T : Type u} [CommRing A] [CommRing R] [CommRing S] [CommRing T]
    [Algebra k A] [Algebra k R] [Algebra k S] [Algebra k T] (e₁ : A ≃ₐ[k] R) (e₂ : R ≃ₐ[k] S)
    (e₃ : T ≃ₐ[k] S) (z : A) (r : R) (hr : e₁ z = r) (s : S) (hs : e₂ r = s) :
    e₃ (((e₁.trans e₂).trans e₃.symm).toAlgHom z) = s :=
  (e₃.apply_symm_apply _).trans ((congrArg e₂ hr).trans hs)

variable {Y : Prestack k} {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {σ : Y.points _⦋0⦌}
  (hσ : Y.proj.app _ σ = (animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌)
    (ComposableArrows.mk₀ ((Functor.const SimplexCategoryᵒᵖ).obj K)))
  (a : SSet.hoObj w.1.1 ≅ SSet.hoObj σ)

/-- Along an isomorphism to a point over `K`, `H₀` of the dg algebra is `K`. -/
def dgPoints.evaluationEquiv :
    zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 ≃ₐ[k] K :=
  ((dgPoints.pointRingEquiv w).trans
    (ringEquivOfHoIso (animatedAlgebras.piZero k) Y.proj a)).trans (constantEquiv hσ).symm

/-- It is evaluation along the isomorphism. -/
theorem dgPoints.isEvaluationAlong_evaluationEquiv :
    dgPoints.IsEvaluationAlong a.hom (dgPoints.evaluationEquiv hσ a).toAlgHom := by
  refine ⟨hσ, fun x => ?_⟩
  rw [← constantEquiv_apply hσ]
  exact (evaluation_aux (dgPoints.pointRingEquiv w) (ringEquivOfHoIso _ _ a) (constantEquiv hσ)
    (toZeroHomology _ x) _ (dgPoints.pointRingEquiv_toZeroHomology w x) _ rfl).symm

/-- Along any isomorphism to a point over `K` there is an evaluation which identifies `H₀` of
the dg algebra with `K`. -/
theorem dgPoints.exists_isEvaluationAlong_equiv (hσ : Y.proj.app _ σ =
      (animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ ((Functor.const SimplexCategoryᵒᵖ).obj K)))
    (a : SSet.hoObj w.1.1 ≅ SSet.hoObj σ) :
    ∃ e : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 ≃ₐ[k] K,
      dgPoints.IsEvaluationAlong a.hom e.toAlgHom :=
  ⟨_, dgPoints.isEvaluationAlong_evaluationEquiv hσ a⟩

end DerivedGeometry.Prestack

end
