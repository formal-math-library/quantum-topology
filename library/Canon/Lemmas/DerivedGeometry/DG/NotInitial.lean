import Canon.Lemmas.DerivedGeometry.EtaleLift.AnimatedLift
import Canon.Lemmas.DerivedGeometry.ReducedPoints.KoszulDiscrete
import Canon.Lemmas.InfinityCat.LeftClasses.Basic

/-!
# An object over the affine line is not initial

Maps of dg algebras whose edges are homotopic agree on `H₀`.  So an object of an infinity-category
over the dg algebras is not strongly initial when the two endomorphisms `x ↦ x` and `x ↦ 0` of the
polynomials in one variable lift to it.

## Main results

* `DerivedGeometry.homologyZeroMap_eq_of_compStruct`: homotopic maps agree on `H₀`.
* `DerivedGeometry.not_isStronglyInitial_of_lineScale`: the criterion.
-/

universe u

open CategoryTheory Simplicial SSet CommDGAlgCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Maps of dg algebras with homotopic edges agree on `H₀`. -/
theorem homologyZeroMap_eq_of_compStruct [Algebra ℚ k]
    {R E : {R : CommDGAlgCat.{u} k // IsSemifree R}} {F G : R.1 ⟶ E.1}
    (s : Edge.CompStruct (algebraEdge F) (Edge.id (algebraVertex E)) (algebraEdge G)) :
    homologyZeroMap F = homologyZeroMap G := by
  have h := nerve.homEquiv_comp ((s.map (toAnimated k)).map (animatedAlgebras.piZero k))
  rw [Edge.map_id, Edge.map_id] at h
  replace h := ((congrArg (_ ≫ ·) (nerve.homEquiv_id _)).trans (Category.comp_id _)).symm.trans h
  refine RingHom.ext fun c => (animatedAlgebras.vertexPiZeroEquiv E).injective ?_
  exact (animatedAlgebras.homEquiv_algebraEdge_toAnimated F c).symm.trans
    ((congrArg (fun f => f.hom (animatedAlgebras.vertexPiZeroEquiv R c)) h).trans
      (animatedAlgebras.homEquiv_algebraEdge_toAnimated G c))

variable (k) in
/-- The endomorphism `x ↦ c x` of the polynomials in one variable, as a map of dg algebras. -/
noncomputable def lineScale (c : k) :
    (polynomialDGAlgebra k 1).1 ⟶ (polynomialDGAlgebra k 1).1 :=
  ofAlgebraMap (MvPolynomial.aeval fun i => MvPolynomial.C c * MvPolynomial.X i)

/-- Multiplication by zero and by one differ on `H₀`. -/
theorem homologyZeroMap_lineScale_ne [Nontrivial k] :
    homologyZeroMap (lineScale k 0) ≠ homologyZeroMap (lineScale k 1) := by
  intro h
  let x : zeroCycles (polynomialDGAlgebra k 1).1 :=
    ⟨MvPolynomial.X 0, mem_degreeZeroDeg_zero _, rfl⟩
  have h' := RingHom.congr_fun h (zeroCycleClass (polynomialDGAlgebra k 1).1 x)
  rw [homologyZeroMap_zeroCycleClass, homologyZeroMap_zeroCycleClass, ← sub_eq_zero, ← map_sub,
    zeroCycleClass_eq_zero_iff] at h'
  obtain ⟨b, -, hb⟩ := h'
  have hv : ∀ c : k, (zeroCyclesMap (lineScale k c) x).1 =
      (MvPolynomial.C c * MvPolynomial.X 0 : MvPolynomial (Fin 1) k) :=
    fun c => MvPolynomial.aeval_X _ 0
  have hd : (0 : MvPolynomial (Fin 1) k) =
      MvPolynomial.C 0 * MvPolynomial.X 0 - MvPolynomial.C 1 * MvPolynomial.X 0 :=
    hb.trans (congrArg₂ (· - ·) (hv 0) (hv 1))
  rw [map_zero, zero_mul, map_one, one_mul, zero_sub, eq_comm, neg_eq_zero] at hd
  exact MvPolynomial.X_ne_zero 0 hd

/-- An object over the polynomials in one variable with endomorphisms over `x ↦ x` and `x ↦ 0` is
not strongly initial. -/
theorem not_isStronglyInitial_of_lineScale [Algebra ℚ k] [Nontrivial k] {X : SSet.{u + 1}}
    (p : X ⟶ DGAlgebra k) {y : X _⦋0⦌}
    (h : ∀ c : k, ∃ e : Edge y y, p.app _ e.edge = (algebraEdge (lineScale k c)).edge) :
    ¬ InfinityCat.IsStronglyInitial y := by
  intro hy
  obtain ⟨e₀, h₀⟩ := h 0
  obtain ⟨e₁, h₁⟩ := h 1
  obtain ⟨s⟩ := InfinityCat.LeftClass.nonempty_compStruct_id hy e₀ e₁
  have s' := s.map p
  rw [Edge.map_id] at s'
  have key : ∀ (v : (DGAlgebra k) _⦋0⦌) (a b : Edge v v),
      v = algebraVertex (polynomialDGAlgebra k 1) →
        a.edge = (algebraEdge (lineScale k 0)).edge → b.edge = (algebraEdge (lineScale k 1)).edge →
        Edge.CompStruct a (Edge.id v) b → False := by
    rintro v a b rfl ha hb t
    obtain rfl : a = algebraEdge (lineScale k 0) := Edge.ext ha
    obtain rfl : b = algebraEdge (lineScale k 1) := Edge.ext hb
    exact homologyZeroMap_lineScale_ne (homologyZeroMap_eq_of_compStruct t)
  refine key _ (e₀.map p) (e₁.map p) ?_ h₀ h₁ s'
  exact (e₀.map p).src_eq.symm.trans ((congrArg ((DGAlgebra k).δ 1) h₀).trans
    (algebraEdge (lineScale k 0)).src_eq)

end DerivedGeometry
