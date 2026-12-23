/-
The functor of points of the scheme of solutions of polynomial equations.
-/
import Canon.AlgebraicGeometry.Scheme.FunctorOfPoints
import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# Points of an affine scheme as solutions of equations

Polynomials `f i` over a ring `k` define the scheme `Spec k[x] / (f i)` over `Spec k`.  Its functor
of points has the values expected of a variety: the points in a `k`-algebra `R` are the solutions of
the equations `f i = 0` in `R`.

* `AlgebraicGeometry.Scheme.exists_functorOfPointsOver_equiv_solutions`.
-/

universe u

open CategoryTheory Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {k : CommRingCat.{u}} {σ ι : Type u}

/-- Algebra maps out of a quotient of a polynomial ring are solutions of equations. -/
def solutionsEquiv (f : ι → MvPolynomial σ k) (R : Type u) [CommRing R] [Algebra k R] :
    (MvPolynomial σ k ⧸ Ideal.span (Set.range f) →ₐ[k] R) ≃
      {x : σ → R // ∀ i, MvPolynomial.aeval x (f i) = 0} where
  toFun φ := ⟨fun j => φ (Ideal.Quotient.mk _ (.X j)), fun i => by
    have h : MvPolynomial.aeval (fun j => φ (Ideal.Quotient.mk _ (.X j))) =
        φ.comp (Ideal.Quotient.mkₐ k (Ideal.span (Set.range f))) :=
      MvPolynomial.algHom_ext fun j => by simp
    have h' : Ideal.Quotient.mk (Ideal.span (Set.range f)) (f i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩)
    rw [h, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, h', map_zero]⟩
  invFun x := Ideal.Quotient.liftₐ _ (MvPolynomial.aeval x.1) fun a ha => by
    have h : Ideal.span (Set.range f) ≤ RingHom.ker (MvPolynomial.aeval x.1 : _ →ₐ[k] R) :=
      Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact x.2 i)
    exact h ha
  left_inv φ := Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun j =>
    MvPolynomial.aeval_X (fun j => φ (Ideal.Quotient.mk _ (.X j))) j)
  right_inv x := Subtype.ext (funext fun j => MvPolynomial.aeval_X x.1 j)

/-- **The points of an affine scheme are the solutions of its equations.**  Let `X` be the scheme
over `Spec k` defined by the polynomials `f i`.  Then the value of the functor of points of `X` at
each `k`-algebra `R` is the set of the solutions of the equations `f i = 0` in `R`, naturally in
`R`. -/
theorem exists_functorOfPointsOver_equiv_solutions (f : ι → MvPolynomial σ k) :
    ∃ e : ∀ R : CommAlgCat.{u} k, (functorOfPointsOver ((algSpec k).obj
        (op (.of k (MvPolynomial σ k ⧸ Ideal.span (Set.range f)))))).obj
          (op ((algSpec k).obj (op R))) ≃ {x : σ → R // ∀ i, MvPolynomial.aeval x (f i) = 0},
      ∀ (R S : CommAlgCat.{u} k) (φ : R ⟶ S) a j,
        (e S ((functorOfPointsOver _).map ((algSpec k).map φ.op).op a)).1 j =
          φ.hom ((e R a).1 j) := by
  refine ⟨fun R => algSpec.fullyFaithful.homEquiv.symm.trans ((opEquiv _ _).trans
    (ConcreteCategory.homEquiv.trans (solutionsEquiv f R))), fun R S φ a j => ?_⟩
  let b : (algSpec k).obj (op R) ⟶ (algSpec k).obj _ := a
  have h : algSpec.fullyFaithful.preimage ((algSpec k).map φ.op ≫ b) =
      φ.op ≫ algSpec.fullyFaithful.preimage b :=
    algSpec.fullyFaithful.map_injective (by
      rw [Functor.map_comp, Functor.FullyFaithful.map_preimage,
        Functor.FullyFaithful.map_preimage])
  exact congrArg (fun g => (g.unop.hom : _ →ₐ[k] S) (Ideal.Quotient.mk _ (.X j))) h

end AlgebraicGeometry.Scheme
