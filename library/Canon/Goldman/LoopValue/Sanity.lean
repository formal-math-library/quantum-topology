import Canon.Goldman.LoopValue
import Canon.Lemmas.Goldman.Torus.Curves
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Data.Complex.Basic

/-!
# Polynomials in free loops: tests

A constant loop has value `N`; in a contractible space every loop is trivial; on the torus the
straight line of direction `(m, n)` is trivial exactly for `m = n = 0`, and the values of lines of
different nonzero directions, a direction and its opposite included, are different variables.
-/

noncomputable section

namespace Goldman

namespace LoopValueSanity

open scoped Manifold ContDiff
open Manifold MvPolynomial Torus

/-- A constant loop is trivial, with value `N`. -/
theorem loopValue_const {S : Type*} [TopologicalSpace S] (N : ℕ) (p : S) :
    (FreeLoopClass.mk (ContinuousMap.const Circle p)).IsTrivial ∧
      loopValue N (FreeLoopClass.mk (ContinuousMap.const Circle p)) =
        (N : LoopAlgebra S) := by
  have h : (FreeLoopClass.mk (ContinuousMap.const Circle p)).IsTrivial := ⟨p, rfl⟩
  exact ⟨h, by rw [loopValue, dif_pos h, map_natCast]⟩

/-- A nontrivial class has its own variable as value. -/
theorem loopValue_of_not_isTrivial {S : Type*} [TopologicalSpace S] (N : ℕ) (c : FreeLoopClass S)
    (h : ¬ c.IsTrivial) : loopValue N c = X ⟨c, h⟩ :=
  dif_neg h

/-- In the plane every loop is trivial. -/
theorem isTrivial_plane (c : FreeLoopClass (EuclideanSpace ℝ (Fin 2))) : c.IsTrivial := by
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  obtain ⟨p, hp⟩ := (id_nullhomotopic (EuclideanSpace ℝ (Fin 2)))
  exact ⟨p, Quotient.sound (ContinuousMap.Homotopic.comp hp (ContinuousMap.Homotopic.refl f))⟩

/-- Trivial classes contribute no variable: in a totally disconnected space, where every loop
is constant, the algebra is countable however many points there are. -/
theorem countable_loopAlgebra_cantor : Countable (LoopAlgebra (ℕ → Bool)) := by
  have : PreconnectedSpace Circle := Circle.exp_surjective.denseRange.preconnectedSpace
    Circle.exp.continuous
  have : IsEmpty {c : FreeLoopClass (ℕ → Bool) // ¬ c.IsTrivial} := ⟨fun c => by
    obtain ⟨f, hf⟩ := Quotient.exists_rep c.1
    refine c.2 ⟨f 1, hf.symm.trans (congrArg FreeLoopClass.mk ?_)⟩
    ext z : 1
    exact (isPreconnected_range f.continuous).subsingleton (Set.mem_range_self z)
      (Set.mem_range_self 1)⟩
  exact (MvPolynomial.C_surjective (R := ℚ) _).countable

/-- The scalars are rational: `2` is invertible in the algebra. -/
theorem isUnit_two {S : Type*} [TopologicalSpace S] : IsUnit (2 : LoopAlgebra S) := by
  rw [← map_ofNat (MvPolynomial.C : ℚ →+* LoopAlgebra S) 2]
  exact (IsUnit.mk0 (2 : ℚ) two_ne_zero).map _

/-- The class of the straight line of direction `(m, n)` through the origin of the torus. -/
def lineClass (m n : ℤ) : FreeLoopClass (FlatTorus 2) :=
  FreeLoopClass.mk ⟨(line m n 0).curve, (line m n 0).curve.contMDiff.continuous⟩

/-- The straight line of direction `(m, n)` is trivial exactly for `m = n = 0`. -/
theorem isTrivial_lineClass_iff (m n : ℤ) : (lineClass m n).IsTrivial ↔ m = 0 ∧ n = 0 := by
  have h0 : ∀ q : EuclideanSpace ℝ (Fin 2),
      FreeLoopClass.mk (ContinuousMap.const Circle (FlatTorus.proj q)) =
        FreeLoopClass.mk (⟨(line 0 0 q).curve, (line 0 0 q).curve.contMDiff.continuous⟩ :
          C(Circle, FlatTorus 2)) := fun q => by
    congr 1
    ext z : 1
    obtain ⟨a, rfl⟩ := Circle.exp_surjective z
    refine (((line 0 0 q).curve_exp a).trans ?_).symm
    simp [line, vec]
    congr 1
    ext i
    fin_cases i <;> simp
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨q, rfl⟩ := FlatTorus.proj_surjective p
    rw [h0] at hp
    exact eq_of_mk_line_eq hp
  · rintro ⟨rfl, rfl⟩
    exact ⟨FlatTorus.proj 0, (h0 0).symm⟩

/-- The values of two lines of nonzero direction agree exactly when the directions agree. -/
theorem loopValue_lineClass_inj (N : ℕ) {m n m' n' : ℤ} (h : ¬ (m = 0 ∧ n = 0))
    (h' : ¬ (m' = 0 ∧ n' = 0)) :
    loopValue N (lineClass m n) = loopValue N (lineClass m' n') ↔ m = m' ∧ n = n' := by
  refine ⟨fun he => ?_, fun he => by rw [he.1, he.2]⟩
  rw [loopValue_of_not_isTrivial N _ ((isTrivial_lineClass_iff m n).not.2 h),
    loopValue_of_not_isTrivial N _ ((isTrivial_lineClass_iff m' n').not.2 h')] at he
  exact eq_of_mk_line_eq (Subtype.ext_iff.1 (X_injective he))

/-- A loop and its reverse have different variables, and neither has a constant value. -/
theorem loopValue_meridian (N M : ℕ) :
    loopValue N (lineClass 1 0) ≠ loopValue N (lineClass (-1) 0) ∧
      loopValue N (lineClass 1 0) ≠ (M : LoopAlgebra (FlatTorus 2)) := by
  constructor
  · exact fun h => absurd ((loopValue_lineClass_inj N (by omega) (by omega)).1 h).1 (by omega)
  · rw [loopValue_of_not_isTrivial N _ ((isTrivial_lineClass_iff 1 0).not.2 (by omega)),
      ← map_natCast (MvPolynomial.C : ℚ →+* LoopAlgebra (FlatTorus 2))]
    intro h
    have h2 := congrArg MvPolynomial.totalDegree h
    rw [totalDegree_X, totalDegree_C] at h2
    omega

end LoopValueSanity

end Goldman

end
