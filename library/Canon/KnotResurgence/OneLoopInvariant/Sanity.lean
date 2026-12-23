/-
Tests of the one-loop invariant.
-/
import Canon.KnotResurgence.OneLoopInvariant
import Canon.KnotResurgence.ShapeHolonomy.Sanity
import Canon.KnotResurgence.ThreeDIndex
import Canon.KnotResurgence.TriangulationDatum.Sanity
import Canon.Lemmas.KnotResurgence.FigureEightMeridians
import Canon.Lemmas.KnotResurgence.FigureEightRows

/-!
# Tests: the one-loop invariant

* For a Neumann–Zagier datum read off from a triangulation it is the invariant of the datum.
* For the figure-eight triangulation and the short loop: its values at any two shapes for two
  flattenings, and `± √-3 / 2` at the regular shapes for every flattening.
* On the source's domain: the loop represents a simple meridian of the torus cusp and the shapes
  solve the gluing and completeness equations; a parallel meridian gives the same value.
* The edge whose row gives way to the loop does not matter.
* With no row replaced the rows of the edges are dependent, so the invariant vanishes.
-/

noncomputable section

open Finset Matrix

namespace TuraevViro.GluedTetrahedra.OneLoopSanity

open IdealExamples FigureEightCusp

/-- Property: on a Neumann–Zagier datum of a triangulation it gives the one-loop invariant of the
datum. -/
theorem eq_oneLoop_of_isNeumannZagierDatum {M : Type*} [TopologicalSpace M]
    {T : GluedTetrahedra M} [DecidableEq T.Tet] {L : T.CuspLoop} {D : NeumannZagierDatum T.Tet}
    (h : T.IsNeumannZagierDatum L D) :
    ∃ (e : T.Tet ≃ T.Edge) (r : Fin 1 ↪ T.Tet),
      T.oneLoopInvariant e r (fun _ => L) D.z (fun t => ![D.f t, 1 - D.f t - D.f'' t, D.f'' t]) =
        D.oneLoop := by
  obtain ⟨-, -, ⟨e, t₀, h⟩, -⟩ := h
  let r : Fin 1 ↪ T.Tet := ⟨fun _ => t₀, fun a b _ => Subsingleton.elim a b⟩
  refine ⟨e, r, ?_⟩
  have hG : ∀ i j t, T.gluingMatrix e r (fun _ => L) j i t =
      if i = t₀ then L.cornerCount t j else (T.edgeCount (e i) t j : ℤ) := fun i j t => by
    split_ifs with hi
    · subst hi
      exact congrFun (r.injective.extend_apply _ _ (0 : Fin 1)) t
    · exact congrFun (Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => hi hk.symm) t
  have hA : T.gluingMatrix e r (fun _ => L) 0 - T.gluingMatrix e r (fun _ => L) 1 = D.A := by
    ext i t
    rw [Matrix.sub_apply, hG, hG]
    split_ifs with hi
    exacts [(((h i).2 hi).1 t).1.symm, (((h i).1 hi).1 t).1.symm]
  have hB : T.gluingMatrix e r (fun _ => L) 2 - T.gluingMatrix e r (fun _ => L) 1 = D.B := by
    ext i t
    rw [Matrix.sub_apply, hG, hG]
    split_ifs with hi
    exacts [(((h i).2 hi).1 t).2.symm, (((h i).1 hi).1 t).2.symm]
  simp only [oneLoopInvariant, NeumannZagierDatum.oneLoop, hA, hB, add_comm]
  obtain rfl : ‹DecidableEq T.Tet› = Classical.decEq T.Tet := Subsingleton.elim _ _
  simp

/-- The exponents with the row of the second edge replaced. -/
theorem gluingMatrix_replaced (j : Fin 3) (i t : Bool) :
    figureEight.gluingMatrix edgeRows secondRow (fun _ => shortLoop) j i t =
      if i then (if t then ![0, 1, 0] j else ![-1, 0, 0] j)
        else (if t then ![1, 0, 2] j else ![2, 1, 0] j) := by
  cases i
  · refine (congrFun (Function.extend_apply' (f := secondRow) _ _ _ ?_) t).trans ?_
    · rintro ⟨k, hk⟩
      exact absurd hk (by simp [secondRow])
    · show (figureEight.edgeCount (figureEight.edge false ⟨{0, 1}, rfl⟩) t j : ℤ) = _
      rw [(edgeCount_figureEight t j).1]
      cases t <;> fin_cases j <;> rfl
  · refine (congrFun (secondRow.injective.extend_apply _ _ (0 : Fin 1)) t).trans ?_
    rw [cornerCount_shortLoop]
    rfl

/-- Value: at shapes `x`, `y` and the flattening `(0, 1, 0)`, `(1, 0, 0)` the invariant of the
figure-eight triangulation is `det M / (2 y'')`. -/
theorem value_general (x y : ℂ) :
    figureEight.oneLoopInvariant edgeRows secondRow (fun _ => shortLoop)
        (fun t => if t then y else x) (fun t => if t then ![1, 0, 0] else ![0, 1, 0]) =
      (-(1 - 2 / x) + (1 - 1 / x) * (1 + 1 / y)) * (1 - 1 / y)⁻¹ / 2 := by
  simp only [oneLoopInvariant, Fintype.prod_bool]
  rw [det_two (ι := figureEight.Tet) finTwoEquiv]
  rw [show finTwoEquiv 0 = false from rfl, show finTwoEquiv 1 = true from rfl]
  simp [Matrix.mul_diagonal, gluingMatrix_replaced]
  left
  ring

/-- Value: at shapes `x`, `y` and the flattening `(0, 0, 1)` on both tetrahedra the monomial is
`x y`. -/
theorem value_general' (x y : ℂ) :
    figureEight.oneLoopInvariant edgeRows secondRow (fun _ => shortLoop)
        (fun t => if t then y else x) (fun _ => ![0, 0, 1]) =
      (-(1 - 2 / x) + (1 - 1 / x) * (1 + 1 / y)) * (x * y) / 2 := by
  simp only [oneLoopInvariant, Fintype.prod_bool]
  rw [det_two (ι := figureEight.Tet) finTwoEquiv]
  rw [show finTwoEquiv 0 = false from rfl, show finTwoEquiv 1 = true from rfl]
  simp [Matrix.mul_diagonal, gluingMatrix_replaced]
  ring

/-- Value: at the complete shapes the figure-eight knot has `± √-3 / 2`, for every flattening
along the short loop. -/
theorem sq_value_figureEight (f : Bool → Fin 3 → ℤ)
    (hf : figureEight.IsCombinatorialFlattening shortLoop f) :
    figureEight.oneLoopInvariant edgeRows secondRow (fun _ => shortLoop) (fun _ => ω) f ^ 2 =
      -3 / 4 := by
  obtain ⟨a, b, rfl⟩ := (isCombinatorialFlattening_iff_figureEight f).1 hf
  have h1 : ω⁻¹ = 1 - ω := inv_eq_of_mul_eq_one_right (by linear_combination -ω_sq)
  have h3 : ω ^ (3 : ℤ) = -1 := by
    rw [show (3 : ℤ) = (3 : ℕ) by norm_num, zpow_natCast]
    linear_combination (ω + 1) * ω_sq
  have hp : ω ^ a * ω ^ (b - (1 - a)) * (ω ^ a * (ω ^ b)⁻¹) = ω ^ ((3 * a) + -1) := by
    rw [← div_eq_mul_inv, ← zpow_sub₀ ω_ne.1, ← zpow_add₀ ω_ne.1, ← zpow_add₀ ω_ne.1]
    congr 1
    ring
  have hq : (ω ^ (3 * a)) ^ 2 = 1 := by
    rw [_root_.zpow_mul, h3, ← zpow_natCast, ← _root_.zpow_mul]
    exact Even.neg_one_zpow ⟨a, by push_cast; ring⟩
  simp only [oneLoopInvariant, Fintype.prod_bool]
  rw [det_two (ι := figureEight.Tet) finTwoEquiv]
  rw [show finTwoEquiv 0 = false from rfl, show finTwoEquiv 1 = true from rfl]
  simp [Matrix.mul_diagonal, gluingMatrix_replaced, h1]
  rw [hp, zpow_add₀ ω_ne.1, _root_.zpow_neg_one, h1]
  grind [ω_sq]

/-- The value is not zero. -/
theorem value_figureEight_ne_zero (f : Bool → Fin 3 → ℤ)
    (hf : figureEight.IsCombinatorialFlattening shortLoop f) :
    figureEight.oneLoopInvariant edgeRows secondRow (fun _ => shortLoop) (fun _ => ω) f ≠ 0 :=
  fun h => by
    have := sq_value_figureEight f hf
    norm_num [h] at this

/-- Example: the source's datum for the figure-eight knot.  The regular shapes solve the gluing and
completeness equations and develop, the short loop represents a simple closed meridian of the torus
cusp, flattenings exist, and for each the invariant is `± √-3 / 2`. -/
theorem sq_value_meridian :
    figureEight.IsCompleteShape (fun _ => ω) ∧
      Function.Injective ShapeHolonomySanity.meridianCurve ∧
      shortLoop.Represents ShapeHolonomySanity.meridianCurve ∧
      (∃ f, figureEight.IsCombinatorialFlattening shortLoop f) ∧
      ∀ f, figureEight.IsCombinatorialFlattening shortLoop f →
        figureEight.oneLoopInvariant edgeRows secondRow (fun _ => shortLoop) (fun _ => ω) f ^ 2 =
          -3 / 4 :=
  ⟨isCompleteShape_figureEight, ShapeHolonomySanity.represents_meridianCurve.1,
    ShapeHolonomySanity.represents_meridianCurve.2,
    ⟨_, (isCombinatorialFlattening_iff_figureEight _).2 ⟨0, 0, rfl⟩⟩, sq_value_figureEight⟩

/-- Property: two loops representing the meridian in different strips of the cusp have the same
flattenings and the same invariant, so the choice of the meridian loop does not matter here. -/
theorem value_sideLoop :
    FigureEightCusp.sideLoop.Represents ShapeHolonomySanity.meridianCurve ∧
      ∀ (z : Bool → ℂ) (f : Bool → Fin 3 → ℤ),
        (figureEight.IsCombinatorialFlattening FigureEightCusp.sideLoop f ↔
            figureEight.IsCombinatorialFlattening shortLoop f) ∧
          figureEight.oneLoopInvariant edgeRows secondRow (fun _ => FigureEightCusp.sideLoop) z f =
            figureEight.oneLoopInvariant edgeRows secondRow (fun _ => shortLoop) z f :=
  ⟨ShapeHolonomySanity.sideLoop_represents_meridianCurve, fun z f =>
    ⟨isCombinatorialFlattening_sideLoop f, oneLoopInvariant_sideLoop z f⟩⟩

/-- Non-example: if no row is replaced, the rows of all edges are dependent and the invariant
vanishes. -/
theorem value_no_row_replaced (x y : ℂ) (f : Bool → Fin 3 → ℤ) (L : Fin 0 → figureEight.CuspLoop) :
    figureEight.oneLoopInvariant edgeRows Function.Embedding.ofIsEmpty L
        (fun t => if t then y else x) f = 0 := by
  have hG : ∀ j i t, figureEight.gluingMatrix edgeRows Function.Embedding.ofIsEmpty L j i t =
      (figureEight.edgeCount (edgeRows i) t j : ℤ) := fun j i t =>
    congrFun (Function.extend_apply' _ _ _ fun ⟨k, _⟩ => k.elim0) t
  simp only [oneLoopInvariant]
  rw [det_two (ι := figureEight.Tet) finTwoEquiv]
  rw [show finTwoEquiv 0 = false from rfl, show finTwoEquiv 1 = true from rfl]
  simp [Matrix.mul_diagonal, hG, show edgeRows false = figureEight.edge false ⟨{0, 1}, rfl⟩ from rfl,
    show edgeRows true = figureEight.edge false ⟨{0, 2}, rfl⟩ from rfl, edgeCount_figureEight]
  left
  ring

/-- When the rows add up to zero, replacing any one of them by the same row gives one
determinant. -/
theorem det_updateRow_eq_of_sum_eq_zero {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (v : n → R) (hA : ∀ t, ∑ i, A i t = 0) (a b : n) :
    (A.updateRow a v).det = (A.updateRow b v).det := by
  rcases eq_or_ne a b with rfl | hab
  · rfl
  have hrow : (A.updateRow a v).updateRow b
      (∑ i, (if i = a then (0 : R) else 1) • A.updateRow a v i) =
      (A.updateRow a v).updateRow b (-A a) := by
    congr 1
    funext t
    rw [Finset.sum_apply, Pi.neg_apply]
    have : ∀ i, ((if i = a then (0 : R) else 1) • A.updateRow a v i) t =
        A i t - if i = a then A a t else 0 := fun i => by
      by_cases hi : i = a <;> simp [hi, Matrix.updateRow_ne]
    simp [this, Finset.sum_sub_distrib, hA]
  have h1 := Matrix.det_updateRow_sum (A.updateRow a v) b fun i => if i = a then (0 : R) else 1
  rw [hrow, if_neg hab.symm, one_smul] at h1
  have h2 : (A.updateRow a v).updateRow b (A a) =
      (A.updateRow b v).submatrix (Equiv.swap a b) id := by
    ext i t
    rcases eq_or_ne i b with rfl | hib
    · simp [Matrix.updateRow_ne hab]
    · rcases eq_or_ne i a with rfl | hia
      · simp [Matrix.updateRow_ne hib]
      · simp [Equiv.swap_apply_of_ne_of_ne hia hib, Matrix.updateRow_ne hib,
          Matrix.updateRow_ne hia]
  rw [← h1, ← neg_one_smul R (A a), Matrix.det_updateRow_smul, h2, Matrix.det_permute,
    Equiv.Perm.sign_swap hab]
  simp

/-- Property: the value does not depend on the edge whose row gives way to the loop. -/
theorem oneLoopInvariant_row {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)
    (e : T.Tet ≃ T.Edge) (r r' : Fin 1 ↪ T.Tet) (L : T.CuspLoop) (z : T.Tet → ℂ)
    (f : T.Tet → Fin 3 → ℤ) :
    T.oneLoopInvariant e r (fun _ => L) z f = T.oneLoopInvariant e r' (fun _ => L) z f := by
  classical
  let w : T.Tet → ℂ := fun t =>
    ((L.cornerCount t 2 - L.cornerCount t 1 : ℤ) : ℂ) * (z t)⁻¹ +
      ((L.cornerCount t 0 - L.cornerCount t 1 : ℤ) : ℂ) * (1 - 1 / z t)
  let A : Matrix T.Tet T.Tet ℂ := Matrix.of fun i t =>
    (((T.edgeCount (e i) t 2 : ℤ) - T.edgeCount (e i) t 1 : ℤ) : ℂ) * (z t)⁻¹ +
      (((T.edgeCount (e i) t 0 : ℤ) - T.edgeCount (e i) t 1 : ℤ) : ℂ) * (1 - 1 / z t)
  have hA : ∀ t, ∑ i, A i t = 0 := fun t => by
    have h : ∀ j, ∑ i, (T.edgeCount (e i) t j : ℂ) = 2 := fun j => by
      rw [Equiv.sum_comp e (fun E => (T.edgeCount E t j : ℂ)), ← Nat.cast_sum, T.sum_edgeCount]
      norm_num
    simp [A, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, h]
  have key : ∀ r : Fin 1 ↪ T.Tet,
      (T.gluingMatrix e r (fun _ => L) 2 - T.gluingMatrix e r (fun _ => L) 1).map
            (Int.cast : ℤ → ℂ) * diagonal (fun t => (z t)⁻¹) +
          (T.gluingMatrix e r (fun _ => L) 0 - T.gluingMatrix e r (fun _ => L) 1).map
            (Int.cast : ℤ → ℂ) * diagonal (fun t => 1 - 1 / z t) = A.updateRow (r 0) w := by
    intro r
    ext i t
    rcases eq_or_ne i (r 0) with rfl | hi
    · have hG : ∀ j, T.gluingMatrix e r (fun _ => L) j (r 0) t = L.cornerCount t j := fun j =>
        congrFun (r.injective.extend_apply _ _ (0 : Fin 1)) t
      simp [Matrix.mul_diagonal, hG, w]
    · have hG : ∀ j, T.gluingMatrix e r (fun _ => L) j i t = (T.edgeCount (e i) t j : ℤ) :=
        fun j => congrFun (Function.extend_apply' _ _ _
          fun ⟨k, hk⟩ => hi (by rw [← hk, Subsingleton.elim k 0])) t
      simp [Matrix.mul_diagonal, hG, A, Matrix.updateRow_ne hi]
  simp only [oneLoopInvariant, key, det_updateRow_eq_of_sum_eq_zero A w hA (r 0) (r' 0)]

end TuraevViro.GluedTetrahedra.OneLoopSanity

end
