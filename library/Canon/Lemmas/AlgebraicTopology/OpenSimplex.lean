/-
The open interior of an affine simplex with a frame of edge vectors.
-/
import Canon.Lemmas.Manifold.LocalCycleConstancy

/-!
# The open interior of an affine simplex of full dimension

For an affine simplex of a real normed space of finite dimension whose edge vectors from the
first vertex form a basis, the points with positive barycentric coordinates form an open convex
set, and the affine parametrisation of the simplex is injective.  Around every point there are
such simplices, arbitrarily small, with a prescribed orientation of the frame and prescribed
barycentric coordinates of the point.

## Main definitions

* `AlgebraicTopology.openSimplex a`: the points of the affine simplex with the vertices `a` all
  of whose barycentric coordinates are positive.

## Main results

* `AlgebraicTopology.isOpen_openSimplex`, `AlgebraicTopology.convex_openSimplex`.
* `AlgebraicTopology.affine_injective_of_basis`: the parametrisation is injective.
* `AlgebraicTopology.exists_basis_simplexAround_subset_ball`: small simplices around a point.
-/

open Module
open scoped Topology

noncomputable section

namespace AlgebraicTopology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- The open interior of the affine simplex with the vertices `a`: the points all of whose
barycentric coordinates are positive. -/
def openSimplex (a : Fin (n + 1) → F) : Set F :=
  {p | ∃ t : stdSimplex ℝ (Fin (n + 1)), (∀ k, 0 < t k) ∧ SingularSimplex.affine a t = p}

/-- A point of an affine simplex is the first vertex plus the combination of the edge vectors
with the other barycentric coordinates. -/
theorem affine_eq_add_sum (a : Fin (n + 1) → F) (t : stdSimplex ℝ (Fin (n + 1))) :
    SingularSimplex.affine a t = a 0 + ∑ i : Fin n, t i.succ • (a i.succ - a 0) := by
  have h0 : t 0 = 1 - ∑ i : Fin n, t i.succ := by
    have h := stdSimplex.sum_eq_one t
    rw [Fin.sum_univ_succ] at h
    linarith
  rw [SingularSimplex.affine_apply, Fin.sum_univ_succ, h0]
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
  module

/-- The barycentric coordinates of a point of an affine simplex whose edge vectors form the
basis `w` are its coordinates in `w` from the first vertex. -/
theorem repr_affine_sub (a : Fin (n + 1) → F) (w : Basis (Fin n) ℝ F)
    (hw : ∀ i, w i = a i.succ - a 0) (t : stdSimplex ℝ (Fin (n + 1))) (i : Fin n) :
    w.repr (SingularSimplex.affine a t - a 0) i = t i.succ := by
  rw [affine_eq_add_sum, add_sub_cancel_left]
  simp only [← hw, map_sum, map_smul, Basis.repr_self, Finsupp.coe_finsetSum, Finsupp.coe_smul,
    Finset.sum_apply, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The parametrisation of an affine simplex whose edge vectors form a basis is injective. -/
theorem affine_injective_of_basis (a : Fin (n + 1) → F) (w : Basis (Fin n) ℝ F)
    (hw : ∀ i, w i = a i.succ - a 0) : Function.Injective (SingularSimplex.affine a) := by
  intro t t' h
  have h1 : ∀ i : Fin n, t i.succ = t' i.succ := fun i => by
    rw [← repr_affine_sub a w hw t i, ← repr_affine_sub a w hw t' i, h]
  have h0 : t 0 = t' 0 := by
    have e := stdSimplex.sum_eq_one t
    have e' := stdSimplex.sum_eq_one t'
    rw [Fin.sum_univ_succ] at e e'
    simp only [h1] at e
    linarith
  exact DFunLike.ext _ _ fun k => Fin.cases h0 h1 k

/-- The open interior of an affine simplex whose edge vectors form the basis `w`, by
inequalities on the coordinates in `w`. -/
theorem mem_openSimplex_iff (a : Fin (n + 1) → F) (w : Basis (Fin n) ℝ F)
    (hw : ∀ i, w i = a i.succ - a 0) (p : F) :
    p ∈ openSimplex a ↔ (∀ i, 0 < w.repr (p - a 0) i) ∧ ∑ i, w.repr (p - a 0) i < 1 := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    simp only [repr_affine_sub a w hw]
    refine ⟨fun i => ht i.succ, ?_⟩
    have h := stdSimplex.sum_eq_one t
    rw [Fin.sum_univ_succ] at h
    linarith [ht 0]
  · rintro ⟨h1, h2⟩
    let t : Fin (n + 1) → ℝ :=
      Fin.cons (1 - ∑ i, w.repr (p - a 0) i) fun i => w.repr (p - a 0) i
    have ht0 : ∀ k, 0 < t k := fun k =>
      Fin.cases (by simpa [t] using h2) (fun i => by simpa [t] using h1 i) k
    have ht : t ∈ stdSimplex ℝ (Fin (n + 1)) :=
      ⟨fun k => (ht0 k).le, by rw [Fin.sum_univ_succ]; simp [t]⟩
    refine ⟨⟨t, ht⟩, ht0, ?_⟩
    rw [affine_eq_add_sum]
    have h3 : ∑ i : Fin n, t i.succ • (a i.succ - a 0) = p - a 0 := by
      conv_rhs => rw [← w.sum_repr (p - a 0)]
      exact Finset.sum_congr rfl fun i _ => by rw [hw]; simp [t]
    change a 0 + ∑ i : Fin n, t i.succ • (a i.succ - a 0) = p
    rw [h3, add_sub_cancel]

/-- A point of an affine simplex with positive barycentric coordinates lies in its open
interior. -/
theorem affine_mem_openSimplex (a : Fin (n + 1) → F) {t : stdSimplex ℝ (Fin (n + 1))}
    (ht : ∀ k, 0 < t k) : SingularSimplex.affine a t ∈ openSimplex a :=
  ⟨t, ht, rfl⟩

/-- A point of an affine simplex, whose edge vectors form a basis, with a vanishing barycentric
coordinate does not lie in the open interior. -/
theorem affine_notMem_openSimplex (a : Fin (n + 1) → F) (w : Basis (Fin n) ℝ F)
    (hw : ∀ i, w i = a i.succ - a 0) {t : stdSimplex ℝ (Fin (n + 1))} (ht : ∃ k, t k = 0) :
    SingularSimplex.affine a t ∉ openSimplex a := by
  rintro ⟨t', ht', h⟩
  obtain ⟨k, hk⟩ := ht
  rw [affine_injective_of_basis a w hw h] at ht'
  exact (ht' k).ne' hk

variable [FiniteDimensional ℝ F]

/-- The open interior of an affine simplex whose edge vectors form a basis is open. -/
theorem isOpen_openSimplex (a : Fin (n + 1) → F) (w : Basis (Fin n) ℝ F)
    (hw : ∀ i, w i = a i.succ - a 0) : IsOpen (openSimplex a) := by
  have hc : ∀ i, Continuous fun p : F => w.repr (p - a 0) i := fun i =>
    ((w.coord i).continuous_of_finiteDimensional).comp (continuous_id.sub continuous_const)
  have h : openSimplex a =
      (⋂ i, {p | 0 < w.repr (p - a 0) i}) ∩ {p | ∑ i, w.repr (p - a 0) i < 1} := by
    ext p
    rw [mem_openSimplex_iff a w hw]
    simp
  rw [h]
  exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hc i)).inter
    (isOpen_lt (continuous_finsetSum _ fun i _ => hc i) continuous_const)

omit [FiniteDimensional ℝ F] in
/-- The open interior of an affine simplex whose edge vectors form a basis is convex. -/
theorem convex_openSimplex (a : Fin (n + 1) → F) (w : Basis (Fin n) ℝ F)
    (hw : ∀ i, w i = a i.succ - a 0) : Convex ℝ (openSimplex a) := by
  intro p hp p' hp' s s' hs hs' hss
  rw [mem_openSimplex_iff a w hw] at hp hp' ⊢
  have e : s • p + s' • p' - a 0 = s • (p - a 0) + s' • (p' - a 0) := by
    obtain rfl : s' = 1 - s := by linarith
    module
  simp only [e, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  exact ⟨fun i => (convex_Ioi (0 : ℝ)) (hp.1 i) (hp'.1 i) hs hs' hss,
    (convex_Iio (1 : ℝ)) hp.2 hp'.2 hs hs' hss⟩

/-- **Small simplices around a point.**  In a real normed space of dimension `n ≠ 0`, for every
orientation, every radius `r` and all positive barycentric coordinates `t`, there is a basis `w`
with that orientation such that the simplex with the edge vectors `w` in which `q` has the
coordinates `t` lies in the open ball of radius `r` around `q`. -/
theorem exists_basis_simplexAround_subset_ball (hF : finrank ℝ F = n) (hn : n ≠ 0) (q : F)
    (ω : Orientation ℝ F (Fin n)) {r : ℝ} (hr : 0 < r) (t : stdSimplex ℝ (Fin (n + 1))) :
    ∃ w : Basis (Fin n) ℝ F, w.orientation = ω ∧
      ∀ τ : stdSimplex ℝ (Fin (n + 1)),
        SingularSimplex.affine (simplexAround q w t) τ ∈ Metric.ball q r := by
  subst hF
  have : Nonempty (Fin (finrank ℝ F)) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  obtain ⟨v, hv⟩ := exists_basis_sum_norm_lt F hr
  refine ⟨v.adjustToOrientation ω, v.orientation_adjustToOrientation ω, fun τ => ?_⟩
  rw [mem_ball_iff_norm, affine_simplexAround, add_sub_cancel_left]
  refine lt_of_le_of_lt ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)) hv
  rw [norm_smul]
  have h1 : ‖v.adjustToOrientation ω i‖ = ‖v i‖ := by
    rcases v.adjustToOrientation_apply_eq_or_eq_neg ω i with h | h
    · rw [h]
    · rw [h, norm_neg]
  rw [h1]
  have h2 : ‖τ i.succ - t i.succ‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;>
      linarith [stdSimplex.zero_le τ i.succ, stdSimplex.le_one τ i.succ,
        stdSimplex.zero_le t i.succ, stdSimplex.le_one t i.succ]
  exact mul_le_of_le_one_left (norm_nonneg _) h2

end AlgebraicTopology
