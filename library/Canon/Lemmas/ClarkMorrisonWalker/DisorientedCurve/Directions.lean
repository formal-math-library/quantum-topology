/-
Directed tangent vectors of closed disoriented one-manifolds.
-/
import Canon.Lemmas.ClarkMorrisonWalker.DisorientedCurve.Basic

/-!
# Directions in closed disoriented one-manifolds

A tangent line of a one-manifold has two directions.  Off the marks of a closed disoriented
one-manifold the orientation prefers one of them, and at a mark the fringe.

## Main results

* `ClarkMorrisonWalker.DisorientedCurve.IsPositive.iff_exists_smul`: the vectors directed along the
  orientation are the positive multiples of one of them.
* `ClarkMorrisonWalker.DisorientedCurve.isPositive_or_isPositive_neg`: off the marks every nonzero
  vector or its opposite is directed along the orientation.
-/

open Set Function Topology Module Manifold
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker

/-- Two bases of a line have the same orientation if and only if the one is a positive multiple of
the other. -/
theorem orientation_eq_iff_exists_smul {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (hn : n = 1) {b b' : Basis (Fin n) ℝ V} {v v' : V} (h : ∀ i, b i = v) (h' : ∀ i, b' i = v') :
    b.orientation = b'.orientation ↔ ∃ c : ℝ, 0 < c ∧ v' = c • v := by
  subst hn
  have hv : v' = b.repr v' 0 • v := by
    conv_lhs => rw [← b.sum_repr v', Fin.sum_univ_one, h]
  have hd : b.det b' = b.repr v' 0 := by
    rw [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply, h']
    rfl
  rw [b.orientation_eq_iff_det_pos, hd]
  refine ⟨fun hc => ⟨_, hc, hv⟩, ?_⟩
  rintro ⟨c, hc, rfl⟩
  rwa [← h 0, map_smul, b.repr_self, Finsupp.smul_single, Finsupp.single_eq_same, smul_eq_mul,
    mul_one]

/-- The opposite of a nonzero vector is no positive multiple of it. -/
theorem neg_ne_smul {V : Type*} [AddCommGroup V] [Module ℝ V] {v : V} (hv : v ≠ 0) {c : ℝ}
    (hc : 0 < c) : -v ≠ c • v := fun h => by
  have h1 : (1 + c) • v = 0 := by rw [add_smul, one_smul, ← h, add_neg_cancel]
  exact smul_ne_zero (by positivity) hv h1

/-- The basis of a line given by a vector. -/
def lineBasis {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ} (hn : n = 1) (hV : finrank ℝ V = 1)
    (v : V) (hv : v ≠ 0) : Basis (Fin n) ℝ V :=
  (FiniteDimensional.basisSingleton (Fin 1) hV v hv).reindex (finCongr hn.symm)

theorem lineBasis_apply {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ} (hn : n = 1)
    (hV : finrank ℝ V = 1) (v : V) (hv : v ≠ 0) (i : Fin n) : lineBasis hn hV v hv i = v := by
  rw [lineBasis, Basis.reindex_apply, FiniteDimensional.basisSingleton_apply]

theorem finrank_line : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin

namespace DisorientedCurve

variable {X : DisorientedCurve} {x : X.carrier} {v w : TangentSpace (𝓡 1) x}

theorem IsPositive.ne_zero (h : X.IsPositive x v) : v ≠ 0 := by
  obtain ⟨-, b, -, hb⟩ := h
  rw [← hb (Fin.cast finrank_euclideanSpace_fin.symm 0)]
  exact b.ne_zero _

/-- The vectors directed along the orientation are the positive multiples of one of them. -/
theorem IsPositive.iff_exists_smul (h : X.IsPositive x w) :
    X.IsPositive x v ↔ ∃ c : ℝ, 0 < c ∧ v = c • w := by
  have hw := h.ne_zero
  obtain ⟨hx, b, hb, hbw⟩ := h
  constructor
  · rintro ⟨hx', b', hb', hbv⟩
    exact (orientation_eq_iff_exists_smul finrank_line hbw hbv).1 (hb.trans hb'.symm)
  · rintro ⟨c, hc, rfl⟩
    have h' := lineBasis_apply finrank_line finrank_line (c • w) (smul_ne_zero hc.ne' hw)
    exact ⟨hx, _, ((orientation_eq_iff_exists_smul finrank_line hbw h').2
      ⟨c, hc, rfl⟩).symm.trans hb, h'⟩

theorem IsPositive.smul (h : X.IsPositive x v) {c : ℝ} (hc : 0 < c) : X.IsPositive x (c • v) :=
  h.iff_exists_smul.2 ⟨c, hc, rfl⟩

/-- A vector and its opposite are not both directed along the orientation. -/
theorem IsPositive.not_neg (h : X.IsPositive x v) : ¬ X.IsPositive x (-v) := by
  intro h'
  obtain ⟨c, hc, hv⟩ := h.iff_exists_smul.1 h'
  exact neg_ne_smul h.ne_zero hc hv

/-- Off the marks every nonzero vector or its opposite is directed along the orientation. -/
theorem isPositive_or_isPositive_neg (hx : x ∉ X.mark) (hv : v ≠ 0) :
    X.IsPositive x v ∨ X.IsPositive x (-v) := by
  have h := lineBasis_apply finrank_line finrank_line v hv
  have h' := lineBasis_apply finrank_line finrank_line (-v) (neg_ne_zero.2 hv)
  set b := lineBasis finrank_line finrank_line v hv
  set b' := lineBasis finrank_line finrank_line (-v) (neg_ne_zero.2 hv)
  rcases b.orientation_eq_or_eq_neg (X.disorientation.orient x hx) with ho | ho
  · exact .inl ⟨hx, b, ho.symm, h⟩
  rcases b.orientation_eq_or_eq_neg b'.orientation with ho' | ho'
  · obtain ⟨c, hc, hcv⟩ := (orientation_eq_iff_exists_smul finrank_line h h').1 ho'.symm
    exact absurd hcv (neg_ne_smul hv hc)
  · exact .inr ⟨hx, b', ho'.trans ho.symm, h'⟩

end DisorientedCurve

end ClarkMorrisonWalker
