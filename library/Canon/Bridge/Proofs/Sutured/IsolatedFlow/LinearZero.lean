/-
Linear zeros read off a chart in which the coordinates of the two signs come in any order.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Basic
import Canon.Lemmas.Manifold.ChartLinearChange

/-!
# Linear zeros of product fields

In a chart in which every coordinate of a field is the coordinate itself or its negative, the
field has a linear zero at the centre, whatever the order of the signs.  So a saddle `(u, -v)` of
a field on a sheet times a simple zero of a speed across it gives a zero of index one or two.

## Main results

* `Canon.Sutured.isLinearZero_of_chart`
* `Canon.Sutured.isLinearZero_one_of_chart`, `Canon.Sutured.isLinearZero_two_of_chart`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- A chart centred at a point in which the field is linear with `i` rates `-1` and the others
`1`, in the order given by a permutation, makes the point a linear zero of index `i`. -/
theorem isLinearZero_of_chart {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {X : M → EuclideanSpace ℝ (Fin n)} {p : M} {i : ℕ} (hi : i ≤ n)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) (hp : p ∈ e.source) (h0 : e p = 0)
    (σ : Equiv.Perm (Fin n))
    (hX : ∀ x ∈ e.source, ∀ l,
      differential (𝓡 n) (𝓡 n) e x (X x) (σ l) = morseSign i l * e x (σ l)) :
    IsLinearZero X p i := by
  set R : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((EuclideanSpace.equiv (Fin n) ℝ).trans
      (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => ℝ) σ.symm)).trans
      (EuclideanSpace.equiv (Fin n) ℝ).symm with hR
  have hRl : ∀ y l, R y l = y (σ l) := fun y l => by
    simp [hR, ContinuousLinearEquiv.piCongrLeft, Equiv.piCongrLeft]
  set φ := e.trans R.toHomeomorph.toOpenPartialHomeomorph with hφ
  have hsrc : φ.source = e.source := by simp [hφ]
  refine ⟨hi, φ, Manifold.trans_continuousLinearEquiv_mem_maximalAtlas he R, hsrc ▸ hp,
    by simp [hφ, h0], fun x hx l => ?_⟩
  rw [hsrc] at hx
  have hd : differential (𝓡 n) (𝓡 n) φ x (X x) = R (differential (𝓡 n) (𝓡 n) e x (X x)) := by
    have h1 : MDifferentiableAt (𝓡 n) (𝓡 n) e x :=
      ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
        (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt (𝓡 n) (𝓡 n)
        (fun y : EuclideanSpace ℝ (Fin n) => R y) (e x) :=
      R.differentiableAt.mdifferentiableAt
    have h := mfderiv_comp x h2 h1
    rw [mfderiv_eq_fderiv, R.fderiv] at h
    simp only [differential]
    show mfderiv (𝓡 n) (𝓡 n) (fun y => R (e y)) x (X x) = _
    rw [show (fun y => R (e y)) = (fun y : EuclideanSpace ℝ (Fin n) => R y) ∘ e from rfl, h]
    rfl
  rw [hd, hRl, hX x hx l]
  show _ = morseSign i l * R (e x) l
  rw [hRl]

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {X : N → EuclideanSpace ℝ (Fin 3)} {p : N}
  {e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))}

/-- A saddle along the first two coordinates that repels along the third has index one. -/
theorem isLinearZero_one_of_chart (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N)
    (hp : p ∈ e.source) (h0 : e p = 0)
    (hX : ∀ x ∈ e.source, mfderiv (𝓡 3) (𝓡 3) e x (X x) =
      WithLp.toLp 2 ![e x 0, -(e x 1), e x 2]) : IsLinearZero X p 1 := by
  refine isLinearZero_of_chart (by norm_num) he hp h0 (Equiv.swap 0 1) fun x hx l => ?_
  have h : differential (𝓡 3) (𝓡 3) e x (X x) = WithLp.toLp 2 ![e x 0, -(e x 1), e x 2] := hX x hx
  rw [h]
  fin_cases l <;> simp [morseSign, Equiv.swap_apply_of_ne_of_ne]

/-- A saddle along the first two coordinates that attracts along the third has index two. -/
theorem isLinearZero_two_of_chart (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N)
    (hp : p ∈ e.source) (h0 : e p = 0)
    (hX : ∀ x ∈ e.source, mfderiv (𝓡 3) (𝓡 3) e x (X x) =
      WithLp.toLp 2 ![e x 0, -(e x 1), -(e x 2)]) : IsLinearZero X p 2 := by
  refine isLinearZero_of_chart (by norm_num) he hp h0 (Equiv.swap 0 2) fun x hx l => ?_
  have h : differential (𝓡 3) (𝓡 3) e x (X x) = WithLp.toLp 2 ![e x 0, -(e x 1), -(e x 2)] :=
    hX x hx
  rw [h]
  fin_cases l <;> simp [morseSign, Equiv.swap_apply_of_ne_of_ne]

end Canon.Sutured
