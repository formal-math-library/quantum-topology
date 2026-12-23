import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Squeeze
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.GridZoom

/-!
# Squeezing intervals about a moving centre, the last time first

Given a time in each direction, a first timed direction `i₀` and two factors in `(0, 1]`, the
intervals of the last time are zoomed about the time of the centre down to the factor of the
window; then those of the timed directions before it are zoomed down to the factor of the rows.
The intervals of the directions before `i₀` stay.

## Main definitions

* `CobordismGeneral.Generation.squeezeFactor`: the moving factor of each direction.
* `CobordismGeneral.Generation.morseSqueezeGrid`: the moving intervals.

## Main results

* `CobordismGeneral.Generation.morseSqueezeGrid_zero`, `squeezeFactor_one`: the two ends.
* `CobordismGeneral.Generation.morseSqueezeGrid_span`: inside the spans of the given intervals.
* `CobordismGeneral.Generation.morseSqueezeGrid_eq`: natural in the parameters.
-/

open Set Canon CobordismLow CobordismLow.Sites
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Generation

variable {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q] {n : ℕ}

/-- The factor of a direction at a time of the squeeze: the last time moves from one to `δ` in the
first half, the others from `i₀` on from one to `L` in the second. -/
def squeezeFactor (i₀ : Fin (n + 1)) (δ L : C(P, ℝ)) (r : Fin (n + 1)) : C(P × I, ℝ) :=
  if r = Fin.last n then ⟨fun q ↦ 1 + (squeezeTime 1 q.2 : ℝ) * (δ q.1 - 1), by fun_prop⟩
  else if i₀ ≤ r then ⟨fun q ↦ 1 + (squeezeTime 0 q.2 : ℝ) * (L q.1 - 1), by fun_prop⟩
  else 1

variable {i₀ : Fin (n + 1)} {δ L : C(P, ℝ)}

/-- The factor of the last time. -/
theorem squeezeFactor_last (q : P × I) :
    squeezeFactor i₀ δ L (Fin.last n) q = 1 + (squeezeTime 1 q.2 : ℝ) * (δ q.1 - 1) := by
  simp [squeezeFactor]

/-- The factor of a timed direction before the last. -/
theorem squeezeFactor_of_le {r : Fin (n + 1)} (hr : i₀ ≤ r) (hr' : r < Fin.last n) (q : P × I) :
    squeezeFactor i₀ δ L r q = 1 + (squeezeTime 0 q.2 : ℝ) * (L q.1 - 1) := by
  simp [squeezeFactor, hr, hr'.ne]

/-- The factor of an untimed direction. -/
theorem squeezeFactor_of_lt {r : Fin (n + 1)} (hr : r < i₀) (q : P × I) :
    squeezeFactor i₀ δ L r q = 1 := by
  simp [squeezeFactor, (hr.trans_le (Fin.le_last i₀)).ne, hr.not_ge]

/-- A moving combination of one and a number in `(0, 1]` is between that number and one. -/
theorem one_add_mul_mem_Icc {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (t : I) :
    1 + (t : ℝ) * (x - 1) ∈ Icc x 1 := by
  obtain ⟨h₀, h₁⟩ := t.2
  constructor <;> nlinarith [hx.1, hx.2]

variable (hδ : ∀ s, δ s ∈ Ioc (0 : ℝ) 1) (hL : ∀ s, L s ∈ Ioc (0 : ℝ) 1)
include hδ hL

/-- The factors are positive and at most one. -/
theorem squeezeFactor_mem (r : Fin (n + 1)) (q : P × I) :
    squeezeFactor i₀ δ L r q ∈ Ioc (0 : ℝ) 1 := by
  rcases (Fin.le_last r).eq_or_lt with rfl | hr
  · rw [squeezeFactor_last]
    have h := one_add_mul_mem_Icc (hδ q.1) (squeezeTime 1 q.2)
    exact ⟨(hδ q.1).1.trans_le h.1, h.2⟩
  rcases lt_or_ge r i₀ with h | h
  · rw [squeezeFactor_of_lt h]
    exact ⟨one_pos, le_rfl⟩
  · rw [squeezeFactor_of_le h hr]
    have h := one_add_mul_mem_Icc (hL q.1) (squeezeTime 0 q.2)
    exact ⟨(hL q.1).1.trans_le h.1, h.2⟩

variable {k : Fin (n + 1) → ℕ}

variable (i₀) in
/-- The intervals squeezed about the times `v`. -/
def morseSqueezeGrid (D : MovingGrid P k) (v : C(P, Fin (n + 1) → ℝ)) : MovingGrid (P × I) k :=
  D.zoom ContinuousMap.fst (fun r ↦ ⟨fun q ↦ v q.1 r, by fun_prop⟩) (squeezeFactor i₀ δ L)
    fun r q ↦ (squeezeFactor_mem hδ hL r q).1

variable {D : MovingGrid P k} {v : C(P, Fin (n + 1) → ℝ)}

/-- The moving left ends. -/
theorem morseSqueezeGrid_lo (r : Fin (n + 1)) (j : Fin (k r + 1)) (q : P × I) :
    (morseSqueezeGrid i₀ hδ hL D v).lo r j q =
      v q.1 r + squeezeFactor i₀ δ L r q * (D.lo r j q.1 - v q.1 r) :=
  rfl

/-- The moving right ends. -/
theorem morseSqueezeGrid_hi (r : Fin (n + 1)) (j : Fin (k r + 1)) (q : P × I) :
    (morseSqueezeGrid i₀ hδ hL D v).hi r j q =
      v q.1 r + squeezeFactor i₀ δ L r q * (D.hi r j q.1 - v q.1 r) :=
  rfl

/-- The squeeze starts at the given intervals. -/
theorem morseSqueezeGrid_zero (r : Fin (n + 1)) (j : Fin (k r + 1)) (s : P) :
    (morseSqueezeGrid i₀ hδ hL D v).lo r j (s, 0) = D.lo r j s ∧
      (morseSqueezeGrid i₀ hδ hL D v).hi r j (s, 0) = D.hi r j s := by
  have e : squeezeFactor i₀ δ L r (s, 0) = 1 := by
    rcases (Fin.le_last r).eq_or_lt with rfl | hr
    · simp [squeezeFactor_last, (squeezeTime_ends 1).1]
    rcases lt_or_ge r i₀ with h | h
    · exact squeezeFactor_of_lt h _
    · simp [squeezeFactor_of_le h hr, (squeezeTime_ends 0).1]
  simp [morseSqueezeGrid_lo, morseSqueezeGrid_hi, e]

omit hδ hL in
/-- At the end the window has its factor, the timed directions before it theirs. -/
theorem squeezeFactor_one (s : P) :
    squeezeFactor i₀ δ L (Fin.last n) (s, 1) = δ s ∧
      ∀ r, i₀ ≤ r → r < Fin.last n → squeezeFactor i₀ δ L r (s, 1) = L s :=
  ⟨by simp [squeezeFactor_last, (squeezeTime_ends 1).2],
    fun r h h' ↦ by simp [squeezeFactor_of_le h h', (squeezeTime_ends 0).2]⟩

omit hδ hL in
/-- When a timed direction before the last moves, the window has its final factor. -/
theorem squeezeFactor_eq_one_or {r : Fin (n + 1)} (hr : r < Fin.last n) (q : P × I) :
    squeezeFactor i₀ δ L r q = 1 ∨ squeezeFactor i₀ δ L (Fin.last n) q = δ q.1 := by
  rcases squeezeTime_eq_zero_or q.2 with h | h
  · left
    rcases lt_or_ge r i₀ with h' | h'
    · exact squeezeFactor_of_lt h' _
    · simp [squeezeFactor_of_le h' hr, h]
  · exact Or.inr (by simp [squeezeFactor_last, h])

omit hδ in
/-- The rows move no further than their final factor. -/
theorem le_squeezeFactor {r : Fin (n + 1)} (hr : r < Fin.last n) (q : P × I) :
    L q.1 ≤ squeezeFactor i₀ δ L r q := by
  rcases lt_or_ge r i₀ with h | h
  · rw [squeezeFactor_of_lt h]
    exact (hL q.1).2
  · rw [squeezeFactor_of_le h hr]
    exact (one_add_mul_mem_Icc (hL q.1) _).1

/-- The moving intervals lie in the spans when the times do. -/
theorem morseSqueezeGrid_span {r : Fin (n + 1)} {q : P × I}
    (hv : v q.1 r ∈ Icc (D.lo r 0 q.1) (D.hi r (Fin.last _) q.1)) :
    D.lo r 0 q.1 ≤ (morseSqueezeGrid i₀ hδ hL D v).lo r 0 q ∧
      (morseSqueezeGrid i₀ hδ hL D v).hi r (Fin.last _) q ≤ D.hi r (Fin.last _) q.1 :=
  MovingGrid.zoom_span_bounds (D := D) (π := ContinuousMap.fst) hv (squeezeFactor_mem hδ hL r q).2

omit hδ hL in
/-- **The squeeze is natural**: along a map of parameters over which the intervals, times and
factors agree, so do the moving intervals. -/
theorem morseSqueezeGrid_eq {δ' L' : C(Q, ℝ)} (hδ : ∀ s, δ s ∈ Ioc (0 : ℝ) 1)
    (hL : ∀ s, L s ∈ Ioc (0 : ℝ) 1) (hδ' : ∀ t, δ' t ∈ Ioc (0 : ℝ) 1)
    (hL' : ∀ t, L' t ∈ Ioc (0 : ℝ) 1) {D' : MovingGrid Q k} {v' : C(Q, Fin (n + 1) → ℝ)}
    (g : C(Q, P)) (hgrid : ∀ r i t, D'.lo r i t = D.lo r i (g t) ∧ D'.hi r i t = D.hi r i (g t))
    (hv : ∀ t, v' t = v (g t)) (hδe : ∀ t, δ' t = δ (g t)) (hLe : ∀ t, L' t = L (g t)) :
    morseSqueezeGrid i₀ hδ' hL' D' v' =
      (morseSqueezeGrid i₀ hδ hL D v).comap (g.prodMap (ContinuousMap.id I)) := by
  have hΛ : ∀ r (z : Q × I), squeezeFactor i₀ δ' L' r z = squeezeFactor i₀ δ L r (g z.1, z.2) :=
    fun r z ↦ by simp only [squeezeFactor]; split_ifs <;> simp [hδe, hLe]
  have key : ∀ r i (z : Q × I),
      (morseSqueezeGrid i₀ hδ' hL' D' v').lo r i z =
          (morseSqueezeGrid i₀ hδ hL D v).lo r i (g z.1, z.2) ∧
        (morseSqueezeGrid i₀ hδ' hL' D' v').hi r i z =
          (morseSqueezeGrid i₀ hδ hL D v).hi r i (g z.1, z.2) := fun r i z ↦ by
    simp only [morseSqueezeGrid_lo, morseSqueezeGrid_hi, hΛ, (hgrid r i z.1).1, (hgrid r i z.1).2,
      hv, and_self]
  unfold MovingGrid.comap morseSqueezeGrid MovingGrid.zoom
  congr 1 <;> (funext r i; refine ContinuousMap.ext fun z ↦ ?_)
  exacts [(key r i z).1, (key r i z).2]

end CobordismGeneral.Generation
