/-
The knot made of the core of a band and a polygon below it in the collar of the wall.
-/
import Canon.Bridge.Proofs.Skein.Marked.NullLoop.WallArc
import Canon.Bridge.Proofs.Skein.Marked.NullLoop.Circle
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# A band and the knot through its core and the collar of the wall

A straight band over a collar of the wall and a polygon in the lifted wall between its two ends
give a knot: the core of the band down to the depth `R / 2`, and below it the polygon at the
depth `ρ u`, which falls to its minimum while the polygon runs along its first edge and then
rises.

## Main definitions and results

* `Skein.MarkedBridge.NullLoop.WallBand`: the band, the collar and the set to be avoided.
* `Skein.MarkedBridge.NullLoop.WallBand.knot`: the knot, smooth, embedded and immersed.
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge.NullLoop

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The domain of the coordinates `(depth, (angle, height))` of a collar of the wall. -/
def collarDom (R : ℝ) : Set (ℝ × ℝ × ℝ) := Icc 0 R ×ˢ univ

/-- The unit square. -/
def unitSquare : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

/-- The depth to which the compression number `ε` sends the depth `r`. -/
def squeeze (R ε r : ℝ) : ℝ := R / 2 + ε * (R / 16) + r / R * (R - (R / 2 + ε * (R / 16)))

/-- A square `Q` between an arc `k` and the wall, a collar `K` of depth `R` over which `k` and the
set `X` are straight, and compressions `C ε` which move the collar inwards, to the depths above
`R / 2 + ε * R / 16`.  The three other sides of the square run along the arc `γ` of the wall,
straight next to its ends; `W` is a set containing the interior parts. -/
structure WallBand (I : ModelWithCorners ℝ E H) (K : ℝ × ℝ × ℝ → M) (R : ℝ) (k : ℝ → M)
    (Q : ℝ × ℝ → M) (C : ℝ × M → M) (γ : ℝ → ℝ × ℝ) (X W : Set M) : Prop where
  pos : 0 < R
  lt_half : R < 1 / 2
  K_cont : ContinuousOn K (collarDom R)
  K_smooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ K (Ioo 0 R ×ˢ univ)
  K_imm : ∀ p ∈ Ioo 0 R ×ˢ (univ : Set (ℝ × ℝ)), Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I K p)
  K_per : ∀ r ∈ Icc 0 R, ∀ x l, K (r, x + deck l) = K (r, x)
  K_inj : ∀ r ∈ Icc 0 R, ∀ r' ∈ Icc 0 R, ∀ x x', K (r, x) = K (r', x') →
    r = r' ∧ ∃ l, x = x' + deck l
  K_mem : ∀ r ∈ Ioc 0 R, ∀ x, K (r, x) ∈ W
  X_closed : IsClosed X
  X_straight : ∀ r ∈ Icc 0 R, ∀ x, K (r, x) ∈ X ↔ K (0, x) ∈ X
  k_smooth : ContMDiffOn 𝓘(ℝ) I ∞ k (Ioo 0 1)
  k_imm : ∀ t ∈ Ioo (0 : ℝ) 1, Injective (mfderiv 𝓘(ℝ) I k t)
  k_inj : InjOn k (Icc 0 1)
  k_avoid : ∀ t ∈ Icc (0 : ℝ) 1, k t ∉ X
  k_mem : ∀ t ∈ Ioo (0 : ℝ) 1, k t ∈ W
  k_start : ∀ t ∈ Icc 0 R, k t = K (t, γ 3)
  k_stop : ∀ t ∈ Icc 0 R, k (1 - t) = K (t, γ 0)
  k_collar : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ collarDom R, k t = K q → t ≤ R ∨ 1 - R ≤ t
  γ_cont : ContinuousOn γ (Icc 0 3)
  γ_inj : ∀ t ∈ Icc (0 : ℝ) 3, ∀ t' ∈ Icc (0 : ℝ) 3, ∀ l : ℤ, γ t = γ t' + deck l → t = t'
  γ_avoid : ∀ t ∈ Icc (0 : ℝ) 3, K (0, γ t) ∉ X
  γ_lineA : ∀ t ∈ Icc (0 : ℝ) 1, γ t = γ 0 + t • (γ 1 - γ 0)
  γ_lineB : ∀ t ∈ Icc (2 : ℝ) 3, γ t = γ 3 + (3 - t) • (γ 2 - γ 3)
  Q_cont : ContinuousOn Q unitSquare
  Q_bottom : ∀ t ∈ Icc (0 : ℝ) 1, Q (t, 0) = k t
  Q_right : ∀ s ∈ Icc (0 : ℝ) 1, Q (1, s) = K (0, γ s)
  Q_top : ∀ t ∈ Icc (0 : ℝ) 1, Q (1 - t, 1) = K (0, γ (1 + t))
  Q_left : ∀ s ∈ Icc (0 : ℝ) 1, Q (0, 1 - s) = K (0, γ (2 + s))
  Q_off_core : ∀ p ∈ unitSquare, 0 < p.2 → Q p ∉ k '' Icc 0 1
  Q_avoid : ∀ p ∈ unitSquare, Q p ∉ X
  C_cont : ContinuousOn C (Icc 0 1 ×ˢ univ)
  C_collar : ∀ ε ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc 0 R, ∀ x,
    C (ε, K (r, x)) = K (squeeze R ε r, x)
  C_off : ∀ ε ∈ Icc (0 : ℝ) 1, ∀ p, p ∉ K '' collarDom R → C (ε, p) = p
  C_mem : ∀ ε ∈ Icc (0 : ℝ) 1, ∀ p ∈ unitSquare, 0 < p.2 → C (ε, Q p) ∈ W

variable {I : ModelWithCorners ℝ E H} {K : ℝ × ℝ × ℝ → M} {R : ℝ} {k : ℝ → M}
  {Q : ℝ × ℝ → M} {C : ℝ × M → M} {γ : ℝ → ℝ × ℝ} {X W : Set M}

/-- The positions of the wall where the collar meets `X`. -/
def wallTrace (K : ℝ × ℝ × ℝ → M) (X : Set M) : Set (ℝ × ℝ) := {x | K (0, x) ∈ X}

/-- The period of the knot. -/
def period (R : ℝ) : ℝ := 1 - R / 2

/-- The half width of the turn at the bottom of the knot. -/
def turnWidth (R : ℝ) (n : ℕ) : ℝ := R / (16 * n)

/-- The time of the polygon at the time `u` of the knot. -/
def wallClock (R : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  1 / 2 + (u - (1 - R / 4)) / (2 * turnWidth R n)

/-- A smoothed absolute value, exact outside `(-β, β)`. -/
def smoothAbs (β x : ℝ) : ℝ := x * (2 * smoothTransition ((x + β) / (2 * β)) - 1)

/-- The depth of the knot in the collar. -/
def wallDepth (R : ℝ) (n : ℕ) (u : ℝ) : ℝ := R / 4 + smoothAbs (turnWidth R n) (u - (1 - R / 4))

/-- The position of the knot in the wall. -/
def wallPos (R : ℝ) (v : ℕ → ℝ × ℝ) (n : ℕ) (u : ℝ) : ℝ × ℝ := polyCurve v n (wallClock R n u)

/-- The part of the knot in the collar. -/
def wallCurve (K : ℝ × ℝ × ℝ → M) (R : ℝ) (v : ℕ → ℝ × ℝ) (n : ℕ) (u : ℝ) : M :=
  K (wallDepth R n u, wallPos R v n u)

/-- One turn of the knot. -/
def knotTurn (K : ℝ × ℝ × ℝ → M) (R : ℝ) (k : ℝ → M) (v : ℕ → ℝ × ℝ) (n : ℕ) (u : ℝ) : M :=
  if u ≤ 1 - 3 * R / 8 then k u else wallCurve K R v n u

/-- The knot. -/
def knot (K : ℝ × ℝ × ℝ → M) (R : ℝ) (k : ℝ → M) (v : ℕ → ℝ × ℝ) (n : ℕ) (hR : 0 < period R) :
    ℝ → M :=
  periodicExt (knotTurn K R k v n) hR (R / 2)

section Abs

variable {β : ℝ}

/-- Outside `(-β, β)` it is the absolute value. -/
theorem smoothAbs_of_le (hβ : 0 < β) {x : ℝ} (hx : β ≤ x) : smoothAbs β x = x := by
  rw [smoothAbs, smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)]
  ring

/-- It is even. -/
theorem smoothAbs_neg (hβ : 0 < β) (x : ℝ) : smoothAbs β (-x) = smoothAbs β x := by
  rw [smoothAbs, smoothAbs, show (-x + β) / (2 * β) = 1 - (x + β) / (2 * β) by field_simp; ring,
    smoothTransition_one_sub]
  ring

/-- It is nonnegative and below its bound. -/
theorem smoothAbs_mem (hβ : 0 < β) {x : ℝ} (hx : 0 ≤ x) : smoothAbs β x ∈ Icc 0 x := by
  have h1 := smoothTransition.le_one ((x + β) / (2 * β))
  have h2 : 1 / 2 ≤ smoothTransition ((x + β) / (2 * β)) := by
    rw [← smoothTransition_half]
    exact smoothTransition.monotone (by rw [le_div_iff₀ (by linarith)]; linarith)
  rw [smoothAbs]
  constructor <;> nlinarith

/-- It is strictly increasing on the right half line. -/
theorem strictMonoOn_smoothAbs (hβ : 0 < β) : StrictMonoOn (smoothAbs β) (Ici 0) := by
  intro x (hx : 0 ≤ x) y _ hxy
  have hy : 0 < y := hx.trans_lt hxy
  have h1 : 1 / 2 < smoothTransition ((y + β) / (2 * β)) := half_lt_smoothTransition (by
    rw [lt_div_iff₀ (by linarith)]; linarith)
  have h2 : smoothTransition ((x + β) / (2 * β)) ≤ smoothTransition ((y + β) / (2 * β)) :=
    smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith))
  rw [smoothAbs, smoothAbs]
  nlinarith

/-- Away from zero its derivative has the sign of the point. -/
theorem exists_deriv_smoothAbs (hβ : 0 < β) {x : ℝ} (hx : x ≠ 0) :
    ∃ d, 0 < d * x ∧ HasDerivAt (smoothAbs β) d x := by
  have hσ : HasDerivAt smoothTransition (deriv smoothTransition ((x + β) / (2 * β)))
      ((x + β) / (2 * β)) :=
    ((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  have hl : HasDerivAt (fun y : ℝ => (y + β) / (2 * β)) (1 / (2 * β)) x :=
    ((hasDerivAt_id x).add_const β).div_const _
  have h := (hasDerivAt_id x).mul (((hσ.comp x hl).const_mul 2).sub_const 1)
  refine ⟨_, ?_, h⟩
  have hd := smoothTransition.monotone.deriv_nonneg (x := (x + β) / (2 * β))
  have hd' : 0 ≤ deriv smoothTransition ((x + β) / (2 * β)) * (1 / (2 * β)) := by positivity
  simp only [Function.comp_apply, id_eq, one_mul]
  set D := deriv smoothTransition ((x + β) / (2 * β)) * (1 / (2 * β))
  set σ := smoothTransition ((x + β) / (2 * β)) with hσ'
  have hxx : 0 ≤ x * x * (2 * D) := mul_nonneg (mul_self_nonneg x) (by linarith)
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have : σ < 1 / 2 := smoothTransition_lt_half (by
      rw [div_lt_iff₀ (by linarith)]; linarith)
    nlinarith [mul_pos (show 0 < 1 - 2 * σ by linarith) (neg_pos.2 hneg)]
  · have : 1 / 2 < σ := half_lt_smoothTransition (by
      rw [lt_div_iff₀ (by linarith)]; linarith)
    nlinarith [mul_pos (show 0 < 2 * σ - 1 by linarith) hpos]

/-- It is smooth. -/
theorem contDiff_smoothAbs (β : ℝ) : ContDiff ℝ ∞ (smoothAbs β) :=
  contDiff_id.mul ((contDiff_const.mul (smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const _))).sub contDiff_const)

end Abs

variable {v : ℕ → ℝ × ℝ} {n : ℕ}

omit [TopologicalSpace M] in
/-- Below `1 - 3 R / 8` one turn of the knot is the core. -/
theorem knotTurn_eq_core {u : ℝ} (hu : u ≤ 1 - 3 * R / 8) :
    knotTurn K R k v n u = k u := if_pos hu

/-- The position and depth of the wall part are smooth. -/
theorem contDiff_wallPair :
    ContDiff ℝ ∞ fun u => (wallDepth R n u, wallPos R v n u) :=
  (contDiff_const.add ((contDiff_smoothAbs _).comp (contDiff_id.sub contDiff_const))).prodMk
    ((contDiff_polyCurve v n).comp
      (contDiff_const.add ((contDiff_id.sub contDiff_const).div_const _)))

/-- Equal positions modulo the translations come from equal clamped times of the polygon. -/
theorem IsWallPolygon.clamp_eq {Y : Set (ℝ × ℝ)} (hv : IsWallPolygon Y γ v n) {p q : ℝ} {k : ℤ}
    (he : polyCurve v n p = polyCurve v n q + deck k) :
    max 0 (min p n) = max 0 (min q n) := by
  have hcl : ∀ x, polyCurve v n x = polyCurve v n (max 0 (min x n)) := fun x => by
    rcases le_total x 0 with hx | hx
    · rw [max_eq_left ((min_le_left _ _).trans hx), polyCurve_of_nonpos hx,
        polyCurve_of_nonpos le_rfl]
    · rcases le_total x n with hx' | hx'
      · rw [min_eq_left hx', max_eq_right hx]
      · rw [min_eq_right hx', max_eq_right (Nat.cast_nonneg n), polyCurve_of_le hx',
          polyCurve_of_le le_rfl]
  have hm : ∀ x : ℝ, max 0 (min x n) ∈ Icc (0 : ℝ) n := fun x =>
    ⟨le_max_left _ _, max_le (Nat.cast_nonneg n) (min_le_right _ _)⟩
  exact hv.injective _ (hm p) _ (hm q) k (by rw [← hcl, ← hcl]; exact he)

namespace WallBand

/-- The trace of `X` on the wall is closed. -/
theorem isClosed_wallTrace (h : WallBand I K R k Q C γ X W) : IsClosed (wallTrace K X) :=
  h.X_closed.preimage (h.K_cont.comp_continuous (continuous_const.prodMk continuous_id)
    fun _ => ⟨⟨le_rfl, h.pos.le⟩, mem_univ _⟩)

/-- The arc meets the collar only in its straight parts. -/
theorem eq_of_k_eq_K (h : WallBand I K R k Q C γ X W) {t r : ℝ} {x : ℝ × ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc 0 R) (he : k t = K (r, x)) :
    (t = r ∧ ∃ l, x = γ 3 + deck l) ∨ (t = 1 - r ∧ ∃ l, x = γ 0 + deck l) := by
  rcases h.k_collar t ht (r, x) ⟨hr, mem_univ _⟩ he with h1 | h1
  · rw [h.k_start t ⟨ht.1, h1⟩] at he
    obtain ⟨h2, l, hl⟩ := h.K_inj r hr t ⟨ht.1, h1⟩ _ _ he.symm
    exact Or.inl ⟨h2.symm, l, hl⟩
  · have ht' : 1 - t ∈ Icc 0 R := ⟨by linarith [ht.2], by linarith⟩
    rw [← sub_sub_cancel 1 t, h.k_stop (1 - t) ht'] at he
    obtain ⟨h2, l, hl⟩ := h.K_inj r hr _ ht' _ _ he.symm
    exact Or.inr ⟨by linarith, l, hl⟩

/-- The period is positive. -/
theorem period_pos (h : WallBand I K R k Q C γ X W) : 0 < period R := by
  rw [period]; linarith [h.pos, h.lt_half]

section Wall

variable (h : WallBand I K R k Q C γ X W) (hv : IsWallPolygon (wallTrace K X) γ v n)
include h hv

/-- The turn is short. -/
theorem turnWidth_mem : 0 < turnWidth R n ∧ turnWidth R n ≤ R / 16 ∧
    (2 * (n : ℝ) - 1) * turnWidth R n ≤ R / 8 := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hv.pos
  refine ⟨div_pos h.pos (by positivity), ?_, ?_⟩
  · rw [turnWidth, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [h.pos]
  · rw [turnWidth, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [h.pos]

/-- Before the polygon starts the knot is straight below the first end. -/
theorem wall_before {u : ℝ} (hu : u ≤ 1 - 5 * R / 16) :
    wallDepth R n u = 1 - u ∧ wallPos R v n u = γ 0 ∧ wallClock R n u ≤ 0 := by
  obtain ⟨hβ, hβ', -⟩ := h.turnWidth_mem hv
  have hx : turnWidth R n ≤ -(u - (1 - R / 4)) := by linarith
  have hc : wallClock R n u ≤ 0 := by
    have : (u - (1 - R / 4)) / (2 * turnWidth R n) ≤ -(1 / 2) := by
      rw [div_le_iff₀ (by linarith)]; linarith
    rw [wallClock]; linarith
  refine ⟨?_, by rw [wallPos, polyCurve_of_nonpos hc, hv.first], hc⟩
  rw [wallDepth, ← smoothAbs_neg hβ, smoothAbs_of_le hβ hx]
  ring

/-- After the polygon the knot is straight below the last end. -/
theorem wall_after {u : ℝ} (hu : 1 - R / 8 ≤ u) :
    wallDepth R n u = u - period R ∧ wallPos R v n u = γ 3 ∧ (n : ℝ) ≤ wallClock R n u := by
  obtain ⟨hβ, hβ', hβn⟩ := h.turnWidth_mem hv
  have hx : turnWidth R n ≤ u - (1 - R / 4) := by linarith [h.pos]
  have hc : (n : ℝ) ≤ wallClock R n u := by
    have : (n : ℝ) - 1 / 2 ≤ (u - (1 - R / 4)) / (2 * turnWidth R n) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    rw [wallClock]; linarith
  refine ⟨?_, by rw [wallPos, polyCurve_of_le hc, hv.last], hc⟩
  rw [wallDepth, smoothAbs_of_le hβ hx, period]
  ring

/-- The depth in the collar stays between a quarter of `R` and its value at the two ends. -/
theorem wallDepth_mem (u : ℝ) :
    wallDepth R n u ∈ Icc (R / 4) (R / 4 + |u - (1 - R / 4)|) := by
  obtain ⟨hβ, -, -⟩ := h.turnWidth_mem hv
  have key : ∀ x, smoothAbs (turnWidth R n) x ∈ Icc 0 |x| := fun x => by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; exact smoothAbs_mem hβ hx
    · rw [abs_of_nonpos hx, ← smoothAbs_neg hβ]; exact smoothAbs_mem hβ (neg_nonneg.2 hx)
  obtain ⟨h1, h2⟩ := key (u - (1 - R / 4))
  exact ⟨by rw [wallDepth]; linarith, by rw [wallDepth]; linarith⟩

/-- On the wall part the depth is at most `R / 2`, and it is `R / 2` only at its two ends. -/
theorem wallDepth_lt {u : ℝ} (hu : u ∈ Ioo (1 - R / 2) 1) : wallDepth R n u < R / 2 := by
  refine (h.wallDepth_mem hv u).2.trans_lt ?_
  have : |u - (1 - R / 4)| < R / 4 := abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  linarith

/-- The depth falls before the turn. -/
theorem wallDepth_strictAntiOn : StrictAntiOn (wallDepth R n) (Iic (1 - R / 4)) := by
  obtain ⟨hβ, -, -⟩ := h.turnWidth_mem hv
  intro x (hx : x ≤ 1 - R / 4) y (hy : y ≤ 1 - R / 4) hxy
  have := strictMonoOn_smoothAbs hβ (show -(y - (1 - R / 4)) ∈ Ici 0 by simpa using hy)
    (show -(x - (1 - R / 4)) ∈ Ici 0 by simpa using hx) (by linarith)
  rw [smoothAbs_neg hβ, smoothAbs_neg hβ] at this
  rw [wallDepth, wallDepth]
  linarith

/-- The depth rises after the turn. -/
theorem wallDepth_strictMonoOn : StrictMonoOn (wallDepth R n) (Ici (1 - R / 4)) := by
  obtain ⟨hβ, -, -⟩ := h.turnWidth_mem hv
  intro x (hx : 1 - R / 4 ≤ x) y (hy : 1 - R / 4 ≤ y) hxy
  have := strictMonoOn_smoothAbs hβ (show x - (1 - R / 4) ∈ Ici 0 by simpa using hx)
    (show y - (1 - R / 4) ∈ Ici 0 by simpa using hy) (by linarith)
  rw [wallDepth, wallDepth]
  linarith

/-- The clock increases. -/
theorem wallClock_strictMono : StrictMono (wallClock R n) := fun x y hxy => by
  have := h.turnWidth_mem hv
  rw [wallClock, wallClock]
  gcongr
  linarith

/-- Two times of the wall part with the same position and depth coincide. -/
theorem wall_inj {u u' : ℝ} {l : ℤ} (hd : wallDepth R n u = wallDepth R n u')
    (he : wallPos R v n u = wallPos R v n u' + deck l) : u = u' := by
  have hmono := h.wallClock_strictMono hv
  have hmid : wallClock R n (1 - R / 4) = 1 / 2 := by simp [wallClock]
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hv.pos
  by_contra hne
  -- on one side of the turn the depth decides; across it the clamped clock decides
  rcases le_total u (1 - R / 4) with h1 | h1 <;> rcases le_total u' (1 - R / 4) with h2 | h2
  · exact hne ((h.wallDepth_strictAntiOn hv).injOn h1 h2 hd)
  rotate_right
  · exact hne ((h.wallDepth_strictMonoOn hv).injOn h1 h2 hd)
  all_goals
    have hc := hv.clamp_eq he
    have e1 := hmono.monotone h1
    have e2 := hmono.monotone h2
    rw [hmid] at e1 e2
  · rw [min_eq_left (show wallClock R n u ≤ n by linarith),
      max_eq_right (le_min (by linarith) (by linarith) : (0 : ℝ) ≤ min (wallClock R n u') n)] at hc
    rcases le_total (wallClock R n u') n with h3 | h3
    · rw [min_eq_left h3] at hc
      rcases le_total (wallClock R n u) 0 with h4 | h4
      · rw [max_eq_left h4] at hc; linarith
      · rw [max_eq_right h4] at hc; exact hne (hmono.injective hc)
    · rw [min_eq_right h3] at hc
      rcases le_total (wallClock R n u) 0 with h4 | h4
      · rw [max_eq_left h4] at hc; linarith
      · rw [max_eq_right h4] at hc; linarith
  · rw [min_eq_left (show wallClock R n u' ≤ n by linarith),
      max_eq_right (le_min (by linarith) (by linarith) : (0 : ℝ) ≤ min (wallClock R n u) n)] at hc
    rcases le_total (wallClock R n u) n with h3 | h3
    · rw [min_eq_left h3] at hc
      rcases le_total (wallClock R n u') 0 with h4 | h4
      · rw [max_eq_left h4] at hc; linarith
      · rw [max_eq_right h4] at hc; exact hne (hmono.injective hc)
    · rw [min_eq_right h3] at hc
      rcases le_total (wallClock R n u') 0 with h4 | h4
      · rw [max_eq_left h4] at hc; linarith
      · rw [max_eq_right h4] at hc; linarith

/-- Over `(1 - R, 1 + R / 8)` one turn of the knot is the wall part. -/
theorem knotTurn_eq_wallCurve {u : ℝ} (hu : 1 - R < u) :
    knotTurn K R k v n u = wallCurve K R v n u := by
  rw [knotTurn]
  split_ifs with hle
  · obtain ⟨h1, h2, -⟩ := h.wall_before hv (show u ≤ 1 - 5 * R / 16 by linarith [h.pos])
    have := h.k_stop (1 - u) ⟨by linarith [h.pos], by linarith⟩
    rw [sub_sub_cancel] at this
    rw [wallCurve, h1, h2, this]
  · rfl

/-- One turn repeats itself after the period. -/
theorem knotTurn_add_period {u : ℝ} (hu : u ∈ Ioo (R / 2 - R / 8) (R / 2 + R / 8)) :
    knotTurn K R k v n (u + period R) = knotTurn K R k v n u := by
  have hR := h.pos
  have hR' := h.lt_half
  rw [knotTurn_eq_core (show u ≤ 1 - 3 * R / 8 by linarith [hu.2]),
    h.knotTurn_eq_wallCurve hv (show 1 - R < u + period R by rw [period]; linarith [hu.1]),
    h.k_start u ⟨by linarith [hu.1], by linarith [hu.2]⟩, wallCurve]
  obtain ⟨h1, h2, -⟩ :=
    h.wall_after hv (show 1 - R / 8 ≤ u + period R by rw [period]; linarith [hu.1])
  rw [h1, h2, add_sub_cancel_right]

/-- The wall part is in the open collar. -/
theorem wallDom {u : ℝ} (hu : u ∈ Ioo (1 - R) (1 + R / 4)) :
    (wallDepth R n u, wallPos R v n u) ∈ Ioo 0 R ×ˢ (univ : Set (ℝ × ℝ)) := by
  obtain ⟨h1, h2⟩ := h.wallDepth_mem hv u
  have : |u - (1 - R / 4)| < 3 * R / 4 := abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2, h.pos]⟩
  exact ⟨⟨by linarith [h.pos], by linarith⟩, mem_univ _⟩

/-- One turn is smooth on a neighbourhood of a period. -/
theorem contMDiffOn_knotTurn :
    ContMDiffOn 𝓘(ℝ) I ∞ (knotTurn K R k v n)
      (Ioo (R / 2 - R / 8) (R / 2 + period R + R / 8)) := by
  have hR := h.pos
  have hR' := h.lt_half
  rintro u ⟨hu1, hu2⟩
  rw [period] at hu2
  refine ContMDiffAt.contMDiffWithinAt ?_
  rcases lt_or_ge u (1 - 3 * R / 8) with hlt | hge
  · refine ((h.k_smooth.contMDiffAt (isOpen_Ioo.mem_nhds
      ⟨by linarith, by linarith⟩)).congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_Iio.mem_nhds hlt] with x hx using knotTurn_eq_core (le_of_lt hx)
  · have hK := h.K_smooth.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      (h.wallDom hv (u := u) ⟨by linarith, by linarith⟩))
    refine (hK.comp u contDiff_wallPair.contMDiff.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds (show 1 - R < u by linarith)] with x hx
      using h.knotTurn_eq_wallCurve hv hx

/-- One turn is immersed. -/
theorem injective_mfderiv_knotTurn {u : ℝ} (hu : u ∈ Ico (R / 2) (R / 2 + period R)) :
    Injective (mfderiv 𝓘(ℝ) I (knotTurn K R k v n) u) := by
  have hR := h.pos
  have hR' := h.lt_half
  obtain ⟨hβ, hβ', -⟩ := h.turnWidth_mem hv
  obtain ⟨hu1, hu2⟩ := hu
  rw [period] at hu2
  rcases lt_or_ge u (1 - 3 * R / 8) with hlt | hge
  · rw [(show knotTurn K R k v n =ᶠ[𝓝 u] fun x => k x by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with x hx using
        knotTurn_eq_core (le_of_lt hx)).mfderiv_eq]
    exact h.k_imm u ⟨by linarith, by linarith⟩
  rw [(show knotTurn K R k v n =ᶠ[𝓝 u] K ∘ fun x => (wallDepth R n x, wallPos R v n x) by
    filter_upwards [isOpen_Ioi.mem_nhds (show 1 - R < u by linarith)] with x hx
      using h.knotTurn_eq_wallCurve hv hx).mfderiv_eq]
  have hdom := h.wallDom hv (u := u) ⟨by linarith, by linarith⟩
  have hK := ((h.K_smooth.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hdom)
    ).mdifferentiableAt (by simp)).hasMFDerivAt
  -- the velocity in the coordinates does not vanish
  have hclock : HasDerivAt (wallClock R n) (1 / (2 * turnWidth R n)) u :=
    (((hasDerivAt_id u).sub_const (1 - R / 4)).div_const _).const_add (1 / 2)
  have hP : HasDerivAt (wallPos R v n)
      ((1 / (2 * turnWidth R n)) • deriv (polyCurve v n) (wallClock R n u)) u :=
    (((contDiff_polyCurve v n).differentiable (by simp) _).hasDerivAt.scomp u hclock)
  obtain ⟨d, hρ, hne⟩ : ∃ d, HasDerivAt (wallDepth R n) d u ∧
      (d, (1 / (2 * turnWidth R n)) • deriv (polyCurve v n) (wallClock R n u)) ≠
        ((0, 0) : ℝ × ℝ × ℝ) := by
    rcases eq_or_ne u (1 - R / 4) with rfl | hne
    · refine ⟨_, ((((contDiff_smoothAbs (turnWidth R n)).differentiable (by simp) _).hasDerivAt.comp
        (1 - R / 4) ((hasDerivAt_id _).sub_const (1 - R / 4))).const_add (R / 4)), fun he => ?_⟩
      have h2 := congrArg Prod.snd he
      rw [show wallClock R n (1 - R / 4) = 1 / 2 by simp [wallClock],
        (hasDerivAt_polyCurve hv.pos (show (1 / 2 : ℝ) ∈ Ioo ((0 : ℕ) : ℝ) ((0 : ℕ) + 1) by
          norm_num)).deriv, Nat.cast_zero, sub_zero, smul_smul, smul_eq_zero, zero_add,
        hv.dirA] at h2
      rcases h2 with h2 | h2
      · exact (mul_pos (by positivity) (deriv_smoothTransition_pos (by norm_num) (by norm_num))).ne'
          h2
      · rw [smul_eq_zero, sub_eq_zero] at h2
        rcases h2 with h2 | h2
        · exact hv.cA_pos.ne' h2
        · have := h.γ_inj 1 ⟨by norm_num, by norm_num⟩ 0 ⟨le_rfl, by norm_num⟩ 0 (by simpa using h2)
          norm_num at this
    · obtain ⟨d, hd, hd'⟩ := exists_deriv_smoothAbs hβ (sub_ne_zero.2 hne)
      refine ⟨d * 1, (hd'.comp u ((hasDerivAt_id u).sub_const (1 - R / 4))).const_add (R / 4),
        fun he => (left_ne_zero_of_mul hd.ne') ?_⟩
      simpa using congrArg Prod.fst he
  have hcd : HasFDerivAt (fun x => (wallDepth R n x, wallPos R v n x)) _ u :=
    hρ.hasFDerivAt.prodMk hP.hasFDerivAt
  have hc := hcd.hasMFDerivAt
  rw [(HasMFDerivAt.comp u hK hc).mfderiv]
  intro a b hab
  have := h.K_imm _ hdom hab
  exact smul_left_injective ℝ hne this

/-- The two ends of the wall part. -/
theorem wall_ends :
    wallDepth R n (1 - R / 2) = R / 2 ∧ wallPos R v n (1 - R / 2) = γ 0 ∧
      wallDepth R n 1 = R / 2 ∧ wallPos R v n 1 = γ 3 := by
  have hR := h.pos
  obtain ⟨h1, h2, -⟩ := h.wall_before hv (show 1 - R / 2 ≤ 1 - 5 * R / 16 by linarith)
  obtain ⟨h3, h4, -⟩ := h.wall_after hv (show 1 - R / 8 ≤ (1 : ℝ) by linarith)
  exact ⟨by rw [h1]; ring, h2, by rw [h3, period]; ring, h4⟩

/-- On `[R / 2, 1]` the knot is one turn. -/
theorem knot_eq {u : ℝ} (hu : u ∈ Icc (R / 2) 1) :
    knot K R k v n h.period_pos u = knotTurn K R k v n u :=
  periodicExt_eq _ _ (h.knotTurn_add_period hv ⟨by linarith [h.pos], by linarith [h.pos]⟩)
    ⟨hu.1, by rw [period]; linarith [hu.2]⟩

/-- The knot is smooth. -/
theorem contMDiff_knot : ContMDiff 𝓘(ℝ) I ∞ (knot K R k v n h.period_pos) :=
  contMDiff_periodicExt _ (δ := R / 8) (by linarith [h.pos])
    (by rw [period]; linarith [h.lt_half]) (fun _ hu => h.knotTurn_add_period hv hu)
    (h.contMDiffOn_knotTurn hv)

/-- The knot is immersed. -/
theorem injective_mfderiv_knot (u : ℝ) :
    Injective (mfderiv 𝓘(ℝ) I (knot K R k v n h.period_pos) u) :=
  injective_mfderiv_periodicExt _ (δ := R / 8) (by linarith [h.pos])
    (by rw [period]; linarith [h.lt_half]) (fun _ hu => h.knotTurn_add_period hv hu)
    (h.contMDiffOn_knotTurn hv) (fun _ hw => h.injective_mfderiv_knotTurn hv hw) u

/-- One turn is injective. -/
theorem injOn_knotTurn : InjOn (knotTurn K R k v n) (Ico (R / 2) 1) := by
  have hR := h.pos
  have hR' := h.lt_half
  have key : ∀ u u', u ∈ Ico (R / 2) 1 → u' ∈ Ico (R / 2) 1 → u ≤ 1 - 3 * R / 8 →
      1 - 3 * R / 8 < u' → knotTurn K R k v n u = knotTurn K R k v n u' → False := by
    intro u u' hu hu' hle hlt he
    rw [knotTurn_eq_core hle, h.knotTurn_eq_wallCurve hv (by linarith)] at he
    have hρ : wallDepth R n u' < R / 2 :=
      h.wallDepth_lt hv ⟨by linarith, hu'.2⟩
    have hρ0 := (h.wallDepth_mem hv u').1
    rcases h.eq_of_k_eq_K ⟨by linarith [hu.1], by linarith⟩ ⟨by linarith, by linarith⟩ he with
      ⟨h1, -⟩ | ⟨h1, l, hk⟩
    · linarith [hu.1]
    · have hd : wallDepth R n u = wallDepth R n u' := by
        rw [(h.wall_before hv (u := u) (by linarith)).1]; linarith
      have := h.wall_inj hv (l := -l) hd (by
        rw [(h.wall_before hv (u := u) (by linarith)).2.1, hk, deck_neg, add_neg_cancel_right])
      linarith
  intro u hu u' hu' he
  rcases le_or_gt u (1 - 3 * R / 8) with h1 | h1 <;>
    rcases le_or_gt u' (1 - 3 * R / 8) with h2 | h2
  · rw [knotTurn_eq_core h1, knotTurn_eq_core h2] at he
    exact h.k_inj ⟨by linarith [hu.1], hu.2.le⟩ ⟨by linarith [hu'.1], hu'.2.le⟩ he
  · exact (key u u' hu hu' h1 h2 he).elim
  · exact (key u' u hu' hu h2 h1 he.symm).elim
  · rw [h.knotTurn_eq_wallCurve hv (by linarith), h.knotTurn_eq_wallCurve hv (by linarith)] at he
    have hd : ∀ x, 1 - 3 * R / 8 < x → x < 1 → wallDepth R n x ∈ Icc 0 R := fun x hx hx' =>
      ⟨by linarith [(h.wallDepth_mem hv x).1],
        by linarith [h.wallDepth_lt hv ⟨show 1 - R / 2 < x by linarith, hx'⟩]⟩
    obtain ⟨h3, k, hk⟩ := h.K_inj _ (hd u h1 hu.2) _ (hd u' h2 hu'.2) _ _ he
    exact h.wall_inj hv h3 hk

/-- The knot takes equal values only at times differing by periods. -/
theorem knot_eq_iff {u u' : ℝ} :
    knot K R k v n h.period_pos u = knot K R k v n h.period_pos u' ↔
      ∃ k : ℤ, u' = u + k * period R := by
  have hT := h.period_pos
  have hper : Periodic (knot K R k v n hT) (period R) := periodic_periodicExt _ _ _
  constructor
  · intro he
    obtain ⟨m, hm⟩ : ∃ m : ℤ, toIcoMod hT (R / 2) u = u - m * period R :=
      ⟨toIcoDiv hT (R / 2) u, by rw [toIcoMod, zsmul_eq_mul]⟩
    obtain ⟨m', hm'⟩ : ∃ m' : ℤ, toIcoMod hT (R / 2) u' = u' - m' * period R :=
      ⟨toIcoDiv hT (R / 2) u', by rw [toIcoMod, zsmul_eq_mul]⟩
    have hI : ∀ x, toIcoMod hT (R / 2) x ∈ Ico (R / 2) 1 := fun x => by
      have := toIcoMod_mem_Ico hT (R / 2) x
      exact ⟨this.1, by linarith [this.2, show R / 2 + period R = 1 by rw [period]; ring]⟩
    have := h.injOn_knotTurn hv (hI u) (hI u') he
    exact ⟨m' - m, by push_cast; linarith⟩
  · rintro ⟨k, rfl⟩
    exact ((hper.int_mul k) u).symm

/-- The knot misses the segments below the moving part of its wall part. -/
theorem knot_ne_below {u r : ℝ} (hu : u ∈ Icc (1 - R / 2) 1)
    (hcl : wallClock R n u ∈ Icc (0 : ℝ) n) (hr : r ∈ Ico 0 (wallDepth R n u)) (x : ℝ) :
    knot K R k v n h.period_pos x ≠ K (r, wallPos R v n u) := by
  have hR := h.pos
  have hR' := h.lt_half
  have hT := h.period_pos
  have hρu : wallDepth R n u ≤ R / 2 := by
    obtain ⟨e1, -, e3, -⟩ := h.wall_ends hv
    rcases hu.1.eq_or_lt with h1 | h1
    · rw [← h1, e1]
    rcases hu.2.eq_or_lt with h2 | h2
    · rw [h2, e3]
    exact (h.wallDepth_lt hv ⟨h1, h2⟩).le
  show knotTurn K R k v n (toIcoMod hT (R / 2) x) ≠ _
  set y := toIcoMod hT (R / 2) x
  have hy : y ∈ Ico (R / 2) 1 := by
    have := toIcoMod_mem_Ico hT (R / 2) x
    exact ⟨this.1, by linarith [this.2, show R / 2 + period R = 1 by rw [period]; ring]⟩
  have hrR : r ∈ Icc 0 R := ⟨hr.1, by linarith [hr.2]⟩
  intro he
  rcases le_or_gt y (1 - R / 2) with h1 | h1
  · rw [knotTurn_eq_core (by linarith)] at he
    rcases h.eq_of_k_eq_K ⟨by linarith [hy.1], hy.2.le⟩ hrR he with
      ⟨h3, -⟩ | ⟨h3, -⟩
    · linarith [hy.1, hr.2]
    · linarith [hr.2]
  · rw [h.knotTurn_eq_wallCurve hv (by linarith)] at he
    obtain ⟨h3, k, hk⟩ := h.K_inj _
      ⟨by linarith [(h.wallDepth_mem hv y).1], by linarith [h.wallDepth_lt hv ⟨h1, hy.2⟩]⟩
      r hrR _ _ he
    have hc := hv.clamp_eq hk
    rw [min_eq_left hcl.2, max_eq_right hcl.1] at hc
    have hm := h.wallClock_strictMono hv
    have hmid : wallClock R n (1 - R / 4) = 1 / 2 := by simp [wallClock]
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast hv.pos
    rcases le_total (wallClock R n y) n with h4 | h4
    · rw [min_eq_left h4] at hc
      rcases le_total (wallClock R n y) 0 with h5 | h5
      · rw [max_eq_left h5] at hc
        have hyu : y ≤ u := hm.le_iff_le.1 (by linarith)
        have hu' : u ≤ 1 - R / 4 := hm.le_iff_le.1 (by rw [hmid]; linarith)
        linarith [(h.wallDepth_strictAntiOn hv).antitoneOn (show y ≤ 1 - R / 4 by linarith)
          (show u ≤ 1 - R / 4 from hu') hyu, hr.2]
      · rw [max_eq_right h5] at hc
        rw [hm.injective hc] at h3
        linarith [hr.2]
    · rw [min_eq_right h4, max_eq_right (Nat.cast_nonneg n)] at hc
      have hyu : u ≤ y := hm.le_iff_le.1 (by linarith)
      have hu' : 1 - R / 4 ≤ u := hm.le_iff_le.1 (by rw [hmid]; linarith)
      linarith [(h.wallDepth_strictMonoOn hv).monotoneOn (show 1 - R / 4 ≤ u from hu')
        (show 1 - R / 4 ≤ y by linarith) hyu, hr.2]

end Wall

end WallBand

end Skein.MarkedBridge.NullLoop
