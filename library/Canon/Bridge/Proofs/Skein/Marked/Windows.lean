/-
Windows along the two strands of a crossing.
-/
import Canon.Skein.Module
import Canon.Lemmas.Skein.StripSurgery
import Canon.Lemmas.Skein.Wall.Basic

/-!
# Windows along the strands of a crossing

Two intervals of parameters of a system of curves, its windows, run affinely along the cores of
the two strands of the standard crossing, seen through an injective map of space.  Maps of the
strips of the components are replaced on the windows by maps given in space.

## Main definitions and results

* `Skein.MarkedBridge.crossStrip`: the two strips of the standard crossing.
* `Skein.MarkedBridge.IsWindows`: the windows.
* `Skein.MarkedBridge.glueWindows`: the replacement, with `glueWindows_of_mem`,
  `glueWindows_of_forall` and `glueWindows_eventually`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

/-- The upper and the lower strip of the standard crossing. -/
def crossStrip (w : Fin 2) : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  if w = 0 then overStrip else underStrip

/-- The axis of the plane along which a strip of the crossing runs. -/
def crossAxis (w : Fin 2) : Fin 3 := if w = 0 then 0 else 1

/-- The axis of the plane across a strip of the crossing. -/
def sideAxis (w : Fin 2) : Fin 3 := if w = 0 then 1 else 0

@[simp]
theorem crossStrip_zero : crossStrip 0 = overStrip := rfl

@[simp]
theorem crossStrip_one : crossStrip 1 = underStrip := rfl

@[simp]
theorem crossStrip_crossAxis (w : Fin 2) (p : ℝ × ℝ) : crossStrip w p (crossAxis w) = p.1 := by
  fin_cases w <;> simp [crossStrip, crossAxis, overStrip, underStrip]

@[simp]
theorem crossStrip_sideAxis (w : Fin 2) (p : ℝ × ℝ) : crossStrip w p (sideAxis w) = p.2 / 4 := by
  fin_cases w <;> simp [crossStrip, sideAxis, overStrip, underStrip]

theorem contDiff_crossStrip (w : Fin 2) : ContDiff ℝ ∞ (crossStrip w) := by
  have hh : ContDiff ℝ ∞ hill :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.mul contDiff_id))
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases w <;> fin_cases i <;> simp [crossStrip, overStrip, underStrip] <;> fun_prop

theorem crossStrip_injective {w : Fin 2} {p q : ℝ × ℝ} (h : crossStrip w p = crossStrip w q) :
    p = q := by
  have h1 := congrArg (fun x => x (crossAxis w)) h
  have h2 := congrArg (fun x => x (sideAxis w)) h
  simp only [crossStrip_crossAxis, crossStrip_sideAxis] at h1 h2
  exact Prod.ext h1 (by linarith)

/-- The two strips of half width at most `1/4` do not meet. -/
theorem eq_of_crossStrip_eq {w w' : Fin 2} {p q : ℝ × ℝ} (hp : |p.2| ≤ 1) (hq : |q.2| ≤ 1)
    (h : crossStrip w p = crossStrip w' q) : w = w' := by
  have key : ∀ {p q : ℝ × ℝ}, |p.2| ≤ 1 → |q.2| ≤ 1 → overStrip p ≠ underStrip q := by
    intro p q hp hq h
    have h0 := congrArg (fun x => x 0) h
    have h1 := congrArg (fun x => x 1) h
    have h2 := congrArg (fun x => x 2) h
    simp only [overStrip, underStrip, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0 h1 h2
    obtain ⟨a1, a2⟩ := abs_le.1 hp
    obtain ⟨b1, b2⟩ := abs_le.1 hq
    have hx : 0 < hill p.1 := Real.smoothTransition.pos_of_pos (by nlinarith)
    have hy : 0 < hill q.1 := Real.smoothTransition.pos_of_pos (by nlinarith)
    linarith
  fin_cases w <;> fin_cases w'
  exacts [rfl, absurd h (key hp hq), absurd h.symm (key hq hp), rfl]

/-- The cores and narrow pieces of the strips lie in every cube which contains the abscissae. -/
theorem abs_crossStrip_lt {w : Fin 2} {X s b : ℝ} (hb : 1 < b) (hX : |X| < b) (hs : |s| ≤ 4)
    (k : Fin 3) : |crossStrip w (X, s) k| < b := by
  have hh : |hill X| ≤ 1 := by
    rw [hill, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hs' : |s / 4| ≤ 1 := by
    rw [abs_div, div_le_one (by norm_num)]
    simpa using hs
  fin_cases w <;> fin_cases k <;> simp [crossStrip, overStrip, underStrip] <;> linarith

open StripSurgery KRel

variable {n m : ℕ} {M : Type*}

/-- The windows: parameters affine along the cores of the two strands, on `|X| ≤ 39/10`. -/
structure IsWindows (φ : EuclideanSpace ℝ (Fin 3) → M) (K : Fin n ⊕ Fin m → ℝ → M)
    (ι : Fin 2 → Fin n ⊕ Fin m) (τ v : Fin 2 → ℝ) : Prop where
  v_ne : ∀ w, v w ≠ 0
  short : ∀ w, |v w| * (39 / 10) < 1 / 2
  mem : ∀ w X, |X| ≤ 39 / 10 → τ w + v w * X ∈ interior (coreDom (ι w))
  core_eq : ∀ w X, |X| ≤ 39 / 10 → K (ι w) (τ w + v w * X) = φ (crossStrip w (X, 0))
  periodic : ∀ i t, K (Sum.inl i) (t + 1) = K (Sum.inl i) t

variable {φ : EuclideanSpace ℝ (Fin 3) → M} {K : Fin n ⊕ Fin m → ℝ → M}
  {ι : Fin 2 → Fin n ⊕ Fin m} {τ v : Fin 2 → ℝ}

/-- A parameter of the window is the affine parameter up to a period. -/
theorem IsWindows.exists_int (h : IsWindows φ K ι τ v) {w : Fin 2} {t : ℝ}
    (ht : t ∈ coreDom (ι w)) (hX : |coord (τ w) (v w) t| ≤ 39 / 10) :
    ∃ z : ℤ, t = τ w + v w * coord (τ w) (v w) t + z ∧ ((ι w).isRight → z = 0) := by
  refine ⟨round (t - τ w), (mul_coord (h.v_ne w) (τ w) t).symm, fun hr => ?_⟩
  have hmem := h.mem w _ hX
  have e := mul_coord (h.v_ne w) (τ w) t
  cases hι : ι w with
  | inl i => simp [hι] at hr
  | inr j =>
    rw [hι, coreDom_inr] at ht hmem
    rw [interior_Icc] at hmem
    have h1 : ((-1 : ℤ) : ℝ) < round (t - τ w) := by push_cast; linarith [ht.1, hmem.2]
    have h2 : (round (t - τ w) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ht.2, hmem.1]
    have h1' : -1 < round (t - τ w) := by exact_mod_cast h1
    have h2' : round (t - τ w) < 1 := by exact_mod_cast h2
    omega

/-- A periodic map on the components takes one value on the window parameters of one point. -/
theorem IsWindows.apply_eq (h : IsWindows φ K ι τ v) {N : Type*} {g : Fin n ⊕ Fin m → ℝ → N}
    (hg : ∀ i t, g (Sum.inl i) (t + 1) = g (Sum.inl i) t) {w : Fin 2} {t : ℝ}
    (ht : t ∈ coreDom (ι w)) (hX : |coord (τ w) (v w) t| ≤ 39 / 10) :
    g (ι w) t = g (ι w) (τ w + v w * coord (τ w) (v w) t) := by
  obtain ⟨z, e, hz⟩ := h.exists_int ht hX
  revert hz
  cases hι : ι w with
  | inl i =>
    intro _
    conv_lhs => rw [e]
    have hp : Periodic (g (Sum.inl i)) 1 := hg i
    simpa using hp.int_mul z (τ w + v w * coord (τ w) (v w) t)
  | inr j =>
    intro hz
    rw [hz rfl, Int.cast_zero, add_zero] at e
    rw [← e]

theorem IsWindows.core_eq' (h : IsWindows φ K ι τ v) {w : Fin 2} {t : ℝ}
    (ht : t ∈ coreDom (ι w)) (hX : |coord (τ w) (v w) t| ≤ 39 / 10) :
    K (ι w) t = φ (crossStrip w (coord (τ w) (v w) t, 0)) := by
  rw [h.apply_eq h.periodic ht hX, h.core_eq w _ hX]

/-- The two windows are apart. -/
theorem IsWindows.eq_of_mem (h : IsWindows φ K ι τ v) (hφ : Injective φ) {w w' : Fin 2}
    (hww : ι w = ι w') {t : ℝ} (ht : t ∈ coreDom (ι w))
    (hX : |coord (τ w) (v w) t| ≤ 39 / 10) (hX' : |coord (τ w') (v w') t| ≤ 39 / 10) : w = w' := by
  have e := h.core_eq' ht hX
  have e' := h.core_eq' (hww ▸ ht) hX'
  rw [← hww, e] at e'
  exact eq_of_crossStrip_eq (by simp) (by simp) (hφ e')

/-- The window coordinate is affine near a parameter of a window. -/
theorem IsWindows.eventually_coord_eq (h : IsWindows φ K ι τ v) {w : Fin 2} {t : ℝ}
    (hX : |coord (τ w) (v w) t| ≤ 39 / 10) :
    ∀ᶠ s in 𝓝 t, coord (τ w) (v w) s = (s - τ w - round (t - τ w)) / v w := by
  have h1 : |t - τ w - round (t - τ w)| < 1 / 2 := by
    have e := mul_coord (h.v_ne w) (τ w) t
    rw [show t - τ w - round (t - τ w) = v w * coord (τ w) (v w) t by linarith, abs_mul]
    exact (mul_le_mul_of_nonneg_left hX (abs_nonneg _)).trans_lt (h.short w)
  filter_upwards [(continuous_id.sub continuous_const).continuousAt.eventually
    (eventually_round_eq (x := t - τ w) h1)] with s hs
  simp only [coord]
  rw [show round (s - τ w) = round (t - τ w) from hs]

variable (φ ι τ v) in
/-- The maps of the strips replaced on the windows by maps given in space. -/
def glueWindows (B : Fin n ⊕ Fin m → ℝ × ℝ → M) (f : Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (k : Fin n ⊕ Fin m) (p : ℝ × ℝ) : M :=
  open Classical in
  if ι 0 = k ∧ |coord (τ 0) (v 0) p.1| < 39 / 10 then φ (f 0 (coord (τ 0) (v 0) p.1, p.2))
  else if ι 1 = k ∧ |coord (τ 1) (v 1) p.1| < 39 / 10 then φ (f 1 (coord (τ 1) (v 1) p.1, p.2))
  else B k p

variable {B : Fin n ⊕ Fin m → ℝ × ℝ → M} {f : Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- On a window the glued map is the map given in space. -/
theorem glueWindows_of_mem (h : IsWindows φ K ι τ v) (hφ : Injective φ) {w : Fin 2} {t : ℝ}
    (ht : t ∈ coreDom (ι w)) (hX : |coord (τ w) (v w) t| < 39 / 10) (s : ℝ) :
    glueWindows φ ι τ v B f (ι w) (t, s) = φ (f w (coord (τ w) (v w) t, s)) := by
  rw [glueWindows]
  split_ifs with h0 h1
  · obtain rfl := h.eq_of_mem hφ h0.1.symm ht hX.le h0.2.le
    rfl
  · obtain rfl := h.eq_of_mem hφ h1.1.symm ht hX.le h1.2.le
    rfl
  · exfalso
    fin_cases w
    exacts [h0 ⟨rfl, hX⟩, h1 ⟨rfl, hX⟩]

/-- Off the middles of the windows the glued map is the given one. -/
theorem glueWindows_of_forall (h : IsWindows φ K ι τ v)
    (hB : ∀ i t s, B (Sum.inl i) (t + 1, s) = B (Sum.inl i) (t, s))
    (hagree : ∀ w X s, 38 / 10 ≤ |X| → |X| < 39 / 10 →
      φ (f w (X, s)) = B (ι w) (τ w + v w * X, s))
    {k : Fin n ⊕ Fin m} {t : ℝ} (ht : t ∈ coreDom k)
    (hoff : ∀ w, ι w = k → 38 / 10 ≤ |coord (τ w) (v w) t|) (s : ℝ) :
    glueWindows φ ι τ v B f k (t, s) = B k (t, s) := by
  have key : ∀ w, ι w = k → |coord (τ w) (v w) t| < 39 / 10 →
      φ (f w (coord (τ w) (v w) t, s)) = B k (t, s) := by
    rintro w rfl hX
    rw [hagree w _ s (hoff w rfl) hX]
    exact (h.apply_eq (g := fun k t => B k (t, s)) (fun i t => hB i t s) ht hX.le).symm
  rw [glueWindows]
  split_ifs with h0 h1
  exacts [key 0 h0.1 h0.2, key 1 h1.1 h1.2, rfl]

/-- Near a point of a strip the glued map is one of the two maps. -/
theorem glueWindows_eventually (h : IsWindows φ K ι τ v) (hφ : Injective φ)
    (hB : ∀ i t s, B (Sum.inl i) (t + 1, s) = B (Sum.inl i) (t, s))
    (hagree : ∀ w X s, 38 / 10 ≤ |X| → |X| < 39 / 10 →
      φ (f w (X, s)) = B (ι w) (τ w + v w * X, s))
    {k : Fin n ⊕ Fin m} {t : ℝ} (ht : t ∈ coreDom k) (s : ℝ) :
    (∃ w, ι w = k ∧ |coord (τ w) (v w) t| < 39 / 10 ∧
      glueWindows φ ι τ v B f k =ᶠ[𝓝[coreDom k ×ˢ univ] (t, s)]
        fun p => φ (f w ((p.1 - τ w - round (t - τ w)) / v w, p.2))) ∨
    ((∀ w, ι w = k → 39 / 10 ≤ |coord (τ w) (v w) t|) ∧
      glueWindows φ ι τ v B f k =ᶠ[𝓝[coreDom k ×ˢ univ] (t, s)] B k) := by
  by_cases hw : ∃ w, ι w = k ∧ |coord (τ w) (v w) t| < 39 / 10
  · obtain ⟨w, rfl, hX⟩ := hw
    refine Or.inl ⟨w, rfl, hX, ?_⟩
    have hc : ∀ᶠ r in 𝓝 t, |(r - τ w - round (t - τ w)) / v w| < 39 / 10 :=
      ((continuous_id.sub continuous_const).sub continuous_const).div_const _ |>.abs.continuousAt
        |>.eventually_lt continuousAt_const hX
    filter_upwards [nhdsWithin_le_nhds (continuousAt_fst.eventually
      ((h.eventually_coord_eq hX.le).and hc)), self_mem_nhdsWithin] with p hp hpD
    obtain ⟨r, u⟩ := p
    obtain ⟨e, hlt⟩ := hp
    rw [← e] at hlt
    rw [glueWindows_of_mem h hφ hpD.1 hlt, e]
  · push Not at hw
    refine Or.inr ⟨hw, ?_⟩
    have hev : ∀ w, ∀ᶠ r in 𝓝 t, ι w = k → 38 / 10 ≤ |coord (τ w) (v w) r| := fun w => by
      by_cases hk : ι w = k
      swap
      · exact Eventually.of_forall fun r hr => absurd hr hk
      have hlo := hw w hk
      rw [abs_coord, le_div_iff₀ (abs_pos.2 (h.v_ne w))] at hlo
      have hgt : 38 / 10 * |v w| < gap (t - τ w) := by
        have := abs_pos.2 (h.v_ne w)
        linarith
      filter_upwards [continuousAt_const.eventually_lt
        (continuous_gap.comp (continuous_id.sub continuous_const)).continuousAt hgt] with r hr _
      rw [abs_coord, le_div_iff₀ (abs_pos.2 (h.v_ne w))]
      exact le_of_lt hr
    filter_upwards [nhdsWithin_le_nhds (continuousAt_fst.eventually (eventually_all.2 hev)),
      self_mem_nhdsWithin] with p hp hpD
    obtain ⟨r, u⟩ := p
    exact glueWindows_of_forall h hB hagree hpD.1 (fun w => hp w) u

end Skein.MarkedBridge
