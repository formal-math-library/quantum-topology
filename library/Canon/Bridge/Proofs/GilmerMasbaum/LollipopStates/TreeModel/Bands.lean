/-
The squares and bands of a plan and where they lie.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.TreeModel.Plan
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.TreeModel.Profiles
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Spine

/-!
# The squares and bands of a plan

The levels of the depths are `-8 / 5` and upwards by `1 / (2 g)`, the squares `1 / (16 g)` high
above and below them.  An edge between two vertices keeps to the column of its upper end and to
the levels between them, a loop to the column of its vertex above that vertex, and the edge of the
roots stays below them.

## Main definitions

* `Canon.TreePlan.height`, `square`, `edgeMap`, `edgeRev`, `band`.

## Main results

* `Canon.TreePlan.band_eventually_eq`: the bands continue the squares.
* `Canon.TreePlan.square_mem`, `rising_mem`, `loop_mem`, `root_mem`: where the pieces lie.
-/

noncomputable section

open Set Filter Complex
open scoped ContDiff Topology Manifold

namespace Canon

open BHMVPlanar Standardisation

/-- The edge of two roots below their windows at `x₀` and `x₁` under the level `y`. -/
def BHMVPlanar.rootMap (x₀ x₁ y η : ℝ) (z : ℂ) : ℂ :=
  ruledMap (fun t => (x₀ + x₁) / 2 - t) (fun _ => 0) (fun _ => y - 3 * η) (fun _ => -η)
    (archMap ((x₁ - x₀) / 2) (-2) 1 0 (1 - z))

namespace TreePlan

variable {nV nE g : ℕ} {ends : Fin nE → Bool → Fin nV} {loop : Fin g → Fin nE}
  {slot : Fin nE → Bool → Fin 3} {π : Fin g ≃ Fin g} {e₀ : Fin nE} {b₀ : Bool}
  (P : TreePlan ends loop slot π e₀ b₀)

/-- Half the height of a square. -/
def unit (g : ℕ) : ℝ := 1 / (16 * g)

/-- The level of a vertex. -/
def height (v : Fin nV) : ℝ := -(8 / 5) + 8 * unit g * P.depth v

/-- The interval of the first coordinate over the column of a vertex. -/
def column (v : Fin nV) : Set ℝ :=
  Icc (3 * (P.col v : ℝ) + 8 / 5) (3 * ((P.col v : ℝ) + P.len v) + 7 / 5)

/-- The climb of the legs of a loop to the cut. -/
def climb (v : Fin nV) : ℝ := -(101 / 100) - (P.height v + unit g) - unit g / 8

/-- Where the reading of an edge upwards begins; a loop is read from the slot `2`. -/
def edgeRev (_P : TreePlan ends loop slot π e₀ b₀) (e : Fin nE) : Bool :=
  open Classical in
  if e = e₀ then b₀ else if e ∈ range loop then decide (slot e false = 1)
  else decide (slot e false = 0)

/-- An edge read upwards, or from the left. -/
def edgeMap (e : Fin nE) (z : ℂ) : ℂ :=
  open Classical in
  if e = e₀ then
    rootMap (P.mid (ends e₀ b₀)) (P.mid (ends e₀ (!b₀))) (P.height (ends e₀ b₀)) (unit g) z
  else if e ∈ range loop then
    (P.mid (ends e false) : ℂ) + archMap (9 / 8) (P.height (ends e false) + unit g) (unit g)
      (P.climb (ends e false)) z
  else
    risingMap (P.mid (ends e (P.edgeRev e)) + windowWarp (slotX (slot e (P.edgeRev e))))
      (P.mid (ends e (!P.edgeRev e))) (P.height (ends e (P.edgeRev e)) + unit g)
      (P.height (ends e (!P.edgeRev e)) - unit g) (unit g) z

/-- The band of an edge. -/
def band (e : Fin nE) (z : ℂ) : ℂ := P.edgeMap e (if P.edgeRev e then 1 - z else z)

variable (hg : 2 ≤ g)
include hg

omit P in
/-- The unit is positive and at most `1 / 32`. -/
theorem unit_pos : 0 < unit g ∧ unit g ≤ 1 / 32 := by
  have : (2 : ℝ) ≤ g := by exact_mod_cast hg
  refine ⟨by rw [unit]; positivity, ?_⟩
  rw [unit, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- The levels are in `[-8 / 5, -11 / 10 - 8 u]`. -/
theorem height_mem (v : Fin nV) :
    P.height v ∈ Icc (-(8 / 5) : ℝ) (-(11 / 10) - 8 * unit g) := by
  obtain ⟨hu, -⟩ := unit_pos hg
  have hd : (P.depth v : ℝ) + 1 ≤ g := by exact_mod_cast P.depth_lt v
  have hgu : unit g * g = 1 / 16 := by
    have : (0 : ℝ) < g := by positivity
    rw [unit]
    field_simp
  refine ⟨?_, ?_⟩ <;> rw [height]
  · have : (0 : ℝ) ≤ 8 * unit g * P.depth v := by positivity
    linarith
  · nlinarith

/-- The legs of a loop climb. -/
theorem climb_spec (v : Fin nV) :
    0 ≤ P.climb v ∧ P.height v + unit g + unit g + P.climb v < 0 := by
  obtain ⟨hu, hu'⟩ := unit_pos hg
  obtain ⟨-, h⟩ := P.height_mem hg v
  rw [climb]
  constructor <;> linarith

omit hg in
/-- The reading begins at the lower end, at the slot `2` of a loop, at the left root. -/
theorem edgeRev_spec (e : Fin nE) :
    (e = e₀ → P.edgeRev e = b₀) ∧
    (e ∈ range loop → (∀ i b, slot (loop i) b ≠ slot (loop i) (!b)) →
      slot e (P.edgeRev e) = 2 ∧ slot e (!P.edgeRev e) = 1) ∧
    (e ∉ range loop → e ≠ e₀ → slot e (P.edgeRev e) ≠ 0 ∧ slot e (!P.edgeRev e) = 0 ∧
      P.depth (ends e (!P.edgeRev e)) = P.depth (ends e (P.edgeRev e)) + 1 ∧
      (P.col (ends e (P.edgeRev e)) ≤ P.col (ends e (!P.edgeRev e)) ∧
        P.col (ends e (!P.edgeRev e)) + P.len (ends e (!P.edgeRev e)) ≤
          P.col (ends e (P.edgeRev e)) + P.len (ends e (P.edgeRev e))) ∧
      (slot e (P.edgeRev e) = 2 → P.mid (ends e (P.edgeRev e)) =
        3 * ((P.col (ends e (!P.edgeRev e)) : ℝ) + P.len (ends e (!P.edgeRev e))) + 3 / 2) ∧
      (slot e (P.edgeRev e) = 1 → P.mid (ends e (P.edgeRev e)) =
        3 * (P.col (ends e (!P.edgeRev e)) : ℝ) + 3 / 2)) := by
  classical
  refine ⟨fun h => by rw [edgeRev, if_pos h], fun h hd => ?_, fun h hne => ?_⟩
  · have hne : e ≠ e₀ := fun e' => P.root.1 (e' ▸ h)
    obtain ⟨i, rfl⟩ := h
    rw [edgeRev, if_neg hne, if_pos (mem_range_self i)]
    have h0 := P.loop_slot i false
    have h1 := P.loop_slot i true
    have h2 := hd i false
    simp only [Bool.not_false] at h2
    generalize hk : slot (loop i) false = a at h0 h2 ⊢
    generalize hk' : slot (loop i) true = b at h1 h2 ⊢
    fin_cases a <;> fin_cases b <;> simp_all
  · obtain ⟨b, hb, hb', h1, hc, h2, h3⟩ := P.edge e h hne
    have hr : P.edgeRev e = !b := by
      rw [edgeRev, if_neg hne, if_neg h]
      cases b <;> simp_all
    rw [hr, Bool.not_not]
    exact ⟨hb', hb, h1, hc, h2, h3⟩

variable (hslot : ∀ i b, slot (loop i) b ≠ slot (loop i) (!b))
  (hloop : ∀ i, ends (loop i) true = ends (loop i) false)

/-- The square of a vertex. -/
def square (v : Fin nV) : ℂ ≃ₘ[ℝ] ℂ :=
  Classical.choose (exists_vertexChart (P.mid v) (P.height v) (unit_pos hg).1)

/-- The square in coordinates. -/
theorem square_apply (v : Fin nV) (z : ℂ) :
    P.square hg v z = ⟨P.mid v + windowWarp z.re, P.height v + unit g * z.im⟩ :=
  (Classical.choose_spec (exists_vertexChart (P.mid v) (P.height v) (unit_pos hg).1)).1 z

/-- The square keeps the orientation. -/
theorem det_square (v : Fin nV) (z : ℂ) : 0 < (fderiv ℝ (P.square hg v) z).det :=
  (Classical.choose_spec (exists_vertexChart (P.mid v) (P.height v) (unit_pos hg).1)).2 z

omit hg in
/-- The column holds the middle with room for a square. -/
theorem mid_room (v : Fin nV) {x : ℝ} (h : |x| ≤ 7 / 5) : P.mid v + x ∈ P.column v := by
  obtain ⟨h1, h2⟩ := P.mid_mem v
  obtain ⟨h3, h4⟩ := abs_le.1 h
  constructor <;> linarith

omit hg in
/-- The middles of the roots are three apart or more, the left one first. -/
theorem root_room :
    P.mid (ends e₀ b₀) + 3 ≤ P.mid (ends e₀ (!b₀)) := by
  obtain ⟨-, -, -, -, -, h⟩ := P.root
  have : ((P.col (ends e₀ b₀) : ℝ) + P.len (ends e₀ b₀)) ≤ P.col (ends e₀ (!b₀)) := by
    exact_mod_cast h
  linarith [(P.mid_mem (ends e₀ b₀)).2, (P.mid_mem (ends e₀ (!b₀))).1]

omit P hg in
/-- The squares of the windows under the spreading. -/
theorem windowWarp_slot {k : Fin 3} {s : ℝ} (hs : |s| ≤ 9 / 4) :
    windowWarp (slotX k + s / 10) = windowWarp (slotX k) + s / 20 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  fin_cases k
  · simp only [slotX, Fin.zero_eta, Matrix.cons_val_zero, zero_add]
    rw [windowWarp_middle (abs_le.2 ⟨by linarith, by linarith⟩), windowWarp_middle (by norm_num)]
    ring
  · simp only [slotX, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [windowWarp_right (by linarith), windowWarp_right (by norm_num)]
    ring
  · simp only [slotX, Fin.reduceFinMk, Matrix.cons_val]
    rw [windowWarp_left (by linarith), windowWarp_left (by norm_num)]
    ring

omit P hg in
/-- The middles of the spread windows. -/
theorem windowWarp_slotX : windowWarp (slotX 0) = 0 ∧ windowWarp (slotX 1) = 9 / 8 ∧
    windowWarp (slotX 2) = -(9 / 8) := by
  simp only [slotX, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [windowWarp_middle (by norm_num), windowWarp_right (by norm_num),
    windowWarp_left (by norm_num)]
  norm_num

/-- An arm in the square of a vertex. -/
theorem square_arm (v : Fin nV) (k : Fin 3) {z : ℂ} (hz : |z.im| ≤ 9 / 4) (b : Bool) :
    P.square hg v (arm k b z) =
      ⟨P.mid v + windowWarp (slotX k) + slotSign k * (if b then 1 else -1) * z.im / 20,
        P.height v + unit g * slotSign k * (1 + if b then 1 - z.re else z.re)⟩ := by
  rw [square_apply]
  have hs : |slotSign k * (if b then 1 else -1) * z.im| ≤ 9 / 4 := by
    rw [abs_mul, abs_mul, show |slotSign k| = 1 by fin_cases k <;> simp [slotSign]]
    cases b <;> simpa using hz
  refine Complex.ext ?_ ?_
  · simp only [arm]
    rw [windowWarp_slot hs]
    ring
  · simp only [arm]
    ring

include hslot hloop

/-- Near its beginning an edge continues the square of the lower end. -/
theorem edgeMap_start (e : Fin nE) {z : ℂ} (hz : |z.im| ≤ 9 / 4) (ht : z.re ≤ 1 / 32) :
    P.edgeMap e z = P.square hg (ends e (P.edgeRev e)) (arm (slot e (P.edgeRev e)) false z) := by
  classical
  obtain ⟨w0, w1, w2⟩ := windowWarp_slotX
  rw [P.square_arm hg _ _ hz, edgeMap]
  by_cases h0 : e = e₀
  · subst h0
    rw [if_pos rfl, (P.edgeRev_spec e).1 rfl, P.root.2.1, w0, rootMap,
      archMap_end (show 31 / 32 ≤ (1 - z).re by simp; linarith)]
    apply Complex.ext <;> simp [ruledMap, slotSign] <;> ring
  by_cases hl : e ∈ range loop
  · obtain ⟨hk, -⟩ := (P.edgeRev_spec e).2.1 hl hslot
    obtain ⟨i, rfl⟩ := hl
    rw [if_neg h0, if_pos (mem_range_self i), archMap_start (by linarith), hk, w2]
    have hv : ends (loop i) (P.edgeRev (loop i)) = ends (loop i) false := by
      cases P.edgeRev (loop i)
      · rfl
      · exact hloop i
    rw [hv]
    apply Complex.ext <;> simp [slotSign] <;> ring
  · obtain ⟨hk, -⟩ := (P.edgeRev_spec e).2.2 hl h0
    rw [if_neg h0, if_neg hl, risingMap_low (by linarith)]
    have hsign : slotSign (slot e (P.edgeRev e)) = 1 := by
      generalize slot e (P.edgeRev e) = k at hk
      fin_cases k <;> simp_all [slotSign]
    rw [hsign]
    apply Complex.ext <;> simp <;> ring

/-- Near its end an edge continues the square of the upper end. -/
theorem edgeMap_end (e : Fin nE) {z : ℂ} (hz : |z.im| ≤ 9 / 4) (ht : 31 / 32 ≤ z.re) :
    P.edgeMap e z = P.square hg (ends e (!P.edgeRev e)) (arm (slot e (!P.edgeRev e)) true z) := by
  classical
  obtain ⟨w0, w1, w2⟩ := windowWarp_slotX
  rw [P.square_arm hg _ _ hz, edgeMap]
  by_cases h0 : e = e₀
  · subst h0
    have hh : P.height (ends e (!b₀)) = P.height (ends e b₀) := by
      rw [height, height, P.root.2.2.2.1, P.root.2.2.2.2.1]
    rw [if_pos rfl, (P.edgeRev_spec e).1 rfl, P.root.2.2.1, w0, rootMap,
      archMap_start (show (1 - z).re ≤ 1 / 32 by simp; linarith), hh]
    apply Complex.ext <;> simp [ruledMap, slotSign] <;> ring
  by_cases hl : e ∈ range loop
  · obtain ⟨-, hk⟩ := (P.edgeRev_spec e).2.1 hl hslot
    obtain ⟨i, rfl⟩ := hl
    rw [if_neg h0, if_pos (mem_range_self i), archMap_end (by linarith), hk, w1]
    have hv : ends (loop i) (!P.edgeRev (loop i)) = ends (loop i) false := by
      cases P.edgeRev (loop i)
      · exact hloop i
      · rfl
    rw [hv]
    apply Complex.ext <;> simp [slotSign] <;> ring
  · obtain ⟨-, hk, -⟩ := (P.edgeRev_spec e).2.2 hl h0
    rw [if_neg h0, if_neg hl, risingMap_high (by linarith), hk, w0]
    apply Complex.ext <;> simp [slotSign] <;> ring

/-- **The bands continue the squares.** -/
theorem band_eventually_eq (e : Fin nE) (b : Bool) {z : ℂ} (hz : z ∈ bandRect)
    (hb : z.re = if b then 1 else 0) :
    P.band e =ᶠ[𝓝 z] fun z => P.square hg (ends e b) (arm (slot e b) b z) := by
  obtain ⟨-, hz1, hz2⟩ := hz
  have hflip : ∀ (k : Fin 3) (w : ℂ), arm k true w = arm k false (1 - w) := fun k w => by
    simp [arm]
  have hflip' : ∀ (k : Fin 3) (w : ℂ), arm k false w = arm k true (1 - w) := fun k w => by
    simp [arm]
  have hev : ∀ᶠ w in 𝓝 z, |w.im| ≤ 9 / 4 ∧ |w.re - z.re| ≤ 1 / 32 := by
    filter_upwards [(isOpen_lt (continuous_abs.comp continuous_im) continuous_const).mem_nhds
        (show |z.im| < 9 / 4 by rw [abs_lt]; constructor <;> linarith),
      (isOpen_lt (continuous_abs.comp (continuous_re.sub continuous_const))
        continuous_const).mem_nhds
        (show |z.re - z.re| < 1 / 32 by simp)] with w h1 h2
    exact ⟨le_of_lt h1, le_of_lt h2⟩
  filter_upwards [hev] with w hw
  obtain ⟨hw1, hw2⟩ := hw
  obtain ⟨h3, h4⟩ := abs_le.1 hw2
  have hw1' : |(1 - w).im| ≤ 9 / 4 := by simpa using hw1
  rw [band]
  rcases LollipopIncidence.bool_cases (P.edgeRev e) b with rfl | rfl
  · cases hr : P.edgeRev e
    · rw [hr] at hb
      simp only [Bool.false_eq_true, if_false] at hb ⊢
      have := P.edgeMap_start hg hslot hloop e hw1 (by linarith)
      rwa [hr] at this
    · rw [hr] at hb
      simp only [if_true] at hb ⊢
      have := P.edgeMap_start hg hslot hloop e hw1' (by simp; linarith)
      rwa [hr, ← hflip] at this
  · cases hr : P.edgeRev e
    · rw [hr] at hb
      simp only [Bool.not_false, Bool.false_eq_true, if_false, if_true] at hb ⊢
      have := P.edgeMap_end hg hslot hloop e hw1 (by linarith)
      rwa [hr] at this
    · rw [hr] at hb
      simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true] at hb ⊢
      have := P.edgeMap_end hg hslot hloop e hw1' (by simp; linarith)
      rwa [hr, ← hflip'] at this

omit hslot hloop

/-- An edge is smooth with positive Jacobian and injective on the wide band. -/
theorem edgeMap_embedded (e : Fin nE) :
    ContDiff ℝ ∞ (P.edgeMap e) ∧
      InjOn (P.edgeMap e) {z | |z.im| < 3} ∧
      ∀ z ∈ {z : ℂ | |z.im| < 3}, 0 < (fderiv ℝ (P.edgeMap e) z).det := by
  classical
  obtain ⟨hu, hu'⟩ := unit_pos hg
  have hroom := P.root_room
  by_cases h0 : e = e₀
  · subst h0
    set W := (P.mid (ends e (!b₀)) - P.mid (ends e b₀)) / 2 with hW
    have hfe : P.edgeMap e = ruledMap
        (fun t => (P.mid (ends e b₀) + P.mid (ends e (!b₀))) / 2 - t) (fun _ => 0)
        (fun _ => P.height (ends e b₀) - 3 * unit g) (fun _ => -unit g) ∘
          archMap W (-2) 1 0 ∘ fun z => 1 - z := by
      funext z
      rw [edgeMap, if_pos rfl]
      rfl
    have hA : ContDiff ℝ ∞ (ruledMap
        (fun t => (P.mid (ends e b₀) + P.mid (ends e (!b₀))) / 2 - t) (fun _ => 0)
        (fun _ => P.height (ends e b₀) - 3 * unit g) (fun _ => -unit g)) :=
      contDiff_ruledMap (contDiff_const.sub contDiff_id) contDiff_const contDiff_const
        contDiff_const
    have hF : ContDiff ℝ ∞ (archMap W (-2) 1 0 ∘ fun z : ℂ => 1 - z) :=
      contDiff_archMap.comp (contDiff_const.sub contDiff_id)
    have hpos : ∀ z : ℂ, |z.im| < 3 → 0 < W + (1 - z).im / 20 := fun z hz => by
      obtain ⟨h1, h2⟩ := abs_lt.1 hz
      simp only [sub_im, one_im, zero_sub]
      linarith [show 3 / 2 ≤ W by rw [hW]; linarith]
    rw [hfe]
    refine ⟨hA.comp hF, fun z hz w hw h => ?_, fun z hz => ?_⟩
    · simp only [Function.comp_apply, ruledMap, Complex.ext_iff, zero_mul, add_zero,
        sub_right_inj, add_right_inj, mul_eq_mul_left_iff, neg_eq_zero, hu.ne', or_false] at h
      have := injOn_archMap (R := W) one_pos le_rfl (by norm_num) (hpos z hz) (hpos w hw)
        (Complex.ext h.1 h.2)
      simpa using this
    · have hsub : DifferentiableAt ℝ (fun w : ℂ => 1 - w) z := by fun_prop
      rw [fderiv_comp z (hA.differentiable (by simp) _) (hF.differentiable (by simp) z),
        fderiv_comp z (contDiff_archMap.differentiable (by simp) _) hsub,
        fderiv_const_sub, fderiv_fun_id, ContinuousLinearMap.det,
        ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
        ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
        ← ContinuousLinearMap.det, ← ContinuousLinearMap.det, ← ContinuousLinearMap.det,
        det_ruledMap ((hasDerivAt_id' _).const_sub _) (hasDerivAt_const _ _)
          (hasDerivAt_const _ _) (hasDerivAt_const _ _)]
      have hdet : (-ContinuousLinearMap.id ℝ ℂ).det = 1 := by
        rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_neg,
          ← neg_one_smul ℝ ((ContinuousLinearMap.id ℝ ℂ).toLinearMap), LinearMap.det_smul,
          Complex.finrank_real_complex]
        simp
      rw [hdet, mul_one]
      exact mul_pos (by simpa using hu) (det_archMap one_pos le_rfl (by norm_num) (hpos z hz))
  by_cases hl : e ∈ range loop
  · obtain ⟨hK, hb⟩ := P.climb_spec hg (ends e false)
    have hfe : P.edgeMap e = fun z => (P.mid (ends e false) : ℂ) + archMap (9 / 8)
        (P.height (ends e false) + unit g) (unit g) (P.climb (ends e false)) z := by
      funext z
      rw [edgeMap, if_neg h0, if_pos hl]
    have hpos : ∀ z : ℂ, |z.im| < 3 → 0 < 9 / 8 + z.im / 20 := fun z hz => by
      linarith [(abs_lt.1 hz).1]
    rw [hfe]
    refine ⟨contDiff_const.add contDiff_archMap, fun z hz w hw h => ?_, fun z hz => ?_⟩
    · exact injOn_archMap hu hK hb (hpos z hz) (hpos w hw) (add_left_cancel h)
    · rw [fderiv_const_add]
      exact det_archMap hu hK hb (hpos z hz)
  · obtain ⟨-, -, hd, -⟩ := (P.edgeRev_spec e).2.2 hl h0
    have hy : P.height (ends e (P.edgeRev e)) + unit g + unit g ≤
        P.height (ends e (!P.edgeRev e)) - unit g := by
      rw [height, height, hd]
      push_cast
      linarith
    have hfe : P.edgeMap e = risingMap
        (P.mid (ends e (P.edgeRev e)) + windowWarp (slotX (slot e (P.edgeRev e))))
        (P.mid (ends e (!P.edgeRev e))) (P.height (ends e (P.edgeRev e)) + unit g)
        (P.height (ends e (!P.edgeRev e)) - unit g) (unit g) := by
      funext z
      rw [edgeMap, if_neg h0, if_neg hl]
    rw [hfe]
    exact ⟨contDiff_risingMap, (risingMap_injective hu hy).injOn, fun z _ => det_risingMap hu hy z⟩

/-- A band is embedded near its rectangle with the orientation kept. -/
theorem band_embedded (e : Fin nE) : ∃ O, IsOpen O ∧ bandRect ⊆ O ∧
    ContDiffOn ℝ ∞ (P.band e) O ∧ InjOn (P.band e) O ∧
      ∀ z ∈ O, 0 < (fderiv ℝ (P.band e) z).det := by
  obtain ⟨hc, hi, hd⟩ := P.edgeMap_embedded hg e
  refine ⟨{z | |z.im| < 3}, isOpen_lt (continuous_abs.comp continuous_im) continuous_const,
    fun z hz => ?_, ?_⟩
  · show |z.im| < 3
    obtain ⟨-, h1, h2⟩ := hz
    rw [abs_lt]
    constructor <;> linarith
  cases hr : P.edgeRev e
  · have : P.band e = P.edgeMap e := funext fun z => by simp [band, hr]
    rw [this]
    exact ⟨hc.contDiffOn, hi, hd⟩
  · have : P.band e = P.edgeMap e ∘ fun z => 1 - z := funext fun z => by simp [band, hr]
    rw [this]
    refine ⟨(hc.comp (contDiff_const.sub contDiff_id)).contDiffOn, fun z hz w hw h => ?_,
      fun z hz => ?_⟩
    · simpa using hi (show |(1 - z).im| < 3 by simpa using hz)
        (show |(1 - w).im| < 3 by simpa using hw) h
    · have hsub : DifferentiableAt ℝ (fun w : ℂ => 1 - w) z := by fun_prop
      rw [fderiv_comp z (hc.differentiable (by simp) _) hsub, fderiv_const_sub, fderiv_fun_id,
        ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
        ContinuousLinearMap.toLinearMap_neg,
        ← neg_one_smul ℝ ((ContinuousLinearMap.id ℝ ℂ).toLinearMap), LinearMap.det_smul,
        Complex.finrank_real_complex]
      simpa using hd _ (show |(1 - z).im| < 3 by simpa using hz)

/-- A square lies in its column about its level. -/
theorem square_mem (v : Fin nV) {z : ℂ} (hz : z ∈ stdSquare) :
    (P.square hg v z).re ∈ P.column v ∧
      (P.square hg v z).im ∈ Icc (P.height v - unit g) (P.height v + unit g) := by
  obtain ⟨hu, -⟩ := unit_pos hg
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  rw [P.square_apply]
  refine ⟨P.mid_room v ((abs_windowWarp_le (abs_le.2 ⟨h1, h2⟩) (by norm_num)).trans
    (by norm_num)), ?_, ?_⟩ <;> simp only <;> nlinarith

/-- **An edge that rises** keeps to the column of its upper end between the levels of its ends. -/
theorem rising_mem {e : Fin nE} (hl : e ∉ range loop) (h0 : e ≠ e₀) {z : ℂ} (hz : z ∈ bandRect) :
    (P.edgeMap e z).re ∈ P.column (ends e (!P.edgeRev e)) ∧
    (P.edgeMap e z).im ∈ Icc (P.height (ends e (P.edgeRev e)) + unit g)
      (P.height (ends e (!P.edgeRev e)) - unit g) ∧
    ((P.edgeMap e z).im = P.height (ends e (P.edgeRev e)) + unit g → z.re = 0) ∧
    ((P.edgeMap e z).im = P.height (ends e (!P.edgeRev e)) - unit g → z.re = 1) := by
  classical
  obtain ⟨hu, -⟩ := unit_pos hg
  obtain ⟨-, w1, w2⟩ := windowWarp_slotX
  obtain ⟨hk, -, hd, -, hm2, hm1⟩ := (P.edgeRev_spec e).2.2 hl h0
  have hy : P.height (ends e (P.edgeRev e)) + unit g + unit g ≤
      P.height (ends e (!P.edgeRev e)) - unit g := by
    rw [height, height, hd]
    push_cast
    linarith
  rw [edgeMap, if_neg h0, if_neg hl]
  obtain ⟨ht, hs1, hs2⟩ := hz
  obtain ⟨hre, him⟩ := risingMap_bounds (x₀ := P.mid (ends e (P.edgeRev e)) +
    windowWarp (slotX (slot e (P.edgeRev e)))) (x₁ := P.mid (ends e (!P.edgeRev e))) hu hy ht
  refine ⟨?_, him⟩
  set v := ends e (!P.edgeRev e)
  set x₀ := P.mid (ends e (P.edgeRev e)) + windowWarp (slotX (slot e (P.edgeRev e))) with hx₀
  obtain ⟨m1, m2⟩ := P.mid_mem v
  have hn : (1 : ℝ) ≤ P.len v := by linarith
  have hs : |z.im| / 20 ≤ 1 / 10 := by
    have := abs_le.2 ⟨hs1, hs2⟩
    linarith
  have hx : 3 * (P.col v : ℝ) + 17 / 10 ≤ x₀ ∧ x₀ ≤ 3 * ((P.col v : ℝ) + P.len v) + 13 / 10 := by
    have : slot e (P.edgeRev e) = 2 ∨ slot e (P.edgeRev e) = 1 := by
      generalize slot e (P.edgeRev e) = k at hk
      fin_cases k <;> simp at hk ⊢
    rcases this with h | h
    · rw [hx₀, hm2 h, h, w2]
      constructor <;> linarith
    · rw [hx₀, hm1 h, h, w1]
      constructor <;> linarith
  constructor
  · linarith [hre.1, le_min hx.1 (show 3 * (P.col v : ℝ) + 17 / 10 ≤ P.mid v by linarith)]
  · linarith [hre.2, max_le hx.2
      (show P.mid v ≤ 3 * ((P.col v : ℝ) + P.len v) + 13 / 10 by linarith)]

/-- **A loop** keeps to the column of its vertex above it, goes up through the cut at `1 / 8`
and down at `7 / 8`. -/
theorem loop_mem (i : Fin g) {z : ℂ} (hz : z ∈ bandRect) :
    |(P.edgeMap (loop i) z).re - P.mid (ends (loop i) false)| ≤ 9 / 8 + z.im / 20 ∧
    (P.edgeMap (loop i) z).im ∈
      Icc (P.height (ends (loop i) false) + unit g) (9 / 8 + z.im / 20) ∧
    ((P.edgeMap (loop i) z).im = P.height (ends (loop i) false) + unit g →
      z.re = 0 ∨ z.re = 1) ∧
    (z.re ≤ 1 / 8 ∨ 7 / 8 ≤ z.re →
      (P.edgeMap (loop i) z).im ≤ -(101 / 100) ∧
      (z.re ≤ 1 / 8 → (P.edgeMap (loop i) z).re =
        P.mid (ends (loop i) false) - (9 / 8 + z.im / 20)) ∧
      (7 / 8 ≤ z.re → (P.edgeMap (loop i) z).re =
        P.mid (ends (loop i) false) + (9 / 8 + z.im / 20)) ∧
      ((P.edgeMap (loop i) z).im = -(101 / 100) → z.re = 1 / 8 ∨ z.re = 7 / 8)) ∧
    (z.re ∈ Icc (1 / 8 : ℝ) (7 / 8) → |z.im| ≤ 1 →
      -(101 / 100) ≤ (P.edgeMap (loop i) z).im ∧
      ((P.edgeMap (loop i) z).im = -(101 / 100) → z.re = 1 / 8 ∨ z.re = 7 / 8) ∧
      1 < ((P.edgeMap (loop i) z).re - P.mid (ends (loop i) false)) ^ 2 +
        max (P.edgeMap (loop i) z).im 0 ^ 2) := by
  classical
  obtain ⟨hu, -⟩ := unit_pos hg
  obtain ⟨hK, hb⟩ := P.climb_spec hg (ends (loop i) false)
  have hne : loop i ≠ e₀ := fun e => P.root.1 ⟨i, e⟩
  obtain ⟨ht, hs1, hs2⟩ := hz
  have hR : 0 < 9 / 8 + z.im / 20 := by linarith
  have hc : P.height (ends (loop i) false) + unit g + unit g / 8 +
      P.climb (ends (loop i) false) = -(101 / 100) := by rw [climb]; ring
  rw [edgeMap, if_neg hne, if_pos (mem_range_self i)]
  simp only [add_re, ofReal_re, add_sub_cancel_left, add_im, ofReal_im, zero_add]
  obtain ⟨b1, b2, b3⟩ := archMap_bounds (R := 9 / 8) hu hK hb hR ht
  refine ⟨b1, b2, b3, fun h8 => ?_, fun h8 hs => ?_⟩
  · obtain ⟨l1, l2, l3, l4⟩ := archMap_leg (R := 9 / 8) hu hK hb hR ht h8
    exact ⟨hc ▸ l1.2, fun h => by rw [l2 h]; ring, fun h => by rw [l3 h],
      fun e => l4 (e.trans hc.symm)⟩
  · obtain ⟨t1, t2, t3⟩ := archMap_top (R := 9 / 8) hu hK hb
      (by linarith [(abs_le.1 hs).1]) h8
    exact ⟨hc ▸ t1, fun e => t2 (e.trans hc.symm), t3⟩

/-- **The edge of the roots** lies below them, above the bottom. -/
theorem root_mem {z : ℂ} (hz : z ∈ bandRect) :
    (P.edgeMap e₀ z).re ∈ Icc (0 : ℝ) (3 * g + 3 / 2) ∧
    -(19 / 10) < (P.edgeMap e₀ z).im ∧
    (P.edgeMap e₀ z).im ≤ P.height (ends e₀ b₀) - unit g ∧
    ((P.edgeMap e₀ z).im = P.height (ends e₀ b₀) - unit g →
      (z.re = 0 ∧ (P.edgeMap e₀ z).re ∈ P.column (ends e₀ b₀)) ∨
        (z.re = 1 ∧ (P.edgeMap e₀ z).re ∈ P.column (ends e₀ (!b₀)))) := by
  classical
  obtain ⟨hu, hu'⟩ := unit_pos hg
  have hroom := P.root_room
  obtain ⟨ht, hs1, hs2⟩ := hz
  set xL := P.mid (ends e₀ b₀) with hxL
  set xR := P.mid (ends e₀ (!b₀)) with hxR
  have hR : 0 < (xR - xL) / 2 + (1 - z).im / 20 := by
    simp only [sub_im, one_im]
    linarith
  obtain ⟨b1, b2, b3⟩ := archMap_bounds (R := (xR - xL) / 2) (y₀ := -2) (η := 1) (K := 0) one_pos
    le_rfl (by norm_num) hR
    (show (1 - z).re ∈ Icc (0 : ℝ) 1 by
      simp only [sub_re, one_re]; constructor <;> linarith [ht.1, ht.2])
  obtain ⟨m1, m2⟩ := P.mid_mem (ends e₀ b₀)
  obtain ⟨n1, n2⟩ := P.mid_mem (ends e₀ (!b₀))
  have hgu : unit g * g = 1 / 16 := by
    have : (0 : ℝ) < g := by positivity
    rw [unit]
    field_simp
  have hR0 : (P.col (ends e₀ (!b₀)) : ℝ) + P.len (ends e₀ (!b₀)) ≤ g := by
    exact_mod_cast P.col_add_len _
  have hc0 : (0 : ℝ) ≤ P.col (ends e₀ b₀) := Nat.cast_nonneg _
  have h0 : P.height (ends e₀ b₀) = -(8 / 5) := by simp [height, P.root.2.2.2.1]
  obtain ⟨a1, a2⟩ := abs_le.1 b1
  simp only [sub_im, one_im, zero_sub] at a1 a2 b2 hR
  set F := archMap ((xR - xL) / 2) (-2) 1 0 (1 - z) with hF
  have hG : P.edgeMap e₀ z =
      ⟨(xL + xR) / 2 - F.re, P.height (ends e₀ b₀) - 3 * unit g - unit g * F.im⟩ := by
    rw [edgeMap, if_pos rfl]
    simp [rootMap, ruledMap, hF, xL, xR]
    ring
  rw [hG, h0]
  refine ⟨⟨by simp only; linarith, by simp only; linarith⟩, ?_, ?_, fun e => ?_⟩
  · simp only
    have h1 : unit g * F.im ≤ unit g * (3 * g / 2) := by
      refine mul_le_mul_of_nonneg_left ?_ hu.le
      linarith [b2.2]
    rw [show unit g * (3 * (g : ℝ) / 2) = 3 / 32 by linear_combination (3 / 2) * hgu] at h1
    linarith
  · simp only
    nlinarith [b2.1]
  · simp only at e ⊢
    have hF2 : F.im = -2 := by nlinarith
    rcases b3 hF2 with h | h <;> simp only [sub_re, one_re] at h
    · refine .inr ⟨by linarith, ?_⟩
      have hre : F.re = -((xR - xL) / 2 + (1 - z).im / 20) := by
        rw [hF, archMap_start (by simp; linarith)]
      rw [hre, show (xL + xR) / 2 - -((xR - xL) / 2 + (1 - z).im / 20) =
        P.mid (ends e₀ (!b₀)) + -z.im / 20 by simp [xR]; ring]
      exact P.mid_room _ (abs_le.2 ⟨by linarith, by linarith⟩)
    · refine .inl ⟨by linarith, ?_⟩
      have hre : F.re = (xR - xL) / 2 + (1 - z).im / 20 := by
        rw [hF, archMap_end (by simp; linarith)]
      rw [hre, show (xL + xR) / 2 - ((xR - xL) / 2 + (1 - z).im / 20) =
        P.mid (ends e₀ b₀) + z.im / 20 by simp [xL]; ring]
      exact P.mid_room _ (abs_le.2 ⟨by linarith, by linarith⟩)

end TreePlan

end Canon

end
