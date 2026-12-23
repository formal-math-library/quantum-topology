import Canon.Lemmas.DecompositionSpace.BingWhitehead.Isotopy
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Order.Monotone.Union
import Mathlib.Algebra.Field.Periodic

/-!
# Squeezing a solid torus fixed on its boundary

A solid torus is the product of the closed unit ball of a normed space and the circle `ℝ / ℤ`.
Given an increasing map `φ` of `ℝ` commuting with translation by one, a radius `r < 1` and a
thickness `δ`, a homeomorphism of the solid torus fixed on the boundary sends the part of radius
`r` into radius `δ` while its circle coordinate moves by `φ`. An increasing `φ` carrying four
prescribed points of a period to four prescribed points is piecewise linear.
-/

open Set Function Metric Topology
open scoped unitInterval

namespace BingWhitehead

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The product of the closed unit ball of `E` and the circle. -/
abbrev SolidTorus : Type _ := closedBall (0 : E) 1 × UnitAddCircle

/-- The points off the boundary of the solid torus. -/
def torusInterior : Set (SolidTorus E) := {p | ‖(p.1 : E)‖ < 1}

/-- The point of the core circle above `t`. -/
def core (t : ℝ) : SolidTorus E := (⟨0, mem_closedBall_self zero_le_one⟩, t)

variable {E}

omit [NormedSpace ℝ E] in
theorem isOpen_torusInterior : IsOpen (torusInterior E) :=
  isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const

omit [NormedSpace ℝ E] in
theorem continuous_core : Continuous (core E) :=
  continuous_const.prodMk (AddCircle.continuous_mk' 1)

omit [NormedSpace ℝ E] in
theorem norm_fst_le (p : SolidTorus E) : ‖(p.1 : E)‖ ≤ 1 :=
  mem_closedBall_zero_iff.1 p.1.2

/-- An increasing degree one map of the line. -/
structure DegreeOne where
  /-- The underlying map. -/
  toFun : ℝ → ℝ
  continuous : Continuous toFun
  strictMono : StrictMono toFun
  add_one : ∀ y, toFun (y + 1) = toFun y + 1

namespace DegreeOne

variable (φ : DegreeOne)

theorem periodic_sub : Periodic (fun y => φ.toFun y - y) 1 := fun y => by
  simp only [φ.add_one y]; ring

/-- The displacement of a degree one map as a function on the circle. -/
def disp : UnitAddCircle → ℝ := φ.periodic_sub.lift

@[simp] theorem disp_coe (y : ℝ) : φ.disp y = φ.toFun y - y := φ.periodic_sub.lift_coe y

theorem continuous_disp : Continuous φ.disp :=
  Continuous.quotient_liftOn' (φ.continuous.sub continuous_id) _

/-- Interpolation `y ↦ y + s (φ y - y)` is strictly increasing. -/
theorem strictMono_interp {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    StrictMono fun y => y + s * (φ.toFun y - y) := by
  intro a b hab
  have h := φ.strictMono hab
  show a + s * (φ.toFun a - a) < b + s * (φ.toFun b - b)
  nlinarith [mul_nonneg hs.1 (sub_pos.2 h).le, mul_nonneg (sub_nonneg.2 hs.2) (sub_pos.2 hab).le]

/-- Points of the line with the same image in the circle differ by an integer. -/
theorem exists_int_of_coe_eq {a b : ℝ} (h : (a : UnitAddCircle) = b) : ∃ n : ℤ, b = a + n := by
  have h0 : ((b - a : ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).1 h0
  refine ⟨n, ?_⟩
  rw [zsmul_one] at hn
  linarith

/-- The interpolated circle maps are bijective. -/
theorem bijective_interp {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Bijective fun θ : UnitAddCircle => θ + ((s * φ.disp θ : ℝ) : UnitAddCircle) := by
  set g : ℝ → ℝ := fun y => y + s * (φ.toFun y - y) with hg
  have hval : ∀ y : ℝ,
      (y : UnitAddCircle) + ((s * φ.disp y : ℝ) : UnitAddCircle) = (g y : UnitAddCircle) := by
    intro y
    rw [disp_coe, ← AddCircle.coe_add]
  have hg1 : ∀ (y : ℝ) (n : ℤ), g (y + n) = g y + n := by
    intro y n
    have h := φ.periodic_sub.int_mul n y
    simp only [mul_one] at h
    simp only [hg, h]
    ring
  have hmono : StrictMono g := φ.strictMono_interp hs
  constructor
  · intro θ θ'
    induction θ using QuotientAddGroup.induction_on with | H a => ?_
    induction θ' using QuotientAddGroup.induction_on with | H b => ?_
    intro h
    obtain ⟨n, hn⟩ := exists_int_of_coe_eq ((hval a).symm.trans (h.trans (hval b)))
    have hb : b = a + n := hmono.injective (by rw [hg1, hn])
    rw [hb, AddCircle.coe_add]
    have hn0 : ((n : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff 1).2 ⟨n, zsmul_one n⟩
    rw [hn0, add_zero]
  · intro θ
    induction θ using QuotientAddGroup.induction_on with | H w => ?_
    have hc : Continuous g :=
      continuous_id.add (continuous_const.mul (φ.continuous.sub continuous_id))
    have h0 := hg1 0 ⌊w - g 0⌋
    have h1 := hg1 0 (⌊w - g 0⌋ + 1)
    rw [zero_add] at h0 h1
    have hw : w ∈ Icc (g ⌊w - g 0⌋) (g ((⌊w - g 0⌋ + 1 : ℤ) : ℝ)) := by
      rw [h0, h1]
      push_cast
      constructor <;> linarith [Int.floor_le (w - g 0), Int.lt_floor_add_one (w - g 0)]
    obtain ⟨y, -, hy⟩ := intermediate_value_Icc (by push_cast; linarith) hc.continuousOn hw
    exact ⟨y, (hval y).trans (congrArg _ hy)⟩

/-- The piecewise linear map through four prescribed points of one period. -/
theorem exists_through {k p : Fin 4 → ℝ} (hk : StrictMono k) (hk1 : k 3 < k 0 + 1)
    (hp : StrictMono p) (hp1 : p 3 < p 0 + 1) : ∃ φ : DegreeOne, ∀ i, φ.toFun (k i) = p i := by
  have h01 : k 0 < k 1 := hk (by decide)
  have h12 : k 1 < k 2 := hk (by decide)
  have h23 : k 2 < k 3 := hk (by decide)
  have p01 : p 0 < p 1 := hp (by decide)
  have p12 : p 1 < p 2 := hp (by decide)
  have p23 : p 2 < p 3 := hp (by decide)
  let seg : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun a b a' b' y =>
    (b' - a') / (b - a) * (max a (min b y) - a)
  let G : ℝ → ℝ := fun y => p 0 + seg (k 0) (k 1) (p 0) (p 1) y + seg (k 1) (k 2) (p 1) (p 2) y +
    seg (k 2) (k 3) (p 2) (p 3) y + seg (k 3) (k 0 + 1) (p 3) (p 0 + 1) y
  have segc : ∀ a b a' b', Continuous (seg a b a' b') := fun a b a' b' => by fun_prop
  have hGc : Continuous G := by
    simp only [G]
    fun_prop
  have lo : ∀ {a b a' b' y : ℝ}, a < b → y ≤ a → seg a b a' b' y = 0 := by
    intro a b a' b' y hab hy
    simp only [seg, min_eq_right (hy.trans hab.le), max_eq_left hy, sub_self, mul_zero]
  have hi : ∀ {a b a' b' y : ℝ}, a < b → b ≤ y → seg a b a' b' y = b' - a' := by
    intro a b a' b' y hab hy
    simp only [seg, min_eq_left hy, max_eq_right hab.le]
    rw [div_mul_cancel₀]
    exact (sub_pos.2 hab).ne'
  have mid : ∀ {a b a' b' y : ℝ}, a ≤ y → y ≤ b →
      seg a b a' b' y = (b' - a') / (b - a) * (y - a) := by
    intro a b a' b' y h1 h2
    simp only [seg, min_eq_right h2, max_eq_right h1]
  have hmono : StrictMonoOn G (Icc (k 0) (k 0 + 1)) := by
    have sm : ∀ {a b a' b' y z : ℝ}, a < b → a' < b' → a ≤ y → z ≤ b → y < z →
        seg a b a' b' y < seg a b a' b' z := by
      intro a b a' b' y z hab hab' hy hz hyz
      rw [mid hy (hyz.le.trans hz), mid (hy.trans hyz.le) hz]
      exact mul_lt_mul_of_pos_left (by linarith) (div_pos (by linarith) (by linarith))
    have m1 : StrictMonoOn G (Icc (k 0) (k 1)) := fun y hy z hz hyz => by
      simp only [G, lo h12 hy.2, lo h12 hz.2, lo h23 (hy.2.trans h12.le),
        lo h23 (hz.2.trans h12.le), lo hk1 (hy.2.trans (h12.trans h23).le),
        lo hk1 (hz.2.trans (h12.trans h23).le)]
      linarith [sm h01 p01 hy.1 hz.2 hyz]
    have m2 : StrictMonoOn G (Icc (k 1) (k 2)) := fun y hy z hz hyz => by
      simp only [G, hi h01 hy.1, hi h01 hz.1, lo h23 hy.2, lo h23 hz.2,
        lo hk1 (hy.2.trans h23.le), lo hk1 (hz.2.trans h23.le)]
      linarith [sm h12 p12 hy.1 hz.2 hyz]
    have m3 : StrictMonoOn G (Icc (k 2) (k 3)) := fun y hy z hz hyz => by
      simp only [G, hi h01 (h12.le.trans hy.1), hi h01 (h12.le.trans hz.1), hi h12 hy.1,
        hi h12 hz.1, lo hk1 hy.2, lo hk1 hz.2]
      linarith [sm h23 p23 hy.1 hz.2 hyz]
    have m4 : StrictMonoOn G (Icc (k 3) (k 0 + 1)) := fun y hy z hz hyz => by
      simp only [G, hi h01 ((h12.trans h23).le.trans hy.1), hi h01 ((h12.trans h23).le.trans hz.1),
        hi h12 (h23.le.trans hy.1), hi h12 (h23.le.trans hz.1), hi h23 hy.1, hi h23 hz.1]
      linarith [sm hk1 hp1 hy.1 hz.2 hyz]
    have u12 := StrictMonoOn.union m1 m2 (isGreatest_Icc h01.le) (isLeast_Icc h12.le)
    rw [Icc_union_Icc_eq_Icc h01.le h12.le] at u12
    have u13 := u12.union m3 (isGreatest_Icc (h01.trans h12).le) (isLeast_Icc h23.le)
    rw [Icc_union_Icc_eq_Icc (h01.trans h12).le h23.le] at u13
    have u14 := u13.union m4 (isGreatest_Icc ((h01.trans h12).trans h23).le) (isLeast_Icc hk1.le)
    rwa [Icc_union_Icc_eq_Icc ((h01.trans h12).trans h23).le hk1.le] at u14
  have hG0 : G (k 0) = p 0 := by
    simp only [G, lo h01 le_rfl, lo h12 h01.le, lo h23 (h01.trans h12).le,
      lo hk1 ((h01.trans h12).trans h23).le, add_zero]
  have hG1 : G (k 0 + 1) = p 0 + 1 := by
    simp only [G, hi h01 ((h12.trans h23).trans hk1).le, hi h12 (h23.trans hk1).le,
      hi h23 hk1.le, hi hk1 le_rfl]
    ring
  let H : ℝ → ℝ := fun s => G (k 0 + s) - s
  let F : ℝ → ℝ := fun y => H (Int.fract (y - k 0)) + (y - k 0)
  have hH : Continuous fun s => H (Int.fract s) :=
    ContinuousOn.comp_fract'' (f := H)
      ((hGc.comp (continuous_const.add continuous_id)).sub continuous_id).continuousOn
      (by simp only [H, add_zero, hG0, hG1]; ring)
  have hFeq : ∀ y, F y = G (k 0 + Int.fract (y - k 0)) + ⌊y - k 0⌋ := by
    intro y
    simp only [F, H, Int.fract]
    ring
  have hin : ∀ y, k 0 + Int.fract (y - k 0) ∈ Icc (k 0) (k 0 + 1) := fun y =>
    ⟨le_add_of_nonneg_right (Int.fract_nonneg _),
      by linarith [Int.fract_lt_one (y - k 0)]⟩
  refine ⟨⟨F, (hH.comp (continuous_id.sub continuous_const)).add
    (continuous_id.sub continuous_const), ?_, ?_⟩, ?_⟩
  · intro y z hyz
    rw [hFeq, hFeq]
    have hle : ⌊y - k 0⌋ ≤ ⌊z - k 0⌋ := Int.floor_le_floor (by linarith)
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq]
      refine add_lt_add_left ?_ _
      refine hmono (hin y) (hin z) ?_
      simp only [Int.fract, heq]
      linarith
    · have h1 : G (k 0 + Int.fract (y - k 0)) < G (k 0 + 1) :=
        hmono (hin y) (right_mem_Icc.2 (by linarith)) (by linarith [Int.fract_lt_one (y - k 0)])
      have h2 : G (k 0) ≤ G (k 0 + Int.fract (z - k 0)) :=
        hmono.monotoneOn (left_mem_Icc.2 (by linarith)) (hin z) (hin z).1
      have h3 : (⌊y - k 0⌋ : ℝ) + 1 ≤ ⌊z - k 0⌋ := by exact_mod_cast hlt
      linarith
  · intro y
    simp only [F, add_sub_right_comm y 1 (k 0), Int.fract_add_one]
    ring
  · intro i
    show F (k i) = p i
    have hfr : Int.fract (k i - k 0) = k i - k 0 := by
      refine Int.fract_eq_self.2 ⟨sub_nonneg.2 (hk.monotone (Fin.zero_le i)), ?_⟩
      have := hk.monotone (Fin.le_last i)
      change k i ≤ k 3 at this
      linarith
    simp only [F, H, hfr, add_sub_cancel, sub_add_cancel]
    fin_cases i
    · exact hG0
    · simp only [G]
      show _ + seg _ _ _ _ (k 1) + seg _ _ _ _ (k 1) + seg _ _ _ _ (k 1) + seg _ _ _ _ (k 1) = p 1
      rw [hi h01 le_rfl, lo h12 le_rfl, lo h23 h12.le, lo hk1 (h12.trans h23).le]
      ring
    · simp only [G]
      show _ + seg _ _ _ _ (k 2) + seg _ _ _ _ (k 2) + seg _ _ _ _ (k 2) + seg _ _ _ _ (k 2) = p 2
      rw [hi h01 h12.le, hi h12 le_rfl, lo h23 le_rfl, lo hk1 h23.le]
      ring
    · simp only [G]
      show _ + seg _ _ _ _ (k 3) + seg _ _ _ _ (k 3) + seg _ _ _ _ (k 3) + seg _ _ _ _ (k 3) = p 3
      rw [hi h01 (h12.trans h23).le, hi h12 h23.le, hi h23 le_rfl, lo hk1 le_rfl]
      ring

end DegreeOne

section Squeeze

variable [ProperSpace E]

/-- For `r < 1`, `δ > 0` and an increasing degree one map `φ` there is an isotopy of the solid
torus, fixed on the boundary, which at time one carries radius at most `r` into radius at most `δ`
and moves the circle coordinate there by `φ`. -/
theorem exists_squeeze (φ : DegreeOne) {r δ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hδ : 0 < δ)
    (hδ1 : δ < 1) :
    ∃ Φ : DecompositionSpace.SupportedIsotopy (SolidTorus E) (torusInterior E),
      ∀ (x : closedBall (0 : E) 1) (t : ℝ), ‖(x : E)‖ ≤ r →
        ‖((Φ.slice 1 (x, t)).1 : E)‖ ≤ δ ∧
          (Φ.slice 1 (x, t)).2 = (φ.toFun t : UnitAddCircle) := by
  -- the radius and the radial profile at time `τ`
  let d : I → ℝ := fun τ => (1 - (τ : ℝ)) * r + (τ : ℝ) * δ
  have hd : ∀ τ, 0 < d τ ∧ d τ < 1 := fun τ => by
    have h0 := τ.2.1
    have h1 := τ.2.2
    constructor <;> simp only [d]
    · rcases h0.eq_or_lt with h | h
      · rw [← h]; linarith
      · nlinarith [mul_pos h hδ, mul_nonneg (sub_nonneg.2 h1) hr0.le]
    · rcases h0.eq_or_lt with h | h
      · rw [← h]; linarith
      · nlinarith [mul_pos h (sub_pos.2 hδ1), mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 hr1).le]
  let g : I → ℝ → ℝ := fun τ ρ => d τ + (1 - d τ) * ((ρ - r) / (1 - r))
  let lam : I → ℝ → ℝ := fun τ ρ => g τ (max ρ r) / max ρ r
  let ν : I → ℝ → ℝ := fun τ ρ => (τ : ℝ) * min 1 (max 0 ((1 - ρ) / (1 - r)))
  have hlamc : Continuous fun q : I × ℝ => lam q.1 q.2 := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun q => ?_
    exact (hr0.trans_le (le_max_right q.2 r)).ne'
  have hgr : ∀ τ, g τ r = d τ := fun τ => by simp [g]
  have hg1 : ∀ τ, g τ 1 = 1 := fun τ => by
    simp only [g, div_self (sub_pos.2 hr1).ne']
    ring
  have hgm : ∀ τ, StrictMono (g τ) := fun τ a b hab => by
    simp only [g]
    have h1 : (a - r) / (1 - r) < (b - r) / (1 - r) :=
      div_lt_div_of_pos_right (by linarith) (by linarith)
    nlinarith [(hd τ).2]
  have hgpos : ∀ τ ρ, 0 < g τ (max ρ r) := fun τ ρ =>
    ((hgr τ).symm ▸ (hd τ).1).trans_le ((hgm τ).monotone (le_max_right ρ r))
  have hlam0 : ∀ τ ρ, 0 < lam τ ρ := fun τ ρ =>
    div_pos (hgpos τ ρ) (hr0.trans_le (le_max_right ρ r))
  have hlow : ∀ τ, ∀ ρ ≤ r, lam τ ρ = d τ / r := fun τ ρ h => by
    simp only [lam, max_eq_right h, hgr]
  have hup : ∀ τ ρ, r ≤ ρ → lam τ ρ * ρ = g τ ρ := fun τ ρ h => by
    simp only [lam, max_eq_left h, div_mul_cancel₀ _ (hr0.trans_le h).ne']
  have hradm : ∀ τ, StrictMonoOn (fun ρ => lam τ ρ * ρ) (Ici 0) := by
    intro τ a ha b hb hab
    rcases le_or_gt b r with h | h
    · simp only [hlow τ a (hab.le.trans h), hlow τ b h]
      exact mul_lt_mul_of_pos_left hab (div_pos (hd τ).1 hr0)
    · simp only [hup τ b h.le]
      rcases le_or_gt a r with h' | h'
      · simp only [hlow τ a h']
        calc d τ / r * a ≤ d τ / r * r := mul_le_mul_of_nonneg_left h' (div_pos (hd τ).1 hr0).le
          _ = g τ r := by rw [div_mul_cancel₀ _ hr0.ne', hgr]
          _ < g τ b := hgm τ h
      · simp only [hup τ a h'.le]
        exact hgm τ hab
  have hone : ∀ τ, lam τ 1 = 1 := fun τ => by
    simp only [lam, max_eq_left hr1.le, hg1, div_one]
  have hzero : ∀ ρ, lam 0 ρ = 1 := fun ρ => by
    have h : g 0 (max ρ r) = max ρ r := by
      simp only [g, d, Icc.coe_zero]
      have h1 : (1 : ℝ) - r ≠ 0 := (sub_pos.2 hr1).ne'
      field_simp
      ring
    simp only [lam, h, div_self (hr0.trans_le (le_max_right ρ r)).ne']
  have hrad1 : ∀ τ, ∀ ρ ∈ Icc (0 : ℝ) 1, lam τ ρ * ρ ≤ 1 := fun τ ρ hρ => by
    have := (hradm τ).monotoneOn hρ.1 (mem_Ici.2 zero_le_one) hρ.2
    simpa [hone] using this
  have hν : ∀ τ ρ, ν τ ρ ∈ Icc (0 : ℝ) 1 := fun τ ρ =>
    ⟨mul_nonneg τ.2.1 (le_min zero_le_one (le_max_left _ _)),
      mul_le_one₀ τ.2.2 (le_min zero_le_one (le_max_left _ _)) (min_le_left _ _)⟩
  have hνr : ∀ ρ ≤ r, ν 1 ρ = 1 := fun ρ h => by
    have : 1 ≤ (1 - ρ) / (1 - r) := by rw [le_div_iff₀ (by linarith)]; linarith
    simp [ν, le_trans this (le_max_right _ _)]
  let f : I × SolidTorus E → I × SolidTorus E := fun q =>
    (q.1, (⟨lam q.1 ‖(q.2.1 : E)‖ • (q.2.1 : E), mem_closedBall_zero_iff.2 (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hlam0 _ _)]
        exact hrad1 _ _ ⟨norm_nonneg _, norm_fst_le q.2⟩)⟩,
      q.2.2 + ((ν q.1 ‖(q.2.1 : E)‖ * φ.disp q.2.2 : ℝ) : UnitAddCircle)))
  have hn : Continuous fun q : I × SolidTorus E => ((q.1, ‖(q.2.1 : E)‖) : I × ℝ) :=
    continuous_fst.prodMk (continuous_norm.comp
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))
  have hfc : Continuous f := by
    refine continuous_fst.prodMk (Continuous.prodMk (Continuous.subtype_mk ((hlamc.comp hn).smul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))) _)
        ((continuous_snd.comp continuous_snd).add ((AddCircle.continuous_mk' 1).comp
          (Continuous.mul (Continuous.comp (g := fun q : I × ℝ => ν q.1 q.2) ?_ hn)
            (φ.continuous_disp.comp (continuous_snd.comp continuous_snd))))))
    fun_prop
  have hnorm : ∀ τ (x : E), ‖lam τ ‖x‖ • x‖ = lam τ ‖x‖ * ‖x‖ := fun τ x => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hlam0 _ _)]
  have hinj : Injective f := by
    rintro ⟨τ, x, θ⟩ ⟨τ', x', θ'⟩ h
    obtain ⟨rfl, h'⟩ := Prod.ext_iff.1 h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
    have h1' : lam τ ‖(x : E)‖ • (x : E) = lam τ ‖(x' : E)‖ • (x' : E) :=
      congrArg Subtype.val h1
    have hρ : ‖(x : E)‖ = ‖(x' : E)‖ :=
      (hradm τ).injOn (norm_nonneg _) (norm_nonneg _) (by simp only [← hnorm, h1'])
    have hx : x = x' := by
      rw [hρ] at h1'
      exact Subtype.ext (smul_right_injective E (hlam0 _ _).ne' h1')
    subst hx
    exact Prod.ext rfl (Prod.ext rfl ((φ.bijective_interp (hν _ _)).1 h2))
  have hsurj : Surjective f := by
    rintro ⟨τ, y, ψ⟩
    have hx : ∃ x : closedBall (0 : E) 1, lam τ ‖(x : E)‖ • (x : E) = y := by
      rcases eq_or_ne (y : E) 0 with hy | hy
      · exact ⟨y, by rw [hy, smul_zero]⟩
      · have hy0 : 0 < ‖(y : E)‖ := norm_pos_iff.2 hy
        have hc : Continuous fun ρ => lam τ ρ * ρ :=
          (hlamc.comp (Continuous.prodMk_right τ)).mul continuous_id
        obtain ⟨s, hs, hsy⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
          (show ‖(y : E)‖ ∈ Icc (lam τ 0 * 0) (lam τ 1 * 1) by
            rw [mul_zero, hone, mul_one]
            exact ⟨norm_nonneg _, mem_closedBall_zero_iff.1 y.2⟩)
        have hsn : ‖(s / ‖(y : E)‖) • (y : E)‖ = s := by
          rw [norm_smul, norm_div, Real.norm_eq_abs, abs_of_nonneg hs.1, norm_norm,
            div_mul_cancel₀ _ hy0.ne']
        refine ⟨⟨(s / ‖(y : E)‖) • (y : E), mem_closedBall_zero_iff.2 (hsn.trans_le hs.2)⟩, ?_⟩
        simp only [hsn, smul_smul, ← mul_div_assoc]
        rw [show lam τ s * s = ‖(y : E)‖ from hsy, div_self hy0.ne', one_smul]
    obtain ⟨x, hx⟩ := hx
    obtain ⟨θ, hθ⟩ := (φ.bijective_interp (hν τ ‖(x : E)‖)).2 ψ
    exact ⟨(τ, x, θ), Prod.ext rfl (Prod.ext (Subtype.ext hx) hθ)⟩
  refine ⟨⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hfc,
    fun _ => rfl, fun p => ?_, fun τ p hp => ?_⟩, fun x t hx => ⟨?_, ?_⟩⟩
  · show f (0, p) = (0, p)
    refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) ?_)
    · simp only [f, hzero, one_smul]
    · simp [f, ν]
  · show f (τ, p) = (τ, p)
    have h1 : ‖(p.1 : E)‖ = 1 := le_antisymm (norm_fst_le p) (not_lt.1 hp)
    refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) ?_)
    · simp only [f, h1, hone, one_smul]
    · simp [f, h1, ν]
  · show ‖lam 1 ‖(x : E)‖ • (x : E)‖ ≤ δ
    rw [hnorm, hlow _ _ hx, show d 1 = δ by simp [d]]
    calc δ / r * ‖(x : E)‖ ≤ δ / r * r := mul_le_mul_of_nonneg_left hx (div_pos hδ hr0).le
      _ = δ := div_mul_cancel₀ _ hr0.ne'
  · show (t : UnitAddCircle) + ((ν 1 ‖(x : E)‖ * φ.disp t : ℝ) : UnitAddCircle) = _
    rw [hνr _ hx, one_mul, DegreeOne.disp_coe, ← AddCircle.coe_add, add_sub_cancel]

end Squeeze

end BingWhitehead
