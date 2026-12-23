import Canon.Geometry.Manifold.Chain.Intersection
import Mathlib.Topology.Instances.AddCircle.Defs

open Set Filter Function Metric Topology Manifold
open scoped ContDiff

noncomputable section

local notation "𝔼" d:max => EuclideanSpace ℝ (Fin d)
local notation "𝓠" n:max => modelWithCornersEuclideanQuadrant n

namespace HT.Witnesses.Geometry.Manifold.Chain.Intersection

theorem contDiffOn_of_locallyAffine {m : ℕ} {f : 𝔼 m → 𝔼 m} {s : Set (𝔼 m)}
    (A : 𝔼 m →L[ℝ] 𝔼 m) (h : ∀ w ∈ s, ∃ c, ∀ᶠ z in 𝓝[s] w, f z = A z + c) :
    ContDiffOn ℝ ∞ f s := by
  intro w hw
  obtain ⟨c, hc⟩ := h w hw
  have hA : ContDiff ℝ ∞ fun z ↦ A z + c := A.contDiff.add contDiff_const
  exact hA.contDiffWithinAt.congr_of_eventuallyEq hc (hc.self_of_nhdsWithin hw)

theorem fderivWithin_of_locallyAffine {m : ℕ} {f : 𝔼 m → 𝔼 m} {s : Set (𝔼 m)} {w : 𝔼 m}
    (A : 𝔼 m →L[ℝ] 𝔼 m) (c : 𝔼 m) (hs : UniqueDiffWithinAt ℝ s w) (hw : w ∈ s)
    (h : ∀ᶠ z in 𝓝[s] w, f z = A z + c) : fderivWithin ℝ f s w = A := by
  have hA : HasFDerivWithinAt (fun z ↦ A z + c) A s w :=
    (A.hasFDerivAt.add_const c).hasFDerivWithinAt
  exact (hA.congr_of_eventuallyEq h (h.self_of_nhdsWithin hw)).fderivWithin hs

/-- The diagonal map `w ↦ (s_i w_i)_i`. -/
def diagCLM {m : ℕ} (s : Fin m → ℝ) : 𝔼 m →L[ℝ] 𝔼 m :=
  LinearMap.toContinuousLinearMap
    { toFun w := WithLp.toLp 2 fun i ↦ s i * w i
      map_add' x y := by ext i; simp [mul_add]
      map_smul' r x := by ext i; simp; ring }

@[simp] theorem diagCLM_apply {m : ℕ} (s : Fin m → ℝ) (w : 𝔼 m) (i : Fin m) :
    diagCLM s w i = s i * w i := rfl

/-- `-1` if `b`, else `1`. -/
def sgnU (b : Bool) : ℝˣ := if b then -1 else 1

@[simp] theorem sgnU_mul_self (b : Bool) : (sgnU b : ℝ) * sgnU b = 1 := by
  cases b <;> simp [sgnU]

/-- `t ↦ 1 - t` if `b`, else `t ↦ t`. -/
def flipCoord (b : Bool) (t : ℝ) : ℝ := if b then 1 - t else t

theorem flipCoord_eq (b : Bool) (t : ℝ) :
    flipCoord b t = (sgnU b : ℝ) * t + (if b then 1 else 0) := by
  cases b
  · simp [flipCoord, sgnU]
  · simp [flipCoord, sgnU]; ring

theorem flipCoord_flipCoord (b : Bool) (t : ℝ) : flipCoord b (flipCoord b t) = t := by
  cases b <;> simp [flipCoord]

theorem flipCoord_mem (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    flipCoord b t ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp only [flipCoord, Bool.false_eq_true, if_false, if_true] <;>
    [exact ht; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩]

theorem contDiff_flipCoord (b : Bool) : ContDiff ℝ ∞ (flipCoord b) := by
  cases b
  · exact contDiff_id
  · exact contDiff_const.sub contDiff_id

theorem continuous_flipCoord (b : Bool) : Continuous (flipCoord b) :=
  (contDiff_flipCoord b).continuous

instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-- The circle `S¹ = ℝ/ℤ`. -/
abbrev Circ : Type := AddCircle (1 : ℝ)

/-- The cut point `0` or `1/2` of a circle chart. -/
def off (c : Bool) : ℝ := if c then 1 / 2 else 0

/-- The coordinate `x - c ∈ [0, 1)` of a point of the circle. -/
def circCoord (c : Bool) (x : Circ) : ℝ := (AddCircle.equivIco 1 (off c) x : ℝ) - off c

theorem circCoord_mem (c : Bool) (x : Circ) : 0 ≤ circCoord c x ∧ circCoord c x < 1 := by
  have h := (AddCircle.equivIco 1 (off c) x).2
  exact ⟨sub_nonneg.2 h.1, by rw [circCoord]; linarith [h.2]⟩

theorem coe_circCoord (c : Bool) (x : Circ) : ((circCoord c x + off c : ℝ) : Circ) = x := by
  rw [circCoord, sub_add_cancel]
  exact AddCircle.coe_equivIco

theorem circCoord_coe (c : Bool) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    circCoord c ((t + off c : ℝ) : Circ) = t := by
  rw [circCoord, AddCircle.equivIco_coe_eq ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  simp

theorem circCoord_pos {c : Bool} {x : Circ} (hx : x ≠ (off c : Circ)) : 0 < circCoord c x := by
  refine lt_of_le_of_ne (circCoord_mem c x).1 fun h ↦ hx ?_
  rw [← coe_circCoord c x, ← h, zero_add]

theorem continuousAt_circCoord {c : Bool} {x : Circ} (hx : x ≠ (off c : Circ)) :
    ContinuousAt (circCoord c) x :=
  (continuousAt_subtype_val.comp (AddCircle.continuousAt_equivIco 1 (off c) hx)).sub
    continuousAt_const

theorem coe_ne_off {c : Bool} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ((t + off c : ℝ) : Circ) ≠ (off c : Circ) := by
  intro h
  have h1 := circCoord_coe c (Ioo_subset_Ico_self ht)
  rw [h, show (off c : Circ) = ((0 + off c : ℝ) : Circ) by rw [zero_add],
    circCoord_coe c (left_mem_Ico.2 one_pos)] at h1
  exact ht.1.ne h1

/-- The coordinate of the quadrant `[0, ∞) ⊆ ℝ¹`. -/
theorem continuous_coord : Continuous fun v : EuclideanQuadrant 1 ↦ v.val 0 :=
  (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val

/-- The chart `S¹ ∖ {c} → (0, 1)`, `x ↦ x - c`. -/
def circleChart (c : Bool) : OpenPartialHomeomorph Circ (EuclideanQuadrant 1) where
  source := {(off c : Circ)}ᶜ
  target := {v | 0 < v.val 0 ∧ v.val 0 < 1}
  toFun x := ⟨WithLp.toLp 2 fun _ ↦ circCoord c x, fun _ ↦ (circCoord_mem c x).1⟩
  invFun v := ((v.val 0 + off c : ℝ) : Circ)
  map_source' _ hx := ⟨circCoord_pos hx, (circCoord_mem c _).2⟩
  map_target' _ hv := coe_ne_off hv
  left_inv' x _ := coe_circCoord c x
  right_inv' v hv := by
    apply Subtype.ext
    ext i
    rw [Subsingleton.elim i 0]
    exact circCoord_coe c (Ioo_subset_Ico_self hv)
  open_source := isOpen_compl_singleton
  open_target := (isOpen_lt continuous_const continuous_coord).inter
    (isOpen_lt continuous_coord continuous_const)
  continuousOn_toFun := by
    refine continuousOn_of_forall_continuousAt fun x hx ↦ ?_
    refine (Topology.IsInducing.subtypeVal.continuousAt_iff).2 ?_
    exact (PiLp.continuous_toLp 2 _).continuousAt.comp
      (continuousAt_pi.2 fun _ ↦ continuousAt_circCoord hx)
  continuousOn_invFun :=
    ((AddCircle.continuous_mk' 1).comp (continuous_coord.add continuous_const)).continuousOn

@[simp] theorem circleChart_apply (c : Bool) (x : Circ) (i : Fin 1) :
    (circleChart c x).val i = circCoord c x := rfl

@[simp] theorem circleChart_symm_apply (c : Bool) (v : EuclideanQuadrant 1) :
    (circleChart c).symm v = ((v.val 0 + off c : ℝ) : Circ) := rfl

/-- Off the cut point, the transition `t ↦ (t + c) - c'` of circle coordinates is locally a
translation. -/
theorem circCoord_locally_translate (c c' : Bool) {t₀ : ℝ}
    (h : ((t₀ + off c : ℝ) : Circ) ≠ (off c' : Circ)) :
    ∃ δ : ℝ, ∀ᶠ t in 𝓝 t₀, circCoord c' ((t + off c : ℝ) : Circ) = t + δ := by
  set g : ℝ → ℝ := fun t ↦ circCoord c' ((t + off c : ℝ) : Circ) - t
  have hc : Continuous fun t : ℝ ↦ ((t + off c : ℝ) : Circ) :=
    continuous_quotient_mk'.comp (continuous_add_const _)
  have hg : ContinuousAt g t₀ := ContinuousAt.sub
    (ContinuousAt.comp (g := circCoord c') (continuousAt_circCoord h) hc.continuousAt)
    continuousAt_id
  have hint : ∀ t, ∃ n : ℤ, g t = n + (off c - off c') := by
    intro t
    have h1 := coe_circCoord c' ((t + off c : ℝ) : Circ)
    have h2 : (((circCoord c' ((t + off c : ℝ) : Circ) + off c') - (t + off c) : ℝ) : Circ) =
        0 := by
      rw [AddCircle.coe_sub, h1, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).1 h2
    refine ⟨n, ?_⟩
    rw [Int.smul_one_eq_cast] at hn
    simp only [g]
    linarith
  refine ⟨g t₀, ?_⟩
  have hev : ∀ᶠ t in 𝓝 t₀, |g t - g t₀| < 1 / 2 := by
    have := hg.tendsto.eventually (Metric.ball_mem_nhds (g t₀) (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [this] with t ht
    rwa [Real.dist_eq] at ht
  filter_upwards [hev] with t ht
  obtain ⟨n, hn⟩ := hint t
  obtain ⟨n₀, hn₀⟩ := hint t₀
  have hnn : n = n₀ := by
    rw [hn, hn₀, add_sub_add_right_eq_sub, ← Int.cast_sub] at ht
    have : |((n - n₀ : ℤ) : ℝ)| < 1 := by linarith
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at this
    omega
  have : g t = g t₀ := by rw [hn, hn₀, hnn]
  simp only [g] at this
  linarith

/-- The closed cube `[0, 1]ⁿ`. -/
abbrev Cube (n : ℕ) : Type := Fin n → Icc (0 : ℝ) 1

/-- The chart of `[0, 1]ⁿ` at the corner `b`: coordinate `i` is `x_i` or `1 - x_i`. -/
def cubeChart (n : ℕ) (b : Fin n → Bool) :
    OpenPartialHomeomorph (Cube n) (EuclideanQuadrant n) where
  source := {x | ∀ i, flipCoord (b i) (x i) < 1}
  target := {v | ∀ i, v.val i < 1}
  toFun x := ⟨WithLp.toLp 2 fun i ↦ flipCoord (b i) (x i), fun i ↦ (flipCoord_mem (b i) (x i).2).1⟩
  invFun v i := projIcc 0 1 zero_le_one (flipCoord (b i) (v.val i))
  map_source' _ hx := hx
  map_target' v hv i := by
    have hm : flipCoord (b i) (v.val i) ∈ Icc (0 : ℝ) 1 :=
      flipCoord_mem (b i) ⟨v.2 i, (hv i).le⟩
    show flipCoord (b i) (projIcc 0 1 zero_le_one (flipCoord (b i) (v.val i)) : ℝ) < 1
    rw [projIcc_of_mem _ hm, flipCoord_flipCoord]
    exact hv i
  left_inv' x _ := funext fun i ↦ by
    show projIcc 0 1 zero_le_one (flipCoord (b i) (flipCoord (b i) (x i))) = x i
    rw [flipCoord_flipCoord, projIcc_val]
  right_inv' v hv := by
    refine EuclideanQuadrant.ext _ _ ?_
    ext i
    have hm : flipCoord (b i) (v.val i) ∈ Icc (0 : ℝ) 1 :=
      flipCoord_mem (b i) ⟨v.2 i, (hv i).le⟩
    show flipCoord (b i) (projIcc 0 1 zero_le_one (flipCoord (b i) (v.val i)) : ℝ) = v.val i
    rw [projIcc_of_mem _ hm, flipCoord_flipCoord]
  open_source := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt
      ((continuous_flipCoord _).comp (continuous_subtype_val.comp (continuous_apply i)))
      continuous_const
  open_target := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp continuous_subtype_val) continuous_const
  continuousOn_toFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      (continuous_flipCoord _).comp (continuous_subtype_val.comp (continuous_apply i)))
  continuousOn_invFun := by
    refine Continuous.continuousOn (continuous_pi fun i ↦ continuous_projIcc.comp ?_)
    exact (continuous_flipCoord _).comp
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp continuous_subtype_val)

/-- The corner of `[0, 1]ⁿ` nearest to `x`, coordinatewise: `true` where `x_i = 1`. -/
def cubeCorner {n : ℕ} (x : Cube n) : Fin n → Bool := fun i ↦ decide (1 ≤ (x i : ℝ))

theorem mem_cubeChart_source {n : ℕ} (x : Cube n) : x ∈ (cubeChart n (cubeCorner x)).source := by
  intro i
  show flipCoord (decide (1 ≤ (x i : ℝ))) (x i) < 1
  by_cases h : 1 ≤ (x i : ℝ)
  · simp only [h, decide_true, flipCoord, if_true]
    linarith [(x i).2.1]
  · simp only [h, decide_false, flipCoord, Bool.false_eq_true, if_false]
    linarith

/-- `ℝ¹₊ × ℝⁿ₊ ≅ ℝⁿ⁺¹₊`. -/
def quadCons (n : ℕ) : EuclideanQuadrant 1 × EuclideanQuadrant n ≃ₜ EuclideanQuadrant (n + 1) where
  toFun p := ⟨WithLp.toLp 2 (Fin.cons (p.1.val 0) fun i : Fin n ↦ p.2.val i), fun i ↦
    Fin.cases (by simpa using p.1.2 0) (fun j ↦ by simpa using p.2.2 j) i⟩
  invFun w := (⟨WithLp.toLp 2 fun _ ↦ w.val 0, fun _ ↦ w.2 0⟩,
    ⟨WithLp.toLp 2 fun i : Fin n ↦ w.val i.succ, fun i ↦ w.2 i.succ⟩)
  left_inv p := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · ext i
      rw [Subsingleton.elim i 0]
      simp
    · ext i
      simp
  right_inv w := by
    apply Subtype.ext
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp ?_) _
    exact Continuous.finCons (continuous_coord.comp continuous_fst)
      (continuous_pi fun i ↦ (PiLp.continuous_apply 2 _ i).comp
        (continuous_subtype_val.comp continuous_snd))
  continuous_invFun := by
    have h : ∀ i : Fin (n + 1), Continuous fun w : EuclideanQuadrant (n + 1) ↦ w.val i :=
      fun i ↦ (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    exact (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun _ ↦ h 0)) _).prodMk (Continuous.subtype_mk
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i : Fin n ↦ h i.succ)) _)

/-- `S¹ × [0, 1]ⁿ`. -/
def X (n : ℕ) : Type := Circ × Cube n

instance (n : ℕ) : TopologicalSpace (X n) := inferInstanceAs (TopologicalSpace (Circ × Cube n))

instance (n : ℕ) : CompactSpace (X n) := inferInstanceAs (CompactSpace (Circ × Cube n))

instance (n : ℕ) : T2Space (X n) := inferInstanceAs (T2Space (Circ × Cube n))

/-- The point `(x, y)` of `S¹ × [0, 1]ⁿ`. -/
def X.mk {n : ℕ} (x : Circ) (y : Cube n) : X n := (x, y)

/-- The circle coordinate. -/
def X.circ {n : ℕ} (p : X n) : Circ := Prod.fst (α := Circ) (β := Cube n) p

/-- The cube coordinates. -/
def X.cube {n : ℕ} (p : X n) : Cube n := Prod.snd (α := Circ) (β := Cube n) p

@[simp] theorem X.circ_mk {n : ℕ} (x : Circ) (y : Cube n) : (X.mk x y).circ = x := rfl

@[simp] theorem X.cube_mk {n : ℕ} (x : Circ) (y : Cube n) : (X.mk x y).cube = y := rfl

theorem X.ext {n : ℕ} {p q : X n} (h₁ : p.circ = q.circ) (h₂ : p.cube = q.cube) : p = q :=
  Prod.ext h₁ h₂

theorem X.continuous_circ {n : ℕ} : Continuous (X.circ (n := n)) := continuous_fst

theorem X.continuous_cube {n : ℕ} : Continuous (X.cube (n := n)) := continuous_snd

theorem X.continuous_mk {n : ℕ} {Y : Type*} [TopologicalSpace Y] {f : Y → Circ} {g : Y → Cube n}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun y ↦ X.mk (f y) (g y) :=
  hf.prodMk hg

/-- The chart of `S¹ × [0, 1]ⁿ` cut at `c` and at the corner `b`. -/
def xChart (n : ℕ) (c : Bool) (b : Fin n → Bool) :
    OpenPartialHomeomorph (X n) (EuclideanQuadrant (n + 1)) :=
  ((circleChart c).prod (cubeChart n b)).transHomeomorph (quadCons n)

theorem xChart_apply_val {n : ℕ} (c : Bool) (b : Fin n → Bool) (p : X n) :
    (xChart n c b p).val =
      WithLp.toLp 2 (Fin.cons (circCoord c p.circ) fun i ↦ flipCoord (b i) (p.cube i)) := rfl

theorem xChart_symm_apply {n : ℕ} (c : Bool) (b : Fin n → Bool) (v : EuclideanQuadrant (n + 1)) :
    (xChart n c b).symm v = X.mk ((v.val 0 + off c : ℝ) : Circ)
      (fun i : Fin n ↦ projIcc 0 1 zero_le_one (flipCoord (b i) (v.val i.succ))) := rfl

theorem mem_xChart_source {n : ℕ} {c : Bool} {b : Fin n → Bool} {p : X n} :
    p ∈ (xChart n c b).source ↔ p.circ ≠ (off c : Circ) ∧ p.cube ∈ (cubeChart n b).source :=
  Iff.rfl

theorem mem_xChart_target {n : ℕ} {c : Bool} {b : Fin n → Bool} {v : EuclideanQuadrant (n + 1)} :
    v ∈ (xChart n c b).target ↔ (0 < v.val 0 ∧ v.val 0 < 1) ∧ ∀ i : Fin n, v.val i.succ < 1 :=
  Iff.rfl

/-- The circle chart used at `p`: cut at `1/2` if `p` is at `0`, else at `0`. -/
def xc {n : ℕ} (p : X n) : Bool := decide (p.circ = 0)

theorem ne_off_xc {n : ℕ} (p : X n) : p.circ ≠ (off (xc p) : Circ) := by
  by_cases h : p.circ = 0
  · have h' : xc p = true := decide_eq_true h
    rw [h', h]
    have := coe_ne_off (c := false) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    simp only [off, Bool.false_eq_true, if_false, add_zero, if_true] at this ⊢
    exact fun e ↦ this (by rw [← e]; simp)
  · have h' : xc p = false := decide_eq_false h
    rw [h']
    simpa [off] using h

instance (n : ℕ) : ChartedSpace (EuclideanQuadrant (n + 1)) (X n) where
  atlas := {e | ∃ c b, e = xChart n c b}
  chartAt p := xChart n (xc p) (cubeCorner p.cube)
  mem_chart_source p := ⟨ne_off_xc p, mem_cubeChart_source p.cube⟩
  chart_mem_atlas _ := ⟨_, _, rfl⟩

theorem chartAt_X {n : ℕ} (p : X n) :
    chartAt (EuclideanQuadrant (n + 1)) p = xChart n (xc p) (cubeCorner p.cube) := rfl

/-- The sign pattern of the transition from the corner `b` to the corner `b'`. -/
def xSign {n : ℕ} (b b' : Fin n → Bool) : Fin (n + 1) → ℝ :=
  Fin.cons 1 fun i ↦ (sgnU (b i) : ℝ) * sgnU (b' i)

/-- Transitions of the atlas are, near each point, `z ↦ D z + a` with `D` diagonal of signs. -/
theorem xTrans_local {n : ℕ} (c c' : Bool) (b b' : Fin n → Bool) {z₀ : 𝔼 (n + 1)}
    (h₁ : (𝓠 (n + 1)).symm z₀ ∈ (xChart n c b).target)
    (h₂ : (xChart n c b).symm ((𝓠 (n + 1)).symm z₀) ∈ (xChart n c' b').source) :
    ∃ a : 𝔼 (n + 1), ∀ᶠ z in 𝓝[range (𝓠 (n + 1))] z₀,
      (𝓠 (n + 1)) (xChart n c' b' ((xChart n c b).symm ((𝓠 (n + 1)).symm z))) =
        diagCLM (xSign b b') z + a := by
  set I := 𝓠 (n + 1)
  have hne : ((((I.symm z₀).val 0 + off c : ℝ)) : Circ) ≠ (off c' : Circ) := h₂.1
  obtain ⟨δ, hδ⟩ := circCoord_locally_translate c c' hne
  refine ⟨WithLp.toLp 2 (Fin.cons δ fun i ↦
    (sgnU (b' i) : ℝ) * (if b i then 1 else 0) + (if b' i then 1 else 0)), ?_⟩
  have hc : ContinuousAt (fun z : 𝔼 (n + 1) ↦ (I.symm z).val 0) z₀ :=
    ((PiLp.continuous_apply 2 _ 0).comp
      (continuous_subtype_val.comp I.continuous_symm)).continuousAt
  have hT : ∀ᶠ z in 𝓝 z₀, I.symm z ∈ (xChart n c b).target :=
    I.continuous_symm.continuousAt.preimage_mem_nhds ((xChart n c b).open_target.mem_nhds h₁)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hT,
    nhdsWithin_le_nhds (hc.tendsto.eventually hδ)] with z hz hzT hzδ
  have hzv : (I.symm z).val = z := I.right_inv hz
  have hzT' := mem_xChart_target.1 hzT
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · show circCoord c' ((((I.symm z).val 0 + off c : ℝ)) : Circ) = _
    rw [hzδ, hzv]
    simp [xSign]
  · show flipCoord (b' j)
      (projIcc 0 1 zero_le_one (flipCoord (b j) ((I.symm z).val j.succ)) : ℝ) = _
    have hm := flipCoord_mem (b j) ⟨(I.symm z).2 j.succ, (hzT'.2 j).le⟩
    have key : (I.symm z).val j.succ = z j.succ := by rw [hzv]
    rw [projIcc_of_mem _ hm]
    dsimp only
    rw [key, flipCoord_eq, flipCoord_eq]
    simp only [PiLp.add_apply, diagCLM_apply, xSign, Fin.cons_succ]
    ring

theorem xTrans_local' {n : ℕ} (c c' : Bool) (b b' : Fin n → Bool) {z₀ : 𝔼 (n + 1)}
    (h : z₀ ∈ (𝓠 (n + 1)).symm ⁻¹' ((xChart n c b).symm ≫ₕ xChart n c' b').source ∩
      range (𝓠 (n + 1))) :
    ∃ a : 𝔼 (n + 1), ∀ᶠ z in 𝓝[(𝓠 (n + 1)).symm ⁻¹' ((xChart n c b).symm ≫ₕ
        xChart n c' b').source ∩ range (𝓠 (n + 1))] z₀,
      ((𝓠 (n + 1)) ∘ ((xChart n c b).symm ≫ₕ xChart n c' b') ∘ (𝓠 (n + 1)).symm) z =
        diagCLM (xSign b b') z + a := by
  obtain ⟨a, ha⟩ := xTrans_local c c' b b' h.1.1 h.1.2
  exact ⟨a, nhdsWithin_mono _ inter_subset_right ha⟩

instance (n : ℕ) : IsManifold (𝓠 (n + 1)) ∞ (X n) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨c, b, rfl⟩ ⟨c', b', rfl⟩
  exact contDiffOn_of_locallyAffine (diagCLM (xSign b b')) fun z hz ↦ xTrans_local' c c' b b' hz

/-- The tangent coordinate changes of `S¹ × [0, 1]ⁿ` are diagonal sign matrices. -/
theorem tangentCoordChange_X {n : ℕ} {y p : X n}
    (hy : y ∈ (chartAt (EuclideanQuadrant (n + 1)) p).source) :
    tangentCoordChange (𝓠 (n + 1)) y p y =
      diagCLM (xSign (cubeCorner y.cube) (cubeCorner p.cube)) := by
  set I := 𝓠 (n + 1)
  have hw : extChartAt I y y ∈ range I :=
    extChartAt_target_subset_range y (mem_extChartAt_target y)
  have h₁ : I.symm (extChartAt I y y) ∈ (chartAt (EuclideanQuadrant (n + 1)) y).target := by
    rw [extChartAt_coe, Function.comp_apply, I.left_inv]
    exact (chartAt _ y).map_source (mem_chart_source _ y)
  have h₂ : (chartAt (EuclideanQuadrant (n + 1)) y).symm (I.symm (extChartAt I y y)) ∈
      (chartAt (EuclideanQuadrant (n + 1)) p).source := by
    rw [extChartAt_coe, Function.comp_apply, I.left_inv,
      (chartAt _ y).left_inv (mem_chart_source _ y)]
    exact hy
  obtain ⟨a, ha⟩ := xTrans_local _ _ _ _ h₁ h₂
  rw [tangentCoordChange_def]
  refine fderivWithin_of_locallyAffine _ a (I.uniqueDiffOn _ hw) hw ?_
  filter_upwards [ha] with z hz
  rw [← hz]
  rfl

/-- The basis `(±e_i)` of `ℝⁿ⁺¹` oriented as the chart at the corner `b`. -/
def xBasis {n : ℕ} (b : Fin n → Bool) : Module.Basis (Fin (n + 1)) ℝ (𝔼 (n + 1)) :=
  (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.unitsSMul (Fin.cons 1 fun i ↦ sgnU (b i))

theorem xSign_mul {n : ℕ} (b b' : Fin n → Bool) (i : Fin (n + 1)) :
    xSign b b' i * ((Fin.cons 1 fun i ↦ sgnU (b i) : Fin (n + 1) → ℝˣ) i : ℝ) =
      ((Fin.cons 1 fun i ↦ sgnU (b' i) : Fin (n + 1) → ℝˣ) i : ℝ) := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [xSign]
  · simp only [xSign, Fin.cons_succ]
    rw [mul_right_comm, sgnU_mul_self, one_mul]

theorem xBasis_map {n : ℕ} (b b' : Fin n → Bool) (e : 𝔼 (n + 1) ≃ₗ[ℝ] 𝔼 (n + 1))
    (he : ⇑e = diagCLM (xSign b b')) : (xBasis b).map e = xBasis b' := by
  refine Module.Basis.eq_of_apply_eq fun i ↦ ?_
  rw [Module.Basis.map_apply, he]
  ext j
  simp only [xBasis, Module.Basis.unitsSMul_apply, diagCLM_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply, PiLp.smul_apply, Units.smul_def, smul_eq_mul]
  by_cases hij : j = i
  · subst hij
    simp only [PiLp.single_apply, if_true, mul_one]
    exact xSign_mul b b' j
  · simp [hij]

/-- The orientation of `S¹ × [0, 1]ⁿ` read in the chart at each point (`ε = ±1` overall). -/
def xOrient {n : ℕ} (ε : Bool) (p : X n) : Orientation ℝ (𝔼 (n + 1)) (Fin (n + 1)) :=
  if ε then -(xBasis (cubeCorner p.cube)).orientation else (xBasis (cubeCorner p.cube)).orientation

theorem xOrient_coordChange {n : ℕ} (ε : Bool) (p : X n) : ∀ᶠ y in 𝓝 p,
    ∀ e : 𝔼 (n + 1) ≃ₗ[ℝ] 𝔼 (n + 1), ⇑e = tangentCoordChange (𝓠 (n + 1)) y p y →
      Orientation.map (Fin (n + 1)) e (xOrient ε y) = xOrient ε p := by
  filter_upwards [(chartAt (EuclideanQuadrant (n + 1)) p).open_source.mem_nhds
    (mem_chart_source _ p)] with y hy e he
  have hb := xBasis_map _ _ e (by rw [he, tangentCoordChange_X hy])
  cases ε
  · simp only [xOrient, Bool.false_eq_true, if_false]
    rw [← Module.Basis.orientation_map, hb]
  · simp only [xOrient, if_true]
    rw [Orientation.map_neg, ← Module.Basis.orientation_map, hb]

/-- A point of a quadrant manifold is on the boundary iff a coordinate of its chart vanishes. -/
theorem mem_boundary_iff {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanQuadrant n) M] (x : M) :
    x ∈ (𝓠 n).boundary M ↔ ∃ i, (chartAt (EuclideanQuadrant n) x x).val i = 0 := by
  rw [← ModelWithCorners.compl_interior, mem_compl_iff]
  show ¬ ((chartAt (EuclideanQuadrant n) x x).val ∈ interior (range (𝓠 n))) ↔ _
  rw [show range (𝓠 n) = {y : 𝔼 n | ∀ i, 0 ≤ y i} from range_euclideanQuadrant n,
    interior_euclideanQuadrant]
  simp only [mem_ofPred_eq, not_forall, not_lt]
  exact exists_congr fun i ↦
    ⟨fun h ↦ le_antisymm h ((chartAt (EuclideanQuadrant n) x x).2 i), le_of_eq⟩

theorem flipCoord_corner_eq_zero (y : Icc (0 : ℝ) 1) :
    flipCoord (decide (1 ≤ (y : ℝ))) y = 0 ↔ (y : ℝ) = 0 ∨ (y : ℝ) = 1 := by
  have hy := y.2
  by_cases h : 1 ≤ (y : ℝ)
  · simp only [h, decide_true, flipCoord, if_true]
    constructor
    · intro _; right; linarith [hy.2]
    · intro _; linarith [hy.2]
  · simp only [h, decide_false, flipCoord, Bool.false_eq_true, if_false]
    constructor
    · exact Or.inl
    · rintro (h' | h') <;> [exact h'; exact absurd h'.ge h]

/-- The boundary of `S¹ × [0, 1]ⁿ` is `S¹ × ∂[0, 1]ⁿ`. -/
theorem boundary_X (n : ℕ) :
    (𝓠 (n + 1)).boundary (X n) = {p | ∃ i, (p.cube i : ℝ) = 0 ∨ (p.cube i : ℝ) = 1} := by
  ext p
  rw [mem_boundary_iff, chartAt_X, xChart_apply_val, Fin.exists_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, mem_ofPred_eq]
  rw [or_iff_right (circCoord_pos (ne_off_xc p)).ne']
  exact exists_congr fun i ↦ flipCoord_corner_eq_zero (p.cube i)

/-- The fundamental chain generator of the cylinder `S¹ × [0, 1]`: the identity of the compact
oriented `2`-manifold with boundary `S¹ × [0, 1]` (quadrant atlas), with its standard
orientation. Catalogue: ht-def-singular-chain-smooth-variant. -/
def cylinderChain : _root_.Manifold.OrientedCornerMap (𝓠 (1 + 1)) (X 1) (1 + 1) where
  carrier := X 1
  orientation := xOrient false
  orientation_coordChange := xOrient_coordChange false
  toFun := id
  contMDiff_toFun := contMDiff_id

/-- The cylinder chain has nonempty boundary: it is not a closed cycle of points. -/
theorem cylinderChain_boundary_nonempty :
    ((𝓠 (1 + 1)).boundary cylinderChain.carrier).Nonempty := by
  refine ⟨X.mk 0 fun _ ↦ ⟨0, left_mem_Icc.2 zero_le_one⟩, ?_⟩
  show _ ∈ (𝓠 (1 + 1)).boundary (X 1)
  rw [boundary_X]
  exact ⟨0, Or.inl rfl⟩

/-- The segment `[0, 1]`, a compact manifold with boundary on the quadrant atlas. -/
def Seg : Type := Cube 1

instance : TopologicalSpace Seg := inferInstanceAs (TopologicalSpace (Cube 1))

instance : CompactSpace Seg := inferInstanceAs (CompactSpace (Cube 1))

instance : T2Space Seg := inferInstanceAs (T2Space (Cube 1))

/-- The coordinate of a point of `[0, 1]`. -/
def Seg.t (y : Seg) : ℝ := ((show Cube 1 from y) 0 : ℝ)

theorem Seg.t_mem (y : Seg) : y.t ∈ Icc (0 : ℝ) 1 := ((show Cube 1 from y) 0).2

theorem Seg.ext {y y' : Seg} (h : y.t = y'.t) : y = y' :=
  funext fun i ↦ by rw [Subsingleton.elim i 0]; exact Subtype.ext h

/-- The point `t ∈ [0, 1]`. -/
def Seg.mk (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Seg := fun _ ↦ ⟨t, ht⟩

@[simp] theorem Seg.t_mk (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (Seg.mk t ht).t = t := rfl

/-- The corner of `[0, 1]` nearest to `y`. -/
def Seg.corner (y : Seg) : Fin 1 → Bool := cubeCorner (n := 1) y

instance : ChartedSpace (EuclideanQuadrant 1) Seg where
  atlas := {e | ∃ b, e = cubeChart 1 b}
  chartAt y := cubeChart 1 y.corner
  mem_chart_source y := mem_cubeChart_source (n := 1) y
  chart_mem_atlas _ := ⟨_, rfl⟩

theorem chartAt_Seg (y : Seg) : chartAt (EuclideanQuadrant 1) y = cubeChart 1 y.corner := rfl

/-- The sign pattern of the transition from the end `b` to the end `b'` of `[0, 1]`. -/
def segSign (b b' : Fin 1 → Bool) : Fin 1 → ℝ := fun i ↦ (sgnU (b i) : ℝ) * sgnU (b' i)

theorem segTrans_local (b b' : Fin 1 → Bool) {z₀ : 𝔼 1}
    (h₁ : (𝓠 1).symm z₀ ∈ (cubeChart 1 b).target) :
    ∃ a : 𝔼 1, ∀ᶠ z in 𝓝[range (𝓠 1)] z₀,
      (𝓠 1) (cubeChart 1 b' ((cubeChart 1 b).symm ((𝓠 1).symm z))) =
        diagCLM (segSign b b') z + a := by
  set I := 𝓠 1
  refine ⟨WithLp.toLp 2 fun i ↦
    (sgnU (b' i) : ℝ) * (if b i then 1 else 0) + (if b' i then 1 else 0), ?_⟩
  have hT : ∀ᶠ z in 𝓝 z₀, I.symm z ∈ (cubeChart 1 b).target :=
    I.continuous_symm.continuousAt.preimage_mem_nhds ((cubeChart 1 b).open_target.mem_nhds h₁)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hT] with z hz hzT
  have hzv : (I.symm z).val = z := I.right_inv hz
  ext i
  show flipCoord (b' i) (projIcc 0 1 zero_le_one (flipCoord (b i) ((I.symm z).val i)) : ℝ) = _
  have hm := flipCoord_mem (b i) ⟨(I.symm z).2 i, (hzT i).le⟩
  have key : (I.symm z).val i = z i := by rw [hzv]
  rw [projIcc_of_mem _ hm]
  dsimp only
  rw [key, flipCoord_eq, flipCoord_eq]
  simp only [PiLp.add_apply, diagCLM_apply, segSign]
  ring

instance : IsManifold (𝓠 1) ∞ Seg := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨b, rfl⟩ ⟨b', rfl⟩
  refine contDiffOn_of_locallyAffine (diagCLM (segSign b b')) fun z hz ↦ ?_
  obtain ⟨a, ha⟩ := segTrans_local b b' hz.1.1
  exact ⟨a, nhdsWithin_mono _ inter_subset_right ha⟩

/-- The point `0 ∈ S¹`. -/
def basePt : X 0 := X.mk 0 fun i ↦ i.elim0

/-- The inclusion of the point `0` into `S¹`. -/
def ptIncl : 𝔼 0 → X 0 := fun _ ↦ basePt

theorem X0_eq_basePt {x : X 0} (h : x.circ = 0) : x = basePt := X.ext h (funext fun i ↦ i.elim0)

/-- The blow-down `[0, 1] → S¹`, `t ↦ t mod 1`. -/
def blowDown (y : Seg) : X 0 := X.mk ((y.t : ℝ) : Circ) fun i ↦ i.elim0

theorem off_false : off false = 0 := by simp [off]

theorem continuous_blowDown : Continuous blowDown :=
  X.continuous_mk ((AddCircle.continuous_mk' 1).comp (continuous_subtype_val.comp
    (continuous_apply (A := fun _ : Fin 1 ↦ Icc (0 : ℝ) 1) 0))) continuous_const

/-- In charts, the blow-down is locally `z ↦ ±z + a`. -/
theorem blowDown_local (b : Fin 1 → Bool) (c : Bool) (b₀ : Fin 0 → Bool) {z₀ : 𝔼 1}
    (h₁ : (𝓠 1).symm z₀ ∈ (cubeChart 1 b).target)
    (h₂ : blowDown ((cubeChart 1 b).symm ((𝓠 1).symm z₀)) ∈ (xChart 0 c b₀).source) :
    ∃ a : 𝔼 1, ∀ᶠ z in 𝓝[range (𝓠 1)] z₀,
      (𝓠 (0 + 1)) (xChart 0 c b₀ (blowDown ((cubeChart 1 b).symm ((𝓠 1).symm z)))) =
        diagCLM (fun _ ↦ (sgnU (b 0) : ℝ)) z + a := by
  set I := 𝓠 1
  have hcoord : ∀ z : 𝔼 1, I.symm z ∈ (cubeChart 1 b).target →
      (((cubeChart 1 b).symm (I.symm z)) 0 : ℝ) = flipCoord (b 0) ((I.symm z).val 0) :=
    fun z hz ↦ congrArg Subtype.val
      (projIcc_of_mem zero_le_one (flipCoord_mem (b 0) ⟨(I.symm z).2 0, (hz 0).le⟩))
  have hne : ((flipCoord (b 0) ((I.symm z₀).val 0) + off false : ℝ) : Circ) ≠ (off c : Circ) := by
    have h := h₂.1
    rw [off_false, add_zero]
    rw [← hcoord z₀ h₁]
    exact h
  obtain ⟨δ, hδ⟩ := circCoord_locally_translate false c hne
  refine ⟨WithLp.toLp 2 fun _ ↦ (if b 0 then 1 else 0) + δ, ?_⟩
  have hc : ContinuousAt (fun z : 𝔼 1 ↦ flipCoord (b 0) ((I.symm z).val 0)) z₀ :=
    ((continuous_flipCoord _).comp ((PiLp.continuous_apply 2 _ 0).comp
      (continuous_subtype_val.comp I.continuous_symm))).continuousAt
  have hT : ∀ᶠ z in 𝓝 z₀, I.symm z ∈ (cubeChart 1 b).target :=
    I.continuous_symm.continuousAt.preimage_mem_nhds ((cubeChart 1 b).open_target.mem_nhds h₁)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hT,
    nhdsWithin_le_nhds (hc.tendsto.eventually hδ)] with z hz hzT hzδ
  have hzv : (I.symm z).val = z := I.right_inv hz
  rw [off_false, add_zero] at hzδ
  ext i
  obtain rfl : i = 0 := Fin.fin_one_eq_zero i
  show circCoord c ((((cubeChart 1 b).symm (I.symm z)) 0 : ℝ) : Circ) = _
  rw [hcoord z hzT, hzδ, hzv, flipCoord_eq]
  simp only [PiLp.add_apply, diagCLM_apply]
  ring

theorem blowDown_chart (y : Seg) : ∃ a : 𝔼 1,
    ∀ᶠ z in 𝓝[range (𝓠 1)] extChartAt (𝓠 1) y y,
      writtenInExtChartAt (𝓠 1) (𝓠 (0 + 1)) y blowDown z =
        diagCLM (fun _ ↦ (sgnU (y.corner 0) : ℝ)) z + a := by
  have h₁ : (𝓠 1).symm (extChartAt (𝓠 1) y y) ∈ (chartAt (EuclideanQuadrant 1) y).target := by
    rw [extChartAt_coe, Function.comp_apply, (𝓠 1).left_inv]
    exact (chartAt _ y).map_source (mem_chart_source _ y)
  have h₂ : blowDown ((chartAt (EuclideanQuadrant 1) y).symm
      ((𝓠 1).symm (extChartAt (𝓠 1) y y))) ∈
        (chartAt (EuclideanQuadrant (0 + 1)) (blowDown y)).source := by
    rw [extChartAt_coe, Function.comp_apply, (𝓠 1).left_inv,
      (chartAt _ y).left_inv (mem_chart_source _ y)]
    exact mem_chart_source _ _
  exact blowDown_local _ _ _ h₁ h₂

theorem contMDiff_blowDown : ContMDiff (𝓠 1) (𝓠 (0 + 1)) ∞ blowDown := by
  intro y
  rw [contMDiffAt_iff]
  refine ⟨continuous_blowDown.continuousAt, ?_⟩
  obtain ⟨a, ha⟩ := blowDown_chart y
  exact ((diagCLM _).contDiff.add contDiff_const).contDiffWithinAt.congr_of_eventuallyEq ha
    (ha.self_of_nhdsWithin
      (extChartAt_target_subset_range (I := 𝓠 1) y (mem_extChartAt_target (I := 𝓠 1) y)))

theorem hasMFDerivAt_blowDown (y : Seg) : HasMFDerivAt (𝓠 1) (𝓠 (0 + 1)) blowDown y
    (diagCLM (fun _ ↦ (sgnU (y.corner 0) : ℝ))) := by
  obtain ⟨a, ha⟩ := blowDown_chart y
  have hw := extChartAt_target_subset_range (I := 𝓠 1) y (mem_extChartAt_target (I := 𝓠 1) y)
  refine ⟨continuous_blowDown.continuousAt, ?_⟩
  have hA : HasFDerivWithinAt (fun z ↦ diagCLM (fun _ ↦ (sgnU (y.corner 0) : ℝ)) z + a)
      (diagCLM (fun _ ↦ (sgnU (y.corner 0) : ℝ))) (range (𝓠 1)) (extChartAt (𝓠 1) y y) :=
    ((diagCLM _).hasFDerivAt.add_const a).hasFDerivWithinAt
  exact hA.congr_of_eventuallyEq ha (ha.self_of_nhdsWithin hw)

theorem mfderiv_blowDown (y : Seg) (v : 𝔼 1) :
    (mfderiv (𝓠 1) (𝓠 (0 + 1)) blowDown y v : 𝔼 1) =
      diagCLM (fun _ ↦ (sgnU (y.corner 0) : ℝ)) v := by
  rw [(hasMFDerivAt_blowDown y).mfderiv]
  rfl

theorem circCoord_false_coe {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : circCoord false (t : Circ) = t := by
  have h := circCoord_coe false ht
  rwa [off_false, add_zero] at h

theorem blowDown_eq_basePt_iff (y : Seg) : blowDown y = basePt ↔ y.t = 0 ∨ y.t = 1 := by
  constructor
  · intro h
    have hc : ((y.t : ℝ) : Circ) = ((0 : ℝ) : Circ) := congrArg X.circ h
    rcases (y.t_mem.2).lt_or_eq with hlt | heq
    · left
      have h1 := circCoord_false_coe ⟨y.t_mem.1, hlt⟩
      rw [hc, circCoord_false_coe (left_mem_Ico.2 one_pos)] at h1
      exact h1.symm
    · exact Or.inr heq
  · intro h
    apply X0_eq_basePt
    show ((y.t : ℝ) : Circ) = 0
    rcases h with h | h
    · rw [h]; rfl
    · rw [h]; exact AddCircle.coe_period (p := (1 : ℝ))

theorem mem_range_ptIncl {x : X 0} : x ∈ range ptIncl ↔ x = basePt :=
  ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩

theorem corner_eq (y : Seg) (h : y.t = 0 ∨ y.t = 1) : y.corner 0 = decide (y.t = 1) := by
  show decide (1 ≤ y.t) = _
  rcases h with h | h <;> simp [h]

theorem t_eq_of_corner {y : Seg} (h : y.t = 0 ∨ y.t = 1) :
    y.t = if y.corner 0 then 1 else 0 := by
  rw [corner_eq y h]
  rcases h with h | h <;> simp [h]

theorem extChartAt_self_eq_zero {y : Seg} (h : y.t = 0 ∨ y.t = 1) : extChartAt (𝓠 1) y y = 0 := by
  ext i
  obtain rfl : i = 0 := Fin.fin_one_eq_zero i
  exact (flipCoord_corner_eq_zero ((show Cube 1 from y) 0)).2 h

/-- The tangent image `dι (T_p pt) ⊆ T_{ι p} S¹` of the point. -/
abbrev nrmSub (p : 𝔼 0) : Submodule ℝ (TangentSpace (𝓠 (0 + 1)) (ptIncl p)) :=
  LinearMap.range (mfderiv 𝓘(ℝ, 𝔼 0) (𝓠 (0 + 1)) ptIncl p :
    TangentSpace 𝓘(ℝ, 𝔼 0) p →ₗ[ℝ] TangentSpace (𝓠 (0 + 1)) (ptIncl p))

/-- The normal space `T_{ι p} S¹ / dι (T_p pt)` of the point. -/
abbrev Nrm (p : 𝔼 0) : Type := TangentSpace (𝓠 (0 + 1)) (ptIncl p) ⧸ nrmSub p

/-- The quotient map `ℝ¹ → T_{ι p} S¹ / dι (T_p pt)`. -/
def qL (p : 𝔼 0) : 𝔼 1 →ₗ[ℝ] Nrm p := (nrmSub p).mkQ

theorem nrmSub_eq_bot (p : 𝔼 0) : nrmSub p = ⊥ := by
  refine LinearMap.range_eq_bot.2 (LinearMap.ext fun w ↦ ?_)
  have hw : w = 0 := PiLp.ext fun j ↦ j.elim0
  rw [hw, map_zero, map_zero]

/-- The unit vector `e₁ ∈ ℝ¹`. -/
def e₁ : 𝔼 1 := EuclideanSpace.single 0 1

theorem eq_smul_e₁ (u : 𝔼 1) : u = u 0 • e₁ := by
  ext i
  obtain rfl : i = 0 := Fin.fin_one_eq_zero i
  simp [e₁]

theorem diag_smul (s : Fin 1 → ℝ) (v : 𝔼 1) : diagCLM s v = v 0 • diagCLM s e₁ := by
  conv_lhs => rw [eq_smul_e₁ v]
  rw [map_smul]

theorem mk_ne_zero (p : 𝔼 0) {u : 𝔼 1} (hu : u ≠ 0) : qL p u ≠ 0 := by
  intro h
  have h' : u ∈ nrmSub p := (Submodule.Quotient.mk_eq_zero _).1 h
  rw [nrmSub_eq_bot] at h'
  exact hu ((Submodule.mem_bot ℝ).1 h')

theorem diag_e₁_ne_zero (s : Bool) : diagCLM (fun _ ↦ (sgnU s : ℝ)) e₁ ≠ 0 := by
  intro h
  have := congrArg (fun u : 𝔼 1 ↦ u 0) h
  cases s <;> simp [e₁, sgnU] at this

/-- The ray of `±e₁` in the normal space: `+` at the end `0`, `-` at the end `1`. -/
def sgnRay (p : 𝔼 0) (s : Bool) : Module.Ray ℝ (Nrm p) :=
  rayOfNeZero ℝ (qL p (diagCLM (fun _ ↦ (sgnU s : ℝ)) e₁)) (mk_ne_zero p (diag_e₁_ne_zero s))

theorem diagCLM_sgnU_e₁ (s : Bool) :
    diagCLM (fun _ ↦ (sgnU s : ℝ)) e₁ = if s then -e₁ else e₁ := by
  ext i
  obtain rfl : i = 0 := Fin.fin_one_eq_zero i
  cases s <;> simp [e₁, sgnU]

theorem sgnRay_true (p : 𝔼 0) : sgnRay p true = -sgnRay p false := by
  rw [sgnRay, sgnRay, neg_rayOfNeZero]
  congr 1
  rw [diagCLM_sgnU_e₁, diagCLM_sgnU_e₁, if_pos rfl, if_neg Bool.false_ne_true, map_neg]

theorem sgnRay_injective (p : 𝔼 0) : Function.Injective (sgnRay p) := by
  intro s s' h
  cases s <;> cases s'
  · rfl
  · exact absurd (h.trans (sgnRay_true p)) (Module.Ray.ne_neg_self _)
  · exact absurd ((sgnRay_true p).symm.trans h) (Module.Ray.ne_neg_self _).symm
  · rfl

theorem sameRay_someVector {M : Type*} [AddCommGroup M] [Module ℝ M] (x : M) (hx : x ≠ 0) :
    SameRay ℝ x (rayOfNeZero ℝ x hx).someVector :=
  (ray_eq_iff hx (Module.Ray.someVector_ne_zero _)).1 (Module.Ray.someVector_ray _).symm

theorem sgnRay_surjective (p : 𝔼 0) : Function.Surjective (sgnRay p) := by
  intro r
  set x : Nrm p := qL p e₁
  have hx : x = qL p (diagCLM (fun _ ↦ (sgnU false : ℝ)) e₁) := by
    rw [diagCLM_sgnU_e₁]; rfl
  obtain ⟨u, hu⟩ : ∃ u : 𝔼 1, qL p u = r.someVector :=
    Submodule.mkQ_surjective _ r.someVector
  have hsv : r.someVector = u 0 • x := by
    rw [← hu]
    conv_lhs => rw [eq_smul_e₁ u]
    rw [map_smul]
  have hu0 : u 0 ≠ 0 := by
    intro h
    exact r.someVector_ne_zero (by rw [hsv, h, zero_smul])
  have hr : r = rayOfNeZero ℝ _ r.someVector_ne_zero := (Module.Ray.someVector_ray r).symm
  rcases hu0.lt_or_gt with hneg | hpos
  · refine ⟨true, ?_⟩
    rw [sgnRay_true, hr, sgnRay, neg_rayOfNeZero]
    refine (ray_eq_iff _ _).2 ?_
    rw [hsv, ← hx, show u 0 • x = (-u 0) • -x by rw [smul_neg, neg_smul, neg_neg]]
    exact (SameRay.sameRay_pos_smul_left _ (neg_pos.2 hneg)).symm
  · refine ⟨false, ?_⟩
    rw [hr, sgnRay]
    refine (ray_eq_iff _ _).2 ?_
    rw [hsv, ← hx]
    exact (SameRay.sameRay_pos_smul_left _ hpos).symm

theorem inward_iff {y : Seg} (h : y.t = 0 ∨ y.t = 1) (v : 𝔼 1) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt (𝓠 1) y y + t • v ∈ range (𝓠 1)) ↔ 0 ≤ v 0 := by
  rw [extChartAt_self_eq_zero h]
  have hr : ∀ t : ℝ, (0 : 𝔼 1) + t • v ∈ range (𝓠 1) ↔ 0 ≤ t * v 0 := by
    intro t
    rw [show range (𝓠 1) = {y : 𝔼 1 | ∀ i, 0 ≤ y i} from range_euclideanQuadrant 1]
    simp [Fin.forall_fin_one]
  constructor
  · intro hev
    obtain ⟨t, ht, htpos⟩ := (hev.and self_mem_nhdsWithin).exists
    exact (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < t from htpos)).1 ((hr t).1 ht)
  · intro hv
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hr t).2 (mul_nonneg (le_of_lt ht) hv)

/-- The fibre `π⁻¹(0) = {0, 1}`. -/
abbrev Fib : Type := blowDown ⁻¹' range ptIncl

theorem Fib.t (b : Fib) : b.1.t = 0 ∨ b.1.t = 1 :=
  (blowDown_eq_basePt_iff _).1 (mem_range_ptIncl.1 b.2)

/-- The end `b ∈ {0, 1}` goes to the normal ray `±e₁`. -/
def toSigma (b : Fib) : Σ p : 𝔼 0, Module.Ray ℝ (Nrm p) := ⟨0, sgnRay 0 (b.1.corner 0)⟩

theorem toSigma_bijective : Function.Bijective toSigma := by
  constructor
  · intro b b' h
    have hc : b.1.corner 0 = b'.1.corner 0 := sgnRay_injective 0 (eq_of_heq (Sigma.mk.inj h).2)
    refine Subtype.ext (Seg.ext ?_)
    rw [t_eq_of_corner b.t, t_eq_of_corner b'.t, hc]
  · rintro ⟨p, r⟩
    obtain rfl : p = 0 := PiLp.ext fun j ↦ j.elim0
    obtain ⟨s, rfl⟩ := sgnRay_surjective 0 r
    have hm : (if s then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by
      cases s <;> simp
    have ht : (Seg.mk _ hm).t = 0 ∨ (Seg.mk _ hm).t = 1 := by
      cases s <;> simp
    refine ⟨⟨Seg.mk _ hm, mem_range_ptIncl.2 ((blowDown_eq_basePt_iff _).2 ht)⟩, ?_⟩
    show (⟨0, sgnRay 0 ((Seg.mk _ hm).corner 0)⟩ : Σ p : 𝔼 0, Module.Ray ℝ (Nrm p)) =
      ⟨0, sgnRay 0 s⟩
    rw [corner_eq _ ht]
    cases s <;> simp

/-- `π⁻¹(0) ≅ {±e₁}`, the normal sphere `S⁰` of the point. -/
def sphereEquiv : Fib ≃ Σ p : 𝔼 0, Module.Ray ℝ (Nrm p) := Equiv.ofBijective _ toSigma_bijective

theorem isLocalDiffeomorphAt_blowDown (y : Seg) (hy : blowDown y ≠ basePt) :
    IsLocalDiffeomorphAt (𝓠 1) (𝓠 (0 + 1)) ∞ blowDown y := by
  have ht : 0 < y.t ∧ y.t < 1 := by
    rw [Ne, blowDown_eq_basePt_iff, not_or] at hy
    exact ⟨lt_of_le_of_ne y.t_mem.1 (Ne.symm hy.1), lt_of_le_of_ne y.t_mem.2 hy.2⟩
  let c₀ : OpenPartialHomeomorph Seg (EuclideanQuadrant (0 + 1)) := cubeChart 1 fun _ ↦ false
  let x₀ := xChart 0 false fun i ↦ i.elim0
  have hc₀ : c₀ ∈ IsManifold.maximalAtlas (𝓠 1) ∞ Seg :=
    IsManifold.subset_maximalAtlas ⟨_, rfl⟩
  have hx₀ : x₀ ∈ IsManifold.maximalAtlas (𝓠 (0 + 1)) ∞ (X 0) :=
    IsManifold.subset_maximalAtlas ⟨_, _, rfl⟩
  let e := c₀.trans x₀.symm
  let Φ : PartialDiffeomorph (𝓠 1) (𝓠 (0 + 1)) Seg (X 0) ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := (contMDiffOn_symm_of_mem_maximalAtlas hx₀).comp
        ((contMDiffOn_of_mem_maximalAtlas hc₀).mono fun _ h ↦ h.1) fun _ h ↦ h.2
      contMDiffOn_invFun := (contMDiffOn_symm_of_mem_maximalAtlas hc₀).comp
        ((contMDiffOn_of_mem_maximalAtlas hx₀).mono fun _ h ↦ h.1) fun _ h ↦ h.2 }
  refine ⟨Φ, ⟨fun i ↦ ?_, ⟨?_, ?_⟩, fun i ↦ i.elim0⟩, fun z _ ↦ ?_⟩
  · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact ht.2
  · exact ht.1
  · exact ht.2
  apply X.ext
  · show ((z.t : ℝ) : Circ) = ((flipCoord false z.t + off false : ℝ) : Circ)
    rw [off_false, add_zero]
    rfl
  · funext i
    exact i.elim0

/- `blowDown` is not a `Manifold.RealBlowUp` of `X 0` along `ptIncl` for the models used here:
`RealBlowUp` asks that `ptIncl` be a smooth embedding, and Mathlib's immersions of a point take it
to the origin of some chart. The origin of the quadrant is a boundary point, but the base point of
the circle is an interior point. A witness needs the circle modelled without boundary. -/

end HT.Witnesses.Geometry.Manifold.Chain.Intersection
