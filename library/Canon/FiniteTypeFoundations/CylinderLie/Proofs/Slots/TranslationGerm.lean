/-
A germ which translates near rising strands of a tangle with unlinked strands is untwisted.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.FillingStep
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.StrandWindings
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.TwistRank
import Canon.Lemmas.Knot.CircleFields

/-!
# Translation germs

Let the strands of a tangle congruent to the straight one rise with the parameter.  The congruence
gives some untwisted germ, so no strand turns about another.  A germ which moves the points near
each line horizontally as the strand does then keeps every turn of a loop near the lines, so it
is untwisted.

## Main results

* `FiniteTypeFoundations.Slots.exists_log_strandGap`: no strand turns about another.
* `FiniteTypeFoundations.Slots.IsUntwisted.of_translation`: translation germs are untwisted.
-/

open Set Filter Topology Metric AlgebraicTopology SingularHomology
open Canon (SlabTangle)
open Canon.SlabTangle (straight)
open Knot.CircleField (re_exp im_exp)

noncomputable section

namespace FiniteTypeFoundations.Slots

variable {m : ℕ}

/-- The horizontal place of a strand at a parameter. -/
def strandCentre (γ : SlabTangle m 0) (i : Fin m) (t : ℝ) : ℂ :=
  (γ.toFun i t 0 : ℂ) + (γ.toFun i t 1 : ℂ) * Complex.I

theorem continuous_strandCentre (γ : SlabTangle m 0) (i : Fin m) :
    Continuous (strandCentre γ i) := by
  have := (γ.smooth i).continuous
  unfold strandCentre
  fun_prop

theorem strandCentre_straight (i : Fin m) (t : ℝ) :
    strandCentre (straight m 0) i t = ((i : ℝ) + 1 : ℝ) := by
  simp [strandCentre]

theorem strandCentre_of_notMem (γ : SlabTangle m 0) (i : Fin m) {t : ℝ}
    (ht : t ∉ Ioo (0 : ℝ) 1) : strandCentre γ i t = ((i : ℝ) + 1 : ℝ) := by
  simp [strandCentre, γ.toFun_of_notMem_Ioo i ht]

/-- The points of a rising strand are those without offset from it. -/
theorem mem_range_iff_strandOffset {γ : SlabTangle m 0} (hg : ∀ i t, γ.toFun i t 2 = t)
    (i : Fin m) (x : Space) :
    x ∈ range (γ.toFun i) ↔ strandOffset (strandCentre γ i) x = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    simp [strandOffset, strandCentre, hg]
  · intro h
    refine ⟨x 2, ?_⟩
    rw [strandOffset, strandCentre, sub_eq_zero] at h
    have h0 := congrArg Complex.re h
    have h1 := congrArg Complex.im h
    simp at h0 h1
    ext k
    fin_cases k
    exacts [h0.symm, h1.symm, hg i _]

/-- Rising strands are apart at every height. -/
theorem strandCentre_ne {γ : SlabTangle m 0} (hg : ∀ i t, γ.toFun i t 2 = t) {i j : Fin m}
    (hij : i ≠ j) (t : ℝ) : strandCentre γ i t ≠ strandCentre γ j t := fun h => by
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  simp [strandCentre] at h0 h1
  refine hij (γ.eq_of_toFun_eq (s := t) (t := t) ?_).1
  ext k
  fin_cases k
  exacts [h0, h1, (hg i t).trans (hg j t).symm]

/-- The direction of a product is the product of the directions. -/
theorem exp_arg_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Circle.exp (a * b).arg = Circle.exp a.arg * Circle.exp b.arg := by
  have key : ∀ z : ℂ, z ≠ 0 → (Circle.exp z.arg : ℂ) = z / (‖z‖ : ℂ) := fun z hz => by
    rw [Circle.coe_exp, eq_div_iff (by simpa using hz), mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I z
  refine Circle.ext ?_
  rw [Circle.coe_mul, key a ha, key b hb, key _ (mul_ne_zero ha hb), norm_mul]
  push_cast
  ring

/-- The direction of an exponential is the exponential of the imaginary part. -/
theorem exp_arg_exp (z : ℂ) : Circle.exp (Complex.exp z).arg = Circle.exp z.im := by
  refine Circle.ext ?_
  rw [Circle.coe_exp, Circle.coe_exp]
  refine mul_left_cancel₀ (b := _) (a := ((‖Complex.exp z‖ : ℝ) : ℂ))
    (by simp [Complex.exp_ne_zero]) ?_
  rw [Complex.norm_mul_exp_arg_mul_I, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add]
  simp

/-- A direction is the exponential of the argument. -/
theorem unitDirection_apply {X : Type*} [TopologicalSpace X] (f : C(X, ℂ)) (hne : ∀ x, f x ≠ 0)
    (x : X) : Circle.unitDirection f hne x = Circle.exp (f x).arg := by
  refine Circle.ext ?_
  rw [Circle.coe_exp, Circle.coe_unitDirection,
    div_eq_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne x))), mul_comm]
  exact (Complex.norm_mul_exp_arg_mul_I _).symm

theorem turnMap_apply {c : ℝ → ℂ} (hc : Continuous c) {S : Set Space}
    (hS : ∀ x ∈ S, strandOffset c x ≠ 0) (x : S) :
    turnMap hc hS x = Circle.exp (strandOffset c x).arg :=
  unitDirection_apply _ _ x

/-- On a connected set a continuous logarithm is fixed by one value. -/
theorem exp_eqOn {A : Type*} [TopologicalSpace A] {s : Set A} (hs : IsPreconnected s)
    {F G : A → ℂ} (hF : ContinuousOn F s) (hG : ContinuousOn G s)
    (h : ∀ a ∈ s, Complex.exp (F a) = Complex.exp (G a)) {a₀ : A} (ha : a₀ ∈ s)
    (h₀ : F a₀ = G a₀) : EqOn F G s := fun a hm => by
  have : PreconnectedSpace s := Subtype.preconnectedSpace hs
  exact congrFun (Complex.isCoveringMap_exp.eq_of_comp_eq hF.domRestrict hG.domRestrict
    (funext fun x => Subtype.ext (h x.1 x.2)) ⟨a₀, ha⟩ h₀) ⟨a, hm⟩

/-- On a connected set a continuous angle is fixed by one value. -/
theorem circleExp_eqOn {A : Type*} [TopologicalSpace A] {s : Set A} (hs : IsPreconnected s)
    {F G : A → ℝ} (hF : ContinuousOn F s) (hG : ContinuousOn G s)
    (h : ∀ a ∈ s, Circle.exp (F a) = Circle.exp (G a)) {a₀ : A} (ha : a₀ ∈ s)
    (h₀ : F a₀ = G a₀) : EqOn F G s := fun a hm => by
  have : PreconnectedSpace s := Subtype.preconnectedSpace hs
  exact congrFun (Circle.eq_of_exp_eq hF.domRestrict hG.domRestrict (fun x => h x.1 x.2)
    ⟨a₀, ha⟩ h₀) ⟨a, hm⟩

/-- A germ of the congruence carries a line, closed up far away, onto a loop which turns about
no other strand. -/
theorem exists_loopTurn {γ : SlabTangle m 0} (hγ : γ.IsCongruent 4 (straight m 0))
    (hg : ∀ i t, γ.toFun i t 2 = t) {i j : Fin m} (hij : i ≠ j) :
    ∃ (R : ℝ) (h : Space → Space) (U : Set Space), 1 < R ∧ IsLineGerm γ h U ∧
      (∀ x : Space, x 1 = R ∨ |x 2| = R → h x = x) ∧ (∀ t, |(strandCentre γ j t).im| < R) ∧
      (∀ s, pushedSquare R 0 i (Circle.exp s) ∈ U) ∧ ∃ G : C(Circle, ℝ), ∀ s,
        Circle.exp (G (Circle.exp s)) = Circle.exp
          (strandOffset (strandCentre γ j) (h (pushedSquare R 0 i (Circle.exp s)))).arg := by
  -- an untwisted germ from the congruence
  obtain ⟨h, U, -, hh, hp, -⟩ := (reaches_of_isCongruent (l := 1) le_rfl
    (show (straight m 0).IsCongruent (2 * (1 + 1)) γ from .symm _ _ hγ)).1 id univ
    (.id_straight isOpen_univ (subset_univ _) (by simp))
  obtain ⟨V, hVU, hV, hlV, hVc, hu⟩ : IsUntwisted m h U :=
    .of_preserves subset_rfl hh.isOpen hh.lines_subset hh.isCompact_compl hp
  obtain ⟨C, hC, -, hid⟩ := hh.eventually_id
  obtain ⟨b₁, hb₁⟩ := (hC.union hVc).isBounded.subset_ball 0
  obtain ⟨b₂, hb₂⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image
    (continuous_strandCentre γ j)).isBounded.subset_ball 0
  set R := |b₁| + |b₂| + 2
  have hR : 0 < R := by positivity
  have hfarR : ∀ x : Space, x 1 = R ∨ |x 2| = R → h x = x ∧ x ∈ V := fun x hx => by
    have hx' : x ∉ C ∪ Vᶜ := fun hm => by
      have h1 : ‖x‖ < b₁ := mem_ball_zero_iff.1 (hb₁ hm)
      have h2 : R ≤ ‖x‖ := by
        rcases hx with e | e
        · exact e ▸ (le_abs_self _).trans (PiLp.norm_apply_le x 1)
        · exact e ▸ PiLp.norm_apply_le x 2
      linarith [le_abs_self b₁, abs_nonneg b₂]
    exact ⟨hid x fun hm => hx' (.inl hm), not_not.1 fun hm => hx' (.inr hm)⟩
  have hcj : ∀ t, |(strandCentre γ j t).im| < R := fun t => by
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · have h1 : ‖strandCentre γ j t‖ < b₂ :=
        mem_ball_zero_iff.1 (hb₂ (mem_image_of_mem _ (Ioo_subset_Icc_self ht)))
      linarith [Complex.abs_im_le_norm (strandCentre γ j t), le_abs_self b₂, abs_nonneg b₁]
    · simp [strandCentre_of_notMem γ j ht, hR]
  let P : ℝ → Circle → Space := fun δ z => pushedSquare R δ i z
  have hPc : Continuous fun q : ℝ × Circle => P q.1 q.2 := continuous_pushedSquare R i
  have hPc₂ : ∀ {X : Type} [TopologicalSpace X] {a : X → ℝ} {b : X → Circle}, Continuous a →
      Continuous b → Continuous fun x => P (a x) (b x) := fun {X} _ {a b} ha hb =>
    hPc.comp (ha.prodMk hb)
  have hP0 : ∀ z, P 0 z 1 = 0 ∨ P 0 z 1 = R ∨ |P 0 z 2| = R :=
    pushedSquare_cases le_rfl hR.le hR i
  have hline : ∀ x : Space, x 0 = (i : ℝ) + 1 → x 1 = 0 → x ∈ lineTubes m 0 := fun x h0 h1 =>
    ⟨i, le_of_eq (norm_eq_zero.2 (Complex.ext (by simp [lineCoord, h0]) (by simp [lineCoord, h1])))⟩
  have hPV : ∀ z, P 0 z ∈ V := fun z => by
    rcases hP0 z with e | e | e
    · exact hlV (hline _ (by simp [P, pushedSquare]) e)
    · exact (hfarR _ (.inl e)).2
    · exact (hfarR _ (.inr e)).2
  obtain ⟨δ, hδ0, hδR, hδV⟩ : ∃ δ > 0, δ ≤ R ∧ ∀ a ∈ Icc (0 : ℝ) δ, ∀ z, P a z ∈ V := by
    have : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ z ∈ (univ : Set Circle), P a z ∈ V :=
      isCompact_univ.eventually_forall_of_forall_eventually fun z _ =>
        hPc.continuousAt.preimage_mem_nhds (hV.mem_nhds (hPV z))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 this
    refine ⟨min (ε / 2) R, lt_min (half_pos hε) hR, min_le_right _ _,
      fun a ha z => hball ?_ z trivial⟩
    rw [dist_zero_right, Real.norm_of_nonneg ha.1]
    linarith [ha.2.trans (min_le_left _ _)]
  have hP00 : ∀ a z, P a z 0 = (i : ℝ) + 1 := fun a z => by simp [P, pushedSquare]
  have hoffj : ∀ a ∈ Icc (0 : ℝ) δ, ∀ z, strandOffset (strandCentre γ j) (h (P a z)) ≠ 0 := by
    intro a ha z h0
    rw [← mem_range_iff_strandOffset hg, ← hh.image_line j] at h0
    obtain ⟨_, ⟨t, rfl⟩, e⟩ := h0
    have e' := hh.injOn (hh.lines_subset (by
      rw [lineTubes_zero_eq_iUnion]; exact mem_iUnion.2 ⟨j, t, rfl⟩)) (hVU (hδV a ha z)) e
    have := congrArg (fun x : Space => x 0) e'
    simp [hP00, Fin.val_inj] at this
    exact hij this.symm
  -- the pushed loop dies off the lines
  let D : Set Space := range (P δ)
  let ℓD : C(Circle, D) :=
    ⟨fun z => ⟨P δ z, mem_range_self z⟩, (hPc₂ continuous_const continuous_id).subtype_mk _⟩
  have hPδ : ∀ z, δ ≤ P δ z 1 := fun z => by simp [P, pushedSquare]
  have hoff : ∀ x : Space, x 0 = (i : ℝ) + 1 → 0 < x 1 → x ∉ lineTubes m 0 := by
    rintro x h0 h1 ⟨k, hk⟩
    have := congrArg Complex.im (norm_le_zero_iff.1 hk)
    simp [lineCoord] at this
    linarith
  have hD : D ⊆ V \ lineTubes m 0 := by
    rintro _ ⟨z, rfl⟩
    exact ⟨hδV δ ⟨hδ0.le, le_rfl⟩ z, hoff _ (hP00 δ z) (hδ0.trans_le (hPδ z))⟩
  have hdie : DiesUnder D (lineTubes m 0)ᶜ id (circuit ℓD) := by
    refine ⟨⟨fun x => ⟨x, (hD x.2).2⟩, continuous_subtype_val.subtype_mk _⟩, fun _ => rfl, ?_⟩
    rw [map_circuit]
    let p₀ : Space := !₂[(i : ℝ) + 1, δ, 0]
    have hmem : ∀ q : unitInterval × Circle,
        (1 - (q.1 : ℝ)) • P δ q.2 + (q.1 : ℝ) • p₀ ∈ (lineTubes m 0)ᶜ := fun q => by
      have := hPδ q.2
      refine hoff _ ?_ ?_
      · simp [p₀, hP00]
        ring
      · simp [p₀]
        nlinarith [q.1.2.1, q.1.2.2]
    refine circuit_eq_zero ⟨p₀, hoff p₀ (by simp [p₀]) (by simpa [p₀] using hδ0)⟩
      ⟨⟨⟨fun q => ⟨_, hmem q⟩, Continuous.subtype_mk ?_ _⟩,
        fun z => Subtype.ext ?_, fun z => Subtype.ext ?_⟩⟩
    · have h1 : Continuous fun q : unitInterval × Circle => P δ q.2 :=
        hPc₂ continuous_const continuous_snd
      fun_prop
    · simp [ℓD]
    · simp [p₀]
  obtain ⟨Φ, hΦ, hΦ0⟩ := hu D hD _ hdie
  have hS : ∀ x ∈ (h '' lineTubes m 0)ᶜ, strandOffset (strandCentre γ j) x ≠ 0 := fun x hx h0 =>
    hx (by rw [hh.image_lineTubes]; exact mem_iUnion.2 ⟨j,
      (mem_range_iff_strandOffset hg j x).2 h0⟩)
  have hdeg : Circle.degree ((turnMap (continuous_strandCentre γ j) hS).comp (Φ.comp ℓD)) = 0 := by
    refine eq_zero_of_zsmul_circuit_eq_zero ?_
    rw [← circuit_circle, ← map_circuit, ← map_circuit, hΦ0, map_zero]
  let K : C(unitInterval × Circle, Circle) :=
    Circle.unitDirection ⟨fun q => strandOffset (strandCentre γ j) (h (P ((q.1 : ℝ) * δ) q.2)),
      (continuous_strandOffset (continuous_strandCentre γ j)).comp
        (hh.contDiffOn.continuousOn.comp_continuous (hPc₂ (by fun_prop) continuous_snd)
          fun q => hVU (hδV _ ⟨mul_nonneg q.1.2.1 hδ0.le, mul_le_of_le_one_left hδ0.le q.1.2.2⟩ _))⟩
      fun q => hoffj _ ⟨mul_nonneg q.1.2.1 hδ0.le, mul_le_of_le_one_left hδ0.le q.1.2.2⟩ _
  have hK : ∀ q, K q = Circle.exp
      (strandOffset (strandCentre γ j) (h (P ((q.1 : ℝ) * δ) q.2))).arg := fun q =>
    unitDirection_apply _ _ q
  let φ : C(Circle, Circle) := K.comp ⟨fun z => (0, z), by fun_prop⟩
  have hφ : Circle.degree φ = 0 := by
    rw [Circle.degree_eq_of_homotopic (g := (turnMap (continuous_strandCentre γ j) hS).comp
      (Φ.comp ℓD)) ⟨⟨K, fun z => rfl, fun z => ?_⟩⟩, hdeg]
    simp [hK, turnMap_apply, hΦ, ℓD]
  obtain ⟨G, hG⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero hφ
  refine ⟨R, h, U, by linarith [abs_nonneg b₁, abs_nonneg b₂], hh,
    fun x hx => (hfarR x hx).1, hcj, fun s => hVU (hPV _), G, fun s => ?_⟩
  rw [← hG]
  show K (0, Circle.exp s) = _
  simp [hK, P]

/-- The pushed line runs down the line where the circle is on the left and lies far out where it
is on the right. -/
theorem pushedSquare_zero_right {R : ℝ} (hR : 0 < R) (i : ℕ) {s : ℝ} (hs : 0 ≤ Real.cos s) :
    pushedSquare R 0 i (Circle.exp s) 1 = R ∨ |pushedSquare R 0 i (Circle.exp s) 2| = R := by
  rcases pushedSquare_cases le_rfl hR.le hR i (Circle.exp s) with e | e | e
  · right
    simp only [pushedSquare, Fin.isValue, PiLp.toLp_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.cons_val, re_exp, im_exp, zero_add] at e ⊢
    have h4 : 4 * R * Real.cos s ≤ 0 := by
      by_contra hc
      have := lt_min hR (not_le.1 hc)
      linarith [le_max_right 0 (min R (4 * R * Real.cos s))]
    have hc0 : Real.cos s = 0 := by nlinarith
    have hsq := Real.sin_sq_add_cos_sq s
    rw [hc0] at hsq
    rcases mul_self_eq_one_iff.1 (by nlinarith : Real.sin s * Real.sin s = 1) with h1 | h1
    · rw [h1, min_eq_left (by nlinarith), max_eq_right (by linarith), abs_of_pos hR]
    · rw [h1, min_eq_right (by nlinarith), max_eq_left (by nlinarith), abs_neg, abs_of_pos hR]
  · exact .inl e
  · exact .inr e

/-- Over the left and under the right the offset from another line avoids a cut. -/
theorem mul_strandOffset_mem_slitPlane {γ : SlabTangle m 0} {i j : Fin m} (hij : i ≠ j)
    {x : Space} (h0 : x 0 = (i : ℝ) + 1) (h1 : 0 ≤ x 1)
    (h : (strandCentre γ j (x 2)).im < x 1 ∨ x 2 ∉ Ioo (0 : ℝ) 1) :
    (if (j : ℕ) < i then (1 : ℂ) else -Complex.I) * strandOffset (strandCentre γ j) x ∈
      Complex.slitPlane := by
  have key : 0 < (strandOffset (strandCentre γ j) x).im ∨
      ((strandOffset (strandCentre γ j) x).im = 0 ∧
        (strandOffset (strandCentre γ j) x).re = (i : ℝ) - j) := by
    rcases h with e | ht
    · left
      simp [strandOffset]
      linarith
    · rw [strandOffset, strandCentre_of_notMem γ j ht]
      rcases h1.lt_or_eq with h2 | h2
      · left
        simpa using h2
      · right
        exact ⟨by simpa using h2.symm, by simp [h0]⟩
  rw [Complex.mem_slitPlane_iff]
  split_ifs with hlt
  · have : (0 : ℝ) < (i : ℝ) - j := by simpa using hlt
    rcases key with h2 | ⟨h2, h3⟩
    · right; simpa using h2.ne'
    · left; simpa [h3] using this
  · have : (i : ℝ) - j < 0 := by
      have : (i : ℕ) < j := lt_of_le_of_ne (not_lt.1 hlt) (Fin.val_ne_iff.2 hij)
      simpa using this
    rcases key with h2 | ⟨h2, h3⟩
    · left; simpa using h2
    · right; simp [h3]; linarith

/-- **No strand of a tangle congruent to the straight one turns about another.** -/
theorem exists_log_strandGap {γ : SlabTangle m 0} (hγ : γ.IsCongruent 4 (straight m 0))
    (hg : ∀ i t, γ.toFun i t 2 = t) {i j : Fin m} (hij : i ≠ j) :
    ∃ ℓ : ℝ → ℂ, Continuous ℓ ∧ (∀ t, Complex.exp (ℓ t) =
        (strandCentre γ i t - strandCentre γ j t) / (((i : ℝ) - j : ℝ) : ℂ)) ∧
      ∀ t, t ∉ Ioo (0 : ℝ) 1 → ℓ t = 0 := by
  set d : ℂ := (((i : ℝ) - j : ℝ) : ℂ) with hd
  have hd0 : d ≠ 0 := by
    simpa [hd, sub_eq_zero, Fin.val_inj] using hij
  let q : ℝ → ℂ := fun t => (strandCentre γ i t - strandCentre γ j t) / d
  have hqc : Continuous q :=
    ((continuous_strandCentre γ i).sub (continuous_strandCentre γ j)).div_const d
  have hq0 : ∀ t, q t ≠ 0 := fun t =>
    div_ne_zero (sub_ne_zero.2 (strandCentre_ne hg hij t)) hd0
  have hq1 : ∀ t, t ∉ Ioo (0 : ℝ) 1 → q t = 1 := fun t ht => by
    simp only [q, strandCentre_of_notMem γ _ ht]
    rw [div_eq_one_iff_eq hd0, hd]
    push_cast
    ring
  have : SimplyConnectedSpace ℝ := SimplyConnectedSpace.ofContractible _
  obtain ⟨ℓ, ⟨hℓ0, hℓ⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun t => ⟨q t, hq0 t⟩, hqc.subtype_mk _⟩ : C(ℝ, {z : ℂ // z ≠ 0})) 0 0
    (Subtype.ext (by simp [hq1 0 (by simp)]))
  have hexp : ∀ t, Complex.exp (ℓ t) = q t := fun t => congrArg Subtype.val (congrFun hℓ t)
  have hlow : ∀ t, t ≤ 0 → ℓ t = 0 := fun t ht =>
    exp_eqOn (isPreconnected_Iic (a := (0 : ℝ))) ℓ.continuous.continuousOn continuousOn_const
      (fun a ha => by rw [hexp, hq1 a fun h => not_lt.2 ha h.1, Complex.exp_zero])
      self_mem_Iic hℓ0 ht
  have hhigh : ∀ t, 1 ≤ t → ℓ t = ℓ 1 := fun t ht =>
    exp_eqOn (isPreconnected_Ici (a := (1 : ℝ))) ℓ.continuous.continuousOn continuousOn_const
      (fun a ha => by rw [hexp, hexp, hq1 a fun h => not_lt.2 ha h.2, hq1 1 (by simp)])
      self_mem_Ici rfl ht
  suffices h1 : ℓ 1 = 0 by
    refine ⟨ℓ, ℓ.continuous, hexp, fun t ht => ?_⟩
    rcases not_and_or.1 ht with h | h
    · exact hlow t (not_lt.1 h)
    · rw [hhigh t (not_lt.1 h), h1]
  have hre : (ℓ 1).re = 0 := by
    have := congrArg norm (hexp 1)
    rw [hq1 1 (by simp), Complex.norm_exp, norm_one] at this
    exact Real.exp_eq_one_iff _ |>.1 this
  suffices him : (ℓ 1).im = 0 from Complex.ext (by simpa using hre) (by simpa using him)
  obtain ⟨R, h, U, hR1, hh, hfar, hcj, hθV, G, hG⟩ := exists_loopTurn hγ hg hij
  have hR : 0 < R := by linarith
  let θ : ℝ → Space := fun s => pushedSquare R 0 i (Circle.exp s)
  have hθ0 : ∀ s, θ s 0 = (i : ℝ) + 1 := fun s => by simp [θ, pushedSquare]
  have hθc : Continuous θ :=
    (continuous_pushedSquare R (i : ℕ)).comp (continuous_const.prodMk Circle.exp.continuous)
  have hhθ : Continuous fun s => h (θ s) :=
    hh.contDiffOn.continuousOn.comp_continuous hθc hθV
  have hθ1 : ∀ s, θ s 1 = max 0 (min R (4 * R * Real.cos s)) := fun s => by
    simp [θ, pushedSquare]
  have hθ2 : ∀ s, θ s 2 = max (-R) (min R (4 * R * Real.sin s)) := fun s => by
    simp [θ, pushedSquare]
  have htop : h (θ (Real.pi / 2)) = θ (Real.pi / 2) ∧ θ (Real.pi / 2) 2 = R ∧
      θ (Real.pi / 2) 1 = 0 := by
    have e2 : θ (Real.pi / 2) 2 = R := by
      rw [hθ2, Real.sin_pi_div_two, min_eq_left (by nlinarith), max_eq_right (by linarith)]
    refine ⟨hfar _ (.inr (by rw [e2, abs_of_pos hR])), e2, ?_⟩
    rw [hθ1, Real.cos_pi_div_two, mul_zero, min_eq_right hR.le, max_self]
  have hbot : ∀ s, Real.cos s = 0 → Real.sin s = -1 → h (θ s) = θ s ∧ θ s 2 = -R ∧ θ s 1 = 0 := by
    intro s hc hs
    have e2 : θ s 2 = -R := by
      rw [hθ2, hs, min_eq_right (by nlinarith), max_eq_left (by nlinarith)]
    refine ⟨hfar _ (.inr (by rw [e2, abs_neg, abs_of_pos hR])), e2, ?_⟩
    rw [hθ1, hc, mul_zero, min_eq_right hR.le, max_self]
  -- along the line
  have hA : ∀ s ∈ Icc (Real.pi / 2) (3 * Real.pi / 2),
      Circle.exp (strandOffset (strandCentre γ j) (h (θ s))).arg =
        Circle.exp (ℓ (h (θ s) 2)).im * Circle.exp d.arg := by
    intro s hs
    have h0 : Real.cos s ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hs.1 (by linarith [hs.2])
    have e1 : θ s 1 = 0 := by
      rw [hθ1, max_eq_left ((min_le_right _ _).trans (by nlinarith))]
    have hm : h (θ s) ∈ range (γ.toFun i) := by
      rw [← hh.image_line i]
      refine mem_image_of_mem h ⟨θ s 2, ?_⟩
      ext k
      fin_cases k <;> simp [hθ0, e1]
    rw [mem_range_iff_strandOffset hg] at hm
    have e : strandOffset (strandCentre γ j) (h (θ s)) = Complex.exp (ℓ (h (θ s) 2)) * d := by
      rw [hexp, div_mul_cancel₀ _ hd0]
      simp only [strandOffset] at hm ⊢
      rw [sub_eq_zero.1 hm]
    rw [e, exp_arg_mul (Complex.exp_ne_zero _) hd0, exp_arg_exp]
  have hAeq : ∀ s ∈ Icc (Real.pi / 2) (3 * Real.pi / 2),
      G (Circle.exp s) - (ℓ (h (θ s) 2)).im =
        G (Circle.exp (Real.pi / 2)) - (ℓ (h (θ (Real.pi / 2)) 2)).im := by
    refine circleExp_eqOn isPreconnected_Icc (Continuous.continuousOn ?_) continuousOn_const
      (fun s hs => ?_) (left_mem_Icc.2 (by linarith [Real.pi_pos])) rfl
    · exact (G.continuous.comp Circle.exp.continuous).sub (Complex.continuous_im.comp
        (ℓ.continuous.comp ((PiLp.continuous_apply 2 _ (2 : Fin 3)).comp hhθ)))
    · have key : ∀ s ∈ Icc (Real.pi / 2) (3 * Real.pi / 2),
          Circle.exp (G (Circle.exp s) - (ℓ (h (θ s) 2)).im) = Circle.exp d.arg := fun s hs => by
        rw [Circle.exp_sub, hG, hA s hs, mul_div_cancel_left]
      rw [key s hs, key _ (left_mem_Icc.2 (by linarith [Real.pi_pos]))]
  -- beyond the slab
  let k : ℂ := if (j : ℕ) < i then 1 else -Complex.I
  have hk : k ≠ 0 := by simp only [k]; split_ifs <;> simp
  have hW : ∀ s ∈ Icc (-(Real.pi / 2)) (Real.pi / 2),
      h (θ s) = θ s ∧ k * strandOffset (strandCentre γ j) (θ s) ∈ Complex.slitPlane :=
    fun s hs => by
    have hpos : θ s 1 = R ∨ |θ s 2| = R :=
      pushedSquare_zero_right hR i (Real.cos_nonneg_of_mem_Icc hs)
    refine ⟨hfar _ hpos, mul_strandOffset_mem_slitPlane hij (hθ0 s)
      (by rw [hθ1]; exact le_max_left _ _) (hpos.imp (fun e => ?_) fun e hm => ?_)⟩
    · rw [e]
      exact (abs_lt.1 (hcj _)).2
    · rw [abs_of_pos hm.1] at e
      linarith [hm.2]
  have hBeq : ∀ s ∈ Icc (-(Real.pi / 2)) (Real.pi / 2),
      G (Circle.exp s) - (k * strandOffset (strandCentre γ j) (θ s)).arg =
        G (Circle.exp (Real.pi / 2)) -
          (k * strandOffset (strandCentre γ j) (θ (Real.pi / 2))).arg := by
    refine circleExp_eqOn isPreconnected_Icc ?_ continuousOn_const (fun s hs => ?_)
      (right_mem_Icc.2 (by linarith [Real.pi_pos])) rfl
    · refine (G.continuous.comp Circle.exp.continuous).continuousOn.sub fun s hs => ?_
      exact (Complex.continuousAt_arg (hW s hs).2).comp_continuousWithinAt (f := fun s =>
        k * strandOffset (strandCentre γ j) (θ s)) (continuous_const.mul
          ((continuous_strandOffset (continuous_strandCentre γ j)).comp hθc)).continuousWithinAt
    · have key : ∀ s ∈ Icc (-(Real.pi / 2)) (Real.pi / 2),
          Circle.exp (G (Circle.exp s) - (k * strandOffset (strandCentre γ j) (θ s)).arg) =
            (Circle.exp k.arg)⁻¹ := fun s hs => by
        have hne : strandOffset (strandCentre γ j) (θ s) ≠ 0 :=
          right_ne_zero_of_mul (Complex.slitPlane_ne_zero (hW s hs).2)
        rw [Circle.exp_sub, hG, (hW s hs).1, exp_arg_mul hk hne, div_mul_cancel_right]
      rw [key s hs, key _ (right_mem_Icc.2 (by linarith [Real.pi_pos]))]
  have e₁ := (hAeq (3 * Real.pi / 2) (right_mem_Icc.2 (by linarith [Real.pi_pos])))
  have e₂ := (hBeq (-(Real.pi / 2)) (left_mem_Icc.2 (by linarith [Real.pi_pos])))
  have hs3 : 3 * Real.pi / 2 = -(Real.pi / 2) + 2 * Real.pi := by ring
  obtain ⟨a3, b3, -⟩ := hbot (3 * Real.pi / 2) (by rw [hs3]; simp) (by rw [hs3]; simp)
  obtain ⟨-, b4, c4⟩ := hbot (-(Real.pi / 2)) (by simp) (by simp)
  have hθeq : k * strandOffset (strandCentre γ j) (θ (-(Real.pi / 2))) =
      k * strandOffset (strandCentre γ j) (θ (Real.pi / 2)) := by
    simp only [strandOffset, b4, c4, htop.2.1, htop.2.2]
    rw [strandCentre_of_notMem γ j (t := -R) (fun h => by linarith [h.1]),
      strandCentre_of_notMem γ j (t := R) (fun h => by linarith [h.2])]
    simp [hθ0]
  rw [hθeq] at e₂
  rw [a3, b3, htop.1, htop.2.1, hlow (-R) (by linarith),
    hhigh R hR1.le, hs3, Circle.exp_add, Circle.exp_two_pi,
    mul_one] at e₁
  simp at e₁ e₂
  linarith

/-- The places of the strands are bounded. -/
theorem exists_bound_strandCentre (γ : SlabTangle m 0) :
    ∃ B : ℝ, ∀ i t, ‖strandCentre γ i t‖ ≤ B := by
  have key : ∀ i, ∃ B, ∀ t, ‖strandCentre γ i t‖ ≤ B := fun i => by
    obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image
      (continuous_strandCentre γ i)).isBounded.exists_norm_le
    refine ⟨max B ((i : ℝ) + 1), fun t => ?_⟩
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · exact (hB _ (mem_image_of_mem _ ht)).trans (le_max_left _ _)
    · rw [strandCentre_of_notMem γ i fun h => ht (Ioo_subset_Icc_self h), Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact le_max_right _ _
  choose B hB using key
  exact ⟨∑ i, |B i|, fun i t => (hB i t).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |B i|) (fun k _ => abs_nonneg _) (Finset.mem_univ i)))⟩

/-- **A germ which translates near the lines of a tangle with rising strands, congruent to the
straight one, is untwisted.** -/
theorem IsUntwisted.of_translation {γ : SlabTangle m 0} (hγ : γ.IsCongruent 4 (straight m 0))
    {h : Space → Space} {U : Set Space} (hh : IsLineGerm γ h U)
    (hg : ∀ i t, γ.toFun i t 2 = t)
    (ht : ∀ i t, ∀ᶠ u in 𝓝 ((straight m 0).toFun i t),
      h u = u + (γ.toFun i (u 2) - (straight m 0).toFun i (u 2))) :
    IsUntwisted m h U := by
  classical
  let c : Fin m → ℝ → ℂ := strandCentre γ
  let o : Fin m → Space → ℂ := fun i => strandOffset (strandCentre (straight m 0) i)
  have hoc : ∀ i, Continuous (o i) := fun i =>
    continuous_strandOffset (continuous_strandCentre _ i)
  have hgs : ∀ i t, (straight m 0).toFun i t 2 = t := fun i t => by simp
  have hol : ∀ i x, x ∉ lineTubes m 0 → o i x ≠ 0 := fun i x hx h0 => hx <| by
    rw [lineTubes_zero_eq_iUnion]
    exact mem_iUnion.2 ⟨i, (mem_range_iff_strandOffset hgs i x).2 h0⟩
  -- far out
  obtain ⟨C, hC, hCU, hid⟩ := hh.eventually_id
  obtain ⟨b, hb⟩ := hC.isBounded.subset_ball 0
  obtain ⟨B, hB⟩ := exists_bound_strandCentre γ
  obtain ⟨B', hB'⟩ := exists_bound_strandCentre (straight m 0)
  set R : ℝ := 2 * |b| + 2 * |B| + 2 * |B'| + 2 with hRdef
  let pl : Space → ℂ := fun x => (x 0 : ℂ) + (x 1 : ℂ) * Complex.I
  let O : Set Space := {x | R < |x 2| ∨ R < ‖pl x‖}
  have hOC : ∀ x ∈ O, x ∉ C := fun x hx hxC => by
    have h1 : ‖x‖ < b := mem_ball_zero_iff.1 (hb hxC)
    have h2 : R < 2 * ‖x‖ := by
      have e0 := PiLp.norm_apply_le x 0
      have e1 := PiLp.norm_apply_le x 1
      have e2 := PiLp.norm_apply_le x 2
      simp only [Real.norm_eq_abs] at e0 e1 e2
      rcases hx with hx | hx
      · linarith [norm_nonneg x]
      · have h3 : ‖pl x‖ ≤ |x 0| + |x 1| := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          simp
        linarith
    linarith [le_abs_self b, abs_nonneg B, abs_nonneg B', norm_nonneg x,
      (norm_nonneg x).trans h1.le]
  -- near a line
  let W : Fin m → Set Space := fun i =>
    interior {u | h u = u + (γ.toFun i (u 2) - (straight m 0).toFun i (u 2))}
  let N : Fin m → Set Space := fun i => W i ∩
    ({x | ‖o i x‖ < 1 / 4} ∩ ⋂ j ∈ Finset.univ.erase i, {x | ‖o i x‖ < ‖c i (x 2) - c j (x 2)‖})
  have hNo : ∀ i, IsOpen (N i) := fun i => isOpen_interior.inter
    ((isOpen_lt (hoc i).norm continuous_const).inter
      (isOpen_biInter_finset fun j _ => isOpen_lt (hoc i).norm
        (((continuous_strandCentre γ i).sub (continuous_strandCentre γ j)).comp
          (PiLp.continuous_apply 2 _ (2 : Fin 3))).norm))
  have hNl : ∀ i t, (straight m 0).toFun i t ∈ N i := fun i t => by
    have h0 : o i ((straight m 0).toFun i t) = 0 :=
      (mem_range_iff_strandOffset hgs i _).1 (mem_range_self t)
    refine ⟨mem_interior_iff_mem_nhds.2 (ht i t), ?_, mem_iInter₂.2 fun j hj => ?_⟩
    · show ‖o i _‖ < 1 / 4
      rw [h0]
      norm_num
    · simp only [mem_ofPred_eq]
      rw [h0, norm_zero, hgs]
      exact norm_pos_iff.2 (sub_ne_zero.2 (strandCentre_ne hg (Finset.ne_of_mem_erase hj).symm t))
  have hplc : Continuous pl := by unfold pl; fun_prop
  have hO : IsOpen O := (isOpen_lt continuous_const
    (PiLp.continuous_apply 2 _ (2 : Fin 3)).abs).union (isOpen_lt continuous_const hplc.norm)
  let V : Set Space := U ∩ ((⋃ i, N i) ∪ O)
  refine ⟨V, inter_subset_left, hh.isOpen.inter ((isOpen_iUnion hNo).union hO),
    subset_inter hh.lines_subset fun x hx => ?_, ?_, fun D hD u hu => ?_⟩
  · rw [lineTubes_zero_eq_iUnion] at hx
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact .inl (mem_iUnion.2 ⟨i, hNl i t⟩)
  · rw [compl_inter]
    refine hh.isCompact_compl.union ((isCompact_closedBall (0 : Space) (3 * R)).of_isClosed_subset
      ((isOpen_iUnion hNo).union hO).isClosed_compl fun x hx => ?_)
    simp only [mem_compl_iff, mem_union, not_or, O, mem_ofPred_eq, not_lt] at hx
    obtain ⟨-, h1, h2⟩ := hx
    have h0 := (Complex.abs_re_le_norm (pl x)).trans h2
    have h3 := (Complex.abs_im_le_norm (pl x)).trans h2
    simp [pl] at h0 h3
    rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three,
      Real.sqrt_le_left (by linarith [abs_nonneg (x 0)])]
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2)]
  obtain ⟨Φ, hΦ, hΦ0⟩ := hu
  have hDl : ∀ x ∈ D, x ∉ lineTubes m 0 := fun x hx => (hD hx).2
  have hmem : ∀ x ∈ D, h x ∈ (h '' lineTubes m 0)ᶜ := fun x hx =>
    hh.apply_notMem ⟨(hD hx).1.1, hDl x hx⟩
  let Ψ : C(D, ↥(h '' lineTubes m 0)ᶜ) := ⟨fun x => ⟨h x, hmem x x.2⟩,
    (hh.contDiffOn.continuousOn.comp_continuous continuous_subtype_val
      fun x => (hD x.2).1.1).subtype_mk _⟩
  refine ⟨Ψ, fun _ => rfl, ?_⟩
  have hS : ∀ x, x ∈ (h '' lineTubes m 0)ᶜ ↔ ∀ i, strandOffset (c i) x ≠ 0 := fun x => by
    simp [hh.image_lineTubes, c, ← mem_range_iff_strandOffset hg]
  refine eq_zero_of_map_turnMap (c := c) (fun i => continuous_strandCentre γ i)
    (fun i j hij t => strandCentre_ne hg hij t) hS _ fun j => ?_
  rw [← integralH1.map_comp_apply]
  -- the ratio of the offsets from the strand and from the line has a logarithm
  have hlog : ∀ i, ∃ f : Space → ℂ, ContinuousOn f (N i) ∧
      (∀ x ∈ N i, x ∉ lineTubes m 0 →
        strandOffset (c j) (h x) = o j x * Complex.exp (f x)) ∧
      ∀ x, R < |x 2| → f x = 0 := by
    intro i
    have hval : ∀ x ∈ N i, strandOffset (c j) (h x) =
        o i x + (c i (x 2) - c j (x 2)) := fun x hx => by
      rw [interior_subset hx.1]
      simp [strandOffset, c, o, strandCentre, hg]
      ring
    by_cases hij : i = j
    · subst hij
      refine ⟨fun _ => 0, continuousOn_const, fun x hx _ => ?_, fun _ _ => rfl⟩
      rw [hval x hx]
      simp
    obtain ⟨ℓ, hℓ, hexp, hℓ0⟩ := exists_log_strandGap hγ hg hij
    set d : ℂ := (((i : ℝ) - j : ℝ) : ℂ) with hd
    have hd1 : 1 ≤ ‖d‖ := by
      rw [hd, Complex.norm_real, Real.norm_eq_abs]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 (by
        exact_mod_cast Fin.val_ne_iff.2 hij) : ((i : ℤ) - (j : ℤ)) ≠ 0)
    have hd0 : d ≠ 0 := norm_pos_iff.1 (by linarith)
    have hgap : ∀ t, c i t - c j t ≠ 0 := fun t => sub_ne_zero.2 (strandCentre_ne hg hij t)
    have h1 : ∀ x ∈ N i, 1 + o i x / (c i (x 2) - c j (x 2)) ∈ Complex.slitPlane ∧
        1 + o i x / d ∈ Complex.slitPlane := fun x hx => by
      have key : ∀ z : ℂ, ‖z‖ < 1 → 1 + z ∈ Complex.slitPlane := fun z hz => by
        rw [Complex.mem_slitPlane_iff]
        left
        have := (abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hz)).1
        simp
        linarith
      have h2 : ‖o i x‖ < ‖c i (x 2) - c j (x 2)‖ :=
        mem_iInter₂.1 hx.2.2 j (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩)
      refine ⟨key _ ?_, key _ ?_⟩
      · rw [norm_div, div_lt_one ((norm_nonneg _).trans_lt h2)]
        exact h2
      · rw [norm_div, div_lt_one (by linarith)]
        have : ‖o i x‖ < 1 / 4 := hx.2.1
        linarith
    refine ⟨fun x => ℓ (x 2) + Complex.log (1 + o i x / (c i (x 2) - c j (x 2))) -
      Complex.log (1 + o i x / d), ?_, fun x hx hxl => ?_, fun x hxR => ?_⟩
    · have hx2 : Continuous fun x : Space => x 2 := PiLp.continuous_apply 2 _ (2 : Fin 3)
      refine ((hℓ.comp hx2).continuousOn.add (ContinuousOn.clog ?_ fun x hx => (h1 x hx).1)).sub
        (ContinuousOn.clog ?_ fun x hx => (h1 x hx).2)
      · exact (continuous_const.add ((hoc i).div (((continuous_strandCentre γ i).sub
          (continuous_strandCentre γ j)).comp hx2) fun x => hgap _)).continuousOn
      · exact (continuous_const.add ((hoc i).div_const d)).continuousOn
    · have e : o j x = o i x + d := by
        simp [o, strandOffset, strandCentre_straight, hd]
        ring
      rw [hval x hx, Complex.exp_sub, Complex.exp_add, hexp,
        Complex.exp_log (Complex.slitPlane_ne_zero (h1 x hx).1),
        Complex.exp_log (Complex.slitPlane_ne_zero (h1 x hx).2), e]
      have h2 := hgap (x 2)
      have h3 : o i x + d ≠ 0 := e ▸ hol j x hxl
      have h4 := Complex.slitPlane_ne_zero (h1 x hx).2
      have h5 : d + o i x ≠ 0 := add_comm (o i x) d ▸ h3
      simp only [c] at h2 ⊢
      field_simp
      ring
    · have hn : x 2 ∉ Ioo (0 : ℝ) 1 := fun hm => by
        rw [abs_of_pos hm.1] at hxR
        linarith [hm.2, abs_nonneg b, abs_nonneg B, abs_nonneg B']
      simp only [hℓ0 _ hn, c, strandCentre_of_notMem γ _ hn, hd]
      push_cast
      ring_nf
  choose f hfc hfe hf0 using hlog
  let F : Space → ℂ := fun x => if x ∈ O then Complex.log (strandOffset (c j) x / o j x)
    else ∑ i, (N i).indicator (f i) x
  have hfar : ∀ x ∈ O, x ∉ lineTubes m 0 → h x = x ∧
      strandOffset (c j) x / o j x ∈ Complex.slitPlane := fun x hx hxl => by
    refine ⟨hid x (hOC x hx), ?_⟩
    by_cases hn : x 2 ∈ Ioo (0 : ℝ) 1
    · have h2 : R < ‖pl x‖ := hx.resolve_left fun hm => by
        rw [abs_of_pos hn.1] at hm
        linarith [hn.2, abs_nonneg b, abs_nonneg B, abs_nonneg B']
      have h0 := hol j x hxl
      have e : strandOffset (c j) x / o j x =
          1 + (strandCentre (straight m 0) j (x 2) - c j (x 2)) / o j x := by
        rw [one_add_div h0]
        simp [o, strandOffset]
      have h3 : ‖pl x‖ ≤ ‖o j x‖ + ‖strandCentre (straight m 0) j (x 2)‖ :=
        norm_le_norm_sub_add _ _
      have hlt : ‖(strandCentre (straight m 0) j (x 2) - c j (x 2)) / o j x‖ < 1 := by
        rw [norm_div, div_lt_one (norm_pos_iff.2 h0)]
        refine (norm_sub_le _ _).trans_lt ?_
        linarith [hB j (x 2), hB' j (x 2), le_abs_self B, le_abs_self B', abs_nonneg b,
          abs_nonneg B,
          abs_nonneg B']
      rw [e, Complex.mem_slitPlane_iff]
      left
      have := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hlt)).1
      simp only [Complex.add_re, Complex.one_re]
      linarith
    · have e : strandOffset (c j) x = o j x := by
        simp [c, o, strandOffset, strandCentre_of_notMem γ j hn, strandCentre_straight]
      rw [e, div_self (hol j x hxl)]
      simp [Complex.mem_slitPlane_iff]
  have hNO : ∀ i x, x ∈ N i → x ∈ O → x ∉ lineTubes m 0 →
      Complex.log (strandOffset (c j) x / o j x) = 0 ∧ f i x = 0 := fun i x hi hx hxl => by
    have hlt : ‖o i x‖ < 1 / 4 := hi.2.1
    have h3 : ‖pl x‖ ≤ ‖o i x‖ + ‖strandCentre (straight m 0) i (x 2)‖ := norm_le_norm_sub_add _ _
    have hR : R < |x 2| := hx.resolve_right fun h2 => by
      linarith [hB' i (x 2), le_abs_self B', abs_nonneg b, abs_nonneg B, abs_nonneg B']
    have hn : x 2 ∉ Ioo (0 : ℝ) 1 := fun hm => by
      rw [abs_of_pos hm.1] at hR
      linarith [hm.2, abs_nonneg b, abs_nonneg B, abs_nonneg B']
    refine ⟨?_, hf0 i x hR⟩
    have e : strandOffset (c j) x = o j x := by
      simp [c, o, strandOffset, strandCentre_of_notMem γ j hn, strandCentre_straight]
    rw [e, div_self (hol j x hxl), Complex.log_one]
  have hNd : ∀ i k x, x ∈ N i → x ∈ N k → i = k := fun i k x hi hk => by
    by_contra hne
    have h1 : ‖o i x‖ < 1 / 4 := hi.2.1
    have h2 : ‖o k x‖ < 1 / 4 := hk.2.1
    have h3 : ‖o i x - o k x‖ < 1 / 2 := (norm_sub_le _ _).trans_lt (by linarith)
    simp [o, strandOffset, strandCentre_straight] at h3
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] at h3
    have : (1 : ℝ) ≤ |((k : ℕ) : ℝ) - ((i : ℕ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 (by
        exact_mod_cast Fin.val_ne_iff.2 (Ne.symm hne)) : ((k : ℤ) - (i : ℤ)) ≠ 0)
    linarith
  have hFN : ∀ i x, x ∈ N i → x ∉ lineTubes m 0 → F x = f i x := fun i x hi hxl => by
    simp only [F]
    split_ifs with hx
    · obtain ⟨e₁, e₂⟩ := hNO i x hi hx hxl
      rw [e₁, e₂]
    · rw [Finset.sum_eq_single i, indicator_of_mem hi]
      · exact fun k _ hk => indicator_of_notMem (fun hm => hk (hNd k i x hm hi)) _
      · exact fun hn => absurd (Finset.mem_univ i) hn
  have hFe : ∀ x ∈ D, strandOffset (c j) (h x) = o j x * Complex.exp (F x) := fun x hx => by
    rcases (hD hx).1.2 with hm | hm
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      rw [hFN i x hi (hDl x hx)]
      exact hfe i x hi (hDl x hx)
    · obtain ⟨e, hs⟩ := hfar x hm (hDl x hx)
      simp only [F, if_pos hm, e]
      rw [Complex.exp_log (Complex.slitPlane_ne_zero hs), mul_div_cancel₀ _ (hol j x (hDl x hx))]
  have hFc : ContinuousOn F (V \ lineTubes m 0) := fun x hx => by
    refine ContinuousAt.continuousWithinAt ?_
    have hlo : IsOpen (lineTubes m 0)ᶜ := (isClosed_lineTubes 0).isOpen_compl
    rcases hx.1.2 with hm | hm
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact ((hfc i).continuousAt ((hNo i).mem_nhds hi)).congr
        (eventually_of_mem (((hNo i).inter hlo).mem_nhds ⟨hi, hx.2⟩)
          fun y hy => (hFN i y hy.1 hy.2).symm)
    · refine (ContinuousAt.clog (((continuous_strandOffset (continuous_strandCentre γ j)
        ).continuousAt).div (hoc j).continuousAt (hol j x hx.2)) (hfar x hm hx.2).2).congr
        (eventually_of_mem (hO.mem_nhds hm) fun y hy => ?_)
      simp only [F, if_pos hy]
      rfl
  -- so the turns about the strand are those about the line
  let T : C(↥(lineTubes m 0)ᶜ, Circle) :=
    turnMap (continuous_strandCentre (straight m 0) j) fun x hx => hol j x hx
  have hoD : Continuous fun x : D => o j x := (hoc j).comp continuous_subtype_val
  have hFD : Continuous fun x : D => F x := (hFc.mono hD).domRestrict
  let H : C(unitInterval × D, ℂ) :=
    ⟨fun q => o j q.2 * Complex.exp ((q.1 : ℝ) * F q.2), (hoD.comp continuous_snd).mul
      (((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
        (hFD.comp continuous_snd)).cexp)⟩
  have hH : ∀ q, H q ≠ 0 := fun q =>
    mul_ne_zero (hol j _ (hDl _ q.2.2)) (Complex.exp_ne_zero _)
  have hhom : (T.comp Φ).Homotopic
      ((turnMap (continuous_strandCentre γ j) fun x hx => (hS x).1 hx j).comp Ψ) :=
    ⟨⟨Circle.unitDirection H hH, fun x => by
      show Circle.unitDirection H hH (0, x) = T (Φ x)
      rw [unitDirection_apply, turnMap_apply, hΦ]
      simp [H, o], fun x => by
      show Circle.unitDirection H hH (1, x) = _
      rw [unitDirection_apply, ContinuousMap.comp_apply, turnMap_apply]
      show _ = Circle.exp (strandOffset (c j) (h x)).arg
      simp [H, hFe x x.2]⟩⟩
  rw [← integralH1.map_eq_of_homotopic hhom, integralH1.map_comp_apply, hΦ0, map_zero]

end FiniteTypeFoundations.Slots

end
