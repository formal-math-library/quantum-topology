/-
How often circle valued maps turn along pushed lines.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LineGerm
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.TwistRank
import Canon.Lemmas.Jordan.CurveIsotopy

/-!
# Turns along the lines

A line pushed to the side and closed up far away is a circle off the lines, so a map to the
circle turns a whole number of times along it; a germ for the straight tangle turns the direction
from a line some number of times.  Following such a germ adds that number times the winding round
the line to the turns of any map that is continuous near the lines and far away.

## Main definitions and results

* `FiniteTypeFoundations.Slots.Turns`, `Winds`: turns along and round a line.
* `FiniteTypeFoundations.Slots.Turns.comp`: the turns after a germ for the straight tangle.
* `FiniteTypeFoundations.Slots.turns_zero_of_diesUnder`: no turn along a class which dies.
-/

open Set Filter Topology Metric TopManifold AlgebraicTopology SingularHomology
open Canon (SlabTangle)
open Canon.SlabTangle (straight)

noncomputable section

namespace FiniteTypeFoundations.Slots

variable {m : ℕ} {i : Fin m} {G φ : Space → Circle} {k a μ : ℤ}

/-- The direction of a point from the line `i`. -/
def lineDir (i : Fin m) (v : Space) : Circle :=
  Jordan.dir (lineCoord i v)

/-- The map `G` turns `k` times along the line `i` pushed slightly to the side and closed up far
away. -/
def Turns (G : Space → Circle) (i : Fin m) (k : ℤ) : Prop :=
  ∀ᶠ R : ℝ in atTop, ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), ∃ c : C(Circle, Circle),
    (∀ z, c z = G (pushedSquare R δ i z)) ∧ Circle.degree c = k

/-- The map `G` turns `μ` times round the line `i` high above the slab and close to the line. -/
def Winds (G : Space → Circle) (i : Fin m) (μ : ℤ) : Prop :=
  ∀ᶠ t : ℝ in atTop, ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), ∃ c : C(Circle, Circle),
    (∀ z : Circle, c z = G ((straight m 0).toFun i t + planeVec ((δ : ℂ) * z))) ∧ Circle.degree c = μ

/-- A map turns in one way only. -/
theorem Turns.unique (h : Turns G i k) (h' : Turns G i a) : k = a := by
  obtain ⟨R, hR⟩ := (h.and h').exists
  obtain ⟨δ, ⟨c, hc, rfl⟩, ⟨c', hc', rfl⟩⟩ := (hR.1.and hR.2).exists
  exact congrArg _ (ContinuousMap.ext fun z => (hc z).trans (hc' z).symm)

/-- The coordinate from a line at a point beside it. -/
theorem lineCoord_beside (i : Fin m) (t : ℝ) (w : ℂ) :
    lineCoord i ((straight m 0).toFun i t + planeVec w) = w := by
  rw [lineCoord_add_planeVec]
  simp [lineCoord, Complex.ext_iff]

/-- Close to a line the other lines are absent. -/
theorem notMem_lineTubes_of_coord (i : Fin m) {v : Space} (h0 : lineCoord i v ≠ 0)
    (h : ‖lineCoord i v‖ < 1) : v ∉ lineTubes m 0 := fun ⟨j, hj⟩ => by
  have e := norm_le_zero_iff.1 hj
  by_cases hij : i = j
  · exact h0 (hij ▸ e)
  · have hr := congrArg Complex.re e
    simp [lineCoord] at hr
    have h1 := (Complex.abs_re_le_norm (lineCoord i v)).trans_lt h
    simp only [lineCoord] at h1
    have h2 : |((j : ℕ) : ℝ) - (i : ℕ)| < 1 := by
      rwa [show ((j : ℕ) : ℝ) - (i : ℕ) = v 0 - (((i : ℕ) : ℝ) + 1) by linarith]
    have h3 := abs_lt.1 h2
    have h4 : ((j : ℕ) : ℤ) - (i : ℕ) < 1 := by exact_mod_cast h3.2
    have h5 : -1 < ((j : ℕ) : ℤ) - (i : ℕ) := by exact_mod_cast h3.1
    exact hij (Fin.ext (by omega))

/-- A point of a pushed line is off the lines. -/
theorem pushedSquare_notMem (R : ℝ) {δ : ℝ} (hδ : 0 < δ) (i : Fin m) (z : Circle) :
    pushedSquare R δ i z ∉ lineTubes m 0 := fun ⟨j, hj⟩ => by
  have e := congrArg Complex.im (norm_le_zero_iff.1 hj)
  simp [lineCoord, pushedSquare] at e
  linarith [le_max_left δ (min R (δ + 4 * R * (z : ℂ).re))]

/-- The coordinate of a pushed line from its line. -/
theorem lineCoord_pushedSquare (R δ : ℝ) (i : Fin m) (z : Circle) :
    lineCoord i (pushedSquare R δ i z) = (pushedSquare R δ i z 1 : ℝ) * Complex.I := by
  apply Complex.ext <;> simp [lineCoord, pushedSquare]

/-- The direction of a pushed line from its line is the constant `i`. -/
theorem lineDir_pushedSquare (R : ℝ) {δ : ℝ} (hδ : 0 < δ) (i : Fin m) (z : Circle) :
    lineDir i (pushedSquare R δ i z) = Circle.exp (Real.pi / 2) := by
  have hy : 0 < pushedSquare R δ i z 1 := by
    simp only [pushedSquare, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact hδ.trans_le (le_max_left _ _)
  have e : ((Circle.exp (Real.pi / 2) : Circle) : ℂ) = Complex.I := by
    rw [Circle.coe_exp]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  rw [lineDir, lineCoord_pushedSquare, ← e]
  exact Jordan.dir_ofReal_mul hy _

/-- The direction from a line winds once round it. -/
theorem winds_lineDir (i : Fin m) : Winds (lineDir i) i 1 :=
  .of_forall fun t => eventually_mem_nhdsWithin.mono fun _ hδ =>
    ⟨.id Circle, fun z => by
      rw [lineDir, lineCoord_beside, Jordan.dir_ofReal_mul hδ z]
      rfl, Circle.degree_id⟩

/-- The direction from a line is continuous off it. -/
theorem continuousOn_lineDir (i : Fin m) : ContinuousOn (lineDir i) {v | lineCoord i v ≠ 0} :=
  Jordan.continuousOn_dir.comp (continuous_lineCoord i).continuousOn fun _ hv => hv

/-- A map which agrees with a second one far out winds as that does. -/
theorem Winds.congr_far (h : Winds G i μ) {C : Set Space} (hC : IsCompact C)
    (he : ∀ v ∉ C, φ v = G v) : Winds φ i μ := by
  obtain ⟨r, hr⟩ := hC.isBounded.subset_ball 0
  filter_upwards [h, eventually_ge_atTop r] with t ht htr
  filter_upwards [ht] with δ ⟨c, hc, hk⟩
  refine ⟨c, fun z => (hc z).trans (he _ fun hm => ?_).symm, hk⟩
  have h1 := mem_ball_zero_iff.1 (hr hm)
  have h2 := PiLp.norm_apply_le ((straight m 0).toFun i t + planeVec ((δ : ℂ) * z)) (2 : Fin 3)
  rw [show ((straight m 0).toFun i t + planeVec ((δ : ℂ) * z)) 2 = t by simp [planeVec],
    Real.norm_eq_abs] at h2
  linarith [le_abs_self t]

/-- A class which a map carries to zero has no turn under what follows the map. -/
theorem turns_zero_of_diesUnder {S : Set Space} {f : Space → Space} {g : Space → Circle}
    (hg : ContinuousOn g S) (h : ∀ᶠ R : ℝ in atTop, ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      ∃ (D : Set Space) (ℓ : C(Circle, D)),
        (∀ z, (ℓ z : Space) = pushedSquare R δ i z) ∧ DiesUnder D S f (circuit ℓ)) :
    Turns (g ∘ f) i 0 := by
  filter_upwards [h] with R hR
  filter_upwards [hR] with δ ⟨D, ℓ, hℓ, Φ, hΦ, h0⟩
  let gS : C(S, Circle) := ⟨S.domRestrict g, continuousOn_iff_continuous_domRestrict.1 hg⟩
  refine ⟨gS.comp (Φ.comp ℓ), fun z => ?_, eq_zero_of_zsmul_circuit_eq_zero ?_⟩
  · show g (Φ (ℓ z)) = g (f (pushedSquare R δ i z))
    rw [hΦ, hℓ]
  · rw [← circuit_circle, ← map_circuit gS, ← map_circuit Φ, h0, map_zero]

/-- Close to a line is near the lines, for a set whose complement is compact. -/
theorem exists_column_subset (i : Fin m) {O : Set Space}
    (hl : lineTubes m 0 ⊆ O) (hc : IsCompact Oᶜ) :
    ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ v, ‖lineCoord i v‖ ≤ ρ → v ∈ O := by
  by_cases hne : (Oᶜ).Nonempty
  · obtain ⟨v₀, hv₀, hmin⟩ := hc.exists_isMinOn hne (continuous_lineCoord i).norm.continuousOn
    have hpos : 0 < ‖lineCoord i v₀‖ := (norm_nonneg _).lt_of_ne fun h => hv₀ (hl ⟨i, h.ge⟩)
    refine ⟨min ‖lineCoord i v₀‖ 1 / 2, ⟨by positivity, ?_⟩, fun v hv => not_not.1 fun hn => ?_⟩
    · linarith [min_le_right ‖lineCoord i v₀‖ 1]
    · linarith [isMinOn_iff.1 hmin v hn, min_le_left ‖lineCoord i v₀‖ 1, lt_min hpos one_pos]
  · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun v _ => not_not.1 fun hn => hne ⟨v, hn⟩⟩

/-- A line pushed slightly to the side and closed up far away runs in any set round the lines
whose complement is compact. -/
theorem exists_pushedSquare_mem (i : Fin m) {O : Set Space} (hl : lineTubes m 0 ⊆ O)
    (hc : IsCompact Oᶜ) : ∃ R₀ > (0 : ℝ), ∃ ρ ∈ Ioo 0 R₀, ∀ R, R₀ ≤ R → ∀ δ ∈ Ioc 0 ρ, ∀ z,
      pushedSquare R δ i z ∈ O \ lineTubes m 0 := by
  obtain ⟨r, hr⟩ := hc.isBounded.subset_ball 0
  obtain ⟨ρ, ⟨hρ, hρ1⟩, hcol⟩ := exists_column_subset i hl hc
  refine ⟨max r 1, lt_max_of_lt_right one_pos, ρ, ⟨hρ, hρ1.trans_le (le_max_right _ _)⟩,
    fun R hR δ hδ z => ⟨?_, pushedSquare_notMem R hδ.1 i z⟩⟩
  have hδR : δ ≤ R := by linarith [hδ.2, le_max_right r 1]
  have hr' : r ≤ R := (le_max_left _ _).trans hR
  rcases pushedSquare_cases hδ.1.le hδR (hδ.1.trans_le hδR) i z with h | h | h
  · refine hcol _ ?_
    rw [lineCoord_pushedSquare, h, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg hδ.1.le]
    exact hδ.2
  all_goals
    refine not_not.1 fun hn => ?_
    have h1 := mem_ball_zero_iff.1 (hr hn)
    have h2 := PiLp.norm_apply_le (pushedSquare R δ i z) (1 : Fin 3)
    have h3 := PiLp.norm_apply_le (pushedSquare R δ i z) (2 : Fin 3)
    simp only [Real.norm_eq_abs] at h2 h3
  · rw [h] at h2
    linarith [le_abs_self R]
  · linarith

/-- A map which is continuous near the lines and far away turns some number of times along each
line. -/
theorem exists_turns (i : Fin m) {O : Set Space} (hl : lineTubes m 0 ⊆ O) (hc : IsCompact Oᶜ)
    (hG : ContinuousOn G (O \ lineTubes m 0)) : ∃ k, Turns G i k := by
  obtain ⟨R₀, hR₀, ρ, ⟨hρ, -⟩, hmem⟩ := exists_pushedSquare_mem i hl hc
  have hps : Continuous fun q : ℝ × ℝ × Circle => pushedSquare q.1 q.2.1 i q.2.2 := by
    unfold pushedSquare
    fun_prop
  let c : ∀ R δ, R₀ ≤ R → δ ∈ Ioc 0 ρ → C(Circle, Circle) := fun R δ hR hδ =>
    ⟨fun z => G (pushedSquare R δ i z), hG.comp_continuous
      (hps.comp (by fun_prop : Continuous fun z : Circle => (R, δ, z))) (hmem R hR δ hδ)⟩
  refine ⟨Circle.degree (c R₀ ρ le_rfl ⟨hρ, le_rfl⟩), ?_⟩
  filter_upwards [eventually_ge_atTop R₀] with R hR
  filter_upwards [Ioc_mem_nhdsGT hρ] with δ hδ
  refine ⟨c R δ hR hδ, fun z => rfl, Circle.degree_eq_of_homotopic ?_⟩
  have hm : ∀ x : unitInterval × Circle, pushedSquare ((1 - (x.1 : ℝ)) * R + x.1 * R₀)
      ((1 - (x.1 : ℝ)) * δ + x.1 * ρ) i x.2 ∈ O \ lineTubes m 0 := by
    rintro ⟨⟨u, hu0, hu1⟩, z⟩
    refine hmem _ ?_ _ ⟨?_, ?_⟩ z
    · nlinarith
    · rcases hu0.eq_or_lt with h | h
      · simp [← h, hδ.1]
      · nlinarith [mul_pos h hρ, mul_nonneg (sub_nonneg.2 hu1) hδ.1.le]
    · nlinarith [hδ.2]
  exact ⟨⟨⟨fun x => G _, hG.comp_continuous (hps.comp (by fun_prop : Continuous
    fun x : unitInterval × Circle => ((1 - (x.1 : ℝ)) * R + x.1 * R₀,
      (1 - (x.1 : ℝ)) * δ + x.1 * ρ, x.2))) hm⟩,
    fun z => by simp [c], fun z => by simp [c]⟩⟩

/-- Maps which agree near the lines and far away, off the lines, turn alike. -/
theorem Turns.congr (h : Turns G i k) {O : Set Space} (hl : lineTubes m 0 ⊆ O) (hc : IsCompact Oᶜ)
    (he : EqOn φ G (O \ lineTubes m 0)) : Turns φ i k := by
  obtain ⟨R₀, -, ρ, ⟨hρ, -⟩, hmem⟩ := exists_pushedSquare_mem i hl hc
  filter_upwards [h, eventually_ge_atTop R₀] with R hR hRR₀
  filter_upwards [hR, Ioc_mem_nhdsGT hρ] with δ ⟨c, hcz, hk⟩ hδ
  exact ⟨c, fun z => (hcz z).trans (he (hmem R hRR₀ δ hδ z)).symm, hk⟩

/-- The punctured column of a line shrinks within itself onto a circle round the line. -/
theorem exists_columnHomotopy {ρ δ' : ℝ} (hδ' : δ' ∈ Ioo 0 ρ) (hρ : ρ < 1) (i : Fin m) (t₀ : ℝ) :
    ∃ q : ℝ → Space → Space, (∀ v, q 0 v = v) ∧
      (∀ v, lineCoord i v ≠ 0 →
        q 1 v = (straight m 0).toFun i t₀ + planeVec ((δ' : ℂ) * lineDir i v)) ∧
      (∀ {u : ℝ} {v : Space}, u ∈ Icc (0 : ℝ) 1 → lineCoord i v ≠ 0 → ‖lineCoord i v‖ < ρ →
        ‖lineCoord i (q u v)‖ ≤ ρ ∧ q u v ∉ lineTubes m 0) ∧
      ContinuousOn (fun p : ℝ × Space => q p.1 p.2) {p | lineCoord i p.2 ≠ 0} := by
  let q : ℝ → Space → Space := fun u v => (straight m 0).toFun i ((1 - u) * v 2 + u * t₀) +
    planeVec ((((1 - u) + u * δ' / ‖lineCoord i v‖ : ℝ) : ℂ) * lineCoord i v)
  have hq0 : ∀ v, q 0 v = v := fun v => by
    ext l
    fin_cases l <;> simp [q, planeVec, lineCoord]
  have hq1 : ∀ v, lineCoord i v ≠ 0 →
      q 1 v = (straight m 0).toFun i t₀ + planeVec ((δ' : ℂ) * lineDir i v) := fun v hv => by
    simp only [q, sub_self, zero_mul, zero_add, one_mul]
    congr 2
    rw [lineDir, Jordan.coe_dir hv]
    push_cast
    ring
  have hqO : ∀ {u : ℝ} {v : Space}, u ∈ Icc (0 : ℝ) 1 → lineCoord i v ≠ 0 →
      ‖lineCoord i v‖ < ρ → ‖lineCoord i (q u v)‖ ≤ ρ ∧ q u v ∉ lineTubes m 0 := by
    intro u v hu hv hv'
    have hn : 0 < ‖lineCoord i v‖ := norm_pos_iff.2 hv
    have hcq : ‖lineCoord i (q u v)‖ = (1 - u) * ‖lineCoord i v‖ + u * δ' := by
      rw [lineCoord_beside, norm_mul, Complex.norm_real, Real.norm_of_nonneg (add_nonneg
        (sub_nonneg.2 hu.2) (div_nonneg (mul_nonneg hu.1 hδ'.1.le) hn.le))]
      field_simp
    have hpos : 0 < (1 - u) * ‖lineCoord i v‖ + u * δ' := by
      rcases hu.1.eq_or_lt with h | h
      · simp [← h, hn]
      · nlinarith [mul_pos h hδ'.1, mul_nonneg (sub_nonneg.2 hu.2) hn.le]
    have hlt : (1 - u) * ‖lineCoord i v‖ + u * δ' ≤ ρ := by
      nlinarith [mul_le_mul_of_nonneg_left hv'.le (sub_nonneg.2 hu.2),
        mul_le_mul_of_nonneg_left hδ'.2.le hu.1]
    refine ⟨hcq.trans_le hlt, notMem_lineTubes_of_coord i (fun e => ?_) ?_⟩
    · rw [e, norm_zero] at hcq
      linarith
    · linarith
  have hqc : ContinuousOn (fun p : ℝ × Space => q p.1 p.2) {p | lineCoord i p.2 ≠ 0} := by
    have hlc : Continuous fun p : ℝ × Space => lineCoord i p.2 :=
      (continuous_lineCoord i).comp continuous_snd
    have hpl : Continuous planeVec := by
      unfold planeVec
      fun_prop
    refine (((straight m 0).smooth i).continuous.comp_continuousOn (by fun_prop)).add
      (hpl.comp_continuousOn ((Complex.continuous_ofReal.comp_continuousOn ?_).mul hlc.continuousOn))
    exact ((continuous_const.sub continuous_fst).continuousOn).add
      (((continuous_fst.mul continuous_const).continuousOn).div hlc.norm.continuousOn
        fun p hp => norm_ne_zero_iff.2 hp)
  exact ⟨q, hq0, hq1, hqO, hqc⟩

/-- Replacing a loop beside a line by one which follows it in the column of the line, and agrees
with it elsewhere, adds the number of turns of the direction times the winding round the line. -/
theorem exists_loop_comp {O : Set Space} {ρ δ' t₀ : ℝ} (hδ' : δ' ∈ Ioo 0 ρ) (hρ : ρ < 1)
    (hcol : ∀ v, ‖lineCoord i v‖ ≤ ρ → v ∈ O) (hG : ContinuousOn G (O \ lineTubes m 0))
    {p p' : Circle → Space} (hp : Continuous p) (hp' : Continuous p')
    (hne : ∀ z, lineCoord i (p z) ≠ 0) (hne' : ∀ z, lineCoord i (p' z) ≠ 0)
    (heq : ∀ z : Circle, 0 ≤ (z : ℂ).re → p' z = p z)
    (hnear : ∀ z : Circle, (z : ℂ).re ≤ 0 → ‖lineCoord i (p z)‖ < ρ ∧ ‖lineCoord i (p' z)‖ < ρ)
    {ζ : Circle} (hdir : ∀ z, lineDir i (p z) = ζ) {M D A : C(Circle, Circle)}
    (hM : ∀ z : Circle, M z = G ((straight m 0).toFun i t₀ + planeVec ((δ' : ℂ) * z)))
    (hD : ∀ z, D z = lineDir i (p' z)) (hA : ∀ z, A z = G (p z)) :
    ∃ P : C(Circle, Circle), (∀ z, P z = G (p' z)) ∧
      Circle.degree P = Circle.degree A + Circle.degree D * Circle.degree M := by
  obtain ⟨q, hq0, hq1, hqL, hqc⟩ := exists_columnHomotopy hδ' hρ i t₀
  -- the turns of the quotient along the loop
  let Q : ℝ × Circle → Circle := fun x =>
    if (x.2 : ℂ).re ≤ 0 then G (q x.1 (p' x.2)) / G (q x.1 (p x.2)) else 1
  have hcont : ∀ p₁ : Circle → Space, Continuous p₁ → (∀ z, lineCoord i (p₁ z) ≠ 0) →
      (∀ z : Circle, (z : ℂ).re ≤ 0 → ‖lineCoord i (p₁ z)‖ < ρ) →
      ContinuousOn (fun x : unitInterval × Circle => G (q x.1 (p₁ x.2))) {x | (x.2 : ℂ).re ≤ 0} := by
    intro p₁ h₁ h₀ hn
    have hpair : Continuous fun x : unitInterval × Circle => ((x.1 : ℝ), p₁ x.2) :=
      (continuous_subtype_val.comp continuous_fst).prodMk (h₁.comp continuous_snd)
    have hqx : Continuous fun x : unitInterval × Circle => q x.1 (p₁ x.2) :=
      hqc.comp_continuous hpair fun x => h₀ x.2
    exact hG.comp hqx.continuousOn fun x hx =>
      ⟨hcol _ (hqL x.1.2 (h₀ x.2) (hn x.2 hx)).1, (hqL x.1.2 (h₀ x.2) (hn x.2 hx)).2⟩
  have hQc : Continuous fun x : unitInterval × Circle => Q (x.1, x.2) := by
    refine continuous_if_le (by fun_prop) continuous_const
      ((hcont p' hp' hne' fun z hz => (hnear z hz).2).div'
        (hcont p hp hne fun z hz => (hnear z hz).1)) continuousOn_const fun x hx => ?_
    rw [heq x.2 hx.ge, div_self']
  let Q₀ : C(Circle, Circle) := ⟨fun z => Q ((0 : unitInterval), z), hQc.comp
    (continuous_const.prodMk continuous_id : Continuous fun z : Circle => ((0 : unitInterval), z))⟩
  let Q₁ : C(Circle, Circle) := ⟨fun z => Q ((1 : unitInterval), z), hQc.comp
    (continuous_const.prodMk continuous_id : Continuous fun z : Circle => ((1 : unitInterval), z))⟩
  have hQ : Circle.degree Q₀ = Circle.degree Q₁ :=
    Circle.degree_eq_of_homotopic ⟨⟨⟨fun x => Q (x.1, x.2), hQc⟩, fun z => rfl, fun z => rfl⟩⟩
  have e₁ : Q₁ = ⟨fun z => M (D z) ^ (1 : ℤ) *
      (ContinuousMap.const Circle (M ζ)) z ^ (-1 : ℤ),
      ((continuous_zpow 1).comp (M.comp D).continuous).mul
        ((continuous_zpow (-1)).comp continuous_const)⟩ := by
    ext z : 1
    simp only [Q₁, Q, ContinuousMap.coe_mk, Icc.coe_one, ContinuousMap.const_apply, zpow_one,
      zpow_neg_one, ← div_eq_mul_inv]
    rw [hD]
    split_ifs with h
    · rw [hq1 _ (hne' z), hq1 _ (hne z), hM, hM, hdir]
    · rw [heq z (not_le.1 h).le, hdir, div_self']
  let P : C(Circle, Circle) := ⟨fun z => A z ^ (1 : ℤ) * Q₀ z ^ (1 : ℤ),
    ((continuous_zpow 1).comp A.continuous).mul ((continuous_zpow 1).comp Q₀.continuous)⟩
  refine ⟨P, fun z => ?_, ?_⟩
  · simp only [P, Q₀, Q, ContinuousMap.coe_mk, Icc.coe_zero, zpow_one, hA]
    split_ifs with h
    · rw [hq0, hq0, mul_div_cancel]
    · rw [heq z (not_le.1 h).le, mul_one]
  · rw [Circle.degree_zpow_mul_zpow, hQ, e₁]
    refine (congrArg (fun x => 1 * Circle.degree A + 1 * x)
      (Circle.degree_zpow_mul_zpow (M.comp D) _ 1 (-1))).trans ?_
    rw [Circle.degree_comp, Circle.degree_const]
    ring

/-- **Turns after a germ.**  A germ for the straight tangle which turns the direction from a line
`k` times adds `k` times the winding round the line to the turns along it. -/
theorem Turns.comp {ψ : Space → Space} {W O : Set Space} (hψ : IsLineGerm (straight m 0) ψ W)
    (hl : lineTubes m 0 ⊆ O) (hc : IsCompact Oᶜ)
    (hG : ContinuousOn G (O \ lineTubes m 0)) (hk : Turns (lineDir i ∘ ψ) i k)
    (hμ : Winds G i μ) (ha : Turns G i a) : Turns (G ∘ ψ) i (a + k * μ) := by
  classical
  obtain ⟨C, hC, hCW, hid⟩ := hψ.eventually_id
  obtain ⟨r, hr⟩ := (hC.union hc).isBounded.subset_ball 0
  have hfar : ∀ v : Space, r ≤ ‖v‖ → v ∈ W ∧ v ∈ O ∧ ψ v = v := fun v hv => by
    have h : v ∉ C ∪ Oᶜ := fun h => (mem_ball_zero_iff.1 (hr h)).not_ge hv
    rw [mem_union, not_or, mem_compl_iff, not_not] at h
    exact ⟨hCW h.1, h.2, hid v h.1⟩
  obtain ⟨ρ₀, ⟨hρ₀, hρ₀1⟩, hcol⟩ := exists_column_subset i hl hc
  obtain ⟨ρ₁, ⟨hρ₁, -⟩, hcolW⟩ :=
    exists_column_subset i hψ.lines_subset hψ.isCompact_compl
  obtain ⟨t₀, ht₀⟩ := hμ.exists
  obtain ⟨δ', ⟨hδ'0, hδ'1⟩, M, hM, hMdeg⟩ :=
    (Filter.Eventually.and (p := (· ∈ Ioo 0 ρ₀)) (Ioo_mem_nhdsGT hρ₀) ht₀).exists
  filter_upwards [hk, ha, eventually_gt_atTop 0, eventually_ge_atTop r] with R hkR haR hR hRr
  -- along the segment the germ keeps close to the line
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ z ∈ {z : Circle | (z : ℂ).re ≤ 0},
      ‖lineCoord i (pushedSquare R δ i z)‖ < min ρ₀ ρ₁ ∧
        ‖lineCoord i (ψ (pushedSquare R δ i z))‖ < ρ₀ := by
    refine (isClosed_le (by fun_prop) continuous_const).isCompact.eventually_forall_of_forall_eventually
      (x₀ := (0 : ℝ)) (P := fun δ (z : Circle) =>
        ‖lineCoord i (pushedSquare R δ i z)‖ < min ρ₀ ρ₁ ∧
          ‖lineCoord i (ψ (pushedSquare R δ i z))‖ < ρ₀) fun z hz => ?_
    have h0 : lineCoord i (pushedSquare R 0 i z) = 0 := by
      rw [lineCoord_pushedSquare]
      simp only [pushedSquare, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
        zero_add]
      rw [max_eq_left ((min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos (by linarith) hz))]
      simp
    have hline : pushedSquare R 0 i z ∈ range ((straight m 0).toFun i) := by
      refine ⟨pushedSquare R 0 i z 2, ?_⟩
      have h1 := congrArg Complex.re h0
      have h2 := congrArg Complex.im h0
      simp [lineCoord] at h1 h2
      ext l
      fin_cases l <;> simp <;> linarith
    have hψ0 : lineCoord i (ψ (pushedSquare R 0 i z)) = 0 := by
      obtain ⟨t, ht⟩ := (hψ.image_line i).subset (mem_image_of_mem ψ hline)
      rw [← ht]
      simp [lineCoord, Complex.ext_iff]
    have hcq : ContinuousAt (fun q : ℝ × Circle => pushedSquare R q.1 i q.2) (0, z) :=
      (continuous_pushedSquare R i).continuousAt
    refine Eventually.and ?_ ?_
    · exact ((continuous_lineCoord i).norm.continuousAt.comp hcq).eventually
        (gt_mem_nhds (by simpa [h0] using lt_min hρ₀ hρ₁))
    · have hψc : ContinuousAt ψ (pushedSquare R 0 i z) :=
        hψ.contDiffOn.continuousOn.continuousAt (hψ.isOpen.mem_nhds
          (hψ.lines_subset ⟨i, by simp [h0]⟩))
      exact ((continuous_lineCoord i).norm.continuousAt.comp (hψc.comp_of_eq hcq rfl)).eventually
        (gt_mem_nhds (by simpa [hψ0] using hρ₀))
  filter_upwards [hkR, haR, hev.filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsGT hR]
    with δ ⟨D, hD, hDk⟩ ⟨A, hA, hAa⟩ hnear ⟨hδ0, hδR⟩
  set ps : Circle → Space := fun z => pushedSquare R δ i z with hps
  have hpsc : Continuous ps :=
    (continuous_pushedSquare R i).comp (by fun_prop : Continuous fun z : Circle => (δ, z))
  -- off the segment the germ is the identity
  have hoff : ∀ z : Circle, 0 ≤ (z : ℂ).re → ps z ∈ W ∧ ps z ∈ O ∧ ψ (ps z) = ps z := by
    intro z hz
    refine hfar _ ?_
    have h1 := PiLp.norm_apply_le (ps z) (1 : Fin 3)
    have h2 := PiLp.norm_apply_le (ps z) (2 : Fin 3)
    simp only [Real.norm_eq_abs] at h1 h2
    rcases pushedSquare_cases hδ0.le hδR.le hR i z with h | h | h
    · -- on the line of the segment the height is at the side of the square
      suffices R ≤ |ps z 2| by linarith
      simp only [hps, pushedSquare, Fin.isValue, PiLp.toLp_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero, Matrix.cons_val] at h ⊢
      have hre : (z : ℂ).re = 0 := by
        by_contra hne
        have : δ < min R (δ + 4 * R * (z : ℂ).re) :=
          lt_min hδR (by nlinarith [hz.lt_of_ne (Ne.symm hne)])
        rw [max_eq_right this.le] at h
        linarith
      have him : |(z : ℂ).im| = 1 := by
        have hn := Circle.norm_coe z
        rw [← Complex.abs_im_eq_norm.2 hre] at hn
        exact hn
      rcases abs_choice (z : ℂ).im with e | e
      · rw [show (z : ℂ).im = 1 by linarith, min_eq_left (by linarith),
          max_eq_right (by linarith), abs_of_pos hR]
      · rw [show (z : ℂ).im = -1 by linarith, min_eq_right (by linarith),
          max_eq_left (by linarith), abs_neg, abs_of_pos hR]
    · have : ps z 1 = R := h
      rw [this, abs_of_pos hR] at h1
      linarith
    · have : |ps z 2| = R := h
      linarith
  have hmemW : ∀ z, ps z ∈ W := fun z => (le_total (z : ℂ).re 0).elim
    (fun h => hcolW _ ((hnear z h).1.le.trans (min_le_right _ _))) fun h => (hoff z h).1
  have hne : ∀ z, lineCoord i (ψ (ps z)) ≠ 0 := fun z e => by
    have hmem : ψ (ps z) ∈ range ((straight m 0).toFun i) := ⟨ψ (ps z) 2, by
      have h1 := congrArg Complex.re e
      have h2 := congrArg Complex.im e
      simp [lineCoord] at h1 h2
      ext l
      fin_cases l <;> simp <;> linarith⟩
    obtain ⟨v, ⟨t, rfl⟩, hv⟩ := (hψ.image_line i).ge hmem
    have e' := hψ.injOn (hψ.lines_subset ⟨i, by simp [lineCoord, Complex.ext_iff]⟩) (hmemW z) hv
    exact pushedSquare_notMem R hδ0 i z ⟨i, by
      rw [show ps z = pushedSquare R δ i z from rfl] at e'
      rw [← e']
      simp [lineCoord, Complex.ext_iff]⟩
  have hline0 : ∀ z, lineCoord i (ps z) ≠ 0 := fun z e =>
    pushedSquare_notMem R hδ0 i z ⟨i, (norm_le_zero_iff.2 e)⟩
  obtain ⟨P, hP, hPdeg⟩ := exists_loop_comp ⟨hδ'0, hδ'1⟩ hρ₀1 hcol hG (p' := fun z => ψ (ps z))
    hpsc (hψ.contDiffOn.continuousOn.comp_continuous hpsc hmemW) hline0 hne
    (fun z hz => (hoff z hz).2.2)
    (fun z hz => ⟨(hnear z hz).1.trans_le (min_le_left _ _), (hnear z hz).2⟩)
    (lineDir_pushedSquare R hδ0 i) hM hD hA
  exact ⟨P, hP, by rw [hPdeg, hAa, hDk, hMdeg]⟩

end FiniteTypeFoundations.Slots

end
