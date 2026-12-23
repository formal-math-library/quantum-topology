/-
The sides of the faces of a tetrahedron under maps of space.
-/
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.Face
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.Orientation

/-!
# The sides of the faces of a tetrahedron

A map of the tetrahedron sends one of its faces to a strip in a plane, and an edge of this face to
the boundary of the strip.  The sign of the determinant says to which side of the plane the
tetrahedron is sent.

## Main results

* `FieldTheoryResults.Orbifold.Dual.exists_frequently_side`
-/

open Set Filter Function RibbonGraphB
open scoped Topology

noncomputable section

namespace FieldTheoryResults.Orbifold.Dual

/-- The vertices of the tetrahedron in coordinates. -/
def corner (j : Fin 4) : ℝ × ℝ × ℝ :=
  lastThree (Pi.single j 1)

/-- The coordinates of the vertices. -/
theorem bary_corner (j : Fin 4) : bary (corner j) = Pi.single j 1 :=
  bary_lastThree (by simp)

/-- The coordinates along the edges. -/
theorem rate_corner_sub (j k : Fin 4) :
    rate (corner j - corner k) = Pi.single j 1 - Pi.single k 1 := by
  have h : ∀ j, rate (corner j) = bary (corner j) - Pi.single 0 1 := fun j => by
    rw [bary, add_sub_cancel_left]
  rw [map_sub, h, h, bary_corner, bary_corner]
  abel

/-- The orientation of the edges out of a vertex of the face without the vertex `i`. -/
theorem det3_corner (i : Fin 4) (σ : Equiv.Perm (Fin 3)) :
    det3 (corner (i.succAbove (σ 1)) - corner (i.succAbove (σ 0)))
      (corner (i.succAbove (σ 2)) - corner (i.succAbove (σ 0)))
      (corner i - corner (i.succAbove (σ 0))) = (-1) ^ ((i : ℕ) + 1) * (σ.sign : ℤ) := by
  have h : ∀ (i : Fin 4) (σ : Equiv.Perm (Fin 3)) (e : Fin 4 → Fin 4 → ℤ),
      (∀ j k, e j k = if j = k then 1 else 0) →
        let f := fun j k : Fin 4 => e j k - e (i.succAbove (σ 0)) k
        let b := i.succAbove (σ 1)
        let c := i.succAbove (σ 2)
        f b 1 * (f c 2 * f i 3 - f c 3 * f i 2) - f b 2 * (f c 1 * f i 3 - f c 3 * f i 1) +
          f b 3 * (f c 1 * f i 2 - f c 2 * f i 1) = (-1) ^ ((i : ℕ) + 1) * (σ.sign : ℤ) := by
    intro i σ e he
    simp only [he]
    revert i σ
    decide
  have := congrArg (Int.cast : ℤ → ℝ) (h i σ (fun j k => if j = k then 1 else 0) fun _ _ => rfl)
  push_cast at this
  rw [← this]
  simp [det3, corner, lastThree_apply, Pi.single_apply, eq_comm]

/-- The differential within the tetrahedron. -/
theorem hasFDerivWithinAt_closedCell {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {V : Set (ℝ × ℝ × ℝ)}
    (hV : IsOpen V) (hG : ContDiffOn ℝ 1 G (closedCell ∩ V)) {z : ℝ × ℝ × ℝ}
    (hz : z ∈ closedCell ∩ V) :
    HasFDerivWithinAt G (fderivWithin ℝ G closedCell z) closedCell z :=
  ((hG.differentiableOn one_ne_zero z hz).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin _ (hV.mem_nhds hz.2))).hasFDerivWithinAt

/-- The differential within the tetrahedron is continuous. -/
theorem continuousWithinAt_fderivWithin {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {V : Set (ℝ × ℝ × ℝ)}
    (hV : IsOpen V) (hG : ContDiffOn ℝ 1 G (closedCell ∩ V)) {z : ℝ × ℝ × ℝ}
    (hz : z ∈ closedCell ∩ V) :
    ContinuousWithinAt (fderivWithin ℝ G closedCell) closedCell z :=
  (continuousWithinAt_inter (hV.mem_nhds hz.2)).1
    (((hG.continuousOn_fderivWithin (uniqueDiffOn_closedCell.inter hV) le_rfl) z hz).congr
      (fun _ hx => (fderivWithin_inter (hV.mem_nhds hx.2)).symm)
      (fderivWithin_inter (hV.mem_nhds hz.2)).symm)

/-- **The side of a face at a point**, for a map of the tetrahedron that sends the face without the
vertex `i` to the plane `1 / 2`.  The differential at a point `z` of this face says to which side of
the plane the tetrahedron is sent near inner points of the face.  The heights of these are less than
that of `z`. -/
theorem exists_frequently_of_fderivWithin {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {V : Set (ℝ × ℝ × ℝ)}
    (hV : IsOpen V) (hG : ContDiffOn ℝ 1 G (closedCell ∩ V)) {i : Fin 4} {z w n : ℝ × ℝ × ℝ}
    (hz : z ∈ closedCell ∩ V) (hi : bary z i = 0) (hwi : rate w i = 0) (hni : 0 < rate n i)
    (hw : ∀ j ≠ i, 0 < bary z j ∨ 0 < rate w j)
    (hface : ∀ z ∈ closedCell ∩ V, bary z i = 0 → (G z).1 = 1 / 2) (hζ : |(G z).2.2| = 1) {K : ℝ}
    (hK : 0 < K * (fderivWithin ℝ G closedCell z n).1)
    (hD : (G z).2.2 * (fderivWithin ℝ G closedCell z w).2.2 < 0) :
    ∃ z₁ ∈ closedCell ∩ V, bary z₁ i = 0 ∧ (∀ j ≠ i, 0 < bary z₁ j) ∧ |(G z₁).2.2| < 1 ∧
      ∃ᶠ z in 𝓝 z₁, z ∈ openCell ∧ 0 < K * ((G z).1 - 1 / 2) := by
  set D := fderivWithin ℝ G closedCell z
  set η := min |(D n).1| |(D w).2.2| / (2 * (‖n‖ + ‖w‖ + 1)) with hη
  have hm : 0 < min |(D n).1| |(D w).2.2| :=
    lt_min (abs_pos.2 fun h => by simp [h] at hK) (abs_pos.2 fun h => by simp [h] at hD)
  have hη0 : 0 < η := by positivity
  have hηn : η * ‖n‖ ≤ |(D n).1| / 2 ∧ η * ‖w‖ ≤ |(D w).2.2| / 2 := by
    have h : η * (2 * (‖n‖ + ‖w‖ + 1)) = min |(D n).1| |(D w).2.2| :=
      div_mul_cancel₀ _ (by positivity)
    have h₁ := h.trans_le (min_le_left _ _)
    have h₂ := h.trans_le (min_le_right _ _)
    constructor <;> nlinarith [mul_nonneg hη0.le (norm_nonneg n), mul_nonneg hη0.le (norm_nonneg w)]
  -- near `z` the map is close to its differential
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ x ∈ closedCell ∩ Metric.ball z r,
      x ∈ V ∧ ‖fderivWithin ℝ G closedCell x - D‖ ≤ η := by
    have hc := continuousWithinAt_fderivWithin hV hG hz
    obtain ⟨r, hr, h⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem
      (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hz.2)) (hc (Metric.closedBall_mem_nhds D hη0)))
    refine ⟨r, hr, fun x hx => ⟨(h ⟨hx.2, hx.1⟩).1, ?_⟩⟩
    rw [← dist_eq_norm]
    exact (h ⟨hx.2, hx.1⟩).2
  have hest : ∀ x ∈ closedCell ∩ Metric.ball z r, ∀ y, x + y ∈ closedCell ∩ Metric.ball z r →
      ‖G (x + y) - G x - D y‖ ≤ η * ‖y‖ := fun x hx y hy => by
    have hC := convex_closedCell.inter (convex_ball z r)
    have := hC.norm_image_sub_le_of_norm_hasFDerivWithin_le' (fun x hx =>
      (hasFDerivWithinAt_closedCell hV hG ⟨hx.1, (hball x hx).1⟩).mono inter_subset_left)
        (fun x hx => (hball x hx).2) hx hy
    rwa [add_sub_cancel_left] at this
  -- an inner point of the face
  have hlin : ∀ a b : ℝ, Continuous fun t : ℝ => a + t * b := fun a b => by fun_prop
  have hlin' : ∀ a b : ℝ × ℝ × ℝ, Continuous fun t : ℝ => a + t • b := fun a b => by fun_prop
  obtain ⟨κ, hκ₁, hκ₂, hκ₃, hκ⟩ : ∃ κ : ℝ, (∀ j ≠ i, 0 < bary (z + κ • w) j) ∧
      z + κ • w ∈ Metric.ball z r ∧ 0 + κ * |(D w).2.2| < 1 ∧ 0 < κ := by
    have h₁ : ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ j ≠ i, 0 < bary (z + κ • w) j := by
      refine eventually_all.2 fun j => eventually_all.2 fun hj => ?_
      simp only [bary_add_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases hw j hj with h | h
      · exact mem_nhdsWithin_of_mem_nhds
          ((hlin _ _).continuousAt.eventually_const_lt (by simpa using h))
      · filter_upwards [self_mem_nhdsWithin] with κ hκ
        exact add_pos_of_nonneg_of_pos (hz.1 j) (mul_pos hκ h)
    have h₂ : ∀ᶠ κ : ℝ in 𝓝[>] 0, z + κ • w ∈ Metric.ball z r := mem_nhdsWithin_of_mem_nhds
      ((hlin' z w).continuousAt.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds z hr))
    have h₃ : ∀ᶠ κ : ℝ in 𝓝[>] 0, 0 + κ * |(D w).2.2| < 1 := mem_nhdsWithin_of_mem_nhds
      ((hlin _ _).continuousAt.eventually_lt_const (by simp))
    exact (h₁.and (h₂.and (h₃.and self_mem_nhdsWithin))).exists
  have hi₁ : bary (z + κ • w) i = 0 := by simp [bary_add_smul, hi, hwi]
  have hz₁ : z + κ • w ∈ closedCell ∩ Metric.ball z r := ⟨fun j => by
    by_cases h : j = i
    · rw [h, hi₁]
    · exact (hκ₁ j h).le, hκ₂⟩
  have hz₁V : z + κ • w ∈ closedCell ∩ V := ⟨hz₁.1, (hball _ hz₁).1⟩
  refine ⟨z + κ • w, hz₁V, hi₁, hκ₁, ?_, ?_⟩
  · have h := (norm_snd_le _).trans ((norm_snd_le _).trans
      (hest z ⟨hz.1, Metric.mem_ball_self hr⟩ _ hz₁))
    rw [map_smul, norm_smul, Real.norm_of_nonneg hκ.le, Real.norm_eq_abs] at h
    simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul] at h
    set g := (G (z + κ • w)).2.2
    set ζ := (G z).2.2
    set β := (D w).2.2
    have h₁ : |β| = -(ζ * β) := by rw [← abs_of_neg hD, abs_mul, hζ, one_mul]
    have h₂ : ζ * g = 1 - κ * |β| + ζ * (g - ζ - κ * β) := by
      have : ζ * ζ = 1 := by rw [← abs_mul_abs_self, hζ, one_mul]
      rw [h₁]
      linear_combination this
    have h₃ : |ζ * (g - ζ - κ * β)| ≤ κ * (|β| / 2) := by
      rw [abs_mul, hζ, one_mul]
      exact h.trans (by nlinarith [hηn.2])
    have h₄ : 0 < κ * |β| := mul_pos hκ (hm.trans_le (min_le_right _ _))
    rw [← one_mul |g|, ← hζ, ← abs_mul, h₂, hζ, abs_lt]
    constructor <;> linarith [(abs_le.1 h₃).1, (abs_le.1 h₃).2]
  · have hlim : Tendsto (fun t : ℝ => z + κ • w + t • n) (𝓝[>] 0) (𝓝 (z + κ • w)) := by
      simpa using (hlin' (z + κ • w) n).continuousWithinAt.tendsto (x := (0 : ℝ)) (s := Ioi 0)
    refine hlim.frequently (Eventually.frequently ?_)
    have h₁ : ∀ᶠ t : ℝ in 𝓝[>] 0, z + κ • w + t • n ∈ openCell := by
      refine eventually_all.2 fun j => ?_
      simp only [bary_add_smul (z + κ • w), Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases h : j = i
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [h, hi₁, zero_add]
        exact mul_pos ht hni
      · exact mem_nhdsWithin_of_mem_nhds
          ((hlin _ _).continuousAt.eventually_const_lt (by simpa using hκ₁ j h))
    filter_upwards [h₁, hlim (Metric.isOpen_ball.mem_nhds hκ₂), self_mem_nhdsWithin] with t h₁ h₂ ht
    have ht : 0 < t := ht
    have h := (norm_fst_le _).trans (hest _ hz₁ _ ⟨openCell_subset h₁, h₂⟩)
    rw [map_smul, norm_smul, Real.norm_of_nonneg ht.le, Real.norm_eq_abs] at h
    simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul, hface _ hz₁V hi₁] at h
    refine ⟨h₁, ?_⟩
    set g := (G (z + κ • w + t • n)).1
    set d := (D n).1
    have h₃ : |K| * |d| = K * d := by rw [← abs_mul, abs_of_pos hK]
    have h₄ : |K * (g - 1 / 2 - t * d)| ≤ t * (K * d / 2) := by
      rw [abs_mul, ← h₃]
      exact (mul_le_mul_of_nonneg_left h (abs_nonneg K)).trans (by
        nlinarith [mul_nonneg (abs_nonneg K) ht.le, hηn.1])
    nlinarith [(abs_le.1 h₄).1, mul_pos ht hK]

/-- **The side of a face**, for a map of the tetrahedron.  The face without the vertex `i` is sent
to the plane `1 / 2`, to heights between `-1` and `1`, and its edge from `σ 0` to `σ 1` to the
height `ζ` at the end.  Near an inner point of the face the tetrahedron is sent to one side of the
plane. -/
theorem exists_frequently_side {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {V : Set (ℝ × ℝ × ℝ)} (hV : IsOpen V)
    (hG : ContDiffOn ℝ 1 G (closedCell ∩ V)) {ε : ℝ}
    (hε : ∀ z ∈ closedCell ∩ V, 0 < ε * (fderivWithin ℝ G closedCell z).det)
    (i : Fin 4) (σ : Equiv.Perm (Fin 3)) {u ζ τ₁ : ℝ} (hζ : |ζ| = 1) (hτ : τ₁ ∈ Ioo (0 : ℝ) 1)
    (hline : ∀ τ ∈ Icc 0 τ₁, corner (i.succAbove (σ 0)) +
      τ • (corner (i.succAbove (σ 1)) - corner (i.succAbove (σ 0))) ∈ V)
    (hface : ∀ z ∈ closedCell ∩ V, bary z i = 0 → (G z).1 = 1 / 2 ∧ |(G z).2.2| ≤ 1 ∧
      (bary z (i.succAbove (σ 2)) = 0 → (G z).2.2 = ζ))
    (hend : u * (G (corner (i.succAbove (σ 0)) +
      τ₁ • (corner (i.succAbove (σ 1)) - corner (i.succAbove (σ 0))))).2.1 <
        u * (G (corner (i.succAbove (σ 0)))).2.1) :
    ∃ z₁ ∈ closedCell ∩ V, bary z₁ i = 0 ∧ (∀ j ≠ i, 0 < bary z₁ j) ∧ |(G z₁).2.2| < 1 ∧
      ∃ᶠ z in 𝓝 z₁, z ∈ openCell ∧
        0 < (-1) ^ ((i : ℕ) + 1) * (σ.sign : ℤ) * ε * u * ζ * ((G z).1 - 1 / 2) := by
  set q := corner (i.succAbove (σ 0)) with hq
  set v := corner (i.succAbove (σ 1)) - q with hv
  set w := corner (i.succAbove (σ 2)) - q with hw
  set n := corner i - q with hn
  have hne : ∀ j, i.succAbove j ≠ i := fun j => i.succAbove_ne j
  have hb : ∀ (p : ℝ × ℝ × ℝ) (α β γ : ℝ), p = q + α • v + β • w + γ • n →
      bary p i = γ ∧ ∀ k, bary p (i.succAbove (σ k)) = ![1 - α - β - γ, α, β] k := by
    rintro _ α β γ rfl
    rw [bary_add_smul, bary_add_smul, bary_add_smul, hv, hw, hn, hq, bary_corner, rate_corner_sub,
      rate_corner_sub, rate_corner_sub]
    constructor
    · simp [(hne _).symm]
    · intro k
      fin_cases k <;> simp [σ.injective.eq_iff, hne]
      ring
  have hmem : ∀ (p : ℝ × ℝ × ℝ) (α β γ : ℝ), p = q + α • v + β • w + γ • n →
      0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ ≤ 1 → p ∈ closedCell := by
    intro p α β γ hp hα hβ hγ h j
    rcases i.eq_self_or_eq_succAbove j with rfl | ⟨k, rfl⟩
    · rwa [(hb p α β γ hp).1]
    · obtain ⟨k, rfl⟩ := σ.surjective k
      rw [(hb p α β γ hp).2]
      fin_cases k <;> simp <;> linarith
  have hl : ∀ τ ∈ Icc 0 τ₁, q + τ • v ∈ closedCell ∩ V := fun τ h =>
    ⟨hmem _ τ 0 0 (by simp) h.1 le_rfl le_rfl (by linarith [h.2, hτ.2]), hline τ h⟩
  have hlc : Continuous fun τ : ℝ => q + τ • v := by fun_prop
  -- a point of the edge at which the image moves away
  obtain ⟨τ₀, hτ₀, h₀⟩ := exists_hasDerivAt_eq_slope (fun τ => u * (G (q + τ • v)).2.1)
    (fun τ => u * (fderivWithin ℝ G closedCell (q + τ • v) v).2.1) hτ.1
    (continuousOn_const.mul (continuous_snd.fst.comp_continuousOn
      (hG.continuousOn.comp hlc.continuousOn hl))) (fun τ h => by
    have hline' : HasDerivAt (fun τ : ℝ => q + τ • v) v τ := by
      simpa using ((hasDerivAt_id τ).smul_const v).const_add q
    have := (hasFDerivWithinAt_closedCell hV hG (hl τ ⟨h.1.le, h.2.le⟩)).comp_hasDerivAt τ hline'
      (eventually_of_mem (Ioo_mem_nhds h.1 h.2) fun τ' h' => (hl τ' ⟨h'.1.le, h'.2.le⟩).1)
    exact (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt τ this).const_mul u)
  set z₀ := q + τ₀ • v with hz₀
  have hz₀V : z₀ ∈ closedCell ∩ V := hl τ₀ ⟨hτ₀.1.le, hτ₀.2.le⟩
  set D := fderivWithin ℝ G closedCell z₀ with hD
  have hp : u * (D v).2.1 < 0 := by
    rw [h₀]
    refine div_neg_of_neg_of_pos ?_ (by linarith [hτ.1])
    simpa using hend
  -- the differential along the face
  set F : Set (ℝ × ℝ × ℝ) := {z | z ∈ closedCell ∧ bary z i = 0} with hF
  have hFV : ∀ᶠ z in 𝓝[F] z₀, z ∈ closedCell ∩ V ∧ bary z i = 0 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hz₀V.2)]
      with z h h' using ⟨⟨h.1, h'⟩, h.2⟩
  have hcone : ∀ a b : ℝ, 0 ≤ b → a • v + b • w ∈ posTangentConeAt F z₀ := fun a b hb' => by
    refine mem_posTangentConeAt_of_frequently_mem (Eventually.frequently ?_)
    have h₁ : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < τ₀ + t * a := mem_nhdsWithin_of_mem_nhds
      ((continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually_const_lt
        (by simpa using hτ₀.1))
    have h₂ : ∀ᶠ t : ℝ in 𝓝[>] 0, τ₀ + t * a + t * b < 1 := mem_nhdsWithin_of_mem_nhds
      (((continuous_const.add (continuous_id.mul continuous_const)).add
        (continuous_id.mul continuous_const)).continuousAt.eventually_lt_const
          (by simpa using hτ₀.2.trans hτ.2))
    filter_upwards [h₁, h₂, self_mem_nhdsWithin] with t h₁ h₂ ht
    have e : z₀ + t • (a • v + b • w) = q + (τ₀ + t * a) • v + (t * b) • w + (0 : ℝ) • n := by
      rw [hz₀]
      module
    have ht : 0 < t := ht
    exact ⟨hmem _ _ _ _ e h₁.le (by positivity) le_rfl (by linarith), (hb _ _ _ _ e).1⟩
  have hDF := (hasFDerivWithinAt_closedCell hV hG hz₀V).mono
    (show F ⊆ closedCell from fun z h => h.1)
  have hz₀F : bary z₀ i = 0 ∧ bary z₀ (i.succAbove (σ 2)) = 0 :=
    ⟨(hb z₀ τ₀ 0 0 (by simp [hz₀])).1, (hb z₀ τ₀ 0 0 (by simp [hz₀])).2 2⟩
  have hfst : ∀ a b : ℝ, 0 ≤ b → (D (a • v + b • w)).1 = 0 := fun a b hb => by
    have h := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasFDerivWithinAt z₀ hDF
    have e : ∀ᶠ z in 𝓝[F] z₀, (G z).1 = (G z₀).1 := by
      filter_upwards [hFV] with z hz
      rw [(hface z hz.1 hz.2).1, (hface z₀ hz₀V hz₀F.1).1]
    have h₁ : IsLocalMaxOn (fun z => (G z).1) F z₀ := e.mono fun z h => h.le
    have h₂ : IsLocalMinOn (fun z => (G z).1) F z₀ := e.mono fun z h => h.ge
    exact le_antisymm (h₁.hasFDerivWithinAt_nonpos h (hcone a b hb))
      (h₂.hasFDerivWithinAt_nonneg h (hcone a b hb))
  have hthd : ∀ a b : ℝ, 0 ≤ b → ζ * (D (a • v + b • w)).2.2 ≤ 0 := fun a b hb => by
    have h := (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasFDerivWithinAt z₀ hDF).const_mul ζ
    have h₁ : IsLocalMaxOn (fun z => ζ * (G z).2.2) F z₀ := by
      filter_upwards [hFV] with z hz
      rw [(hface z₀ hz₀V hz₀F.1).2.2 hz₀F.2, ← abs_mul_abs_self ζ, hζ, one_mul]
      exact (le_abs_self _).trans (by
        rw [abs_mul, hζ, one_mul]
        exact (hface z hz.1 hz.2).2.1)
    exact h₁.hasFDerivWithinAt_nonpos h (hcone a b hb)
  have hζ0 : ζ ≠ 0 := fun h => by simp [h] at hζ
  have hv₁ : (D v).1 = 0 := by simpa using hfst 1 0 le_rfl
  have hw₁ : (D w).1 = 0 := by simpa using hfst 0 1 zero_le_one
  have hv₃ : (D v).2.2 = 0 := by
    have h₁ := hthd 1 0 le_rfl
    have h₂ := hthd (-1) 0 le_rfl
    simp only [one_smul, zero_smul, add_zero, neg_smul, map_neg, Prod.snd_neg, mul_neg] at h₁ h₂
    exact (mul_eq_zero.1 (le_antisymm h₁ (by linarith))).resolve_left hζ0
  have hw₃ : ζ * (D w).2.2 ≤ 0 := by simpa using hthd 0 1 zero_le_one
  -- the side of the fourth vertex
  set δ : ℝ := (-1) ^ ((i : ℕ) + 1) * (σ.sign : ℤ) with hδ
  have hdet : (D v).2.1 * (D n).1 * (D w).2.2 = D.det * δ := by
    rw [hδ, ← det3_corner, clm_det_eq_det3, ← det3_map, det3, hv₁, hw₁, hv₃]
    ring
  have hδ2 : δ * δ = 1 := by
    rw [hδ, mul_mul_mul_comm, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    exact_mod_cast Int.units_coe_mul_self σ.sign
  have hKd : 0 < δ * ε * u * ζ * (D n).1 ∧ ζ * (D w).2.2 < 0 := by
    have h₁ : 0 < (δ * ε * u * ζ * (D n).1) * ((u * (D v).2.1) * (ζ * (D w).2.2)) := by
      have : (δ * ε * u * ζ * (D n).1) * ((u * (D v).2.1) * (ζ * (D w).2.2)) =
          (δ * δ) * (u * ζ) ^ 2 * (ε * D.det) := by linear_combination δ * ε * u ^ 2 * ζ ^ 2 * hdet
      rw [this, hδ2, one_mul]
      refine mul_pos (pow_pos ?_ 2 |>.trans_eq (sq_abs _)) (hε z₀ hz₀V)
      exact abs_pos.2 (mul_ne_zero (fun h => by simp [h] at hp) hζ0)
    have h₂ : ζ * (D w).2.2 < 0 := lt_of_le_of_ne hw₃ fun h => by simp [h] at h₁
    exact ⟨pos_of_mul_pos_left h₁ (mul_pos_of_neg_of_neg hp h₂).le, h₂⟩
  have hz₀3 : (G z₀).2.2 = ζ := (hface z₀ hz₀V hz₀F.1).2.2 hz₀F.2
  refine exists_frequently_of_fderivWithin hV hG hz₀V hz₀F.1 (w := w) (n := n) ?_ ?_
    (fun j hj => ?_) (fun z hz hi => (hface z hz hi).1) (by rw [hz₀3, hζ]) hKd.1
    (by rw [hz₀3]; exact hKd.2)
  · rw [hw, hq, rate_corner_sub]
    simp [(hne _).symm]
  · rw [hn, hq, rate_corner_sub]
    simp [(hne _).symm]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    obtain ⟨k, rfl⟩ := σ.surjective k
    rw [(hb z₀ τ₀ 0 0 (by simp [hz₀])).2 k, hw, hq, rate_corner_sub]
    fin_cases k
    · exact .inl (by simpa using hτ₀.2.trans hτ.2)
    · exact .inl (by simpa using hτ₀.1)
    · exact .inr (by simp [σ.injective.eq_iff])

end FieldTheoryResults.Orbifold.Dual
