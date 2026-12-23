/-
The standard handlebodies are compact manifolds whose boundary contains the standard surfaces.
-/
import Canon.FiniteTypeFoundations.Cobordism.Surface
import Canon.Lemmas.FiniteTypeFoundations.StandardSurface
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.MonotoneSublevel
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The topology of the standard handlebodies

Away from the tubes `V_g` is the box `[-1, 1]² × [-2, 0]`.  Near a solid tube it is where the
larger of the depth below the top face and of `(1/12)² - coreDistSq` is not negative, and this
function increases in the direction which shrinks the tube and, at its feet, points downwards.

## Main results

* `FiniteTypeFoundations.isCompact_standardHandlebody`.
* `FiniteTypeFoundations.isTopologicalManifold_standardHandlebody`: it is a 3-manifold.
* `FiniteTypeFoundations.standardSurface_subset_boundary`: `F_g` lies in its boundary.
-/

open Set Filter Topology TopManifold

noncomputable section

namespace FiniteTypeFoundations

variable {g : ℕ}

/-- A function with a positive derivative along a vector at a point increases along it nearby. -/
theorem exists_increasing_near {f : Space → ℝ} {p v : Space} {d : ℝ} (hf : ContDiffAt ℝ 1 f p)
    (hd : HasDerivAt (fun t : ℝ => f (p + t • v)) d 0) (hpos : 0 < d) :
    ∃ U : Set Space, IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ U, ∀ t : ℝ, 0 < t → q + t • v ∈ U → f q < f (q + t • v) := by
  have hs := hf.hasStrictFDerivAt one_ne_zero
  set L := fderiv ℝ f p
  have hline : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hL : L v = d := by
    have hL' : HasFDerivAt f L (p + (0 : ℝ) • v) := by simpa using hs.hasFDerivAt
    exact (hL'.comp_hasDerivAt 0 hline).unique hd
  have hv : 0 < ‖v‖ := norm_pos_iff.2 fun e => by simp [e] at hL; linarith
  have hev := (hs.isLittleO).bound (show (0 : ℝ) < d / (2 * ‖v‖) by positivity)
  obtain ⟨A, B, hA, hpA, hB, hpB, hAB⟩ := mem_nhds_prod_iff'.1 hev
  refine ⟨A ∩ B, hA.inter hB, ⟨hpA, hpB⟩, fun q hq t ht hqt => ?_⟩
  have h : ‖f (q + t • v) - f q - L (q + t • v - q)‖ ≤
      d / (2 * ‖v‖) * ‖q + t • v - q‖ := hAB (Set.mk_mem_prod hqt.1 hq.2)
  rw [add_sub_cancel_left, map_smul, hL, norm_smul, Real.norm_of_nonneg ht.le, smul_eq_mul,
    Real.norm_eq_abs, show d / (2 * ‖v‖) * (t * ‖v‖) = t * d / 2 by field_simp] at h
  nlinarith [(abs_le.1 h).1]

/-- The direction which shrinks the tube `i` at `p`, tilted downwards by `δ`. -/
def shrinkVector (i : Fin g) (δ : ℝ) (p : Space) : Space :=
  !₂[-(2 / ((g : ℝ) + 1) * ((√(handleCoord g i p ^ 2 + p 2 ^ 2) - 1 / 4) * handleCoord g i p /
      √(handleCoord g i p ^ 2 + p 2 ^ 2))), -p 1,
    -((√(handleCoord g i p ^ 2 + p 2 ^ 2) - 1 / 4) * p 2 /
      √(handleCoord g i p ^ 2 + p 2 ^ 2)) - δ]

/-- Along that direction the distance from the core decreases, where the tilt does not matter. -/
theorem hasDerivAt_coreDistSq (i : Fin g) {δ : ℝ} {p : Space}
    (hR : 0 < √(handleCoord g i p ^ 2 + p 2 ^ 2)) (hδ : δ * p 2 = 0) :
    HasDerivAt (fun t : ℝ => coreDistSq g i (p + t • shrinkVector i δ p))
      (-2 * coreDistSq g i p) 0 := by
  set R := √(handleCoord g i p ^ 2 + p 2 ^ 2) with hRdef
  set X := handleCoord g i p with hX
  set c₀ := -((R - 1 / 4) * X / R) with hc₀
  set c₂ := -((R - 1 / 4) * p 2 / R) - δ with hc₂
  have hpt : ∀ t : ℝ, coreDistSq g i (p + t • shrinkVector i δ p) =
      (√((X + t * c₀) ^ 2 + (p 2 + t * c₂) ^ 2) - 1 / 4) ^ 2 + (p 1 + t * -p 1) ^ 2 := by
    intro t
    have : ((g : ℝ) + 1) ≠ 0 := by positivity
    have e0 : shrinkVector i δ p 0 = -(2 / ((g : ℝ) + 1) * ((R - 1 / 4) * X / R)) := rfl
    have e1 : handleCoord g i (p + t • shrinkVector i δ p) =
        X + ((g : ℝ) + 1) / 2 * (t * shrinkVector i δ p 0) := by
      simp only [hX, handleCoord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have e : handleCoord g i (p + t • shrinkVector i δ p) = X + t * c₀ := by
      rw [e1, e0, hc₀]
      field_simp
    rw [coreDistSq, e]
    rfl
  simp only [funext hpt]
  have hR2 : R ^ 2 = X ^ 2 + p 2 ^ 2 := Real.sq_sqrt (by positivity)
  have l : ∀ a b : ℝ, HasDerivAt (fun t : ℝ => a + t * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have h1 := ((l X c₀).pow 2).add ((l (p 2) c₂).pow 2)
  have hne : (X + 0 * c₀) ^ 2 + (p 2 + 0 * c₂) ^ 2 ≠ 0 := by
    simp only [zero_mul, add_zero, ← hR2]; positivity
  have h3 := (((h1.sqrt hne).sub_const (1 / 4)).pow 2).add ((l (p 1) (-p 1)).pow 2)
  refine h3.congr_deriv ?_
  simp only [Pi.add_apply, Pi.pow_apply, zero_mul, add_zero, Nat.cast_ofNat]
  rw [← hRdef, coreDistSq, ← hX, ← hRdef, hc₀, hc₂]
  have hδ' : δ * p 2 = 0 := hδ
  field_simp
  linear_combination (16 * (R - 1 / 4) ^ 2) * hR2 - 16 * R * (R - 1 / 4) * hδ'

/-- The distance from the core is differentiable away from the axis. -/
theorem contDiffAt_coreDistSq (i : Fin g) {p : Space}
    (hR : 0 < √(handleCoord g i p ^ 2 + p 2 ^ 2)) :
    ContDiffAt ℝ 1 (fun q => (1 / 12) ^ 2 - coreDistSq g i q) p := by
  have h : ∀ l : Fin 3, ContDiffAt ℝ 1 (fun q : Space => q l) p := fun l =>
    (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.contDiffAt
  have hc : ContDiffAt ℝ 1 (handleCoord g i) p :=
    (contDiffAt_const.mul ((h 0).add contDiffAt_const)).sub contDiffAt_const
  exact contDiffAt_const.sub ((((hc.pow 2).add ((h 2).pow 2)).sqrt
    (Real.sqrt_pos.1 hR).ne' |>.sub contDiffAt_const).pow 2 |>.add ((h 1).pow 2))

/-- The box below the square. -/
def lowerBox : Set Space :=
  {q | |q 0| ≤ 1 ∧ |q 1| ≤ 1 ∧ q 2 ∈ Icc (-2) 0}

/-- The interior of the box. -/
def lowerBoxInterior : Set Space :=
  {q | |q 0| < 1 ∧ |q 1| < 1 ∧ q 2 ∈ Ioo (-2) 0}

theorem isOpen_lowerBoxInterior : IsOpen lowerBoxInterior :=
  (isOpen_lt (EuclideanSpace.proj (0 : Fin 3)).continuous.abs continuous_const).and
    ((isOpen_lt (EuclideanSpace.proj (1 : Fin 3)).continuous.abs continuous_const).and
      (isOpen_Ioo.preimage (EuclideanSpace.proj (2 : Fin 3)).continuous))

theorem isClosed_lowerBox : IsClosed lowerBox :=
  (isClosed_le (EuclideanSpace.proj (0 : Fin 3)).continuous.abs continuous_const).and
    ((isClosed_le (EuclideanSpace.proj (1 : Fin 3)).continuous.abs continuous_const).and
      (isClosed_Icc.preimage (EuclideanSpace.proj (2 : Fin 3)).continuous))

theorem convex_lowerBox : Convex ℝ lowerBox := by
  intro v hv w hw a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    nlinarith [hv.1, hw.1]
  · refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    nlinarith [hv.2.1, hw.2.1]
  · nlinarith [hv.2.2.1, hw.2.2.1]
  · nlinarith [hv.2.2.2, hw.2.2.2]

theorem isBounded_lowerBox : Bornology.IsBounded lowerBox := by
  refine (Metric.isBounded_closedBall (x := 0) (r := 3)).subset fun w hw => ?_
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num),
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [hw.1, hw.2.1, hw.2.2.1, hw.2.2.2, sq_abs (w 0), sq_abs (w 1), abs_nonneg (w 0),
    abs_nonneg (w 1)]

/-- `V_g` is closed. -/
theorem isClosed_standardHandlebody (g : ℕ) : IsClosed (standardHandlebody g) := by
  have e : standardHandlebody g = {q : Space | |q 0| ≤ 1} ∩ {q | |q 1| ≤ 1} ∩
      ({q | q 2 ∈ Icc (-2) 0} ∪
        {q | 0 ≤ q 2} ∩ ⋃ i, {q | coreDistSq g i q ≤ (1 / 12) ^ 2}) := by
    ext q
    simp only [standardHandlebody, mem_inter_iff, mem_union, mem_iUnion, mem_ofPred_eq, and_assoc]
  rw [e]
  exact ((isClosed_le (EuclideanSpace.proj (0 : Fin 3)).continuous.abs continuous_const).inter
    (isClosed_le (EuclideanSpace.proj (1 : Fin 3)).continuous.abs continuous_const)).inter
    ((isClosed_Icc.preimage (EuclideanSpace.proj (2 : Fin 3)).continuous).union
      ((isClosed_le continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous).inter
        (isClosed_iUnion_of_finite fun i => isClosed_le (continuous_coreDistSq i) continuous_const)))

/-- `V_g` is compact. -/
theorem isCompact_standardHandlebody (g : ℕ) : IsCompact (standardHandlebody g) := by
  refine (isCompact_closedBall (0 : Space) 3).of_isClosed_subset (isClosed_standardHandlebody g)
    fun q hq => ?_
  obtain ⟨h0, h1, h⟩ := hq
  have hz : |q 2| ≤ 2 := by
    rcases h with h | ⟨-, i, hi⟩
    · exact abs_le.2 ⟨h.1, by linarith [h.2]⟩
    · exact ((Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))).trans
        (bounds_of_coreDistSq_le hi).2.1).trans (by norm_num)
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num),
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs]
  nlinarith [abs_nonneg (q 0), abs_nonneg (q 1), abs_nonneg (q 2)]

instance compactSpace_standardHandlebody (g : ℕ) : CompactSpace (standardHandlebody g) :=
  isCompact_iff_compactSpace.1 (isCompact_standardHandlebody g)

/-- Near a solid tube a point has a chart, and is a boundary point if it is on `F_g`. -/
theorem exists_chart_near_tube {p : standardHandlebody g} (i : Fin g)
    (hz : 0 ≤ (p : Space) 2) (hi : coreDistSq g i p ≤ (1 / 12) ^ 2) :
    ∃ Φ : OpenPartialHomeomorph (standardHandlebody g) (EuclideanHalfSpace 3), p ∈ Φ.source ∧
      ((p : Space) ∈ standardSurface g → (Φ p).1 0 = 0) := by
  set U₀ : Set Space := {q | |handleCoord g i q| < 1 / 2 ∧ |q 0| < 1 ∧ |q 1| < 1 ∧ -2 < q 2}
  have hU₀ : IsOpen U₀ :=
    (isOpen_lt (continuous_handleCoord i).abs continuous_const).and
      ((isOpen_lt (EuclideanSpace.proj (0 : Fin 3)).continuous.abs continuous_const).and
        ((isOpen_lt (EuclideanSpace.proj (1 : Fin 3)).continuous.abs continuous_const).and
          (isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous)))
  have hpX := abs_handleCoord_le_of_coreDistSq_le hi
  obtain ⟨hR1, -, hy⟩ := bounds_of_coreDistSq_le hi
  have hpU₀ : (p : Space) ∈ U₀ :=
    ⟨by linarith, abs_zero_lt_one (i := i) (by linarith), by linarith, by linarith⟩
  have hS : ∀ q ∈ U₀, q ∈ standardHandlebody g ↔
      0 ≤ max (-q 2) ((1 / 12) ^ 2 - coreDistSq g i q) := by
    rintro q ⟨hX, h0, h1, h2⟩
    rw [le_max_iff, neg_nonneg, sub_nonneg]
    constructor
    · rintro ⟨-, -, h | ⟨-, j, hj⟩⟩
      · exact Or.inl h.2
      · rcases eq_or_ne j i with rfl | hji
        · exact Or.inr hj
        · exact absurd hj (not_le.2 (lt_coreDistSq_of_ne hji hX))
    · rintro (h | h)
      · exact ⟨h0.le, h1.le, Or.inl ⟨h2.le, h⟩⟩
      · refine ⟨h0.le, h1.le, ?_⟩
        rcases le_total 0 (q 2) with h' | h'
        · exact Or.inr ⟨h', i, h⟩
        · exact Or.inl ⟨h2.le, h'⟩
  have hhc : Continuous fun q : Space => max (-q 2) ((1 / 12) ^ 2 - coreDistSq g i q) :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.neg.max
      (continuous_const.sub (continuous_coreDistSq i))
  by_cases hpos : 0 < max (-(p : Space) 2) ((1 / 12) ^ 2 - coreDistSq g i p)
  · have hn : standardHandlebody g ∈ 𝓝 (p : Space) := by
      filter_upwards [hU₀.mem_nhds hpU₀, (isOpen_lt continuous_const hhc).mem_nhds hpos]
        with q hq hq' using (hS q hq).2 (le_of_lt hq')
    obtain ⟨Φ, hΦ⟩ := TopManifold.exists_chart_of_mem_nhds finrank_euclideanSpace_fin hn
    refine ⟨Φ.trans (EuclideanHalfSpace.expChart 3),
      by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hΦ, mem_univ _⟩, fun hF => ?_⟩
    exfalso
    obtain ⟨-, -, h2, hF⟩ := hF
    have hc : (1 / 12) ^ 2 ≤ coreDistSq g i p := by
      rcases hF with ⟨-, h⟩ | ⟨j, hj⟩
      · exact h i
      · rcases eq_or_ne j i with rfl | hji
        · exact hj.ge
        · exact absurd hj (lt_coreDistSq_of_ne hji hpU₀.1).ne'
    exact absurd hpos (not_lt.2 (max_le (by linarith) (by linarith)))
  have h0 : max (-(p : Space) 2) ((1 / 12) ^ 2 - coreDistSq g i p) = 0 :=
    le_antisymm (not_lt.1 hpos) ((hS p hpU₀).1 p.2)
  have hc : coreDistSq g i p = (1 / 12) ^ 2 :=
    le_antisymm hi (by linarith [(le_max_right _ _).trans h0.le])
  set v := shrinkVector i (if (p : Space) 2 = 0 then 1 else 0) p with hv
  have hR : 0 < √(handleCoord g i p ^ 2 + (p : Space) 2 ^ 2) := by linarith
  obtain ⟨U₁, hU₁, hpU₁, hmono⟩ := exists_increasing_near (contDiffAt_coreDistSq i hR)
    ((hasDerivAt_coreDistSq i hR (δ := if (p : Space) 2 = 0 then 1 else 0)
      (by split <;> simp [*])).const_sub _) (by rw [hc]; norm_num)
  have hv0 : v ≠ 0 := fun e => by
    have := hmono p hpU₁ 1 one_pos (by rw [← hv, e, smul_zero, add_zero]; exact hpU₁)
    rw [← hv, e, smul_zero, add_zero] at this
    exact lt_irrefl _ this
  by_cases hp2 : (p : Space) 2 = 0
  · -- at a foot both functions increase
    have hv2 : v 2 = -1 := by simp [hv, shrinkVector, hp2]
    obtain ⟨Φ, hΦ, hΦ0⟩ := exists_halfSpaceChart_of_increasing (p := p) finrank_euclideanSpace_fin
      hv0 hhc (hU₁.inter hU₀) ⟨hpU₁, hpU₀⟩ (fun q hq t ht hqt => max_lt_max
        (by rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv2]; linarith)
        (hmono q hq.1 t ht hqt.1))
      (fun q hq => hS q hq.2) h0
    exact ⟨Φ, hΦ, fun _ => hΦ0⟩
  · have hp2' : 0 < (p : Space) 2 := lt_of_le_of_ne hz (Ne.symm hp2)
    have hU₂ : IsOpen {q : Space | 0 < q 2} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous
    obtain ⟨Φ, hΦ, hΦ0⟩ := exists_halfSpaceChart_of_increasing (p := p) finrank_euclideanSpace_fin
      hv0 (continuous_const.sub (continuous_coreDistSq i)) ((hU₁.inter hU₀).inter hU₂)
      ⟨⟨hpU₁, hpU₀⟩, hp2'⟩ (fun q hq t ht hqt => hmono q hq.1.1 t ht hqt.1.1)
      (fun q hq => (hS q hq.1.2).trans ⟨fun h => (le_max_iff.1 h).resolve_left
        (by have : 0 < q 2 := hq.2; linarith), fun h => h.trans (le_max_right _ _)⟩)
      (by simp only [Pi.sub_apply]; linarith)
    exact ⟨Φ, hΦ, fun _ => hΦ0⟩

/-- Away from the solid tubes a point has a chart, and is a boundary point if it is on `F_g`. -/
theorem exists_chart_box {p : standardHandlebody g}
    (hp : (p : Space) 2 < 0 ∨ ∀ i, (1 / 12) ^ 2 < coreDistSq g i p) :
    ∃ Φ : OpenPartialHomeomorph (standardHandlebody g) (EuclideanHalfSpace 3), p ∈ Φ.source ∧
      ((p : Space) ∈ standardSurface g → (Φ p).1 0 = 0) := by
  set U : Set Space := {q | q 2 < 0 ∨ ∀ i, (1 / 12) ^ 2 < coreDistSq g i q}
  have hU : IsOpen U := (isOpen_lt (EuclideanSpace.proj (2 : Fin 3)).continuous continuous_const).union
    (by rw [show (fun q : Space => ∀ i, (1 / 12) ^ 2 < coreDistSq g i q) =
          ({q | ∀ i, (1 / 12) ^ 2 < coreDistSq g i q} : Set Space) from rfl, Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_coreDistSq i))
  have hUV : ∀ q ∈ U, q ∈ standardHandlebody g ↔ q ∈ lowerBox := by
    intro q hq
    refine ⟨fun ⟨h0, h1, h⟩ => ⟨h0, h1, ?_⟩, fun ⟨h0, h1, h⟩ => ⟨h0, h1, Or.inl h⟩⟩
    rcases h with h | ⟨h2, i, hi⟩
    · exact h
    · rcases hq with hq | hq
      · linarith
      · exact absurd hi (not_le.2 (hq i))
  have hpB : (p : Space) ∈ lowerBox := (hUV p hp).1 p.2
  have hsub : lowerBoxInterior ⊆ lowerBox := fun q hq =>
    ⟨hq.1.le, hq.2.1.le, hq.2.2.1.le, hq.2.2.2.le⟩
  have hne : (interior lowerBox).Nonempty :=
    ⟨!₂[0, 0, -1], interior_maximal hsub isOpen_lowerBoxInterior
      (by simp [lowerBoxInterior])⟩
  obtain ⟨h, -, h₂, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    convex_lowerBox hne isBounded_lowerBox
  rw [isClosed_lowerBox.closure_eq] at h₂
  obtain ⟨χ, hχ⟩ := ((isTopologicalManifold_closedBall (n := 3)).of_homeomorph
    ((h.image lowerBox).trans (Homeomorph.setCongr h₂)).symm).exists_halfSpace_chart ⟨p, hpB⟩
  let W : Set (standardHandlebody g) := Subtype.val ⁻¹' U
  let W' : Set lowerBox := Subtype.val ⁻¹' U
  let e : W ≃ₜ W' :=
    { toFun := fun q => ⟨⟨q.1.1, (hUV _ q.2).1 q.1.2⟩, q.2⟩
      invFun := fun q => ⟨⟨q.1.1, (hUV _ q.2).2 q.1.2⟩, q.2⟩
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h1 : IsOpenEmbedding (Subtype.val : W → standardHandlebody g) :=
    (hU.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal
  have h2 : IsOpenEmbedding (fun q : W => (e q).1) :=
    (hU.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  let w₀ : W := ⟨p, hp⟩
  have : Nonempty W := ⟨w₀⟩
  refine ⟨((h1.toOpenPartialHomeomorph _).symm.trans (h2.toOpenPartialHomeomorph _)).trans χ,
    ?_, fun hF => ?_⟩
  · simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.coe_trans]
    refine ⟨⟨⟨w₀, trivial, rfl⟩, trivial⟩, ?_⟩
    show (e ((h1.toOpenPartialHomeomorph _).symm (w₀ : standardHandlebody g))).1 ∈ χ.source
    rw [h1.toOpenPartialHomeomorph_left_inv]
    exact hχ
  · have hb : (⟨p, hpB⟩ : lowerBox) ∈ boundary 3 lowerBox := by
      rw [boundary_of_convex convex_lowerBox hne isBounded_lowerBox isClosed_lowerBox,
        mem_ofPred_eq, isClosed_lowerBox.frontier_eq]
      refine ⟨hpB, fun hi => ?_⟩
      have hz : (p : Space) 2 = 0 := le_antisymm hpB.2.2.2 hF.2.2.1
      have hev : ∀ᶠ t : ℝ in 𝓝 0, (p : Space) + t • vertical ∈ lowerBox := by
        have hc : Continuous fun t : ℝ => (p : Space) + t • vertical := by fun_prop
        exact (((by simpa using hc.tendsto 0) : Tendsto (fun t : ℝ => (p : Space) + t • vertical)
          (𝓝 0) (𝓝 (p : Space))).eventually (isOpen_interior.mem_nhds hi)).mono
            fun t ht => interior_subset ht
      obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
      have := ht.2.2.2
      simp [vertical, hz] at this
      have ht0 : 0 < t := ht0
      linarith
    show (χ (e ((h1.toOpenPartialHomeomorph _).symm (w₀ : standardHandlebody g))).1).1 0 = 0
    rw [h1.toOpenPartialHomeomorph_left_inv]
    exact (mem_boundary_iff_of_mem_source χ hχ).1 hb

/-- Every point of `V_g` has a chart, which sends those of `F_g` to the bounding plane. -/
theorem exists_chart_standardHandlebody (p : standardHandlebody g) :
    ∃ Φ : OpenPartialHomeomorph (standardHandlebody g) (EuclideanHalfSpace 3), p ∈ Φ.source ∧
      ((p : Space) ∈ standardSurface g → (Φ p).1 0 = 0) := by
  rcases lt_or_ge ((p : Space) 2) 0 with h | h
  · exact exists_chart_box (Or.inl h)
  by_cases hc : ∀ i, (1 / 12) ^ 2 < coreDistSq g i p
  · exact exists_chart_box (Or.inr hc)
  · push Not at hc
    obtain ⟨i, hi⟩ := hc
    exact exists_chart_near_tube i h hi

/-- **`V_g` is a 3-manifold.** -/
theorem isTopologicalManifold_standardHandlebody (g : ℕ) :
    IsTopologicalManifold 3 (standardHandlebody g) :=
  isTopologicalManifold_of_compactSpace fun p =>
    ⟨_, (exists_chart_standardHandlebody p).choose_spec.1⟩

/-- **`F_g` lies in the boundary of `V_g`.** -/
theorem standardSurface_subset_boundary (g : ℕ) :
    range (handlebodyInclusion g) ⊆ boundary 3 (standardHandlebody g) := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨Φ, hΦ, h0⟩ := exists_chart_standardHandlebody (handlebodyInclusion g x)
  exact ⟨Φ, hΦ, h0 x.2⟩

end FiniteTypeFoundations

end
