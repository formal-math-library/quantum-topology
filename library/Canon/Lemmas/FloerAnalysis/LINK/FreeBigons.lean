/-
The lens and the two bigons of a small free pair are embedded bigons.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreeClasses
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# The three regions of a small free pair

The two circles of a small free pair bound a lens, which holds the new basepoint, and two bigons.
Each of these three regions is an embedded disc with two convex corners, the common points of the
circles.

## Main result

* `FloerAnalysis.Link.isPolygonDomain_freeRegion`: the three regions are embedded bigons.
-/

open Set Metric Filter Function Complex Manifold3 HeegaardFloer SymmetricProductSpace
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FloerAnalysis.Link

/-! ### The closed pieces of the plane -/

variable {τ l : ℝ}

/-- The lower function in terms of the centre and the radius of its circle. -/
theorem lowerFn_eq (hτ : 0 < τ) (e : ℂ) :
    lowerFn τ e = τ * (‖e - -I / τ‖ ^ 2 - lowerRadius τ ^ 2) := by
  rw [lowerRadius, div_pow, Real.sq_sqrt (by positivity), sq_abs, ← normSq_eq_norm_sq,
    normSq_apply, lowerFn, normSq_apply]
  simp [div_ofReal_re, div_ofReal_im]
  field_simp
  ring

/-- The upper function in terms of the centre and the radius of its circle. -/
theorem upperFn_eq (e : ℂ) :
    upperFn τ e = ‖e - τ * I‖ ^ 2 - upperRadius τ ^ 2 := by
  rw [upperRadius, Real.sq_sqrt (by positivity), ← normSq_eq_norm_sq, normSq_apply, upperFn,
    normSq_apply]
  simp
  ring

/-- Inside and outside the lower circle the lower function is negative and positive. -/
theorem lowerFn_sign (hτ : 0 < τ) (e : ℂ) :
    (lowerFn τ e < 0 ↔ e ∈ ball (-I / (τ : ℂ)) (lowerRadius τ)) ∧
      (0 < lowerFn τ e ↔ e ∉ closedBall (-I / (τ : ℂ)) (lowerRadius τ)) := by
  have hr : 0 ≤ lowerRadius τ := div_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  rw [lowerFn_eq hτ, mem_ball, mem_closedBall, dist_eq_norm, not_le, ← sq_lt_sq₀ (norm_nonneg _) hr,
    ← sq_lt_sq₀ hr (norm_nonneg _), mul_pos_iff_of_pos_left hτ, sub_pos, ← sub_neg (a := _ ^ 2)]
  exact ⟨⟨fun h => by nlinarith, fun h => mul_neg_of_pos_of_neg hτ h⟩, Iff.rfl⟩

/-- Inside and outside the upper circle the upper function is negative and positive. -/
theorem upperFn_sign (e : ℂ) :
    (upperFn τ e < 0 ↔ e ∈ ball ((τ : ℂ) * I) (upperRadius τ)) ∧
      (0 < upperFn τ e ↔ e ∉ closedBall ((τ : ℂ) * I) (upperRadius τ)) := by
  have hr : 0 ≤ upperRadius τ := Real.sqrt_nonneg _
  rw [upperFn_eq, mem_ball, mem_closedBall, dist_eq_norm, not_le, ← sq_lt_sq₀ (norm_nonneg _) hr,
    ← sq_lt_sq₀ hr (norm_nonneg _), sub_pos, sub_neg]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- The map `e ↦ (k e + 1) / (e + k)` for `k = ± i` turns the signs of the two functions a
quarter. -/
theorem lowerFn_upperFn_turn {s : ℝ} (hs : s ^ 2 = 1) {e : ℂ} (he : e + s * I ≠ 0) :
    lowerFn τ ((s * I * e + 1) / (e + s * I)) * normSq (e + s * I) = 2 * s * upperFn τ e ∧
      upperFn τ ((s * I * e + 1) / (e + s * I)) * normSq (e + s * I) =
        -2 * s * lowerFn τ e := by
  have hn : normSq (e + s * I) ≠ 0 := normSq_eq_zero.not.2 he
  have him : ((s * I * e + 1) / (e + s * I)).im =
      s * (normSq e - 1) / normSq (e + s * I) := by
    rw [div_im, ← sub_div]
    congr 1
    simp [normSq_apply]
    ring_nf
    linear_combination e.im * hs
  have hnum : normSq (s * I * e + 1) - normSq (e + s * I) = -4 * s * e.im := by
    simp [normSq_apply]
    linear_combination (e.re * e.re + e.im * e.im - 1) * hs
  simp only [lowerFn, upperFn, map_div₀, him]
  constructor <;> field_simp
  · linear_combination τ * hnum
  · linear_combination hnum

/-- A sign of a piece turned a quarter, from the signs of the piece. -/
theorem mem_freePiece_turn {i j : Fin 3} {s : ℝ} (hs : s ^ 2 = 1)
    (hij : freeSign j = (-(s * (freeSign i).2), s * (freeSign i).1)) {e : ℂ}
    (he : e + s * I ≠ 0) :
    (s * I * e + 1) / (e + s * I) ∈ freePiece τ j ↔ e ∈ freePiece τ i := by
  obtain ⟨hl, hu⟩ := lowerFn_upperFn_turn (τ := τ) hs he
  have hn : 0 < normSq (e + s * I) := normSq_pos.2 he
  have e1 : (freeSign j).1 * upperFn τ ((s * I * e + 1) / (e + s * I)) * normSq (e + s * I) =
      2 * ((freeSign i).2 * lowerFn τ e) := by
    rw [hij, mul_assoc, hu]
    linear_combination 2 * (freeSign i).2 * lowerFn τ e * hs
  have e2 : (freeSign j).2 * lowerFn τ ((s * I * e + 1) / (e + s * I)) * normSq (e + s * I) =
      2 * ((freeSign i).1 * upperFn τ e) := by
    rw [hij, mul_assoc, hl]
    linear_combination 2 * (freeSign i).1 * upperFn τ e * hs
  show _ ∧ _ ↔ _ ∧ _
  have k : ∀ {a b : ℝ}, a * normSq (e + s * I) = 2 * b → (0 < a ↔ 0 < b) := fun {a b} hab =>
    ⟨fun h => by nlinarith [mul_pos h hn], fun h => by
      by_contra ha
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 ha) hn.le]⟩
  rw [k e1, k e2, and_comm]

/-- The closure of a piece has the signs of the piece, not strictly. -/
theorem closure_freePiece_subset (i : Fin 3) :
    closure (freePiece τ i) ⊆ {e | 0 ≤ (freeSign i).1 * upperFn τ e} ∩
      {e | 0 ≤ (freeSign i).2 * lowerFn τ e} :=
  closure_minimal (fun _ hx => ⟨hx.1.le, hx.2.le⟩)
    ((isClosed_le continuous_const (continuous_const.mul continuous_upperFn)).inter
      (isClosed_le continuous_const (continuous_const.mul continuous_lowerFn)))

/-- **The closed pieces are closed discs**: the lens is convex, and each bigon is the lens turned
by a quarter. -/
theorem nonempty_homeomorph_closure_freePiece (hτ : 0 < τ) (hle : τ ≤ 1) (i : Fin 3) :
    Nonempty (closure (freePiece τ i) ≃ₜ closedBall (0 : ℂ) 1) := by
  have hb : Bornology.IsBounded (freePiece τ 0) :=
    isBounded_ball.subset (freePiece_subset_ball hτ hle 0)
  have hconv : Convex ℝ (freePiece τ 0) := by
    rw [freePiece_zero hτ]
    exact (convex_ball _ _).inter (convex_ball _ _)
  have hne : (interior (freePiece τ 0)).Nonempty := by
    rw [(isOpen_freePiece 0).interior_eq, freePiece_zero hτ]
    exact ⟨0, zero_mem_freeLens hτ.ne'⟩
  obtain ⟨H, -, hH, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hne hb
  obtain ⟨h0⟩ : Nonempty (closure (freePiece τ 0) ≃ₜ closedBall (0 : ℂ) 1) :=
    ⟨(H.image _).trans (Homeomorph.setCongr hH)⟩
  rcases eq_or_ne i 0 with rfl | hi
  · exact ⟨h0⟩
  set s : ℝ := if i = 1 then 1 else -1 with hs_def
  have hs : s ^ 2 = 1 := by rw [hs_def]; split_ifs <;> norm_num
  have hij : freeSign i = (-(s * (freeSign 0).2), s * (freeSign 0).1) := by
    fin_cases i <;> simp [freeSign, hs_def] at hi ⊢
  have hback : freeSign 0 = (-(-s * (freeSign i).2), -s * (freeSign i).1) := by
    rw [hij]
    ext
    · simp only
      linear_combination -(freeSign 0).1 * hs
    · simp only
      linear_combination -(freeSign 0).2 * hs
  -- the turning map misses its pole on the closed lens
  have hden : ∀ e ∈ closure (freePiece τ 0), e + s * I ≠ 0 := by
    intro e he h0'
    obtain ⟨h1, h2⟩ := closure_freePiece_subset 0 he
    have hie : e = ((-s : ℝ) : ℂ) * I := by push_cast; linear_combination h0'
    rw [hie] at h1 h2
    simp [freeSign, lowerFn, upperFn, normSq_apply] at h1 h2
    rcases sq_eq_one_iff.1 hs with e1 | e1 <;> rw [e1] at h1 h2 <;> linarith
  set M : ℂ → ℂ := fun e => (s * I * e + 1) / (e + s * I)
  have hM : ContinuousOn M (closure (freePiece τ 0)) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousOn.div
      (continuous_id.add continuous_const).continuousOn hden
  have hturn : ∀ r : ℝ, r ^ 2 = 1 → ∀ e : ℂ, e + r * I ≠ 0 →
      (r * I * e + 1) / (e + r * I) + (-r : ℝ) * I ≠ 0 ∧
      ((-r : ℝ) * I * ((r * I * e + 1) / (e + r * I)) + 1) /
        ((r * I * e + 1) / (e + r * I) + (-r : ℝ) * I) = e := by
    intro r hr e he
    have hrI : (r : ℂ) ^ 2 * I ^ 2 = -1 := by
      rw [← ofReal_pow, hr, I_sq]; push_cast; ring
    have hd : (r * I * e + 1) / (e + r * I) + (-r : ℝ) * I = 2 / (e + r * I) := by
      rw [eq_div_iff he, add_mul, div_mul_cancel₀ _ he]
      push_cast
      linear_combination -hrI
    have hn : (-r : ℝ) * I * ((r * I * e + 1) / (e + r * I)) + 1 = 2 * e / (e + r * I) := by
      rw [eq_div_iff he, add_mul, mul_assoc, div_mul_cancel₀ _ he]
      push_cast
      linear_combination -e * hrI
    refine ⟨hd ▸ div_ne_zero two_ne_zero he, ?_⟩
    rw [hd, hn, div_div_div_cancel_right₀ he, mul_div_cancel_left₀ _ two_ne_zero]
  have hinv := hturn s hs
  have hinj : InjOn M (closure (freePiece τ 0)) := fun a ha b hb' hab => by
    simp only [M] at hab
    rw [← (hinv a (hden a ha)).2, hab, (hinv b (hden b hb')).2]
  have himage : M '' freePiece τ 0 = freePiece τ i := by
    refine subset_antisymm ?_ fun w hw => ?_
    · rintro _ ⟨e, he, rfl⟩
      exact (mem_freePiece_turn hs hij (hden e (subset_closure he))).2 he
    have hw' : w + ((-s : ℝ) : ℂ) * I ≠ 0 := fun h0' => by
      have hie : w = ((s : ℝ) : ℂ) * I := by push_cast at h0'; linear_combination h0'
      obtain ⟨h1, h2⟩ := hw
      rw [hij, hie] at h1 h2
      simp [freeSign, lowerFn, upperFn, normSq_apply] at h1 h2
      rcases sq_eq_one_iff.1 hs with e1 | e1 <;> rw [e1] at h1 h2 <;> norm_num at h1 h2
    refine ⟨_, (mem_freePiece_turn (s := -s) (by rw [neg_sq, hs]) hback hw').2 hw, ?_⟩
    simpa only [neg_neg, M] using (hturn (-s) (by rw [neg_sq, hs]) w hw').2
  have hK : IsCompact (closure (freePiece τ 0)) := hb.isCompact_closure
  have hcl : M '' closure (freePiece τ 0) = closure (freePiece τ i) := by
    refine subset_antisymm (himage ▸ hM.image_closure) ?_
    rw [← himage]
    exact closure_minimal (image_mono subset_closure) (hK.image_of_continuousOn hM).isClosed
  obtain ⟨g⟩ := BP.nonempty_homeomorph_image hK hM hinj subset_rfl
  exact ⟨(Homeomorph.setCongr hcl.symm).trans (g.trans h0)⟩

/-- A common point of the two circles is not inside the closure of a piece. -/
theorem exists_notMem_closure_freePiece (hτ : 0 < τ) (i : Fin 3) {p : ℝ} (hp : p ^ 2 = 1) :
    ∀ δ > 0, ∃ e ∈ ball ((p : ℝ) : ℂ) δ, e ∉ closure (freePiece τ i) := by
  intro δ hδ
  set t : ℝ := min (δ / 2) (1 / τ) with ht
  have ht0 : 0 < t := lt_min (by linarith) (by positivity)
  have htτ : t * τ ≤ 1 := by
    calc t * τ ≤ 1 / τ * τ := mul_le_mul_of_nonneg_right (min_le_right _ _) hτ.le
      _ = 1 := by field_simp
  refine ⟨(p : ℂ) + ((-(freeSign i).2 * t : ℝ) : ℂ) * I, ?_, fun he => ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
      Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos ht0]
    have : |(freeSign i).2| = 1 := by
      rcases sq_eq_one_iff.1 (freeSign_sq i).2 with e | e <;> rw [e] <;> norm_num
    rw [this]
    linarith [min_le_left (δ / 2) (1 / τ)]
  · have h2 := (closure_freePiece_subset i he).2
    simp only [mem_ofPred_eq, lowerFn, normSq_apply] at h2
    simp at h2
    rcases sq_eq_one_iff.1 (freeSign_sq i).2 with e | e <;> rw [e] at h2 <;>
      nlinarith [sq p, mul_le_mul_of_nonneg_left htτ ht0.le]

/-! ### The regions -/

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
  (h : IsFreeScale τ l) (hτ : 0 < τ)

/-- The indicator of a region is the changed zero function with the single value. -/
theorem indicator_freeRegion_eq (i : Fin 3) :
    ((freeRegion c τ l i).indicator 1 : D.Surface → ℤ) =
      freeDomain c τ l (fun _ => 0) (Pi.single i 1) := by
  funext x
  simp only [freeDomain, sub_zero, zero_add]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

include hτ in
/-- The centre of the coordinate lies in the lens. -/
theorem point_mem_freeRegion : c.point 0 ∈ freeRegion c τ l 0 := by
  refine ⟨0, ?_, ?_⟩
  · simp [freePiece, freeSign, lowerFn, upperFn, hτ]
  · rw [freePoint, mul_zero, ← c.coord_point, (c.coord 0).left_inv (c.point_mem 0)]

include hc h hτ in
/-- The closure of a region is the image of the closed piece, a closed disc. -/
theorem closure_freeRegion (i : Fin 3) :
    closure (freeRegion c τ l i) = freePoint c l '' closure (freePiece τ i) ∧
      Nonempty (closure (freeRegion c τ l i) ≃ₜ closedBall (0 : ℂ) 1) := by
  obtain ⟨hcl, hsub⟩ := closure_freeRegion_subset hc h hτ i
  have hψ := isDisc_freePoint (c := c) hc h.pos
  have hball := closedBall_radius_subset h hτ
  have heq : closure (freeRegion c τ l i) = freePoint c l '' closure (freePiece τ i) :=
    hcl.antisymm
      (hψ.contMDiffOn.continuousOn.mono (hsub.trans hball)).image_closure
  obtain ⟨g⟩ := BP.nonempty_homeomorph_image (isCompact_closedBall (0 : ℂ) (3 / τ))
    (hψ.contMDiffOn.continuousOn.mono hball) (hψ.injOn.mono hball) hsub
  obtain ⟨e⟩ := nonempty_homeomorph_closure_freePiece hτ (scale_bounds h hτ).1 i
  exact ⟨heq, ⟨(Homeomorph.setCongr heq).trans (g.trans e)⟩⟩

include hc h hτ in
/-- A common point is not inside the closure of a region. -/
theorem freePoint_notMem_interior (i : Fin 3) {p : ℝ} (hp : p ^ 2 = 1) :
    freePoint c l (p : ℂ) ∉ interior (closure (freeRegion c τ l i)) := by
  intro hint
  have hψ := isDisc_freePoint (c := c) hc h.pos
  have hpb := sign_mem_ball h hτ hp
  have hnhds : freePoint c l ⁻¹' interior (closure (freeRegion c τ l i)) ∩ ball 0 (4 / l) ∈
      𝓝 (p : ℂ) :=
    inter_mem ((hψ.contMDiffOn.continuousOn.continuousAt
        (isOpen_ball.mem_nhds hpb)).preimage_mem_nhds (isOpen_interior.mem_nhds hint))
      (isOpen_ball.mem_nhds hpb)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 hnhds
  obtain ⟨e, he, hn⟩ := exists_notMem_closure_freePiece hτ i hp δ hδ
  obtain ⟨hei, heb⟩ := hsub he
  have hm : freePoint c l e ∈ closure (freeRegion c τ l i) := interior_subset hei
  rw [(closure_freeRegion hc h hτ i).1] at hm
  obtain ⟨e', he', hee⟩ := hm
  exact hn (hψ.injOn (closedBall_radius_subset h hτ ((closure_freeRegion_subset hc h hτ i).2 he'))
    heb hee ▸ he')

include hτ in
/-- The point measure of a region at a crossing is `1 / 4` at the common points, else zero. -/
theorem pointMeasureAt_freeRegion_cases (i : Fin 3) {p : D.Surface}
    (hp : IsCrossing (range ∘ (freePairData hc hdis h).addPair.lower)
      (range ∘ (freePairData hc hdis h).addPair.upper) p) :
    pointMeasureAt (range ∘ (freePairData hc hdis h).addPair.lower)
      (range ∘ (freePairData hc hdis h).addPair.upper) ((freeRegion c τ l i).indicator 1) p =
        1 / 4 ∧ (p = freePoint c l (1 : ℝ) ∨ p = freePoint c l (-1 : ℝ)) ∨
      pointMeasureAt (range ∘ (freePairData hc hdis h).addPair.lower)
        (range ∘ (freePairData hc hdis h).addPair.upper) ((freeRegion c τ l i).indicator 1) p =
        0 := by
  have hp' := (BP.isCrossing_iff _).1 hp
  by_cases hcase : p = freePoint c l (1 : ℝ) ∨ p = freePoint c l (-1 : ℝ)
  · refine Or.inl ⟨?_, hcase⟩
    rcases hcase with rfl | rfl <;>
      exact pointMeasureAt_freeRegion hc hdis h hτ i (by norm_num)
  · refine Or.inr ?_
    rw [not_or] at hcase
    rcases eq_or_notMem_source hc hdis h hτ hp' with e | e | e
    exacts [absurd e hcase.1, absurd e hcase.2,
      pointMeasureAt_freeRegion_eq_zero hc hdis h hτ i hp' e]

include hτ in
/-- **The three regions are embedded bigons.** -/
theorem isPolygonDomain_freeRegion (i : Fin 3)
    {x y : (freePairData hc hdis h).addPair.Generator}
    (φ : WhitneyClass (torus (range ∘ (freePairData hc hdis h).addPair.lower))
      (torus (range ∘ (freePairData hc hdis h).addPair.upper)) x.1 y.1)
    (hφ : IsDomain (range ∘ (freePairData hc hdis h).addPair.lower)
      (range ∘ (freePairData hc hdis h).addPair.upper) φ ((freeRegion c τ l i).indicator 1)) :
    IsPolygonDomain (range ∘ (freePairData hc hdis h).addPair.lower)
      (range ∘ (freePairData hc hdis h).addPair.upper) 1 x.1 y.1
      ((freeRegion c τ l i).indicator 1) := by
  have hone : {p ∈ offCurves (range ∘ (freePairData hc hdis h).addPair.lower)
          (range ∘ (freePairData hc hdis h).addPair.upper) |
      ((freeRegion c τ l i).indicator 1 p : ℤ) = 1} = freeRegion c τ l i := by
    ext p
    refine ⟨fun hp => by_contra fun hn => ?_, fun hp =>
      ⟨freeRegion_subset_offCurves hc hdis h hτ i hp, by simp [hp]⟩⟩
    exact absurd hp.2 (by simp [hn])
  have hne : freePoint c l (1 : ℝ) ≠ freePoint c l (-1 : ℝ) := fun he =>
    absurd (ofReal_injective ((isDisc_freePoint hc h.pos).injOn (sign_mem_ball h hτ (by norm_num))
      (sign_mem_ball h hτ (by norm_num)) he)) (by norm_num)
  refine ⟨⟨φ, hφ⟩, fun p _ => ?_, hone.symm ▸ (closure_freeRegion hc h hτ i).2, ?_,
    fun p hp h34 => ?_, fun p hp hint => ?_⟩
  · by_cases hp : p ∈ freeRegion c τ l i <;> simp [hp]
  · rw [show {p | IsCrossing (range ∘ (freePairData hc hdis h).addPair.lower)
          (range ∘ (freePairData hc hdis h).addPair.upper) p ∧
        pointMeasureAt (range ∘ (freePairData hc hdis h).addPair.lower)
          (range ∘ (freePairData hc hdis h).addPair.upper)
          ((freeRegion c τ l i).indicator 1) p = 1 / 4} =
      {freePoint c l (1 : ℝ), freePoint c l (-1 : ℝ)} from ?_, encard_pair hne]
    · rfl
    ext p
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hp, hval⟩
      rcases pointMeasureAt_freeRegion_cases hc hdis h hτ i hp with ⟨-, hcase⟩ | e
      · exact hcase
      · exact absurd (e.symm.trans hval) (by norm_num)
    · rintro (rfl | rfl) <;>
        exact ⟨(BP.isCrossing_iff _).2 (freePoint_mem_crossings hc hdis h hτ (by norm_num)),
          pointMeasureAt_freeRegion hc hdis h hτ i (by norm_num)⟩
  · rcases pointMeasureAt_freeRegion_cases hc hdis h hτ i hp with ⟨e, -⟩ | e <;>
      exact absurd (e.symm.trans h34) (by norm_num)
  · have hcr : IsCrossing (range ∘ (freePairData hc hdis h).addPair.lower)
          (range ∘ (freePairData hc hdis h).addPair.upper) p :=
      hp.elim ((freePairData hc hdis h).addPair.isCrossing_of_mem_points x)
        ((freePairData hc hdis h).addPair.isCrossing_of_mem_points y)
    rw [hone] at hint
    rcases eq_or_notMem_source hc hdis h hτ ((BP.isCrossing_iff _).1 hcr) with rfl | rfl | e
    · exact freePoint_notMem_interior hc h hτ i (by norm_num) hint
    · exact freePoint_notMem_interior hc h hτ i (by norm_num) hint
    · obtain ⟨z, hz, rfl⟩ := (closure_freeRegion hc h hτ i).1.subset (interior_subset hint)
      exact e (freePoint_mem_source hc h
        (closedBall_radius_subset h hτ ((closure_freeRegion_subset hc h hτ i).2 hz)))

end FloerAnalysis.Link

end
