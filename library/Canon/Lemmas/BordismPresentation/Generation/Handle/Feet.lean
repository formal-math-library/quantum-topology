/-
The feet and the exits of the lines through the region of a handle.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.Continuity
import Canon.Lemmas.BordismPresentation.Generation.Handle.HandleRegion

/-!
# Feet and exits

In a slab with a Morse chart every point of the region of the handle off the axis `x = 0` is on a
flow line from exactly one point of the bottom face, its foot.  Every point of the region leaves
it to the level given by the change of levels `BordismPresentation.Handle.stretch`; the points
so reached are those of the handle.  Every point of the slab is either such a point or lies on the
line of a point of the bottom face before that line enters the region.

## Main definitions

* `BordismPresentation.Handle.IsHandleDatum`: a slab, a Morse chart and a size of the handle.
* `BordismPresentation.Handle.IsFoot`, `BordismPresentation.Handle.IsExit`: feet and exits.

## Main results

* `BordismPresentation.Handle.IsHandleDatum.existsUnique_foot`,
  `BordismPresentation.Handle.IsHandleDatum.exists_exit`,
  `BordismPresentation.Handle.IsHandleDatum.exit_unique`: the two maps.
* `BordismPresentation.Handle.IsHandleDatum.exists_foot_or_exit`: the two parts cover the slab.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace BordismPresentation.Handle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] (J : ModelWithCorners ℝ EF HF)
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HF G]
  {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]

variable [IsManifold I ∞ W] in
/-- A slab with a Morse chart and a size `η` for which the region of the handle lies in the chart
and strictly between the two faces. -/
structure IsHandleDatum (f : W → ℝ) (X : (x : W) → TangentSpace I x) (p : W) (a b : ℝ)
    (e₀ : EuclideanHalfSpace 1 × F → W) (e₁ : EuclideanHalfSpace 1 × G → W)
    (χ : OpenPartialHomeomorph W (U × V)) (ρ η : ℝ) : Prop where
  /-- It is a slab. -/
  isSlab : IsSlab I J f X p a b e₀ e₁
  /-- The chart is a Morse chart. -/
  isMorseChart : IsMorseChart I f X p χ ρ
  /-- The size is positive. -/
  pos : 0 < η
  /-- The region lies in the chart. -/
  le : 6 * η ≤ ρ
  /-- The region lies above the bottom. -/
  lt_low : a < f p - η
  /-- The region lies below the top. -/
  high_lt : f p + 2 * η < b

/-- The point `y` of the bottom face is the foot of the point `z` of the chart. -/
def IsFoot (f : W → ℝ) (X : (x : W) → TangentSpace I x) (p : W) (a : ℝ)
    (e₀ : EuclideanHalfSpace 1 × F → W) (χ : OpenPartialHomeomorph W (U × V)) (z : U × V)
    (y : F) : Prop :=
  FlowLine I X p (f p + quad z - a) (e₀ (halfLineMk 0, y)) (χ.symm z)

/-- The point `x` is where the point `z` of the region of the handle leaves it to: `z` flows to
the level given by the change of levels, and the origin stays. -/
def IsExit (f : W → ℝ) (X : (x : W) → TangentSpace I x) (p : W) (b : ℝ)
    (χ : OpenPartialHomeomorph W (U × V)) (η : ℝ) (z : U × V) (x : W) : Prop :=
  (z = 0 ∧ x = p) ∨
    (z ≠ 0 ∧ FlowLine I X p (stretch η (b - f p) (quad z) - quad z) (χ.symm z) x)

variable {I} {J} [IsManifold I ∞ W] [T2Space W] {f : W → ℝ} {X : (x : W) → TangentSpace I x}
  {p : W} {a b : ℝ} {e₀ : EuclideanHalfSpace 1 × F → W} {e₁ : EuclideanHalfSpace 1 × G → W}
  {χ : OpenPartialHomeomorph W (U × V)} {ρ η : ℝ}

namespace IsHandleDatum

omit [T2Space W] in
/-- The room above the critical value exceeds the size. -/
theorem size_le (D : IsHandleDatum I J f X p a b e₀ e₁ χ ρ η) : η ≤ b - f p := by
  linarith [D.high_lt, D.pos]

omit [T2Space W] in
/-- The numerical hypothesis of the chart lemmas. -/
theorem slab_le (D : IsHandleDatum I J f X p a b e₀ e₁ χ ρ η) : η + 2 * (2 * η) ≤ ρ := by
  linarith [D.le, D.pos]

omit [T2Space W] in
/-- The slab of twice the height lies in the chart. -/
theorem wide_le (D : IsHandleDatum I J f X p a b e₀ e₁ χ ρ η) : 2 * η + 2 * (2 * η) ≤ ρ := by
  linarith [D.le]

omit [T2Space W] in
/-- The value of the function at a point of the region. -/
theorem apply_symm (D : IsHandleDatum I J f X p a b e₀ e₁ χ ρ η) {z : U × V}
    (hz : z ∈ region η) : f (χ.symm z) = f p + quad z :=
  D.isMorseChart.apply_symm z
    (D.isMorseChart.slab_subset_target D.slab_le (region_subset_slab D.pos hz))

omit [T2Space W] in
/-- The explicit curve inside the slab of the chart. -/
theorem flowLine_curve (D : IsHandleDatum I J f X p a b e₀ e₁ χ ρ η) {z : U × V}
    (hz : z ∈ slab (2 * η) (2 * η)) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (h₁ : IsLive z s₁)
    (h₂ : IsLive z s₂) (hlow : -η ≤ quad z + s₁) (hhigh : quad z + s₂ ≤ 2 * η) :
    FlowLine I X p (s₂ - s₁) (χ.symm (stdCurve z s₁)) (χ.symm (stdCurve z s₂)) :=
  D.isMorseChart.flowLine_stdCurve hs (fun _ ht => h₁.mem_Icc h₂ ht) fun _ ht =>
    D.isMorseChart.slab_subset_target D.wide_le (IsMorseChart.stdCurve_mem_slab hz
      (h₁.mem_Icc h₂ ht) (abs_le.2 ⟨by linarith [ht.1, D.pos], by linarith [ht.2]⟩))

omit [T2Space W] in
/-- The foot of a collar line is on the bottom level. -/
theorem apply_bottom (D : IsHandleDatum I J f X p a b e₀ e₁ χ ρ η) (y : F) :
    f (e₀ (halfLineMk 0, y)) = a := by
  obtain ⟨ε, -, h, -⟩ := D.isSlab.exists_width_bottom
  exact h y

omit [T2Space W] in
/-- Two points of the bottom face with the same place in the slab are equal. -/
theorem bottom_injective (D : IsHandleDatum I J f X p a b e₀ e₁ χ ρ η) {y y' : F}
    (e : e₀ (halfLineMk 0, y) = e₀ (halfLineMk 0, y')) : y = y' := by
  obtain ⟨ε, hε, hinj, -⟩ := D.isSlab.bottom
  have h0 : (halfLineMk (0 : ℝ)).1 0 = 0 := halfLineCoord_mk_of_nonneg le_rfl
  exact congrArg Prod.snd (hinj (x₁ := (halfLineMk 0, y)) (x₂ := (halfLineMk 0, y'))
    (by rw [mem_ofPred_eq, h0]; exact hε) (by rw [mem_ofPred_eq, h0]; exact hε) e)

/-- Two lines from the bottom face to one point start at one point. -/
theorem eq_of_flowLine (D : IsHandleDatum I J f X p a b e₀ e₁ χ ρ η) {y y' : F} {τ τ' : ℝ}
    {x : W} (h : FlowLine I X p τ (e₀ (halfLineMk 0, y)) x)
    (h' : FlowLine I X p τ' (e₀ (halfLineMk 0, y')) x) : y = y' := by
  have e := D.isSlab.apply_eq h
  have e' := D.isSlab.apply_eq h'
  rw [D.apply_bottom] at e e'
  exact D.bottom_injective (D.isSlab.unique_left h (h'.congr_time (by linarith)))

/-- A flow line from the bottom face to a point of the region does not end on the axis `x = 0`. -/
theorem fst_ne_zero_of_flowLine (D : IsHandleDatum I J f X p a b e₀ e₁ χ ρ η) {y : F} {z : U × V}
    (hz : z ∈ region η) (hz0 : z ≠ 0) {τ : ℝ}
    (hf : FlowLine I X p τ (e₀ (halfLineMk 0, y)) (χ.symm z)) : z.1 ≠ 0 := by
  intro h1
  have e := D.isSlab.apply_eq hf
  rw [D.apply_bottom, D.apply_symm hz] at e
  have hq := neg_le_quad_of_mem_region hz
  obtain ⟨x, -, hx⟩ := hf.exists_split (σ := τ - (quad z + η))
    ⟨by linarith [D.lt_low], by linarith⟩
  have hl := (D.isMorseChart.flowLine_backward D.isSlab D.slab_le (region_subset_slab D.pos hz)
    hz0 (hx.congr_time (sub_sub_cancel τ (quad z + η))) (le_of_eq (by ring))).1.1 h1
  linarith [D.pos]

/-- **The foot.**  A point of the slab of twice the height, at or above the level `-η` and off
the axis `x = 0`, has exactly one foot. -/
theorem existsUnique_foot (D : IsHandleDatum I J f X p a b e₀ e₁ χ ρ η) {z : U × V}
    (hz : z ∈ slab (2 * η) (2 * η)) (hq : -η ≤ quad z) (h1 : z.1 ≠ 0) :
    ∃! y, IsFoot I f X p a e₀ χ z y := by
  have hη := D.pos
  have hq' := (abs_le.1 hz.1).2
  have hl : IsLive z (-(quad z + η)) := ⟨fun h => absurd h h1, fun _ => by linarith⟩
  have hl0 : IsLive z 0 := isLive_zero fun h => h1 (by rw [h]; rfl)
  have hline := D.flowLine_curve hz (by linarith : -(quad z + η) ≤ 0)
    hl hl0 (by linarith) (by linarith)
  rw [stdCurve_zero] at hline
  have hmem := IsMorseChart.stdCurve_mem_slab hz hl
    (abs_le.2 ⟨by linarith, by linarith⟩)
  have hval : f (χ.symm (stdCurve z (-(quad z + η)))) = f p - η := by
    rw [D.isMorseChart.apply_symm _ (D.isMorseChart.slab_subset_target D.wide_le hmem),
      quad_stdCurve hl]
    ring
  obtain ⟨x', hx'⟩ := D.isSlab.exists_flowLine_of_apply_lt
    (x := χ.symm (stdCurve z (-(quad z + η)))) (by rw [hval]; linarith) (σ := f p - η - a)
    (by linarith [D.lt_low]) (by rw [hval]; linarith)
  have hx'a : f x' = a := by linarith [D.isSlab.apply_eq hx']
  obtain ⟨ε, hε, -, hstep⟩ := D.isSlab.exists_width_bottom
  obtain ⟨y, hy⟩ := hstep x' (by linarith)
  have hfoot : IsFoot I f X p a e₀ χ z y :=
    ((hy.trans hx').trans hline).congr_time (by rw [hx'a]; ring)
  exact ⟨y, hfoot, fun y' hy' => D.eq_of_flowLine hy' hfoot⟩

/-- Two points of the wall `‖x‖² = η` in the slab of twice the height with the same foot are
equal. -/
theorem eq_of_isFoot_of_norm_eq (D : IsHandleDatum I J f X p a b e₀ e₁ χ ρ η) {z z' : U × V}
    (hz : z ∈ slab (2 * η) (2 * η)) (hz' : z' ∈ slab (2 * η) (2 * η)) (hn : ‖z.1‖ ^ 2 = η)
    (hn' : ‖z'.1‖ ^ 2 = η) {y : F} (h : IsFoot I f X p a e₀ χ z y)
    (h' : IsFoot I f X p a e₀ χ z' y) : z = z' := by
  wlog hle : quad z ≤ quad z' generalizing z z'
  · exact (this hz' hz hn' hn h' h (le_of_not_ge hle)).symm
  have hlevel : ∀ w : U × V, ‖w.1‖ ^ 2 = η → contactLevel η w = quad w := fun w hw => by
    rw [contactLevel, quad, mul_pow, hw, mul_comm η, mul_div_cancel_right₀ _ D.pos.ne']
  have hne : z ≠ 0 := fun e => by
    rw [e, Prod.fst_zero, norm_zero] at hn
    linarith [D.pos]
  obtain ⟨w, hw, hwz⟩ := FlowLine.exists_split (σ := f p + quad z - a) h'
    ⟨h.nonneg, by linarith⟩
  rw [D.isSlab.unique_right hw h] at hwz
  have hwz' := hwz.congr_time
    (show f p + quad z' - a - (f p + quad z - a) = quad z' - quad z by ring)
  obtain ⟨hl, hmem, heq⟩ := D.isMorseChart.flowLine_forward D.isSlab D.wide_le hz hne hwz'
    (by linarith [(abs_le.1 hz'.1).2])
  have e : z' = stdCurve z (quad z' - quad z) :=
    χ.symm.injOn (D.isMorseChart.slab_subset_target D.wide_le hz')
      (D.isMorseChart.slab_subset_target D.wide_le hmem) heq
  have h1 : quad z' = quad z := by
    have hc := hlevel z' hn'
    rw [e, contactLevel_stdCurve hl, hlevel z hn, ← e] at hc
    exact hc.symm
  rw [h1, sub_self, stdCurve_zero] at e
  exact e.symm

/-- Two points of the contact set with the same foot are equal. -/
theorem eq_of_isFoot (D : IsHandleDatum I J f X p a b e₀ e₁ χ ρ η) {z z' : U × V}
    (hz : z ∈ contact η) (hz' : z' ∈ contact η) {y : F} (h : IsFoot I f X p a e₀ χ z y)
    (h' : IsFoot I f X p a e₀ χ z' y) : z = z' :=
  D.eq_of_isFoot_of_norm_eq (region_subset_wide D.pos (contact_subset_region hz))
    (region_subset_wide D.pos (contact_subset_region hz')) hz.1 hz'.1 h h'

omit [T2Space W] in
/-- **The exit.**  Every point of the region has exactly one exit. -/
theorem exists_exit (D : IsHandleDatum I J f X p a b e₀ e₁ χ ρ η) {z : U × V}
    (hz : z ∈ region η) : ∃ x, IsExit I f X p b χ η z x := by
  by_cases h0 : z = 0
  · exact ⟨p, Or.inl ⟨h0, rfl⟩⟩
  have htar := D.isMorseChart.slab_subset_target D.slab_le (region_subset_slab D.pos hz)
  have hd := D.size_le
  by_cases hq : quad z ≤ η / 2
  · refine ⟨χ.symm z, Or.inr ⟨h0, ?_⟩⟩
    rw [stretch_of_le D.pos hd hq, sub_self]
    exact FlowLine.refl (D.isMorseChart.symm_ne htar h0)
  · have hs : stretch η (b - f p) (quad z) ≤ b - f p :=
      ((strictMono_stretch D.pos hd).monotone hz.2).trans_eq (stretch_self D.pos hd)
    obtain ⟨x, hx⟩ := D.isSlab.exists_flowLine_of_apply_gt (x := χ.symm z)
      (by rw [D.apply_symm hz]; linarith [D.pos, not_le.1 hq])
      (σ := stretch η (b - f p) (quad z) - quad z) (sub_nonneg.2 (le_stretch _ _ _))
      (by rw [D.apply_symm hz]; linarith)
    exact ⟨x, Or.inr ⟨h0, hx⟩⟩

omit [T2Space W] in
/-- The height of an exit. -/
theorem apply_exit (D : IsHandleDatum I J f X p a b e₀ e₁ χ ρ η) {z : U × V} (hz : z ∈ region η)
    {x : W} (hx : IsExit I f X p b χ η z x) : f x = f p + stretch η (b - f p) (quad z) := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨-, hx⟩
  · rw [show quad (0 : U × V) = 0 by simp [quad],
      stretch_of_le D.pos D.size_le (by linarith [D.pos]), add_zero]
  · rw [D.isSlab.apply_eq hx, D.apply_symm hz]
    ring

/-- A point has one exit at most, and is the exit of one point at most. -/
theorem exit_unique (D : IsHandleDatum I J f X p a b e₀ e₁ χ ρ η) {z z' : U × V}
    (hz : z ∈ region η) (hz' : z' ∈ region η) {x x' : W} (hx : IsExit I f X p b χ η z x)
    (hx' : IsExit I f X p b χ η z' x') : (z = z' → x = x') ∧ (x = x' → z = z') := by
  constructor
  · rintro rfl
    rcases hx with ⟨h0, rfl⟩ | ⟨h0, hx⟩ <;> rcases hx' with ⟨h0', rfl⟩ | ⟨h0', hx'⟩
    · rfl
    · exact absurd h0 h0'
    · exact absurd h0' h0
    · exact D.isSlab.unique_right hx hx'
  · rintro rfl
    have e := (D.apply_exit hz hx).symm.trans (D.apply_exit hz' hx')
    have hq : quad z = quad z' :=
      (strictMono_stretch D.pos D.size_le).injective (add_left_cancel e)
    rcases hx with ⟨h0, rfl⟩ | ⟨h0, hx⟩ <;> rcases hx' with ⟨h0', h''⟩ | ⟨h0', hx'⟩
    · rw [h0, h0']
    · exact absurd rfl hx'.ne_right
    · exact absurd h'' hx.ne_right
    · rw [← hq] at hx'
      exact χ.symm.injOn (D.isMorseChart.slab_subset_target D.slab_le (region_subset_slab D.pos hz))
        (D.isMorseChart.slab_subset_target D.slab_le (region_subset_slab D.pos hz'))
        (D.isSlab.unique_left hx hx')

/-- **The exits.**  A point reached from a point of the region, at a height at least that of its
exit, is the exit of a point of the region. -/
theorem exists_isExit_of_flowLine (D : IsHandleDatum I J f X p a b e₀ e₁ χ ρ η) {z : U × V}
    (hz : z ∈ region η) (h0 : z ≠ 0) {τ : ℝ} {x : W} (hf : FlowLine I X p τ (χ.symm z) x)
    (hx : f p + stretch η (b - f p) (quad z) ≤ f x) :
    ∃ z' ∈ region η, IsExit I f X p b χ η z' x := by
  have hd := D.size_le
  have e := D.isSlab.apply_eq hf
  rw [D.apply_symm hz] at e
  obtain ⟨q', hq', hq'e⟩ : ∃ q' ∈ Icc (quad z) η, stretch η (b - f p) q' = f x - f p :=
    intermediate_value_Icc hz.2 (continuous_stretch η _).continuousOn
      ⟨by linarith, by rw [stretch_self D.pos hd]; linarith [(D.isSlab.mem_Icc x).2]⟩
  have hle := le_stretch η (b - f p) q'
  obtain ⟨w, hw, hwx⟩ := hf.exists_split (σ := q' - quad z)
    ⟨sub_nonneg.2 hq'.1, by linarith⟩
  obtain ⟨hl, -, rfl⟩ := D.isMorseChart.flowLine_forward D.isSlab D.slab_le
    (region_subset_slab D.pos hz) h0 hw (by linarith [hq'.2])
  refine ⟨_, stdCurve_mem_region D.pos hz hl (sub_nonneg.2 hq'.1) (by linarith [hq'.2]),
    Or.inr ⟨stdCurve_ne_zero hl, hwx.congr_time ?_⟩⟩
  rw [quad_stdCurve hl, show quad z + (q' - quad z) = q' by ring, hq'e]
  linarith

/-- The contact point below a point of the region reached from the bottom face. -/
theorem exists_contact_of_flowLine (D : IsHandleDatum I J f X p a b e₀ e₁ χ ρ η) {y : F}
    {z : U × V} (hz : z ∈ region η) (hz0 : z ≠ 0) {τ : ℝ}
    (hf : FlowLine I X p τ (e₀ (halfLineMk 0, y)) (χ.symm z)) :
    ∃ z₀ ∈ contact η, quad z₀ ≤ quad z ∧ IsFoot I f X p a e₀ χ z₀ y ∧
      FlowLine I X p (quad z - quad z₀) (χ.symm z₀) (χ.symm z) := by
  obtain ⟨hl, hmem⟩ := exists_mem_contact D.pos hz (D.fst_ne_zero_of_flowLine hz hz0 hf)
  have hle := contactLevel_le_quad D.pos hz
  have hlow := neg_le_quad_of_mem_region (contact_subset_region hmem)
  rw [quad_stdCurve hl] at hlow
  have hline := D.flowLine_curve (region_subset_wide D.pos hz)
    (sub_nonpos.2 hle) hl (isLive_zero hz0) hlow (by linarith [hz.2, D.pos])
  rw [stdCurve_zero] at hline
  have h1 : (stdCurve z (contactLevel η z - quad z)).1 ≠ 0 :=
    fst_ne_zero_of_mem_contact D.pos hmem
  obtain ⟨y', hy', -⟩ := D.existsUnique_foot (region_subset_wide D.pos (contact_subset_region hmem))
    (neg_le_quad_of_mem_region (contact_subset_region hmem)) h1
  have hq : quad (stdCurve z (contactLevel η z - quad z)) = contactLevel η z := by
    rw [quad_stdCurve hl]; ring
  refine ⟨_, hmem, by rw [hq]; exact hle, ?_, hline.congr_time (by rw [hq]; ring)⟩
  rw [D.eq_of_flowLine hf (hy'.trans hline)]
  exact hy'

omit [T2Space W] in
/-- An open neighbourhood of the critical point inside the region. -/
theorem exists_isOpen (D : IsHandleDatum I J f X p a b e₀ e₁ χ ρ η) :
    ∃ O : Set W, IsOpen O ∧ p ∈ O ∧ O ⊆ χ.source ∧ ∀ x ∈ O, χ x ∈ region η := by
  have hc1 : Continuous fun z : U × V => ‖z.1‖ ^ 2 := by fun_prop
  have hc2 : Continuous (quad : U × V → ℝ) := by unfold quad; fun_prop
  refine ⟨χ.source ∩ χ ⁻¹' {z : U × V | ‖z.1‖ ^ 2 < η ∧ quad z < η},
    χ.continuousOn.isOpen_inter_preimage χ.open_source
      ((isOpen_lt hc1 continuous_const).inter (isOpen_lt hc2 continuous_const)),
    ⟨D.isMorseChart.mem_source, ?_⟩, inter_subset_left, fun x hx => ⟨hx.2.1.le, hx.2.2.le⟩⟩
  show ‖(χ p).1‖ ^ 2 < η ∧ quad (χ p) < η
  rw [D.isMorseChart.apply_eq]
  simp [quad, D.pos]

/-- A line from the bottom face either goes up to the top or enters the region, and then its start
is the foot of a point of the contact set. -/
theorem exists_foot_or_top (D : IsHandleDatum I J f X p a b e₀ e₁ χ ρ η) (y : F) :
    (∃ x, FlowLine I X p (b - a) (e₀ (halfLineMk 0, y)) x) ∨
      ∃ z ∈ contact η, IsFoot I f X p a e₀ χ z y := by
  obtain ⟨O, hO, hpO, hOs, hOr⟩ := D.exists_isOpen
  have hne : e₀ (halfLineMk 0, y) ≠ p := fun e => by
    have h1 := D.apply_bottom y
    rw [e] at h1
    linarith [D.lt_low, D.pos]
  rcases D.isSlab.exists_flowLine_to hO hpO hne with ⟨y', hy'⟩ | ⟨τ, x, hx, hτ⟩
  · rw [D.apply_bottom] at hy'
    exact Or.inl ⟨_, hy'⟩
  · have h0 : χ x ≠ 0 := fun e => hτ.ne_right (by
      rw [← χ.left_inv (hOs hx), e, D.isMorseChart.symm_zero])
    rw [← χ.left_inv (hOs hx)] at hτ
    obtain ⟨z₀, h₀, -, hfoot, -⟩ := D.exists_contact_of_flowLine (hOr x hx) h0 hτ
    exact Or.inr ⟨z₀, h₀, hfoot⟩

/-- **The cover.**  A point of the slab is the exit of a point of the region, or it is reached
from a point `y` of the bottom face and is not higher than the exit of any contact point with
foot `y`. -/
theorem exists_foot_or_exit (D : IsHandleDatum I J f X p a b e₀ e₁ χ ρ η) (x : W) :
    (∃ z ∈ region η, IsExit I f X p b χ η z x) ∨
      ∃ (y : F) (τ : ℝ), FlowLine I X p τ (e₀ (halfLineMk 0, y)) x ∧
        ∀ z ∈ contact η, IsFoot I f X p a e₀ χ z y →
          f x ≤ f p + stretch η (b - f p) (quad z) := by
  by_cases hxp : x = p
  · exact Or.inl ⟨0, ⟨by simp [D.pos.le], by simp [quad, D.pos.le]⟩, Or.inl ⟨rfl, hxp⟩⟩
  have hd := D.size_le
  -- a point reached from the bottom face
  have key : ∀ (y : F) (τ : ℝ), FlowLine I X p τ (e₀ (halfLineMk 0, y)) x →
      (∃ z ∈ region η, IsExit I f X p b χ η z x) ∨
        ∃ (y : F) (τ : ℝ), FlowLine I X p τ (e₀ (halfLineMk 0, y)) x ∧
          ∀ z ∈ contact η, IsFoot I f X p a e₀ χ z y →
            f x ≤ f p + stretch η (b - f p) (quad z) := by
    intro y τ hy
    by_cases hall : ∀ z ∈ contact η, IsFoot I f X p a e₀ χ z y →
        f x ≤ f p + stretch η (b - f p) (quad z)
    · exact Or.inr ⟨y, τ, hy, hall⟩
    push Not at hall
    obtain ⟨z, hz, hfoot, hlt⟩ := hall
    have e := D.isSlab.apply_eq hy
    rw [D.apply_bottom] at e
    obtain ⟨w, hw, hwx⟩ := hy.exists_split (σ := f p + quad z - a)
      ⟨hfoot.nonneg, by linarith [le_stretch η (b - f p) (quad z)]⟩
    rw [D.isSlab.unique_right hw hfoot] at hwx
    exact Or.inl (D.exists_isExit_of_flowLine (contact_subset_region hz)
      (fun h0 => fst_ne_zero_of_mem_contact D.pos hz (by rw [h0]; rfl)) hwx hlt.le)
  obtain ⟨O, hO, hpO, hOs, hOr⟩ := D.exists_isOpen
  rcases D.isSlab.exists_flowLine_from hO hpO hxp with ⟨y, hy⟩ | ⟨τ, x₀, hx₀, hτ⟩
  · exact key y _ hy
  obtain ⟨z, hz, hz0, rfl⟩ : ∃ z ∈ region η, z ≠ 0 ∧ χ.symm z = x₀ :=
    ⟨χ x₀, hOr x₀ hx₀, fun e => hτ.ne_left (by
      rw [← χ.left_inv (hOs hx₀), e, D.isMorseChart.symm_zero]), χ.left_inv (hOs hx₀)⟩
  by_cases hhigh : f p + stretch η (b - f p) (quad z) ≤ f x
  · exact Or.inl (D.exists_isExit_of_flowLine hz hz0 hτ hhigh)
  by_cases h1 : z.1 = 0
  · -- on the axis `x = 0` the curve comes from the critical point
    have e := D.isSlab.apply_eq hτ
    rw [D.apply_symm hz] at e
    have hq : 0 < quad z := by simpa using (isLive_zero hz0).1 h1
    obtain ⟨q', hq', hq'e⟩ : ∃ q' ∈ Icc 0 (quad z), stretch η (b - f p) q' = f x - f p :=
      intermediate_value_Icc hq.le (continuous_stretch η _).continuousOn
        ⟨by rw [stretch_of_le D.pos hd (by linarith [D.pos])]; linarith [hτ.nonneg],
          by linarith [not_le.1 hhigh]⟩
    have hq'0 : 0 < q' := by
      rcases hq'.1.lt_or_eq with h | h
      · exact h
      rw [← h, stretch_of_le D.pos hd (by linarith [D.pos])] at hq'e
      linarith [hτ.nonneg]
    have hz2 : z.2 ≠ 0 := fun h2 => hz0 (Prod.ext h1 h2)
    have hl : IsLive z (q' - quad z) := ⟨fun _ => by linarith, fun h2 => absurd h2 hz2⟩
    have hline := D.flowLine_curve (region_subset_wide D.pos hz) (sub_nonpos.2 hq'.2) hl
      (isLive_zero hz0) (by linarith [D.pos]) (by linarith [hz.2, D.pos])
    rw [stdCurve_zero] at hline
    refine Or.inl ⟨stdCurve z (q' - quad z), ⟨by simp [stdCurve, h1, D.pos.le], ?_⟩,
      Or.inr ⟨stdCurve_ne_zero hl, (hline.trans hτ).congr_time ?_⟩⟩
    · rw [quad_stdCurve hl]; linarith [hz.2, hq'.2]
    · rw [quad_stdCurve hl, show quad z + (q' - quad z) = q' by ring, hq'e]
      linarith
  · obtain ⟨y, hy, -⟩ := D.existsUnique_foot (region_subset_wide D.pos hz)
      (neg_le_quad_of_mem_region hz) h1
    exact key y _ (FlowLine.trans hy hτ)

/-- Feet are constant along the curves of the chart. -/
theorem isFoot_stdCurve (D : IsHandleDatum I J f X p a b e₀ e₁ χ ρ η) {z : U × V}
    (hz : z ∈ slab (2 * η) (2 * η)) (hq : -η ≤ quad z) (hz0 : z ≠ 0) {s : ℝ} (hl : IsLive z s)
    (hlow : -η ≤ quad z + s) (hhigh : quad z + s ≤ 2 * η) {y : F}
    (hy : IsFoot I f X p a e₀ χ z y) : IsFoot I f X p a e₀ χ (stdCurve z s) y := by
  have hq' := (abs_le.1 hz.1).2
  have hmem := IsMorseChart.stdCurve_mem_slab hz hl (abs_le.2 ⟨by linarith [D.pos], hhigh⟩)
  unfold IsFoot at hy ⊢
  rw [quad_stdCurve hl]
  rcases le_total 0 s with hs | hs
  · have hline := D.flowLine_curve hz hs (isLive_zero hz0) hl (by linarith) hhigh
    rw [stdCurve_zero, sub_zero] at hline
    exact (hy.trans hline).congr_time (by ring)
  · have hline := D.flowLine_curve hz hs hl (isLive_zero hz0) hlow (by linarith)
    rw [stdCurve_zero] at hline
    by_cases h1 : z.1 = 0
    · exfalso
      have e := D.isSlab.apply_eq hy
      obtain ⟨x, -, hx⟩ := hy.exists_split (σ := f p - η - a)
        ⟨by linarith [D.lt_low], by linarith⟩
      have := (D.isMorseChart.flowLine_backward D.isSlab D.wide_le hz hz0
        (hx.congr_time (show f p + quad z - a - (f p - η - a) = quad z + η by ring))
        (by linarith [D.pos])).1.1 h1
      linarith [D.pos]
    have h1' : (stdCurve z s).1 ≠ 0 := by
      intro h
      have := hl.stdRoot_sub_pos h1
      have e := (norm_sq_stdCurve hl).1
      rw [h, norm_zero] at e
      linarith
    obtain ⟨y', hy', -⟩ := D.existsUnique_foot hmem (by rw [quad_stdCurve hl]; exact hlow) h1'
    unfold IsFoot at hy'
    rw [quad_stdCurve hl] at hy'
    rw [D.eq_of_flowLine hy (hy'.trans hline)]
    exact hy'

end IsHandleDatum

end BordismPresentation.Handle
