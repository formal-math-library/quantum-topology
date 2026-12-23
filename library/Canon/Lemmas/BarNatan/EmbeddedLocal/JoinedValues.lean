/-
The values of four joined arcs with marks on three of them.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.JoinedCoefficients
import Canon.Lemmas.BarNatan.EmbeddedLocal.MarkedValue

/-!
# The values of four joined arcs

Four arcs in the disc lie in the four quadrants.  If the boundary points of all arcs but the second
one are marked, then a surface in which the second arc is joined to a neighbour has the value one,
and a surface in which it is joined to none has the value zero.

## Main definitions and results

* `RefinedNotions.EmbeddedLocal.firstArc`: the arc in the first quadrant.
* `RefinedNotions.EmbeddedLocal.exists_value_joinedArcs`: these values.
-/

open Set Metric BarNatan BarNatan.CylinderCobordism BarNatan.EmbeddedCob3 BarNatan.Underlying

noncomputable section

namespace RefinedNotions.EmbeddedLocal

/-! ### The arcs -/

/-- The arc in the first quadrant. -/
def firstArc : Set ℂ := {z ∈ fourArcs | 0 < z.re ∧ 0 < z.im}

/-- The condition on the absolute value of a point of the arc. -/
theorem norm_le_one_iff_of_mul_eq {z : ℂ} (h : 64 * (z.re * z.im) = 1) :
    ‖z‖ ≤ 1 ↔ 4096 * (z.re ^ 2) ^ 2 + 1 ≤ 4096 * z.re ^ 2 := by
  have h1 : 4096 * z.re ^ 2 * z.im ^ 2 = 1 := by linear_combination (64 * (z.re * z.im) + 1) * h
  rw [← sq_le_one_iff₀ (norm_nonneg z), Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
  constructor <;> intro h2
  · nlinarith [sq_nonneg z.re]
  · by_contra! h3
    nlinarith [sq_nonneg z.re]

/-- The arc in the first quadrant is connected. -/
theorem isPreconnected_firstArc : IsPreconnected firstArc := by
  set J : Set ℝ := {x | 0 < x ∧ 4096 * (x ^ 2) ^ 2 + 1 ≤ 4096 * x ^ 2}
  have hJ : OrdConnected J := ordConnected_iff.2 fun x hx y hy hxy w hw => by
    refine ⟨hx.1.trans_le hw.1, ?_⟩
    have h1 : x ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ hx.1.le hw.1 2
    have h2 : w ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (hx.1.le.trans hw.1) hw.2 2
    have h3 := hx.2
    have h4 := hy.2
    generalize x ^ 2 = u at *
    generalize w ^ 2 = v at *
    generalize y ^ 2 = u' at *
    rcases (h1.trans h2).eq_or_lt with h5 | h5
    · rw [← h5] at h2
      rwa [← le_antisymm h1 h2]
    · by_contra! h6
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  have h : firstArc = (fun x : ℝ => (⟨x, 1 / (64 * x)⟩ : ℂ)) '' J := by
    ext z
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      have h5 : 64 * (z.re * z.im) = 1 :=
        (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 h2
      exact ⟨z.re, ⟨h3, (norm_le_one_iff_of_mul_eq h5).1 h1⟩, Complex.ext rfl (by
        rw [div_eq_iff (by positivity)]
        linarith)⟩
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      have h3 : 64 * (x * (1 / (64 * x))) = 1 := by field_simp
      exact ⟨⟨(norm_le_one_iff_of_mul_eq (z := ⟨x, 1 / (64 * x)⟩) h3).2 h2, by
        rw [h3, one_pow]⟩, h1, by positivity⟩
  rw [h]
  refine hJ.isPreconnected.image _ ?_
  have h1 : ContinuousOn (fun x : ℝ => (x, 1 / (64 * x))) J := continuousOn_id.prodMk
    (continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun x hx =>
      (mul_pos (by norm_num) hx.1).ne')
  exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn h1

/-- The arc in the first quadrant reaches the circle. -/
theorem exists_mem_firstArc_norm : ∃ z ∈ firstArc, ‖z‖ = 1 := by
  have h1 : √(1023 / 1024) ^ 2 = (1023 / 1024 : ℝ) := Real.sq_sqrt (by norm_num)
  have h2 : 0 ≤ √(1023 / 1024 : ℝ) := Real.sqrt_nonneg _
  set u : ℝ := (1 + √(1023 / 1024)) / 2 with hu
  have hu0 : 0 < u := by positivity
  have h3 : √u ^ 2 = u := Real.sq_sqrt hu0.le
  have h4 : 0 < √u := Real.sqrt_pos.2 hu0
  have h5 : 64 * (√u * (1 / (64 * √u))) = 1 := by field_simp
  have h6 : ‖(⟨√u, 1 / (64 * √u)⟩ : ℂ)‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, div_pow, mul_pow]
    simp only [h3]
    rw [hu]
    field_simp
    nlinarith
  exact ⟨_, ⟨⟨h6.le, by
    simp only [h5, one_pow]⟩, h4, by positivity⟩, h6⟩

/-- A quarter turn keeps the four arcs. -/
theorem pow_mul_mem_fourArcs_iff {k : ℕ} {z : ℂ} : Complex.I ^ k * z ∈ fourArcs ↔ z ∈ fourArcs := by
  have h : (64 * ((Complex.I ^ k * z).re * (Complex.I ^ k * z).im)) ^ 2 =
      (64 * (z.re * z.im)) ^ 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← ih, pow_succ' Complex.I, mul_assoc, Complex.I_mul_re, Complex.I_mul_im]
      ring
  unfold fourArcs
  rw [mem_ofPred_eq, mem_ofPred_eq, h]
  simp

/-- Every point of the four arcs lies on the first one, up to quarter turns. -/
theorem exists_mem_firstArc {w : ℂ} (hw : w ∈ fourArcs) :
    ∃ z ∈ firstArc, ∃ k < 4, w = Complex.I ^ k * z := by
  have h0 : w.re ≠ 0 ∧ w.im ≠ 0 := by
    refine mul_ne_zero_iff.1 fun h => ?_
    have := hw.2
    rw [h] at this
    norm_num at this
  have key : ∀ z : ℂ, ∀ k < 4, w = Complex.I ^ k * z → 0 < z.re → 0 < z.im →
      ∃ z ∈ firstArc, ∃ k < 4, w = Complex.I ^ k * z := fun z k hk h h1 h2 =>
    ⟨z, ⟨pow_mul_mem_fourArcs_iff.1 (h ▸ hw), h1, h2⟩, k, hk, h⟩
  rcases h0.1.lt_or_gt with h1 | h1 <;> rcases h0.2.lt_or_gt with h2 | h2
  · exact key (-w) 2 (by norm_num) (by simp) (by simpa) (by simpa)
  · exact key ⟨w.im, -w.re⟩ 1 (by norm_num) (Complex.ext (by simp) (by simp)) h2 (by simpa)
  · exact key ⟨-w.im, w.re⟩ 3 (by norm_num) (Complex.ext (by simp [pow_succ]) (by simp [pow_succ]))
      (by simpa) h1
  · exact key w 0 (by norm_num) (by simp) h1 h2

/-! ### The part over the second quadrant -/

/-- The points over the second quadrant. -/
def overSecond : Set (ℂ × ℝ) := {q | q.1.re < 0 ∧ 0 < q.1.im}

/-- A component does not leave the second quadrant if the set does not meet its boundary. -/
theorem connectedComponentIn_subset_overSecond {F : Set (ℂ × ℝ)}
    (hF : ∀ q ∈ F, q ∉ overSecond → 0 < q.1.re ∨ q.1.im < 0) {p : ℂ × ℝ} (hp : p ∈ F)
    (h : p ∈ overSecond) : connectedComponentIn F p ⊆ overSecond := by
  have hre : Continuous fun q : ℂ × ℝ => q.1.re := Complex.continuous_re.comp continuous_fst
  have him : Continuous fun q : ℂ × ℝ => q.1.im := Complex.continuous_im.comp continuous_fst
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
    ((isOpen_lt hre continuous_const).inter (isOpen_lt continuous_const him))
    ((isOpen_lt continuous_const hre).union (isOpen_lt him continuous_const))
    (disjoint_left.2 fun q (h : q.1.re < 0 ∧ 0 < q.1.im) (h' : 0 < q.1.re ∨ q.1.im < 0) =>
      h'.elim (lt_asymm h.1) (lt_asymm h.2)) (fun q hq => ?_) ⟨p, mem_connectedComponentIn hp, h⟩
  by_cases hq' : q ∈ overSecond
  · exact Or.inl hq'
  · exact Or.inr (hF q (connectedComponentIn_subset _ _ hq) hq')

/-- If the tube is elsewhere, then the sheet over the second quadrant is a component. -/
theorem connectedComponentIn_joinedArcs_eq {k : ℕ} (hk : k = 2 ∨ k = 3) {p : ℂ × ℝ}
    (hp : p ∈ joinedArcs k) (h : p ∈ overSecond) :
    connectedComponentIn (joinedArcs k) p ⊆ overSecond ∧
      connectedComponentIn (joinedArcs k) p = connectedComponentIn (curtain fourArcs) p := by
  have hle : ∀ q ∈ overSecond, ((-Complex.I) ^ k * q.1).im ≤ 0 := by
    rintro q ⟨h1, h2⟩
    rcases hk with rfl | rfl
    · simpa using h2.le
    · simpa [pow_succ] using h1.le
  have hiff : ∀ q ∈ overSecond, q ∈ joinedArcs k ↔ q ∈ curtain fourArcs := fun q hq => by
    have h1 := hle q hq
    change q ∈ solidCylinder ∧ _ = 1 - 2 * Real.smoothTransition _ ↔
      (‖q.1‖ ≤ 1 ∧ (64 * (q.1.re * q.1.im)) ^ 2 = 1) ∧ q.2 ∈ Icc (0 : ℝ) 1
    rw [Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_nonneg (16 * q.2 - 8)]), mul_zero,
      sub_zero, mem_solidCylinder']
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  have h1 : connectedComponentIn (joinedArcs k) p ⊆ overSecond := by
    refine connectedComponentIn_subset_overSecond (fun q hq hq' => ?_) hp h
    by_cases h0 : q.1.re * q.1.im = 0
    · have := im_pos_of_mem_joinedArcs hq h0
      rcases hk with rfl | rfl
      · exact Or.inr (by simpa using this)
      · exact Or.inl (by simpa [pow_succ] using this)
    · by_contra! h2
      exact hq' ⟨lt_of_le_of_ne h2.1 (left_ne_zero_of_mul h0),
        lt_of_le_of_ne h2.2 (right_ne_zero_of_mul h0).symm⟩
  have h2 : connectedComponentIn (curtain fourArcs) p ⊆ overSecond := by
    refine connectedComponentIn_subset_overSecond (fun q hq hq' => ?_) ((hiff p h).1 hp) h
    have h0 : q.1.re * q.1.im ≠ 0 := fun h0 => by
      have := hq.1.2
      rw [h0] at this
      norm_num at this
    by_contra! h2
    exact hq' ⟨lt_of_le_of_ne h2.1 (left_ne_zero_of_mul h0),
      lt_of_le_of_ne h2.2 (right_ne_zero_of_mul h0).symm⟩
  refine ⟨h1, Subset.antisymm ?_ ?_⟩
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hp)
      fun q hq => (hiff q (h1 hq)).1 (connectedComponentIn_subset _ _ hq)
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn ((hiff p h).1 hp))
      fun q hq => (hiff q (h2 hq)).2 (connectedComponentIn_subset _ _ hq)

/-! ### The values -/

/-- Two points of one arc lie on one component of a surface that contains the arcs. -/
theorem pow_mul_mem_connectedComponentIn {F : Set (ℂ × ℝ)} (hF : ∀ z ∈ fourArcs, (z, (0 : ℝ)) ∈ F)
    {z w : ℂ} (hz : z ∈ firstArc) (hw : w ∈ firstArc) (k : ℕ) :
    (Complex.I ^ k * w, (0 : ℝ)) ∈ connectedComponentIn F (Complex.I ^ k * z, 0) := by
  have hc : Continuous fun z : ℂ => (Complex.I ^ k * z, (0 : ℝ)) := by fun_prop
  refine (isPreconnected_firstArc.image _ hc.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem _ hz) (image_subset_iff.2 fun v hv => hF _ ?_) (mem_image_of_mem _ hw)
  exact pow_mul_mem_fourArcs_iff.2 hv.1

/-- The point in the middle of the first arc. -/
theorem corner_mem_firstArc : (⟨1 / 8, 1 / 8⟩ : ℂ) ∈ firstArc := by
  refine ⟨⟨(Complex.norm_le_abs_re_add_abs_im _).trans ?_, ?_⟩, ?_, ?_⟩ <;> norm_num

variable {n : ℕ} {b : Fin n → ℂ} (hb : StrictMono fun i => (b i).arg)
  (hS : IsSmoothing (range b) fourArcs)

/-- **The values of the four surfaces**, with marks on all arcs but the second one. -/
theorem exists_value_joinedArcs :
    ∃ φ : (Cob3l.of (smoothing hb hS) ⟶ Cob3l.of (smoothing hb hS)) →+ ℤ,
      ∀ j < 4, ∀ X, IsUnderlying hb hS hS (joinedArcs j) X →
        φ (Cob3l.homMk X) = if j < 2 then 1 else 0 := by
  classical
  obtain ⟨z₀, hz₀, hn₀⟩ := exists_mem_firstArc_norm
  have hB : fourArcs ∩ sphere 0 1 = range b := hS.2.2.2.2
  have hport : ∀ m : ℕ, ∃ i, b i = Complex.I ^ m * z₀ := fun m => by
    have h : Complex.I ^ m * z₀ ∈ range b := hB ▸ ⟨pow_mul_mem_fourArcs_iff.2 hz₀.1, by simp [hn₀]⟩
    exact h
  have hloop : (smoothing hb hS).Loop → False := by
    rintro ⟨K, ⟨w, hw, rfl⟩, hK⟩
    obtain ⟨z, hz, m, -, rfl⟩ := exists_mem_firstArc hw
    have hc : Continuous fun z : ℂ => Complex.I ^ m * z := by fun_prop
    have h := (isPreconnected_firstArc.image _ hc.continuousOn).subset_connectedComponentIn
      (F := fourArcs) (mem_image_of_mem _ hz)
      (image_subset_iff.2 fun v hv => pow_mul_mem_fourArcs_iff.2 hv.1) (mem_image_of_mem _ hz₀)
    exact disjoint_left.1 hK h (by simp [hn₀])
  obtain ⟨φ, hφ⟩ := Cob3l.exists_markedValue (O := smoothing hb hS) (O' := smoothing hb hS)
    (Finset.univ.filter fun x => ∃ i, x = Sum.inl i ∧ ¬ ((b i).re < 0 ∧ 0 < (b i).im))
  refine ⟨φ, fun j hj X hX => ?_⟩
  have hC : IsCobordism (range b) fourArcs fourArcs (joinedArcs j) :=
    hB ▸ (isCobordism_joinedArcs j).1
  have hF : ∀ z ∈ fourArcs, (z, (0 : ℝ)) ∈ joinedArcs j := fun z => (hC.2.2.2.2.2.1 z).2
  have hcl := (closed_eq_zero_iff hC hX).2 (closedPieces_joinedArcs j)
  have hedge : ∀ {C}, IsCobordism (range b) fourArcs fourArcs C → ∀ i : Fin n,
      component C (edge hb hS hS (Sum.inl i)) = connectedComponentIn C (b i, 0) := fun hC i =>
    component_eq (isConnected_edge hb hS hS _).isPreconnected (edge_subset hb hS hC _)
      ⟨rfl, by simp⟩
  have hrel : ∀ {C X}, IsCobordism (range b) fourArcs fourArcs C → IsUnderlying hb hS hS C X →
      ∀ i i' : Fin n, X.rel.r (Sum.inl i) (Sum.inl i') ↔
        (b i', (0 : ℝ)) ∈ connectedComponentIn C (b i, 0) := fun hC hX i i' => by
    rw [hX.rel_iff, hedge hC, hedge hC]
    refine ⟨fun h => h ▸ mem_connectedComponentIn ((hC.2.2.2.2.2.1 _).2 ?_),
      connectedComponentIn_eq⟩
    exact (hB.symm.subset ⟨i', rfl⟩).1
  split_ifs with hj2
  · refine (hφ X hcl).1 fun x => ?_
    rcases x with i | K | K
    · by_cases hi : (b i).re < 0 ∧ 0 < (b i).im
      · -- a boundary point of the second arc
        have h1 : Complex.I ^ 1 * (-Complex.I * b i) = b i := by
          rw [← mul_assoc]
          simp
        have h2 : -Complex.I * b i ∈ firstArc := by
          refine ⟨(pow_mul_mem_fourArcs_iff (k := 1)).1 ?_, by simpa using hi.2,
            by simpa using hi.1⟩
          rw [h1]
          exact (hB.symm.subset ⟨i, rfl⟩).1
        have h3 := pow_mul_mem_connectedComponentIn hF h2 corner_mem_firstArc 1
        rw [h1] at h3
        obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
        · obtain ⟨i', hi'⟩ := hport 0
          refine ⟨Sum.inl i', Finset.mem_filter.2 ⟨Finset.mem_univ _, i', rfl, fun h => ?_⟩,
            (hrel hC hX i i').2 ?_⟩
          · rw [hi'] at h
            exact lt_asymm hz₀.2.1 (by simpa using h.1)
          · have h4 := mem_connectedComponentIn_joinedArcs_zero
            have h5 := pow_mul_mem_connectedComponentIn hF corner_mem_firstArc hz₀ 0
            have h6 : Complex.I ^ 1 * (⟨1 / 8, 1 / 8⟩ : ℂ) = ⟨-(1 / 8), 1 / 8⟩ :=
              Complex.ext (by simp) (by simp)
            rw [h6] at h3
            rw [hi', connectedComponentIn_eq h3, ← connectedComponentIn_eq h4]
            simpa using h5
        · obtain ⟨i', hi'⟩ := hport 2
          refine ⟨Sum.inl i', Finset.mem_filter.2 ⟨Finset.mem_univ _, i', rfl, fun h => ?_⟩,
            (hrel hC hX i i').2 ?_⟩
          · rw [hi'] at h
            exact lt_asymm hz₀.2.2 (by simpa using h.2)
          · have h4 := turn_mem_connectedComponentIn 1 mem_connectedComponentIn_joinedArcs_zero
            have h5 := pow_mul_mem_connectedComponentIn hF corner_mem_firstArc hz₀ 2
            have h6 : Complex.I ^ 1 * (⟨-(1 / 8), 1 / 8⟩ : ℂ) = Complex.I ^ 2 * ⟨1 / 8, 1 / 8⟩ :=
              Complex.ext (by simp [pow_succ]) (by simp [pow_succ])
            rw [hi', connectedComponentIn_eq h3, connectedComponentIn_eq h4]
            simp only [h6]
            exact h5
      · exact ⟨Sum.inl i, Finset.mem_filter.2 ⟨Finset.mem_univ _, i, rfl, hi⟩, X.rel.refl _⟩
    · exact (hloop K).elim
    · exact (hloop K).elim
  · obtain ⟨i, hi⟩ := hport 1
    have hi2 : (b i, (0 : ℝ)) ∈ overSecond := by
      rw [hi]
      exact ⟨by simpa using hz₀.2.2, by simpa using hz₀.2.1⟩
    obtain ⟨h1, h2⟩ := connectedComponentIn_joinedArcs_eq (by omega : j = 2 ∨ j = 3)
      (hF _ (hB.symm.subset ⟨i, rfl⟩).1) hi2
    refine (hφ X hcl).2 (Sum.inl i) ?_ fun y hy h => ?_
    · have h3 := isUnderlying_curtain (hb := hb) (hS := hS)
      have hC' := isCobordism_curtain hS
      have hcls : X.cls (Sum.inl i) = (Cobordism.id (smoothing hb hS)).cls (Sum.inl i) := by
        ext y
        rw [Cobordism.mem_cls, Cobordism.mem_cls]
        rcases y with i' | K | K
        · rw [hrel hC hX, hrel hC' h3, h2]
        · exact (hloop K).elim
        · exact (hloop K).elim
      have h4 := hX.euler_eq (Sum.inl i)
      have h5 := h3.euler_eq (Sum.inl i)
      rw [hedge hC, h2, ← hedge hC', h5, hcls] at h4
      have h6 : (Cobordism.id (smoothing hb hS)).genus (Sum.inl i) = 0 := rfl
      rw [h6] at h4
      omega
    · obtain ⟨-, i', rfl, hi'⟩ := Finset.mem_filter.1 hy
      exact hi' (h1 ((hrel hC hX i i').1 h))

end RefinedNotions.EmbeddedLocal
