/-
The arcs of a knot at a small pair of circles of an arc placed diagram.
-/
import Canon.Lemmas.FloerAnalysis.BP.CappedDisc
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcEnds

/-!
# The arcs at a small pair

A free stabilisation in a disc `χ`, clear up to radius five, is arc placed.  The lower arc which
ends at the new basepoint `χ 0` starts at `χ (-1)` and is homotopic off the knot to the segment
between them, because the only marks in the disc of the new lower circle are these two and the
disc bounded below caps it.  In the same way the upper arc from the new basepoint ends at `χ 1`.

## Main definitions and results

* `FloerAnalysis.BP.IsPlacedPair hf K U e`: the setting.
* `FloerAnalysis.BP.IsPlacedPair.exists_lower_arc`, `.exists_upper_arc`: the two arcs.
* `FloerAnalysis.BP.IsPlacedPair.exists_cap`: the surface with the new upper disc replaced.
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.BP

open Canon MOV

variable {M : ClosedOrientedManifold 3}

/-- A shadow is a path off `avoid` whose image is homotopic to the arc off the knot. -/
theorem HasShadow.exists_avoidingHomotopic {S : Type*} [TopologicalSpace S]
    {K : Circle → M.carrier} {A : Set M.carrier} {e : S → M.carrier} {avoid : Set S} {θ θ' : ℝ}
    (h : HasShadow K A e avoid θ θ') :
    ∃ σ : ℝ → S, ContinuousOn σ (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, σ s ∉ avoid) ∧
      e (σ 0) = K (Circle.exp θ) ∧ e (σ 1) = K (Circle.exp θ') ∧
      IsAvoidingHomotopic A (range K) (e ∘ σ)
        (fun s => K (Circle.exp ((1 - s) * θ + s * θ'))) := by
  obtain ⟨σ, G, hσ, hG, hav, hs, ht, hA, hB⟩ := h
  have h0 : e (σ 0) = K (Circle.exp θ) :=
    (hs 0 (left_mem_Icc.2 zero_le_one)).1.symm.trans (ht 0 (left_mem_Icc.2 zero_le_one)).1
  have h1 : e (σ 1) = K (Circle.exp θ') :=
    (hs 1 (right_mem_Icc.2 zero_le_one)).1.symm.trans (ht 0 (left_mem_Icc.2 zero_le_one)).2
  exact ⟨σ, hσ, hav, h0, h1, G, hG, hs,
    fun t ht' => ⟨(ht t ht').1.trans h0.symm, (ht t ht').2.trans h1.symm⟩, hA, hB⟩

/-- A path off `avoid` whose image is homotopic to the arc off the knot is a shadow. -/
theorem IsAvoidingHomotopic.hasShadow {S : Type*} [TopologicalSpace S]
    {K : Circle → M.carrier} {A : Set M.carrier} {e : S → M.carrier} {avoid : Set S} {θ θ' : ℝ}
    {σ : ℝ → S} (h : IsAvoidingHomotopic A (range K) (e ∘ σ)
      fun s => K (Circle.exp ((1 - s) * θ + s * θ'))) (hσ : ContinuousOn σ (Icc 0 1))
    (hav : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∉ avoid) : HasShadow K A e avoid θ θ' := by
  obtain ⟨hl, hr⟩ := h.ends
  obtain ⟨G, hG, hs, ht, hA, hB⟩ := h
  refine ⟨σ, G, hσ, hG, hav, hs, fun t ht' => ⟨(ht t ht').1.trans ?_, (ht t ht').2.trans ?_⟩,
    hA, hB⟩
  · simpa using hl.symm
  · simpa using hr.symm

variable {E : PointedDiagram} {y : Set E.Surface} {q : E.Surface} {χ : ℂ → E.Surface}
  {O : Set ℂ}

/-- The free stabilisation in the disc is arc placed and the disc is clear up to radius five. -/
structure IsPlacedPair (hf : IsFreeDisc E y q χ O) (K : Circle → M.carrier) (U : Set M.carrier)
    (e : E.Surface → M.carrier) : Prop where
  /-- The disc reaches radius five. -/
  subset : closedBall (0 : ℂ) 5 ⊆ O
  /-- It is clear up to radius five. -/
  clear : Disjoint (χ '' closedBall 0 5) (obstacles E y q)
  /-- The stabilisation is arc placed. -/
  placed : IsArcPlaced hf.stabilised (newPoints χ y q) K U e

namespace IsPlacedPair

variable {hf : IsFreeDisc E y q χ O} {K : Circle → M.carrier} {U : Set M.carrier}
  {e : E.Surface → M.carrier}

/-- The disc is continuous up to radius five. -/
theorem continuousOn (_hp : IsPlacedPair hf K U e) : ContinuousOn χ (closedBall 0 5) :=
  hf.isDisc.contMDiffOn.continuousOn.mono _hp.subset

/-- The disc is injective up to radius five. -/
theorem injOn (_hp : IsPlacedPair hf K U e) : InjOn χ (closedBall 0 5) :=
  hf.isDisc.injOn.mono _hp.subset

/-- A round disc within radius five has open interior in the surface. -/
theorem isOpen_image (hp : IsPlacedPair hf K U e) {c : ℂ} {ρ : ℝ}
    (h : closedBall c ρ ⊆ closedBall 0 5) : IsOpen (χ '' ball c ρ) :=
  hf.isDisc.isOpen_image isOpen_ball ((ball_subset_closedBall.trans h).trans hp.subset)

/-- The marks in the disc are its centre and `± 1`. -/
theorem mark_cases (hp : IsPlacedPair hf K U e) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 5)
    (hm : χ z ∈ range hf.stabilised.w ∪ newPoints χ y q) : z = 0 ∨ z = 1 ∨ z = -1 := by
  have hmem : ∀ c : ℂ, ‖c‖ ≤ 5 → χ z = χ c → z = c := fun c hc he =>
    hp.injOn hz (mem_closedBall_zero_iff.2 hc) he
  have hobs : χ z ∉ obstacles E y q := disjoint_left.1 hp.clear (mem_image_of_mem χ hz)
  rw [hf.range_w] at hm
  rcases hm with hw | (he | he) | hy
  · rcases hw with he | hw
    · exact Or.inl (hmem 0 (by simp) he)
    · exact absurd (Or.inl (Or.inr hw)) hobs
  · exact Or.inr (Or.inl (hmem 1 (by simp) he))
  · exact Or.inr (Or.inr (hmem (-1) (by simp) he))
  · exact absurd (Or.inr hy) hobs

/-- The points of the disc on the knot are its centre and `± 1`. -/
theorem knot_cases (hp : IsPlacedPair hf K U e) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 5)
    (hm : e (χ z) ∈ range K) : z = 0 ∨ z = 1 ∨ z = -1 :=
  hp.mark_cases hz (hp.placed.mark_of_mem_range hm)

/-- The centre and `± 1` are on the knot. -/
theorem knot_marks (hp : IsPlacedPair hf K U e) :
    e (χ 0) ∈ range K ∧ e (χ 1) ∈ range K ∧ e (χ (-1)) ∈ range K :=
  ⟨hp.placed.mark_mem_range (Or.inl (hf.range_w ▸ mem_insert _ _)),
    hp.placed.mark_mem_range (Or.inr (Or.inl (Or.inl rfl))),
    hp.placed.mark_mem_range (Or.inr (Or.inl (Or.inr rfl)))⟩

/-- The first circles of the stabilisation are the round ones, the first basepoint the centre. -/
theorem zero_eq (_hp : IsPlacedPair hf K U e) :
    hf.stabilised.lower 0 = discCircle χ (-(1 / 2)) ∧
      hf.stabilised.upper 0 = discCircle χ (1 / 2) ∧ hf.stabilised.w 0 = χ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [IsFingerDisc.pairData]

/-- A path in the disc of one of the new circles between marks, homotopic to an arc, gives the
homotopy from the segment. -/
theorem segment_homotopic (hp : IsPlacedPair hf K U e) {A : Set M.carrier}
    (hA : ∀ x, e x ∈ A) {c : ℂ} (hc : closedBall c 1 ⊆ closedBall 0 5)
    (hmarks : ∀ z ∈ closedBall c 1, z = 0 ∨ z = 1 ∨ z = -1 → z = c - 1 / 2 ∨ z = c + 1 / 2)
    (hends : e (χ (c - 1 / 2)) ∈ range K ∧ e (χ (c + 1 / 2)) ∈ range K)
    (hcap : ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ A \ range K ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (discCircle χ c u))
    {σ : ℝ → E.Surface} (hσ : ContinuousOn σ (Icc 0 1))
    (hin : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ χ '' ball c 1)
    (h0 : σ 0 = χ (c - 1 / 2)) (h1 : σ 1 = χ (c + 1 / 2)) {γ : ℝ → M.carrier}
    (hG : IsAvoidingHomotopic A (range K) (e ∘ σ) γ) :
    IsAvoidingHomotopic A (range K) (fun s => e (χ (c - 1 / 2 + s))) γ := by
  obtain ⟨F, hF, hFu⟩ := hcap
  refine .trans ?_ hG
  exact isAvoidingHomotopic_segment (hp.continuousOn.mono hc) (hp.injOn.mono hc)
    hp.placed.isEmbedding.continuous hA hF hFu
    (fun z hz hm => hmarks z hz (hp.knot_cases (hc hz) hm)) hσ hin h0 h1
    (fun s hs => hG.notMem hs) hends

/-- **The small lower arc** runs from `χ (-1)` to the centre, with the segment as shadow. -/
theorem exists_lower_arc (hp : IsPlacedPair hf K U e) :
    ∃ θ θ' : ℝ, θ < θ' ∧ K (Circle.exp θ) = e (χ (-1)) ∧ K (Circle.exp θ') = e (χ 0) ∧
      (∀ s ∈ Ioo θ θ', K (Circle.exp s) ∈ U) ∧
      IsAvoidingHomotopic (closure U) (range K) (fun s => e (χ (-1 + s)))
        (fun s => K (Circle.exp ((1 - s) * θ + s * θ'))) := by
  obtain ⟨θ, θ', hlt, ⟨x, hx, hxK⟩, h0', hopen, hsh⟩ := hp.placed.lower_arc 0
  obtain ⟨σ, hσ, hav, hs0, hs1, hG⟩ := hsh.exists_avoidingHomotopic
  have hsub : closedBall (-(1 / 2) : ℂ) 1 ⊆ closedBall 0 5 :=
    closedBall_subset_closedBall' (by norm_num)
  have hw := hp.zero_eq.2.2
  have hσ1 : σ 1 = χ 0 := hp.placed.isEmbedding.injective (by rw [hs1, h0', hw])
  have hin : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ χ '' ball (-(1 / 2)) 1 := fun s hs =>
    mem_image_ball_of_avoids (hp.continuousOn.mono hsub) (hp.isOpen_image hsub) hσ
      (fun r hr hm => hav r hr (mem_iUnion.2 ⟨0, by rwa [hp.zero_eq.1, range_discCircle]⟩))
      (right_mem_Icc.2 zero_le_one) (hσ1 ▸ mem_image_of_mem χ (by simp; norm_num)) hs
  obtain ⟨z, hz, hzσ⟩ := hin 0 (left_mem_Icc.2 zero_le_one)
  have hxσ : x = σ 0 := hp.placed.isEmbedding.injective (hxK.trans hs0.symm)
  have hzm : z = -1 := by
    rcases hp.mark_cases (hsub (ball_subset_closedBall hz))
      (Or.inr (by rwa [hzσ, ← hxσ])) with h | h | h
    · have hx0 : x = hf.stabilised.w 0 := by rw [hxσ, ← hzσ, h, hw]
      have hcross := hp.placed.crossesIn x hx
      rw [hx0] at hcross
      have hz0 : hf.stabilised.w 0 ∈ newPoints χ y q := hx0 ▸ hx
      rw [hw] at hz0
      rcases hz0 with (h' | h') | h'
      · exact absurd (hp.injOn (by simp) (by simp) h') (by norm_num)
      · exact absurd (hp.injOn (by simp) (by simp) h') (by norm_num)
      · exact absurd (Or.inr h') (disjoint_left.1 hp.clear (mem_image_of_mem χ (by simp)))
    · rw [h, mem_ball, Complex.dist_eq] at hz
      norm_num at hz
    · exact h
  have hσ0 : σ 0 = χ (-1) := by rw [← hzσ, hzm]
  refine ⟨θ, θ', hlt, by rw [← hs0, hσ0], by rw [h0', hw], hopen, ?_⟩
  have hseg := hp.segment_homotopic (A := closure U) (c := -(1 / 2))
    (fun p => (hp.placed.range_eq ▸ mem_range_self p : e p ∈ frontier U).1) hsub
    (fun w hw' hcases => by
      rcases hcases with h | h | h <;> subst h
      · exact Or.inr (by norm_num)
      · rw [mem_closedBall, Complex.dist_eq] at hw'
        norm_num at hw'
      · exact Or.inl (by norm_num))
    ⟨by norm_num; exact hp.knot_marks.2.2, by norm_num; exact hp.knot_marks.1⟩
    (hp.placed.lower_null 0) hσ hin
    (by rw [hσ0]; norm_num) (by rw [hσ1]; norm_num) hG
  exact hseg.congr (fun s _ => by norm_num) fun s _ => rfl

/-- **The small upper arc** runs from the centre to `χ 1`, with the segment as shadow. -/
theorem exists_upper_arc (hp : IsPlacedPair hf K U e) :
    ∃ θ θ' : ℝ, θ < θ' ∧ K (Circle.exp θ) = e (χ 0) ∧ K (Circle.exp θ') = e (χ 1) ∧
      (∀ s ∈ Ioo θ θ', K (Circle.exp s) ∉ closure U) ∧
      IsAvoidingHomotopic Uᶜ (range K) (fun s => e (χ s))
        (fun s => K (Circle.exp ((1 - s) * θ + s * θ'))) := by
  obtain ⟨θ, θ', hlt, ⟨x, hx, hxK⟩, h0', hopen, hsh⟩ := hp.placed.upper_arc 0
  obtain ⟨σ, hσ, hav, hs0, hs1, hG⟩ := hsh.exists_avoidingHomotopic
  have hsub : closedBall (1 / 2 : ℂ) 1 ⊆ closedBall 0 5 :=
    closedBall_subset_closedBall' (by norm_num)
  have hw := hp.zero_eq.2.2
  have hσ0 : σ 0 = χ 0 := hp.placed.isEmbedding.injective (by rw [hs0, h0', hw])
  have hin : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ χ '' ball (1 / 2) 1 := fun s hs =>
    mem_image_ball_of_avoids (hp.continuousOn.mono hsub) (hp.isOpen_image hsub) hσ
      (fun r hr hm => hav r hr (mem_iUnion.2 ⟨0, by rwa [hp.zero_eq.2.1, range_discCircle]⟩))
      (left_mem_Icc.2 zero_le_one) (hσ0 ▸ mem_image_of_mem χ (by simp; norm_num)) hs
  obtain ⟨z, hz, hzσ⟩ := hin 1 (right_mem_Icc.2 zero_le_one)
  have hxσ : x = σ 1 := hp.placed.isEmbedding.injective (hxK.trans hs1.symm)
  have hzm : z = 1 := by
    rcases hp.mark_cases (hsub (ball_subset_closedBall hz))
      (Or.inr (by rwa [hzσ, ← hxσ])) with h | h | h
    · have hz0 : χ 0 ∈ newPoints χ y q := by rwa [← h, hzσ, ← hxσ]
      rcases hz0 with (h' | h') | h'
      · exact absurd (hp.injOn (by simp) (by simp) h') (by norm_num)
      · exact absurd (hp.injOn (by simp) (by simp) h') (by norm_num)
      · exact absurd (Or.inr h') (disjoint_left.1 hp.clear (mem_image_of_mem χ (by simp)))
    · exact h
    · rw [h, mem_ball, Complex.dist_eq] at hz
      norm_num at hz
  have hσ1 : σ 1 = χ 1 := by rw [← hzσ, hzm]
  refine ⟨θ, θ', hlt, by rw [h0', hw], by rw [← hs1, hσ1], hopen, ?_⟩
  have hseg := hp.segment_homotopic (A := Uᶜ) (c := 1 / 2)
    (fun p => (hp.placed.mem_closure_diff p).2) hsub
    (fun w hw' hcases => by
      rcases hcases with h | h | h <;> subst h
      · exact Or.inl (by norm_num)
      · exact Or.inr (by norm_num)
      · rw [mem_closedBall, Complex.dist_eq] at hw'
        norm_num at hw')
    ⟨by norm_num; exact hp.knot_marks.1, by norm_num; exact hp.knot_marks.2.1⟩
    (hp.placed.upper_null 0) hσ hin
    (by rw [hσ0]; norm_num) (by rw [hσ1]; norm_num) hG
  exact hseg.congr (fun s _ => by norm_num) fun s _ => rfl

/-- **The capped surface.**  The disc of the new upper circle is replaced by the disc it bounds
outside: the new map of the surface stays outside the side, is the old one off the open disc and
meets the knot only where that does, off the closed disc. -/
theorem exists_cap (hp : IsPlacedPair hf K U e) :
    ∃ c : E.Surface → M.carrier, Continuous c ∧ (∀ x, c x ∈ Uᶜ) ∧
      (∀ x ∉ χ '' ball (1 / 2) 1, c x = e x) ∧
      ∀ x, c x ∈ range K → x ∉ χ '' closedBall (1 / 2) 1 ∧ e x ∈ range K := by
  classical
  obtain ⟨F, hF, hFu⟩ := hp.placed.upper_null 0
  have hsub : closedBall (1 / 2 : ℂ) 1 ⊆ closedBall 0 5 :=
    closedBall_subset_closedBall' (by norm_num)
  set C := χ '' closedBall (1 / 2 : ℂ) 1
  have hC : IsClosed C :=
    ((isCompact_closedBall _ _).image_of_continuousOn (hp.continuousOn.mono hsub)).isClosed
  have hinj := hp.injOn.mono hsub
  let pr : ℂ → closedBall (0 : ℂ) 1 := fun z => ⟨(max 1 ‖z‖)⁻¹ • z, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
      inv_mul_le_one₀ (by positivity)]
    exact le_max_right _ _⟩
  have hprc : Continuous pr := Continuous.subtype_mk
    (((continuous_const.max continuous_norm).inv₀ fun z => by positivity).smul continuous_id) _
  set c := fun x => if x ∈ C then F (pr (invFunOn χ (closedBall (1 / 2) 1) x - 1 / 2)) else e x
    with hc
  have hout : ∀ x ∉ χ '' ball (1 / 2 : ℂ) 1, c x = e x := by
    intro x hx
    by_cases hm : x ∈ C
    · obtain ⟨z, hz, rfl⟩ := hm
      have hsph : ‖z - 1 / 2‖ = 1 := by
        rcases (mem_closedBall.1 hz).lt_or_eq with h | h
        · exact absurd (mem_image_of_mem χ (mem_ball.2 h)) hx
        · rwa [← dist_eq_norm]
      have hpr : (pr (z - 1 / 2) : ℂ) = (⟨z - 1 / 2, mem_sphere_zero_iff_norm.2 hsph⟩ : Circle) :=
        by show (max 1 ‖z - 1 / 2‖)⁻¹ • (z - 1 / 2) = z - 1 / 2; rw [hsph, max_self, inv_one, one_smul]
      have hm' : χ z ∈ C := mem_image_of_mem χ hz
      simp only [hc, if_pos hm', hinj.leftInvOn_invFunOn hz]
      rw [hFu _ _ hpr, hp.zero_eq.2.1]
      exact congrArg (fun w => e (χ w)) (add_sub_cancel _ _)
    · exact if_neg hm
  have ho := hp.isOpen_image hsub
  refine ⟨c, ?_, fun x => ?_, hout, fun x hx => ?_⟩
  · have hu : C ∪ (χ '' ball (1 / 2 : ℂ) 1)ᶜ = univ := eq_univ_of_forall fun x =>
      (em (x ∈ χ '' ball (1 / 2 : ℂ) 1)).imp (fun h => image_mono ball_subset_closedBall h) id
    rw [← continuousOn_univ, ← hu]
    refine ContinuousOn.union_of_isClosed ?_ (hp.placed.isEmbedding.continuous.continuousOn.congr
      hout) hC ho.isClosed_compl
    exact (F.continuous.comp_continuousOn (hprc.comp_continuousOn
      ((Jordan.continuousOn_invFunOn (isCompact_closedBall _ _) (hp.continuousOn.mono hsub)
        hinj).sub continuousOn_const))).congr fun x hx => if_pos hx
  · by_cases hm : x ∈ C
    · simp only [hc, if_pos hm]
      exact (hF (mem_range_self _)).1
    · simp only [hc, if_neg hm]
      exact (hp.placed.mem_closure_diff x).2
  · by_cases hm : x ∈ C
    · simp only [hc, if_pos hm] at hx
      exact absurd hx (hF (mem_range_self _)).2
    · simp only [hc, if_neg hm] at hx
      exact ⟨hm, hx⟩

end IsPlacedPair

end FloerAnalysis.BP

end
