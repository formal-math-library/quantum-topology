/-
The shadows of the upper arcs pushed off the footprint of a finger.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscPush
import Canon.Lemmas.FloerAnalysis.BP.Proofs.FingerPlaced

/-!
# Upper shadows off the footprint

The shadows of the upper arcs of a placed pair miss the disc of the new upper circle.  Over the
surface with that disc capped the only mark within three of `χ (-1)` is that point, so they are
pushed out of the disc of radius three about it: to shadows off the footprint of the finger, and
for the arc that ends there to one whose last part is the real radius from the left.

## Main results

* `FloerAnalysis.BP.IsFingerPair.hasShadow_pushed`: the arcs with both ends far away.
* `FloerAnalysis.BP.IsFingerPair.exists_shadow_into`: the arc into `χ (-1)`.
-/

noncomputable section

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.BP

open Canon MOV

variable {M : ClosedOrientedManifold 3} {E : PointedDiagram} {y : Set E.Surface} {q : E.Surface}
  {χ : ℂ → E.Surface} {O : Set ℂ} {hf : IsFreeDisc E y q χ O} {K : Circle → M.carrier}
  {U : Set M.carrier} {e : E.Surface → M.carrier}

/-- The disc of radius three about `-1` is within radius five. -/
theorem closedBall_neg_one_subset : closedBall (-1 : ℂ) 3 ⊆ closedBall (0 : ℂ) 5 :=
  closedBall_subset_closedBall' (by norm_num)

/-- The disc of the new upper circle is inside the disc of radius three about `-1`. -/
theorem closedBall_half_subset : closedBall (1 / 2 : ℂ) 1 ⊆ ball (-1 : ℂ) 3 :=
  closedBall_subset_ball' (by rw [Complex.dist_eq]; norm_num)

namespace IsPlacedPair

/-- In the capped surface the centre is the only point of the disc about `-1` on the knot. -/
theorem cap_notMem (hp : IsPlacedPair hf K U e) {c : E.Surface → M.carrier}
    (hc : ∀ x, c x ∈ range K → x ∉ χ '' closedBall (1 / 2) 1 ∧ e x ∈ range K) {z : ℂ}
    (hz : z ∈ closedBall (-1 : ℂ) 3) (hne : z ≠ -1) : c (χ z) ∉ range K := fun hm => by
  obtain ⟨hout, hK⟩ := hc _ hm
  rcases hp.knot_cases (closedBall_neg_one_subset hz) hK with h | h | h
  · exact hout (mem_image_of_mem χ (by rw [h, mem_closedBall, Complex.dist_eq]; norm_num))
  · exact hout (mem_image_of_mem χ (by rw [h, mem_closedBall, Complex.dist_eq]; norm_num))
  · exact hne h

/-- A path off the upper circles which somewhere is outside the disc of the new upper circle is
outside it always. -/
theorem notMem_upper_disc (hp : IsPlacedPair hf K U e) {σ : ℝ → E.Surface}
    (hσ : ContinuousOn σ (Icc 0 1))
    (hav : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∉ ⋃ j, range (hf.stabilised.upper j)) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hout : σ s₀ ∉ χ '' closedBall (1 / 2) 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : σ s ∉ χ '' closedBall (1 / 2) 1 := by
  have hsub : closedBall (1 / 2 : ℂ) 1 ⊆ closedBall 0 5 :=
    (closedBall_half_subset.trans ball_subset_closedBall).trans closedBall_neg_one_subset
  have hrim : ∀ r ∈ Icc (0 : ℝ) 1, σ r ∉ χ '' sphere (1 / 2) 1 := fun r hr hm =>
    hav r hr (mem_iUnion.2 ⟨0, by rwa [hp.zero_eq.2.1, range_discCircle]⟩)
  rintro ⟨z, hz, hzs⟩
  rcases (mem_closedBall.1 hz).lt_or_eq with hlt | heq
  · exact hout (image_mono ball_subset_closedBall
      (mem_image_ball_of_avoids (hp.continuousOn.mono hsub) (hp.isOpen_image hsub) hσ hrim hs
        ⟨z, mem_ball.2 hlt, hzs⟩ hs₀))
  · exact hrim s hs ⟨z, heq, hzs⟩

/-- A point far from the centre is outside the discs within radius five. -/
theorem notMem_of_far (_hp : IsPlacedPair hf K U e) {x : E.Surface}
    (hx : x ∉ χ '' closedBall 0 5) {c : ℂ} {ρ : ℝ} (h : closedBall c ρ ⊆ closedBall 0 5) :
    x ∉ χ '' closedBall c ρ ∧ x ∉ χ '' ball c ρ :=
  ⟨fun hm => hx (image_mono h hm), fun hm => hx (image_mono (ball_subset_closedBall.trans h) hm)⟩

/-- The upper circles without the pair are far away. -/
theorem notMem_upper_of_disc (hp : IsPlacedPair hf K U e) {x : E.Surface}
    (hx : x ∈ χ '' closedBall 0 5) : x ∉ ⋃ j, range (E.upper j) := fun hm =>
  disjoint_left.1 hp.clear hx (Or.inl (Or.inl (Or.inr hm)))

/-- The upper circles without the pair are among those with it. -/
theorem upper_subset (_hp : IsPlacedPair hf K U e) :
    (⋃ j, range (E.upper j)) ⊆ ⋃ j, range (hf.stabilised.upper j) :=
  iUnion_subset fun j => fun x hx => mem_iUnion.2 ⟨j.succ, by simpa using hx⟩

end IsPlacedPair

namespace IsFingerPair

variable {hp : IsPlacedPair hf K U e} {θ θ' r : ℝ} {ψ : EuclideanSpace ℝ (Fin 3) → M.carrier}
  {h : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier}

/-- A point of the pushed shadow outside the open disc about `-1` is off the footprint, and
there the cap and the push change nothing. -/
theorem fixed_of_notMem (hm : IsFingerPair hp θ θ' r ψ h) {c : E.Surface → M.carrier}
    (hc : ∀ x ∉ χ '' ball (1 / 2) 1, c x = e x) {x : E.Surface}
    (hx : x ∉ χ '' ball (-1 : ℂ) 3) : c x = e x ∧ h (e x) = e x := by
  refine ⟨hc x fun hm' => hx (image_mono (ball_subset_closedBall.trans closedBall_half_subset) hm'),
    hm.apply_eq ?_⟩
  rintro ⟨z, hz, rfl⟩
  exact hx (mem_image_of_mem χ (footprint_bounds hm.thinChart.r_le hz).2.1)

/-- **Upper arcs with far ends** keep a shadow off the footprint. -/
theorem hasShadow_pushed (hm : IsFingerPair hp θ θ' r ψ h) {φ φ' : ℝ}
    (hsh : HasShadow K Uᶜ e (⋃ j, range (hf.stabilised.upper j)) φ φ')
    {x₀ x₁ : E.Surface} (h0 : K (Circle.exp φ) = e x₀) (h1 : K (Circle.exp φ') = e x₁)
    (hx₀ : x₀ ∉ χ '' closedBall 0 5) (hx₁ : x₁ ∉ χ '' closedBall 0 5) :
    HasShadow K (h '' U)ᶜ (h ∘ e) (⋃ j, range (E.upper j)) φ φ' := by
  obtain ⟨σ, hσ, hav, hs0, hs1, hG⟩ := hsh.exists_avoidingHomotopic
  obtain ⟨c, hcc, hcA, hce, hcK⟩ := hp.exists_cap
  have e0 : σ 0 = x₀ := hp.placed.isEmbedding.injective (hs0.trans h0)
  have e1 : σ 1 = x₁ := hp.placed.isEmbedding.injective (hs1.trans h1)
  have hhalf : closedBall (1 / 2 : ℂ) 1 ⊆ closedBall 0 5 :=
    (closedBall_half_subset.trans ball_subset_closedBall).trans closedBall_neg_one_subset
  have hb : ∀ s ∈ Icc (0 : ℝ) 1, c (σ s) = e (σ s) := fun s hs => hce _ fun hm' =>
    hp.notMem_upper_disc hσ hav (left_mem_Icc.2 zero_le_one)
      (e0 ▸ (hp.notMem_of_far hx₀ hhalf).1) hs (image_mono ball_subset_closedBall hm')
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, σ s ≠ χ (-1) := fun s hs he => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
    · exact hx₀ ⟨-1, by simp, (e0.symm.trans he).symm⟩
    · exact hx₁ ⟨-1, by simp, (e1.symm.trans he).symm⟩
    · exact hG.notMem hs' (by rw [comp_apply, he]; exact hp.knot_marks.2.2)
  have hfar : ∀ {x : E.Surface}, x ∉ χ '' closedBall 0 5 → x ∉ χ '' ball (-1 : ℂ) 3 :=
    fun hx => (hp.notMem_of_far hx closedBall_neg_one_subset).2
  have hcont := hp.continuousOn.mono closedBall_neg_one_subset
  have hinj := hp.injOn.mono closedBall_neg_one_subset
  have ho := hp.isOpen_image closedBall_neg_one_subset
  have hpush := isAvoidingHomotopic_push hcont hinj (by norm_num) ho hcc hcA
    (fun z hz hne' => hp.cap_notMem hcK hz hne') hσ (e0 ▸ hfar hx₀) (e1 ▸ hfar hx₁) hne
    fun s hs => hb s (Ioo_subset_Icc_self hs) ▸ hG.notMem hs
  set σ' := fun s => pushMap χ (-1) 3 1 (σ s)
  have hval : ∀ s ∈ Icc (0 : ℝ) 1, σ' s ∉ χ '' ball (-1 : ℂ) 3 ∧
      σ' s ∉ ⋃ j, range (E.upper j) := fun s hs => by
    rcases pushMap_cases (t := 1) hinj (by norm_num) (right_mem_Icc.2 zero_le_one) (hne s hs)
      with ⟨hout, he⟩ | ⟨z, hz, -, he, hsph⟩
    · simp only [σ', he]
      exact ⟨fun hm' => hout (image_mono ball_subset_closedBall hm'),
        fun hm' => hav s hs (hp.upper_subset hm')⟩
    · simp only [σ', he]
      refine ⟨fun ⟨w, hw, hwe⟩ => ?_, hp.notMem_upper_of_disc
        (mem_image_of_mem χ (closedBall_neg_one_subset hz))⟩
      rw [hinj (ball_subset_closedBall hw) hz hwe] at hw
      exact (mem_sphere.1 (hsph rfl)).not_lt (mem_ball.1 hw)
  have hG' : IsAvoidingHomotopic Uᶜ (range K) (fun s => c (σ' s))
      (fun s => K (Circle.exp ((1 - s) * φ + s * φ'))) :=
    hpush.trans (hG.congr (fun s hs => by simpa using hb s hs) fun s _ => rfl)
  refine IsAvoidingHomotopic.hasShadow (σ := σ') ((hG'.map (A' := (h '' U)ᶜ) (B' := range K) continuousOn_id
    (fun p hp' hpU => hp' (hm.image_subset hpU)) fun p _ hp' => hp').congr
      (fun s hs => ?_) fun s _ => rfl) ?_ fun s hs => (hval s hs).2
  · obtain ⟨hc', hh'⟩ := hm.fixed_of_notMem hce (hval s hs).1
    simp only [comp_apply, id, hh', hc']
  · exact ((continuousOn_pushMap hcont hinj (by norm_num) ho).comp
      (continuousOn_const.prodMk hσ) fun s hs => ⟨right_mem_Icc.2 zero_le_one, hne s hs⟩)

/-- **The upper arc into `χ (-1)`** has a shadow which, up to a last part along the real axis
from the left, stays out of the disc of radius three about that point. -/
theorem exists_shadow_into (hm : IsFingerPair hp θ θ' r ψ h) {φ φ' : ℝ}
    (hsh : HasShadow K Uᶜ e (⋃ j, range (hf.stabilised.upper j)) φ φ') {x₀ : E.Surface}
    (h0 : K (Circle.exp φ) = e x₀) (h1 : K (Circle.exp φ') = e (χ (-1)))
    (hx₀ : x₀ ∉ χ '' closedBall 0 5) :
    ∃ σ : ℝ → E.Surface, ContinuousOn σ (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, σ s ∉ ⋃ j, range (E.upper j)) ∧
      IsAvoidingHomotopic Uᶜ (range K) (e ∘ σ)
        (fun s => K (Circle.exp ((1 - s) * φ + s * φ'))) ∧
      ∃ m ∈ Ioo (0 : ℝ) 1, (∀ s ∈ Icc 0 m, σ s ∉ χ '' ball (-1 : ℂ) 3) ∧
        ∀ s ∈ Icc m 1, σ s = χ (-1 - (3 * (1 - s) / (1 - m) : ℝ)) := by
  obtain ⟨σ, hσ, hav, hs0, hs1, hG⟩ := hsh.exists_avoidingHomotopic
  obtain ⟨c, hcc, hcA, hce, hcK⟩ := hp.exists_cap
  have e0 : σ 0 = x₀ := hp.placed.isEmbedding.injective (hs0.trans h0)
  have e1 : σ 1 = χ (-1) := hp.placed.isEmbedding.injective (hs1.trans h1)
  have hhalf : closedBall (1 / 2 : ℂ) 1 ⊆ closedBall 0 5 :=
    (closedBall_half_subset.trans ball_subset_closedBall).trans closedBall_neg_one_subset
  have hb : ∀ s ∈ Icc (0 : ℝ) 1, c (σ s) = e (σ s) := fun s hs => hce _ fun hm' =>
    hp.notMem_upper_disc hσ hav (left_mem_Icc.2 zero_le_one)
      (e0 ▸ (hp.notMem_of_far hx₀ hhalf).1) hs (image_mono ball_subset_closedBall hm')
  have hne : ∀ s ∈ Ico (0 : ℝ) 1, σ s ≠ χ (-1) := fun s hs he => by
    rcases hs.1.lt_or_eq with hs' | rfl
    · exact hG.notMem ⟨hs', hs.2⟩ (by rw [comp_apply, he]; exact hp.knot_marks.2.2)
    · exact hx₀ ⟨-1, by simp, (e0.symm.trans he).symm⟩
  have hcont := hp.continuousOn.mono closedBall_neg_one_subset
  have hinj := hp.injOn.mono closedBall_neg_one_subset
  obtain ⟨σ', hσ', -, hhom, m, hm', hhead, htail⟩ := exists_push_into_centre hcont hinj
    (by norm_num) (hp.isOpen_image closedBall_neg_one_subset) hcc hcA
    (fun z hz hne' => hp.cap_notMem hcK hz hne') hσ
    (e0 ▸ (hp.notMem_of_far hx₀ closedBall_neg_one_subset).2) e1 hne
    fun s hs => hb s (Ioo_subset_Icc_self hs) ▸ hG.notMem hs
  have hrad : ∀ s ∈ Icc m 1, 0 ≤ 3 * (1 - s) / (1 - m) ∧ 3 * (1 - s) / (1 - m) ≤ 3 := fun s hs =>
    ⟨div_nonneg (by linarith [hs.2]) (by linarith [hm'.2]),
      (div_le_iff₀ (by linarith [hm'.2])).2 (by linarith [hs.1])⟩
  have hhead' : ∀ s ∈ Icc 0 m, σ' s ∉ χ '' ball (-1 : ℂ) 3 := fun s hs => by
    rcases hhead s hs with ⟨-, hout⟩ | ⟨z, hz, hze⟩
    · exact fun hm'' => hout (image_mono ball_subset_closedBall hm'')
    · rintro ⟨w, hw, hwe⟩
      rw [← hze] at hwe
      rw [hinj (ball_subset_closedBall hw) (sphere_subset_closedBall hz) hwe] at hw
      exact (mem_sphere.1 hz).not_lt (mem_ball.1 hw)
  have hcv : ∀ s ∈ Icc (0 : ℝ) 1, c (σ' s) = e (σ' s) := fun s hs => by
    rcases le_total s m with hle | hle
    · exact (hm.fixed_of_notMem hce (hhead' s ⟨hs.1, hle⟩)).1
    · obtain ⟨r0, r3⟩ := hrad s ⟨hle, hs.2⟩
      rw [htail s ⟨hle, hs.2⟩]
      refine hce _ ?_
      rintro ⟨w, hw, hwe⟩
      have hmem : (-1 - (3 * (1 - s) / (1 - m) : ℝ) : ℂ) ∈ closedBall (-1 : ℂ) 3 := by
        rw [mem_closedBall, Complex.dist_eq, sub_sub_cancel_left, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg r0]
        exact r3
      rw [hp.injOn (hhalf (ball_subset_closedBall hw)) (closedBall_neg_one_subset hmem) hwe,
        mem_ball, Complex.dist_eq] at hw
      have := Complex.abs_re_le_norm ((-1 - (3 * (1 - s) / (1 - m) : ℝ) : ℂ) - 1 / 2)
      simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.ofReal_re] at this
      rw [show ((1 : ℂ) / 2).re = 1 / 2 by norm_num, abs_of_nonpos (by linarith)] at this
      linarith
  refine ⟨σ', hσ', fun s hs => ?_, (hhom.trans (hG.congr (fun u hu => by simpa using hb u hu)
    fun _ _ => rfl)).congr (fun u hu => (hcv u hu).symm) fun _ _ => rfl, m, hm', hhead', htail⟩
  rcases le_total s m with hle | hle
  · rcases hhead s ⟨hs.1, hle⟩ with ⟨⟨u, hu, hus⟩, -⟩ | ⟨z, hz, hze⟩
    · exact fun hm'' => hav u hu (hp.upper_subset (hus ▸ hm''))
    · exact hze ▸ hp.notMem_upper_of_disc
        (mem_image_of_mem χ (closedBall_neg_one_subset (sphere_subset_closedBall hz)))
  · obtain ⟨r0, r3⟩ := hrad s ⟨hle, hs.2⟩
    rw [htail s ⟨hle, hs.2⟩]
    refine hp.notMem_upper_of_disc (mem_image_of_mem χ (closedBall_neg_one_subset ?_))
    rw [mem_closedBall, Complex.dist_eq, sub_sub_cancel_left, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg r0]
    exact r3

end IsFingerPair

end FloerAnalysis.BP

end
