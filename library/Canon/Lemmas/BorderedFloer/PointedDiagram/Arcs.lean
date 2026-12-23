/-
The arcs and the boundary circle of a bordered diagram on a closed surface.
-/
import Canon.Lemmas.BorderedFloer.PointedDiagram.Outside

/-!
# The bordered pointed Heegaard diagram of a bordered diagram

## Main results

* `BorderedFloer.IsBorderedDiagram.exists_isBorderedPointedDiagram`
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace BorderedFloer

/-- **A closed connected part of the circle** with more than one point that misses `1` is an
arc. -/
theorem exists_isEmbedding_range_eq {K : Set Circle} (hK : IsCompact K) (hKc : IsPreconnected K)
    (hKn : K.Nontrivial) (h1 : 1 ∉ K) : ∃ c : I → Circle, IsEmbedding c ∧ range c = K := by
  let A : Circle → ℝ := fun w => Complex.arg (-w)
  let W : ℝ → Circle := fun x => Circle.exp (x + Real.pi)
  have hW : ∀ w, W (A w) = w := fun w => Circle.ext (by
    have h := Complex.norm_mul_exp_arg_mul_I (-(w : ℂ))
    rw [norm_neg, Circle.norm_coe, Complex.ofReal_one, one_mul] at h
    rw [Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add, h, Complex.exp_pi_mul_I]
    ring)
  have hA : ContinuousOn A K := fun w hw => by
    refine ((Complex.continuousAt_arg ?_).comp
      (f := fun w : Circle => -(w : ℂ)) (by fun_prop)).continuousWithinAt
    by_contra h
    rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not, Complex.neg_re, Complex.neg_im,
      neg_nonpos, neg_eq_zero] at h
    have h2 := w.normSq_coe
    rw [Complex.normSq_apply, h.2, mul_zero, add_zero] at h2
    have h3 : (w : ℂ).re = 1 := by nlinarith [h.1]
    exact h1 ((Circle.ext (Complex.ext h3 h.2) : w = 1) ▸ hw)
  obtain ⟨w₀, hw₀⟩ := hKn.nonempty
  have hT : A '' K = Icc (sInf (A '' K)) (sSup (A '' K)) :=
    eq_Icc_of_connected_compact ⟨⟨_, w₀, hw₀, rfl⟩, hKc.image A hA⟩ (hK.image_of_continuousOn hA)
  generalize sInf (A '' K) = p, sSup (A '' K) = q at hT
  have hpq : p < q := by
    obtain ⟨w, hw, w', hw', hne⟩ := hKn
    have h2 := hT.subset ⟨w, hw, rfl⟩
    have h3 := hT.subset ⟨w', hw', rfl⟩
    refine lt_of_le_of_ne (h2.1.trans h2.2) fun h => hne ?_
    subst h
    rw [← hW w, ← hW w', le_antisymm h2.2 h2.1, le_antisymm h3.2 h3.1]
  let c : I → Circle := fun t => W (p + t * (q - p))
  have hc : ∀ t : I, ∃ w ∈ K, A w = p + t * (q - p) := fun t => hT.symm.subset
    ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
  refine ⟨c, (Continuous.isClosedEmbedding (by fun_prop) fun t t' h => ?_).isEmbedding, ?_⟩
  · obtain ⟨w, -, hw⟩ := hc t
    obtain ⟨w', -, hw'⟩ := hc t'
    have h2 : w = w' := by
      rw [← hW w, ← hW w', hw, hw']
      exact h
    rw [← h2, hw] at hw'
    exact Subtype.ext (mul_right_cancel₀ (sub_pos.2 hpq).ne' (add_left_cancel hw'))
  · ext w
    constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨w, hwK, hw⟩ := hc t
      change W _ ∈ K
      rwa [← hw, hW]
    · intro hw
      have h2 := hT.subset ⟨w, hw, rfl⟩
      refine ⟨⟨(A w - p) / (q - p), div_nonneg (by linarith [h2.1]) (by linarith),
        div_le_one_of_le₀ (by linarith [h2.2]) (by linarith)⟩, ?_⟩
      change W (p + (A w - p) / (q - p) * (q - p)) = w
      rw [div_mul_cancel₀ _ (sub_pos.2 hpq).ne', add_sub_cancel, hW]

variable {M : Type*} [TopologicalSpace M] {S : Set M} {g : ℕ} {e : OpenPartialHomeomorph S ℂ}
  {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M} {x : M}

namespace IsBorderedDiagram

variable (h : IsBorderedDiagram S a b l e x)
include h

/-- **The boundary circle** of a bordered diagram. -/
theorem exists_isDiscFilling : ∃ u : Circle → borderedSurface S e,
    IsDiscFilling S e u (↑) ∧ (u 1 : M) = x := by
  obtain ⟨θ, -, hx⟩ := h.basepoint
  have hJ := isOpenEmbedding_plane h.isCrossingChart.1
  let ψ : Circle ≃ₜ Circle := Homeomorph.mulLeft (Circle.exp θ)⁻¹
  have hu : ∀ w, (plane e ((ψ w)⁻¹ : Circle) : M) ∈ borderedSurface S e := fun w => by
    refine mem_borderedSurface_iff.2 ⟨(plane e _).2, ?_⟩
    rw [Subtype.coe_eta, hJ.injective.mem_set_image, mem_ball_zero_iff, Circle.norm_coe]
    exact lt_irrefl _
  have hu' : ∀ w, (plane e ((ψ w)⁻¹ : Circle) : M) = e.symm (((ψ w)⁻¹ : Circle) / 2) := fun w => by
    rw [plane, squeeze_circle]
  refine ⟨fun w => ⟨_, hu w⟩, ⟨IsEmbedding.subtypeVal, Subtype.range_coe, ψ,
    Jordan.isTurn_mulLeft _, hu'⟩, (hu' 1).trans ?_⟩
  rw [hx]
  simp [ψ]

/-- **The arcs** of a bordered diagram. -/
theorem exists_arc (s : Fin 2) : ∃ c : I → borderedSurface S e,
    IsEmbedding c ∧ (↑) '' range c = range (l s) ∩ borderedSurface S e := by
  have hJ := isOpenEmbedding_plane h.isCrossingChart.1
  obtain ⟨v, hv1, hv⟩ := h.exists_axis s
  have hl := (h.loops.1 s).1
  let γ : Circle → S := fun w => ⟨l s w, (h.loops.1 s).2.1 ⟨w, rfl⟩⟩
  have hγ : IsEmbedding γ := hl.codRestrict _ _
  let K : Set Circle := (γ ⁻¹' (plane e '' ball 0 1))ᶜ
  have hKmem : ∀ w, w ∈ K ↔ l s w ∈ borderedSurface S e := fun w => by
    rw [mem_borderedSurface_iff, exists_prop_of_true ((h.loops.1 s).2.1 ⟨w, rfl⟩)]
    rfl
  have hK : IsCompact K :=
    ((hJ.isOpenMap _ isOpen_ball).preimage hγ.continuous).isClosed_compl.isCompact
  have hn : ∀ r : ℝ, ‖(r * v : ℂ)‖ = |r| := fun r => by simp [hv1]
  have hKc : IsPreconnected K := by
    refine HandleCalculus.Gompf.isPreconnected_compl_circle ?_
    rw [← hγ.isInducing.isPreconnected_image]
    have : γ '' (γ ⁻¹' (plane e '' ball 0 1)) = (fun r : ℝ => plane e (r * v)) '' Ioo (-1) 1 := by
      ext y
      constructor
      · rintro ⟨w, ⟨z, hz, hzw⟩, rfl⟩
        obtain ⟨r, rfl⟩ := (hv z).1 (hzw ▸ mem_range_self w)
        exact ⟨r, abs_lt.1 ((hn r).symm.trans_lt (mem_ball_zero_iff.1 hz)), hzw⟩
      · rintro ⟨r, hr, rfl⟩
        obtain ⟨w, hw⟩ := (hv _).2 ⟨r, rfl⟩
        have hw' : γ w = plane e (r * v) := Subtype.ext hw
        exact ⟨w, ⟨_, mem_ball_zero_iff.2 ((hn r).trans_lt (abs_lt.2 hr)), hw'.symm⟩, hw'⟩
    rw [this]
    exact isPreconnected_Ioo.image _ (hJ.continuous.comp (by fun_prop)).continuousOn
  have hend : ∀ r : ℝ, |r| = 1 → ∃ w ∈ K, γ w = plane e (r * v) := fun r hr => by
    obtain ⟨w, hw⟩ := (hv _).2 ⟨r, rfl⟩
    have hw' : γ w = plane e (r * v) := Subtype.ext hw
    refine ⟨w, fun hwK => ?_, hw'⟩
    rw [mem_preimage, hw', hJ.injective.mem_set_image, mem_ball_zero_iff, hn, hr] at hwK
    exact lt_irrefl _ hwK
  have hKn : K.Nontrivial := by
    obtain ⟨w, hw, hw1⟩ := hend 1 abs_one
    obtain ⟨w', hw', hw1'⟩ := hend (-1) (by simp)
    refine ⟨w, hw, w', hw', ?_⟩
    rintro rfl
    have h1 := hJ.injective (hw1.symm.trans hw1')
    have h2 : v ≠ 0 := norm_ne_zero_iff.1 (hv1 ▸ one_ne_zero)
    have := mul_right_cancel₀ h2 h1
    norm_num at this
  have hK1 : 1 ∉ K := fun h1 => h1 ⟨0, mem_ball_self one_pos, Subtype.ext (by
    rw [plane, squeeze_apply, smul_zero, h.isCrossingChart.2.1]
    fin_cases s
    exacts [rfl, h.loops.2.2.symm])⟩
  obtain ⟨c, hc, hcK⟩ := exists_isEmbedding_range_eq hK hKc hKn hK1
  have hcS : ∀ t, l s (c t) ∈ borderedSurface S e := fun t => (hKmem _).1 (hcK.subset ⟨t, rfl⟩)
  refine ⟨fun t => ⟨l s (c t), hcS t⟩, (hl.comp hc).codRestrict _ hcS, ?_⟩
  ext y
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨⟨c t, rfl⟩, hcS t⟩
  · rintro ⟨⟨w, rfl⟩, hw⟩
    obtain ⟨t, rfl⟩ := hcK.symm.subset ((hKmem w).2 hw)
    exact ⟨_, ⟨t, rfl⟩, rfl⟩

/-- **Every bordered diagram on a closed surface** is a bordered pointed Heegaard diagram with a
disc filled in. -/
theorem exists_isBorderedPointedDiagram :
    ∃ (a' : Fin g → Circle → borderedSurface S e) (b' : Fin (g + 1) → Circle → borderedSurface S e)
      (c : Fin 2 → I → borderedSurface S e) (u : Circle → borderedSurface S e),
      IsBorderedPointedDiagram a' b' c u ∧ IsDiscFilling S e u (↑) ∧
      (∀ i w, (a' i w : M) = a i w) ∧ (∀ i w, (b' i w : M) = b i w) ∧
      (∀ s, (↑) '' range (c s) = range (l s) ∩ borderedSurface S e) ∧ (u 1 : M) = x := by
  obtain ⟨u, hu, rfl⟩ := h.exists_isDiscFilling
  choose c hc hcl using h.exists_arc
  have hsub : S \ (↑) '' e.source ⊆ borderedSurface S e := sdiff_subset_sdiff_right <| by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨_, e.map_target ?_, rfl⟩
    rw [h.isCrossingChart.1]
    exact ball_subset_ball (by norm_num) hz
  let a' : Fin g → Circle → borderedSurface S e := fun i w =>
    ⟨a i w, hsub ((h.lower.1 i).2 ⟨w, rfl⟩)⟩
  let b' : Fin (g + 1) → Circle → borderedSurface S e := fun i w =>
    ⟨b i w, hsub ((h.upper.1 i).2 ⟨w, rfl⟩)⟩
  refine ⟨a', b', c, u, hu.isBorderedPointedDiagram (l := l) (τ := Equiv.refl _) hc (fun s => ?_) h,
    hu, fun _ _ => rfl, fun _ _ => rfl, hcl, rfl⟩
  rw [hcl, Subtype.range_coe]
  rfl

end IsBorderedDiagram

end BorderedFloer
