/-
Paths between two punctures of a sphere deformed through their logarithms.
-/
import Canon.Lemmas.FloerAnalysis.BP.AvoidingHomotopy
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Homotopy.Lifting

/-!
# Deforming paths through logarithms

A path in the punctured plane which tends to the puncture, or to infinity, at its ends has a
logarithm on the open interval.  The convex combinations of two logarithms whose real parts tend
to minus infinity at an end have exponentials tending to zero there, whatever their imaginary
parts do.  So two paths from `0` to infinity are homotopic off both: windings about the ends are
absorbed by them.

## Main results

* `FloerAnalysis.BP.exists_log`: logarithms on convex open sets of reals.
* `FloerAnalysis.BP.tendsto_exp_lerp_zero`, `FloerAnalysis.BP.tendsto_exp_lerp_cobounded`: the
  behaviour at an end.
* `FloerAnalysis.BP.isAvoidingHomotopic_of_logs`: the homotopy.
-/

noncomputable section

open Set Filter Function Topology Bornology

namespace FloerAnalysis.BP

/-- A continuous function without zeros on a convex open set of reals has a continuous
logarithm there. -/
theorem exists_log {I : Set ℝ} (hI : Convex ℝ I) (hIo : IsOpen I) {x₀ : ℝ} (hx₀ : x₀ ∈ I)
    {f : ℝ → ℂ} (hf : ContinuousOn f I) (h0 : ∀ s ∈ I, f s ≠ 0) :
    ∃ L : ℝ → ℂ, ContinuousOn L I ∧ ∀ s ∈ I, Complex.exp (L s) = f s := by
  classical
  have : ContractibleSpace I := hI.contractibleSpace ⟨x₀, hx₀⟩
  have : LocallyPathConnectedSpace I := hIo.locallyPathConnectedSpace
  have he : Complex.exp (Complex.log (f x₀)) = f x₀ := Complex.exp_log (h0 x₀ hx₀)
  obtain ⟨L, ⟨-, hL⟩, -⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
      ⟨fun s : I => f s, continuousOn_iff_continuous_domRestrict.1 hf⟩ (a₀ := ⟨x₀, hx₀⟩)
      (e₀ := Complex.log (f x₀)) he fun s => h0 s.1 s.2
  refine ⟨fun s => if h : s ∈ I then L ⟨s, h⟩ else 0, ?_, fun s hs => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact L.continuous.congr fun s => by simp [s.2]
  · simp only [dif_pos hs]
    exact congrFun hL ⟨s, hs⟩

/-- The exponentials of the convex combinations of two maps whose real parts tend to minus
infinity tend to zero, uniformly in the weight. -/
theorem tendsto_exp_lerp_zero {α : Type*} {l : Filter α} {L L' : α → ℂ}
    (h : Tendsto (fun s => (L s).re) l atBot) (h' : Tendsto (fun s => (L' s).re) l atBot) :
    Tendsto (fun p : α × ℝ => Complex.exp ((1 - p.2) * L p.1 + p.2 * L' p.1))
      (l ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (𝓝 0) := by
  rw [Complex.tendsto_exp_nhds_zero_iff, tendsto_atBot]
  intro b
  filter_upwards [prod_mem_prod ((tendsto_atBot.1 h b).and (tendsto_atBot.1 h' b))
    (mem_principal_self _)] with p ⟨⟨h1, h2⟩, ht⟩
  simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
  nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left h2 ht.1]

/-- The exponentials of the convex combinations of two maps whose real parts tend to infinity
leave every bounded set, uniformly in the weight. -/
theorem tendsto_exp_lerp_cobounded {α : Type*} {l : Filter α} {L L' : α → ℂ}
    (h : Tendsto (fun s => (L s).re) l atTop) (h' : Tendsto (fun s => (L' s).re) l atTop) :
    Tendsto (fun p : α × ℝ => Complex.exp ((1 - p.2) * L p.1 + p.2 * L' p.1))
      (l ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  simp only [Complex.norm_exp]
  refine Real.tendsto_exp_atTop.comp ?_
  rw [tendsto_atTop]
  intro b
  filter_upwards [prod_mem_prod ((tendsto_atTop.1 h b).and (tendsto_atTop.1 h' b))
    (mem_principal_self _)] with p ⟨⟨h1, h2⟩, ht⟩
  simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
  nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left h2 ht.1]

/-- Where the exponential tends to zero the real part tends to minus infinity. -/
theorem tendsto_re_atBot_of_exp {α : Type*} {l : Filter α} {L : α → ℂ} {f : α → ℂ}
    (hf : Tendsto f l (𝓝 0)) (h : ∀ᶠ s in l, Complex.exp (L s) = f s) :
    Tendsto (fun s => (L s).re) l atBot :=
  Complex.tendsto_exp_nhds_zero_iff.1 (hf.congr' (h.mono fun _ hs => hs.symm))

/-- Where the exponential leaves every bounded set the real part tends to infinity. -/
theorem tendsto_re_atTop_of_exp {α : Type*} {l : Filter α} {L : α → ℂ} {f : α → ℂ}
    (hf : Tendsto f l (cobounded ℂ)) (h : ∀ᶠ s in l, Complex.exp (L s) = f s) :
    Tendsto (fun s => (L s).re) l atTop := by
  have h1 : Tendsto (fun s => ‖f s‖) l atTop := tendsto_norm_cobounded_atTop.comp hf
  refine (Real.tendsto_log_atTop.comp h1).congr' (h.mono fun s hs => ?_)
  simp only [comp_apply, ← hs, Complex.norm_exp, Real.log_exp]

variable {X : Type*} [TopologicalSpace X]

/-- A map of the square which is continuous over the open interval and tends, uniformly in the
second coordinate, to a point at either end is continuous with these end values. -/
theorem continuousOn_ite_ends {F : ℝ × ℝ → X} {a b : X}
    (hF : ContinuousOn F (Ioo 0 1 ×ˢ Icc 0 1))
    (h0 : Tendsto F (𝓝[>] 0 ×ˢ 𝓟 (Icc 0 1)) (𝓝 a))
    (h1 : Tendsto F (𝓝[<] 1 ×ˢ 𝓟 (Icc 0 1)) (𝓝 b)) :
    ContinuousOn (fun p : ℝ × ℝ => if p.1 ≤ 0 then a else if 1 ≤ p.1 then b else F p)
      (Icc 0 1 ×ˢ Icc 0 1) := by
  set G := fun p : ℝ × ℝ => if p.1 ≤ 0 then a else if 1 ≤ p.1 then b else F p
  rintro ⟨s, t⟩ ⟨hs, ht⟩
  have hle : 𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1] (s, t) ≤
      𝓝[Icc (0 : ℝ) 1] s ×ˢ 𝓟 (Icc 0 1) := by
    rw [nhdsWithin_prod_eq]
    exact prod_mono le_rfl (le_principal_iff.2 self_mem_nhdsWithin)
  rcases hs.1.lt_or_eq with h0s | rfl
  · rcases hs.2.lt_or_eq with h1s | rfl
    · have hmem : Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∈ 𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1] (s, t) := by
        rw [nhdsWithin_prod_eq]
        exact prod_mem_prod (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds h0s h1s))
          self_mem_nhdsWithin
      refine ((hF (s, t) ⟨⟨h0s, h1s⟩, ht⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
        ?_ (by simp [G, not_le.2 h0s, not_le.2 h1s])
      filter_upwards [hmem] with p hp
      simp [G, not_le.2 hp.1.1, not_le.2 hp.1.2]
    · show Tendsto G _ (𝓝 (G (1, t)))
      rw [show G (1, t) = b by simp [G]]
      refine Tendsto.mono_left ?_ hle
      intro V hV
      obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 (h1 hV)
      rw [mem_map, mem_prod_iff]
      refine ⟨Ioc 0 1 ∩ insert 1 A, inter_mem ?_ ?_, B, hB, fun p hp => ?_⟩
      · rw [nhdsWithin_Icc_eq_nhdsLE zero_lt_one]
        exact Ioc_mem_nhdsLE zero_lt_one
      · rw [nhdsWithin_Icc_eq_nhdsLE zero_lt_one, ← Iio_insert, nhdsWithin_insert]
        exact ⟨mem_pure.2 (mem_insert _ _), mem_of_superset hA (subset_insert _ _)⟩
      · obtain ⟨⟨⟨hp0, hp1⟩, hpA⟩, hpB⟩ := hp
        show G p ∈ V
        rcases hp1.lt_or_eq with hlt | heq
        · simp only [G, if_neg (not_le.2 hp0), if_neg (not_le.2 hlt)]
          exact hAB ⟨hpA.resolve_left hlt.ne, hpB⟩
        · simp only [G, heq, if_neg (not_le.2 (zero_lt_one (α := ℝ))), le_refl, if_true]
          exact mem_of_mem_nhds hV
  · show Tendsto G _ (𝓝 (G (0, t)))
    rw [show G (0, t) = a by simp [G]]
    refine Tendsto.mono_left ?_ hle
    intro V hV
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 (h0 hV)
    rw [mem_map, mem_prod_iff]
    refine ⟨Ico 0 1 ∩ insert 0 A, inter_mem ?_ ?_, B, hB, fun p hp => ?_⟩
    · rw [nhdsWithin_Icc_eq_nhdsGE zero_lt_one]
      exact Ico_mem_nhdsGE zero_lt_one
    · rw [nhdsWithin_Icc_eq_nhdsGE zero_lt_one, ← Ioi_insert, nhdsWithin_insert]
      exact ⟨mem_pure.2 (mem_insert _ _), mem_of_superset hA (subset_insert _ _)⟩
    · obtain ⟨⟨⟨hp0, hp1⟩, hpA⟩, hpB⟩ := hp
      show G p ∈ V
      rcases hp0.lt_or_eq with hlt | heq
      · simp only [G, if_neg (not_le.2 hlt), if_neg (not_le.2 hp1)]
        exact hAB ⟨hpA.resolve_left hlt.ne', hpB⟩
      · simpa [G, ← heq] using mem_of_mem_nhds hV

/-- **Two paths from the origin to infinity.**  A map of the plane into `A` which sends infinity
to `b` and meets `B` at most at the origin carries any two paths from the origin to infinity
through the punctured plane, given by their logarithms, to homotopic paths. -/
theorem isAvoidingHomotopic_of_logs {A B : Set X} {Γ : ℂ → X} (hΓ : Continuous Γ) {b : X}
    (hΓb : Tendsto Γ (cobounded ℂ) (𝓝 b)) (hA : ∀ w, Γ w ∈ A) (hbA : b ∈ A)
    (hB : ∀ w, w ≠ 0 → Γ w ∉ B) {L L' : ℝ → ℂ} (hL : ContinuousOn L (Ioo 0 1))
    (hL' : ContinuousOn L' (Ioo 0 1)) (h0 : Tendsto (fun s => (L s).re) (𝓝[>] 0) atBot)
    (h0' : Tendsto (fun s => (L' s).re) (𝓝[>] 0) atBot)
    (h1 : Tendsto (fun s => (L s).re) (𝓝[<] 1) atTop)
    (h1' : Tendsto (fun s => (L' s).re) (𝓝[<] 1) atTop) {γ γ' : ℝ → X}
    (hγ : ∀ s ∈ Ioo (0 : ℝ) 1, γ s = Γ (Complex.exp (L s)))
    (hγ' : ∀ s ∈ Ioo (0 : ℝ) 1, γ' s = Γ (Complex.exp (L' s)))
    (hends : γ 0 = Γ 0 ∧ γ' 0 = Γ 0 ∧ γ 1 = b ∧ γ' 1 = b) : IsAvoidingHomotopic A B γ γ' := by
  set W := fun p : ℝ × ℝ => Complex.exp ((1 - p.2) * L p.1 + p.2 * L' p.1) with hW
  have hWc : ContinuousOn W (Ioo 0 1 ×ˢ Icc 0 1) := by
    refine Complex.continuous_exp.comp_continuousOn (ContinuousOn.add ?_ ?_)
    · exact ((continuous_const.sub (Complex.continuous_ofReal.comp continuous_snd)).continuousOn).mul
        (hL.comp continuous_fst.continuousOn fun _ hp => hp.1)
    · exact ((Complex.continuous_ofReal.comp continuous_snd).continuousOn).mul
        (hL'.comp continuous_fst.continuousOn fun _ hp => hp.1)
  refine ⟨fun p => if p.1 ≤ 0 then Γ 0 else if 1 ≤ p.1 then b else Γ (W p),
    continuousOn_ite_ends (hΓ.comp_continuousOn hWc)
      ((hΓ.tendsto 0).comp (tendsto_exp_lerp_zero h0 h0'))
      (hΓb.comp (tendsto_exp_lerp_cobounded h1 h1')), fun s hs => ?_, fun t _ => ?_,
    fun p hp => ?_, fun s hs t _ => ?_⟩
  · rcases hs.1.lt_or_eq with h0s | rfl
    · rcases hs.2.lt_or_eq with h1s | rfl
      · simp [not_le.2 h0s, not_le.2 h1s, hγ s ⟨h0s, h1s⟩, hγ' s ⟨h0s, h1s⟩, hW]
      · simp [hends.2.2.1, hends.2.2.2]
    · simp [hends.1, hends.2.1]
  · simp [hends.1, hends.2.2.1]
  · dsimp only
    split_ifs
    exacts [hA 0, hbA, hA _]
  · simp only [if_neg (not_le.2 hs.1), if_neg (not_le.2 hs.2)]
    exact hB _ (Complex.exp_ne_zero _)

end FloerAnalysis.BP

end
