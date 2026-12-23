/-
Shadows of the arcs of a link carried across a finger.
-/
import Canon.Lemmas.FloerAnalysis.BP.SquareGlue
import Canon.Lemmas.FloerAnalysis.LINK.Moves.FingerTransfer
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Placed

/-!
# The shadows of a link across a finger

Avoiding homotopies take new parameters at their far end.  With these, run backwards, a
shadow of an arc of a link gives a shadow of the arc, in any parametrisation, to which a finger
carries it.

## Main results

* `FloerAnalysis.BP.IsAvoidingHomotopic.exists_reparam`: a new parameter for the far path.
* `FloerAnalysis.Link.hasShadow_finger`: shadows across a finger.
* `FloerAnalysis.Link.hasShadow_shortArc`: the shadow of the short arc.
-/

noncomputable section

open Set Function Metric Topology

namespace FloerAnalysis.BP.IsAvoidingHomotopic

variable {X : Type*} [TopologicalSpace X] {A B : Set X} {γ γ' δ : ℝ → X}

/-- The far path may be run in another parameter, if the near one follows. -/
theorem exists_reparam [T2Space X] (h : IsAvoidingHomotopic A B γ γ')
    (hc : ContinuousOn γ' (Icc 0 1)) (hi : InjOn γ' (Icc 0 1)) (hδc : ContinuousOn δ (Icc 0 1))
    (hδi : InjOn δ (Icc 0 1)) (h0 : δ 0 = γ' 0) (h1 : δ 1 = γ' 1)
    (hsub : MapsTo δ (Icc 0 1) (γ' '' Icc 0 1)) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 1) ∧ MapsTo φ (Icc 0 1) (Icc 0 1) ∧
      IsAvoidingHomotopic A B (γ ∘ φ) δ := by
  set φ : ℝ → ℝ := fun s => invFunOn γ' (Icc 0 1) (δ s)
  have hφc : ContinuousOn φ (Icc 0 1) :=
    (Jordan.continuousOn_invFunOn isCompact_Icc hc hi).comp hδc hsub
  have hmaps : MapsTo φ (Icc 0 1) (Icc 0 1) := fun s hs => invFunOn_mem (hsub hs)
  have hφ : ∀ s ∈ Icc (0 : ℝ) 1, γ' (φ s) = δ s := fun s hs => invFunOn_eq (hsub hs)
  have hφ0 : φ 0 = 0 := hi (hmaps (left_mem_Icc.2 zero_le_one)) (left_mem_Icc.2 zero_le_one)
    ((hφ 0 (left_mem_Icc.2 zero_le_one)).trans h0)
  have hφ1 : φ 1 = 1 := hi (hmaps (right_mem_Icc.2 zero_le_one)) (right_mem_Icc.2 zero_le_one)
    ((hφ 1 (right_mem_Icc.2 zero_le_one)).trans h1)
  have hinner : MapsTo φ (Ioo 0 1) (Ioo 0 1) := fun s hs => by
    have hs' := Ioo_subset_Icc_self hs
    refine ⟨(hmaps hs').1.lt_of_ne fun he => hs.1.ne' ?_,
      (hmaps hs').2.lt_of_ne fun he => hs.2.ne ?_⟩
    · exact hδi hs' (left_mem_Icc.2 zero_le_one) (by rw [← hφ s hs', ← he, h0])
    · exact hδi hs' (right_mem_Icc.2 zero_le_one) (by rw [← hφ s hs', he, h1])
  exact ⟨φ, hφc, hmaps, (h.comp hφc hmaps hφ0 hφ1 hinner).congr (fun _ _ => rfl)
    fun s hs => (hφ s hs).symm⟩

end FloerAnalysis.BP.IsAvoidingHomotopic

namespace FloerAnalysis.Link

open BP Finger
open scoped Manifold ContDiff

variable {M : Canon.ClosedOrientedManifold 3} {r : ℕ} {S : Type*} [TopologicalSpace S]
  [T2Space S] {e : S → M.carrier} {A : Set M.carrier} {L L' : Knot.Link (𝓡 3) M.carrier r}
  {ψ : ℂ → S} {R : ℝ} {h : ℂ → ℂ} {q : ℂ × ℝ → M.carrier}

omit [T2Space S] in
/-- An arc of a component is injective on parameters less than a period apart. -/
theorem injOn_lineMap (L : Knot.Link (𝓡 3) M.carrier r) (j : Fin r) {θ θ' : ℝ} (hlt : θ < θ')
    (hper : θ' < θ + 2 * Real.pi) :
    InjOn (fun s : ℝ => L j ((1 - s) * θ + s * θ')) (Icc 0 1) := by
  intro s hs t ht he
  obtain ⟨-, n, hn⟩ := L.injective he
  have h1 : ((1 - s) * θ + s * θ') - ((1 - t) * θ + t * θ') = (s - t) * (θ' - θ) := by ring
  rw [h1] at hn
  have h2 : |(s - t) * (θ' - θ)| < 2 * Real.pi := by
    rw [abs_mul, abs_of_pos (sub_pos.2 hlt)]
    have : |s - t| ≤ 1 := abs_le.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
    nlinarith [abs_nonneg (s - t)]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [Int.cast_zero, zero_mul, mul_eq_zero] at hn
    rcases hn with hn | hn <;> linarith
  · have h3 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    rw [hn, abs_mul, abs_of_pos Real.two_pi_pos] at h2
    nlinarith [Real.two_pi_pos]

omit [T2Space S] in
/-- An avoiding homotopy off a link from a path on the surface to an arc is a shadow. -/
theorem hasShadow_of_avoiding {σ : ℝ → S} {avoid : Set S} {j : Fin r} {θ θ' : ℝ}
    (hσ : ContinuousOn σ (Icc 0 1)) (hav : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∉ avoid)
    (hG : IsAvoidingHomotopic A L.carrier (e ∘ σ) fun s => L j ((1 - s) * θ + s * θ')) :
    HasShadow (L.toCircle j) (A ∩ offOthers L j) e avoid θ θ' := by
  obtain ⟨hend0, hend1⟩ := hG.ends
  obtain ⟨G, hG, he, hc, hGA, hGB⟩ := hG
  have hL : ∀ x : ℝ, L j x ∈ offOthers L j := fun x i hi hm => by
    obtain ⟨v, hv⟩ := hm
    obtain ⟨w, rfl⟩ := Circle.exp_surjective v
    rw [L.toCircle_exp] at hv
    exact hi (L.injective hv).1
  refine ⟨σ, G, hσ, hG, hav, fun s hs => ⟨(he s hs).1, by rw [(he s hs).2, L.toCircle_exp]⟩,
    fun t ht => ?_, fun p hp => ⟨hGA p hp, ?_⟩, fun s hs t ht hm => hGB s hs t ht ?_⟩
  · rw [L.toCircle_exp, L.toCircle_exp, (hc t ht).1, (hc t ht).2]
    exact ⟨by simpa using hend0.symm, by simpa using hend1.symm⟩
  · obtain ⟨s, t⟩ := p
    rcases hp.1.1.eq_or_lt with rfl | h0
    · rw [(hc t hp.2).1, ← hend0]
      simp only [sub_zero, one_mul, zero_mul, add_zero]
      exact hL _
    rcases hp.1.2.eq_or_lt with rfl | h1
    · rw [(hc t hp.2).2, ← hend1]
      simp only [sub_self, one_mul, zero_mul, zero_add]
      exact hL _
    rcases hp.2.2.eq_or_lt with rfl | ht1
    · rw [(he s hp.1).2]
      exact hL _
    · intro i _ hm
      rw [L.range_toCircle] at hm
      exact hGB s ⟨h0, h1⟩ t ⟨hp.2.1, ht1⟩ (mem_iUnion.2 ⟨i, hm⟩)
  · rw [L.range_toCircle] at hm
    exact mem_iUnion.2 ⟨j, hm⟩

omit [T2Space S] in
/-- A shadow is an avoiding homotopy off the link. -/
theorem exists_avoiding_of_hasShadow {avoid : Set S} {j : Fin r} {θ θ' : ℝ}
    (hS : HasShadow (L.toCircle j) (A ∩ offOthers L j) e avoid θ θ') :
    ∃ σ : ℝ → S, ContinuousOn σ (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, σ s ∉ avoid) ∧
      IsAvoidingHomotopic A L.carrier (e ∘ σ) fun s => L j ((1 - s) * θ + s * θ') := by
  obtain ⟨σ, G, hσ, hG, hav, he, hc, hGA, hoff⟩ := hS
  refine ⟨σ, hσ, hav, G, hG, fun s hs => ⟨(he s hs).1, by rw [(he s hs).2, L.toCircle_exp]⟩,
    fun t ht => ?_, fun p hp => (hGA p hp).1, fun s hs t ht hm => ?_⟩
  · have h0 := (he 0 (left_mem_Icc.2 zero_le_one)).1
    have h1 := (he 1 (right_mem_Icc.2 zero_le_one)).1
    rw [(hc 0 (left_mem_Icc.2 zero_le_one)).1] at h0
    rw [(hc 0 (left_mem_Icc.2 zero_le_one)).2] at h1
    exact ⟨(hc t ht).1.trans h0, (hc t ht).2.trans h1⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    by_cases hij : i = j
    · subst hij
      exact hoff s hs t ht (by rwa [L.range_toCircle])
    · exact (hGA (s, t) ⟨Ioo_subset_Icc_self hs, Ico_subset_Icc_self ht⟩).2 i hij
        (by rwa [L.range_toCircle])

/-- **Shadows across a finger.**  An arc with a shadow, of which at most one end is at the centre
of the disc, gives one for the arc to which it is carried. -/
theorem hasShadow_finger (hb : IsBox e A L.carrier L'.carrier ψ R h q) {avoid : Set S}
    (hdis : Disjoint (ψ '' closedBall 0 R) avoid) {j : Fin r} {θ θ' ρ ρ' : ℝ} (hθ : θ < θ')
    (hθ' : θ' < θ + 2 * Real.pi) (hρ : ρ < ρ') (hρ' : ρ' < ρ + 2 * Real.pi)
    (hS : HasShadow (L.toCircle j) (A ∩ offOthers L j) e avoid θ θ')
    (hends : ∀ x y, L j θ = e x → L j θ' = e y →
      x ∉ ψ '' ball 0 R ∧ (y = ψ 0 ∨ y ∉ ψ '' ball 0 R) ∨
        y ∉ ψ '' ball 0 R ∧ (x = ψ 0 ∨ x ∉ ψ '' ball 0 R))
    (h0 : IsBox.dented q 1 (L j θ) = L' j ρ) (h1 : IsBox.dented q 1 (L j θ') = L' j ρ')
    (hsub : ∀ x ∈ Icc ρ ρ', L' j x ∈ IsBox.dented q 1 ∘ L j '' Icc θ θ') :
    HasShadow (L'.toCircle j) (A ∩ offOthers L' j) e (avoid ∪ ψ '' sphere (-(1 / 2) : ℂ) 1)
      ρ ρ' := by
  obtain ⟨σ, hσ, hav, hG⟩ := exists_avoiding_of_hasShadow hS
  obtain ⟨e0, e1⟩ := hG.ends
  simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add, comp_apply] at e0 e1
  -- the carried homotopy
  obtain ⟨σ', hσ', hav', hG'⟩ : ∃ σ' : ℝ → S, ContinuousOn σ' (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, σ' s ∉ avoid ∪ ψ '' sphere (-(1 / 2) : ℂ) 1) ∧
      IsAvoidingHomotopic A L'.carrier (e ∘ σ')
        (IsBox.dented q 1 ∘ fun s => L j ((1 - s) * θ + s * θ')) := by
    have hflip : MapsTo (fun s : ℝ => 1 - s) (Icc 0 1) (Icc 0 1) :=
      fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rcases hends (σ 0) (σ 1) e0 e1 with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact hb.exists_transfer hdis hσ hav hG hx hy
    · obtain ⟨σ', hσ', hav', hG'⟩ := hb.exists_transfer (σ := fun s => σ (1 - s)) hdis
        (hσ.comp (continuous_const.sub continuous_id).continuousOn hflip)
        (fun s hs => hav _ (hflip hs)) hG.reverse (by simpa using hy) (by simpa using hx)
      refine ⟨fun s => σ' (1 - s), hσ'.comp (continuous_const.sub continuous_id).continuousOn
        hflip, fun s hs => hav' _ (hflip hs), hG'.reverse.congr (fun _ _ => rfl) fun s _ => ?_⟩
      simp [comp_apply]
  -- the parameter of the new arc
  have hline : ∀ {u v : ℝ}, u < v → ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) * u + s * v ∈ Icc u v :=
    fun {u v} huv s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  obtain ⟨φ, hφc, hφ, hG''⟩ := hG'.exists_reparam
    (δ := fun s => L' j ((1 - s) * ρ + s * ρ'))
    (hb.continuous_dented.comp_continuousOn
      ((L.contMDiff j).continuous.comp (by fun_prop)).continuousOn)
    (fun s hs t ht he => injOn_lineMap L j hθ hθ' hs ht
      (Manifold.injective_implantOn hb.box_injOn carry_injective
        (dent_mapsTo (right_mem_Icc.2 zero_le_one)) he))
    ((L'.contMDiff j).continuous.comp (by fun_prop)).continuousOn
    (injOn_lineMap L' j hρ hρ') (by simpa using h0.symm) (by simpa using h1.symm) fun s hs => by
      obtain ⟨x, hx, hxe⟩ := hsub _ (hline hρ s hs)
      refine ⟨(x - θ) / (θ' - θ), ⟨div_nonneg (by linarith [hx.1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [hx.2])⟩, ?_⟩
      show IsBox.dented q 1 (L j _) = _
      rw [show (1 - (x - θ) / (θ' - θ)) * θ + (x - θ) / (θ' - θ) * θ' = x by
        field_simp [(sub_pos.2 hθ).ne']; ring]
      exact hxe
  exact hasShadow_of_avoiding (hσ'.comp hφc hφ) (fun s hs => hav' _ (hφ hs)) hG''

omit [T2Space S] in
/-- **The short arc.**  An arc of the new link which is the short arc, run either way, has the
segment under it as its shadow. -/
theorem hasShadow_shortArc (hb : IsBox e A L.carrier L'.carrier ψ R h q) {avoid : Set S}
    (hdis : Disjoint (ψ '' closedBall 0 R) avoid) {j : Fin r} {ρ ρ' : ℝ} (hρ : ρ < ρ')
    (hρ' : ρ' < ρ + 2 * Real.pi)
    (hends : L' j ρ = q (curve 0) ∧ L' j ρ' = q (curve 1) ∨
      L' j ρ = q (curve 1) ∧ L' j ρ' = q (curve 0))
    (hsub : ∀ x ∈ Icc ρ ρ', ∃ u ∈ Icc (0 : ℝ) 1, L' j x = q (curve u)) :
    HasShadow (L'.toCircle j) (A ∩ offOthers L' j) e (avoid ∪ ψ '' sphere (-(1 / 2) : ℂ) 1)
      ρ ρ' := by
  obtain ⟨hG, hav⟩ := hb.short_arc
  have hR : ∀ s ∈ Icc (0 : ℝ) 1, ψ ((-s : ℝ) : ℂ) ∈ ψ '' closedBall 0 R := fun s hs =>
    mem_image_of_mem ψ (mem_closedBall_zero_iff.2 (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hs.1]
      linarith [hs.2, hb.two_lt]))
  have hav' : ∀ s ∈ Icc (0 : ℝ) 1,
      ψ ((-s : ℝ) : ℂ) ∉ avoid ∪ ψ '' sphere (-(1 / 2) : ℂ) 1 :=
    fun s hs h' => h'.elim (fun h'' => disjoint_left.1 hdis (hR s hs) h'') (hav s hs)
  have hσ : ContinuousOn (fun s : ℝ => ψ ((-s : ℝ) : ℂ)) (Icc 0 1) :=
    hb.disc_continuousOn.comp (Complex.continuous_ofReal.comp continuous_neg).continuousOn
      fun s hs => mem_closedBall_zero_iff.2 (by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hs.1]
        linarith [hs.2, hb.two_lt])
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, curve u ∈ ball (0 : ℂ × ℝ) 61 := fun u hu => by
    rw [curve, offset_of_abs_le (by rw [abs_of_nonneg hu.1]; linarith [hu.2]), mem_ball_zero_iff,
      Prod.norm_def, max_lt_iff, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg hu.1, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hu.2], by linarith [neg_half_lt_height hu],
      by linarith [height_nonpos_iff.2 (.inr hu : u ≤ -1 ∨ u ∈ Icc (0 : ℝ) 1)]⟩
  have hqi : InjOn (fun u => q (curve u)) (Icc 0 1) := fun u hu v hv he => by
    have h1 := (Prod.ext_iff.1 (hb.box_injOn (hmem u hu) (hmem v hv) he)).1
    simp only [curve, Complex.ofReal_inj] at h1
    rw [offset_of_abs_le (by rw [abs_of_nonneg hu.1]; linarith [hu.2]),
      offset_of_abs_le (by rw [abs_of_nonneg hv.1]; linarith [hv.2])] at h1
    linarith
  have hqc : ContinuousOn (fun u => q (curve u)) (Icc 0 1) :=
    hb.box_continuousOn.comp ((Complex.continuous_ofReal.comp continuous_offset).prodMk
      continuous_height).continuousOn hmem
  have hflip : MapsTo (fun s : ℝ => 1 - s) (Icc 0 1) (Icc 0 1) :=
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hline : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) * ρ + s * ρ' ∈ Icc ρ ρ' :=
    fun s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hδc : ContinuousOn (fun s => L' j ((1 - s) * ρ + s * ρ')) (Icc 0 1) :=
    ((L'.contMDiff j).continuous.comp (by fun_prop)).continuousOn
  rcases hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · obtain ⟨φ, hφc, hφ, hG'⟩ := hG.exists_reparam hqc hqi hδc (injOn_lineMap L' j hρ hρ')
      (by simpa using h0) (by simpa using h1) fun s hs => by
        obtain ⟨u, hu, he⟩ := hsub _ (hline s hs)
        exact ⟨u, hu, he.symm⟩
    exact hasShadow_of_avoiding (hσ.comp hφc hφ) (fun s hs => hav' _ (hφ hs)) hG'
  · obtain ⟨φ, hφc, hφ, hG'⟩ := hG.reverse.exists_reparam
      (hqc.comp (continuous_const.sub continuous_id).continuousOn hflip)
      (fun s hs t ht he => by linarith [hqi (hflip hs) (hflip ht) he]) hδc
      (injOn_lineMap L' j hρ hρ') (by simpa using h0) (by simpa using h1) fun s hs => by
        obtain ⟨u, hu, he⟩ := hsub _ (hline s hs)
        exact ⟨1 - u, hflip hu, by simp [he]⟩
    exact hasShadow_of_avoiding
      ((hσ.comp (continuous_const.sub continuous_id).continuousOn hflip).comp hφc hφ)
      (fun s hs => hav' _ (hflip (hφ hs))) hG'

end FloerAnalysis.Link

end
