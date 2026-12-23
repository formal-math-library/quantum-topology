/-
Transported orientations do not change under homotopies of paths of operators.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Realisation
import Canon.Lemmas.InstantonFloer.TransportCompose
import Mathlib.Analysis.Convex.Basic

/-!
# Homotopy invariance of transported orientations

Along the rows of a square of realised Fredholm operators the transported sign between two
borders that frame the two edges is the same, so in a convex set of parameters it depends only on
the end points of the path.

## Main results

* `FloerAnalysis.Orientation.transportSign_congr`: only the values on good unknowns matter.
* `FloerAnalysis.Orientation.Realisation.transportSign_eq_of_square`: homotopy invariance.
* `FloerAnalysis.Orientation.Realisation.transportSign_eq_of_convex`: in a convex set of
  parameters the sign depends on the end points alone.
-/

open Set Filter Topology SingularInstanton
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerAnalysis.Orientation

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]

omit [Module ℝ U] in
/-- The extended solution depends only on the values on the admitted unknowns. -/
theorem solve_congr {D D' : U → T} {S : Set U} (h : ∀ u ∈ S, D u = D' u) {m n : ℕ}
    (ψ : Fin m → T) (Q : U → Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) :
    Border.solve D S ψ Q M = Border.solve D' S ψ Q M := by
  funext w
  unfold Border.solve
  congr 1
  funext x
  exact propext (and_congr_right fun hx => by simp [Border.extend, h _ hx])

/-- Being a framing depends only on the values on the admitted unknowns. -/
theorem isFraming_congr {D D' : U → T} {S : Set U} {R : Set T} {Q0 : Set (U → ℝ)}
    (h : ∀ u ∈ S, D u = D' u) (b : Border U T) :
    b.IsFraming D S R Q0 ↔ b.IsFraming D' S R Q0 := by
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => forall₂_congr fun f _ => forall_congr' fun y => ?_
  exact existsUnique_congr fun x => and_congr_right fun hx => by simp [Border.extend, h _ hx]

/-- The relative sign depends only on the values on the admitted unknowns. -/
theorem relSign_congr {D D' : U → T} {S : Set U} {R : Set T} {Q0 : Set (U → ℝ)}
    (h : ∀ u ∈ S, D u = D' u) (f g : Border U T) :
    relSign D S R Q0 f g = relSign D' S R Q0 f g := by
  classical
  simp only [relSign, Border.compMatrix, solve_congr h, isFraming_congr h]

/-- Transport depends only on the values on the admitted unknowns. -/
theorem transportSign_congr {D D' : ℝ → U → T} {S : Set U} {R : Set T} {Q0 : Set (U → ℝ)}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ S, D t u = D' t u) {f0 f1 : Border U T} {s : ℤ}
    (hs : TransportSign D S R Q0 f0 f1 s) : TransportSign D' S R Q0 f0 f1 s := by
  obtain ⟨hl, N, r, g, h0, h1, hm, hfr, hc, rfl⟩ := hs
  have hr : ∀ i, r i ∈ Icc (0 : ℝ) 1 := fun i =>
    ⟨h0 ▸ hm.monotone (Fin.zero_le i), h1 ▸ hm.monotone (Fin.le_last i)⟩
  have hsub : ∀ i : Fin (N + 1), Icc (r i.castSucc) (r i.succ) ⊆ Icc 0 1 := fun i =>
    Icc_subset_Icc (hr _).1 (hr _).2
  refine ⟨fun t ht => ?_, N, r, g, h0, h1, hm,
    fun i t ht => (isFraming_congr (h t (hsub i ht)) _).1 (hfr i t ht), fun i f hf y => ?_, ?_⟩
  · obtain ⟨⟨E, hE, hlin⟩, hF⟩ := hl t ht
    refine ⟨⟨E, hE, ?_⟩, hF⟩
    rwa [show (fun u : E => D' t u) = fun u : E => D t u from
      funext fun u => (h t ht u (hE ▸ u.2)).symm]
  · refine ⟨(hc i f hf y).1.congr fun t ht => ?_,
      fun q hq => ((hc i f hf y).2 q hq).congr fun t ht => ?_⟩ <;>
    · dsimp only
      rw [solve_congr (h t (hsub i ht))]
  · simp only [relSign_congr (h 0 (left_mem_Icc.2 zero_le_one)),
      relSign_congr (h 1 (right_mem_Icc.2 zero_le_one)), relSign_congr (h _ (hr _))]

namespace Realisation

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
  (R : Realisation U0 T0 Q0 W E)

/-- Along the rows of a square of realised Fredholm maps two borders that frame the two edges
differ by one sign. -/
theorem transportSign_eq_of_square {D : ℝ × ℝ → U → T} {L : ℝ × ℝ → W →L[ℝ] E}
    (hR : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, R.Realises (D p) (L p))
    (hL : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, IsFredholm (L p))
    (hc : ContinuousOn L (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) {f0 f1 : Border U T}
    (h0 : ∀ σ ∈ Icc (0 : ℝ) 1, f0.IsFraming (D (σ, 0)) U0 T0 Q0)
    (h1 : ∀ σ ∈ Icc (0 : ℝ) 1, f1.IsFraming (D (σ, 1)) U0 T0 Q0) {s s' : ℤ}
    (hs : TransportSign (fun τ => D (0, τ)) (U0 : Set U) T0 Q0 f0 f1 s)
    (hs' : TransportSign (fun τ => D (1, τ)) (U0 : Set U) T0 Q0 f0 f1 s') : s = s' := by
  set I := Icc (0 : ℝ) 1 with hI
  have hrow : ∀ σ ∈ I, ∃ v : ℤ, TransportSign (fun τ => D (σ, τ)) (U0 : Set U) T0 Q0 f0 f1 v :=
    fun σ hσ => R.exists_transportSign (fun τ hτ => hR _ ⟨hσ, hτ⟩) (fun τ hτ => hL _ ⟨hσ, hτ⟩)
      (hc.comp (continuous_const.prodMk continuous_id).continuousOn fun τ hτ => ⟨hσ, hτ⟩) f0 f1
  choose! v hv using hrow
  suffices hv' : ContinuousOn v I by
    rw [hs.eq_sign (hv 0 (left_mem_Icc.2 zero_le_one)),
      hs'.eq_sign (hv 1 (right_mem_Icc.2 zero_le_one))]
    exact isPreconnected_Icc.constant hv' (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one)
  intro σ₀ hσ₀
  obtain ⟨-, N, r, g, r0, r1, hm, hfr, -, -⟩ := hv σ₀ hσ₀
  have hr : ∀ i, r i ∈ I := fun i =>
    ⟨r0 ▸ hm.monotone (Fin.zero_le i), r1 ▸ hm.monotone (Fin.le_last i)⟩
  have hsub : ∀ i : Fin (N + 1), Icc (r i.castSucc) (r i.succ) ⊆ I := fun i =>
    Icc_subset_Icc (hr _).1 (hr _).2
  have hnear : ∀ i, ∀ᶠ σ in 𝓝 σ₀, ∀ τ ∈ Icc (r (Fin.castSucc i)) (r i.succ), σ ∈ I → τ ∈ I →
      (g i).IsFraming (D (σ, τ)) U0 T0 Q0 := by
    intro i
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun τ hτ => ?_
    have := R.eventually_isFraming (S := I ×ˢ I) hR hL hc (τ₀ := (σ₀, τ))
      ⟨hσ₀, hsub i hτ⟩ (hfr i τ hτ)
    rw [eventually_nhdsWithin_iff] at this
    filter_upwards [this] with z hz hzσ hzτ
    exact hz ⟨hzσ, hzτ⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hnear)
  refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun _ => v σ₀) continuousWithinAt_const
    ?_ rfl
  filter_upwards [inter_mem_nhdsWithin I (Metric.ball_mem_nhds σ₀ hε)] with σ hσ
  -- the chain of `σ₀` serves every parameter between `σ₀` and `σ`
  have hseg : ∀ x ∈ uIcc σ₀ σ, x ∈ I ∧ ∀ i, ∀ τ ∈ Icc (r (Fin.castSucc i)) (r i.succ),
      (g i).IsFraming (D (x, τ)) U0 T0 Q0 := by
    intro x hx
    have hxI : x ∈ I := uIcc_subset_Icc hσ₀ hσ.1 hx
    have hd : dist x σ₀ < ε := by
      have h2 := hσ.2
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at h2
      rw [Real.dist_eq, abs_lt]
      rcases mem_uIcc.1 hx with h | h <;> constructor <;> linarith [h.1, h.2, h2.1, h2.2]
    exact ⟨hxI, fun i τ hτ => hball hd i τ hτ hxI (hsub i hτ)⟩
  let V : ℝ → ℤ := fun x => relSign (D (x, 0)) (U0 : Set U) T0 Q0 f0 (g 0) *
      (∏ i : Fin N, relSign (D (x, r i.succ.castSucc)) (U0 : Set U) T0 Q0 (g i.castSucc)
        (g i.succ)) * relSign (D (x, 1)) (U0 : Set U) T0 Q0 (g (Fin.last N)) f1
  have hV : ∀ x ∈ uIcc σ₀ σ, v x = V x := by
    intro x hx
    obtain ⟨hxI, hxf⟩ := hseg x hx
    refine (hv x hxI).eq_sign ⟨fun τ hτ => R.isLinearOn (hR _ ⟨hxI, hτ⟩), N, r, g, r0, r1, hm,
      hxf, fun i f hf y => ?_, rfl⟩
    exact R.continuousOn_solve (fun τ hτ => hR _ ⟨hxI, hsub i hτ⟩)
      (fun τ hτ => hL _ ⟨hxI, hsub i hτ⟩)
      (hc.comp (continuous_const.prodMk continuous_id).continuousOn
        fun τ hτ => ⟨hxI, hsub i hτ⟩) (hxf i) f hf y
  -- each factor is constant on the segment
  have hconst : ∀ (τ : ℝ) (_ : τ ∈ I) (a b : Border U T),
      (∀ x ∈ uIcc σ₀ σ, a.IsFraming (D (x, τ)) U0 T0 Q0) →
      (∀ x ∈ uIcc σ₀ σ, b.IsFraming (D (x, τ)) U0 T0 Q0) →
      relSign (D (σ, τ)) (U0 : Set U) T0 Q0 a b = relSign (D (σ₀, τ)) (U0 : Set U) T0 Q0 a b := by
    intro τ hτ a b ha hb
    refine relSign_eq_of_continuousOn (D := fun x => D (x, τ))
      (fun x hx => (hR _ ⟨(hseg x hx).1, hτ⟩).isLinearMap) ha hb
      ((ha σ₀ left_mem_uIcc).index_eq (hR _ ⟨hσ₀, hτ⟩).isLinearMap (hb σ₀ left_mem_uIcc))
      (fun f hf y => R.continuousOn_solve (fun x hx => hR _ ⟨(hseg x hx).1, hτ⟩)
        (fun x hx => hL _ ⟨(hseg x hx).1, hτ⟩)
        (hc.comp (continuous_id.prodMk continuous_const).continuousOn
          fun x hx => ⟨(hseg x hx).1, hτ⟩) hb f hf y)
      right_mem_uIcc left_mem_uIcc
  have hm' : ∀ i : Fin (N + 1), r i.castSucc ≤ r i.succ := fun i =>
    hm.monotone (Fin.castSucc_le_succ i)
  have hg0 : ∀ x ∈ uIcc σ₀ σ, (g 0).IsFraming (D (x, 0)) U0 T0 Q0 := fun x hx =>
    (hseg x hx).2 0 0 ⟨by simp [r0], (hr _).1⟩
  have hg1 : ∀ x ∈ uIcc σ₀ σ, (g (Fin.last N)).IsFraming (D (x, 1)) U0 T0 Q0 := fun x hx =>
    (hseg x hx).2 _ 1 ⟨(hr _).2, by rw [Fin.succ_last, r1]⟩
  rw [hV σ right_mem_uIcc, hV σ₀ left_mem_uIcc]
  simp only [V]
  rw [hconst 0 (left_mem_Icc.2 zero_le_one) _ _ (fun x hx => h0 x (hseg x hx).1) hg0,
    hconst 1 (right_mem_Icc.2 zero_le_one) _ _ hg1 (fun x hx => h1 x (hseg x hx).1),
    Finset.prod_congr rfl fun i _ => hconst _ (hr _) _ _
      (fun x hx => (hseg x hx).2 i.castSucc _ ⟨hm' i.castSucc, le_of_eq rfl⟩)
      (fun x hx => (hseg x hx).2 i.succ _ ⟨le_rfl, hm' i.succ⟩)]

/-- In a convex set of parameters the transported sign depends only on the end points of the
path. -/
theorem transportSign_eq_of_convex {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set P} (hK : Convex ℝ K) {D : P → U → T} {L : P → W →L[ℝ] E}
    (hR : ∀ p ∈ K, R.Realises (D p) (L p)) (hL : ∀ p ∈ K, IsFredholm (L p))
    (hc : ContinuousOn L K) {γ₀ γ₁ : ℝ → P} (hγ₀ : ContinuousOn γ₀ (Icc 0 1))
    (hγ₁ : ContinuousOn γ₁ (Icc 0 1)) (hm₀ : MapsTo γ₀ (Icc 0 1) K)
    (hm₁ : MapsTo γ₁ (Icc 0 1) K) (hsrc : γ₀ 0 = γ₁ 0) (htgt : γ₀ 1 = γ₁ 1)
    {f0 f1 : Border U T} (h0 : f0.IsFraming (D (γ₀ 0)) U0 T0 Q0)
    (h1 : f1.IsFraming (D (γ₀ 1)) U0 T0 Q0) {s s' : ℤ}
    (hs : TransportSign (fun τ => D (γ₀ τ)) (U0 : Set U) T0 Q0 f0 f1 s)
    (hs' : TransportSign (fun τ => D (γ₁ τ)) (U0 : Set U) T0 Q0 f0 f1 s') : s = s' := by
  let H : ℝ × ℝ → P := fun p => (1 - p.1) • γ₀ p.2 + p.1 • γ₁ p.2
  have hmaps : MapsTo H (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) K := fun p hp =>
    hK (hm₀ hp.2) (hm₁ hp.2) (sub_nonneg.2 hp.1.2) hp.1.1 (sub_add_cancel 1 p.1)
  have hH : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    ((continuousOn_const.sub continuousOn_fst).smul
        (hγ₀.comp continuousOn_snd fun p hp => hp.2)).add
      (continuousOn_fst.smul (hγ₁.comp continuousOn_snd fun p hp => hp.2))
  have e0 : ∀ σ, H (σ, 0) = γ₀ 0 := fun σ => by
    simp only [H, ← hsrc, ← add_smul, sub_add_cancel, one_smul]
  have e1 : ∀ σ, H (σ, 1) = γ₀ 1 := fun σ => by
    simp only [H, ← htgt, ← add_smul, sub_add_cancel, one_smul]
  refine R.transportSign_eq_of_square (D := fun p => D (H p)) (L := fun p => L (H p))
    (fun p hp => hR _ (hmaps hp)) (fun p hp => hL _ (hmaps hp)) (hc.comp hH hmaps)
    (fun σ _ => by rw [e0]; exact h0) (fun σ _ => by rw [e1]; exact h1) ?_ ?_
  · simpa [H] using hs
  · simpa [H] using hs'

end Realisation

end FloerAnalysis.Orientation
