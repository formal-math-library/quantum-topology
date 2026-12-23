import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphStep
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseCalculus
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Extending functions with second derivatives in an open convex set

Let a function smooth along fibres be given on an open set and agree at one parameter with a
function on the whole space whose second derivatives lie in an open convex set of forms.  Near a
compact set of that fibre it agrees with a function on all fibres with second derivatives in that
set, which at that parameter is the given one: cut the difference off in the coordinates, where
openness keeps the set at the parameters nearby, and in the parameter, where convexity keeps it.

## Main results

* `CobordismGeneral.Generation.exists_parameter_cutoff`: cutting off in the parameter.
* `CobordismGeneral.Generation.exists_extension_of_forms`.
-/

open Set Filter Metric Canon Canon.Bordism
open scoped ContDiff Topology

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

variable {V P : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MetricSpace P] {R : Set (V →L[ℝ] V →L[ℝ] ℝ)}

omit [FiniteDimensional ℝ V] in
/-- **Cutting off in the parameter.** A weight of the parameter which is one near a point and zero
off a neighbourhood cuts functions smooth along the fibres over the neighbourhood off to functions
smooth along all fibres. -/
theorem exists_parameter_cutoff {x : P} {O : Set P} (hO : O ∈ 𝓝 x) :
    ∃ (θ : P → ℝ) (δ : ℝ), 0 < δ ∧ (∀ s, θ s ∈ Icc (0 : ℝ) 1) ∧ (∀ s ∈ ball x δ, θ s = 1) ∧
      ball x δ ⊆ O ∧ (∀ s, θ s = 0 ∨ s ∈ O) ∧
      ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {h : V × P → W},
        IsSmoothAlongFibres h (univ ×ˢ O) →
          IsSmoothAlongFibres (fun z ↦ θ z.2 • h z) univ := by
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.1 hO
  set δ := δ₀ / 3
  have hδ : 0 < δ := by positivity
  set θ : P → ℝ := fun s ↦ max 0 (min 1 (2 - dist s x / δ))
  have hθ : Continuous θ := by fun_prop
  have hθ₀ : ∀ s, 2 * δ ≤ dist s x → θ s = 0 := fun s hs ↦ by
    have : 2 ≤ dist s x / δ := by rwa [le_div_iff₀ hδ]
    exact max_eq_left (min_le_of_right_le (by linarith))
  refine ⟨θ, δ, hδ, fun s ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
    fun s hs ↦ ?_, (ball_subset_ball (by simp only [δ]; linarith)).trans hball, fun s ↦ ?_, ?_⟩
  · have hd : dist s x / δ ≤ 1 := by rw [div_le_one hδ]; exact (mem_ball.1 hs).le
    simp only [θ]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · by_cases hs : dist s x < δ₀
    · exact Or.inr (hball hs)
    · exact Or.inl (hθ₀ s (by simp only [δ]; linarith [not_lt.1 hs]))
  intro W _ _ h hh
  refine IsSmoothAlongFibres.of_local fun z _ ↦ ?_
  by_cases hz : dist z.2 x < δ₀
  · exact ⟨univ ×ˢ ball x δ₀, isOpen_univ.prod isOpen_ball, ⟨trivial, hz⟩,
      IsSmoothAlongFibres.comp_contDiff (g := fun w : ℝ × W ↦ w.1 • w.2)
        (contDiff_fst.smul contDiff_snd)
        ((IsSmoothAlongFibres.of_contDiff_param (g := fun w : V × ℝ ↦ w.2) contDiff_snd hθ _
          ).prodMk (hh.mono fun w hw ↦ ⟨trivial, hball hw.2⟩))
        (isOpen_univ.prod isOpen_ball)⟩
  · refine ⟨univ ×ˢ (closedBall x (2 * δ))ᶜ, isOpen_univ.prod isClosed_closedBall.isOpen_compl,
      ⟨trivial, fun h ↦ hz (lt_of_le_of_lt (mem_closedBall.1 h) (by simp only [δ]; linarith))⟩,
      (IsSmoothAlongFibres.of_contDiff (g := fun _ : V ↦ (0 : W)) contDiff_const).congr
        (isOpen_univ.prod isClosed_closedBall.isOpen_compl) fun w hw ↦ ?_⟩
    have h : 2 * δ ≤ dist w.2 x := (not_le.1 fun h ↦ hw.2 (mem_closedBall.2 h)).le
    simp [hθ₀ w.2 h]

omit [FiniteDimensional ℝ V] in
/-- The second derivative of a convex combination of functions with second derivatives in a convex
set lies in it. -/
theorem snd_fderiv_convexComb_mem (hRc : Convex ℝ R) {F₀ G₀ : V → ℝ} (hF : ContDiff ℝ ∞ F₀)
    (hG : ContDiff ℝ ∞ G₀) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {u : V}
    (hFu : fderiv ℝ (fderiv ℝ F₀) u ∈ R) (hGu : fderiv ℝ (fderiv ℝ G₀) u ∈ R) :
    fderiv ℝ (fderiv ℝ fun e ↦ (1 - t) • F₀ e + t • G₀ e) u ∈ R := by
  have h := hRc hFu hGu (a := 1 - t) (b := t) (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 _)
  have e₁ : fderiv ℝ (fun e ↦ (1 - t) • F₀ e + t • G₀ e) =
      fun e ↦ (1 - t) • fderiv ℝ F₀ e + t • fderiv ℝ G₀ e :=
    funext fun e ↦ (((hF.differentiable (by simp) e).hasFDerivAt.const_smul (1 - t)).add
      ((hG.differentiable (by simp) e).hasFDerivAt.const_smul t)).fderiv
  have hF' := (hF.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable (by simp) u
  have hG' := (hG.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable (by simp) u
  have e₂ : fderiv ℝ (fun e ↦ (1 - t) • fderiv ℝ F₀ e + t • fderiv ℝ G₀ e) u = _ :=
    ((hF'.hasFDerivAt.const_smul (1 - t)).add (hG'.hasFDerivAt.const_smul t)).fderiv
  rwa [e₁, e₂]

/-- **Extension with second derivatives in an open convex set.** A function which at one
parameter is one with second derivatives in the set agrees near a compact set of that fibre with a
function on all fibres with second derivatives in the set. -/
theorem exists_extension_of_forms (hR : IsOpen R) (hRc : Convex ℝ R) {F₀ : V → ℝ}
    (hF₀ : ContDiff ℝ ∞ F₀) (hF₀R : ∀ u, fderiv ℝ (fderiv ℝ F₀) u ∈ R) {U : Set (V × P)}
    (hU : IsOpen U) {G : V × P → ℝ} (hG : IsSmoothAlongFibres G U) {x : P}
    (hGx : ∀ u, (u, x) ∈ U → G (u, x) = F₀ u) {C : Set V} (hC : IsCompact C)
    (hCU : ∀ u ∈ C, (u, x) ∈ U) :
    ∃ (F : V × P → ℝ) (B : Set (V × P)), IsSmoothAlongFibres F univ ∧
      (∀ q, fibreDeriv (fibreDeriv F) q ∈ R) ∧ IsOpen B ∧ B ⊆ U ∧ (∀ u ∈ C, (u, x) ∈ B) ∧
      EqOn F G B ∧ ∀ u, F (u, x) = F₀ u := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨χ, hχ, hχ1, hχc, hχU⟩ := exists_contDiff_bump hC
    (hU.preimage (Continuous.prodMk_left x)) hCU
  obtain ⟨A, O, -, hO, hCA, hxO, hAO⟩ := generalized_tube_lemma hχc (isCompact_singleton (x := x))
    hU (fun q hq ↦ by rw [show q = (q.1, x) from Prod.ext rfl hq.2]; exact hχU hq.1)
  -- the difference, cut off in the coordinates
  set D : V × P → ℝ := fun q ↦ χ q.1 * (G q - F₀ q.1)
  have hDout : ∀ q : V × P, q.1 ∉ tsupport χ → D q = 0 := fun q hq ↦ by
    simp [D, image_eq_zero_of_notMem_tsupport hq]
  have hUO : IsOpen ((univ : Set V) ×ˢ O) := isOpen_univ.prod hO
  have hD : IsSmoothAlongFibres D (univ ×ˢ O) := IsSmoothAlongFibres.of_local fun q hq ↦ by
    by_cases hu : q.1 ∈ tsupport χ
    · exact ⟨U, hU, hAO ⟨hCA hu, hq.2⟩, IsSmoothAlongFibres.comp_contDiff
        (g := fun z : (ℝ × ℝ) × ℝ ↦ z.1.1 * (z.2 - z.1.2))
        ((contDiff_fst.comp contDiff_fst).mul (contDiff_snd.sub (contDiff_snd.comp contDiff_fst)))
        (((IsSmoothAlongFibres.of_contDiff (g := χ) hχ).prodMk
          (IsSmoothAlongFibres.of_contDiff (g := F₀) hF₀)).prodMk hG) hU⟩
    · exact ⟨(tsupport χ)ᶜ ×ˢ univ, (isClosed_tsupport χ).isOpen_compl.prod isOpen_univ,
        ⟨hu, trivial⟩, (IsSmoothAlongFibres.of_contDiff (g := fun _ ↦ (0 : ℝ))
          contDiff_const).congr ((isClosed_tsupport χ).isOpen_compl.prod isOpen_univ)
          fun z hz ↦ hDout z hz.1⟩
  -- at the parameters nearby the changed function keeps the set
  set G₁ : V × P → ℝ := fun q ↦ F₀ q.1 + D q
  have hG₁ : IsSmoothAlongFibres G₁ (univ ×ˢ O) :=
    (IsSmoothAlongFibres.of_contDiff (g := F₀) hF₀).add hD
  have hev : ∀ᶠ s in 𝓝 x, ∀ u, fibreDeriv (fibreDeriv G₁) (u, s) ∈ R := by
    have hev' : ∀ᶠ s in 𝓝 x, ∀ u ∈ tsupport χ, fibreDeriv (fibreDeriv G₁) (u, s) ∈ R := by
      refine hχc.eventually_forall_of_forall_eventually fun u _ ↦ ?_
      have h₁ : ContinuousAt (fun z : P × V ↦ fibreDeriv (fibreDeriv G₁) (z.2, z.1)) (x, u) :=
        ContinuousAt.comp (f := fun z : P × V ↦ (z.2, z.1))
          ((((hG₁.fibreDeriv hUO).fibreDeriv hUO).continuousOn).continuousAt
            (hUO.mem_nhds ⟨trivial, hxO (mem_singleton x)⟩)) (by fun_prop)
      refine h₁.preimage_mem_nhds (hR.mem_nhds ?_)
      have e : (fun e ↦ G₁ (e, x)) = F₀ := funext fun e ↦ by
        by_cases he : e ∈ tsupport χ
        · simp [G₁, D, hGx e (hχU he)]
        · simp [G₁, hDout (e, x) he]
      change fderiv ℝ (fderiv ℝ fun e ↦ G₁ (e, x)) u ∈ R
      rw [e]
      exact hF₀R u
    filter_upwards [hev'] with s hs u
    by_cases hu : u ∈ tsupport χ
    · exact hs u hu
    · have e : (fun e ↦ G₁ (e, s)) =ᶠ[𝓝 u] F₀ :=
        eventually_of_mem ((isClosed_tsupport χ).isOpen_compl.mem_nhds hu)
          fun z hz ↦ by simp [G₁, hDout (z, s) hz]
      change fderiv ℝ (fderiv ℝ fun e ↦ G₁ (e, s)) u ∈ R
      rw [e.fderiv.fderiv_eq]
      exact hF₀R u
  -- cut off in the parameter
  obtain ⟨θ, δ, hδ, hθ, hθ1, -, hθO, hcut⟩ :=
    exists_parameter_cutoff (V := V) (inter_mem hev (hO.mem_nhds (hxO (mem_singleton x))))
  set F : V × P → ℝ := fun q ↦ F₀ q.1 + θ q.2 * D q
  obtain ⟨C', hC'o, hCC', hχC'⟩ := eventually_nhdsSet_iff_exists.1 hχ1
  refine ⟨F, U ∩ C' ×ˢ ball x δ, (IsSmoothAlongFibres.of_contDiff (g := F₀) hF₀).add
      (hcut (hD.mono fun z hz ↦ ⟨trivial, hz.2.2⟩)), fun q ↦ ?_,
    hU.inter (hC'o.prod isOpen_ball), inter_subset_left,
    fun u hu ↦ ⟨hCU u hu, hCC' hu, mem_ball_self hδ⟩, fun q hq ↦ ?_, fun u ↦ ?_⟩
  · obtain ⟨u, s⟩ := q
    change fderiv ℝ (fderiv ℝ fun e ↦ F₀ e + θ s * D (e, s)) u ∈ R
    rcases hθO s with hs | ⟨hsR, hsO⟩
    · rw [show (fun e ↦ F₀ e + θ s * D (e, s)) = F₀ from funext fun e ↦ by simp [hs]]
      exact hF₀R u
    · have hg : ContDiff ℝ ∞ fun e ↦ G₁ (e, s) :=
        contDiff_iff_contDiffAt.2 fun e ↦ hG₁.1 (e, s) ⟨trivial, hsO⟩
      have e₀ : (fun e ↦ F₀ e + θ s * D (e, s)) =
          fun e ↦ (1 - θ s) • F₀ e + θ s • G₁ (e, s) :=
        funext fun e ↦ by simp only [G₁, smul_eq_mul]; ring
      rw [e₀]
      exact snd_fderiv_convexComb_mem hRc hF₀ hg (hθ s) (hF₀R u) (hsR u)
  · simp [F, D, hθ1 q.2 hq.2.2, hχC' q.1 hq.2.1]
  · by_cases hu : u ∈ tsupport χ
    · simp [F, D, hGx u (hχU hu)]
    · simp [F, hDout (u, x) hu]

end CobordismGeneral.Generation
