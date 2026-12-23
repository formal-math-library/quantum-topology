/-
Uniform bounds of fibre derivatives on the punctured strip.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.FloerAnalysis.REG.BoundedDerivs
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedRep

/-!
# Uniform bounds in the fibre

A function of a point of the punctured strip, a parameter and a value has fibre bounds when each
of its derivatives in the parameter and the value is bounded, uniformly in the point, over compact
sets of parameters and smaller balls of values.  Values that factor through a compact space of
points have them.  The bounds pass to finite families of components and to integrals over `[0, 1]`.

## Main definitions

* `FloerAnalysis.Punctured.HasFibreBounds C U ρ f`: the bounds.

## Main results

* `FloerAnalysis.Punctured.HasFibreBounds.uniform`: the bounds as those of a family of maps.
* `FloerAnalysis.Punctured.HasFibreBounds.of_compact`: factorisation through a compact space.
* `FloerAnalysis.HasUniformDerivBounds.pi`, `FloerAnalysis.HasUniformDerivBounds.intervalIntegral`:
  components and integrals.
-/

open Set Metric Filter MeasureTheory
open scoped Topology ContDiff

noncomputable section

namespace FloerAnalysis

universe u

namespace HasUniformDerivBounds

/-- Families of components with bounds form a family with bounds. -/
theorem pi {ι κ X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [Fintype κ] {n : ℕ∞} {f : κ → ι → X → Y} {s : Set X}
    (h : ∀ c, HasUniformDerivBounds n (f c) s) (hs : UniqueDiffOn ℝ s) :
    HasUniformDerivBounds n (fun i x c => f c i x) s := by
  classical
  have key : ∀ F : Finset κ, HasUniformDerivBounds n
      (fun i x => ∑ c ∈ F, ContinuousLinearMap.single ℝ (fun _ : κ => Y) c (f c i x)) s := by
    intro F
    induction F using Finset.induction with
    | empty => simpa using (of_const (ι := ι) (c := fun _ : ι => (0 : κ → Y)) (C := 0)
        (fun _ => norm_zero.le) : HasUniformDerivBounds n _ s)
    | insert c F hc ih =>
      exact (((h c).clm_comp (ContinuousLinearMap.single ℝ (fun _ : κ => Y) c) hs).add ih hs).congr
        fun i x _ => Finset.sum_insert hc
  refine (key Finset.univ).congr fun i x _ => funext fun c => ?_
  simp [Finset.sum_apply, Pi.single_apply]

/-- Linear maps of norm at most one give a family with bounds on a bounded set. -/
theorem of_clm_family {ι X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {L : ι → X →L[ℝ] Y} (hL : ∀ i, ‖L i‖ ≤ 1)
    {s : Set X} (hb : Bornology.IsBounded s) (hs : UniqueDiffOn ℝ s) :
    HasUniformDerivBounds ⊤ (fun i x => L i x) s :=
  (of_const (c := L) hL).clm_apply (of_clm (ContinuousLinearMap.id ℝ X) hb hs) hs

/-- An integral over `[0, 1]` of jointly smooth maps has the bounds of the maps. -/
theorem intervalIntegral {ι : Type*} {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {s : Set X}
    {φ : ι → X → ℝ → Y} (hs : UniqueDiffOn ℝ s) (hconv : Convex ℝ s)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (Function.uncurry (φ i)) (s ×ˢ Icc (0 : ℝ) 1))
    (h : HasUniformDerivBounds ⊤ (fun p : ι × Icc (0 : ℝ) 1 => fun x => φ p.1 x p.2) s) :
    HasUniformDerivBounds ⊤ (fun i x => ∫ t in (0 : ℝ)..1, φ i x t) s := by
  have hle : ∀ k : ℕ, ∀ {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      {ψ : X → ℝ → G}, ContDiffOn ℝ ∞ (Function.uncurry ψ) (s ×ˢ Icc (0 : ℝ) 1) → ∀ C : ℝ,
      ∀ x ∈ s, (∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDerivWithin ℝ k (fun x => ψ x t) s x‖ ≤ C) →
        ‖iteratedFDerivWithin ℝ k (fun x => ∫ t in (0 : ℝ)..1, ψ x t) s x‖ ≤ C := by
    intro k
    induction k with
    | zero =>
      intro G _ _ _ ψ _ C x _ hC
      rw [norm_iteratedFDerivWithin_zero]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun t ht => ?_).trans
        (le_of_eq (by simp))
      rw [uIoc_of_le zero_le_one] at ht
      simpa [norm_iteratedFDerivWithin_zero] using hC t (Ioc_subset_Icc_self ht)
    | succ k ih =>
      intro G _ _ _ ψ hψ C x hx hC
      have hT : UniqueDiffOn ℝ (s ×ˢ Icc (0 : ℝ) 1) := hs.prod (uniqueDiffOn_Icc zero_lt_one)
      set D : X → ℝ → X →L[ℝ] G := fun p t =>
        (_root_.fderivWithin ℝ (Function.uncurry ψ) (s ×ˢ Icc (0 : ℝ) 1) (p, t)).comp
          (ContinuousLinearMap.inl ℝ X ℝ)
      have hDs : ContDiffOn ℝ ∞ (Function.uncurry D) (s ×ˢ Icc (0 : ℝ) 1) :=
        (hψ.fderivWithin hT (by simp)).clm_comp contDiffOn_const
      have hDd : ∀ p ∈ s, ∀ t ∈ Icc (0 : ℝ) 1,
          HasFDerivWithinAt (fun q => ψ q t) (D p t) s p := by
        intro p hp t ht
        have h1 := ((hψ.differentiableOn (by simp)) (p, t) ⟨hp, ht⟩).hasFDerivWithinAt
        have h2 : HasFDerivWithinAt (fun q : X => (q, t)) (ContinuousLinearMap.inl ℝ X ℝ) s p :=
          (hasFDerivAt_prodMk_left p t).hasFDerivWithinAt
        exact h1.comp p h2 fun q hq => mk_mem_prod hq ht
      have hsec : ∀ p ∈ s, ContinuousOn (ψ p) (Icc (0 : ℝ) 1) := fun p hp =>
        hψ.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hp, ht⟩
      have key : EqOn (_root_.fderivWithin ℝ (fun x => ∫ t in (0 : ℝ)..1, ψ x t) s)
          (fun x => ∫ t in (0 : ℝ)..1, D x t) s := fun p hp =>
        (hasFDerivWithinAt_intervalIntegral_of_convex hconv hsec hDd hDs.continuousOn
          hp).fderivWithin (hs p hp)
      rw [← norm_iteratedFDerivWithin_fderivWithin hs hx, iteratedFDerivWithin_congr key hx]
      refine ih hDs C x hx fun t ht => ?_
      rw [← iteratedFDerivWithin_congr (f₁ := _root_.fderivWithin ℝ (fun x => ψ x t) s)
        (fun p hp => (hDd p hp t ht).fderivWithin (hs p hp)) hx,
        norm_iteratedFDerivWithin_fderivWithin hs hx]
      exact hC t ht
  refine ⟨fun i => by exact_mod_cast contDiffOn_intervalIntegral_of_convex hconv hs (hφ i),
    fun k hk => ?_⟩
  obtain ⟨C, hC⟩ := h.2 k hk
  exact ⟨C, fun i x hx => hle k (hφ i) C x hx fun t ht => hC (i, ⟨t, ht⟩) x hx⟩

end HasUniformDerivBounds

namespace Punctured

variable {C : Finset ℝ} {P E G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Over compact sets of parameters in `U` and smaller balls of values every derivative in the
parameter and the value is bounded, uniformly in the point of the punctured strip. -/
def HasFibreBounds (C : Finset ℝ) (U : Set P) (ρ : ℝ) (f : ℝ × ℝ → P × E → G) : Prop :=
  ∀ K, K ⊆ U → IsCompact K → ∀ r < ρ, ∀ n : ℕ, ∃ B, ∀ x ∈ puncturedStrip C,
    ∀ z ∈ K ×ˢ closedBall (0 : E) r, ‖iteratedFDeriv ℝ n (f x) z‖ ≤ B

variable {U : Set P} {ρ : ℝ} {f : ℝ × ℝ → P × E → G}

/-- Over an open set of parameters inside a compact one the maps form a family with bounds. -/
theorem HasFibreBounds.uniform (h : HasFibreBounds C U ρ f)
    (hf : ∀ x ∈ puncturedStrip C, ContDiffOn ℝ ∞ (f x) (U ×ˢ ball 0 ρ)) {O K : Set P}
    (hO : IsOpen O) (hOK : O ⊆ K) (hKU : K ⊆ U) (hK : IsCompact K) {r : ℝ} (hr : r < ρ) :
    HasUniformDerivBounds ⊤ (fun x : puncturedStrip C => f x) (O ×ˢ ball 0 r) := by
  refine ⟨fun x => (hf x x.2).mono (prod_mono (hOK.trans hKU) (ball_subset_ball hr.le)),
    fun n _ => (h K hKU hK r hr n).imp fun B hB x z hz => ?_⟩
  rw [iteratedFDerivWithin_of_isOpen n (hO.prod isOpen_ball) hz]
  exact hB x x.2 z ⟨hOK hz.1, ball_subset_closedBall hz.2⟩

/-- Values that factor through points of a compact space, over which the fibre derivatives are
continuous, have fibre bounds. -/
theorem HasFibreBounds.of_compact [ProperSpace E] {Y : Type*} [TopologicalSpace Y] {Z : Set Y}
    (hZ : IsCompact Z) (hU : IsOpen U) {g : Y → P × E → G} {θ : ℝ × ℝ → Y}
    (hθ : MapsTo θ (puncturedStrip C) Z)
    (hg : ∀ n : ℕ, ContinuousOn (fun q : Y × (P × E) => iteratedFDeriv ℝ n (g q.1) q.2)
      (Z ×ˢ (U ×ˢ ball 0 ρ)))
    (hfg : ∀ x ∈ puncturedStrip C, EqOn (f x) (g (θ x)) (U ×ˢ ball 0 ρ)) :
    HasFibreBounds C U ρ f := by
  intro K hKU hK r hr n
  obtain ⟨B, hB⟩ :=
    (hZ.prod (hK.prod (isCompact_closedBall (0 : E) r))).exists_bound_of_continuousOn
    ((hg n).mono (prod_mono subset_rfl (prod_mono hKU (closedBall_subset_ball hr))))
  refine ⟨B, fun x hx z hz => ?_⟩
  have hmem : z ∈ U ×ˢ ball (0 : E) ρ := ⟨hKU hz.1, closedBall_subset_ball hr hz.2⟩
  have he : f x =ᶠ[𝓝 z] g (θ x) :=
    eventually_of_mem ((hU.prod isOpen_ball).mem_nhds hmem) (hfg x hx)
  rw [(he.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds]
  exact hB (θ x, z) ⟨hθ hx, hz⟩

end Punctured

end FloerAnalysis
