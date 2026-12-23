/-
Lemmas only: the inverse of a flat chart.
-/
import Canon.Lemmas.BareCurves.Node.Sheets
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# The inverse of a flat chart

The coordinates of a flat chart and the time together have a smooth inverse, on an open set.

## Main results

* `BareCurves.IsFlatChart.exists_inverse`: the inverse.
* `BareCurves.HasSheets.exists_inverse`: at near times it is defined on a ball around the node.
-/

open Filter Function Manifold Metric Set Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {M : Type} {J' : ℝ → EndoField E X} {i : M → X} {φ : ℝ → X → Fin 3 → ℂ}
  {U : Set (ℝ × X)}

/-- **The inverse of a flat chart**. -/
theorem IsFlatChart.exists_inverse [Nonempty X] (h : IsFlatChart J' i φ U)
    (hE : Module.finrank ℝ E = 6) :
    ∃ (Z : Set (ℝ × (Fin 3 → ℂ))) (ψ : ℝ → (Fin 3 → ℂ) → X), IsOpen Z ∧
      ContMDiffOn 𝓘(ℝ, ℝ × (Fin 3 → ℂ)) 𝓘(ℝ, E) ∞ (fun q => ψ q.1 q.2) Z ∧
      (∀ q ∈ Z, (q.1, ψ q.1 q.2) ∈ U ∧ φ q.1 (ψ q.1 q.2) = q.2) ∧
      ∀ q ∈ U, (q.1, φ q.1 q.2) ∈ Z ∧ ψ q.1 (φ q.1 q.2) = q.2 := by
  have : FiniteDimensional ℝ E := .of_finrank_eq_succ hE
  let Φ (q : ℝ × X) : ℝ × (Fin 3 → ℂ) := (q.1, φ q.1 q.2)
  have hφ : ∀ q ∈ U, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, Fin 3 → ℂ) ∞
      (fun q : ℝ × X => φ q.1 q.2) q :=
    fun q hq => (h.contMDiffOn q hq).contMDiffAt (h.isOpen.mem_nhds hq)
  have hΦ : ∀ q ∈ U, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ × (Fin 3 → ℂ)) ∞ Φ q :=
    fun q hq => contMDiffAt_fst.prodMk_space (hφ q hq)
  have hi : InjOn Φ U := by
    rintro ⟨t, x⟩ hq ⟨t', x'⟩ hq' he
    obtain ⟨rfl, he⟩ := Prod.mk.inj he
    exact Prod.ext rfl (h.injOn t hq hq' he)
  have hb : ∀ q ∈ U,
      Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ × (Fin 3 → ℂ)) Φ q) := by
    rintro ⟨t, x⟩ hq
    let D : ℝ × E →L[ℝ] ℝ × (Fin 3 → ℂ) :=
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ × (Fin 3 → ℂ)) Φ (t, x)
    have hd := ((hΦ _ hq).mdifferentiableAt (by simp)).hasMFDerivAt
    have h1 : Injective D := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h2 := (ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℂ)).hasMFDerivAt.comp (t, x) hd
      have h3 : v.1 = 0 := by
        have h4 := DFunLike.congr_fun (hasMFDerivAt_unique h2 (hasMFDerivAt_fst (t, x))) v
        exact h4.symm.trans (congrArg Prod.fst hv)
      have h5 := hd.comp x ((mdifferentiableAt_const (c := t)).prodMk
        (mdifferentiableAt_id (I := 𝓘(ℝ, E)))).hasMFDerivAt
      have h6 := (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℂ)).hasMFDerivAt.comp x h5
      have h7 := congrArg (fun L : E →L[ℝ] Fin 3 → ℂ => L v.2) h6.mfderiv
      have h8 := congrArg (fun L : E →L[ℝ] ℝ × E => L v.2)
        (mfderiv_prod_right (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (x₀ := t) (y₀ := x))
      refine Prod.ext h3 ((injective_iff_map_eq_zero _).1 (h.injective_mfderiv _ hq) v.2
        (h7.trans ?_))
      refine congrArg Prod.snd ((congrArg D (h8.trans ?_)).trans hv)
      exact Prod.ext h3.symm rfl
    have h2 : Module.finrank ℝ (ℝ × E) = Module.finrank ℝ (ℝ × (Fin 3 → ℂ)) := by
      rw [Module.finrank_prod, Module.finrank_prod, hE, Module.finrank_pi_fintype]
      simp
    exact ⟨h1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (D : ℝ × E →ₗ[ℝ] ℝ × (Fin 3 → ℂ))) h2).1 h1⟩
  have hl : ∀ q ∈ U, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ × (Fin 3 → ℂ)) ∞ Φ q :=
    fun q hq => isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)))
      (mem_of_superset (h.isOpen.mem_nhds hq) hΦ) (hb q hq)
  let g := invFunOn Φ U
  have hg : ∀ q ∈ U, g (Φ q) = q := fun q hq => hi.leftInvOn_invFunOn hq
  have hZ : ∀ q ∈ U, ∃ g' : ℝ × (Fin 3 → ℂ) → ℝ × X, ContMDiffAt 𝓘(ℝ, ℝ × (Fin 3 → ℂ))
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ g' (Φ q) ∧ ∀ᶠ z in 𝓝 (Φ q), g' z ∈ U ∧ Φ (g' z) = z := by
    intro q hq
    have h1 := (hl q hq).localInverse_contMDiffAt
    refine ⟨_, h1, ?_⟩
    have h2 := (hl q hq).localInverse_left_inv (hl q hq).localInverse_mem_target
    filter_upwards [(hl q hq).localInverse_eventuallyEq_right,
      h1.continuousAt.preimage_mem_nhds (h2.symm ▸ h.isOpen.mem_nhds hq)] with z hz hz'
    exact ⟨hz', hz⟩
  refine ⟨Φ '' U, fun t z => (g (t, z)).2, isOpen_iff_mem_nhds.2 ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨g', -, h1⟩ := hZ q hq
    filter_upwards [h1] with z hz using ⟨_, hz⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨g', h0, h1⟩ := hZ q hq
    refine (h0.snd.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [h1] with z hz
    change (g z).2 = _
    rw [← hz.2, hg _ hz.1, hz.2]
  · rintro _ ⟨q, hq, rfl⟩
    change (q.1, (g (Φ q)).2) ∈ U ∧ φ q.1 (g (Φ q)).2 = φ q.1 q.2
    rw [hg q hq]
    exact ⟨hq, rfl⟩
  · exact fun q hq => ⟨mem_image_of_mem Φ hq, congrArg Prod.snd (hg q hq)⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {t₀ : ℝ}
  {u : S → X} {n : ℕ} {Ω : Set ℂ} {κ : Fin n → ℂ → S}

/-- The inverse of the flat chart at a node. -/
theorem HasSheets.exists_inverse (h : HasSheets J' i t₀ u φ U Ω κ) (hE : Module.finrank ℝ E = 6) :
    ∃ (Z : Set (ℝ × (Fin 3 → ℂ))) (ψ : ℝ → (Fin 3 → ℂ) → X), IsOpen Z ∧
      ContMDiffOn 𝓘(ℝ, ℝ × (Fin 3 → ℂ)) 𝓘(ℝ, E) ∞ (fun q => ψ q.1 q.2) Z ∧
      (∀ q ∈ Z, (q.1, ψ q.1 q.2) ∈ U ∧ φ q.1 (ψ q.1 q.2) = q.2) ∧
      (∀ q ∈ U, (q.1, φ q.1 q.2) ∈ Z ∧ ψ q.1 (φ q.1 q.2) = q.2) ∧
      ∀ᶠ t in 𝓝 t₀, ∀ z, ‖z‖ ≤ 3 → (t, z) ∈ Z := by
  have : Nonempty X := ⟨(h.exists_eq 0 (by simp)).choose⟩
  obtain ⟨Z, ψ, hZ, hψ, h1, h2⟩ := h.isFlatChart.exists_inverse hE
  refine ⟨Z, ψ, hZ, hψ, h1, h2, ?_⟩
  have h3 := (isCompact_closedBall (0 : Fin 3 → ℂ) 3).eventually_forall_of_forall_eventually
    (x₀ := t₀) (P := fun t z => (t, z) ∈ Z) fun z hz => by
      obtain ⟨x, hx, rfl⟩ := h.exists_eq z (mem_closedBall_zero_iff.1 hz)
      exact hZ.mem_nhds (h2 _ hx).1
  exact h3.mono fun t ht z hz => ht z (mem_closedBall_zero_iff.2 hz)

end BareCurves
