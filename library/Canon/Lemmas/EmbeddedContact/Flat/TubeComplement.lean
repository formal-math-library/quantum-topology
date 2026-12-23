/-
The complement of the narrow tubes about closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.Flat.Linearised
import Canon.Lemmas.EmbeddedContact.Flat.Period
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The complement of narrow tubes

Functions that agree outside narrow tubes have the same derivatives there.

## Main results

* `EmbeddedContact.Flat.frameDeriv_eq_of_eqOn`: derivatives on the closure of an open set.
* `EmbeddedContact.Flat.subset_closure_interior_of_tubes`: the complement of the tubes is such a
  set.
-/

open Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Flat

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- Functions that agree on a set have the same derivatives there, if the set is the closure of an
open set. -/
theorem frameDeriv_eq_of_eqOn (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : M → V}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g) {S : Set M}
    (hS : S ⊆ closure (interior S)) (h : EqOn f g S) (k : Fin 3) :
    EqOn (Manifold.frameDeriv e k f) (Manifold.frameDeriv e k g) S := by
  have hk := contMDiffOn_univ.1 (he.contMDiffOn k)
  have h1 : EqOn (Manifold.frameDeriv e k f) (Manifold.frameDeriv e k g) (interior S) :=
    fun x hx => by
      have h2 : f =ᶠ[𝓝 x] g :=
        eventually_of_mem (isOpen_interior.mem_nhds hx) fun y hy => h (interior_subset hy)
      exact congrArg (fun L : TangentSpace (𝓡 3) x →L[ℝ] V => L (e k x)) h2.mfderiv_eq
  exact (h1.closure (Manifold.contMDiff_frameDeriv hk hf).continuous
    (Manifold.contMDiff_frameDeriv hk hg).continuous).mono hS

variable {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {ι : Type*} [Finite ι]
  {T ρ : ι → ℝ} {Ψ : ι → ℝ × ℂ → M} {H : ι → ℝ × ℂ → ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The complement of narrow tubes is the closure of an open set. -/
theorem subset_closure_interior_of_tubes [T2Space M] (hT : ∀ i, 0 < T i)
    (hΨ : ∀ i, IsContactTube α (T i) (ρ i) (Ψ i) (H i))
    (hd : Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j}))
    {δ : ℝ} (hδ : 0 < δ) (hδρ : ∀ i, δ < ρ i) :
    {x | ∀ i, x ∉ Ψ i '' {p | ‖p.2‖ < δ}} ⊆
      closure (interior {x | ∀ i, x ∉ Ψ i '' {p | ‖p.2‖ < δ}}) := by
  have hU : (⋃ i, Ψ i '' {p | ‖p.2‖ ≤ δ})ᶜ ⊆ interior {x | ∀ i, x ∉ Ψ i '' {p | ‖p.2‖ < δ}} := by
    refine interior_maximal ?_ (isClosed_iUnion_of_finite fun i =>
      (hΨ i).isClosed_image (hT i) (hδρ i)).isOpen_compl
    rintro x hx i ⟨p, hp, hpx⟩
    exact hx (mem_iUnion.2 ⟨i, p, show ‖p.2‖ ≤ δ from le_of_lt hp, hpx⟩)
  intro x hx
  by_cases hx' : x ∈ ⋃ i, Ψ i '' {p | ‖p.2‖ ≤ δ}
  · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx'
    replace hp : ‖p.2‖ = δ := le_antisymm hp (not_lt.1 fun h => hx i ⟨p, h, rfl⟩)
    have h1 : ContinuousAt (fun t : ℝ => Ψ i (p.1, (1 + t) • p.2)) 0 :=
      ContinuousAt.comp (g := Ψ i) (by
        rw [add_zero, one_smul]
        exact ((hΨ i).contMDiffAt (hp.trans_lt (hδρ i))).continuousAt) (by fun_prop)
    refine mem_closure_of_tendsto (f := fun t : ℝ => Ψ i (p.1, (1 + t) • p.2)) (b := 𝓝[>] 0)
      ?_ ?_
    · have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [add_zero, one_smul] at h2
    · filter_upwards [Ioo_mem_nhdsGT (show 0 < (ρ i - δ) / δ from
        div_pos (sub_pos.2 (hδρ i)) hδ)] with t ht
      have h2 : ‖(1 + t) • p.2‖ = (1 + t) * δ := by
        rw [norm_smul, hp, Real.norm_of_nonneg (add_nonneg zero_le_one ht.1.le)]
      have h3 : (1 + t) * δ < ρ i := by linarith [(lt_div_iff₀ hδ).1 ht.2]
      refine hU fun h4 => ?_
      obtain ⟨j, q, hq, hqp⟩ := mem_iUnion.1 h4
      replace hq : ‖q.2‖ ≤ δ := hq
      by_cases hij : j = i
      · subst hij
        have h5 := (((hΨ j).eq_iff _ _ (hq.trans_lt (hδρ j)) (h2.trans_lt h3)).1 hqp).1
        rw [h5, h2] at hq
        exact hq.not_gt (lt_mul_of_one_lt_left hδ (lt_add_of_pos_right _ ht.1))
      · exact disjoint_left.1 (hd hij) ⟨q, hq.trans_lt (hδρ j), hqp⟩ ⟨_, h2.trans_lt h3, rfl⟩
  · exact subset_closure (hU hx')

end EmbeddedContact.Flat
