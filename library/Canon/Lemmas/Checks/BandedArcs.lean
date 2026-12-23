/-
Banded points of a surface are oriented arcs, and what it means to preserve them.
-/
import Canon.Lemmas.Manifold.ArcReparam
import Canon.WRT.MappingClassOperator

/-!
# Banded points are oriented arcs

A banded point of a surface is recorded by a parametrisation of its interval.  We show that the
parametrisation carries no more than an oriented arc: the arc with its first end determines it up
to an increasing change of parameter, and an arc has just two directions.  So a diffeomorphism
preserves the banded points exactly when it carries their parametrisations to one another, up to
such changes of parameter.

## Main results

* `Checks.BandedArcs.exists_reparam_iff`: two banded points are the same oriented arc exactly
  when their parametrisations differ by a smooth increasing change of parameter.
* `Checks.BandedArcs.start_eq_or`: a banded point on the arc of another begins at its first end
  or, in the opposite direction, at its last end.
* `Checks.BandedArcs.isPreserved_iff`: a diffeomorphism preserves the banded points exactly when
  it permutes their parametrisations up to increasing changes of parameter, keeping the colours.
-/

open scoped Manifold ContDiff
open Set WRT

noncomputable section

namespace Checks.BandedArcs

variable {S : BordismB.ExtendedSurface}

/-- An increasing change of parameter maps `[-1, 1]` onto itself. -/
theorem image_reparam {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hpos : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < deriv ψ t) (h₀ : ψ (-1) = -1) (h₁ : ψ 1 = 1) :
    ψ '' Icc (-1) 1 = Icc (-1) 1 := by
  have hmono : StrictMonoOn ψ (Icc (-1) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hψ.continuous.continuousOn
      fun t ht => hpos t (interior_subset ht)
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    have h := (hmono.monotoneOn.mapsTo_Icc) ht
    rwa [h₀, h₁] at h
  · have h := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hψ.continuous.continuousOn
    rwa [h₀, h₁] at h

/-- **A banded point is an oriented arc.** Two banded points have the same arc and the same first
end exactly when a smooth change of parameter with positive derivative takes one parametrisation
to the other. -/
theorem exists_reparam_iff (P Q : BandedPoints S) (i : Fin P.count) (j : Fin Q.count) :
    (∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t ∈ Icc (-1 : ℝ) 1, 0 < deriv ψ t) ∧ ψ (-1) = -1 ∧
        ψ 1 = 1 ∧ ∀ t ∈ Icc (-1 : ℝ) 1, P.interval i t = Q.interval j (ψ t)) ↔
      P.interval i '' Icc (-1) 1 = Q.interval j '' Icc (-1) 1 ∧
        P.interval i (-1) = Q.interval j (-1) := by
  constructor
  · rintro ⟨ψ, hψ, hpos, h₀, h₁, he⟩
    refine ⟨?_, (he _ ⟨le_rfl, by norm_num⟩).trans (by rw [h₀])⟩
    rw [image_congr he, ← image_image (Q.interval j) ψ, image_reparam hψ hpos h₀ h₁]
  · rintro ⟨him, h₀⟩
    exact Manifold.exists_reparam_of_image_eq (P.contMDiffOn_interval i)
      (P.mfderivWithin_interval_ne_zero i)
      (fun a ha b hb h => (P.interval_injective i i a ha b hb h).2) (Q.contMDiffOn_interval j)
      (Q.mfderivWithin_interval_ne_zero j)
      (fun a ha b hb h => (Q.interval_injective j j a ha b hb h).2) him h₀

/-- **An arc has two directions.** A banded point with the arc of another one begins at one of its
two ends, which are different points. -/
theorem start_eq_or (P Q : BandedPoints S) (i : Fin P.count) (j : Fin Q.count)
    (him : P.interval i '' Icc (-1) 1 = Q.interval j '' Icc (-1) 1) :
    (P.interval i (-1) = Q.interval j (-1) ∨ P.interval i (-1) = Q.interval j 1) ∧
      Q.interval j (-1) ≠ Q.interval j 1 := by
  have hm : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hp : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hinj : ∀ (R : BandedPoints S) (k : Fin R.count), InjOn (R.interval k) (Icc (-1) 1) :=
    fun R k a ha b hb h => (R.interval_injective k k a ha b hb h).2
  refine ⟨?_, fun h => by linarith [hinj Q j hm hp h]⟩
  obtain ⟨s, hs, hse⟩ := him.subset (mem_image_of_mem _ hm)
  by_contra! hne
  -- the arc without its first end is connected, and meets both sides of `s`
  have hC : IsPreconnected (P.interval i '' Ioc (-1) 1) :=
    isPreconnected_Ioc.image _ ((P.contMDiffOn_interval i).continuousOn.mono Ioc_subset_Icc_self)
  have hclosed : ∀ a b, Icc a b ⊆ Icc (-1 : ℝ) 1 → IsClosed (Q.interval j '' Icc a b) :=
    fun a b h => (isCompact_Icc.image_of_continuousOn
      ((Q.contMDiffOn_interval j).continuousOn.mono h)).isClosed
  have hend : ∀ t ∈ Icc (-1 : ℝ) 1, P.interval i (-1) ≠ Q.interval j t →
      Q.interval j t ∈ P.interval i '' Ioc (-1) 1 := fun t ht h => by
    obtain ⟨u, hu, hue⟩ := him.superset (mem_image_of_mem _ ht)
    exact ⟨u, ⟨lt_of_le_of_ne hu.1 fun h' => h (by rw [h', hue]), hu.2⟩, hue⟩
  obtain ⟨x, ⟨u, hu, rfl⟩, ⟨a, ha, hae⟩, b, hb, hbe⟩ := isPreconnected_closed_iff.1 hC _ _
    (hclosed (-1) s (Icc_subset_Icc le_rfl hs.2)) (hclosed s 1 (Icc_subset_Icc hs.1 le_rfl))
    (by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨t, ht, hte⟩ := him.subset (mem_image_of_mem _ (Ioc_subset_Icc_self hu))
      rcases le_total t s with h | h
      · exact Or.inl ⟨t, ⟨ht.1, h⟩, hte⟩
      · exact Or.inr ⟨t, ⟨h, ht.2⟩, hte⟩)
    ⟨_, hend _ hm hne.1, _, ⟨le_rfl, hs.1⟩, rfl⟩ ⟨_, hend _ hp hne.2, _, ⟨hs.2, le_rfl⟩, rfl⟩
  have hab : a = b := hinj Q j ⟨ha.1, ha.2.trans hs.2⟩ ⟨hs.1.trans hb.1, hb.2⟩ (hae.trans hbe.symm)
  obtain rfl : a = s := le_antisymm ha.2 (hab ▸ hb.1)
  exact hu.1.ne (hinj P i hm (Ioc_subset_Icc_self hu) (hse.symm.trans hae))

/-- **What it means to preserve the banded points.** A diffeomorphism preserves them exactly when
it permutes their parametrisations up to smooth changes of parameter with positive derivative,
keeping the colours. -/
theorem isPreserved_iff (P : BandedPoints S)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier) :
    P.IsPreserved f ↔ ∃ (σ : Equiv.Perm (Fin P.count)) (ψ : Fin P.count → ℝ → ℝ),
      (∀ i, P.colour (σ i) = P.colour i) ∧ ∀ i, ContDiff ℝ ∞ (ψ i) ∧
        (∀ t ∈ Icc (-1 : ℝ) 1, 0 < deriv (ψ i) t) ∧ ψ i (-1) = -1 ∧ ψ i 1 = 1 ∧
        ∀ t ∈ Icc (-1 : ℝ) 1, f (P.interval i t) = P.interval (σ i) (ψ i t) := by
  -- the image of the banded points
  let Q : BandedPoints S :=
    { count := P.count
      interval := fun i t => f (P.interval i t)
      colour := P.colour
      contMDiffOn_interval := fun i => f.contMDiff.comp_contMDiffOn (P.contMDiffOn_interval i)
      mfderivWithin_interval_ne_zero := fun i t ht h => by
        have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (-1 : ℝ) 1) t :=
          (uniqueDiffOn_Icc (by norm_num) t ht).uniqueMDiffWithinAt
        change mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (f ∘ P.interval i) (Icc (-1) 1) t = 0 at h
        rw [mfderiv_comp_mfderivWithin t (f.contMDiff.mdifferentiableAt (by simp))
          ((P.contMDiffOn_interval i t ht).mdifferentiableWithinAt (by simp)) hu] at h
        refine P.mfderivWithin_interval_ne_zero i t ht (ContinuousLinearMap.ext fun v => ?_)
        exact (f.mfderivToContinuousLinearEquiv (by simp) _).injective
          ((DFunLike.congr_fun h v).trans (map_zero _).symm)
      interval_injective := fun i j t ht s hs h =>
        P.interval_injective i j t ht s hs (f.injective h) }
  have him : ∀ i, f '' (P.interval i '' Icc (-1) 1) = Q.interval i '' Icc (-1) 1 :=
    fun i => image_image f (P.interval i) _
  constructor
  · rintro ⟨σ, hc, h⟩
    choose ψ hψ using fun i => (exists_reparam_iff Q P i (σ i)).2 ⟨him i ▸ (h i).1, (h i).2⟩
    exact ⟨σ, ψ, hc, hψ⟩
  · rintro ⟨σ, ψ, hc, hψ⟩
    refine ⟨σ, hc, fun i => ?_⟩
    rw [him i]
    exact (exists_reparam_iff Q P i (σ i)).1 ⟨ψ i, hψ i⟩

end Checks.BandedArcs
