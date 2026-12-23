/-
Moving finitely many points of a connected open set by a supported family.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.MovePoints

/-!
# Moving finitely many points inside an open set

In a vector space of dimension at least two, finitely many distinct points of a connected open set
are carried to any others by a smooth family of diffeomorphisms supported in the set.  Here the
family is needed, and not only its last stage, because an isotopy of tangles is built from it.

## Main results

* `FiniteTypeFoundations.RelativeKirby.exists_supportedFamily_forall_apply_eq`
-/

open Set Function Filter Metric Module Manifold
open scoped ContDiff Topology

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A point is carried to any point near it inside a given neighbourhood. -/
theorem eventually_exists_supportedFamily_apply_eq {W : Set E} (hW : IsOpen W) {a : E}
    (ha : a ∈ W) : ∀ᶠ b in 𝓝 a, ∃ Θ : ℝ → E → E, IsSupportedFamily W Θ ∧ Θ 1 a = b := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hW a ha
  filter_upwards [ball_mem_nhds a hρ] with b hb
  have hd : ∀ (s : ℝ) (y : E), fderiv ℝ (fun x => x + s • (b - a)) y = ContinuousLinearMap.id ℝ E :=
    fun s y => by rw [fderiv_add_const, fderiv_fun_id]
  have hmaps : ∀ s ∈ Icc (0 : ℝ) 1, a + s • (b - a) ∈ W := fun s hs => by
    refine hball (mem_ball_iff_norm.2 ?_)
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt (mem_ball_iff_norm.1 hb)
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ1, -, hev⟩ := exists_supportedFamily_extending
    (f := fun s x => x + s • (b - a)) (V := ∅) (isCompact_singleton (x := a)) isOpen_univ
    (subset_univ _) (contDiff_snd.add (contDiff_fst.smul contDiff_const)).contDiffOn
    (fun y _ => by simp) hW isOpen_empty (fun s y hy => hy.1.elim)
    (fun s _ => injOn_singleton _ _) (fun s _ y _ => by rw [hd]; exact bijective_id)
    (fun s hs y hy => Or.inl (mem_singleton_iff.1 hy ▸ hmaps s hs))
  refine ⟨Θ, hΘ, ?_⟩
  rw [hev.self_of_nhdsSet a rfl 1, hτ1]
  show a + (1 : ℝ) • (b - a) = b
  rw [one_smul, add_sub_cancel]

/-- Two points of a connected open set are carried into each other inside the set. -/
theorem exists_supportedFamily_apply_eq {W : Set E} (hW : IsOpen W) (hc : IsPreconnected W)
    {a b : E} (ha : a ∈ W) (hb : b ∈ W) :
    ∃ Θ : ℝ → E → E, IsSupportedFamily W Θ ∧ Θ 1 a = b := by
  refine hc.induction₂' (fun x y => ∃ Θ : ℝ → E → E, IsSupportedFamily W Θ ∧ Θ 1 x = y)
    (fun x hx => ?_) ?_ ha hb
  · filter_upwards [mem_nhdsWithin_of_mem_nhds
      (eventually_exists_supportedFamily_apply_eq hW hx)] with y hy
    obtain ⟨Θ, hΘ, hxy⟩ := hy
    obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
    exact ⟨⟨Θ, hΘ, hxy⟩, Θ', hΘ', by rw [← hxy, (hinv 1 x).1]⟩
  · rintro x y z - - - ⟨Θ, hΘ, hxy⟩ ⟨Θ₂, hΘ₂, hyz⟩
    exact ⟨fun t p => Θ₂ t (Θ t p), hΘ₂.comp hΘ, (congrArg (Θ₂ 1) hxy).trans hyz⟩

/-- **Moving finitely many points.**  In dimension at least two, finitely many distinct points of a
connected open set are carried to any others by a family supported in the set. -/
theorem exists_supportedFamily_forall_apply_eq (hE : 1 < finrank ℝ E) {W : Set E}
    (hW : IsOpen W) (hc : IsPreconnected W) {ι : Type*} [Finite ι] {x y : ι → E}
    (hx : Injective x) (hy : Injective y) (hxW : ∀ i, x i ∈ W) (hyW : ∀ i, y i ∈ W) :
    ∃ Θ : ℝ → E → E, IsSupportedFamily W Θ ∧ ∀ i, Θ 1 (x i) = y i := by
  classical
  cases nonempty_fintype ι
  suffices h : ∀ s : Finset ι, ∃ Θ : ℝ → E → E, IsSupportedFamily W Θ ∧
      ∀ i ∈ s, Θ 1 (x i) = y i by
    obtain ⟨Θ, hΘ, h⟩ := h Finset.univ
    exact ⟨Θ, hΘ, fun i => h i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ p => p, .refl W, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | @insert i s his ih =>
    obtain ⟨Θ, hΘ, hs⟩ := ih
    have hF : (y '' (s : Set ι)).Finite := s.finite_toSet.image y
    have hr : 1 < Module.rank ℝ E := by
      rw [← finrank_eq_rank]
      exact_mod_cast hE
    have hcd : IsPreconnected (W \ y '' (s : Set ι)) :=
      Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, E)) hr hW hc
        (fun p _ => BoundarylessManifold.isInteriorPoint) hF
    have hai : Θ 1 (x i) ∈ W \ y '' (s : Set ι) := by
      refine ⟨hΘ.mapsTo 1 (hxW i), ?_⟩
      rintro ⟨j, hj, hji⟩
      rw [← hs j hj] at hji
      exact his (hx ((hΘ.bijective 1).1 hji) ▸ hj)
    have hbi : y i ∈ W \ y '' (s : Set ι) :=
      ⟨hyW i, fun ⟨j, hj, hji⟩ => his (hy hji ▸ hj)⟩
    obtain ⟨Θ₂, hΘ₂, h2⟩ :=
      exists_supportedFamily_apply_eq (hW.sdiff hF.isClosed) hcd hai hbi
    refine ⟨fun t p => Θ₂ t (Θ t p), (hΘ₂.mono sdiff_subset).comp hΘ, fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact h2
    · show Θ₂ 1 (Θ 1 (x j)) = y j
      rw [hs j hj]
      exact hΘ₂.eq_of_notMem 1 fun h => h.2 ⟨j, hj, rfl⟩

end FiniteTypeFoundations.RelativeKirby

end
