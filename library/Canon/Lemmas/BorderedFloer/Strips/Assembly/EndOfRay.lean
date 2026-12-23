/-
Ends of orbit spaces from glued rays.
-/
import Canon.Lemmas.BorderedFloer.Strips.Assembly.EndAt
import Mathlib.Topology.Order.IntermediateValue

/-!
# An end from a glued ray

In an orbit space with charts to the line, shrinking open sets that leave every orbit are an end
once a ray, continuous and injective in its parameter, runs into all of them and covers one of
them: the parameter is the length.

## Main results

* `FloerAnalysis.Orbits.image_mem_nhds_of_injOn`: a path without return is open.
* `FloerAnalysis.Orbits.exists_isEnd_of_ray`: the end.
* `FloerAnalysis.Orbits.exists_isEndAt_of_ray`: the end at a map off the set.
-/

open Set Metric Filter
open scoped Topology

noncomputable section

namespace FloerAnalysis.Orbits

/-- **A path without return is open.**  A continuous injective path in a space with a chart to
the line maps a neighbourhood of an inner time onto a neighbourhood. -/
theorem image_mem_nhds_of_injOn {S : Type*} [TopologicalSpace S] {γ : ℝ → S} {g : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 g) (hc : ContinuousOn γ s) (hi : InjOn γ s)
    (hchart : ∃ Φ : OpenPartialHomeomorph S ℝ, γ g ∈ Φ.source) : γ '' s ∈ 𝓝 (γ g) := by
  obtain ⟨Φ, hΦ⟩ := hchart
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem hs ((hc.continuousAt hs).preimage_mem_nhds (Φ.open_source.mem_nhds hΦ)))
  rw [Real.closedBall_eq_Icc] at hsub
  have hf : ContinuousOn (Φ ∘ γ) (Icc (g - δ) (g + δ)) :=
    Φ.continuousOn.comp (hc.mono fun t ht => (hsub ht).1) fun t ht => (hsub ht).2
  have hfi : InjOn (Φ ∘ γ) (Icc (g - δ) (g + δ)) :=
    Φ.injOn.comp (hi.mono fun t ht => (hsub ht).1) fun t ht => (hsub ht).2
  have himg : (Φ ∘ γ) '' Icc (g - δ) (g + δ) ∈ 𝓝 (Φ (γ g)) := by
    rcases hf.strictMonoOn_of_injOn_Icc' (by linarith) hfi with h | h
    · exact mem_of_superset (Ioo_mem_nhds (h (by constructor <;> linarith)
        (by constructor <;> linarith) (by linarith)) (h (by constructor <;> linarith)
        (by constructor <;> linarith) (by linarith)))
        ((intermediate_value_Ioo (by linarith) hf).trans (image_mono Ioo_subset_Icc_self))
    · exact mem_of_superset (Ioo_mem_nhds (h (by constructor <;> linarith)
        (by constructor <;> linarith) (by linarith)) (h (by constructor <;> linarith)
        (by constructor <;> linarith) (by linarith)))
        ((intermediate_value_Ioo' (by linarith) hf).trans (image_mono Ioo_subset_Icc_self))
  filter_upwards [(Φ.continuousAt hΦ).preimage_mem_nhds himg, Φ.open_source.mem_nhds hΦ]
  rintro q ⟨t, ht, he⟩ hq
  exact ⟨t, (hsub ht).1, Φ.injOn (hsub ht).2 hq he⟩

variable {X : Type*} [TopologicalSpace X] {M : Set C(closedBall (0 : ℂ) 1, X)}

/-- **An end from a glued ray.** -/
theorem exists_isEnd_of_ray
    (hchart : ∀ p : Space M, ∃ Φ : OpenPartialHomeomorph (Space M) ℝ, p ∈ Φ.source)
    {N : ℝ → Set (Space M)} (hopen : ∀ ε, IsOpen (N ε))
    (hmono : ∀ {ε ε'}, 0 < ε → ε ≤ ε' → N ε ⊆ N ε')
    (hlimit : ∀ p, ∃ ε > 0, ∀ᶠ q in 𝓝 p, q ∉ N ε) {γ : ℝ → Space M} {R : ℝ}
    (hc : ContinuousOn γ (Ici R)) (hi : InjOn γ (Ici R))
    (hmem : ∀ ε > 0, ∀ᶠ g in atTop, γ g ∈ N ε) (hsurj : ∃ ε > 0, N ε ⊆ γ '' Ioi R) :
    ∃ L, IsEnd N L := by
  classical
  obtain ⟨ε₁, hε₁, hsub⟩ := hsurj
  set L := Function.invFunOn γ (Ici R) with hL
  have hleft : ∀ g ∈ Ici R, L (γ g) = g := fun g hg => hi.leftInvOn_invFunOn hg
  have hbound : ∀ T, ∃ ε > 0, ε ≤ ε₁ ∧ Disjoint (N ε) (γ '' Icc R T) := by
    intro T
    refine (isCompact_Icc.image_of_continuousOn (hc.mono Icc_subset_Ici_self)).induction_on
      (p := fun A => ∃ ε > 0, ε ≤ ε₁ ∧ Disjoint (N ε) A)
      ⟨ε₁, hε₁, le_rfl, disjoint_empty _⟩ (fun A A' hA ⟨ε, h₁, h₂, h₃⟩ => ⟨ε, h₁, h₂,
        h₃.mono_right hA⟩) ?_ fun p _ => ?_
    · rintro A A' ⟨ε, h₁, h₂, h₃⟩ ⟨ε', h₁', -, h₃'⟩
      exact ⟨min ε ε', lt_min h₁ h₁', (min_le_left _ _).trans h₂, disjoint_union_right.2
        ⟨h₃.mono_left (hmono (lt_min h₁ h₁') (min_le_left _ _)),
          h₃'.mono_left (hmono (lt_min h₁ h₁') (min_le_right _ _))⟩⟩
    · obtain ⟨ε, hε, h⟩ := hlimit p
      exact ⟨_, mem_nhdsWithin_of_mem_nhds h, min ε ε₁, lt_min hε hε₁, min_le_right _ _,
        disjoint_left.2 fun q hq hq' => hq' (hmono (lt_min hε hε₁) (min_le_left _ _) hq)⟩
  refine ⟨L, hopen, fun h h' => hmono h h', ⟨ε₁, hε₁, ?_⟩, fun T => ?_, fun ε hε => ?_,
    ⟨ε₁, hε₁, ?_⟩, hlimit⟩
  · rintro p hp
    obtain ⟨g, hg, rfl⟩ := hsub hp
    refine ContinuousAt.continuousWithinAt fun W hW => ?_
    rw [hleft g (mem_Ici_of_Ioi hg)] at hW
    refine mem_map.2 (mem_of_superset (image_mem_nhds_of_injOn (inter_mem hW (Ici_mem_nhds hg))
      (hc.mono inter_subset_right) (hi.mono inter_subset_right) (hchart _)) ?_)
    rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩
    rw [mem_preimage, hleft t ht']
    exact ht
  · obtain ⟨ε, hε, hle, hd⟩ := hbound T
    refine ⟨ε, hε, fun p hp => ?_⟩
    obtain ⟨g, hg, rfl⟩ := hsub (hmono hε hle hp)
    rw [hleft g (mem_Ici_of_Ioi hg)]
    exact not_le.1 fun h => disjoint_left.1 hd hp ⟨g, ⟨le_of_lt hg, h⟩, rfl⟩
  · obtain ⟨T, hT⟩ := eventually_atTop.1 ((hmem ε hε).and (eventually_ge_atTop R))
    exact ⟨T, fun g hg => ⟨γ g, (hT g hg.le).1, hleft g (hT g hg.le).2⟩⟩
  · intro p hp q hq he
    obtain ⟨g, hg, rfl⟩ := hsub hp
    obtain ⟨g', hg', rfl⟩ := hsub hq
    rw [hleft g (mem_Ici_of_Ioi hg), hleft g' (mem_Ici_of_Ioi hg')] at he
    rw [he]

/-- **An end at a map off the set from a glued ray.** -/
theorem exists_isEndAt_of_ray {X : Type*} [MetricSpace X] {M : Set C(closedBall (0 : ℂ) 1, X)}
    (hinv : ∀ τ, ∀ u ∈ M, translate τ u ∈ M) (hM : ∀ u ∈ M, ∃ z z', u z ≠ u z')
    (hchart : ∀ p : Space M, ∃ Φ : OpenPartialHomeomorph (Space M) ℝ, p ∈ Φ.source)
    {v : C(closedBall (0 : ℂ) 1, X)} (hv : ∃ z z', v z ≠ v z') (hvM : v ∉ M)
    {γ : ℝ → Space M} {R : ℝ} (hc : ContinuousOn γ (Ici R)) (hi : InjOn γ (Ici R))
    (hmem : ∀ U ∈ 𝓝 v, ∀ᶠ g in atTop, γ g ∈ mk M '' (Subtype.val ⁻¹' U))
    (hsurj : ∃ U ∈ 𝓝 v, mk M '' (Subtype.val ⁻¹' U) ⊆ γ '' Ioi R) :
    ∃ N L, IsEndAt (M := M) v N L := by
  let N : ℝ → Set (Space M) := fun ε => mk M '' (Subtype.val ⁻¹' ball v ε)
  have hnear : ∀ U ∈ 𝓝 v, ∃ ε > 0, N ε ⊆ mk M '' (Subtype.val ⁻¹' U) := fun U hU =>
    (Metric.mem_nhds_iff.1 hU).imp fun ε h => ⟨h.1, image_mono (preimage_mono h.2)⟩
  have hopen : ∀ ε, IsOpen (N ε) := fun ε =>
    (isOpenQuotientMap_mk hinv).isOpenMap _ (isOpen_ball.preimage continuous_subtype_val)
  have hlimit : ∀ p, ∃ ε > 0, ∀ᶠ q in 𝓝 p, q ∉ N ε := by
    intro p
    obtain ⟨w, rfl⟩ := Quotient.mk_surjective p
    obtain ⟨U, hU, U', hU', hd⟩ := exists_disjoint_nhds M hv (hM _ w.2) fun τ hτ => hvM <| by
      have := hinv (-τ) _ w.2
      rwa [← hτ, translate_translate, add_neg_cancel, translate_zero] at this
    obtain ⟨ε, hε, hsub⟩ := hnear U hU
    exact ⟨ε, hε, mem_of_superset ((isOpenQuotientMap_mk hinv).isOpenMap.image_mem_nhds
      (continuous_subtype_val.continuousAt.preimage_mem_nhds hU')) fun q hq h =>
        disjoint_left.1 hd (hsub h) hq⟩
  obtain ⟨U, hU, hUsub⟩ := hsurj
  obtain ⟨ε, hε, hsub⟩ := hnear U hU
  obtain ⟨L, hL⟩ := exists_isEnd_of_ray hchart hopen
    (fun _ h' => image_mono (preimage_mono (ball_subset_ball h'))) hlimit hc hi
    (fun ε hε => hmem _ (ball_mem_nhds v hε)) ⟨ε, hε, hsub.trans hUsub⟩
  exact ⟨N, L, { hL with
    near := hnear
    catches := fun ε hε => ⟨_, ball_mem_nhds v hε, subset_rfl⟩ }⟩

end FloerAnalysis.Orbits
