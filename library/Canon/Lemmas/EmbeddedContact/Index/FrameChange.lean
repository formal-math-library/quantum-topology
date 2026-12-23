/-
The relative Chern number in another frame.
-/
import Canon.Lemmas.EmbeddedContact.End
import Canon.Lemmas.EmbeddedContact.Index.EndTurns
import Canon.Lemmas.EmbeddedContact.Index.LocalFrame
import Canon.Lemmas.EmbeddedContact.Index.Turns

/-!
# Relative Chern numbers in two frames

## Main results

* `EmbeddedContact.HasRelativeChernNumber.eq_add_sum`, `eq_add`: the relative Chern numbers of a
  surface in two frames differ by the turns of one of them in the other along the orbits at the
  ends.
-/

open Filter Manifold3 Set Topology
open scoped ContDiff Manifold
open BorderedFloer.Strips.Adjunction

noncomputable section

namespace EmbeddedContact

/-- A sum over the values of a function, with multiplicities. -/
theorem sum_sum_single_mul {ι β : Type*} {s : Finset ι} {C : ι → β} {k : ι → ℕ} {d : β → ℤ}
    {S : Finset β} (h : ∀ z ∈ s, C z ∈ S) :
    ∑ x ∈ S, ((∑ z ∈ s, Finsupp.single (C z) (k z)) x : ℤ) * d x = ∑ z ∈ s, k z * d (C z) := by
  classical
  simp only [Finsupp.finsetSum_apply, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Finset.sum_eq_single_of_mem (C z) (h z hz) fun x _ hx => by
    rw [Finsupp.single_eq_of_ne hx, Nat.cast_zero, zero_mul], Finsupp.single_eq_same]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ ψ' : (x : M) → TangentSpace (𝓡 3) x}
  {u : Parametrisation M}

/-- The turns of a section of the contact planes round a puncture, in another frame. -/
theorem Parametrisation.IsEnd.hasOrder_frameCoord [T2Space M] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) {p : u.Domain} {σ : ℤˣ} {C : Set M} {m : ℕ}
    (h : u.IsEnd α p σ C m) (hψ : IsFrameOn α ψ C) (hψ' : IsFrameOn α ψ' C)
    (hψc : ∀ y ∈ C, ContinuousAt (fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M)) y)
    (hψc' : ∀ y ∈ C, ContinuousAt (fun x => (⟨x, ψ' x⟩ : TangentBundle (𝓡 3) M)) y) {d : ℤ}
    (hd : HasTurns α J ψ ψ' C d) {s s' : u.Domain → EuclideanSpace ℝ (Fin 3)}
    (hs : ∀ᶠ z in 𝓝[≠] p, (ContinuousAt
      (fun z => (⟨(u.map z).2, s z⟩ : TangentBundle (𝓡 3) M)) z ∧
        α (u.map z).2 (fun _ => s z) = 0 ∧ s z ≠ 0) ∧ s z = ψ (u.map z).2)
    (hs' : ∀ᶠ z in 𝓝[≠] p, (ContinuousAt
      (fun z => (⟨(u.map z).2, s' z⟩ : TangentBundle (𝓡 3) M)) z ∧
        α (u.map z).2 (fun _ => s' z) = 0 ∧ s' z ≠ 0) ∧ s' z = ψ' (u.map z).2) :
    HasOrder (fun ζ => frameCoord α J ψ' (u.map ((chartAt ℂ p).symm ζ)).2
      (s ((chartAt ℂ p).symm ζ))) (chartAt ℂ p p) (σ * (m * d)) := by
  obtain ⟨γ, T, φ, hγ, hγC, hφ, hφq, hφd⟩ := hd
  set f : u.Domain → M := fun z => (u.map z).2
  have hq (y) (hy : y ∈ C) : ContinuousAt (fun y => frameCoord α J ψ y (ψ' y)) y :=
    (continuousWithinAt_univ _ _).1 (continuousWithinAt_frameCoord (f := id) hα hJ
      (hψc y hy).continuousWithinAt (hψc' y hy).continuousWithinAt (hψ y hy))
  have hK : ∀ᶠ z in 𝓝[≠] p, ContinuousAt (sectionRatio α J f s s') z ∧
      sectionRatio α J f s s' z = frameCoord α J ψ (f z) (ψ' (f z)) := by
    filter_upwards [hs, hs'] with z h1 h2
    refine ⟨continuousAt_sectionRatio hα hJ h1.1.1 h2.1.1 h1.1.2.1 h1.1.2.2, ?_⟩
    refine Eq.trans ?_ (frameCoord_eq ψ (f z) (ψ' (f z))).symm
    simp only [sectionRatio]
    rw [h1.2, h2.2]
  obtain ⟨k, hk⟩ := exists_hasOrder_sectionRatio hα hJ (hs.mono fun _ h => h.1)
    (hs'.mono fun _ h => h.1)
  have h1 := h.order_eq hα hq hγ hγC ⟨fun t => frameCoord_ne_zero hα hJ
    (hψ _ (hγC ▸ mem_range_self t)) (hψ' _ (hγC ▸ mem_range_self t)).1
    (hψ' _ (hγC ▸ mem_range_self t)).2, φ, hφ, hφq, hφd⟩ hK hk
  have h2 := hasOrder_sectionRatio hα hJ (hs.mono fun _ h => h.1.2) (hs'.mono fun _ h => h.1)
    (hs.mono fun _ h => h.1) (hasOrder_sectionRatio_self hα hJ (hs.mono fun _ h => h.1.2)) hk
  rw [h1, zero_sub, neg_neg] at h2
  refine h2.congr ((tendsto_chartAt_symm p).eventually
    (p := fun z => frameCoord α J ψ' (f z) (s z) = sectionRatio α J f s' s z) ?_)
  filter_upwards [hs'] with z hz
  rw [frameCoord_eq]
  simp only [sectionRatio]
  rw [hz.2]

/-- The relative Chern numbers of a surface in two frames, by the turns at the punctures. -/
theorem HasRelativeChernNumber.eq_add_sum [T2Space M] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) {c c' : ℤ} (h : HasRelativeChernNumber α ψ u c)
    (h' : HasRelativeChernNumber α ψ' u c') {σ : u.Domain → ℤˣ} {C : u.Domain → Set M}
    {k : u.Domain → ℕ} (he : ∀ p ∈ u.punctures, u.IsEnd α p (σ p) (C p) (k p)) {d : u.Domain → ℤ}
    (hd : ∀ p ∈ u.punctures, HasTurns α J ψ ψ' (C p) (d p)) :
    c' = c + ∑ p ∈ u.punctures, (σ p : ℤ) * (k p * d p) := by
  classical
  obtain ⟨⟨hm, hC, hT, hsm, hends⟩, s, K, hK, hKi, hs, hker, hψ, Z, hZ, hsign, rfl⟩ := h
  obtain ⟨⟨-, -, -, -, hends'⟩, s', K', hK', hKi', hs', hker', hψ', Z', hZ', -⟩ := id h'
  set f : u.Domain → M := fun z => (u.map z).2 with hf
  have hI : IsOpen u.interior := u.punctures.finite_toSet.isClosed.isOpen_compl
  have hsc (z) (hz : z ∈ u.interior) : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
      (fun z => (⟨f z, s z⟩ : TangentBundle (𝓡 3) M)) z := hs.contMDiffAt (hI.mem_nhds hz)
  have hs0 (z) (hz : z ∈ u.interior \ Z) : s z ≠ 0 := fun h => hz.2 (hZ ▸ ⟨hz.1, h⟩)
  have hZi : ↑Z ⊆ u.interior := hZ ▸ fun z hz => hz.1
  have hZp (z) (hz : z ∈ Z) : z ∉ u.punctures := hZi hz
  have hp (p) (hp : p ∈ u.punctures) : HasOrder (fun ζ => frameCoord α J ψ'
      (f ((chartAt ℂ p).symm ζ)) (s ((chartAt ℂ p).symm ζ))) (chartAt ℂ p p)
        (σ p * (k p * d p)) := by
    obtain ⟨_, C₁, _, h1, hψC, hψc⟩ := hends p hp
    obtain ⟨-, rfl, -⟩ := (he p hp).unique h1
    obtain ⟨_, C₂, _, h2, hψC', hψc'⟩ := hends' p hp
    obtain ⟨-, h3, -⟩ := (he p hp).unique h2
    rw [← h3] at hψC' hψc'
    have hcof (A : Finset u.Domain) : ∀ᶠ z in 𝓝[≠] p, z ∉ A :=
      nhdsNE_le_cofinite p A.finite_toSet.compl_mem_cofinite
    have hout {K : Set u.Domain} (hK : IsCompact K) (hKi : K ⊆ u.interior) :
        ∀ᶠ z in 𝓝[≠] p, z ∉ K :=
      nhdsWithin_le_nhds (hK.isClosed.isOpen_compl.mem_nhds fun h => hKi h hp)
    refine (he p hp).hasOrder_frameCoord hα hJ hψC hψC' hψc hψc' (hd p hp) ?_ (s' := s') ?_
    · filter_upwards [hcof u.punctures, hcof Z, hout hK hKi] with z h1 h2 h3
      exact ⟨⟨(hsc z h1).continuousAt, hker z h1, hs0 z ⟨h1, h2⟩⟩, hψ z ⟨h1, h3⟩⟩
    · filter_upwards [hcof u.punctures, hcof Z', hout hK' hKi'] with z h1 h2 h3
      exact ⟨⟨(hs'.contMDiffAt (hI.mem_nhds h1)).continuousAt, hker' z h1,
        fun h => h2 (Finset.mem_coe.1 (hZ' ▸ ⟨h1, h⟩))⟩, hψ' z ⟨h1, h3⟩⟩
  have h := h'.eq_sum hα hJ (n := fun z => if z ∈ u.punctures then σ z * (k z * d z) else
    zeroSign α f s z) hZi (fun z hz => (hsc z hz.1).continuousAt.continuousWithinAt) hker hs0
      (fun z hz => by
        rw [if_neg (hZp z hz)]
        exact hasSectionOrder_zeroSign hα hJ ((hI.eventually_mem (hZi hz)).mono hsc)
          (hZ ▸ hz : z ∈ {z ∈ u.interior | s z = 0}).2 (hsign z hz))
      fun p hp' => by
        rw [if_pos hp']
        exact hp p hp'
  rwa [Finset.sum_congr rfl fun z hz => if_neg (hZp z hz), Finset.sum_congr (g := fun z =>
    (σ z * (k z * d z) : ℤ)) rfl fun z hz => if_pos hz] at h

/-- **Relative Chern numbers are unique.** -/
theorem HasRelativeChernNumber.unique [T2Space M] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) {c c' : ℤ} (h : HasRelativeChernNumber α ψ u c)
    (h' : HasRelativeChernNumber α ψ u c') : c = c' := by
  obtain ⟨⟨-, -, -, -, hends⟩, -⟩ := id h
  choose! σ C k hC using hends
  have h1 := h.eq_add_sum hα hJ h' (fun p hp => (hC p hp).1) (d := 0) fun p hp => by
    obtain ⟨⟨-, γ, T, -, hγ, hγC, -⟩, hψ, -⟩ := hC p hp
    exact hasTurns_zero hα hJ ⟨γ, T, hγ, hγC⟩ hψ fun _ _ => rfl
  simpa using h1.symm

/-- **Relative Chern numbers in another frame.** -/
theorem HasRelativeChernNumber.eq_add [T2Space M] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) {c c' : ℤ} (h : HasRelativeChernNumber α ψ u c)
    (h' : HasRelativeChernNumber α ψ' u c') {P N : Set M →₀ ℕ} (hu : u.HasEnds α P N)
    {d : Set M → ℤ} (hd : ∀ C ∈ P.support ∪ N.support, HasTurns α J ψ ψ' C (d C)) :
    c' = c + ∑ C ∈ P.support ∪ N.support, ((P C : ℤ) - N C) * d C := by
  classical
  obtain ⟨σ, C, k, he, rfl, rfl⟩ := hu
  have hmem (p) (hp : p ∈ u.punctures) :
      C p ∈ (∑ z ∈ u.punctures with σ z = 1, Finsupp.single (C z) (k z)).support ∪
        (∑ z ∈ u.punctures with σ z = -1, Finsupp.single (C z) (k z)).support := by
    have h1 (τ) (hτ : σ p = τ) :
        C p ∈ (∑ z ∈ u.punctures with σ z = τ, Finsupp.single (C z) (k z)).support := by
      rw [Finsupp.mem_support_iff, Finsupp.finsetSum_apply]
      intro h2
      have h3 := Finset.sum_eq_zero_iff.1 h2 p (Finset.mem_filter.2 ⟨hp, hτ⟩)
      rw [Finsupp.single_eq_same] at h3
      exact (he p hp).1.ne' h3
    exact Finset.mem_union.2 ((Int.units_eq_one_or (σ p)).imp (h1 1) (h1 (-1)))
  rw [h.eq_add_sum hα hJ h' he fun p hp => hd _ (hmem p hp)]
  congr 1
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [sum_sum_single_mul fun z hz => hmem z (Finset.mem_filter.1 hz).1,
    sum_sum_single_mul fun z hz => hmem z (Finset.mem_filter.1 hz).1, Finset.sum_filter,
    Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rcases Int.units_eq_one_or (σ z) with h1 | h1 <;> simp [h1]

end EmbeddedContact
