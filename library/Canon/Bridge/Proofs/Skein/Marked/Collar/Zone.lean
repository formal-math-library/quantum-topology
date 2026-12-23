/-
An open set about a compact set over which a tangle stays immersed and injective.
-/
import Canon.Other.Proofs.Lemmas.Skein.TangleGeneralPosition.EndZone

/-!
# Zones about compact sets

If over a compact set a tangle has no loop, immersed shadow and no double point, then so it is over
the closure of an open neighbourhood.

## Main results

* `Skein.MarkedBridge.exists_shadowZone`
-/

noncomputable section

open Set Filter Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] [LocallyCompactSpace F]

/-- **A zone about a compact set.** -/
theorem exists_shadowZone (T : Tangle F) {K : Set F} (hK : IsCompact K)
    (hloop : ∀ i t, (T.loop i t).proj.1 ∉ K)
    (himm : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t).proj.1 ∈ K →
      shadowVelocity (fun u => (T.arc i u).proj.1) t ≠ 0)
    (hinj : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i s).proj.1 ∈ K →
      (T.arc i s).proj.1 = (T.arc j t).proj.1 → i = j ∧ s = t) :
    ∃ N : Set F, IsOpen N ∧ K ⊆ N ∧ (∀ i t, (T.loop i t).proj.1 ∉ closure N) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t).proj.1 ∈ closure N →
        shadowVelocity (fun u => (T.arc i u).proj.1) t ≠ 0) ∧
      ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i s).proj.1 ∈ closure N →
        (T.arc i s).proj.1 = (T.arc j t).proj.1 → i = j ∧ s = t := by
  classical
  set x : Fin T.numArcs → ℝ → F := fun i u => (T.arc i u).proj.1
  have hx : ∀ i, ContinuousOn (x i) (Icc 0 1) := fun i => (T.contMDiffOn_arcShadow i).continuousOn
  -- neighbourhoods of the times over the compact set
  have hU : ∀ p : Fin T.numArcs × ℝ, ∃ U : Set ℝ, IsOpen U ∧
      (p.2 ∈ Icc (0 : ℝ) 1 → x p.1 p.2 ∈ K → p.2 ∈ U) ∧ InjOn (x p.1) (U ∩ Icc 0 1) ∧
      ∀ u ∈ U ∩ Icc 0 1, shadowVelocity (x p.1) u ≠ 0 := fun p => by
    by_cases h : p.2 ∈ Icc (0 : ℝ) 1 ∧ x p.1 p.2 ∈ K
    · obtain ⟨U, hU, hi, hv⟩ := exists_injOn_of_shadowVelocity_ne_zero
        (T.contMDiffOn_arcShadow p.1) h.1 (himm _ _ h.1 h.2)
      exact ⟨interior U, isOpen_interior, fun _ _ => mem_interior_iff_mem_nhds.2 hU,
        hi.mono (inter_subset_inter_left _ interior_subset),
        fun u hu => hv u ⟨interior_subset hu.1, hu.2⟩⟩
    · exact ⟨∅, isOpen_empty, fun h1 h2 => (h ⟨h1, h2⟩).elim, by simp, by simp⟩
  choose U hUo hUmem hUinj hUimm using hU
  let G : Fin T.numArcs → Set ℝ := fun i => ⋃ t, U (i, t)
  let D : Fin T.numArcs → Fin T.numArcs → Set (ℝ × ℝ) := fun i j =>
    if i = j then ⋃ t, U (i, t) ×ˢ U (i, t) else ∅
  let B : Fin T.numArcs → Fin T.numArcs → Set (ℝ × ℝ) := fun i j =>
    ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ {p | x i p.1 = x j p.2}) \ D i j
  let R : Set F := (⋃ i, (fun u => (T.loop i u).proj.1) '' Icc 0 1) ∪
    (⋃ i, x i '' (Icc 0 1 \ G i)) ∪ ⋃ i, ⋃ j, (fun p : ℝ × ℝ => x i p.1) '' B i j
  have hBc : ∀ i j, IsCompact (B i j) := fun i j => by
    have hsub : IsClosed ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ {p | x i p.1 = x j p.2}) := by
      have h : ContinuousOn (fun p : ℝ × ℝ => (x i p.1, x j p.2))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
        ((hx i).comp continuous_fst.continuousOn fun p hp => hp.1).prodMk
          ((hx j).comp continuous_snd.continuousOn fun p hp => hp.2)
      exact h.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) isClosed_diagonal
    refine ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hsub inter_subset_left).diff ?_
    simp only [D]
    split_ifs
    exacts [isOpen_iUnion fun t => (hUo _).prod (hUo _), isOpen_empty]
  have hR : IsCompact R := by
    refine ((isCompact_iUnion fun i => isCompact_Icc.image ?_).union (isCompact_iUnion fun i =>
      (isCompact_Icc.diff (isOpen_iUnion fun t => hUo _)).image_of_continuousOn
        ((hx i).mono sdiff_subset))).union (isCompact_iUnion fun i => isCompact_iUnion fun j =>
      (hBc i j).image_of_continuousOn ((hx i).comp continuous_fst.continuousOn
        fun p hp => hp.1.1.1))
    exact continuous_fst.comp ((Bundle.contMDiff_proj (IB := thickeningModel) (n := ∞)
      (TangentSpace thickeningModel : F × ℝ → Type _)).continuous.comp
        (T.isTangleBand.loops.smooth i).continuous)
  have hKR : K ⊆ Rᶜ := by
    rintro z hz ((hzR | hzR) | hzR)
    · obtain ⟨i, u, -, rfl⟩ := mem_iUnion.1 hzR
      exact hloop i u hz
    · obtain ⟨i, u, ⟨hu, hu'⟩, rfl⟩ := mem_iUnion.1 hzR
      exact hu' (mem_iUnion.2 ⟨u, hUmem (i, u) hu hz⟩)
    · simp only [mem_iUnion] at hzR
      obtain ⟨i, j, ⟨s, t⟩, ⟨⟨⟨hs, ht⟩, he⟩, hD⟩, rfl⟩ := hzR
      obtain ⟨rfl, rfl⟩ := hinj i j s hs t ht hz he
      exact hD (by simp only [D, if_true]; exact mem_iUnion.2 ⟨s, hUmem _ hs hz, hUmem _ hs hz⟩)
  obtain ⟨N, hN, hKN, hNR, -⟩ := exists_open_between_and_isCompact_closure hK
    hR.isClosed.isOpen_compl hKR
  refine ⟨N, hN, hKN, fun i t h => hNR h (.inl (.inl (mem_iUnion.2 ⟨i, Int.fract t,
    ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩))), fun i t ht h => ?_,
    fun i j s hs t ht h e => ?_⟩
  · have hp := (T.isTangleBand.loops.periodic i).sub_int_mul_eq (x := t) ⌊t⌋
    rw [mul_one] at hp
    show (T.loop i (t - ⌊t⌋)).proj.1 = _
    rw [hp]
  · have htG : t ∈ G i := by_contra fun hn =>
      hNR h (.inl (.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ⟨ht, hn⟩⟩)))
    obtain ⟨s, hs⟩ := mem_iUnion.1 htG
    exact hUimm (i, s) t ⟨hs, ht⟩
  · have hD : (s, t) ∈ D i j := by_contra fun hn => hNR h <| .inr <|
      mem_iUnion₂.2 ⟨i, j, ⟨(s, t), ⟨⟨⟨hs, ht⟩, e⟩, hn⟩, rfl⟩⟩
    simp only [D] at hD
    split_ifs at hD with hij
    · subst hij
      obtain ⟨r, hr⟩ := mem_iUnion.1 hD
      exact ⟨rfl, hUinj (i, r) ⟨hr.1, hs⟩ ⟨hr.2, ht⟩ e⟩
    · exact hD.elim

end Skein.MarkedBridge
