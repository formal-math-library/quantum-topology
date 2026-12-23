/-
Arcs in disjoint discs of a surface are straightened by one motion.
-/
import Canon.Lemmas.DefectTQFT.FRS.Triangulation.SquareMove
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.ImplantFamily
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Straightening arcs in discs

Finitely many discs of a surface, apart from each other, are given with coordinates in the closed
unit square, and in each an arc which meets each horizontal line at most once.  One motion of the
surface, supported in the discs, carries all these arcs to vertical lines.

## Main results

* `DefectTQFT.FRS.nonempty_homeomorph_disc`: the inner points of the discs form planes.
* `DefectTQFT.FRS.exists_discMove`: the motion.
-/

open Set Function Topology

namespace DefectTQFT.FRS

variable {ι X : Type*} [Finite ι] [TopologicalSpace X] [T2Space X] {Ψ : ι → ℝ × ℝ → X}
  {γ : ι → ℝ → ℝ × ℝ} {K : ι → Set ℝ} {p : ι → ℝ × ℝ} {s₀ : ι → ℝ}

omit [Finite ι] in
/-- The inner points of a disc form a plane. -/
theorem nonempty_homeomorph_disc {Ψ : ℝ × ℝ → X} (hΨ : ContinuousOn Ψ (Icc 0 1 ×ˢ Icc 0 1))
    (hi : InjOn Ψ (Icc 0 1 ×ˢ Icc 0 1)) :
    Nonempty (Ψ '' (Ioo 0 1 ×ˢ Ioo 0 1) ≃ₜ ℝ × ℝ) := by
  have hIO : Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ⊆ Icc 0 1 ×ˢ Icc 0 1 :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have : CompactSpace ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  have he := (hΨ.domRestrict.isClosedEmbedding (injOn_iff_injective.1 hi)).isEmbedding.comp
    (IsEmbedding.inclusion hIO)
  have hb : Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 =
      (OpenPartialHomeomorph.univBall ((1 / 2, 1 / 2) : ℝ × ℝ) (1 / 2)).target := by
    rw [OpenPartialHomeomorph.univBall_target _ (by norm_num), ← ball_prod_same, Real.ball_eq_Ioo]
    norm_num
  have hr : range ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).domRestrict Ψ ∘ inclusion hIO) =
      Ψ '' (Ioo 0 1 ×ˢ Ioo 0 1) := by
    ext x
    simp [inclusion]
  exact ⟨((Homeomorph.setCongr hr.symm).trans he.toHomeomorph.symm).trans
    ((Homeomorph.setCongr hb).trans
      ((OpenPartialHomeomorph.univBall _ _).toHomeomorphSourceTarget.symm.trans
        ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source _ _)).trans
          (Homeomorph.Set.univ _))))⟩

/-- **Arcs in discs are straightened.**  In the disc with the coordinates `Ψ i` the motion `M`
carries the arc `γ i` to the vertical line through the inner point `p i`, the given point
`γ i (s₀ i)` to `p i`, and keeps the order of the heights; outside the discs it rests. -/
theorem exists_discMove (hΨ : ∀ i, ContinuousOn (Ψ i) (Icc 0 1 ×ˢ Icc 0 1))
    (hΨi : ∀ i, InjOn (Ψ i) (Icc 0 1 ×ˢ Icc 0 1))
    (hΨd : ∀ i j, i ≠ j → Disjoint (Ψ i '' (Icc 0 1 ×ˢ Icc 0 1)) (Ψ j '' (Icc 0 1 ×ˢ Icc 0 1)))
    (hΨo : ∀ i, IsOpen (Ψ i '' (Ioo 0 1 ×ˢ Ioo 0 1))) (hK : ∀ i, IsCompact (K i))
    (hγ : ∀ i, ContinuousOn (γ i) (K i)) (hm : ∀ i, MapsTo (γ i) (K i) (Ioo 0 1 ×ˢ Ioo 0 1))
    (hinj : ∀ i, InjOn (fun s => (γ i s).2) (K i)) (hs₀ : ∀ i, s₀ i ∈ K i)
    (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    ∃ M : ℝ → X → X, Continuous (uncurry M) ∧ (∀ k, Bijective (M k)) ∧ (∀ x, M 0 x = x) ∧
      (∀ i k, MapsTo (M k) (Ψ i '' (Ioo 0 1 ×ˢ Ioo 0 1)) (Ψ i '' (Ioo 0 1 ×ˢ Ioo 0 1))) ∧
      (∀ k x, (∀ i, x ∉ Ψ i '' (Ioo 0 1 ×ˢ Ioo 0 1)) → M k x = x) ∧
      ∀ i, ∃ κ : ℝ → ℝ, StrictMonoOn κ (Icc 0 1) ∧ ContinuousOn κ (Icc 0 1) ∧
        κ (γ i (s₀ i)).2 = (p i).2 ∧
        ∀ s ∈ K i, M 1 (Ψ i (γ i s)) = Ψ i ((p i).1, κ (γ i s).2) := by
  have hIO : Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ⊆ Icc 0 1 ×ˢ Icc 0 1 :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  choose g hgc hgb hg0 hgO κ hκm hκc hκ hκγ using fun i =>
    exists_squareMove (hK i) (hγ i) (hm i) (hinj i) (hs₀ i) (hp i)
  obtain ⟨M, hMc, hMi, hMg, hMO⟩ := FurtherTheorems.GraphHQFT.Thickening.exists_implant
    (fun _ => isCompact_Icc.prod isCompact_Icc) hΨ hΨi hΨd (fun _ => hIO) hΨo hgc
    (fun i k => (hgb i k).injOn) (fun i k => (hgb i k).mapsTo) hgO
  have hmaps : ∀ i k, MapsTo (M k) (Ψ i '' (Ioo 0 1 ×ˢ Ioo 0 1)) (Ψ i '' (Ioo 0 1 ×ˢ Ioo 0 1)) := by
    rintro i k _ ⟨z, hz, rfl⟩
    rw [hMg i k z (hIO hz)]
    refine mem_image_of_mem _ ?_
    by_contra h
    have h1 := hgO i k _ ((hgb i k).mapsTo (hIO hz)) h
    rw [(hgb i k).injOn ((hgb i k).mapsTo (hIO hz)) (hIO hz) h1] at h
    exact h hz
  refine ⟨M, hMc, fun k => ⟨hMi k, fun x => ?_⟩, fun x => ?_, hmaps, fun k x hx => ?_,
    fun i => ⟨κ i, hκm i, hκc i, hκ i, fun s hs => ?_⟩⟩
  · by_cases hx : ∃ i, x ∈ Ψ i '' (Icc 0 1 ×ˢ Icc 0 1)
    · obtain ⟨i, z, hz, rfl⟩ := hx
      obtain ⟨w, hw, rfl⟩ := (hgb i k).surjOn hz
      exact ⟨Ψ i w, hMg i k w hw⟩
    · exact ⟨x, hMO k x fun i hi => hx ⟨i, hi⟩⟩
  · by_cases hx : ∃ i, x ∈ Ψ i '' (Icc 0 1 ×ˢ Icc 0 1)
    · obtain ⟨i, z, hz, rfl⟩ := hx
      rw [hMg i 0 z hz, hg0]
    · exact hMO 0 x fun i hi => hx ⟨i, hi⟩
  · by_cases hx' : ∃ i, x ∈ Ψ i '' (Icc 0 1 ×ˢ Icc 0 1)
    · obtain ⟨i, z, hz, rfl⟩ := hx'
      rw [hMg i k z hz, hgO i k z hz fun h => hx i (mem_image_of_mem _ h)]
    · exact hMO k x fun i hi => hx' ⟨i, hi⟩
  · rw [hMg i 1 _ (hIO (hm i hs)), hκγ i s hs]

end DefectTQFT.FRS
