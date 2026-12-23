/-
Figures moved inside an embedded column of space.
-/
import Canon.DefectTQFT.Proofs.Collar.Straighten
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalSquash.Figure
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.SpaceMap
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.Implant
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# Figures moved inside an embedded column

A positive diffeomorphism of space which is the identity off a compact part of the domain of a
space map acts on the product of the sheet with the line and keeps the connecting manifold.
Following a connecting manifold by it gives one which reads the moved figures.

## Main results

* `DefectTQFT.FRS.IsSpaceMap.exists_moved`: the moved connecting manifold.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter Function DGGPR Manifold
open RibbonGraphB (spaceOrientation det3 preservesAt_space_of_det3_pos)
open scoped ContDiff Manifold Topology

noncomputable section

universe v

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- **A figure moved inside a column of space**: a connecting manifold followed by a positive
diffeomorphism supported in the image of a compact part of the domain of a space map is one, and
reads the moved figure.  The diffeomorphism depends only on the moving. -/
theorem IsSpaceMap.exists_moved {D : Double X} {Φ : ℝ × ℝ × ℝ → X.carrier × ℝ}
    {U₀ : Set (ℝ × ℝ × ℝ)} (hΦ : IsSpaceMap D Φ U₀)
    {H : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hH : ContDiff ℝ ∞ H) (hHb : Function.Bijective H)
    (hHd : ∀ p, 0 < det3 (fderiv ℝ H p (1, 0, 0)) (fderiv ℝ H p (0, 1, 0))
      (fderiv ℝ H p (0, 0, 1)))
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U₀) (hout : ∀ p ∉ K, H p = p) :
    ∃ g : X.carrier × ℝ → X.carrier × ℝ, Injective g ∧
      ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ g ∧
      (∀ p ∈ U₀, g (Φ p) = Φ (H p)) ∧ (∀ y ∉ Φ '' K, g y = y) ∧
      ∀ (W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface)
        (j : W.carrier → X.carrier × ℝ), D.IsConnectingManifold W j →
        ∃ j' : W.carrier → X.carrier × ℝ, D.IsConnectingManifold W j' ∧
          ∀ T : BordismFigure C W.carrier, readFigure j' T = pushRead g (readFigure j T) := by
  have hpos := fun p => preservesAt_space_of_det3_pos (hHd p)
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ H := fun p =>
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) (BoundarylessManifold.isInteriorPoint)
      (Eventually.of_forall fun _ => hH.contMDiff.contMDiffAt) (hpos p).bijective_mfderiv
  have hΦd : ∀ z ∈ U₀, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Φ z := fun z hz =>
    hΦ.contMDiffOn.contMDiffAt (hΦ.isOpen.mem_nhds hz)
  have hq : ∀ z ∈ U₀,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Φ z := fun z hz =>
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) (BoundarylessManifold.isInteriorPoint)
      (eventually_of_mem (hΦ.isOpen.mem_nhds hz) hΦd) (hΦ.positive z hz).bijective_mfderiv
  obtain ⟨g, hg, hgout⟩ := Manifold.exists_diffeomorph_implant_injOn hΦ.isOpen hq hΦ.injOn hK hKU
    (hloc.diffeomorphOfBijective hHb) hout
  have hregion : ∀ y : X.carrier × ℝ,
      (g y).2 ^ 2 ≤ D.height (g y).1 ↔ y.2 ^ 2 ≤ D.height y.1 := fun y => by
    by_cases hy : y ∈ Φ '' K
    · obtain ⟨p, hp, rfl⟩ := hy
      have hp' : H p ∈ K := by
        by_contra h
        exact h ((hHb.1 (hout _ h)).symm ▸ hp)
      rw [show g (Φ p) = Φ (H p) from hg p (hKU hp)]
      exact iff_of_true (hΦ.inside _ (hKU hp')).2.le (hΦ.inside _ (hKU hp)).2.le
    · rw [hgout y hy]
  have hgpos : ∀ y,
      (X.orientation.prod realLine).PreservesAt (X.orientation.prod realLine) g y := by
    intro y
    by_cases hy : y ∈ Φ '' U₀
    · obtain ⟨p, hp, rfl⟩ := hy
      have hp' : H p ∈ U₀ := by
        by_contra h
        have h' := hHb.1 (hout _ fun h' => h (hKU h'))
        exact h (h'.symm ▸ hp)
      refine (hΦ.positive p hp).of_comp_right ?_ (g.mdifferentiable (by simp) _)
        ((hΦd p hp).mdifferentiableAt (by simp))
      exact ((hΦ.positive _ hp').comp (hpos p) ((hΦd _ hp').mdifferentiableAt (by simp))
        (hH.contMDiff.mdifferentiableAt (by simp))).congr_of_eventuallyEq
        (eventually_of_mem (hΦ.isOpen.mem_nhds hp) fun q hq => (hg q hq).symm)
    · refine (Manifold.Orientation.preservesAt_id _ y).congr_of_eventuallyEq ?_
      have hc : IsClosed (Φ '' K) := (hK.image_of_continuousOn
        (hΦ.contMDiffOn.continuousOn.mono hKU)).isClosed
      exact eventually_of_mem (hc.isOpen_compl.mem_nhds fun h => hy (image_mono hKU h))
        fun z hz => (hgout z hz).symm
  refine ⟨g, g.injective, g.contMDiff, hg, hgout,
    fun W j hj => ⟨g ∘ j, ⟨g.contMDiff.comp hj.contMDiff, g.injective.comp hj.injective,
      fun z => (hgpos _).comp (hj.preserves z) (g.mdifferentiable (by simp) _)
        (hj.contMDiff.mdifferentiableAt (by simp)), ?_, fun s => ?_⟩, fun T => ?_⟩⟩
  · refine Set.ext fun y => ⟨?_, fun hy => ?_⟩
    · rintro ⟨z, rfl⟩
      exact (hregion _).2 (hj.range_eq ▸ mem_range_self z :
        j z ∈ {p : X.carrier × ℝ | p.2 ^ 2 ≤ D.height p.1})
    · obtain ⟨x, rfl⟩ := g.surjective y
      have hx : x ∈ range j := by
        rw [hj.range_eq]
        exact (hregion x).1 hy
      obtain ⟨z, rfl⟩ := hx
      exact mem_range_self z
  · rw [comp_apply, hj.outEnd]
    refine hgout _ ?_
    rintro ⟨p, hp, e⟩
    have h := (hΦ.inside p (hKU hp)).2
    rw [e] at h
    exact h.ne (show D.incl s ∈ {q : X.carrier × ℝ | q.2 ^ 2 = D.height q.1} from
      D.range_incl ▸ mem_range_self s)
  · have h := readFigure_map_eq_pushRead (X := X) (Y := X) (j := g ∘ j) (j' := j)
      (g.contMDiff.comp hj.contMDiff) hj.contMDiff (φ := id) (g := g) (fun _ => rfl) T
      fun z _ => ⟨mdifferentiableAt_id, g.mdifferentiable (by simp) _⟩
    rwa [figure_map_id] at h

end DefectTQFT.FRS

end
