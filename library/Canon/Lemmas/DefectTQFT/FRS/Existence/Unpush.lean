/-
The inverse of the push of a collar on the points of depth at least one.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.Coordinates

/-!
# Pulling back through the push

The push of a collar maps a surface onto the points of depth at least `1`.  A map with values
there, pulled back through the push, is smooth where the map is, also where it reaches the depth
`1`.

## Main definitions

* `DefectTQFT.FRS.BoundaryCollar.unpush c`: the inverse of the push.

## Main results

* `DefectTQFT.FRS.BoundaryCollar.contMDiffWithinAt_unpush`: smoothness of what is pulled back.
-/

open Set Filter Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace DefectTQFT.FRS.BoundaryCollar

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  (c : BoundaryCollar X)

open Classical in
/-- The point which the push moves to `x`, for the points of depth at least `1`. -/
def unpush (x : X) : X := if h : ∃ y, c.push y = x then h.choose else x

@[simp] theorem unpush_push (y : X) : c.unpush (c.push y) = y := by
  have h : ∃ z, c.push z = c.push y := ⟨y, rfl⟩
  rw [unpush, dif_pos h]
  exact c.injective_push h.choose_spec

theorem push_unpush {x : X} (h : 1 ≤ c.depth x) : c.push (c.unpush x) = x := by
  obtain ⟨y, rfl⟩ : x ∈ range c.push := c.range_push.ge h
  rw [c.unpush_push]

variable [T2Space X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {g : M → X} {s : Set M} {z : M}

/-- **A map to the points of depth at least `1` pulled back through the push is smooth.** -/
theorem contMDiffWithinAt_unpush (hg : ContMDiffWithinAt I (𝓡∂ 2) ∞ g s z)
    (hs : ∀ w ∈ s, 1 ≤ c.depth (g w)) (hz : z ∈ s) :
    ContMDiffWithinAt I (𝓡∂ 2) ∞ (c.unpush ∘ g) s z := by
  by_cases hc : g z ∈ range c.map
  · obtain ⟨p, hp⟩ := hc
    have hl := c.isLocalDiffeomorph p
    set loc := hl.localInverse
    set T : X → ℝ := fun y => shift.symm (halfLineCoord (loc y).1) with hT
    have hsrc : loc.source ∈ 𝓝 (g z) := hp ▸ loc.open_source.mem_nhds hl.localInverse_mem_source
    have key : ∀ w ∈ s, g w ∈ loc.source →
        0 ≤ T (g w) ∧ c.unpush (g w) = c.map (halfLineMk (T (g w)), (loc (g w)).2) := by
      intro w hw hwl
      have hmap : c.map (loc (g w)) = g w := hl.localInverse_right_inv hwl
      have hpush : c.push (c.unpush (g w)) = g w := c.push_unpush (hs w hw)
      have hmem : c.unpush (g w) ∈ range c.map := by
        by_contra h
        refine h ⟨loc (g w), ?_⟩
        rw [hmap]
        exact hpush.symm.trans (c.push_eq_self fun q _ e => h ⟨q, e⟩)
      obtain ⟨q, hq⟩ := hmem
      have hq' : c.map q = c.point (halfLineCoord q.1) q.2 :=
        congrArg c.map (Prod.ext (halfLineMk_coord q.1).symm rfl)
      rw [← hq, hq', c.push_point (halfLineCoord_nonneg _), point, ← hmap] at hpush
      obtain ⟨e1, e2⟩ := Prod.mk.inj (c.injective hpush)
      have hTq : T (g w) = halfLineCoord q.1 := by
        rw [hT]
        show shift.symm (halfLineCoord (loc (g w)).1) = _
        rw [show (loc (g w)).1 = halfLineMk (shift (halfLineCoord q.1)) from e1.symm,
          halfLineCoord_mk_of_nonneg
          (zero_le_one.trans (one_le_shift (halfLineCoord_nonneg _))), shift.symm_apply_apply]
      refine ⟨hTq ▸ halfLineCoord_nonneg _, ?_⟩
      rw [← hq, hTq, show (loc (g w)).2 = q.2 from e2.symm, halfLineMk_coord]
    have hev : ∀ᶠ w in 𝓝[s] z, w ∈ s ∧ g w ∈ loc.source :=
      eventually_mem_nhdsWithin.and (hg.continuousWithinAt.eventually hsrc)
    have hlocg : ContMDiffWithinAt I ((𝓡∂ 1).prod (𝓡 1)) ∞ (loc ∘ g) s z :=
      (hp ▸ hl.localInverse_contMDiffAt).comp_contMDiffWithinAt z hg
    have hTg : ContMDiffWithinAt I 𝓘(ℝ, ℝ) ∞ (fun w => T (g w)) s z :=
      (shift.symm.contMDiff.comp (contMDiff_halfLineCoord.comp contMDiff_fst)).contMDiffAt
        |>.comp_contMDiffWithinAt z hlocg
    have hmk : ContMDiffWithinAt I (𝓡∂ 1) ∞ (fun w => halfLineMk (T (g w))) s z := by
      rw [contMDiffWithinAt_iff_halfLineCoord_comp]
      refine hTg.congr_of_eventuallyEq (hev.mono fun w hw =>
        halfLineCoord_mk_of_nonneg (key w hw.1 hw.2).1) ?_
      exact halfLineCoord_mk_of_nonneg (key z hz (mem_of_mem_nhds hsrc)).1
    refine ((c.isLocalDiffeomorph.contMDiff _).comp_contMDiffWithinAt z
      (hmk.prodMk (contMDiffAt_snd.comp_contMDiffWithinAt z hlocg))).congr_of_eventuallyEq
        (hev.mono fun w hw => (key w hw.1 hw.2).2) (key z hz (mem_of_mem_nhds hsrc)).2
  · have hcl : IsClosed (c.map '' {q | halfLineCoord q.1 ≤ 4}) :=
      isClosed_image_halfLineCoord_le c.isLocalDiffeomorph.contMDiff.continuous 4
    have hz' : g z ∉ c.map '' {q | halfLineCoord q.1 ≤ 4} := fun ⟨q, _, h⟩ => hc ⟨q, h⟩
    have key : ∀ y ∉ c.map '' {q | halfLineCoord q.1 ≤ 4}, c.unpush y = y := fun y hy => by
      conv_lhs => rw [← c.push_eq_self fun q hq e => hy ⟨q, hq, e⟩]
      exact c.unpush_push y
    exact hg.congr_of_eventuallyEq ((hg.continuousWithinAt.eventually
      (hcl.isOpen_compl.mem_nhds hz')).mono fun w hw => key _ hw) (key _ hz')

/-- The push undoes it to first order: what is pulled back has injective derivative where the map
has one. -/
theorem injective_mfderivWithin_unpush [IsManifold I ∞ M] (hg : ContMDiffWithinAt I (𝓡∂ 2) ∞ g s z)
    (hs : ∀ w ∈ s, 1 ≤ c.depth (g w)) (hz : z ∈ s) (hu : UniqueMDiffWithinAt I s z)
    (hinj : Function.Injective (mfderivWithin I (𝓡∂ 2) g s z)) :
    Function.Injective (mfderivWithin I (𝓡∂ 2) (c.unpush ∘ g) s z) := by
  have h := (c.contMDiff_push.mdifferentiableAt (x := c.unpush (g z)) (by simp)).hasMFDerivAt
    |>.comp_hasMFDerivWithinAt z
      ((c.contMDiffWithinAt_unpush hg hs hz).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have h' := h.congr_of_eventuallyEq
    (eventually_mem_nhdsWithin.mono fun w hw => (c.push_unpush (hs w hw)).symm)
    (c.push_unpush (hs z hz)).symm
  rw [h'.mfderivWithin hu] at hinj
  exact Function.Injective.of_comp hinj

end DefectTQFT.FRS.BoundaryCollar

end
