/-
The map of a world sheet cut along a circle back to the world sheet.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutPieces
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandleData.SheetMaps

/-!
# From the cut sheet back to the sheet

Off the open caps a sheet cut along a circle maps to the sheet: the rest back to itself, the two
rims onto the circle that was cut.

## Main results

* `DefectTQFT.FRS.CircleCut.outer_cases`: what is left of the cut sheet off the open caps.
* `DefectTQFT.FRS.CircleCut.exists_retraction`: the map, continuous there and a local
  diffeomorphism on the rest.
-/

open CategoryTheory Set
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ × ℝ → X.carrier} {ε : ℝ}
  {i j i' j' : C} {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'}

theorem IsCircleCollar.equator_subset (hf : IsCircleCollar X f ε) :
    equator ⊆ equatorialAnnulus ε :=
  fun p hp => ⟨hp.1, by rw [hp.2, abs_zero]; exact hf.width.1⟩

theorem IsCircleCollar.contMDiffAt_of_mem (hf : IsCircleCollar X f ε) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ equatorialAnnulus ε) : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) ∞ f p := by
  obtain ⟨O, hO, hsub, hs⟩ := hf.contMDiffOn
  exact hs.contMDiffAt (hO.mem_nhds (hsub hp))

/-- The circle that is cut lies inside. -/
theorem IsCircleCollar.circle_subset_interior (hf : IsCircleCollar X f ε) :
    f '' equator ⊆ (𝓡∂ 2).interior X.carrier :=
  (image_mono hf.equator_subset).trans hf.interior

/-- The boundary insertions are off the circle. -/
theorem IsCircleCollar.bdry_notMem (hf : IsCircleCollar X f ε) (b : X.Bdry) :
    X.bdryPt b ∉ f '' equator := fun h =>
  (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨hf.circle_subset_interior h, X.bdryPt_boundary b⟩

theorem hemisphere_subset_sphereCap (hε : 0 < ε) (b : Bool) : hemisphere b ⊆ sphereCap ε b :=
  fun _ hp => ⟨hp.1, lt_of_lt_of_le (neg_neg_of_pos hε) hp.2⟩

namespace CircleCut

variable (Y : CircleCut X f ε i j i' j' φ φ')

/-- The rest does not meet the closed caps. -/
theorem rest_ne_cap (hf : IsCircleCollar X f ε) {x : X.carrier} (hx : x ∉ f '' equator) {b : Bool}
    {p : ℝ × ℝ × ℝ} (hp : p ∈ hemisphere b) : Y.rest x ≠ Y.cap b p := fun e =>
  (lt_irrefl (0 : ℝ)) (lt_of_le_of_lt hp.2
    ((Y.overlap x hx b p (hemisphere_subset_sphereCap hf.width.1 b hp)).1 e).1)

/-- Off the open caps the cut sheet consists of the rest and the two rims. -/
theorem outer_cases (hf : IsCircleCollar X f ε) {y : Y.sheet.carrier}
    (hy : ∀ b, ∀ p ∈ hemisphere b, p.2.2 ≠ 0 → Y.cap b p ≠ y) :
    (∃ x ∉ f '' equator, Y.rest x = y) ∨ ∃ b, ∃ p ∈ equator, Y.cap b p = y := by
  rcases Y.cover y with h | ⟨b, p, hp, rfl⟩
  · exact Or.inl h
  rcases lt_trichotomy (side b * p.2.2) 0 with hneg | hz | hpos
  · have hx : f p ∉ f '' equator := by
      rintro ⟨q, hq, e⟩
      have hpA : p ∈ equatorialAnnulus ε := by
        refine ⟨hp.1, abs_lt.2 ?_⟩
        have := hp.2
        cases b <;> simp [side] at hneg this ⊢ <;> constructor <;>
          linarith [hf.width.1]
      have hz : p.2.2 = 0 := hf.injOn (hf.equator_subset hq) hpA e ▸ hq.2
      rw [hz, mul_zero] at hneg
      exact lt_irrefl _ hneg
    exact Or.inl ⟨f p, hx, (Y.overlap (f p) hx b p hp).2 ⟨hneg, rfl⟩⟩
  · refine Or.inr ⟨b, p, ⟨hp.1, ?_⟩, rfl⟩
    cases b <;> simpa [side] using hz
  · refine absurd rfl (hy b p ⟨hp.1, hpos.le⟩ fun h => ?_)
    rw [h, mul_zero] at hpos
    exact lt_irrefl _ hpos

/-- **The map back to the sheet.** -/
theorem exists_retraction (hf : IsCircleCollar X f ε) : ∃ ξ : Y.sheet.carrier → X.carrier,
    (∀ x ∉ f '' equator, ξ (Y.rest x) = x ∧
      IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ ξ (Y.rest x) ∧
      Y.sheet.orientation.PreservesAt X.orientation ξ (Y.rest x)) ∧
    (∀ b, ∀ p ∈ sphereCap ε b, ξ (Y.cap b p) = f p) ∧
    ContinuousOn ξ {y | ∀ b, ∀ p ∈ hemisphere b, p.2.2 ≠ 0 → Y.cap b p ≠ y} := by
  classical
  have hne : Nonempty X.carrier := ⟨f (pole true)⟩
  let ξ : Y.sheet.carrier → X.carrier := fun y =>
    if h : ∃ x ∉ f '' equator, Y.rest x = y then h.choose
    else if h' : ∃ b, ∃ p ∈ sphereCap ε b, Y.cap b p = y then f h'.choose_spec.choose
    else hne.some
  have hrest : ∀ x ∉ f '' equator, ξ (Y.rest x) = x := fun x hx => by
    have h : ∃ x' ∉ f '' equator, Y.rest x' = Y.rest x := ⟨x, hx, rfl⟩
    simp only [ξ, dif_pos h]
    exact Y.rest_injOn h.choose_spec.1 hx h.choose_spec.2
  have hcap : ∀ b, ∀ p ∈ sphereCap ε b, ξ (Y.cap b p) = f p := fun b p hp => by
    by_cases h : ∃ x ∉ f '' equator, Y.rest x = Y.cap b p
    · obtain ⟨x, hx, e⟩ := h
      exact (congrArg ξ e).symm.trans ((hrest x hx).trans ((Y.overlap x hx b p hp).1 e).2)
    · have h' : ∃ c, ∃ q ∈ sphereCap ε c, Y.cap c q = Y.cap b p := ⟨b, p, hp, rfl⟩
      simp only [ξ, dif_neg h, dif_pos h']
      exact congrArg f (Y.cap_injective _ _ _ _ h'.choose_spec.choose_spec.1 hp
        h'.choose_spec.choose_spec.2).2
  have hld : ∀ x ∉ f '' equator, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ ξ (Y.rest x) ∧
      Y.sheet.orientation.PreservesAt X.orientation ξ (Y.rest x) := fun x hx => by
    have hev : ξ ∘ Y.rest =ᶠ[𝓝 x] id :=
      Filter.mem_of_superset (hf.isClosed_circle.isOpen_compl.mem_nhds hx) hrest
    have hd : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ ξ (Y.rest x) :=
      Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (Y.isLocalDiffeomorphAt_rest hf hx)
        ((Diffeomorph.refl (𝓡∂ 2) X.carrier ∞).isLocalDiffeomorph x) hev
    exact ⟨hd, Manifold.Orientation.PreservesAt.of_comp_right (Y.rest_smooth x hx).2.1
      ((Manifold.Orientation.preservesAt_id _ x).congr_of_eventuallyEq hev.symm)
      (hd.mdifferentiableAt (by simp)) ((Y.rest_smooth x hx).1.mdifferentiableAt (by simp))⟩
  refine ⟨ξ, fun x hx => ⟨hrest x hx, hld x hx⟩, hcap, fun y hy => ?_⟩
  rcases Y.outer_cases hf hy with ⟨x, hx, rfl⟩ | ⟨b, p, hp, rfl⟩
  · exact (hld x hx).1.contMDiffAt.continuousAt.continuousWithinAt
  -- at a rim it is `f` read through the cap
  have hpc : p ∈ sphereCap ε b := ⟨hp.1, by rw [hp.2, mul_zero]; linarith [hf.width.1]⟩
  obtain ⟨Φ, hpΦ, hΦ⟩ := Y.isLocalDiffeomorphAt_cap b hpc
  have hΦp : Φ.toPartialEquiv (ofSpace p) = Y.cap b p :=
    (hΦ hpΦ).symm.trans (congrArg (Y.cap b) (spacePoint_ofSpace hp.1))
  have hmem : Y.cap b p ∈ Φ.target := hΦp ▸ Φ.map_source' hpΦ
  have hsymm : Φ.symm.toPartialEquiv (Y.cap b p) = ofSpace p := by
    rw [← hΦp]
    exact Φ.left_inv' hpΦ
  have hc : ContinuousAt Φ.symm.toPartialEquiv (Y.cap b p) :=
    Φ.symm.contMDiffOn_toFun.continuousOn.continuousAt (Φ.open_target.mem_nhds hmem)
  have hfc : ContinuousAt (fun y => f (spacePoint (Φ.symm.toPartialEquiv y))) (Y.cap b p) := by
    refine ContinuousAt.comp (g := f) ?_ (contMDiff_spacePoint.continuous.continuousAt.comp hc)
    rw [hsymm, spacePoint_ofSpace hp.1]
    exact (hf.contMDiffAt_of_mem (hf.equator_subset hp)).continuousAt
  refine hfc.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Φ.open_target.mem_nhds hmem),
      mem_nhdsWithin_of_mem_nhds (hc.preimage_mem_nhds (hsymm.symm ▸
        eventually_mem_sphereCap b hpc))] with z hz hzc
    have e : Y.cap b (spacePoint (Φ.symm.toPartialEquiv z)) = z :=
      (hΦ (Φ.map_target' hz)).trans (Φ.right_inv' hz)
    exact (congrArg ξ e).symm.trans (hcap b _ hzc)
  · rw [hcap b p hpc, hsymm, spacePoint_ofSpace hp.1]

end CircleCut

end DefectTQFT.FRS

end
