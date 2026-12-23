/-
The lines of the collar of the uncut sheet at the old boundary insertions.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.Layout
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.StripPicture
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Squash.Region

/-!
# The seam at the old insertions

The lines of the collar of the uncut sheet near an old boundary insertion stay off a band around
the interval, down to depth `1/2`, and the rest takes them to lines of the collar of the cut
sheet.  The insertions of the cut sheet which come from old ones lie off the half-discs with
their margins.

## Main results

* `DefectTQFT.FRS.IsChordCollar.exists_line_rest`: the lines near an old insertion.
* `DefectTQFT.FRS.IntervalCut.bdryPt_notMem_strip`: no insertion is near the interval.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter
open scoped Manifold ContDiff Topology Real

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier}
  {ε : ℝ} {M N : Mod C A} {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
  {Y : IntervalCut X f ε M N U U' ψ ψ'}

omit [RightRigidCategory C] in
/-- Where the sites of a layout of the cut sheet at the poles own the half-discs with their
margins, the other insertions are off these, so no insertion of the sheet is near the interval. -/
theorem IntervalCut.bdryPt_notMem_strip (hf : IsIntervalCollar X f ε M N)
    {cY : BoundaryCollar Y.sheet.carrier} (L : Layout cY) {c₀ : ℝ} (hc₀ : c₀ < ε)
    {site : Bool → L.Site}
    (hsite : ∀ b, L.point (site b) = Y.sheet.bdryPt (Y.bdryEquiv (Sum.inr b)) ∧
      L.region (site b) = Y.capRegion c₀ b)
    (hapart : ∀ i i', i ≠ i' → Disjoint (L.disc i).carrier (L.region i'))
    (β : X.Bdry) {z : ℝ × ℝ} (hz : z ∈ unitDisc) (hz2 : |z.2| ≤ c₀) : X.bdryPt β ≠ f z := by
  intro he
  have hzs : z ∈ discStrip ε := ⟨hz, hz2.trans_lt hc₀⟩
  have hne : z.2 ≠ 0 := fun h => hf.bdry_notMem β (he ▸ mem_image_of_mem f ⟨hz, h⟩)
  obtain ⟨b, hb⟩ : ∃ b, side b * z.2 < 0 := by
    rcases hne.lt_or_gt with h | h
    · exact ⟨true, by simpa [side] using h⟩
    · exact ⟨false, by simpa [side] using h⟩
  obtain ⟨h1, h2⟩ := abs_le.1 hz2
  have hcap : z ∈ discCap ε b := ⟨hz, by cases b <;> simp [side] <;> linarith⟩
  have hchord : f z ∉ f '' chord := fun h => hf.bdry_notMem β (he ▸ h)
  obtain ⟨i, hi⟩ := L.bdry (Y.bdryEquiv (Sum.inl β))
  have hmem : L.point i ∈ Y.capRegion c₀ b := by
    rw [hi, (Y.bdry_old β).1, he, (Y.overlap _ hchord b z hcap).2 ⟨hb, rfl⟩]
    exact ⟨z, ⟨hz, by cases b <;> simp [side] at hb ⊢ <;> linarith⟩, rfl⟩
  by_cases hib : i = site b
  · rw [hib, (hsite b).1] at hi
    exact absurd (Y.bdryEquiv.injective (Y.sheet.bdryPt_injective hi)) (by simp)
  · refine disjoint_left.1 (hapart i (site b) hib) ?_ ((hsite b).2.symm ▸ hmem)
    rw [← L.centre i]
    exact (L.disc i).openPart_subset_carrier (L.disc i).centrePt_mem_openPart

omit [RightRigidCategory C] in
/-- **Lines near an old insertion.** -/
theorem IsChordCollar.exists_line_rest {c : BoundaryCollar X.carrier} {r : ℝ → ℝ} {a φ₁ : ℝ}
    (hc : IsChordCollar f c r a φ₁) (hf : IsIntervalCollar X f ε M N) (hr : IsLineRadius r)
    (hφ₁ : φ₁ ∈ Ioo 0 ε) {cY : BoundaryCollar Y.sheet.carrier} {P : SheetPatch Y.sheet X}
    (hF : P.Follows cY c) (hPs : P.toPart.source = (⋃ b, Y.capRegion 0 b)ᶜ)
    (hP : ∀ x ∉ f '' chord, P.toPart (Y.rest x) = x) {β : X.Bdry}
    (hβ : ∀ z ∈ unitDisc, |z.2| ≤ φ₁ → X.bdryPt β ≠ f z) {c₁ : ℝ}
    (hc₁ : c₁ ∈ Ioc 0 (φ₁ / 8)) :
    ∃ q₀, c.point 0 q₀ = X.bdryPt β ∧ ∀ᶠ q in 𝓝 q₀, ∃ q', ∀ u ∈ Icc (0 : ℝ) (1 / 2),
      c.point u q ∉ f '' closedBand c₁ ∧ cY.point u q' = Y.rest (c.point u q) := by
  obtain ⟨q₀, hq₀⟩ := c.mem_boundary_iff.1 (X.bdryPt_boundary β)
  refine ⟨q₀, hq₀, ?_⟩
  obtain ⟨bottom, hb, honly⟩ := hc.lines
  have hcl : IsClosed (f '' closedBand c₁) :=
    hf.isClosed_band (by linarith [hc₁.2, hφ₁.1, hφ₁.2])
  have hoff : ∀ u ∈ Icc (0 : ℝ) (1 / 2), c.point u q₀ ∉ f '' closedBand c₁ := fun u hu => by
    rintro ⟨z, ⟨hz, hz2⟩, he⟩
    obtain ⟨s, φ, hφ, rfl⟩ := honly u ⟨hu.1, by linarith [hu.2, hc.depth.1.1]⟩ q₀ z hz
      (hz2.trans hc₁.2) he.symm
    have h0 : (0 : ℝ) ∈ Icc 0 a := ⟨le_rfl, by linarith [hc.depth.1.1]⟩
    refine hβ _ (endPolar_mem_strip hr hφ₁ s le_rfl hφ).1 ?_ (hq₀.symm.trans (hb s 0 h0 φ hφ))
    exact (abs_endPolar_snd_le s φ ⟨by linarith [(radiusAt_mem hr le_rfl φ).1],
      (radiusAt_mem hr le_rfl φ).2⟩).trans (abs_le.2 hφ)
  have hcont : Continuous fun p : c.base.carrier × ℝ => c.point p.2 p.1 :=
    c.isLocalDiffeomorph.contMDiff.continuous.comp
      ((Manifold.continuous_halfLineMk.comp continuous_snd).prodMk continuous_fst)
  have hev : ∀ᶠ q in 𝓝 q₀, ∀ u ∈ Icc (0 : ℝ) (1 / 2), c.point u q ∉ f '' closedBand c₁ :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun u hu =>
      (hcl.isOpen_compl.preimage hcont).mem_nhds (hoff u hu)
  filter_upwards [hev] with q hq
  have hout : ∀ u ∈ Icc (0 : ℝ) (1 / 2), c.point u q ∉ f '' chord := fun u hu h =>
    hq u hu (image_mono (show chord ⊆ closedBand c₁ from fun z hz => ⟨hz.1, by
      rw [show z.2 = 0 from hz.2, abs_zero]
      exact hc₁.1.le⟩) h)
  have hsrc : ∀ x ∉ f '' chord, Y.rest x ∈ P.toPart.source := fun x hx => by
    rw [hPs, ← Y.image_rest_eq hf]
    exact mem_image_of_mem _ hx
  have h0 := hout 0 (left_mem_Icc.2 (by norm_num))
  obtain ⟨m₀, hm₀⟩ := cY.mem_boundary_iff.1
    ((Y.rest_smooth _ h0).2.2.2 (c.mem_boundary_iff.2 ⟨q, rfl⟩))
  refine ⟨m₀, fun u hu => ⟨hq u hu, ?_⟩⟩
  have hy := hout u hu
  have hx := hsrc _ hy
  have hd : cY.depth (Y.rest (c.point u q)) = u := by
    rw [← hF.depth_eq _ hx, hP _ hy, c.depth_point hu.1 (by linarith [hu.2])]
  obtain ⟨t, ht, m, hm⟩ := cY.exists_point_eq (show u < 2 by linarith [hu.2]) hd.le
  rw [← hm, cY.depth_point ht.1 (by linarith [ht.2, hu.2])] at hd
  subst hd
  obtain ⟨hp, hpe⟩ := hF.proj_eq _ hx (by
    rw [← hm, cY.depth_point ht.1 (by linarith [ht.2, hu.2])]
    linarith [hu.2])
  rw [hP _ hy, c.proj_point] at hpe
  have hfoot : cY.proj (Y.rest (c.point t q)) = Y.rest (c.point 0 q) :=
    P.toPart.injOn hp (hsrc _ h0) (hpe.symm.trans (hP _ h0).symm)
  rw [← hm, cY.proj_point, ← hm₀] at hfoot
  rw [← hm, (cY.point_injective le_rfl le_rfl hfoot).2]

end DefectTQFT.FRS

end
