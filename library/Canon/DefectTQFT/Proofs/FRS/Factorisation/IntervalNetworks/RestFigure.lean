/-
Figures of the uncut sheet read on the rest of a cut sheet.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalSquash.Shown
import Canon.Lemmas.DefectTQFT.FRS.Existence.SheetPartColumns
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.RestPatch

/-!
# Figures read on the rest

The rest of a cut takes the complement of a band around the interval onto the complement of the
two half-discs with the margins of its width, and it undoes the patch of the cut on figures.

## Main results

* `DefectTQFT.FRS.IntervalCut.image_patch_compl`: the two complements.
* `DefectTQFT.FRS.IntervalCut.pushRead_rest_patch`: the rest undoes the patch.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier}
  {ε : ℝ} {M N : Mod C A} {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}

namespace IntervalCut

variable (Y : IntervalCut X f ε M N U U' ψ ψ') {P : SheetPatch Y.sheet X}

omit [RightRigidCategory C] in
/-- The rest takes the band to the margins of the half-discs and nothing else. -/
theorem rest_mem_capRegion_iff {w : ℝ} (hw : w ∈ Ico 0 ε) {x : X.carrier} (hx : x ∉ f '' chord) :
    Y.rest x ∈ ⋃ b, Y.capRegion w b ↔ x ∈ f '' closedBand w := by
  constructor
  · intro h
    obtain ⟨b, p, ⟨hp, hpw⟩, e⟩ := mem_iUnion.1 h
    obtain ⟨hneg, rfl⟩ := (Y.overlap x hx b p ⟨hp, by linarith [hw.2]⟩).1 e.symm
    refine mem_image_of_mem f ⟨hp, abs_le.2 ?_⟩
    cases b <;> simp [side] at hneg hpw <;> constructor <;> linarith [hw.1]
  · rintro ⟨p, ⟨hp, hpw⟩, rfl⟩
    have hne : p.2 ≠ 0 := fun h => hx (mem_image_of_mem f ⟨hp, h⟩)
    obtain ⟨b, hb⟩ : ∃ b, side b * p.2 < 0 := by
      rcases hne.lt_or_gt with h | h
      · exact ⟨true, by simpa [side] using h⟩
      · exact ⟨false, by simpa [side] using h⟩
    have hpb : -w ≤ side b * p.2 := by
      obtain ⟨h1, h2⟩ := abs_le.1 hpw
      cases b <;> simp [side] <;> linarith
    exact mem_iUnion.2 ⟨b, p, ⟨hp, hpb⟩,
      ((Y.overlap _ hx b p ⟨hp, by linarith [hw.2]⟩).2 ⟨hb, rfl⟩).symm⟩

omit [RightRigidCategory C] in
/-- **The patch of the cut takes the part off the half-discs with their margins to the part off
the band.** -/
theorem image_patch_compl (hf : IsIntervalCollar X f ε M N)
    (hP : ∀ x ∉ f '' chord, P.toPart (Y.rest x) = x) {w : ℝ} (hw : w ∈ Ico 0 ε) :
    P.toPart '' (⋃ b, Y.capRegion w b)ᶜ = (f '' closedBand w)ᶜ := by
  have hsub : f '' chord ⊆ f '' closedBand w := image_mono fun z hz => ⟨hz.1, by
    rw [show z.2 = 0 from hz.2, abs_zero]
    exact hw.1⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ hb
    have hy0 : y ∈ (⋃ b, Y.capRegion 0 b)ᶜ := fun h => by
      obtain ⟨b, p, ⟨hp, hpb⟩, e⟩ := mem_iUnion.1 h
      exact hy (mem_iUnion.2 ⟨b, p, ⟨hp, by linarith [hw.1]⟩, e⟩)
    obtain ⟨x, hx, rfl⟩ := (Y.image_rest_eq hf).symm.subset hy0
    rw [hP x hx] at hb
    exact hy ((Y.rest_mem_capRegion_iff hw hx).2 hb)
  · intro hx
    have hx' : x ∉ f '' chord := fun h => hx (hsub h)
    exact ⟨Y.rest x, fun h => hx ((Y.rest_mem_capRegion_iff hw hx').1 h), hP x hx'⟩

omit [RightRigidCategory C] in
/-- **The rest undoes the patch on figures over the source.** -/
theorem pushRead_rest_patch (hf : IsIntervalCollar X f ε M N)
    (hPs : P.toPart.source = (⋃ b, Y.capRegion 0 b)ᶜ)
    (hP : ∀ x ∉ f '' chord, P.toPart (Y.rest x) = x)
    {F : Set (Σ x : Y.sheet.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
        TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ×
      Set ((unitSquare → Y.sheet.carrier × ℝ) × Arrow C)}
    (hF : ∀ z ∈ F.1, z.1.1 ∈ P.toPart.source) (hF' : ∀ x ∈ F.2, ∀ q, (x.1 q).1 ∈ P.toPart.source) :
    pushRead (fun p : X.carrier × ℝ => (Y.rest p.1, p.2))
      (pushRead (fun p : Y.sheet.carrier × ℝ => (P.toPart p.1, p.2)) F) = F := by
  set g : X.carrier × ℝ → Y.sheet.carrier × ℝ := fun p => (Y.rest p.1, p.2)
  set g' : Y.sheet.carrier × ℝ → X.carrier × ℝ := fun p => (P.toPart p.1, p.2)
  have hrest : ∀ y ∈ P.toPart.source, P.toPart y ∉ f '' chord ∧ Y.rest (P.toPart y) = y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (Y.image_rest_eq hf).symm.subset (hPs.subset hy)
    rw [hP x hx]
    exact ⟨hx, rfl⟩
  have hid : ∀ p : Y.sheet.carrier × ℝ, p.1 ∈ P.toPart.source → g (g' p) = p := fun p hp =>
    Prod.ext (hrest _ hp).2 rfl
  have hd : ∀ (p : Y.sheet.carrier × ℝ), p.1 ∈ P.toPart.source →
      ∀ v : TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) p,
      mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) g (g' p)
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) g' p v) =
        (v : EuclideanSpace ℝ (Fin 2) × ℝ) := by
    intro p hp v
    have hev : g ∘ g' =ᶠ[𝓝 p] id := eventually_of_mem
      ((P.toPart.open_source.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩) fun q hq => hid q hq.1
    have hg : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) g (g' p) :=
      (((Y.rest_smooth _ (hrest _ hp).1).1.mdifferentiableAt (by simp)).comp (g' p)
        mdifferentiableAt_fst).prodMk mdifferentiableAt_snd
    have h1 := mfderiv_comp p hg (P.hasMFDerivAt_prod hp).mdifferentiableAt
    rw [hev.mfderiv_eq, mfderiv_id] at h1
    exact (DFunLike.congr_fun h1 v).symm
  refine Prod.ext ?_ ?_
  · show _ '' (_ '' F.1) = F.1
    rw [image_image]
    refine (image_congr fun z hz => ?_).trans (image_id' _)
    exact Network.figurePoint_ext (hid _ (hF z hz)) (hd _ (hF z hz) _) (hd _ (hF z hz) _)
  · show _ '' (_ '' F.2) = F.2
    rw [image_image]
    refine (image_congr fun x hx => ?_).trans (image_id' _)
    exact Prod.ext (funext fun q => hid _ (hF' x hx q)) rfl

end IntervalCut

end DefectTQFT.FRS

end
