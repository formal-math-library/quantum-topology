/-
A fusion move followed by a fusion move leads back to the first marking, up to isotopy.
-/
import Canon.BordismPresentation.GenusZero.Witnesses.FusionTurn
import Canon.BordismPresentation.GenusZero.Witnesses.NonAdjacent
import Canon.Lemmas.BordismPresentation.Markings.PiecePush

/-!
# The fusion move is an involution up to isotopy

If a fusion move leads from `M` to `M'` by a chart `φ` of a four-holed sphere, then `φ` followed
from the turn of the model is a chart in which `M'` has the standard picture.  The mirror picture
of that chart is the image of `M` under an isotopy supported in the four-holed sphere.

## Main results

* `BordismPresentation.Markings.exists_isFusionMove_back`.
-/

open scoped Manifold ContDiff
open Metric Set
open Surface Surface.Planar BordismPresentation.GenusZero

noncomputable section

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S}

/-- The circles of the four-holed sphere are its rim. -/
theorem mem_rim_of_mem_circle {C : Set ℂ} (hC : C ∈ circles 4 fourHoles) {z : ℂ} (hz : z ∈ C) :
    z ∈ holedDisc 4 fourHoles \ openHoledDisc 4 fourHoles := by
  rw [mem_four_rim_iff]
  rcases hC with rfl | ⟨w, hw, rfl⟩
  · exact Or.inl (mem_sphere_zero_iff_norm.1 hz)
  · simp [fourHoles] at hw
    rw [mem_sphere_iff_norm] at hz
    rcases hw with rfl | rfl | rfl <;> simp_all

/-- The lowest points of the circles lie on the rim. -/
theorem mem_rim_of_mem_vertices {z : ℂ} (hz : z ∈ vertices 4 fourHoles) :
    z ∈ holedDisc 4 fourHoles \ openHoledDisc 4 fourHoles := by
  rcases hz with rfl | ⟨w, hw, rfl⟩
  · exact mem_rim_of_mem_circle (mem_insert _ _) (by simp)
  · exact mem_rim_of_mem_circle (mem_insert_of_mem _ ⟨w, hw, rfl⟩) (by simp)

/-- The standard seams of the four-holed sphere lie in the closed model. -/
theorem fusionSeams_subset_holedDisc {s : Set ℂ} (hs : s ∈ fusionSeams) :
    s ⊆ holedDisc 4 fourHoles := by
  intro z hz
  rcases NonAdjacent.fusionSeams_subset s hs hz with h | h
  · exact openHoledDisc_subset 4 _ (FusionWitness.inner_eq.subset h)
  · exact (mem_rim_of_mem_vertices h).1

/-- **The fusion move backwards.**  A fusion move can be followed by a fusion move to a marking
isotopic to the first one. -/
theorem exists_isFusionMove_back {M M' : Marking X} (h : M.IsFusionMove M') :
    ∃ N : Marking X, M'.IsFusionMove N ∧ N.toClass = M.toClass := by
  obtain ⟨c, hc, φ, hφ, himg, hpt, hin, hc', hp', hs'⟩ := h
  obtain ⟨r, g, hrc, hrK, hrO, hror, hrC, hrV, hrcur, hrp, hrs, hg, hgcur, hgp, hgs⟩ :=
    exists_fusionTurn
  set O : Set ℂ := openHoledDisc 4 fourHoles
  set W : Set S := φ '' O
  set c' : Set S := φ '' (mirror '' fusionCurve)
  obtain ⟨f, hf, hfix, hfφ⟩ := exists_pushHomeo sdiff_subset hφ hg
  have hFO : fusionCurve ⊆ O :=
    FusionWitness.fusionCurve_subset_inner.trans FusionWitness.inner_eq.subset
  have hmO : mirror '' O = O :=
    MirrorWitness.mirror_image_open MirrorWitness.mirror_mem_fourHoles
  -- the new curve is none of the other ones, and the other curves and points are kept
  have hq : φ (mirror fusionPoint) ∈ c' :=
    mem_image_of_mem _ (mem_image_of_mem _ FusionWitness.fusionPoint_mem)
  have hc'W : c' ⊆ W := image_mono ((image_mono hFO).trans hmO.subset)
  have hoff : ∀ {x}, x ∈ W → ∀ C ∈ M.curves \ {c}, x ∉ C := fun hx C hC =>
    (mem_region.1 (subset_region hφ.2.2.1 hx)).2 C hC
  have hcut : M'.curves \ {c'} = M.curves \ {c} := by
    rw [hc', insert_sdiff_of_mem _ (mem_singleton _),
      sdiff_singleton_eq_self fun hm => hoff (hc'W hq) c' hm hq]
  have hpts : ∀ {p}, p ∈ M.points \ c → ∃ C ∈ M.curves \ {c}, p ∈ C := fun {p} hp => by
    obtain ⟨C, hC, hpC⟩ := M.points_subset hp.1
    exact ⟨C, ⟨hC, fun e => hp.2 (mem_singleton_iff.1 e ▸ hpC)⟩, hpC⟩
  have hcut' : M'.points \ c' = M.points \ c := by
    rw [hp', insert_sdiff_of_mem _ hq]
    refine sdiff_eq_left.2 (disjoint_left.2 fun p hp hpc => ?_)
    obtain ⟨C, hC, hpC⟩ := hpts hp
    exact hoff (hc'W hpc) C hC hpC
  -- the chart of the second move
  have hV : MapsTo φ (vertices 4 fourHoles) (M'.points ∪ X.markedPoints) := fun z hz => by
    refine (hφ.2.2.2.2.2 hz).imp (fun hm => hp' ▸ mem_insert_of_mem _ ⟨hm, fun hzc => ?_⟩) id
    obtain ⟨u, hu, he⟩ := himg.symm.subset hzc
    exact (mem_rim_of_mem_vertices hz).2
      (mem_open_of_apply_mem hφ (mem_rim_of_mem_vertices hz).1 (he ▸ mem_image_of_mem φ (hFO hu)))
  have hrW : (φ ∘ r) '' O = W := by rw [image_comp, hrO.image_eq]
  have hχ : IsPieceChart X (M'.curves \ {c'}) (M'.points ∪ X.markedPoints) 4 fourHoles
      (φ ∘ r) := by
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := hφ
    rw [hcut]
    refine ⟨h1.comp hrc hrK.mapsTo, h2.comp hrO.injOn hrO.mapsTo, hrW.symm ▸ h3,
      fun z hz => (h4 _ (hrO.mapsTo hz)).comp_right (hror z hz), fun C hC => ?_,
      hV.comp hrV⟩
    obtain ⟨hi, hD⟩ := h5 _ (hrC C hC)
    exact ⟨hi.comp (hrK.injOn.mono fun w hw => (mem_rim_of_mem_circle hC hw).1) (mapsTo_image r C),
      image_comp φ r C ▸ hD⟩
  have hin' : seamsIn M'.seams W = (fun s => φ '' (mirror '' s)) '' fusionSeams := by
    rw [hs']
    refine subset_antisymm ?_ ?_
    · rintro A ⟨hA | hA, hne⟩
      · exact absurd ⟨hA.1, hne⟩ hA.2
      · exact hA
    · rintro _ ⟨s, hs, rfl⟩
      refine ⟨Or.inr (mem_image_of_mem _ hs), ?_⟩
      obtain ⟨z, hz, hzO⟩ := MirrorWitness.fusionSeams_meet hs
      exact ⟨φ (mirror z), mem_image_of_mem _ (mem_image_of_mem _ hz),
        mem_image_of_mem _ (hmO.subset (mem_image_of_mem _ hzO))⟩
  have hout : M'.seams \ seamsIn M'.seams W = M.seams \ seamsIn M.seams W := by
    rw [hin', hs', union_sdiff_right]
    refine sdiff_eq_left.2 (disjoint_left.2 ?_)
    rintro A ⟨hA, hA'⟩ hA''
    rw [← hin'] at hA''
    exact hA' ⟨hA, hA''.2⟩
  -- the effect of the isotopy
  have hkeep : ∀ {A : Set S}, Disjoint A W → (f : S ≃ₜ S) '' A = A := fun {A} hA =>
    (image_congr fun x hx => hfix x (disjoint_left.1 hA hx)).trans (image_id A)
  have hfim : ∀ {s : Set ℂ}, s ⊆ holedDisc 4 fourHoles →
      (f : S ≃ₜ S) '' (φ '' s) = φ '' (g '' s) := fun {s} hs => by
    rw [image_image, image_image]
    exact image_congr fun z hz => hfφ z (hs hz)
  have hfc : (fun C => (f : S ≃ₜ S) '' C) '' (M.curves \ {c}) = M.curves \ {c} :=
    (image_congr fun C hC => hkeep (disjoint_left.2 fun x hxC hxW => hoff hxW C hC hxC)).trans
      (image_id _)
  have hfp : (f : S ≃ₜ S) '' (M.points \ c) = M.points \ c :=
    hkeep (disjoint_left.2 fun p hp hpW =>
      let ⟨C, hC, hpC⟩ := hpts hp
      hoff hpW C hC hpC)
  have hfs : (fun A => (f : S ≃ₜ S) '' A) '' (M.seams \ seamsIn M.seams W) =
      M.seams \ seamsIn M.seams W :=
    (image_congr fun A hA => hkeep (disjoint_left.2 fun x hxA hxW =>
      hA.2 ⟨hA.1, x, hxA, hxW⟩)).trans (image_id _)
  have hMp : M.points = insert (φ fusionPoint) (M.points \ c) := by
    refine subset_antisymm (fun p hp => ?_) (insert_subset hpt sdiff_subset)
    by_cases hpc : p ∈ c
    · obtain ⟨p₀, -, hu⟩ := M.existsUnique_point c hc
      exact Or.inl ((hu p ⟨hp, hpc⟩).trans
        (hu _ ⟨hpt, himg ▸ mem_image_of_mem φ FusionWitness.fusionPoint_mem⟩).symm)
    · exact Or.inr ⟨hp, hpc⟩
  refine ⟨imageMarking f M, ⟨c', hc' ▸ mem_insert _ _, φ ∘ r, hχ, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    toClass_imageMarking hf M⟩
  · rw [image_comp, hrcur]
  · rw [hp', Function.comp_apply, hrp]
    exact mem_insert _ _
  · rw [hrW, hin', ← image_image (g := fun s => φ '' s) (f := fun s => mirror '' s), ← hrs,
      image_image]
    simp only [image_comp]
  · show (fun C => (f : S ≃ₜ S) '' C) '' M.curves = _
    conv_lhs => rw [← insert_eq_of_mem hc, ← insert_sdiff_singleton, image_insert_eq, hfc,
      ← himg, hfim (hFO.trans (openHoledDisc_subset 4 _)), hgcur]
    rw [hcut, image_comp, himg]
  · show (f : S ≃ₜ S) '' M.points = _
    conv_lhs => rw [hMp, image_insert_eq, hfp,
      hfφ _ (openHoledDisc_subset 4 _ (hFO FusionWitness.fusionPoint_mem)), hgp]
    rw [hcut', Function.comp_apply]
  · show (fun A => (f : S ≃ₜ S) '' A) '' M.seams = _
    conv_lhs => rw [← sdiff_union_of_subset (fun A (hA : A ∈ seamsIn M.seams W) => hA.1),
      image_union, hfs]
    rw [hrW, hout]
    congr 1
    rw [hin, image_image, image_congr fun s hs => hfim (fusionSeams_subset_holedDisc hs),
      ← image_image (g := fun s => φ '' s) (f := fun s => g '' s), hgs, image_image]
    simp only [image_comp]

end BordismPresentation.Markings
