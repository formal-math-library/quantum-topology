/-
The marking with the standard seams of a given chart in one pair of pants.
-/
import Canon.Lemmas.BordismPresentation.Markings.Lego.Joined

/-!
# Seams read in a chart

Let `φ` be a chart of a pair of pants of a marking.  The marking with the same curves, points and
seams outside this pair of pants and with the standard seams of `φ` inside is standard if the
given one is, and every standard marking which agrees with the given one outside the pair of
pants is of this kind.  A homeomorphism supported in the pair of pants acts on these markings
through the chart.

## Main definitions

* `BordismPresentation.Markings.chartSeamMarking M hφ`: the marking.

## Main results

* `BordismPresentation.Markings.isStandard_chartSeamMarking`
* `BordismPresentation.Markings.eq_chartSeamMarking`
* `BordismPresentation.Markings.imageMarking_chartSeamMarking`
-/

open scoped Manifold ContDiff
open Set Surface Surface.Planar

noncomputable section

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {M N : Marking X} {φ : ℂ → S}

/-- Off the pair of pants of a chart, the seams of a marking together with the standard seams of
the chart have the same seams in each pair of pants as the marking. -/
private theorem seamsIn_union_eq {φ : ℂ → S} (M : Marking X)
    (hφ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles φ) {P : Set S}
    (hP : IsPants M P) (hd : Disjoint P (φ '' openHoledDisc 2 pantsHoles)) :
    seamsIn ((M.seams \ seamsIn M.seams (φ '' openHoledDisc 2 pantsHoles)) ∪
      (fun s => φ '' s) '' standardSeams) P = seamsIn M.seams P := by
  ext A
  constructor
  · rintro ⟨hA | hA, hne⟩
    · exact ⟨hA.1, hne⟩
    obtain ⟨s, hs', rfl⟩ := hA
    obtain ⟨y, hyA, hyP⟩ := hne
    rcases (chart_seam hφ rfl isPantsSeams_standardSeams hs').1 hyA with h | h
    · exact absurd h (disjoint_left.1 hd hyP)
    · exact absurd (subset_region hP hyP) (notMem_region_of_mem_vertices M h)
  · rintro ⟨hA, hne⟩
    refine ⟨.inl ⟨hA, fun hA' => ?_⟩, hne⟩
    obtain ⟨Q, -, hu⟩ := existsUnique_pants_of_seam M hA
    obtain ⟨y, hy⟩ := hne
    exact disjoint_left.1 hd hy.2
      ((hu P ⟨hP, y, hy⟩).trans (hu _ ⟨hφ.2.2.1, hA'.2⟩).symm ▸ hy.2)

/-- The marking with the seams of `M` outside the pair of pants of the chart and the standard
seams of the chart inside. -/
def chartSeamMarking (M : Marking X)
    (hφ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles φ) : Marking X :=
  { M with
    seams := (M.seams \ seamsIn M.seams (φ '' openHoledDisc 2 pantsHoles)) ∪
      (fun s => φ '' s) '' standardSeams
    exists_pants := fun x hx => by
      set U := φ '' openHoledDisc 2 pantsHoles with hU
      have hUp : IsPants M U := hφ.2.2.1
      obtain ⟨P, hP, hxP⟩ := exists_isPants_mem M (show x ∈ region I M.curves from hx)
      rcases eq_or_disjoint hUp hP with rfl | hd
      · refine ⟨φ, standardSeams, hφ, hxP, isPantsSeams_standardSeams, ?_⟩
        ext A
        constructor
        · rintro ⟨hA | hA, hne⟩
          exacts [absurd ⟨hA.1, hne⟩ hA.2, hA]
        · rintro ⟨s, hs, rfl⟩
          exact ⟨.inr ⟨s, hs, rfl⟩, (chart_seam hφ hU.symm isPantsSeams_standardSeams hs).2.2⟩
      · obtain ⟨χ, T, hχ, hχP, hT, hs⟩ := hP.exists_chart
        refine ⟨χ, T, hχ, hχP.symm ▸ hxP, hT, ?_⟩
        rw [hχP, seamsIn_union_eq M hφ hP hd, hs]
    seam_meets := fun A hA => by
      rcases hA with hA | ⟨s, hs, rfl⟩
      · exact M.seam_meets A hA.1
      · obtain ⟨y, hy, hyU⟩ :=
          (chart_seam hφ rfl isPantsSeams_standardSeams hs).2.2
        exact ⟨y, hy, subset_region hφ.2.2.1 hyU⟩ }

variable (hφ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles φ)

/-- The seams of the marking in the pair of pants are the standard ones of the chart. -/
theorem seamsIn_chartSeamMarking :
    seamsIn (chartSeamMarking M hφ).seams (φ '' openHoledDisc 2 pantsHoles) =
      (fun s => φ '' s) '' standardSeams := by
  ext A
  constructor
  · rintro ⟨hA | hA, hne⟩
    exacts [absurd ⟨hA.1, hne⟩ hA.2, hA]
  · rintro ⟨s, hs, rfl⟩
    exact ⟨.inr ⟨s, hs, rfl⟩, (chart_seam hφ rfl isPantsSeams_standardSeams hs).2.2⟩

/-- The seams off the pair of pants are those of the given marking. -/
theorem seams_sdiff_chartSeamMarking :
    (chartSeamMarking M hφ).seams \
        seamsIn (chartSeamMarking M hφ).seams (φ '' openHoledDisc 2 pantsHoles) =
      M.seams \ seamsIn M.seams (φ '' openHoledDisc 2 pantsHoles) := by
  ext A
  constructor
  · rintro ⟨hA, hA'⟩
    rcases hA with hA | hA
    · exact hA
    · exact absurd ((seamsIn_chartSeamMarking hφ).symm ▸ hA) hA'
  · exact fun hA => ⟨.inl hA, fun hA' => hA.2 ⟨hA.1, hA'.2⟩⟩

/-- The chart is a standard chart of the marking. -/
theorem isStandardChart_chartSeamMarking : (chartSeamMarking M hφ).IsStandardChart φ :=
  ⟨hφ, seamsIn_chartSeamMarking hφ⟩

/-- The marking is standard if the given one is. -/
theorem isStandard_chartSeamMarking (hM : M.IsStandard) :
    (chartSeamMarking M hφ).IsStandard := by
  intro x hx
  set U := φ '' openHoledDisc 2 pantsHoles with hU
  by_cases hxU : x ∈ U
  · exact ⟨φ, isStandardChart_chartSeamMarking hφ, hxU⟩
  obtain ⟨χ, ⟨hχ, hs⟩, hxχ⟩ := hM x hx
  refine ⟨χ, ⟨hχ, ?_⟩, hxχ⟩
  have hd : Disjoint (χ '' openHoledDisc 2 pantsHoles) U :=
    (eq_or_disjoint hφ.2.2.1 hχ.2.2.1).resolve_left
    fun e => hxU (e.subset hxχ)
  rw [← hs]
  exact seamsIn_union_eq M hφ hχ.2.2.1 hd

/-- A marking with the same curves and points, with the same seams outside the pair of pants and
with the standard ones of the chart inside, is the marking. -/
theorem eq_chartSeamMarking (hc : N.curves = M.curves) (hp : N.points = M.points)
    (hout : N.seams \ seamsIn N.seams (φ '' openHoledDisc 2 pantsHoles) =
      M.seams \ seamsIn M.seams (φ '' openHoledDisc 2 pantsHoles))
    (hin : seamsIn N.seams (φ '' openHoledDisc 2 pantsHoles) =
      (fun s => φ '' s) '' standardSeams) :
    N = chartSeamMarking M hφ := by
  refine Marking.ext hc hp ?_
  show N.seams = (M.seams \ _) ∪ _
  rw [← hout, ← hin, sdiff_union_of_subset fun A hA => hA.1]

/-- The marking of the standard chart of a marking is the marking. -/
theorem chartSeamMarking_self (h : M.IsStandardChart φ) : chartSeamMarking M h.1 = M :=
  (eq_chartSeamMarking h.1 rfl rfl rfl h.2).symm

/-- Another chart of the same pair of pants. -/
theorem chartSeamMarking_congr {ψ : ℂ → S}
    (hψ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles ψ)
    (he : ψ '' openHoledDisc 2 pantsHoles = φ '' openHoledDisc 2 pantsHoles)
    (hs : (fun s => ψ '' s) '' standardSeams = (fun s => φ '' s) '' standardSeams) :
    chartSeamMarking M hψ = chartSeamMarking M hφ := by
  refine Marking.ext rfl rfl ?_
  show (M.seams \ _) ∪ _ = (M.seams \ _) ∪ _
  rw [he, hs]

/-- **Homeomorphisms supported in the pair of pants.**  Such a homeomorphism, read in the chart
as a map of the closed model, carries the marking of the chart to that of the composite chart. -/
theorem imageMarking_chartSeamMarking [FiniteDimensional ℝ E]
    (h : homeoGroup X.orientation (∅ : Set S)) {u : ℂ → ℂ}
    (hψ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles (φ ∘ u))
    (he : (φ ∘ u) '' openHoledDisc 2 pantsHoles = φ '' openHoledDisc 2 pantsHoles)
    (hfix : ∀ x ∉ φ '' openHoledDisc 2 pantsHoles, (h : S ≃ₜ S) x = x)
    (hu : ∀ z ∈ holedDisc 2 pantsHoles, (h : S ≃ₜ S) (φ z) = φ (u z)) :
    imageMarking h (chartSeamMarking M hφ) = chartSeamMarking M hψ := by
  have hoff : ∀ A : Set S, Disjoint A (φ '' openHoledDisc 2 pantsHoles) →
      (h : S ≃ₜ S) '' A = A := fun A hA =>
    (image_congr fun x hx => hfix x (disjoint_left.1 hA hx)).trans (image_id' A)
  have hcurve : ∀ c ∈ M.curves, Disjoint c (φ '' openHoledDisc 2 pantsHoles) := fun c hc =>
    disjoint_right.2 fun x hx hxc => (mem_region.1 (subset_region hφ.2.2.1 hx)).2 c hc hxc
  refine Marking.ext ?_ ?_ ?_
  · show (fun c => (h : S ≃ₜ S) '' c) '' M.curves = M.curves
    exact (image_congr fun c hc => hoff c (hcurve c hc)).trans (image_id' _)
  · show (h : S ≃ₜ S) '' M.points = M.points
    refine hoff _ (disjoint_left.2 fun x hx => ?_)
    obtain ⟨c, hc, hxc⟩ := M.points_subset hx
    exact disjoint_left.1 (hcurve c hc) hxc
  · show (fun A => (h : S ≃ₜ S) '' A) '' ((M.seams \ _) ∪ _) = (M.seams \ _) ∪ _
    rw [image_union, he]
    congr 1
    · refine (image_congr fun A hA => hoff A ?_).trans (image_id' _)
      exact disjoint_left.2 fun x hx hxU => hA.2 ⟨hA.1, x, hx, hxU⟩
    · rw [image_image]
      refine image_congr fun s hs => ?_
      rw [image_image]
      refine image_congr fun z hz => hu z ?_
      rcases (isPantsSeams_subset isPantsSeams_standardSeams hs).1 hz with h' | h'
      · exact openHoledDisc_subset 2 _ h'
      · exact PantsModel.carrier_eq ▸ (PantsModel.vertices_subset h').1

end BordismPresentation.Markings
