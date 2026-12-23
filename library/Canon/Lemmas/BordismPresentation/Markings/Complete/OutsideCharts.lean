/-
The pairs of pants outside a piece whose inside is to be cut anew.
-/
import Canon.Lemmas.BordismPresentation.Markings.Splice

/-!
# Pairs of pants outside a piece

When a piece of a marking is cut anew, the pairs of pants of the marking outside it stay pairs of
pants and keep their charts.

## Main results

* `BordismPresentation.Markings.exists_pieceChart_outside`
* `BordismPresentation.Markings.exists_isPants_outside`
-/

open scoped Manifold ContDiff
open Set Surface

noncomputable section

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {M : Marking X} {U : Set S} {F : Set (Set S)}

/-- A pair of pants outside a piece has a chart for the curves outside with any curves inside. -/
theorem exists_pieceChart_outside (hU : M.IsAdapted U) (hF : ∀ c ∈ F, c ⊆ U) {P : Set S}
    (hP : IsPants M P) (hPU : Disjoint P U) {V : Set S} (hV : M.points \ U ⊆ V)
    (hVm : X.markedPoints ⊆ V) :
    ∃ φ, IsPieceChart X (outer M U ∪ F) V 2 Planar.pantsHoles φ ∧
      φ '' Planar.openHoledDisc 2 Planar.pantsHoles = P := by
  obtain ⟨φ, T, hφ, hφP, hT, -⟩ := hP.exists_chart
  exact ⟨φ, isPieceChart_outer_union hU hF hP hPU hV hVm hφ hφP hT, hφP⟩

/-- A point outside a piece, off the curves outside, lies in a pair of pants outside. -/
theorem exists_isPants_outside (hU : M.IsAdapted U) {x : S}
    (hx : x ∈ region I (outer M U ∪ F)) (hxU : x ∉ U) :
    ∃ P, IsPants M P ∧ Disjoint P U ∧ x ∈ P := by
  have hxM : x ∈ region I M.curves := mem_region.2 ⟨(mem_region.1 hx).1, fun c hc hxc => by
    by_cases hcU : c ⊆ U
    exacts [hxU (hcU hxc), (mem_region.1 hx).2 c (Or.inl ⟨hc, hcU⟩) hxc]⟩
  obtain ⟨P, hP, hxP⟩ := exists_isPants_mem M hxM
  exact ⟨P, hP, (hP.subset_or_disjoint hU).resolve_left fun h => hxU (h hxP), hxP⟩

end BordismPresentation.Markings
