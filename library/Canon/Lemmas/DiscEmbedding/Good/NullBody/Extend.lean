/-
A storey built in a sectioned open set round old levels.
-/
import Canon.Lemmas.DiscEmbedding.Good.NullBody.Levels
import Canon.Lemmas.DiscEmbedding.Good.NullBody.Transfer
import Canon.Lemmas.DiscEmbedding.Grope.NegligibleOpen
import Canon.Lemmas.DiscEmbedding.Grope.NegligibleUnion
import Canon.Lemmas.DiscEmbedding.Grope.StoreySurfaces

/-!
# Storeys built round old levels in a sectioned set

Let the three levels of a negligible storey of height four be kept and what stands on them be
built anew in a connected open set round them over which a covering with simply connected total
space has a section, negligibly there. Then the new storey is negligible off the base and the
double point loops of its caps die in the manifold.

## Main results

* `DiscEmbedding.StoreyLevels.isNegligible_union`: negligibility of the new storey.
* `DiscEmbedding.StoreyLevels.exists_negligible_nullLoops`: with null double point loops.
-/

open Set Metric Function Module Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] [IsManifold J ∞ M]

namespace StoreyLevels

variable {κ : Type} [Finite κ] {X : Set M} {C : κ → ℂ × ℂ → M} {S : Set M}
  {P : Set (Σ ι : Type, PlumbedDiscs J M ι)}

/-- **What is built negligibly round the levels** of a negligible storey is negligible with
them. -/
theorem isNegligible_union (L : StoreyLevels J X C S) (hdim : 3 < finrank ℝ EM)
    (h : IsStorey J X C 4 P S) (hX : IsClosed X) (hc : IsPathConnected (J.interior M \ X))
    (hS : IsNegligible (J.interior M \ X) S) {U : Set M} (hU : IsOpen U)
    (hUc : IsPathConnected U) (hUi : U ⊆ J.interior M \ X) {Z : Set M} (hZ : IsClosed Z)
    (hZU : Z ⊆ U) (hZs : IsSurfaceCovered J Z) (hneg : IsNegligible (U \ L.body) Z) :
    IsNegligible (J.interior M \ X) (L.body ∪ Z) := by
  set Y := J.interior M \ X with hY
  have hYo : IsOpen Y := (J.isOpen_interior (n := ∞) (by simp)).sdiff hX
  have hBs : IsSurfaceCovered J L.body := h.isSurfaceCovered.mono L.body_subset
  have hB : IsClosed L.body := L.isClosed_body
  have hbody : IsNegligible Y L.body := IsNegligible.of_union
    (by rwa [union_eq_left.2 L.body_subset]) hdim hYo sdiff_subset h.isCompact.isClosed
    h.isSurfaceCovered hB
  obtain ⟨T, _, hO, hu, hsub⟩ := hBs.exists_family
  have hconn : ∀ {W : Set M}, IsOpen W → W ⊆ J.interior M → IsPathConnected W →
      IsPathConnected (W \ L.body) := fun hW hWi hWc =>
    isPathConnected_diff_surfaces hdim hO hu hB hsub hW (fun x hx => hWi hx) hWc
  exact hbody.union (hneg.mono_open_of_isSurfaceCovered hdim (hU.sdiff hB) (hYo.sdiff hB)
    (sdiff_subset.trans sdiff_subset) (sdiff_subset_sdiff_left hUi)
    (hconn hU (hUi.trans sdiff_subset) hUc) (hconn hYo sdiff_subset hc) hZ hZs
    fun y hy => ⟨hZU hy.1, hy.2.2⟩)

variable {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E] {p : E → M}

/-- **The new storey over a section** is negligible off the base and its caps have double point
loops which die. -/
theorem exists_negligible_nullLoops (L : StoreyLevels J X C S) (hp : Continuous p)
    (hdim : 3 < finrank ℝ EM) (h : IsStorey J X C 4 P S) (hX : IsClosed X)
    (hc : IsPathConnected (J.interior M \ X)) (hS : IsNegligible (J.interior M \ X) S)
    {U : Set M} (hU : IsOpen U) (hUc : IsPathConnected U) (hUi : U ⊆ J.interior M \ X)
    {s : M → E} (hs : ContinuousOn s U) (hps : ∀ a ∈ U, p (s a) = a) {n : ℕ}
    {P' : Set (Σ ι : Type, PlumbedDiscs J M ι)} {Z : Set M}
    (h' : IsStorey J X C n P' (L.body ∪ Z)) (hZ : IsClosed Z) (hZU : Z ⊆ U)
    (hZs : IsSurfaceCovered J Z) (hneg : IsNegligible (U \ L.body) Z)
    (hcap : ∀ d ∈ P', ∀ i, (fun x : ℂ => d.2.toFun i (x, 0)) '' ball 0 1 ⊆ U) :
    ∃ P'' S'', IsStorey J X C n P'' S'' ∧ IsNegligible (J.interior M \ X) S'' ∧
      ∀ d ∈ P'', d.2.HasNullDoubleLoops univ :=
  ⟨P', _, h', L.isNegligible_union hdim h hX hc hS hU hUc hUi hZ hZU hZs hneg, fun d hd =>
    PlumbedDiscs.hasNullDoubleLoops_univ_of_section hp hs hps (hcap d hd)⟩

end StoreyLevels

end DiscEmbedding
