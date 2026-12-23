import Canon.Lemmas.BordismPresentation.StringNet.Marked.Centred
import Canon.Lemmas.BordismPresentation.StringNet.Marked.DualLaws
import Canon.Lemmas.BordismPresentation.StringNet.Marked.Recell

/-!
# Polygons with moved centres

The polygons of a cell decomposition may be read so that the rays from a given inner point of the
square are those from the centre before.  The strands across the edges and the edges from the marked
points are then rays from this point.

## Main definitions and results

* `BordismPresentation.StringNets.IsRecentred`: the second reading of the polygons.
* `BordismPresentation.StringNets.exists_isRecentred`: it exists for every inner point.
* `BordismPresentation.StringNets.IsRecentred.exists_ray`: the strands and edges in a polygon.
-/

namespace BordismPresentation.StringNets

open Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D] {σ : SurfaceOrientation S}
  {M : CombinatorialMapB D V E F} {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- The polygons of `Δ'` are those of `Δ` with their centres moved to `a`: the rays from `a` are
those from the centre in the polygons of `Δ`. -/
def IsRecentred (Δ Δ' : CellDecomposition σ M base) (a : ℂ) : Prop :=
  ∀ f, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ unitSquare \ openUnitSquare,
    Δ'.cell f ((1 - t) • a + t • z) = Δ.cell f ((1 - t) • squareCentre + t • z)

/-- **The centres of the polygons can be moved** to any inner point of the square. -/
theorem exists_isRecentred (Δ : CellDecomposition σ M base) {a : ℂ} (ha : a ∈ openUnitSquare) :
    ∃ Δ' : CellDecomposition σ M base, Δ'.point = Δ.point ∧ Δ'.arc = Δ.arc ∧
      IsRecentred Δ Δ' a := by
  obtain ⟨g, hg, -, h⟩ := exists_apexMove ha squareCentre_mem
  obtain ⟨Δ', hp, ha', hc⟩ := exists_recell Δ (g := fun _ => g) fun _ => hg
  exact ⟨Δ', hp, ha', fun f t ht z hz => by rw [hc, h t ht z hz]⟩

/-- Places for dual graphs: a given point in the polygons and the middles of the darts. -/
noncomputable def apexPlaces (M : CombinatorialMapB D V E F) {a : ℂ} (ha : a ∈ openUnitSquare) :
    DualPlaces M where
  apex _ := a
  time := (centralPlaces M).time
  apex_mem _ := ha
  time_mem := (centralPlaces M).time_mem
  time_flip := (centralPlaces M).time_flip

/-- The end on the rim of the ray of a half-edge at a centre: the first corner for the edge from the
marked point, and the crossing points of the sides. -/
noncomputable def rayEnd (base : {b : F → D // ∀ f, M.face (b f) = f}) : Option D → ℂ
  | none => 0
  | some d => (centralPlaces M).sidePoint base d

theorem zero_mem_rim : (0 : ℂ) ∈ unitSquare \ openUnitSquare :=
  frontier_unitSquare_subset zero_mem_frontier

/-- The segment from an inner point of the square to the first corner. -/
theorem smul_mem_openUnitSquare {a : ℂ} (ha : a ∈ openUnitSquare) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    t • a ∈ openUnitSquare := by
  have := isPiece_unitSquare.convex.combo_interior_self_mem_interior
    (interior_unitSquare.symm ▸ ha) zero_mem_rim.1 ht.1 (sub_nonneg.2 ht.2) (by ring)
  rwa [smul_zero, add_zero, interior_unitSquare] at this

theorem rayEnd_mem (y : Option D) : rayEnd base y ∈ unitSquare \ openUnitSquare := by
  rcases y with _ | d
  · exact zero_mem_rim
  · exact (centralPlaces M).sidePoint_mem d

variable {Δ Δ' : CellDecomposition σ M base} {a : ℂ} (h : IsRecentred Δ Δ' a) {Φ : Set F}

include h

/-- The edge from a marked point is a ray. -/
theorem IsRecentred.markedArc_eq (f : Φ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    markedArc Δ f t = Δ'.cell f (t • a) := by
  have := h f (1 - t) ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩ 0 zero_mem_rim
  rw [sub_sub_cancel, smul_zero, add_zero, add_zero] at this
  exact this.symm

/-- The strands consist of rays. -/
theorem IsRecentred.crossPath_eq (ha : a ∈ openUnitSquare) (d : D) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (centralPlaces M).crossPath Δ d t = (apexPlaces M ha).crossPath Δ' d t := by
  unfold DualPlaces.crossPath
  split_ifs with h'
  · exact (h _ _ ⟨by linarith [ht.1], by linarith⟩ _ ((centralPlaces M).sidePoint_mem d)).symm
  · exact (h _ _ ⟨by linarith [ht.2], by linarith⟩ _
      ((centralPlaces M).sidePoint_mem (M.flip d))).symm

/-- **In the polygon of a face the strands and the edge from the marked point are rays.** -/
theorem IsRecentred.exists_ray (ha : a ∈ openUnitSquare) {f : F} {w : ℂ} (hw : w ∈ openUnitSquare)
    (hx : Δ'.cell f w ∈ dualPoints Δ Φ) :
    ∃ y : Option D, (∀ d ∈ y, M.face d = f) ∧ (y = none → f ∈ Φ) ∧
      ∃ s : ℝ, 0 ≤ s ∧ w = (1 - s) • a + s • rayEnd base y := by
  rcases hx with hx | hx
  · obtain ⟨d, t, ht, e⟩ := mem_iUnion.1 hx
    rw [h.crossPath_eq ha d ht] at e
    obtain ⟨x, hx, s, hs, e'⟩ := (apexPlaces M ha).exists_of_mem_cell Δ' ht hw e.symm
    refine ⟨some x, fun d hd => Option.some_injective _ hd ▸ hx, by simp, s, hs, e'.trans ?_⟩
    change a + s • (rayEnd base (some x) - a) = _
    module
  · obtain ⟨g, t, ht, e⟩ := mem_iUnion.1 hx
    rw [h.markedArc_eq g ht] at e
    have h0 : 0 < t := ht.1.lt_of_ne fun h0 => Δ'.cell_notMem f w hw (.inl
      ⟨M.vert (base.1 g), by
        rw [← e, ← h0, ← markedArc_zero Δ' g, markedArc, zero_smul, zero_smul]⟩)
    have hm := smul_mem_openUnitSquare ha ⟨h0, ht.2⟩
    obtain rfl : g = f := by
      by_contra hne
      exact Δ'.cell_disjoint _ _ hne _ hm _ hw e
    exact ⟨none, by simp, fun _ => g.2, 1 - t, sub_nonneg.2 ht.2, by
      rw [← Δ'.cell_injOn _ hm hw e, rayEnd]
      simp⟩

end BordismPresentation.StringNets
