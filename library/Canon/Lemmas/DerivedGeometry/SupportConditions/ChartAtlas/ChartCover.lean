import Canon.DerivedGeometry.ArtinStack
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasCover
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscretePoints
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.SmoothPushforward
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.PointRing
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.LocalizationProducts

/-!
# The points of the charts of a base change

Let `G : Y ⟶ U` be a map of prestacks and `v` a covering family of points of `U`.  Over each of
them that is a chart let the base change of `Y` be corepresented, by the point of the chart, and
let it be empty over the others.  The points of the charts are smooth when the charts are, and
together they cover `Y`.

## Main results

* `DerivedGeometry.isJointlySurjective_of_edges`: families that receive the covered points cover.
* `DerivedGeometry.Prestack.isSmoothPoint_chartPoint`: the point of a smooth chart is smooth.
* `DerivedGeometry.Prestack.isJointlySurjective_chartPoints`: the points of the charts cover.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat

noncomputable section

namespace SSet

/-- Two lifts of one edge from the same vertex differ by an invertible edge over the degenerate
edge at its end. -/
theorem leftFibrations.exists_invertible_between_lifts {X B : SSet.{u}} [Quasicategory X]
    [Quasicategory B]
    {q : X ⟶ B} (hq : leftFibrations q) {x y y' : X _⦋0⦌} (a : Edge x y) (b : Edge x y')
    (h : q.app _ b.edge = q.app _ a.edge) :
    ∃ l : Edge y y', q.app _ l.edge = B.σ 0 (q.app _ y) ∧ InfinityCat.IsInvertibleEdge l ∧
      Nonempty (Edge.CompStruct a l b) := by
  obtain ⟨τ, h₂, h₁, hτ⟩ := hq.exists_triangle a.edge b.edge (B.σ 1 (q.app _ a.edge))
    (a.src_eq.trans b.src_eq.symm) (δ_comp_σ_succ_apply (i := (1 : Fin 2)) _)
    ((δ_comp_σ_self_apply (i := (1 : Fin 2)) _).trans h.symm)
  let l : Edge y y' := Edge.mk (X.δ 0 τ)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg (X.δ 0) h₂).trans a.tgt_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg (X.δ 0) h₁).trans b.tgt_eq))
  have hl : q.app _ l.edge = B.σ 0 (q.app _ y) := by
    change q.app _ (X.δ 0 τ) = _
    refine (δ_naturality_apply q 0 τ).trans ((congrArg (B.δ 0) hτ).trans
      ((δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) le_rfl _).trans
        (congrArg (B.σ 0) ?_)))
    rw [← δ_naturality_apply q, a.tgt_eq]
  exact ⟨l, hl, (isInvertibleEdge_iff_edge l).2
    (hq.isInvertibleEdge_of_map (hl.symm ▸ InfinityCat.isInvertibleEdge_σ _)),
    ⟨Edge.CompStruct.mk τ h₂ rfl h₁⟩⟩

end SSet

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A family of points covers the source of a map as soon as every point over a nonzero algebra
lying over a member of a covering family of the target receives an edge from one of them. -/
theorem isJointlySurjective_of_edges {B Y U : SSet.{u + 1}} [Quasicategory B]
    (π : B ⟶ nerve (CommAlgCat.{u} k)) {q : U ⟶ B} (hq : leftFibrations q) (G : Y ⟶ U)
    {q' : Y ⟶ B} (hq' : leftFibrations q') (hG : G ≫ q = q') {κ : Type (u + 1)}
    {v : κ → U _⦋0⦌} (hv : IsJointlySurjective π q v) {ι : Type (u + 1)} {y : ι → Y _⦋0⦌}
    (h : ∀ (j : κ) (z : Y _⦋0⦌), SSet.Edge (v j) (G.app _ z) →
      Nontrivial (pointRing π q' z) → ∃ i, Nonempty (SSet.Edge (y i) z)) :
    IsJointlySurjective π q' y := by
  subst hG
  have := hq.innerFibration
  have : Quasicategory U := quasicategory_of_innerFibration q
  intro x p
  obtain ⟨j, z, e, e', hp⟩ := hv (G.app _ x) p
  obtain ⟨z₁, f, -, hf⟩ := hq'.exists_edge_lift x (e.map q)
  obtain ⟨l, -, hl, ⟨s⟩⟩ := hq.exists_invertible_between_lifts e (f.map G) hf
  have hp' := range_comap_pointMap_subset π q s hl hp
  obtain ⟨e'', -⟩ := TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk (V := (truncation 2).obj U) e'.toTruncated ≫
      Truncated.HomotopyCategory.homMk l.toTruncated)
  have hz : Nontrivial (pointRing π (G ≫ q) z₁) := by
    obtain ⟨r, -⟩ := hp'
    exact PrimeSpectrum.nontrivial r
  obtain ⟨i, ⟨d⟩⟩ := h j z₁ e'' hz
  exact ⟨i, z₁, f, d, hp'⟩

namespace Prestack

variable {Y U : Prestack k} (G : Y.points ⟶ U.points)

/-- **The point of a smooth chart is smooth.** -/
theorem isSmoothPoint_chartPoint [Quasicategory U.points] [Quasicategory Y.points]
    (hG : G ≫ U.proj = Y.proj) {w : U.points _⦋0⦌} (hw : IsSmoothPoint U w)
    {c : (pointFibreProduct G w : SSet.{u + 1}) _⦋0⦌} (hc : IsStronglyInitial c) :
    IsSmoothPoint Y c.1.1 :=
  isSmoothPoint_of_isPullback G hG hw (isPullback_fibreProduct G _).flip hc

/-- The point of a chart maps to every point over the chart. -/
theorem nonempty_edge_chartPoint {w : U.points _⦋0⦌}
    {c : (pointFibreProduct G w : SSet.{u + 1}) _⦋0⦌} (hc : IsStronglyInitial c)
    {z : Y.points _⦋0⦌} (e : SSet.Edge w (G.app _ z)) : Nonempty (SSet.Edge c.1.1 z) := by
  obtain ⟨x, hx, -⟩ := exists_slicePointEdge_eq e
  obtain ⟨f⟩ := hc.nonempty_edge (⟨(z, x), hx.symm⟩ :
    (pointFibreProduct G w : SSet.{u + 1}) _⦋0⦌)
  exact ⟨f.map ((pointFibreProduct G w).ι ≫ fst _ _)⟩

/-- **The points of the charts cover.**  If each member of a covering family of the target is one
of the charts or has empty base change, the points of the charts cover the source. -/
theorem isJointlySurjective_chartPoints (hG : G ≫ U.proj = Y.proj) {κ : Type (u + 1)}
    {v : κ → U.points _⦋0⦌} (hv : IsJointlySurjective (animatedAlgebras.piZero k) U.proj v)
    {ι : Type (u + 1)} {w : ι → U.points _⦋0⦌}
    {c : ∀ i, (pointFibreProduct G (w i) : SSet.{u + 1}) _⦋0⦌}
    (hc : ∀ i, IsStronglyInitial (c i))
    (hrest : ∀ j, (∃ i, w i = v j) ∨ ∀ d : (pointFibreProduct G (v j) : SSet.{u + 1}) _⦋0⦌,
      Subsingleton (pointRing (animatedAlgebras.piZero k) Y.proj d.1.1)) :
    IsJointlySurjective (animatedAlgebras.piZero k) Y.proj fun i ↦ (c i).1.1 := by
  have := animatedAlgebras.quasicategory k
  refine isJointlySurjective_of_edges _ U.2 G Y.2 hG hv fun j z e hz ↦ ?_
  obtain ⟨i, hi⟩ | hj := hrest j
  · exact ⟨i, nonempty_edge_chartPoint G (hc i) (e.ofEq hi.symm rfl)⟩
  · obtain ⟨x, hx, -⟩ := exists_slicePointEdge_eq e
    exact absurd (hj ⟨(z, x), hx.symm⟩) (not_subsingleton_iff_nontrivial.2 hz)

end Prestack

end DerivedGeometry

end
