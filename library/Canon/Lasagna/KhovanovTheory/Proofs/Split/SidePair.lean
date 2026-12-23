/-
Charts of separated links side by side.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.SpaceInstance
import Canon.Lasagna.KhovanovTheory.Proofs.Split.Commutes
import Canon.Lasagna.KhovanovTheory.Proofs.Split.SideCharts
import Canon.Lemmas.Knot.Cobordism.Reverse
import Canon.Lemmas.Lasagna.GlTwo.Split.TrackUnion

/-!
# Charts of separated links side by side

Two links on the two sides of a plane have charts with tracks on these sides; the drawn records
side by side, read by a union of their diagrams, give a chart of the union of the links, in which
the product of Khovanov homology is read.

## Main definitions and results

* `Lasagna.GlTwo.SidePair`, `Lasagna.GlTwo.SidePair.exists_of_lt`: the charts, and their
  existence.
* `Lasagna.GlTwo.SidePair.mul`, `Lasagna.GlTwo.SidePair.chartEquiv_mul`: the product in them.
* `Lasagna.GlTwo.SidePair.isUnionOf_carried`: a union of cobordisms on the two sides, read
  in two pairs of charts, is a union of their readings.
-/

noncomputable section

open BarNatan Set
open scoped Manifold TensorProduct

namespace Lasagna.GlTwo

variable {L L' K K' U U' : SpaceLink}

/-- A union seen backwards is the union of the parts seen backwards. -/
theorem IsUnionOf.reverse {T : Knot.LinkCobordism U.2 U'.2} {S : Knot.LinkCobordism L.2 L'.2}
    {S' : Knot.LinkCobordism K.2 K'.2} (hT : IsUnionOf T S S') :
    IsUnionOf (U := U') (U' := U) (L := L') (L' := L) (K := K') (K' := K) T.reverse S.reverse
      S'.reverse := by
  have key : ∀ {M M' : SpaceLink} (P : Knot.LinkCobordism M.2 M'.2),
      (∀ V φ, Knot.IsPositiveChart P.carrier P.coframe V φ →
        Knot.IsPositiveChart T.carrier T.coframe V φ) →
      ∀ V φ, Knot.IsPositiveChart P.reverse.carrier P.reverse.coframe V φ →
        Knot.IsPositiveChart T.reverse.carrier T.reverse.coframe V φ := fun P hP V φ hφ => by
    have h₁ := Knot.LinkCobordism.isPositiveChart_reverse hφ
    rw [Knot.LinkCobordism.reverse_reverse] at h₁
    have h₂ := Knot.LinkCobordism.isPositiveChart_reverse (hP _ _ h₁)
    convert h₂ using 1 <;> funext q <;> simp [Function.comp, Knot.timeFlip_timeFlip]
    rfl
  refine ⟨?_, key S hT.2.1, key S' hT.2.2⟩
  ext p
  show (p.1, 1 - p.2) ∈ T.carrier ↔ _
  rw [hT.1]
  rfl

/-- Charts of two separated links with tracks on the two sides of the plane `x₀ = c`, their
drawn records side by side, and the track of the union. -/
structure SidePair (L K : SpaceLink) (h : IsSeparated L K) (c : ℝ) where
  /-- The chart on the negative side. -/
  left : Chart L
  /-- The chart on the positive side. -/
  right : Chart K
  /-- The first track stays on the negative side. -/
  left_lt : ∀ p ∈ left.track.carrier, p.1 0 < c
  /-- The second track stays on the positive side. -/
  right_gt : ∀ p ∈ right.track.carrier, c < p.1 0
  /-- The diagram of the union. -/
  diagram : OrientedTangleDiagram []
  /-- It is a union of the two diagrams. -/
  union : left.record.diagram.Union right.record.diagram diagram
  /-- The first record is drawn to the left of the second. -/
  isLeftOf : left.record.IsLeftOf right.record
  /-- The union of the tracks. -/
  joined : Knot.LinkCobordism (L.join K h).2 (left.record.beside right.record union isLeftOf).link
  /-- It is their union. -/
  isUnion : IsUnionOf (L := L) (L' := ⟨_, left.record.link⟩) (K := K)
    (K' := ⟨_, right.record.link⟩) (U := L.join K h)
    (U' := ⟨_, (left.record.beside right.record union isLeftOf).link⟩) joined left.track right.track

/-- Drawn links on the two sides of a plane are side by side. -/
theorem Chart.isLeftOf {d : Chart L} {e : Chart K} {c : ℝ}
    (hd : ∀ p ∈ d.track.carrier, p.1 0 < c) (he : ∀ p ∈ e.track.carrier, c < p.1 0) :
    d.record.IsLeftOf e.record := by
  refine ⟨c, fun i s => ?_, fun j s => ?_⟩
  · obtain ⟨x, hx, hx0⟩ := d.exists_mem_diagram i s
    exact hx0 ▸ d.mem_of_track (P := {x | x 0 < c}) hd hx
  · obtain ⟨x, hx, hx0⟩ := e.exists_mem_diagram j s
    exact hx0 ▸ e.mem_of_track (P := {x | c < x 0}) he hx

namespace SidePair

variable {h : IsSeparated L K} {c : ℝ}

/-- Charts on the two sides of any plane that separates give a pair. -/
theorem exists_of_charts (d : Chart L) (e : Chart K) (hd : ∀ p ∈ d.track.carrier, p.1 0 < c)
    (he : ∀ p ∈ e.track.carrier, c < p.1 0) :
    ∃ P : SidePair L K h c, P.left = d ∧ P.right = e := by
  obtain ⟨W, ⟨u⟩⟩ := OrientedTangleDiagram.exists_union d.record.diagram e.record.diagram
  obtain ⟨T, hT⟩ := exists_isUnionOf (L' := ⟨_, d.record.link⟩) (K' := ⟨_, e.record.link⟩)
    d.track e.track hd he h (isSeparated_ends hd he).2
  exact ⟨⟨d, e, hd, he, W, u, Chart.isLeftOf hd he, T, hT⟩, rfl, rfl⟩

/-- **A plane that separates two links has a pair of charts**, drawn beyond any two bounds. -/
theorem exists_of_lt (hL : ∀ x ∈ L.2.carrier, x 0 < c) (hK : ∀ x ∈ K.2.carrier, c < x 0) :
    Nonempty (SidePair L K h c) := by
  obtain ⟨d, hd, -⟩ := Chart.exists_lt hL c
  obtain ⟨e, he, -⟩ := Chart.exists_gt hK c
  exact ⟨(exists_of_charts d e hd he).choose⟩

variable (P : SidePair L K h c)

/-- The chart of the union. -/
def chart : Chart (L.join K h) :=
  ⟨P.left.record.beside P.right.record P.union P.isLeftOf, P.joined,
    P.isUnion.isTrack P.left.isTrack' P.right.isTrack'
      (disjoint_left.2 fun p hp hp' => lt_asymm (P.left_lt p hp) (P.right_gt p hp'))⟩

section Product

variable (so : StateOrders) (k : Type) [Field k] [Module.Flat ℤ k] {a b n : ℤ}

/-- The product of the classes of two separated links, read in a pair of charts. -/
def mul (hn : a + b = n) :
    (khovanovSpace so k).space L a →ₗ[k] (khovanovSpace so k).space K b →ₗ[k]
      (khovanovSpace so k).space (L.join K h) n :=
  ((khProduct so k P.union a b n hn).compl₁₂ (chartEquiv so k P.left a).toLinearMap
    (chartEquiv so k P.right b).toLinearMap).compr₂ (chartEquiv so k P.chart n).symm.toLinearMap

/-- In the charts it is the product along the union. -/
theorem chartEquiv_mul (hn : a + b = n) (x : (khovanovSpace so k).space L a)
    (y : (khovanovSpace so k).space K b) :
    chartEquiv so k P.chart n (P.mul so k hn x y) =
      khProduct so k P.union a b n hn (chartEquiv so k P.left a x) (chartEquiv so k P.right b y) :=
  (chartEquiv so k P.chart n).apply_symm_apply _

/-- Quantum degrees add. -/
theorem mul_mem_part (hn : a + b = n) (i j : ℤ) {x : (khovanovSpace so k).space L a}
    {y : (khovanovSpace so k).space K b} (hx : x ∈ (khovanovSpace so k).part L a i)
    (hy : y ∈ (khovanovSpace so k).part K b j) :
    P.mul so k hn x y ∈ (khovanovSpace so k).part (L.join K h) n (i + j) := by
  have h' := (map_chartEquiv_part so k P.chart n (i + j)).ge (khProduct_mem_khPart so k P.union
    a b n hn i j _ ((map_chartEquiv_part so k P.left a i).le ⟨x, hx, rfl⟩)
    _ ((map_chartEquiv_part so k P.right b j).le ⟨y, hy, rfl⟩))
  obtain ⟨z, hz, he⟩ := h'
  exact (chartEquiv so k P.chart n).injective (he.trans (P.chartEquiv_mul so k hn x y).symm) ▸ hz

/-- **Künneth** in a pair of charts. -/
theorem bijective_mul [CharZero k] (n : ℤ) : Function.Bijective
    (DirectSum.toModule k ℤ ((khovanovSpace so k).space (L.join K h) n) fun a =>
      TensorProduct.lift (P.mul so k (add_sub_cancel a n)) :
      (DirectSum ℤ fun a => (khovanovSpace so k).space L a ⊗[k]
        (khovanovSpace so k).space K (n - a)) →ₗ[k] (khovanovSpace so k).space (L.join K h) n) := by
  let E := DirectSum.congrLinearEquiv (R := k) fun a : ℤ =>
    TensorProduct.congr (chartEquiv so k P.left a) (chartEquiv so k P.right (n - a))
  refine (Function.Bijective.of_comp_iff' (chartEquiv so k P.chart n).bijective _).1 ?_
  refine (congrArg Function.Bijective ?_).mp ((bijective_khProduct so k P.union n).comp E.bijective)
  refine funext fun d => ?_
  show ((DirectSum.toModule k ℤ _ fun a => TensorProduct.lift _) ∘ₗ E.toLinearMap) d =
    ((chartEquiv so k P.chart n).toLinearMap ∘ₗ _) d
  refine LinearMap.congr_fun (DirectSum.linearMap_ext k fun a => TensorProduct.ext' fun x y => ?_) d
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, E, DirectSum.toModule_lof,
    TensorProduct.lift.tmul, chartEquiv_mul]
  rw [DirectSum.coe_congrLinearEquiv]
  erw [DirectSum.lmap_lof]
  simp only [LinearEquiv.coe_coe, TensorProduct.congr_tmul, DirectSum.toModule_lof]
  exact TensorProduct.lift.tmul _ _

end Product

/-- **Cobordisms on the two sides, read in charts**: the reading of their union is the union of
their readings, on the two sides. -/
theorem isUnionOf_carried {h' : IsSeparated L' K'} (P' : SidePair L' K' h' c)
    {S : Knot.LinkCobordism L.2 L'.2} {S' : Knot.LinkCobordism K.2 K'.2}
    {T : Knot.LinkCobordism (L.join K h).2 (L'.join K' h').2} (hS : ∀ p ∈ S.carrier, p.1 0 < c)
    (hS' : ∀ p ∈ S'.carrier, c < p.1 0) (hT : IsUnionOf T S S') :
    (∀ p ∈ (P.left.carried P'.left S).carrier, p.1 0 < c) ∧
    (∀ p ∈ (P.right.carried P'.right S').carrier, c < p.1 0) ∧
    IsUnionOf (L := ⟨_, P.left.record.link⟩) (L' := ⟨_, P'.left.record.link⟩)
      (K := ⟨_, P.right.record.link⟩) (K' := ⟨_, P'.right.record.link⟩)
      (U := ⟨_, P.chart.record.link⟩) (U' := ⟨_, P'.chart.record.link⟩)
      (P.chart.carried P'.chart T) (P.left.carried P'.left S) (P.right.carried P'.right S') := by
  have hs : ∀ p ∈ (S.stack P'.left.track).carrier, p.1 0 < c := fun p hp =>
    hp.elim (fun h₁ => (hS _ h₁.2 :)) fun h₁ => (P'.left_lt _ h₁.2 :)
  have hs' : ∀ p ∈ (S'.stack P'.right.track).carrier, c < p.1 0 := fun p hp =>
    hp.elim (fun h₁ => (hS' _ h₁.2 :)) fun h₁ => (P'.right_gt _ h₁.2 :)
  have hr : ∀ p ∈ P.left.track.reverse.carrier, p.1 0 < c := fun p hp =>
    P.left_lt (p.1, 1 - p.2) hp
  have hr' : ∀ p ∈ P.right.track.reverse.carrier, c < p.1 0 := fun p hp =>
    P.right_gt (p.1, 1 - p.2) hp
  refine ⟨fun p hp => hp.elim (fun h₁ => (hr _ h₁.2 :)) fun h₁ => (hs _ h₁.2 :),
    fun p hp => hp.elim (fun h₁ => (hr' _ h₁.2 :)) fun h₁ => (hs' _ h₁.2 :), ?_⟩
  exact IsUnionOf.stack hr hs hr' hs' P.isUnion.reverse (hT.stack hS P'.left_lt hS' P'.right_gt
    P'.isUnion)

end SidePair

end Lasagna.GlTwo

end
