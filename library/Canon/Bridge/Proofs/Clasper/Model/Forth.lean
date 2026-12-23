/-
A clasper of the other part of the library from an atlas of star charts and maps of the models.
-/
import Canon.Bridge.Proofs.Clasper.Model.ForthData
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Clasper.EdgeTree
import Canon.Lemmas.Clasper.HexSurgery
import Canon.Lemmas.Clasper.PairOfPants
import Canon.Lemmas.Clasper.TreeCount
import Canon.Lemmas.Clasper.TreeSurgery.SupportedIsotopy
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SplitPieces
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.YGraphClasper
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation

/-!
# Claspers of the other part of the library from atlases of star charts

The maps of `Clasper.ForthModel`, squeezed onto the whole domains of the models and followed by the
star charts, are the charts of a graph clasper of the other part of the library with the same incidences.

## Main definitions and results

* `Clasper.IsAtlas.toOtherClasper`: the clasper.
* `Clasper.IsAtlas.halfEdgeImage_toOtherClasper`: its half edges in the star charts.
* `Clasper.IsAtlas.toOtherClasper_isFor`: it is a clasper for the set the atlas avoids.
-/

open Set Function Module Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

open Canon (standardOrientation)
open Canon.Clasper (Constituent IsPositiveEmbeddingOn edgeRegion edgeTurn joinMap joint)

/-- A subset of the region of a leaf, turned to an end, lies in the region. -/
theorem turn_image_subset_region {k : Constituent} (j : Fin k.numEnds)
    {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : S ⊆ Constituent.leaf.region) : k.turn j '' S ⊆ k.region := by
  have h0 : ∀ p : (EuclideanSpace ℝ (Fin 3)), Canon.Clasper.nodeTurn 0 p = p := fun p => by
    ext i; simp [Canon.Clasper.nodeTurn]
  cases k
  · exact (image_mono (hS.trans inter_subset_left)).trans
      (subset_iUnion (fun i => Canon.Clasper.nodeTurn i '' Canon.Clasper.slab) j)
  all_goals
    have hj : Fin.castLE (Constituent.numEnds_le _) j = 0 := by
      obtain ⟨i, hi⟩ := j
      have : i = 0 := Nat.lt_one_iff.1 hi
      subst this; rfl
    rintro _ ⟨p, hp, rfl⟩
    simp only [Constituent.turn, hj, h0]
  exacts [hS hp, (hS hp).1]

/-- A subset of a box, turned into an edge, lies in the region of the edge. -/
theorem edgeTurn_image_subset_edgeRegion (b : Bool) {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : S ⊆ Canon.Clasper.slab) :
    edgeTurn b '' S ⊆ edgeRegion :=
  (image_mono hS).trans (subset_iUnion (fun b => edgeTurn b '' Canon.Clasper.slab) b)

/-- Both changes to the coordinates of an end keep the box of the band. -/
theorem endFlip_mem_stdOverlap (b tw : Bool) {q : ℝ × ℂ} (hq : q ∈ stdOverlap) :
    endFlip b tw q ∈ stdOverlap := by
  cases b
  exacts [hq, stdOverlap_stdFlip_mem tw hq]

namespace ForthModel

variable (S : ForthModel)

/-- The squeeze of the domain of a model at a constituent into the source of its map. -/
def squeeze (k : Constituent) : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)) :=
  (k.exists_squeeze (S.isOpen_source k) (S.region_subset k)).choose

theorem squeeze_spec (k : Constituent) :
    IsPositiveEmbeddingOn (standardOrientation 3) k.domain (S.squeeze k) ∧
      (∀ p ∈ k.domain, S.squeeze k p ∈ S.source k) ∧ ∀ p ∈ k.region, S.squeeze k p = p :=
  (k.exists_squeeze (S.isOpen_source k) (S.region_subset k)).choose_spec

/-- The squeeze of space into the source of the map at an edge. -/
def edgeSqueeze : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)) :=
  (Canon.Clasper.exists_squeeze_edge S.isOpen_edgeSource S.edgeRegion_subset).choose

theorem edgeSqueeze_spec :
    IsPositiveEmbeddingOn (standardOrientation 3) univ S.edgeSqueeze ∧
      (∀ p, S.edgeSqueeze p ∈ S.edgeSource) ∧ ∀ p ∈ edgeRegion, S.edgeSqueeze p = p :=
  (Canon.Clasper.exists_squeeze_edge S.isOpen_edgeSource S.edgeRegion_subset).choose_spec

end ForthModel

namespace IsAtlas

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {γ : Set M}
  {nl nd nn ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- The point of the box of a band seen in the chart at the first end of the edge. -/
def bandChart (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool)
    (χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M) (e : Fin ne) (q : ℝ × ℂ) : M :=
  χ (endConstituent (ends.symm (e, false))) (slotRot (endSlot (ends.symm (e, false))) q)

/-- A rotated point of the box of a band lies in the chart domain of the constituent. -/
theorem slotRot_mem_chartDomain_of_mem_stdOverlap (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3)
    {q : ℝ × ℂ} (hq : q ∈ stdOverlap) :
    slotRot (endSlot x) q ∈ chartDomain (endConstituent x) :=
  slotRot_endSlot_mem_chartDomain_of_mem_leafDomain x (stdOverlap_subset_leafDomain hq)

/-- Points in near halves of boxes have the same image only if they are equal. -/
theorem eq_of_re_lt (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {c c' : Fin nl ⊕ Fin nd ⊕ Fin nn} {p p' : ℝ × ℂ}
    (hp : p ∈ chartDomain c) (hp' : p' ∈ chartDomain c')
    (hre : ∀ (j : Fin 3), ∀ q ∈ stdOverlap, p = slotRot j q → q.2.re < 13 / 5)
    (hre' : ∀ (j : Fin 3), ∀ q ∈ stdOverlap, p' = slotRot j q → q.2.re < 13 / 5)
    (he : χ c p = χ c' p') : c = c' ∧ p = p' := by
  rcases (h.2.2.2.2.2.2.1 c c' p p' hp hp').1 he with
    h0 | ⟨x, y, -, -, -, -, q, hq, e1, e2⟩
  · exact h0
  have h1 := hre _ q hq e1
  have h2 := hre' _ _ (stdOverlap_stdFlip_mem _ hq) e2
  revert h2
  cases twist (ends x).1 <;> intro h2 <;> simp [stdFlip] at h2 <;> linarith

/-- The chart at either end of an edge on the box of the band. -/
theorem chart_endFlip (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) {q : ℝ × ℂ} (hq : q ∈ stdOverlap) :
    χ (endConstituent x) (slotRot (endSlot x) (endFlip (ends x).2 (twist (ends x).1) q)) =
      bandChart ends χ (ends x).1 q := by
  rcases hb : (ends x).2 with _ | _
  · have : ends.symm ((ends x).1, false) = x := by rw [← hb, Prod.mk.eta, Equiv.symm_apply_apply]
    simp [bandChart, endFlip, this]
  · set x₀ := ends.symm ((ends x).1, false) with hx₀
    have hne : x₀ ≠ x := fun e => by
      have := congrArg (fun z => (ends z).2) e
      simp [hx₀, hb] at this
    have he : (ends x₀).1 = (ends x).1 := by simp [hx₀]
    refine ((h.2.2.2.2.2.2.1 _ _ _ _ (slotRot_mem_chartDomain_of_mem_stdOverlap x₀ hq)
      (slotRot_mem_chartDomain_of_mem_stdOverlap x
        (endFlip_mem_stdOverlap true _ hq))).2 (Or.inr ?_)).symm
    exact ⟨x₀, x, hne, he, rfl, rfl, q, hq, rfl, by rw [he]; rfl⟩

/-- A point with the image of a point of a band is that point seen from one of the ends. -/
theorem exists_of_eq_bandChart (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {p q : ℝ × ℂ} {e : Fin ne} (hp : p ∈ chartDomain c)
    (hq : q ∈ stdOverlap) (he : χ c p = bandChart ends χ e q) :
    ∃ x, endConstituent x = c ∧ (ends x).1 = e ∧
      p = slotRot (endSlot x) (endFlip (ends x).2 (twist e) q) := by
  set x₀ := ends.symm (e, false) with hx₀
  have hx₀e : ends x₀ = (e, false) := ends.apply_symm_apply _
  rcases (h.2.2.2.2.2.2.1 _ _ _ _ hp (slotRot_mem_chartDomain_of_mem_stdOverlap x₀ hq)).1 he with
    ⟨rfl, rfl⟩ | ⟨x, y, hxy, hee, hx, hy, q', hq', rfl, e2⟩
  · exact ⟨x₀, rfl, by rw [hx₀e], by simp [hx₀e, endFlip]⟩
  · have hs := slot_eq_of_slotRot_eq hq (stdOverlap_stdFlip_mem _ hq') e2
    obtain rfl : y = x₀ := eq_of_endConstituent_eq_of_endSlot_eq hy hs.symm
    have hxe : (ends x).1 = e := by rw [hee, hx₀e]
    have hb : (ends x).2 = true := by
      by_contra hb
      exact hxy (ends.injective (Prod.ext (by rw [hxe, hx₀e]) (by simpa [hx₀e] using hb)))
    refine ⟨x, hx, hxe, ?_⟩
    rw [hb, slotRot_injective _ e2, hxe]
    exact congrArg _ (stdFlip_stdFlip _ _).symm

/-- Points of bands have the same image only if they are equal. -/
theorem bandChart_inj (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {e e' : Fin ne}
    {q q' : ℝ × ℂ} (hq : q ∈ stdOverlap) (hq' : q' ∈ stdOverlap)
    (he : bandChart ends χ e q = bandChart ends χ e' q') : e = e' ∧ q = q' := by
  obtain ⟨x, hx, hxe, hpe⟩ := h.exists_of_eq_bandChart
    (slotRot_mem_chartDomain_of_mem_stdOverlap _ hq) hq' he
  have hs := slot_eq_of_slotRot_eq hq (endFlip_mem_stdOverlap _ _ hq') hpe
  obtain rfl := eq_of_endConstituent_eq_of_endSlot_eq hx hs.symm
  simp only [Equiv.apply_symm_apply] at hxe hpe
  exact ⟨hxe, slotRot_injective _ hpe⟩

/-- A chart follows a positive map into its domain, injectively, to a positive embedding. -/
theorem isPositiveEmbeddingOn_comp (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (c : Fin nl ⊕ Fin nd ⊕ Fin nn) {f : (EuclideanSpace ℝ (Fin 3)) → ℝ × ℂ}
        {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsOpen W)
    (hm : MapsTo f W (chartDomain c)) (hf : ContDiffOn ℝ ∞ f W) (hinj : InjOn (χ c ∘ f) W)
    (hpos : ∀ p ∈ W, (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex) f p) :
    IsPositiveEmbeddingOn o.toOther W (χ c ∘ f) := by
  have hsm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (χ c ∘ f) W := (h.1 c).comp hf.contMDiffOn hm
  have hp : ∀ p ∈ W, (Manifold.Orientation.euclidean 3).PreservesAt o (χ c ∘ f) p := fun p hp =>
    Manifold.Orientation.PreservesAt.comp (h.2.1 c _ (hm hp)).2 (hpos p hp)
      (((h.1 c).contMDiffAt ((isOpen_chartDomain c).mem_nhds (hm hp))).mdifferentiableAt (by simp))
      ((hf.contMDiffOn.contMDiffAt (hW.mem_nhds hp)).mdifferentiableAt (by simp))
  have hbij : ∀ p ∈ W, Bijective (mfderiv (𝓡 3) (𝓡 3) (χ c ∘ f) p) := fun p hpW => by
    obtain ⟨A, hA, -⟩ := hp p hpW
    have e : ⇑(mfderiv (𝓡 3) (𝓡 3) (χ c ∘ f) p) = A := funext fun v => (hA v).symm
    exact e ▸ A.bijective
  refine ⟨?_, hsm, finrank_euclideanSpace_fin, fun p hpW =>
    Canon.isPositiveFrame_differential_single ?_⟩
  · refine IsOpenEmbedding.of_continuous_injective_isOpenMap hsm.continuousOn.domRestrict
      hinj.injective (fun U hU => ?_)
    have hUW : IsOpen ((↑) '' U : Set (EuclideanSpace ℝ (Fin 3))) :=
        hW.isOpenEmbedding_subtypeVal.isOpenMap U hU
    have hsub : ((↑) '' U : Set (EuclideanSpace ℝ (Fin 3))) ⊆ W := Subtype.coe_image_subset W U
    rw [show W.domRestrict (χ c ∘ f) '' U = (χ c ∘ f) '' ((↑) '' U) by rw [image_image]; rfl]
    exact (SupportedIsotopy.isOpen_image_of_bijective_mfderiv hUW
      (fun p _ => BoundarylessManifold.isInteriorPoint) (hsm.mono hsub)
      fun p hpU => hbij p (hsub hpU)).1
  · have := ((Manifold.Orientation.euclidean 3).preservesAt_iff_other o (χ c ∘ f) p).1 (hp p hpW)
    rw [← Manifold.Orientation.toOther_euclidean]
    exact this

variable (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (S : ForthModel)

/-- The map at a constituent lands in its chart domain. -/
theorem chart_mem_chartDomain (c : Fin nl ⊕ Fin nd ⊕ Fin nn) {p : (EuclideanSpace ℝ (Fin 3))}
    (hp : p ∈ S.source (kindOf c)) : S.chart (kindOf c) p ∈ chartDomain c :=
  starDomain_kindOf c ▸ S.mapsTo_chart _ hp

include h in
/-- The charts of the models at constituents are injective and have disjoint images. -/
theorem eq_of_chart_eq {c c' : Fin nl ⊕ Fin nd ⊕ Fin nn} {p p' : (EuclideanSpace ℝ (Fin 3))}
    (hp : p ∈ S.source (kindOf c)) (hp' : p' ∈ S.source (kindOf c'))
    (he : χ c (S.chart (kindOf c) p) = χ c' (S.chart (kindOf c') p')) :
    c = c' ∧ S.chart (kindOf c) p = S.chart (kindOf c') p' :=
  h.eq_of_re_lt (chart_mem_chartDomain S c hp) (chart_mem_chartDomain S c' hp')
    (fun j q hq e => S.re_lt _ _ hp j q hq e) (fun j q hq e => S.re_lt _ _ hp' j q hq e) he

include h in
theorem isPositiveEmbeddingOn_constituent (c : Fin nl ⊕ Fin nd ⊕ Fin nn) :
    IsPositiveEmbeddingOn o.toOther (S.source (kindOf c))
      (χ c ∘ S.chart (kindOf c)) :=
  h.isPositiveEmbeddingOn_comp c (S.isOpen_source _) (fun _ => chart_mem_chartDomain S c)
    (S.contDiffOn_chart _)
    (fun _ hp _ hp' he => S.injOn_chart _ hp hp' (h.eq_of_chart_eq S hp hp' he).2)
    (S.preservesAt_chart _)

include h in
theorem isPositiveEmbeddingOn_edge (e : Fin ne) :
    IsPositiveEmbeddingOn o.toOther S.edgeSource (bandChart ends χ e ∘ S.edge (twist e)) := by
  have hj := contDiff_slotRot (endSlot (ends.symm (e, false)))
  refine h.isPositiveEmbeddingOn_comp (endConstituent (ends.symm (e, false)))
    (f := slotRot (endSlot (ends.symm (e, false))) ∘ S.edge (twist e)) S.isOpen_edgeSource
    (fun p hp => slotRot_mem_chartDomain_of_mem_stdOverlap _ (S.mapsTo_edge _ hp))
    (hj.comp_contDiffOn (S.contDiffOn_edge _))
    (fun p hp p' hp' he => S.injOn_edge _ hp hp'
      (h.bandChart_inj (S.mapsTo_edge _ hp) (S.mapsTo_edge _ hp') he).2) fun p hp => ?_
  exact Manifold.Orientation.PreservesAt.comp (preservesAt_slotRot _ _) (S.preservesAt_edge _ p hp)
    (hj.contMDiff.mdifferentiableAt (by simp))
    (((S.contDiffOn_edge _).contMDiffOn.contMDiffAt
      (S.isOpen_edgeSource.mem_nhds hp)).mdifferentiableAt (by simp))

/-- The graph clasper of the other part of the library given by an atlas of star charts and maps of the
models. -/
def toOtherClasper : Canon.GraphClasper o.toOther where
  numConstituents := nl + (nd + nn)
  numEdges := ne
  kind v := kindOf (constituentEquiv nl nd nn v)
  endEquiv := (placeEquiv nl nd nn).trans ends
  constituentChart v := χ (constituentEquiv nl nd nn v) ∘
    S.chart (kindOf (constituentEquiv nl nd nn v)) ∘
      S.squeeze (kindOf (constituentEquiv nl nd nn v))
  edgeChart e := bandChart ends χ e ∘ S.edge (twist e) ∘ S.edgeSqueeze
  constituentChart_isPositiveEmbeddingOn v := (S.squeeze_spec _).1.comp_on
    (Constituent.isOpen_chartDomain _) (S.isOpen_source _) (S.squeeze_spec _).2.1
    (h.isPositiveEmbeddingOn_constituent S _)
  edgeChart_isPositiveEmbeddingOn e := S.edgeSqueeze_spec.1.comp_on
    isOpen_univ S.isOpen_edgeSource (fun p _ => S.edgeSqueeze_spec.2.1 p)
    (h.isPositiveEmbeddingOn_edge S e)
  constituents_disjoint := fun v w hvw => by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', he⟩
    simp only [comp_apply, (S.squeeze_spec _).2.2 _ hp, (S.squeeze_spec _).2.2 _ hp'] at he
    exact hvw ((constituentEquiv nl nd nn).injective (h.eq_of_chart_eq S
      (S.region_subset _ hp') (S.region_subset _ hp) he).1.symm)
  edges_disjoint := fun e f hef => by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', he⟩
    simp only [comp_apply, S.edgeSqueeze_spec.2.2 _ hp, S.edgeSqueeze_spec.2.2 _ hp'] at he
    exact hef (h.bandChart_inj (S.mapsTo_edge _ (S.edgeRegion_subset hp'))
      (S.mapsTo_edge _ (S.edgeRegion_subset hp)) he).1.symm
  joined x := by
    obtain ⟨v, j⟩ := x
    obtain ⟨s, hs⟩ := S.joined _ j (ends (endPlace (constituentEquiv nl nd nn v) j)).2
      (twist (ends (endPlace (constituentEquiv nl nd nn v) j)).1)
    refine ⟨s, fun p hp => ?_⟩
    have h4 : ∀ p ∈ joint, p ∈ Constituent.leaf.region := fun p hp =>
      ⟨⟨⟨by linarith [hp.1.1], hp.1.2⟩, hp.2⟩,
        show (1 / 4 : ℝ) ≤ _ by nlinarith [sq_nonneg (p 1), hp.1.1]⟩
    have hr : edgeTurn (ends (endPlace (constituentEquiv nl nd nn v) j)).2 (joinMap s p) ∈
        edgeRegion :=
      edgeTurn_image_subset_edgeRegion _ (fun p hp => (h4 p hp).1)
        (mem_image_of_mem _ (Canon.Clasper.joinMap_mem_joint s hp))
    show χ _ (S.chart _ (S.squeeze _ _)) = bandChart ends χ
      (ends (endPlace (constituentEquiv nl nd nn v) j)).1 (S.edge
      (twist (ends (endPlace (constituentEquiv nl nd nn v) j)).1) (S.edgeSqueeze
        (edgeTurn (ends (endPlace (constituentEquiv nl nd nn v) j)).2 (joinMap s p))))
    rw [S.edgeSqueeze_spec.2.2 _ hr,
      (S.squeeze_spec _).2.2 _ (turn_image_subset_region j h4 (mem_image_of_mem _ hp)), hs p hp,
      ← h.chart_endFlip _ (S.mapsTo_edge _ (S.edgeRegion_subset hr)), endConstituent_endPlace,
      endSlot_endPlace]
  inter_subset v e := by
    rintro _ ⟨⟨p, hp, rfl⟩, r, hr, he⟩
    simp only [comp_apply, (S.squeeze_spec _).2.2 _ hp, S.edgeSqueeze_spec.2.2 _ hr] at he
    obtain ⟨x, hx, hxe, hpe⟩ := h.exists_of_eq_bandChart
      (chart_mem_chartDomain S _ (S.region_subset _ hp))
      (S.mapsTo_edge _ (S.edgeRegion_subset hr)) he.symm
    obtain ⟨⟨w, j⟩, rfl⟩ := (placeEquiv nl nd nn).surjective x
    simp only [placeEquiv_apply, endConstituent_endPlace] at hx
    obtain rfl := (constituentEquiv nl nd nn).injective hx
    simp only [placeEquiv_apply, endSlot_endPlace] at hpe hxe
    exact mem_iUnion₂.2 ⟨j, hxe, mem_image_of_mem _ (S.mem_joint _ j _ _ p hp r hr hpe)⟩

/-- The constituents of the clasper on their regions. -/
theorem image_toOtherClasper_constituent (v : Fin (nl + (nd + nn)))
    {T : Set (EuclideanSpace ℝ (Fin 3))}
    (hT : T ⊆ (kindOf (constituentEquiv nl nd nn v)).region) :
    (h.toOtherClasper S).constituentChart v '' T = χ (constituentEquiv nl nd nn v) ''
      (S.chart (kindOf (constituentEquiv nl nd nn v)) '' T) := by
  rw [image_image]
  exact image_congr fun p hp => by
    show χ _ (S.chart _ (S.squeeze _ p)) = _
    rw [(S.squeeze_spec _).2.2 _ (hT hp)]

/-- The edges of the clasper on their regions. -/
theorem image_toOtherClasper_edge (e : Fin ne) {T : Set (EuclideanSpace ℝ (Fin 3))}
    (hT : T ⊆ edgeRegion) :
    (h.toOtherClasper S).edgeChart e '' T = bandChart ends χ e '' (S.edge (twist e) '' T) := by
  rw [image_image]
  exact image_congr fun p hp => by
    show bandChart ends χ e (S.edge (twist e) (S.edgeSqueeze p)) = _
    rw [S.edgeSqueeze_spec.2.2 _ (hT hp)]

/-- Half an edge of the clasper in the star chart of the constituent at its end. -/
theorem halfEdgeImage_toOtherClasper (v : Fin (nl + (nd + nn)))
    (j : Fin (kindOf (constituentEquiv nl nd nn v)).numEnds) {T : Set (EuclideanSpace ℝ (Fin 3))}
    (hT : T ⊆ Constituent.leaf.region) :
    let c := constituentEquiv nl nd nn v
    let i := ends (endPlace c j)
    (h.toOtherClasper S).halfEdgeImage i T = χ c '' (S.chart (kindOf c) ''
      ((kindOf c).turn j '' T) ∪ slotRot (endSlotOf (kindOf c) j) ''
        (endFlip i.2 (twist i.1) '' (S.edge (twist i.1) '' (edgeTurn i.2 '' T)))) := by
  intro c i
  have hsymm : (h.toOtherClasper S).endEquiv.symm i = ⟨v, j⟩ :=
    (h.toOtherClasper S).endEquiv.symm_apply_apply ⟨v, j⟩
  have hE := edgeTurn_image_subset_edgeRegion i.2 (hT.trans inter_subset_left)
  unfold Canon.GraphClasper.halfEdgeImage
  rw [hsymm, image_union]
  refine congrArg₂ (· ∪ ·)
    (h.image_toOtherClasper_constituent S v (turn_image_subset_region j hT)) ?_
  rw [h.image_toOtherClasper_edge S i.1 hE]
  simp only [image_image]
  refine image_congr fun p hp => ?_
  have hq := S.mapsTo_edge (twist i.1) (S.edgeRegion_subset (hE (mem_image_of_mem _ hp)))
  rw [← h.chart_endFlip (endPlace c j) hq, endConstituent_endPlace, endSlot_endPlace]

/-- The region of the clasper lies in the neighbourhood covered by the atlas. -/
theorem region_toOtherClasper_subset :
    (h.toOtherClasper S).region ⊆ ⋃ c, χ c '' chartDomain c := by
  rintro x (hx | hx)
  · obtain ⟨v, hv⟩ := mem_iUnion.1 hx
    replace hv : x ∈ (h.toOtherClasper S).constituentChart v ''
      (kindOf (constituentEquiv nl nd nn v)).region := hv
    rw [h.image_toOtherClasper_constituent S v subset_rfl] at hv
    obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hv
    exact mem_iUnion.2 ⟨_, mem_image_of_mem _ (chart_mem_chartDomain S _ (S.region_subset _ hp))⟩
  · obtain ⟨e, he⟩ := mem_iUnion.1 hx
    rw [h.image_toOtherClasper_edge S e subset_rfl] at he
    obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := he
    exact mem_iUnion.2 ⟨_, mem_image_of_mem _
      (slotRot_mem_chartDomain_of_mem_stdOverlap _ (S.mapsTo_edge _ (S.edgeRegion_subset hp)))⟩

/-- Adjacent constituents of the clasper are incident in the atlas. -/
theorem adjacent_toOtherClasper_iff (v w : Fin (nl + (nd + nn))) :
    (h.toOtherClasper S).Adjacent v w ↔
      ∃ x y, endConstituent x = constituentEquiv nl nd nn v ∧
        endConstituent y = constituentEquiv nl nd nn w ∧ (ends x).1 = (ends y).1 := by
  constructor
  · rintro ⟨i, j, hij⟩
    exact ⟨endPlace _ i, endPlace _ j, endConstituent_endPlace _ _, endConstituent_endPlace _ _,
      hij⟩
  · rintro ⟨x, y, hx, hy, hxy⟩
    obtain ⟨⟨v', i⟩, rfl⟩ := (placeEquiv nl nd nn).surjective x
    obtain ⟨⟨w', j⟩, rfl⟩ := (placeEquiv nl nd nn).surjective y
    simp only [placeEquiv_apply, endConstituent_endPlace] at hx hy
    obtain rfl := (constituentEquiv nl nd nn).injective hx
    obtain rfl := (constituentEquiv nl nd nn).injective hy
    exact ⟨i, j, hxy⟩

/-- The clasper meets the set avoided by the atlas at its disk-leaves only, transversally. -/
theorem exists_diskLeafMeets_toOtherClasper (v : Fin (nl + (nd + nn))) (d : Fin nd)
    (hv : constituentEquiv nl nd nn v = Sum.inr (Sum.inl d)) :
    ∃ (F : Finset ℂ) (P : Finset (ℝ × ℝ)), P.card = F.card ∧
      (h.toOtherClasper S).DiskLeafMeets γ v P ∧ (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, χ (Sum.inr (Sum.inl d)) p ∈ γ ↔ p.2 ∈ F := by
  classical
  obtain ⟨F, hF, hγ⟩ := h.2.2.2.2.2.2.2.2.2 d
  have hb : ∀ ζ ∈ F, ∃ a ∈ Ioo (-1 / 2 : ℝ) 4 ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2), S.leafPlane a = ζ :=
    fun ζ hζ => S.ball_subset (mem_ball_zero_iff.2 (hF ζ hζ))
  choose g hg hge using hb
  refine ⟨F, F.attach.image fun ζ => g ζ.1 ζ.2, ?_, ⟨fun a ha => ?_, fun p hp => ?_⟩, hF, hγ⟩
  · rw [Finset.card_image_of_injective _ fun a b hab => Subtype.ext (by
      rw [← hge a.1 a.2, ← hge b.1 b.2]; exact congrArg S.leafPlane hab), Finset.card_attach]
  · obtain ⟨ζ, -, rfl⟩ := Finset.mem_image.1 ha
    exact hg ζ.1 ζ.2
  · have hk : kindOf (constituentEquiv nl nd nn v) = Constituent.diskLeaf := by
      rw [hv]; rfl
    show χ _ (S.chart _ (S.squeeze _ p)) ∈ γ ↔ _
    rw [(S.squeeze_spec _).2.2 _ (by rw [hk]; exact hp), hk, hv,
      hγ _ (S.mapsTo_chart _ (S.region_subset .diskLeaf hp)), S.vertical p hp]
    constructor
    · intro hm
      refine Finset.mem_image.2 ⟨⟨_, hm⟩, Finset.mem_attach _ _, ?_⟩
      obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hg _ hm
      exact S.injOn_leafPlane ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
        ⟨hp.1, hp.2.1⟩ (hge _ hm)
    · intro hm
      obtain ⟨ζ, -, hζ⟩ := Finset.mem_image.1 hm
      rw [← hζ, hge]
      exact ζ.2

/-- The clasper is one for the set avoided by the atlas. -/
theorem toOtherClasper_isFor : (h.toOtherClasper S).IsFor γ := by
  refine ⟨fun e => disjoint_left.2 ?_, fun v => ⟨fun hk => ?_, fun hk => disjoint_left.2 ?_⟩⟩
  · intro x hx
    rw [h.image_toOtherClasper_edge S e subset_rfl] at hx
    obtain ⟨_, ⟨r, hr, rfl⟩, rfl⟩ := hx
    set q := S.edge (twist e) r
    have hq : q ∈ stdOverlap := S.mapsTo_edge _ (S.edgeRegion_subset hr)
    show χ (endConstituent (ends.symm (e, false))) (slotRot (endSlot (ends.symm (e, false))) q) ∉ γ
    generalize ends.symm (e, false) = x₀
    have hd := slotRot_mem_chartDomain_of_mem_stdOverlap x₀ hq
    rcases x₀ with l | d | ⟨u, i⟩
    · exact h.2.2.2.2.2.2.2.1 l _ hd
    · obtain ⟨F, hF, hγ⟩ := h.2.2.2.2.2.2.2.2.2 d
      intro hm
      have h1 := hF _ ((hγ _ hd).1 hm)
      simp only [endSlot, Sum.elim_inr, Sum.elim_inl, slotRot_zero] at h1
      linarith [Complex.re_le_norm q.2, hq.2.1]
    · exact h.2.2.2.2.2.2.2.2.1 u _ hd
  · rcases hv : constituentEquiv nl nd nn v with l | d | u
    · simp [toOtherClasper, kindOf, hv] at hk
    · obtain ⟨-, P, -, hP, -⟩ := h.exists_diskLeafMeets_toOtherClasper S v d hv
      exact ⟨P, hP⟩
    · simp [toOtherClasper, kindOf, hv] at hk
  · intro x hx
    replace hx : x ∈ (h.toOtherClasper S).constituentChart v ''
      (kindOf (constituentEquiv nl nd nn v)).region := hx
    rw [h.image_toOtherClasper_constituent S v subset_rfl] at hx
    obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hx
    have hd := chart_mem_chartDomain S (constituentEquiv nl nd nn v) (S.region_subset _ hp)
    change kindOf (constituentEquiv nl nd nn v) ≠ _ at hk
    generalize S.chart _ p = q at hd ⊢
    revert hk hd
    rcases constituentEquiv nl nd nn v with l | d | u <;> intro hk hd
    · exact h.2.2.2.2.2.2.2.1 l _ hd
    · exact absurd rfl hk
    · exact h.2.2.2.2.2.2.2.2.1 u _ hd

/-- The clasper is simple for a set that meets each disk-leaf in one point. -/
theorem toOtherClasper_isSimpleFor (hs : ∀ d, ∃ a, diskLeaf d ∩ γ = {a}) :
    (h.toOtherClasper S).IsSimpleFor γ := by
  refine ⟨h.toOtherClasper_isFor S, fun v hk => ?_⟩
  rcases hv : constituentEquiv nl nd nn v with l | d | u
  · simp [toOtherClasper, kindOf, hv] at hk
  · obtain ⟨F, P, hPF, hP, hF, hγ⟩ := h.exists_diskLeafMeets_toOtherClasper S v d hv
    refine ⟨P, hP, hPF.trans ?_⟩
    obtain ⟨a, ha⟩ := hs d
    have hdisc : ∀ ζ : ℂ, ‖ζ‖ < 1 / 2 → ((0 : ℝ), ζ) ∈ stdDisc ∧ ((0 : ℝ), ζ) ∈ diskLeafDomain :=
      fun ζ hζ => ⟨⟨rfl, by linarith, fun k => by
        refine ((Complex.re_le_norm _).trans ?_)
        rw [norm_mul, Complex.norm_conj, slotDir, Complex.norm_exp_ofReal_mul_I, one_mul]
        linarith⟩, Or.inl ⟨by simp, by linarith⟩⟩
    have hmem : ∀ ζ ∈ F, χ (Sum.inr (Sum.inl d)) ((0 : ℝ), ζ) = a := fun ζ hζ => by
      have : χ (Sum.inr (Sum.inl d)) ((0 : ℝ), ζ) ∈ diskLeaf d ∩ γ :=
        ⟨h.2.2.2.1 d ▸ mem_image_of_mem _ (hdisc ζ (hF ζ hζ)).1,
          (hγ _ (hdisc ζ (hF ζ hζ)).2).2 hζ⟩
      rwa [ha] at this
    refine le_antisymm (Finset.card_le_one.2 fun ζ hζ ζ' hζ' => ?_) (Finset.card_pos.2 ?_)
    · have hnot : ∀ {η : ℂ}, ‖η‖ < 1 / 2 → ∀ (j : Fin 3), ∀ q ∈ stdOverlap,
          ((0 : ℝ), η) = slotRot j q → q.2.re < 13 / 5 := fun hη j q _ e => by
        have : ‖q.2‖ < 1 / 2 := by
          have := congrArg (fun z : ℝ × ℂ => ‖z.2‖) e
          simp only [slotRot, norm_mul, slotDir, Complex.norm_exp_ofReal_mul_I, one_mul] at this
          linarith
        linarith [Complex.re_le_norm q.2]
      exact congrArg Prod.snd (h.eq_of_re_lt (hdisc ζ (hF ζ hζ)).2 (hdisc ζ' (hF ζ' hζ')).2
        (hnot (hF ζ hζ)) (hnot (hF ζ' hζ')) ((hmem ζ hζ).trans (hmem ζ' hζ').symm)).2
    · have hm : a ∈ diskLeaf d ∩ γ := by rw [ha]; rfl
      rw [h.2.2.2.1 d] at hm
      obtain ⟨⟨p, hp, rfl⟩, hpγ⟩ := hm
      exact ⟨p.2, (hγ p (stdDisc_subset_diskLeafDomain hp)).1 hpγ⟩
  · simp [toOtherClasper, kindOf, hv] at hk

/-- The number of nodes of the clasper. -/
theorem numNodes_toOtherClasper : (h.toOtherClasper S).numNodes = nn := by
  refine Eq.trans ?_ (Nat.card_fin nn)
  refine Nat.card_congr ((Equiv.subtypeEquiv (constituentEquiv nl nd nn) fun _ => Iff.rfl).trans
    ((Equiv.ofBijective (fun u : Fin nn => (⟨Sum.inr (Sum.inr u), rfl⟩ :
      {c : Fin nl ⊕ Fin nd ⊕ Fin nn // kindOf c = .node})) ⟨fun a b e => by
        simpa using congrArg Subtype.val e, fun c => ?_⟩).symm))
  rcases c with ⟨l | d | u, hc⟩
  · simp [kindOf] at hc
  · simp [kindOf] at hc
  · exact ⟨u, rfl⟩

end IsAtlas

end Clasper
