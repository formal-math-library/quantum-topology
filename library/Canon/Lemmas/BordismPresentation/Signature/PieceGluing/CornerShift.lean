/-
Shifts from the corners of a rim patch to its edges.
-/
import Canon.Lemmas.Bordism.Cut
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.EndPatch

/-!
# Shifts at the corners of the middle cylinder

The strip around a corner of the middle cylinder lies over the edge of the end on one side of the
corner, and over the edge of the side of the cylinder on the other side.  So each of its points
off the corner is shifted to a point of one of these edges.

## Main definitions

* `BordismB.CSig.innerSidePart`: the side of the cylinder off its two ends.

## Main results

* `BordismB.CSig.exists_isRimShift_inner`, `exists_isRimShift_side`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter
open Manifold (halfLineMk halfLineCoord halfLineCoord_mk_of_nonneg)
open BordismPresentation.Signature

noncomputable section

namespace BordismPresentation.Signature

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {EY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {HY : Type} [TopologicalSpace HY] {K : ModelWithCorners ℝ EY HY}
  {M N : Type} [TopologicalSpace M] [ChartedSpace HY M] [TopologicalSpace N] [ChartedSpace HY N]

variable {PA PB : Type} {Ξ : EuclideanHalfSpace 1 × (ℝ × M) → EuclideanHalfSpace 1 × PA}
  {Ξ' : EuclideanHalfSpace 1 × (ℝ × N) → EuclideanHalfSpace 1 × PA}
  {Θ : EuclideanHalfSpace 1 × (ℝ × M) → EuclideanHalfSpace 1 × PB}
  {Θ' : EuclideanHalfSpace 1 × (ℝ × N) → EuclideanHalfSpace 1 × PB}

/-- A shift in the first part of a disjoint union. -/
theorem IsRimShift.inl {z z' : M} (h : IsRimShift K Ξ Θ z z') :
    IsRimShift K (sumSide Ξ Ξ') (sumSide Θ Θ') (Sum.inl z : M ⊕ N) (Sum.inl z') := by
  obtain ⟨σ, hσ, rfl, he⟩ := h
  exact IsRimShift.of_parts (i := (Sum.inl : M → M ⊕ N)) (k := (Sum.inl : M → M ⊕ N))
    (_root_.isLocalDiffeomorphAt_inl z) hσ (_root_.isLocalDiffeomorphAt_inl _) he

/-- A shift in the second part of a disjoint union. -/
theorem IsRimShift.inr {z z' : N} (h : IsRimShift K Ξ' Θ' z z') :
    IsRimShift K (sumSide Ξ Ξ') (sumSide Θ Θ') (Sum.inr z : M ⊕ N) (Sum.inr z') := by
  obtain ⟨σ, hσ, rfl, he⟩ := h
  exact IsRimShift.of_parts (i := (Sum.inr : N → M ⊕ N)) (k := (Sum.inr : N → M ⊕ N))
    (_root_.isLocalDiffeomorphAt_inr z) hσ (_root_.isLocalDiffeomorphAt_inr _) he

end BordismPresentation.Signature

namespace BordismB.CSig

/-- The side of the cylinder over `M` off its two ends. -/
def innerSidePart (M : ClosedOrientedManifold 1) :
    TopologicalSpace.Opens (BordismB.cylinder M).carrier :=
  ⟨innerSide M, (isOpen_compl_singleton.preimage (cylinderDiffeomorph M).continuous.fst).inter
    (isOpen_compl_singleton.preimage (cylinderDiffeomorph M).continuous.fst)⟩

variable {B : Obj} {η δ : ℝ} {SA SB PA PB : Type}
  [TopologicalSpace SA] [ChartedSpace (EuclideanHalfSpace (1 + 1)) SA]
  [TopologicalSpace SB] [ChartedSpace (EuclideanHalfSpace (1 + 1)) SB]
  {σA : ℝ × SA → PA} {bA : ℝ × B.manifold.carrier → SA} {κA : B.bounding.carrier → SA}
  {σB : ℝ × SB → PB} {bB : ℝ × B.manifold.carrier → SB} {κB : B.bounding.carrier → SB}

/-- **A corner is shifted to the end** where its coordinate is negative. -/
theorem exists_isRimShift_inner {XA XB : Type} {ibA : XA → SA} {ibB : XB → SB}
    {ocA : EuclideanHalfSpace 1 × B.manifold.carrier → XA}
    {ocB : EuclideanHalfSpace 1 × B.manifold.carrier → XB}
    (hη : η ≤ 1 / 2)
    (hA : IsEdgeBicollar (𝓡∂ (1 + 1)) (𝓡 1) δ bA κA B.bounding.outCollar ibA ocA)
    (hB : IsEdgeBicollar (𝓡∂ (1 + 1)) (𝓡 1) δ bB κB B.bounding.outCollar ibB ocB)
    {c : endStrip B.manifold η} (hc : (stripCoord B.manifold η c).1 < 0) :
    ∃ z : innerPart B, IsRimShift (𝓡∂ (1 + 1)) (endSide η σA bA κA) (endSide η σB bB κB)
      (Sum.inl c : endStrip B.manifold η ⊕ innerPart B) (Sum.inr z) := by
  set e := stripCoord B.manifold η
  have he := isLocalDiffeomorph_stripCoord B.manifold hη
  have hec : Continuous e := he.isLocalHomeomorph.continuous
  set φ : endStrip B.manifold η → B.bounding.carrier :=
    fun c' => B.bounding.outCollar (halfLineMk (-(e c').1), (e c').2) with hφ
  have hpos : ∀ {c'}, (e c').1 < 0 → φ c' ∈ innerPart B := fun {c'} h => by
    rintro ⟨y, hy⟩
    have := congrArg (fun r => halfLineCoord r.1) (B.bounding.injective_outCollar hy)
    simp only [halfLineCoord_mk_of_nonneg le_rfl,
      halfLineCoord_mk_of_nonneg (neg_nonneg.2 h.le)] at this
    linarith
  classical
  set g : endStrip B.manifold η → innerPart B :=
    fun c' => if h : φ c' ∈ innerPart B then ⟨φ c', h⟩ else ⟨φ c, hpos hc⟩ with hg
  have hev : ∀ᶠ c' in 𝓝 c, (g c' : B.bounding.carrier) = φ c' := by
    filter_upwards [(isOpen_lt hec.fst continuous_const).mem_nhds (show (e c).1 < 0 from hc)]
      with c' hc'
    rw [hg]
    simp only [dif_pos (hpos hc')]
  have hφd : IsLocalDiffeomorphAt (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)) ∞ φ c := by
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((((he c).comp _ _ (isLocalDiffeomorphAt_comp_neg (σ := (id : ℝ × B.manifold.carrier → _))
        ((Diffeomorph.refl (𝓘(ℝ).prod (𝓡 1)) _ ∞).isLocalDiffeomorph _))).comp _ _
        (Manifold.isLocalDiffeomorphAt_prod_halfLineMk_add (J := 𝓡 1) (a := 0)
          (p := (-(e c).1, (e c).2)) (by simpa using hc))).comp _ _
        (g := B.bounding.outCollar) (B.bounding.isLocalDiffeomorph_outCollar _))
      (Eventually.of_forall fun c' => ?_)
    show B.bounding.outCollar (halfLineMk (0 + -(e c').1), (e c').2) = φ c'
    rw [zero_add]
  have hgv : IsLocalDiffeomorphAt (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)) ∞ (Subtype.val ∘ g) c :=
    Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hφd (hev.mono fun _ h => h.symm)
  refine ⟨g c, IsRimShift.of_parts (i := Sum.inl) (k := Sum.inr) (g := g)
    (_root_.isLocalDiffeomorphAt_inl c) (Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
      (FactorizationHomology.isLocalDiffeomorph_opens_val (innerPart B) (g c)) hgv
      (Topology.IsInducing.subtypeVal.continuousAt_iff.2 hgv.contMDiffAt.continuousAt))
    (_root_.isLocalDiffeomorphAt_inr _) ?_⟩
  filter_upwards [eventually_cornerSide_end (σ := σA) hA hec hc,
    eventually_cornerSide_end (σ := σB) hB hec hc,
    ((continuous_snd.snd (Y := ℝ)).tendsto' ((halfLineMk 0 : EuclideanHalfSpace 1), ((0 : ℝ), c))
      c rfl).eventually hev] with p h1 h2 h3
  constructor
  · show (p.1, σA (p.2.1, κA (g p.2.2 : B.bounding.carrier))) = _
    rw [h3]
    exact h1.symm
  · show (p.1, σB (p.2.1, κB (g p.2.2 : B.bounding.carrier))) = _
    rw [h3]
    exact h2.symm

variable {FA FB CA CB XA XB : Type}
  [TopologicalSpace CA] [ChartedSpace (ModelProd (EuclideanHalfSpace 1)
    (EuclideanHalfSpace (1 + 1))) CA]
  [TopologicalSpace CB] [ChartedSpace (ModelProd (EuclideanHalfSpace 1)
    (EuclideanHalfSpace (1 + 1))) CB]
  {σA : ℝ × SA → CA} {ιA : FA → CA} {fillA : EuclideanHalfSpace 1 × SA → CA} {ibA : XA → SA}
  {bordA : EuclideanHalfSpace 1 × XA → CA}
  {ocA : EuclideanHalfSpace 1 × B.manifold.carrier → XA}
  {σB : ℝ × SB → CB} {ιB : FA → CB} {fillB : EuclideanHalfSpace 1 × SB → CB} {ibB : XB → SB}
  {bordB : EuclideanHalfSpace 1 × XB → CB}
  {ocB : EuclideanHalfSpace 1 × B.manifold.carrier → XB}
  {ce : EuclideanHalfSpace 1 × B.bounding.carrier → FA}
  {sc : EuclideanHalfSpace 1 × (BordismB.cylinder B.manifold).carrier → FA}
  {εA εB : ℝ} {τA : ℝ × (BordismB.cylinder B.manifold).carrier → CA}
  {bordSA : EuclideanHalfSpace 1 × (BordismB.cylinder B.manifold).carrier → CA}
  {τB : ℝ × (BordismB.cylinder B.manifold).carrier → CB}
  {bordSB : EuclideanHalfSpace 1 × (BordismB.cylinder B.manifold).carrier → CB}
  {cy : EuclideanHalfSpace 1 × B.manifold.carrier → (BordismB.cylinder B.manifold).carrier}
  {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanHalfSpace (1 + 1)) Z]

/-- **A corner is shifted to the side** of the cylinder where its coordinate is positive, when
the collars of the two sides agree near the corner. -/
theorem exists_isRimShift_side (hη : η ≤ 1 / 2) (hηδ : η ≤ δ)
    (hA : IsEndChart ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) (𝓡∂ (1 + 1)) δ σA ιA ce κA fillA ibA bordA)
    (hbA : IsEdgeBicollar (𝓡∂ (1 + 1)) (𝓡 1) δ bA κA B.bounding.outCollar ibA ocA)
    (hsA : IsSideChart ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) (𝓡∂ (1 + 1)) (innerSide B.manifold) εA
      τA ιA sc bordSA)
    (hB : IsEndChart ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) (𝓡∂ (1 + 1)) δ σB ιB ce κB fillB ibB bordB)
    (hbB : IsEdgeBicollar (𝓡∂ (1 + 1)) (𝓡 1) δ bB κB B.bounding.outCollar ibB ocB)
    (hsB : IsSideChart ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) (𝓡∂ (1 + 1)) (innerSide B.manifold) εB
      τB ιB sc bordSB)
    (hpc : ∀ u w y, ce (u, B.bounding.outCollar (w, y)) = sc (w, cy (u, y)))
    (hbcA : ∀ u v y, halfLineCoord u < δ → halfLineCoord v < δ →
      bordA (u, ocA (v, y)) = bordSA (v, cy (u, y)))
    (hbcB : ∀ u v y, halfLineCoord u < δ → halfLineCoord v < δ →
      bordB (u, ocB (v, y)) = bordSB (v, cy (u, y)))
    (hcy : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ (1 + 1)) ∞ cy)
    (hcy' : ∀ u y, 0 < halfLineCoord u → cy (u, y) ∈ innerSide B.manifold)
    {i : endStrip B.manifold η → Z} {k : innerSidePart B.manifold → Z}
    (hi : IsLocalDiffeomorph (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)) ∞ i)
    (hk : IsLocalDiffeomorph (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)) ∞ k)
    {ΞA : EuclideanHalfSpace 1 × (ℝ × Z) → EuclideanHalfSpace 1 × CA}
    {ΞB : EuclideanHalfSpace 1 × (ℝ × Z) → EuclideanHalfSpace 1 × CB}
    (hiA : ∀ p : EuclideanHalfSpace 1 × (ℝ × endStrip B.manifold η),
      ΞA (p.1, (p.2.1, i p.2.2)) =
        cornerSide (stripCoord B.manifold η) (fun r => σA (r.1, bA r.2)) p)
    (hkA : ∀ t w s, ΞA (t, (w, k s)) = (t, τA (w, (s : (BordismB.cylinder B.manifold).carrier))))
    (hiB : ∀ p : EuclideanHalfSpace 1 × (ℝ × endStrip B.manifold η),
      ΞB (p.1, (p.2.1, i p.2.2)) =
        cornerSide (stripCoord B.manifold η) (fun r => σB (r.1, bB r.2)) p)
    (hkB : ∀ t w s, ΞB (t, (w, k s)) = (t, τB (w, (s : (BordismB.cylinder B.manifold).carrier))))
    {c : endStrip B.manifold η} (hc : 0 < (stripCoord B.manifold η c).1) :
    ∃ s, IsRimShift (𝓡∂ (1 + 1)) ΞA ΞB (i c) (k s) := by
  set e := stripCoord B.manifold η
  have he := isLocalDiffeomorph_stripCoord B.manifold hη
  have hec : Continuous e := he.isLocalHomeomorph.continuous
  set φ : endStrip B.manifold η → (BordismB.cylinder B.manifold).carrier :=
    fun c' => cy (halfLineMk (e c').1, (e c').2) with hφ
  have hpos : ∀ {c'}, 0 < (e c').1 → φ c' ∈ innerSide B.manifold := fun {c'} h =>
    hcy' _ _ (by rw [halfLineCoord_mk_of_nonneg h.le]; exact h)
  classical
  set g : endStrip B.manifold η → innerSidePart B.manifold :=
    fun c' => if h : φ c' ∈ innerSide B.manifold then ⟨φ c', h⟩ else ⟨φ c, hpos hc⟩ with hg
  have hev : ∀ᶠ c' in 𝓝 c, (g c' : (BordismB.cylinder B.manifold).carrier) = φ c' := by
    filter_upwards [(isOpen_lt continuous_const hec.fst).mem_nhds (show 0 < (e c).1 from hc)]
      with c' hc'
    rw [hg]
    simp only [dif_pos (hpos hc')]
  have hφd : IsLocalDiffeomorphAt (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)) ∞ φ c := by
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (((he c).comp _ _ (Manifold.isLocalDiffeomorphAt_prod_halfLineMk_add (J := 𝓡 1) (a := 0)
        (p := e c) (by simpa using hc))).comp _ _ (g := cy) (hcy _))
      (Eventually.of_forall fun c' => ?_)
    show cy (halfLineMk (0 + (e c').1), (e c').2) = φ c'
    rw [zero_add]
  have hlt : (e c).1 < δ := ((le_abs_self _).trans_lt c.2).trans_le hηδ
  have hgv : IsLocalDiffeomorphAt (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)) ∞ (Subtype.val ∘ g) c :=
    Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hφd (hev.mono fun _ h => h.symm)
  refine ⟨g c, IsRimShift.of_parts (g := g) (hi c)
    (Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
      (FactorizationHomology.isLocalDiffeomorph_opens_val (innerSidePart B.manifold) (g c)) hgv
      (Topology.IsInducing.subtypeVal.continuousAt_iff.2 hgv.contMDiffAt.continuousAt))
    (hk _) ?_⟩
  filter_upwards [eventually_cornerSide_side hA hbA hsA hA.pos hpc hbcA hec hc hlt hlt,
    eventually_cornerSide_side hB hbB hsB hB.pos hpc hbcB hec hc hlt hlt,
    ((continuous_snd.snd (Y := ℝ)).tendsto' ((halfLineMk 0 : EuclideanHalfSpace 1), ((0 : ℝ), c))
      c rfl).eventually hev] with p h1 h2 h3
  rw [hkA, hkB, hiA, hiB, h1, h2, h3]
  exact ⟨rfl, rfl⟩

end BordismB.CSig

end
