/-
A gluing along a piece of the boundary with tangent data known near its boundary.
-/
import Canon.Lemmas.Bordism.P1.CreaseReading
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.CreaseSeams
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.SidePair

/-!
# Tangent data on a gluing with a crease

Two bounding manifolds `A` and `B` are glued along a piece `F` of their boundaries `U ∪ F` and
`F ∪ V`, and tangent data on them agree along the piece.  The result has the boundary `U ∪ V`, the
data glue on its interior, and near the boundary they are known from the data on `A` over `U` and
on `B` over `V`.

## Main definitions

* `BordismB.IsReadNear`: a family of pairs is known near the boundary.

## Main results

* `BordismB.exists_glued_data`.
-/

open scoped Manifold ContDiff Topology
open Filter Set Function Manifold
open BordismPresentation.Signature (exists_creaseData exists_bounding_isPieceGluing
  exists_height_of_eventually)

noncomputable section

namespace BordismB

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y] [CompactSpace Y]
  [T2Space Y]
  {U : Type} [TopologicalSpace U] [ChartedSpace H U] [IsManifold I ∞ U] [T2Space U] [CompactSpace U]
  {V : Type} [TopologicalSpace V] [ChartedSpace H V] [IsManifold I ∞ V] [T2Space V] [CompactSpace V]
  {F : Type} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F] [CompactSpace F]
  {PA : Type} [TopologicalSpace PA] [ChartedSpace H PA] [IsManifold I ∞ PA]
  {PB : Type} [TopologicalSpace PB] [ChartedSpace H PB] [IsManifold I ∞ PB]
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P] [T2Space P]
  [BoundarylessManifold I P]
  {cU : EuclideanHalfSpace 1 × Y → U} {cV : EuclideanHalfSpace 1 × Y → V}
  {cF : EuclideanHalfSpace 1 × Y → F}
  {oU : Manifold.Orientation I U} {oV : Manifold.Orientation I V}
  {oF oF' : Manifold.Orientation I F} {oPA : Manifold.Orientation I PA}
  {oPB : Manifold.Orientation I PB} {oP : Manifold.Orientation I P}
  {uA : U → PA} {ιA : F → PA} {ιB : F → PB} {vB : V → PB} {u : U → P} {v : V → P}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Up to the height `δ` the family `p` of pairs on a filling of `P = U ∪ V` is known: near the
common boundary of `U` and `V` it is read with the right angles opened (`BordismB.creaseTurn`) as
`θA` and `θB`, elsewhere in the collar as `τU` and `τV`. -/
structure IsReadNear (J : ModelWithCorners ℝ E' H') (cU : EuclideanHalfSpace 1 × Y → U)
    (cV : EuclideanHalfSpace 1 × Y → V) (u : U → P) (v : V → P)
    (θA θB : ℝ × (ℝ × Y) → (ℝ × (ℝ × E') →L[ℝ] G) × (G →L[ℝ] ℝ × (ℝ × E')))
    (τU : ℝ × U → (ℝ × E →L[ℝ] G) × (G →L[ℝ] ℝ × E))
    (τV : ℝ × V → (ℝ × E →L[ℝ] G) × (G →L[ℝ] ℝ × E)) (Z : Bounding I P oP)
    (p : Z.carrier → (EuclideanSpace ℝ (Fin 1) × E →L[ℝ] G) ×
      (G →L[ℝ] EuclideanSpace ℝ (Fin 1) × E)) (δ : ℝ) : Prop where
  nearU : ∀ r : ℝ × (ℝ × Y), 0 < r.1 → r.1 < δ → r.2.1 < 0 →
    ReadsAs (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J)) ((𝓡∂ 1).prod I) p Z.collar
      (fun q => (halfLineMk q.1, seamBicollar cU cV u v q.2)) creaseTurn r (θA (creaseTurn r))
  nearV : ∀ r : ℝ × (ℝ × Y), 0 < r.1 → r.1 < δ → r.2.1 < 0 →
    ReadsAs (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J)) ((𝓡∂ 1).prod I) p Z.collar
      (fun q => (halfLineMk q.1, seamBicollar cU cV u v (-q.2.1, q.2.2))) creaseTurn r
      (θB (creaseTurn r))
  farU : ∀ r : ℝ × U, 0 < r.1 → r.1 < δ → r.2 ∉ range cU →
    ReadsAs (𝓘(ℝ, ℝ).prod I) ((𝓡∂ 1).prod I) p Z.collar (fun q => (halfLineMk q.1, u q.2)) id r
      (τU r)
  farV : ∀ r : ℝ × V, 0 < r.1 → r.1 < δ → r.2 ∉ range cV →
    ReadsAs (𝓘(ℝ, ℝ).prod I) ((𝓡∂ 1).prod I) p Z.collar (fun q => (halfLineMk q.1, v q.2)) id r
      (τV r)

omit [IsManifold J ∞ Y] [CompactSpace Y] [T2Space Y] [IsManifold I ∞ U] [T2Space U] [CompactSpace U]
  [IsManifold I ∞ V] [T2Space V] [CompactSpace V] [T2Space P] [BoundarylessManifold I P] in
/-- The values near the common boundary matter alone. -/
theorem IsReadNear.congr {θA θB θA' θB' : ℝ × (ℝ × Y) →
      (ℝ × (ℝ × E') →L[ℝ] G) × (G →L[ℝ] ℝ × (ℝ × E'))}
    {τU τU' : ℝ × U → (ℝ × E →L[ℝ] G) × (G →L[ℝ] ℝ × E)}
    {τV τV' : ℝ × V → (ℝ × E →L[ℝ] G) × (G →L[ℝ] ℝ × E)} {Z : Bounding I P oP}
    {p : Z.carrier → (EuclideanSpace ℝ (Fin 1) × E →L[ℝ] G) ×
      (G →L[ℝ] EuclideanSpace ℝ (Fin 1) × E)} {δ δ' ε : ℝ}
    (h : IsReadNear J cU cV u v θA θB τU τV Z p δ) (hδ : δ' ≤ δ) (hε : 5 * δ' ≤ ε)
    (hA : ∀ r : ℝ × (ℝ × Y), r.2.1 < ε → θA r = θA' r)
    (hB : ∀ r : ℝ × (ℝ × Y), r.2.1 < ε → θB r = θB' r) (hU : ∀ r, τU r = τU' r)
    (hV : ∀ r, τV r = τV' r) : IsReadNear J cU cV u v θA' θB' τU' τV' Z p δ' where
  nearU r ht htδ hs := hA _ (creaseTurn_lt ht hs (by linarith)).2 ▸ h.nearU r ht (by linarith) hs
  nearV r ht htδ hs := hB _ (creaseTurn_lt ht hs (by linarith)).2 ▸ h.nearV r ht (by linarith) hs
  farU r ht htδ hw := hU r ▸ h.farU r ht (by linarith) hw
  farV r ht htδ hw := hV r ▸ h.farV r ht (by linarith) hw

/-- **A gluing along a piece with data known near the boundary.** -/
theorem exists_glued_data (hA : IsSeamGluing I J cU cF oU oF oPA uA ιA)
    (hB : IsSeamGluing I J cF cV oF' oV oPB ιB vB) (ho : oF' = -oF)
    (hP : IsSeamGluing I J cU cV oU oV oP u v)
    (hU : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ cU) (hUi : Injective cU)
    (hV : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ cV) (hVi : Injective cV)
    (hFc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ cF) (hFi : Injective cF)
    (hbd : I.boundary F = cF '' {p | p.1.1 0 = 0}) (hne : Nonempty F → Nonempty Y)
    (A : Bounding I PA oPA) (B : Bounding I PB oPB)
    (DA : TangentData ((𝓡∂ 1).prod I) A.carrier G) (DB : TangentData ((𝓡∂ 1).prod I) B.carrier G)
    {σ : ℝ × F → (ℝ × E →L[ℝ] G) × (G →L[ℝ] ℝ × E)} {ε : ℝ} (hε : 0 < ε)
    (hσ : ∀ s y, y ∉ I.boundary F → |s| < ε → IsDataAt (𝓘(ℝ, ℝ).prod I) σ (s, y))
    (hσA : ∀ s y, y ∉ I.boundary F → 0 < s → s < ε →
      PullsBack (𝓘(ℝ, ℝ).prod I) ((𝓡∂ 1).prod I) DA.toPair
        (fun q : ℝ × F => A.collar (halfLineMk q.1, ιA q.2)) (s, y) (σ (s, y)))
    (hσB : ∀ s y, y ∉ I.boundary F → -ε < s → s < 0 →
      PullsBack (𝓘(ℝ, ℝ).prod I) ((𝓡∂ 1).prod I) DB.toPair
        (fun q : ℝ × F => B.collar (halfLineMk (-q.1), ιB q.2)) (s, y) (σ (s, y)))
    {θA θB : ℝ × (ℝ × Y) → (ℝ × (ℝ × E') →L[ℝ] G) × (G →L[ℝ] ℝ × (ℝ × E'))}
    (hθA : ∀ t s y, 0 < t → t < ε → s < ε →
      PullsBack (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J)) ((𝓡∂ 1).prod I) DA.toPair
        (fun q : ℝ × (ℝ × Y) => A.collar (halfLineMk q.1, seamBicollar cU cF uA ιA q.2))
        (t, (s, y)) (θA (t, (s, y))))
    (hθB : ∀ t s y, 0 < t → t < ε → s < ε →
      PullsBack (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J)) ((𝓡∂ 1).prod I) DB.toPair
        (fun q : ℝ × (ℝ × Y) =>
          B.collar (halfLineMk q.1, seamBicollar cF cV ιB vB (-q.2.1, q.2.2)))
        (t, (s, y)) (θB (t, (s, y))))
    {τU : ℝ × U → (ℝ × E →L[ℝ] G) × (G →L[ℝ] ℝ × E)}
    {τV : ℝ × V → (ℝ × E →L[ℝ] G) × (G →L[ℝ] ℝ × E)}
    (hτU : ∀ t w, w ∉ range cU → 0 < t → t < ε →
      PullsBack (𝓘(ℝ, ℝ).prod I) ((𝓡∂ 1).prod I) DA.toPair
        (fun q : ℝ × U => A.collar (halfLineMk q.1, uA q.2)) (t, w) (τU (t, w)))
    (hτV : ∀ t w, w ∉ range cV → 0 < t → t < ε →
      PullsBack (𝓘(ℝ, ℝ).prod I) ((𝓡∂ 1).prod I) DB.toPair
        (fun q : ℝ × V => B.collar (halfLineMk q.1, vB q.2)) (t, w) (τV (t, w))) :
    ∃ (Z : Bounding I P oP) (i₁ : A.carrier → Z.carrier) (i₂ : B.carrier → Z.carrier)
      (p : Z.carrier → (EuclideanSpace ℝ (Fin 1) × E →L[ℝ] G) ×
        (G →L[ℝ] EuclideanSpace ℝ (Fin 1) × E)),
      IsPieceGluing ((𝓡∂ 1).prod I) I (A.collar ∘ Prod.map id ιA) (B.collar ∘ Prod.map id ιB)
        A.orientation B.orientation Z.orientation i₁ i₂ ∧
      (∀ x ∉ ((𝓡∂ 1).prod I).boundary Z.carrier, IsDataAt ((𝓡∂ 1).prod I) p x) ∧
      (∀ a ∉ ((𝓡∂ 1).prod I).boundary A.carrier,
        PullsBack ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) p i₁ a (DA.toPair a)) ∧
      (∀ b ∉ ((𝓡∂ 1).prod I).boundary B.carrier,
        PullsBack ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) p i₂ b (DB.toPair b)) ∧
      ∃ δ : ℝ, 0 < δ ∧ IsReadNear J cU cV u v θA θB τU τV Z p δ := by
  obtain ⟨jA, jB, hjA, hjB, D⟩ := exists_creaseData hA hB ho hP hU hUi hV hVi hFc hFi hbd
    fun h => (hne h).map fun y => u (cU (halfLineMk 0, y))
  obtain ⟨Z, i₁, i₂, hZ, hgA, hgB, ε₀, hε₀, hcr⟩ := exists_bounding_isPieceGluing D
    A.isLocalDiffeomorph_collar A.injective_collar A.reverses_collar A.boundary_eq
    B.isLocalDiffeomorph_collar B.injective_collar B.reverses_collar B.boundary_eq
  have hZ' : IsPieceGluing ((𝓡∂ 1).prod I) I (A.collar ∘ Prod.map id ιA)
      (B.collar ∘ Prod.map id ιB) A.orientation B.orientation Z.orientation i₁ i₂ := hZ
  have h00 : halfLineCoord (halfLineMk 0 : EuclideanHalfSpace 1) = 0 :=
    halfLineCoord_mk_of_nonneg le_rfl
  have hzero : ∀ z : EuclideanHalfSpace 1, z.1 0 = 0 → z = halfLineMk 0 := fun z hz =>
    halfLine_ext (hz.trans h00.symm)
  have hi₁ : ∀ a ∉ ((𝓡∂ 1).prod I).boundary A.carrier,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ i₁ a := fun a ha =>
    (hZ.2.2.2.1 a fun ⟨q, hq, hqa⟩ => ha (A.boundary_eq ▸ ⟨_, hq, hqa⟩)).1
  have hi₂ : ∀ b ∉ ((𝓡∂ 1).prod I).boundary B.carrier,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ i₂ b := fun b hb =>
    (hZ.2.2.2.2.1 b fun ⟨q, hq, hqb⟩ => hb (B.boundary_eq ▸ ⟨_, hq, hqb⟩)).1
  obtain ⟨p, hp, hpA, hpB⟩ := hZ'.exists_isDataAt D.injective_ιA D.injective_ιB
    (fun y hy => (D.interior_ιA y hy).1) (fun y hy => (D.interior_ιB y hy).1) (fun y hy => by
      obtain ⟨y', hy'⟩ := D.exists_of_mem_boundary y hy
      rw [Z.boundary_eq]
      refine ⟨(halfLineMk 0, seamBicollar cU cV u v (0, y')), h00, ?_⟩
      have h := (hcr (halfLineMk 0) (h00.symm ▸ hε₀) 0 y').1 le_rfl
      rw [h00, neg_zero, BordismPresentation.Signature.cornerUnfold_of_le
        (w := ((0 : ℝ), (0 : ℝ))) (by simp), neg_zero] at h
      rw [h, hy']) DA DB hε hσ hσA hσB
  refine ⟨Z, i₁, i₂, p, hZ', hp, hpA, hpB, ?_⟩
  have hmk : ∀ {r : ℝ}, 0 < r → halfLineCoord (halfLineMk r : EuclideanHalfSpace 1) = r :=
    fun hr => halfLineCoord_mk_of_nonneg (le_of_lt hr)
  have hfarU : ∃ δ : ℝ, 0 < δ ∧ ∀ z : EuclideanHalfSpace 1 × U, halfLineCoord z.1 < δ →
      z.2 ∉ range cU → ∀ᶠ z' in 𝓝 z, Z.collar (z'.1, u z'.2) = i₁ (A.collar (z'.1, uA z'.2)) := by
    refine exists_height_of_eventually fun w => ?_
    by_cases hw : w ∈ range cU
    · filter_upwards [(continuous_snd.tendsto ((halfLineMk 0 : EuclideanHalfSpace 1), w)).eventually
        (hU.isOpen_range.mem_nhds hw)] with z hz hz'
      exact absurd hz hz'
    · have hq : uA w ∉ range ιA := fun ⟨z, hz⟩ => by
        obtain ⟨y, hy, -⟩ := (hA.2.2.1.2 w z).1 hz.symm
        exact hw ⟨_, hy.symm⟩
      have h1 : Tendsto (fun z : EuclideanHalfSpace 1 × U => (z.1, uA z.2)) (𝓝 (halfLineMk 0, w))
          (𝓝 (halfLineMk 0, uA w)) :=
        (continuous_fst.prodMk (hA.1.1.comp continuous_snd)).tendsto (halfLineMk 0, w)
      filter_upwards [eventually_eventually_nhds.2 (h1.eventually (hgA _ hq))] with z hz _
      exact hz.mono fun z' hz' => by rw [← hz', hjA]
  have hfarV : ∃ δ : ℝ, 0 < δ ∧ ∀ z : EuclideanHalfSpace 1 × V, halfLineCoord z.1 < δ →
      z.2 ∉ range cV → ∀ᶠ z' in 𝓝 z, Z.collar (z'.1, v z'.2) = i₂ (B.collar (z'.1, vB z'.2)) := by
    refine exists_height_of_eventually fun w => ?_
    by_cases hw : w ∈ range cV
    · filter_upwards [(continuous_snd.tendsto ((halfLineMk 0 : EuclideanHalfSpace 1), w)).eventually
        (hV.isOpen_range.mem_nhds hw)] with z hz hz'
      exact absurd hz hz'
    · have hq : vB w ∉ range ιB := fun ⟨z, hz⟩ => by
        obtain ⟨y, -, hy⟩ := (hB.2.2.1.2 z w).1 hz
        exact hw ⟨_, hy.symm⟩
      have h1 : Tendsto (fun z : EuclideanHalfSpace 1 × V => (z.1, vB z.2)) (𝓝 (halfLineMk 0, w))
          (𝓝 (halfLineMk 0, vB w)) :=
        (continuous_fst.prodMk (hB.1.2.comp continuous_snd)).tendsto (halfLineMk 0, w)
      filter_upwards [eventually_eventually_nhds.2 (h1.eventually (hgB _ hq))] with z hz _
      exact hz.mono fun z' hz' => by rw [← hz', hjB]
  obtain ⟨δU, hδU, hfU⟩ := hfarU
  obtain ⟨δV, hδV, hfV⟩ := hfarV
  refine ⟨min (min δU δV) (min ε₀ (ε / 5)), by positivity, fun r hr0 hr hs => ?_,
    fun r hr0 hr hs => ?_, fun r hr0 hr hs => ?_, fun r hr0 hr hs => ?_⟩
  · have h5 := creaseTurn_lt hr0 hs (ε := ε)
      (by linarith [hr.trans_le ((min_le_right _ _).trans (min_le_right _ _))])
    refine Bounding.readsAs_of_eventuallyEq (e := seamBicollar cU cF uA ιA) hi₁ hpA
      (D.isLocalDiffeomorph_χA _) (creaseTurn_fst_pos hr0 hs) ?_
      (hθA _ _ _ (creaseTurn_fst_pos hr0 hs) h5.1 h5.2)
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hr0,
      (isOpen_lt continuous_fst continuous_const).mem_nhds
        (hr.trans_le ((min_le_right _ _).trans (min_le_left _ _))),
      (isOpen_lt (continuous_fst.comp continuous_snd) continuous_const).mem_nhds hs] with z h1 h2 h3
    have h := (hcr (halfLineMk z.1) ((hmk h1).symm ▸ h2) z.2.1 z.2.2).1 (le_of_lt h3)
    rwa [hmk h1] at h
  · have h5 := creaseTurn_lt hr0 hs (ε := ε)
      (by linarith [hr.trans_le ((min_le_right _ _).trans (min_le_right _ _))])
    refine Bounding.readsAs_of_eventuallyEq
      (e := fun q => seamBicollar cF cV ιB vB (-q.1, q.2)) hi₂ hpB
      (D.isLocalDiffeomorph_χB _) (creaseTurn_fst_pos hr0 hs) ?_
      (hθB _ _ _ (creaseTurn_fst_pos hr0 hs) h5.1 h5.2)
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hr0,
      (isOpen_lt continuous_fst continuous_const).mem_nhds
        (hr.trans_le ((min_le_right _ _).trans (min_le_left _ _))),
      (isOpen_lt (continuous_fst.comp continuous_snd) continuous_const).mem_nhds hs] with z h1 h2 h3
    have h := (hcr (halfLineMk z.1) ((hmk h1).symm ▸ h2) (-z.2.1) z.2.2).2
      (neg_nonneg.2 (le_of_lt h3))
    rwa [hmk h1] at h
  · refine Bounding.readsAs_of_eventuallyEq (e := uA) hi₁ hpA
      (hA.2.2.2.1 r.2 fun ⟨q, _, hq⟩ => hs ⟨q, hq⟩).1 hr0 ?_ (hτU _ _ hs hr0
        (by linarith [hr.trans_le ((min_le_right _ _).trans (min_le_right _ _))]))
    exact (((continuous_halfLineMk.comp continuous_fst).prodMk continuous_snd).tendsto r).eventually
      (hfU (halfLineMk r.1, r.2)
        ((hmk hr0).symm ▸ hr.trans_le ((min_le_left _ _).trans (min_le_left _ _))) hs)
  · refine Bounding.readsAs_of_eventuallyEq (e := vB) hi₂ hpB
      (hB.2.2.2.2.1 r.2 fun ⟨q, _, hq⟩ => hs ⟨q, hq⟩).1 hr0 ?_ (hτV _ _ hs hr0
        (by linarith [hr.trans_le ((min_le_right _ _).trans (min_le_right _ _))]))
    exact (((continuous_halfLineMk.comp continuous_fst).prodMk continuous_snd).tendsto r).eventually
      (hfV (halfLineMk r.1, r.2)
        ((hmk hr0).symm ▸ hr.trans_le ((min_le_left _ _).trans (min_le_right _ _))) hs)

end BordismB

end
