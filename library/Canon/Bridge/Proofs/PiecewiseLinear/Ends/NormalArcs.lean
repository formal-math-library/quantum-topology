import Canon.Bridge.Proofs.PiecewiseLinear.Ends.LevelSphere
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.NormalBound
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.SideBalls
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.SideCells
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Transport
import Canon.Other.Proofs.Lemmas.Manifold.PL.CrossedFaces

/-!
# One crossing on each segment from the vertex

When a level crosses each segment from the vertex once, it meets it in one point, the part towards
the vertex being the segment to that point, and it meets each triangle from the vertex in a
connected graph of Euler characteristic one.

* `Canon.Ends.IsSignedSubdivision.exists_crossing_point`: the point on a segment.
* `Canon.Ends.IsSignedSubdivision.isConnected_arc`, `hasPLEulerChar_arc`: the arc on a triangle.
-/

noncomputable section

open Set Geometry

namespace Canon.Ends

open TriangleSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
  {K₀ K : SimplicialComplex ℝ E} {v w : E} {P : E → ℝ} {pos : Prop} {N : E → ℕ}
  {d e : Finset E} {y : E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A face of the triangle `{v, a, b}` at `v` with two vertices or more. -/
theorem eq_of_carrier {a b : E} {ρ : Finset E} (hve : v ≠ a ∧ v ≠ b) (hv : v ∈ ρ)
    (hρ : ρ ⊆ insert v {a, b}) (h2 : 2 ≤ ρ.card) :
    ρ = insert v {a, b} ∨ ρ = {v, a} ∨ ρ = {v, b} := by
  by_cases ha : a ∈ ρ <;> by_cases hb : b ∈ ρ
  · exact .inl (hρ.antisymm (by simp [Finset.insert_subset_iff, hv, ha, hb]))
  · exact .inr (.inl (Finset.Subset.antisymm (fun x hx ↦ by
      have := hρ hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with h | h | h <;> simp_all) (by simp [Finset.insert_subset_iff, hv, ha])))
  · exact .inr (.inr (Finset.Subset.antisymm (fun x hx ↦ by
      have := hρ hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with h | h | h <;> simp_all) (by simp [Finset.insert_subset_iff, hv, hb])))
  · have hle : ρ ⊆ {v} := fun x hx ↦ by
      have := hρ hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with h | h | h <;> simp_all
    have := Finset.card_le_card hle
    rw [Finset.card_singleton] at this
    omega

/-- A face of the subdivision is mixed for the positive vertices when it is crossed. -/
theorem IsSignedSubdivision.isMixed_iff_isCrossed (h : IsSignedSubdivision K₀ K v P pos)
    (hd : d ∈ K.faces) : IsMixed (posVertices K P h.finite) d ↔ IsCrossed P d := by
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    obtain ⟨ha, haA⟩ := Finset.mem_inter.1 ha
    obtain ⟨hb, hbA⟩ := Finset.mem_sdiff.1 hb
    exact ⟨⟨a, ha, (mem_posVertices.1 haA).2⟩,
      ⟨b, hb, neg_of_notMem_posVertices h.finite h.ne_zero hd hb hbA⟩⟩
  · rintro ⟨⟨a, ha, hPa⟩, b, hb, hPb⟩
    exact ⟨⟨a, Finset.mem_inter.2 ⟨ha, mem_posVertices.2 ⟨⟨d, hd, ha⟩, hPa⟩⟩⟩,
      ⟨b, Finset.mem_sdiff.2 ⟨hb, fun h' ↦ hPb.not_gt (mem_posVertices.1 h').2⟩⟩⟩

/-- The open face of a face of the subdivision meets the level exactly when it is crossed. -/
theorem IsSignedSubdivision.exists_zero_iff (h : IsSignedSubdivision K₀ K v P pos)
    (hd : d ∈ K.faces) :
    (openFace d ∩ levelSet K P).Nonempty ↔ IsMixed (posVertices K P h.finite) d := by
  rw [h.isMixed_iff_isCrossed hd]
  constructor
  · rintro ⟨x, hxd, hx⟩
    obtain ⟨hn, hp⟩ := exists_neg_of_eq_zero h.ne_zero hd hxd hx.2
    exact ⟨hp, hn⟩
  · intro hc
    obtain ⟨x, hxd, hx⟩ := hc.exists_mem_openFace hd
    exact ⟨x, hxd, openFace_subset_space hd hxd, hx⟩

variable [FiniteDimensional ℝ E]

namespace IsSignedSubdivision

variable (hK₀ : IsConeOnSurface K₀ v) (h : IsSignedSubdivision K₀ K v P pos)
  (hN : IsCrossingHeight h.finite v (baseTriangles K₀ v hK₀.finite) (posVertices K P h.finite) 1 N)
include hK₀ h

include hN

/-- The level meets a segment from the vertex in one point, and the segment up to it is the part
towards the vertex. -/
theorem exists_crossing_point (hpos : pos) (hw : w ∈ vertices (baseTriangles K₀ v hK₀.finite)) :
    ∃ c, c ≠ v ∧ c ∈ segment ℝ v w ∧ levelSet K P ∩ segment ℝ v w = {c} ∧
      nonposSet K P ∩ segment ℝ v w = segment ℝ v c := by
  classical
  obtain ⟨hs, hne⟩ := hK₀.segment_mem hw
  have hseg : segment ℝ v w = convexHull ℝ (({v, w} : Finset E) : Set E) := by
    rw [Finset.coe_pair, convexHull_pair]
  have hsub : segment ℝ v w ⊆ K.space :=
    hseg ▸ (h.subdivision.space_eq ▸ K₀.convexHull_subset_space hs)
  obtain ⟨d₀, hd₀⟩ := Finset.card_eq_one.1 (hN.segment_card w hw)
  have hv0 : vertexMap K P v < 0 := by
    rw [vertexMap_vertex (singleton_mem_of_isSubdivision h.subdivision hK₀.vertex_mem)
      (Finset.mem_singleton_self v)]
    exact h.vertex_neg
  have hwK : ({w} : Finset E) ∈ K.faces := singleton_mem_of_isSubdivision h.subdivision
    (K₀.down_closed hs (by simp) (Finset.singleton_nonempty w))
  have hw0 : 0 < vertexMap K P w := by
    rw [vertexMap_vertex hwK (Finset.mem_singleton_self w)]
    refine (h.base_sign _ hwK w (Finset.mem_singleton_self w) ?_).2 hpos
    exact mem_biUnion (show ({w} : Finset E) ∈ {r ∈ K₀.faces | v ∉ r} from
      ⟨K₀.down_closed hs (by simp) (Finset.singleton_nonempty w), by simpa using hne⟩)
      (subset_convexHull ℝ _ (by simp))
  -- all zeros lie on one crossed edge
  have huniq : ∀ x ∈ segment ℝ v w, vertexMap K P x = 0 →
      d₀ ∈ K.faces ∧ d₀.card = 2 ∧ IsCrossed P d₀ ∧ x ∈ zeroCell K P d₀ := by
    intro x hx hx0
    obtain ⟨d, hd, hxd⟩ := exists_face_mem_openFace K (hsub hx)
    have hm := (h.exists_zero_iff hd).1 ⟨x, hxd, hsub hx, hx0⟩
    obtain ⟨ρ, hρ, hdρ⟩ := h.subdivision.exists_openFace_subset hd
    have hρs : ρ ⊆ {v, w} := face_subset_of_mem hρ hs (hdρ hxd) (hseg ▸ hx)
    have h2 := (h.isMixed_iff_isCrossed hd).1 hm |>.two_le_card
    have h3 := card_le_of_openFace_subset (K.indep hd) hdρ
    have h4 := Finset.card_le_card hρs
    rw [Finset.card_pair hne] at h4
    rw [Finset.eq_of_subset_of_card_le hρs (by rw [Finset.card_pair hne]; omega)] at hdρ
    obtain rfl : d = d₀ := Finset.mem_singleton.1
      (hd₀ ▸ Finset.mem_filter.2 ⟨mem_carriedBy.2 ⟨hd, hdρ⟩, hm⟩)
    exact ⟨hd, by omega, (h.isMixed_iff_isCrossed hd).1 hm,
      openFace_subset_convexHull d hxd, hx0⟩
  set g : ℝ → ℝ := fun θ ↦ vertexMap K P (AffineMap.lineMap v w θ) with hg
  have hline : ∀ θ ∈ Icc (0 : ℝ) 1, AffineMap.lineMap v w θ ∈ segment ℝ v w := fun θ hθ ↦
    segment_eq_image_lineMap ℝ v w ▸ mem_image_of_mem _ hθ
  have hgc : ContinuousOn g (Icc 0 1) :=
    (isPiecewiseAffineOn_vertexMap h.finite P).1.comp
      AffineMap.lineMap_continuous.continuousOn fun θ hθ ↦ hsub (hline θ hθ)
  have hg0 : g 0 < 0 := by simpa [hg] using hv0
  have hg1 : 0 < g 1 := by simpa [hg] using hw0
  obtain ⟨θ₀, hθ₀, hz⟩ := intermediate_value_Icc zero_le_one hgc ⟨hg0.le, hg1.le⟩
  have hzero : ∀ θ ∈ Icc (0 : ℝ) 1, g θ = 0 → θ = θ₀ := fun θ hθ hgθ ↦ by
    obtain ⟨hd, hd2, hc, hx⟩ := huniq _ (hline θ hθ) hgθ
    obtain ⟨-, -, -, hx'⟩ := huniq _ (hline θ₀ hθ₀) hz
    exact AffineMap.lineMap_injective ℝ hne (eq_of_mem_zeroCell hd hd2 hc hx hx')
  have hθ0 : 0 < θ₀ := hθ₀.1.lt_of_ne fun he ↦ hg0.ne (he ▸ hz)
  have hneg : ∀ θ ∈ Icc (0 : ℝ) 1, (g θ ≤ 0 ↔ θ ≤ θ₀) := by
    intro θ hθ
    constructor <;> intro hle
    · by_contra! hlt
      obtain ⟨η, hη, hη0⟩ := intermediate_value_Icc hθ.2
        (hgc.mono (Icc_subset_Icc hθ.1 le_rfl)) ⟨hle, hg1.le⟩
      exact (hlt.trans_le hη.1).ne' (hzero η ⟨hθ.1.trans hη.1, hη.2⟩ hη0)
    · by_contra! hlt
      obtain ⟨η, hη, hη0⟩ := intermediate_value_Icc hθ.1
        (hgc.mono (Icc_subset_Icc le_rfl hθ.2)) ⟨hg0.le, hlt.le⟩
      have := hzero η ⟨hη.1, hη.2.trans hθ.2⟩ hη0
      subst this
      exact hlt.ne' (by rw [show θ = η from le_antisymm hle hη.2]; exact hη0)
  refine ⟨AffineMap.lineMap v w θ₀, fun he ↦ ?_, hline θ₀ hθ₀, ?_, ?_⟩
  · exact hθ0.ne' (AffineMap.lineMap_injective ℝ hne
      (he.trans (AffineMap.lineMap_apply_zero v w).symm))
  · refine eq_singleton_iff_unique_mem.2
      ⟨⟨⟨hsub (hline θ₀ hθ₀), hz⟩, hline θ₀ hθ₀⟩, ?_⟩
    rintro x ⟨hx, hxs⟩
    rw [segment_eq_image_lineMap] at hxs
    obtain ⟨θ, hθ, rfl⟩ := hxs
    rw [hzero θ hθ hx.2]
  · ext x
    simp only [mem_inter_iff, segment_eq_image_lineMap, mem_image]
    constructor
    · rintro ⟨⟨-, hx⟩, θ, hθ, rfl⟩
      refine ⟨θ / θ₀, ⟨div_nonneg hθ.1 hθ0.le, (div_le_one hθ0).2 ((hneg θ hθ).1 hx)⟩, ?_⟩
      rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module',
        AffineMap.lineMap_apply_module', add_sub_cancel_right, smul_smul,
        div_mul_cancel₀ θ hθ0.ne']
    · rintro ⟨τ, hτ, rfl⟩
      have he : AffineMap.lineMap v (AffineMap.lineMap v w θ₀) τ =
          AffineMap.lineMap v w (τ * θ₀) := by
        rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module',
          AffineMap.lineMap_apply_module', add_sub_cancel_right, smul_smul]
      have hθ : τ * θ₀ ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg hτ.1 hθ0.le, mul_le_one₀ hτ.2 hθ0.le hθ₀.2⟩
      rw [he]
      exact ⟨⟨hsub (hline _ hθ), (hneg _ hθ).2 (mul_le_of_le_one_left hθ0.le hτ.2)⟩,
        _, hθ, rfl⟩

/-- The level on a triangle from the vertex is connected and has more than one point. -/
theorem isConnected_arc (hpos : pos) (he : e ∈ edges (baseTriangles K₀ v hK₀.finite)) :
    _root_.IsConnected (levelSet K P ∩ convexHull ℝ ((insert v e : Finset E) : Set E)) ∧
      (levelSet K P ∩ convexHull ℝ ((insert v e : Finset E) : Set E)).Nontrivial := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (mem_edges.1 he).1
  obtain ⟨hs, -, hve, -⟩ := hK₀.sideTriangle he
  set A := posVertices K P h.finite
  set T := sideTriangles h.finite v {a, b}
  set R := levelSet K P ∩ convexHull ℝ ((insert v {a, b} : Finset E) : Set E)
  have hvert : ∀ {x}, x ∈ ({a, b} : Finset E) →
      x ∈ vertices (baseTriangles K₀ v hK₀.finite) := fun hx ↦
    vertices_edges_subset (mem_vertices.2 ⟨_, he, hx⟩)
  obtain ⟨ca, hcav, hca, hla, -⟩ := h.exists_crossing_point hK₀ hN hpos (hvert (by simp : a ∈ _))
  obtain ⟨cb, -, hcb, hlb, -⟩ := h.exists_crossing_point hK₀ hN hpos (hvert (by simp : b ∈ _))
  have hmemR : ∀ {x c}, x ∈ ({a, b} : Finset E) → c ∈ segment ℝ v x → c ∈ levelSet K P → c ∈ R :=
    fun hx hc hc0 ↦ ⟨hc0, segment_subset_convexHull (by simp) (Finset.mem_coe.2
      (Finset.mem_insert_of_mem hx)) hc⟩
  have hcaR : ca ∈ R := hmemR (by simp) hca (hla.superset rfl).1
  refine ⟨?_, ca, hcaR, cb, hmemR (by simp) hcb (hlb.superset rfl).1, fun hcc ↦ hcav ?_⟩
  swap
  · -- two sides of the triangle meet at the vertex alone
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hve
    have hmem : ∀ {x}, x ∈ ({a, b} : Finset E) → {v, x} ∈ K₀.faces := fun hx ↦
      (hK₀.segment_mem (hvert hx)).1
    have := K₀.inter_subset_convexHull (hmem (by simp : a ∈ _)) (hmem (by simp : b ∈ _))
      (show ca ∈ _ ∩ _ from ⟨by rwa [Finset.coe_pair, convexHull_pair],
        by rw [Finset.coe_pair, convexHull_pair, hcc]; exact hcb⟩)
    rw [← Finset.coe_inter, show ({v, a} : Finset E) ∩ {v, b} = {v} by grind,
      Finset.coe_singleton, convexHull_singleton] at this
    exact this
  refine ⟨⟨ca, hcaR⟩, ?_⟩
  obtain ⟨-, hU⟩ := h.isDisc_sideTriangles hK₀ he
  set C := T.filter (IsMixed A ·)
  have hR : R = ⋃ τ ∈ C, levelSet K P ∩ convexHull ℝ (τ : Set E) := by
    ext x
    simp only [R, mem_inter_iff, mem_iUnion₂]
    constructor
    · rintro ⟨hx, hxs⟩
      obtain ⟨τ, hτ, hxτ⟩ := mem_iUnion₂.1 (hU.superset hxs)
      obtain ⟨d, hd, hxd⟩ := exists_face_mem_openFace K hx.1
      have hdτ := face_subset_of_mem hd (h.sideTriangle_subset hτ).1 hxd hxτ
      obtain ⟨⟨p, hp⟩, q, hq⟩ := (h.exists_zero_iff hd).1 ⟨x, hxd, hx⟩
      exact ⟨τ, Finset.mem_filter.2 ⟨hτ, ⟨p, Finset.inter_subset_inter_right hdτ hp⟩,
        ⟨q, Finset.sdiff_subset_sdiff hdτ subset_rfl hq⟩⟩, hx, hxτ⟩
    · rintro ⟨τ, hτ, hx, hxτ⟩
      exact ⟨hx, hU.subset (mem_biUnion (Finset.mem_filter.1 hτ).1 hxτ)⟩
  rw [hR]
  refine IsPreconnected.biUnion_of_reflTransGen (t := (C : Set (Finset E))) (fun τ hτ ↦
    (convex_sides_inter (P := P) (h.sideTriangle_subset (Finset.mem_filter.1 hτ).1).1).1
      |>.isPreconnected) fun τ hτ τ' hτ' ↦ ?_
  let Rel : Finset E → Finset E → Prop := fun i j ↦
    ((levelSet K P ∩ convexHull ℝ (i : Set E)) ∩
      (levelSet K P ∩ convexHull ℝ (j : Set E))).Nonempty ∧ i ∈ C
  have hstep : ∀ {d σ σ' : Finset E}, d.card = 2 → IsMixed A d → σ ∈ C → σ' ∈ T → d ⊆ σ → d ⊆ σ' →
      σ' ∈ C ∧ Rel σ σ' := by
    intro d σ σ' hd2 hm hσ hσ' hdσ hdσ'
    have hdK : d ∈ K.faces := K.down_closed (h.sideTriangle_subset hσ').1 hdσ'
      (Finset.card_pos.1 (by omega))
    obtain ⟨x, hxd, hx⟩ := (h.exists_zero_iff hdK).2 hm
    obtain ⟨⟨p, hp⟩, q, hq⟩ := hm
    refine ⟨Finset.mem_filter.2 ⟨hσ', ⟨p, Finset.inter_subset_inter_right hdσ' hp⟩,
      ⟨q, Finset.sdiff_subset_sdiff hdσ' subset_rfl hq⟩⟩, ⟨x, ?_, ?_⟩, hσ⟩
    · exact ⟨hx, convexHull_mono (Finset.coe_subset.2 hdσ) (openFace_subset_convexHull d hxd)⟩
    · exact ⟨hx, convexHull_mono (Finset.coe_subset.2 hdσ') (openFace_subset_convexHull d hxd)⟩
  have hedge : ∀ {σ}, σ ∈ C → ∃ d ∈ edges T, IsMixed A d ∧ d ⊆ σ := fun {σ} hσ ↦ by
    obtain ⟨hσT, ⟨p, hp⟩, q, hq⟩ := Finset.mem_filter.1 hσ
    obtain ⟨hp, hpA⟩ := Finset.mem_inter.1 hp
    obtain ⟨hq, hqA⟩ := Finset.mem_sdiff.1 hq
    refine ⟨{p, q}, mem_edges.2 ⟨Finset.card_pair fun he ↦ hqA (he ▸ hpA), σ, hσT, ?_⟩,
      isMixed_pair_iff.2 (iff_of_true hpA hqA), ?_⟩ <;>
        simp [Finset.insert_subset_iff, hp, hq]
  obtain ⟨d, hd, hdm, hdτ⟩ := hedge hτ
  obtain ⟨d', hd', hdm', hdτ'⟩ := hedge hτ'
  have hsup : ∀ {d}, d ∈ edges T → IsMixed A d → d.sup N = 1 := fun hd hm ↦ by
    have := hN.sup_mem _ he _ hd hm
    simp only [Finset.mem_Icc] at this
    omega
  have hpath := hN.joined _ he d hd hdm d' hd' hdm' ((hsup hd hdm).trans (hsup hd' hdm').symm)
  have key : ∀ d'', Relation.ReflTransGen (CutAdj T A) d d'' →
      IsMixed A d'' ∧ d''.card = 2 ∧
        ∃ σ ∈ C, d'' ⊆ σ ∧ Relation.ReflTransGen Rel τ σ := by
    intro d'' hpath
    induction hpath with
    | refl => exact ⟨hdm, (mem_edges.1 hd).1, τ, hτ, hdτ, .refl⟩
    | @tail x z _ hxz ih =>
      obtain ⟨-, -, σ, hσ, hxσ, hτσ⟩ := ih
      obtain ⟨hmx, hmz, hx2, hz2, σ', hσ', hxσ', hzσ'⟩ := hxz
      obtain ⟨hσ'C, hrel⟩ := hstep hx2 hmx hσ hσ' hxσ hxσ'
      exact ⟨hmz, hz2, σ', hσ'C, hzσ', hτσ.tail hrel⟩
  obtain ⟨hm, h2, σ, hσ, hdσ, hτσ⟩ := key d' hpath
  exact hτσ.tail (hstep h2 hm hσ (Finset.mem_filter.1 hτ').1 hdσ hdτ').2

/-- The level on a triangle from the vertex has Euler characteristic one. -/
theorem hasPLEulerChar_arc (he : e ∈ edges (baseTriangles K₀ v hK₀.finite)) :
    HasPLEulerChar (levelSet K P ∩ convexHull ℝ ((insert v e : Finset E) : Set E)) 1 := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (mem_edges.1 he).1
  obtain ⟨hs, hsc, hve, -⟩ := hK₀.sideTriangle he
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hve
  set A := posVertices K P h.finite
  set H := convexHull ℝ ((insert v {a, b} : Finset E) : Set E)
  have hcell := h.subdivision.isCellUnion_biUnion (A := {insert v {a, b}})
    fun q hq ↦ (Finset.mem_singleton.1 hq).symm ▸ hs
  simp only [Finset.set_biUnion_singleton] at hcell
  obtain ⟨L, hL, hLs, hLf⟩ :=
    exists_subcomplex_space h.finite hcell.subset hcell.convexHull_subset
  have hvm : ∀ x ∈ L.space, vertexMap L P x = vertexMap K P x := fun x hx ↦
    Canon.vertexMap_eq_of_subset (fun s hs ↦ ((hLf s).1 hs).1) hx
  set R := levelSet K P ∩ H
  have hR : R = {y | y ∈ L.space ∧ vertexMap L P y = 0} := by
    ext x
    simp only [R, mem_inter_iff, mem_ofPred_eq, levelSet]
    rw [hLs]
    exact ⟨fun hx ↦ ⟨hx.2, (hvm x (hLs.symm ▸ hx.2)).trans hx.1.2⟩,
      fun hx ↦ ⟨⟨hcell.subset hx.1, (hvm x (hLs.symm ▸ hx.1)).symm.trans hx.2⟩, hx.1⟩⟩
  obtain ⟨η, hη, hPη⟩ := exists_le_abs_of_ne_zero hL
    fun s hs ↦ h.ne_zero s ((hLf s).1 hs).1
  have hRc : IsCompact R :=
    (isCompact_levelSet h.finite).inter_right ((Finset.finite_toSet _).isClosed_convexHull ℝ)
  have hlev := (hasPLEulerChar_level (S := R) (t := 0) hL hPη (fun x hx ↦ hR.subset hx) hRc
    ⟨univ, isOpen_univ, by rw [univ_inter, hR]⟩ (by rwa [abs_zero])).1
  have hband : {x | x ∈ levelBand L P η R ∧ vertexMap L P x = 0} = R := by
    ext x
    refine ⟨fun ⟨hx, hx0⟩ ↦ hR.superset ⟨hx.1, hx0⟩, fun hx ↦ ?_⟩
    obtain ⟨hxL, hx0⟩ := hR.subset hx
    refine ⟨⟨hxL, by rw [hx0, abs_zero]; exact hη, ?_⟩, hx0⟩
    rw [← hx0, levelFlow_self]
    exact hx
  rw [hband] at hlev
  -- the crossed faces
  set F := fun ρ : Finset E ↦ (carriedBy h.finite ρ).filter (IsMixed A ·)
  set s := insert v ({a, b} : Finset E) with hs'
  have hset : hL.toFinset.filter (fun d ↦ (openFace d ∩ R).Nonempty) =
      F s ∪ (F {v, a} ∪ F {v, b}) := by
    ext d
    simp only [F, Finset.mem_union, Finset.mem_filter, Set.Finite.mem_toFinset, mem_carriedBy, hLf]
    constructor
    · rintro ⟨⟨hd, hdH⟩, x, hxd, hxR⟩
      have hm := (h.exists_zero_iff hd).1 ⟨x, hxd, hxR.1⟩
      obtain ⟨ρ, hρ, hdρ⟩ := h.subdivision.exists_openFace_subset hd
      have hρs := IsSubdivision.carrier_subset hd hρ hdρ hs hdH
      have hvρ := h.vertex_mem_of_isMixed hd hρ hdρ hm
      have h2 := ((h.isMixed_iff_isCrossed hd).1 hm).two_le_card.trans
        (card_le_of_openFace_subset (K.indep hd) hdρ)
      rcases eq_of_carrier hve hvρ hρs h2 with rfl | rfl | rfl
      exacts [.inl ⟨⟨hd, hdρ⟩, hm⟩, .inr (.inl ⟨⟨hd, hdρ⟩, hm⟩), .inr (.inr ⟨⟨hd, hdρ⟩, hm⟩)]
    · have key : ∀ {ρ}, ρ ⊆ s → (d ∈ K.faces ∧ openFace d ⊆ openFace ρ) ∧ IsMixed A d →
          (d ∈ K.faces ∧ convexHull ℝ (d : Set E) ⊆ H) ∧ (openFace d ∩ R).Nonempty := by
        rintro ρ hρ ⟨⟨hd, hdρ⟩, hm⟩
        have hdH : convexHull ℝ (d : Set E) ⊆ H := (convexHull_subset_of_openFace_subset hdρ).trans
          (convexHull_mono (Finset.coe_subset.2 hρ))
        obtain ⟨x, hxd, hx⟩ := (h.exists_zero_iff hd).2 hm
        exact ⟨⟨hd, hdH⟩, x, hxd, hx, hdH (openFace_subset_convexHull d hxd)⟩
      rintro (hd | hd | hd)
      · exact key subset_rfl hd
      · exact key (by grind) hd
      · exact key (by grind) hd
  have hdisj : ∀ {ρ ρ'}, ρ ∈ K₀.faces → ρ' ∈ K₀.faces → ρ ≠ ρ' → Disjoint (F ρ) (F ρ') :=
    fun {ρ ρ'} hρ hρ' hne ↦ Finset.disjoint_left.2 fun d hd hd' ↦ by
      rw [Finset.mem_filter, mem_carriedBy] at hd hd'
      obtain ⟨x, hx⟩ := openFace_nonempty (K.nonempty_of_mem_faces hd.1.1)
      exact hne (face_eq_of_mem_openFace hρ hρ' (hd.1.2 hx) (hd'.1.2 hx))
  have hva : ({v, a} : Finset E) ∈ K₀.faces := K₀.down_closed hs (by grind) (by simp)
  have hvb : ({v, b} : Finset E) ∈ K₀.faces := K₀.down_closed hs (by grind) (by simp)
  have hsegsum : ∀ x ∈ ({a, b} : Finset E), alternatingCount (F {v, x}) = 1 := by
    intro x hx
    have hw := vertices_edges_subset (mem_vertices.2 ⟨_, he, hx⟩)
    rw [alternatingCount, Finset.sum_congr rfl (g := fun _ ↦ (1 : ℤ)) fun d hd ↦ by
      rw [Finset.mem_filter, mem_carriedBy] at hd
      have h2 := card_le_of_openFace_subset (K.indep hd.1.1) hd.1.2
      rw [Finset.card_pair (hK₀.segment_mem hw).2] at h2
      have := ((h.isMixed_iff_isCrossed hd.1.1).1 hd.2).two_le_card
      rw [show d.card = 2 by omega]
      norm_num]
    simp [F, A, hN.segment_card x hw]
  have hdisj₁ : Disjoint (F s) (F {v, a} ∪ F {v, b}) := Finset.disjoint_union_right.2
    ⟨hdisj hs hva fun he ↦ by rw [he, Finset.card_pair hve.1] at hsc; omega,
      hdisj hs hvb fun he ↦ by rw [he, Finset.card_pair hve.2] at hsc; omega⟩
  have hdisj₂ : Disjoint (F {v, a}) (F {v, b}) := hdisj hva hvb fun he ↦ by
    have : a ∈ ({v, b} : Finset E) := he ▸ by simp
    grind
  convert hlev using 1
  rw [crossingSum, hset, Finset.sum_union hdisj₁, Finset.sum_union hdisj₂]
  have h1 := h.alternatingCount_sideTriangle hK₀ hN he
  have h2 := hsegsum a (by simp)
  have h3 := hsegsum b (by simp)
  simp only [alternatingCount] at h1 h2 h3
  simp only [F, s, A] at h1 h2 h3 ⊢
  rw [h1, h2, h3]
  norm_num

end IsSignedSubdivision

end Canon.Ends
