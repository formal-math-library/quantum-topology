/-
The closed star of a boundary vertex as a pyramid, with a count of affine pieces.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SolidTorus.DiscStraighten
import Canon.Lemmas.LowDimensionalTopology.Tower.CollarPush
import Canon.Lemmas.LowDimensionalTopology.Tower.ConeMap
import Canon.Other.Proofs.Lemmas.Manifold.PL.BoundaryTriangles
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Polyhedral

/-!
# The star of a boundary vertex as a pyramid

Let `K` be a finite complex whose space is a three-manifold with boundary, and `v` a vertex of a
boundary triangle.  The link of `v` is a disc, which is straightened to a triangle with boundedly
many pieces; coning carries the closed star of `v` onto the pyramid over the triangle, the height
being the barycentric coordinate at `v`.  The boundary triangles at `v` are the part over the roof.

## Main definitions

* `LowDimensionalTopology.Tower.starAt`: the closed star of a vertex.
* `LowDimensionalTopology.Tower.boundaryStarAt`: its part in the boundary triangles at the vertex.

## Main results

* `LowDimensionalTopology.Tower.exists_starChart`: **the chart of the star**.
-/

open Set
open Canon Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : Geometry.SimplicialComplex ℝ E} {v : E}

/-- The closed star of `v`: the union of the tetrahedra at `v`. -/
def starAt (hK : K.faces.Finite) (v : E) : Set E :=
  ⋃ q ∈ linkTriangles hK v, convexHull ℝ ((insert v q : Finset E) : Set E)

/-- The union of the boundary triangles at `v`. -/
def boundaryStarAt (hK : K.faces.Finite) (v : E) : Set E :=
  ⋃ t ∈ (boundaryTriangles (topFaces hK 3)).filter (v ∈ ·), convexHull ℝ (t : Set E)

omit [FiniteDimensional ℝ E] in
/-- The hull of a vertex and a set is the cone over the hull of the set. -/
theorem convexHull_insert_eq_coneOver (v : E) {q : Finset E} (hq : q.Nonempty) :
    convexHull ℝ ((insert v q : Finset E) : Set E) =
      Port.coneOver v (convexHull ℝ (q : Set E)) := by
  rw [Finset.coe_insert, convexHull_insert (Finset.coe_nonempty.2 hq), convexJoin_singleton_left]
  ext x
  simp only [mem_iUnion, segment_eq_image', mem_image, Port.coneOver, mem_prod, Prod.exists]
  constructor
  · rintro ⟨y, hy, r, hr, rfl⟩
    exact ⟨y, r, ⟨hy, hr⟩, rfl⟩
  · rintro ⟨y, r, ⟨hy, hr⟩, rfl⟩
    exact ⟨y, hy, r, hr, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- An edge of the link lies in one link triangle exactly when with the vertex it is a boundary
triangle. -/
theorem mem_boundary_linkTriangles_iff (hK : K.faces.Finite) {e : Finset E} :
    e ∈ TriangleSurface.boundary (linkTriangles hK v) ↔
      v ∉ e ∧ insert v e ∈ boundaryTriangles (topFaces hK 3) := by
  simp only [TriangleSurface.boundary, Finset.mem_filter]
  constructor
  · rintro ⟨he, hd⟩
    obtain ⟨hve, hc, -⟩ := mem_edges_link.1 he
    refine ⟨hve, mem_boundaryTriangles.2 ⟨by rw [Finset.card_insert_of_notMem hve, hc], ?_⟩⟩
    rw [TriangleSurface.degree, ← degree_linkTriangles hK hve]
    exact hd
  · rintro ⟨hve, ht⟩
    obtain ⟨hc, hd⟩ := mem_boundaryTriangles.1 ht
    have hd' : TriangleSurface.degree (linkTriangles hK v) e = 1 := by
      rw [degree_linkTriangles hK hve]
      exact hd
    obtain ⟨q, hq⟩ := Finset.card_pos.1 (hd'.symm ▸ one_pos : 0 < TriangleSurface.degree _ e)
    obtain ⟨hq, heq⟩ := Finset.mem_filter.1 hq
    refine ⟨mem_edges.2 ⟨?_, q, hq, heq⟩, hd'⟩
    rw [Finset.card_insert_of_notMem hve] at hc
    omega

/-- The link of a vertex of a boundary triangle is a disc. -/
theorem isDisc_linkTriangles (hK : K.faces.Finite)
    (hM : IsTopologicalManifoldWithBoundary 3 K.space) {t : Finset E}
    (ht : t ∈ boundaryTriangles (topFaces hK 3)) (hvt : v ∈ t) :
    IsDisc (linkTriangles hK v) := by
  have htK : t ∈ K.faces := ((mem_boundaryTriangles_topFaces hK).1 ht).1
  have hv : {v} ∈ K.faces :=
    K.down_closed htK (Finset.singleton_subset_iff.2 hvt) (Finset.singleton_nonempty v)
  refine (isDisc_linkTriangles_or_isSphere hK hM hv).resolve_right fun h => ?_
  exact Finset.eq_empty_iff_forall_notMem.1 h.2.2.1 (t.erase v)
    ((mem_boundary_linkTriangles_iff hK).2
      ⟨Finset.notMem_erase v t, by rwa [Finset.insert_erase hvt]⟩)

omit [FiniteDimensional ℝ E] in
/-- On a segment from the vertex into the link the coordinate at the vertex is affine. -/
theorem bary_vertex_combo {q : Finset E} (hvq : v ∉ q) (hq : insert v q ∈ K.faces) {y : E}
    (hy : y ∈ convexHull ℝ (q : Set E)) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    bary K v (v + r • (y - v)) = 1 - r := by
  obtain ⟨w, hw, hw1, rfl⟩ := Finset.mem_convexHull'.1 hy
  set u : E → ℝ := fun z => if z = v then 1 - r else r * w z
  have hu : ∀ z ∈ q, u z = r * w z := fun z hz =>
    if_neg (ne_of_mem_of_not_mem hz hvq)
  have hsum : ∑ z ∈ insert v q, u z = 1 := by
    rw [Finset.sum_insert hvq, Finset.sum_congr rfl hu, ← Finset.mul_sum, hw1, mul_one]
    simp [u]
  have hpt : ∑ z ∈ insert v q, u z • z = v + r • (∑ z ∈ q, w z • z - v) := by
    rw [Finset.sum_insert hvq, Finset.sum_congr rfl fun z hz => by rw [hu z hz, mul_smul],
      ← Finset.smul_sum]
    simp only [u, if_pos, sub_smul, one_smul, smul_sub]
    abel
  rw [← hpt, bary_eq hq (fun z hz => ?_) hsum]
  · simp [u]
  · rcases Finset.mem_insert.1 hz with rfl | hz
    · simpa [u] using hr.2
    · rw [hu z hz]
      exact mul_nonneg hr.1 (hw z hz)

/-- The pyramid is the cone over the triangle from the point above its centre. -/
theorem coneOver_eq_pyramid (b : AffineBasis (Fin 3) ℝ (Fin 2 → ℝ)) :
    Port.coneOver (coneCentre b, (1 : ℝ))
        ((fun z => (z, (0 : ℝ))) '' convexHull ℝ (range b)) = pyramid b := by
  have hat : ∀ r z, (coneCentre b, (1 : ℝ)) + r • ((z, (0 : ℝ)) - (coneCentre b, (1 : ℝ))) =
      (coneAt b r z, 1 - r) := fun r z => by
    ext <;> simp [coneAt, sub_eq_add_neg]
  ext q
  constructor
  · rintro ⟨⟨p, r⟩, ⟨⟨z, hz, rfl⟩, hr⟩, rfl⟩
    simp only [hat]
    refine ⟨sub_nonneg.2 hr.2, ?_⟩
    rw [coneLevel_coneAt b hr.1]
    have := (coneLevel_le_one_iff b).2 hz
    nlinarith [hr.1]
  · rintro ⟨h0, h1⟩
    have hz : ∃ z ∈ convexHull ℝ (range b), coneAt b (1 - q.2) z = q.1 := by
      rcases (show 0 ≤ 1 - q.2 by linarith [coneLevel_nonneg b q.1]).eq_or_lt with h | h
      · refine ⟨coneCentre b, (coneLevel_le_one_iff b).1 ?_, ?_⟩
        · have : coneLevel b (coneAt b 0 (coneCentre b)) = 0 := by
            rw [coneLevel_coneAt b le_rfl, zero_mul]
          rw [coneAt, zero_smul, add_zero] at this
          rw [this]
          exact zero_le_one
        · rw [eq_coneCentre b (le_antisymm (by linarith) (coneLevel_nonneg b q.1)), coneAt,
            sub_self, smul_zero, add_zero]
      · refine ⟨coneAt b (1 - q.2)⁻¹ q.1, (coneLevel_le_one_iff b).1 ?_, ?_⟩
        · rw [coneLevel_coneAt b (inv_nonneg.2 h.le), inv_mul_le_iff₀ h, mul_one]
          linarith
        · simp only [coneAt, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ h.ne', one_smul,
            add_sub_cancel]
    obtain ⟨z, hz, hq⟩ := hz
    refine ⟨((z, 0), 1 - q.2), ⟨mem_image_of_mem _ hz,
      by linarith [coneLevel_nonneg b q.1], by linarith⟩, ?_⟩
    simp only [hat, hq, sub_sub_cancel]

/-- **The chart of the star.**  The closed star of a vertex of a boundary triangle is carried onto
a pyramid, its height the coordinate at the vertex and the boundary triangles at the vertex the
part over the roof, with a number of pieces bounded in the number of link triangles. -/
theorem exists_starChart (hK : K.faces.Finite)
    (hM : IsTopologicalManifoldWithBoundary 3 K.space) {t : Finset E}
    (ht : t ∈ boundaryTriangles (topFaces hK 3)) (hvt : v ∈ t) {n : ℕ}
    (hn : (linkTriangles hK v).card ≤ n) :
    ∃ (b : AffineBasis (Fin 3) ℝ (Fin 2 → ℝ)) (chart : E → (Fin 2 → ℝ) × ℝ)
      (e : (Fin 2 → ℝ) × ℝ → E),
      BijOn chart (starAt hK v) (pyramid b) ∧ ContinuousOn chart (starAt hK v) ∧
      HasPiecesOn ((n + 1) * 3 ^ ((Module.finrank ℝ E + 20) * 16 ^ n)) chart (starAt hK v) ∧
      LeftInvOn e chart (starAt hK v) ∧ ContinuousOn e (pyramid b) ∧
      HasPiecesOn ((n + 1) * 3 ^ ((Module.finrank ℝ E + 20) * 16 ^ n)) e (pyramid b) ∧
      (∀ x ∈ starAt hK v, (chart x).2 = bary K v x) ∧
      boundaryStarAt hK v =
        {x | x ∈ starAt hK v ∧ (chart x).2 = 1 - coneLevel b (chart x).1} := by
  set T := linkTriangles hK v
  have hT : IsDisc T := isDisc_linkTriangles hK hM ht hvt
  have hmem : ∀ {q}, q ∈ T → v ∉ q ∧ insert v q ∈ K.faces ∧ q.card = 3 :=
    fun hq => (mem_linkTriangles hK).1 hq
  have hface : ∀ {q}, q ∈ T → q ∈ K.faces := fun {q} hq => by
    obtain ⟨-, h, hc⟩ := hmem hq
    exact K.down_closed h (Finset.subset_insert v q) (Finset.card_pos.1 (by omega))
  obtain ⟨b, hb⟩ := exists_isStraightened_disc hT (g := fun x : E => x)
    (fun q hq => K.indep (hface hq)) (fun s hs q hq => by
      simp only [image_id', Finset.coe_inter]
      exact K.inter_subset_convexHull (hface hs) (hface hq))
  simp only [image_id'] at hb
  set D : Set E := ⋃ q ∈ T, convexHull ℝ (q : Set E)
  set B : Set E := ⋃ e ∈ TriangleSurface.boundary T, convexHull ℝ (e : Set E)
  have hK' : 3 ^ ((Module.finrank ℝ E + 20) * 16 ^ T.card) ≤
      3 ^ ((Module.finrank ℝ E + 20) * 16 ^ n) :=
    Nat.pow_le_pow_right three_pos (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hn))
  obtain ⟨hBD, h, hi, hinv, hbij, hrim, hc, hic, hh, hhi⟩ := hb.mono hK'
  set Δ := convexHull ℝ (range b)
  set P : ℕ := 3 ^ ((Module.finrank ℝ E + 20) * 16 ^ n)
  -- the star is the cone over the link
  have hstar : starAt hK v = Port.coneOver v D := by
    simp only [starAt, D, Port.coneOver, iUnion_prod_const, image_iUnion₂]
    refine iUnion₂_congr fun q hq => ?_
    exact convexHull_insert_eq_coneOver v (Finset.card_pos.1 (by rw [(hmem hq).2.2]; omega))
  have hD : ∀ {y}, y ∈ D → ∃ q ∈ T, y ∈ convexHull ℝ (q : Set E) := fun hy => by
    obtain ⟨q, hq, hy⟩ := mem_iUnion₂.1 hy
    exact ⟨q, hq, hy⟩
  have hbary : ∀ {y}, y ∈ D → ∀ {r : ℝ}, r ∈ Icc (0 : ℝ) 1 →
      bary K v (v + r • (y - v)) = 1 - r := fun {y} hy {r} hr => by
    obtain ⟨q, hq, hy⟩ := hD hy
    exact bary_vertex_combo (hmem hq).1 (hmem hq).2.1 hy hr
  have huniq : ∀ y ∈ D, ∀ z ∈ D, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ r ∈ Ioc (0 : ℝ) 1,
      v + s • (y - v) = v + r • (z - v) → y = z ∧ s = r := by
    intro y hy z hz s hs r hr he
    have e1 := hbary hy (Ioc_subset_Icc_self hs)
    rw [he, hbary hz (Ioc_subset_Icc_self hr)] at e1
    obtain rfl : s = r := by linarith
    exact ⟨sub_left_injective (smul_right_injective E hs.1.ne' (add_left_cancel he)), rfl⟩
  -- the coordinate away from the vertex is affine on each tetrahedron
  have hfun : ∀ j : Fin T.card, ∃ l : E →ᵃ[ℝ] ℝ, l v = 0 ∧
      ∀ y ∈ convexHull ℝ ((T.equivFin.symm j : Finset E) : Set E), l y = 1 := fun j => by
    obtain ⟨hvq, hq, -⟩ := hmem (T.equivFin.symm j).2
    obtain ⟨g, hg⟩ := exists_affine_interpolation (K.indep hq)
      (fun z => if z = v then (0 : ℝ) else 1)
    refine ⟨g, (hg v (Finset.mem_insert_self v _)).trans (if_pos rfl), fun y hy => ?_⟩
    obtain ⟨w, -, hw1, rfl⟩ := Finset.mem_convexHull'.1 hy
    show g (∑ z ∈ (T.equivFin.symm j : Finset E), w z • z) = 1
    rw [affine_sum_smul g hw1, Finset.sum_congr rfl fun z hz => by
      rw [hg z (Finset.mem_insert_of_mem hz), if_neg fun e => hvq (by simpa [e] using hz),
        smul_eq_mul, mul_one], hw1]
  choose l hl0 hl1 using hfun
  have hℓ : ∀ y ∈ D, ∃ j, l j v = 0 ∧ l j y = 1 := fun y hy => by
    obtain ⟨q, hq, hy⟩ := hD hy
    exact ⟨T.equivFin ⟨q, hq⟩, hl0 _, hl1 _ y (by simpa using hy)⟩
  have hDc : IsCompact D := hb.isCompact
  -- the two cone maps
  let a : (Fin 2 → ℝ) × ℝ := (coneCentre b, 1)
  let Δ₀ : Set ((Fin 2 → ℝ) × ℝ) := (fun z => (z, (0 : ℝ))) '' Δ
  have hφ : HasPiecesOn P (fun y => ((h y, (0 : ℝ)) : (Fin 2 → ℝ) × ℝ)) D :=
    (hh.affine_comp (LinearMap.inl ℝ (Fin 2 → ℝ) ℝ).toAffineMap).congr fun y _ => rfl
  obtain ⟨chart, hchK, hchc, hval⟩ := exists_coneOver_map hDc
    (hc.prodMk continuousOn_const) hφ v a hℓ huniq
  have hψ : HasPiecesOn P (fun p : (Fin 2 → ℝ) × ℝ => hi p.1) Δ₀ := by
    refine ((hhi.comp (hasPiecesOn_affine (LinearMap.fst ℝ (Fin 2 → ℝ) ℝ).toAffineMap Δ₀)
      ?_).mono (mul_one P).le).congr fun p _ => rfl
    rintro _ ⟨z, hz, rfl⟩
    exact hz
  have huniq' : ∀ y ∈ Δ₀, ∀ z ∈ Δ₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ r ∈ Ioc (0 : ℝ) 1,
      a + s • (y - a) = a + r • (z - a) → y = z ∧ s = r := by
    rintro _ ⟨y, -, rfl⟩ _ ⟨z, -, rfl⟩ s hs r hr he
    have h2 := congrArg Prod.snd he
    simp only [a, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul] at h2
    obtain rfl : s = r := by linarith
    exact ⟨sub_left_injective (smul_right_injective _ hs.1.ne' (add_left_cancel he)), rfl⟩
  obtain ⟨e, heK, hec, hval'⟩ := exists_coneOver_map (φ := fun p => hi p.1) (L := 1)
    (ℓ := fun _ => AffineMap.const ℝ _ (1 : ℝ) - (LinearMap.snd ℝ (Fin 2 → ℝ) ℝ).toAffineMap)
    (((finite_range b).isCompact_convexHull ℝ).image (by fun_prop))
    (hic.comp (f := Prod.fst) continuousOn_fst (by rintro _ ⟨z, hz, rfl⟩; exact hz)) hψ a v
    (fun y hy => ⟨0, by simp [a], by obtain ⟨z, -, rfl⟩ := hy; simp⟩) huniq'
  have hcone : Port.coneOver a Δ₀ = pyramid b := coneOver_eq_pyramid b
  have hchart : ∀ y ∈ D, ∀ r ∈ Icc (0 : ℝ) 1,
      chart (v + r • (y - v)) = (coneAt b r (h y), 1 - r) := fun y hy r hr => by
    rw [hval y hy r hr]
    ext <;> simp [a, coneAt, sub_eq_add_neg]
  have hbase : BijOn (fun y => (h y, (0 : ℝ))) D Δ₀ :=
    (BijOn.mk (mapsTo_image _ _) (fun y _ z _ e => congrArg Prod.fst e)
      (surjOn_image _ _)).comp hbij
  rw [hstar]
  refine ⟨b, chart, e, ?_, hchc, hchK.mono ?_, ?_, hcone ▸ hec, hcone ▸ heK.mono ?_, ?_, ?_⟩
  · rw [← hcone]
    exact bijOn_coneOver hbase (fun ⟨z, _, hz⟩ => zero_ne_one (congrArg Prod.snd hz)) huniq' hval
  · rw [mul_comm]
    exact Nat.mul_le_mul (hn.trans n.le_succ) le_rfl
  · rintro _ ⟨⟨y, r⟩, ⟨hy, hr⟩, rfl⟩
    show e (chart (v + r • (y - v))) = _
    rw [hval y hy r hr, hval' (h y, 0) (mem_image_of_mem _ (hbij.mapsTo hy)) r hr, hinv.left hy]
  · rw [mul_one]
    exact Nat.le_mul_of_pos_left P n.succ_pos
  · rintro _ ⟨⟨y, r⟩, ⟨hy, hr⟩, rfl⟩
    show (chart (v + r • (y - v))).2 = bary K v (v + r • (y - v))
    rw [hchart y hy r hr, hbary hy hr]
  · -- the roof
    have hroof : ∀ y ∈ D, ∀ r ∈ Icc (0 : ℝ) 1, ((chart (v + r • (y - v))).2 =
        1 - coneLevel b (chart (v + r • (y - v))).1 ↔ r = 0 ∨ y ∈ B) := fun y hy r hr => by
      rw [hchart y hy r hr]
      simp only [coneLevel_coneAt b hr.1, sub_right_inj]
      rw [← hbij.injOn.mem_image_iff hBD hy, hrim, ← coneLevel_eq_one_iff]
      rcases eq_or_ne r 0 with rfl | h
      · simp
      · simp [h, eq_comm]
    have hsub : ∀ {e : Finset E}, e ∈ TriangleSurface.boundary T →
        convexHull ℝ (e : Set E) ⊆ B := fun he =>
      subset_biUnion_of_mem (u := fun e : Finset E => convexHull ℝ (e : Set E)) he
    have hcone' : ∀ {s : Finset E}, s ∈ boundaryTriangles (topFaces hK 3) → v ∈ s →
        s.erase v ∈ TriangleSurface.boundary T ∧
          convexHull ℝ (s : Set E) = Port.coneOver v (convexHull ℝ (s.erase v : Set E)) :=
      fun {s} hs hvs => by
        refine ⟨(mem_boundary_linkTriangles_iff hK).2 ⟨Finset.notMem_erase v s,
          by rwa [Finset.insert_erase hvs]⟩, ?_⟩
        conv_lhs => rw [← Finset.insert_erase hvs]
        refine convexHull_insert_eq_coneOver v (Finset.card_pos.1 ?_)
        rw [Finset.card_erase_of_mem hvs, (mem_boundaryTriangles.1 hs).1]
        norm_num
    ext x
    simp only [boundaryStarAt, mem_iUnion₂, Finset.mem_filter, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨s, ⟨hs, hvs⟩, hx⟩
      obtain ⟨he, hhull⟩ := hcone' hs hvs
      rw [hhull] at hx
      obtain ⟨⟨y, r⟩, ⟨hy, hr⟩, rfl⟩ := hx
      exact ⟨Port.add_smul_mem_coneOver (hBD (hsub he hy)) hr,
        (hroof y (hBD (hsub he hy)) r hr).2 (Or.inr (hsub he hy))⟩
    · rintro ⟨⟨⟨y, r⟩, ⟨hy, hr⟩, rfl⟩, hx⟩
      rcases (hroof y hy r hr).1 hx with rfl | hyB
      · exact ⟨t, ⟨ht, hvt⟩, by simpa using subset_convexHull ℝ (t : Set E) hvt⟩
      · obtain ⟨e, he, hye⟩ := mem_iUnion₂.1 hyB
        obtain ⟨hve, hs⟩ := (mem_boundary_linkTriangles_iff hK).1 he
        refine ⟨insert v e, ⟨hs, Finset.mem_insert_self v e⟩, ?_⟩
        rw [(hcone' hs (Finset.mem_insert_self v e)).2, Finset.erase_insert hve]
        exact Port.add_smul_mem_coneOver hye hr

end LowDimensionalTopology.Tower
