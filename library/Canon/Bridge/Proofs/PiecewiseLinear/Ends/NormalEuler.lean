import Canon.Bridge.Proofs.PiecewiseLinear.Ends.BoundaryClasses
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.NormalCount
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.SurfaceParts

/-!
# A connected level in normal position

Over each triangle of the base the level has one rim circle for each number from one to the number
of crossings, each component capping the circles it contains.  As the level is connected, the
components tie these numbers together, which bounds the Euler characteristic.

* `Canon.Ends.IsSignedSubdivision.eulerChar_le_of_crossingHeight`: the bound.
* `Canon.Ends.IsSignedSubdivision.isDisc_pieceSurface`: with one crossing and equality, discs.
-/

noncomputable section

open Set Geometry

namespace Canon.Ends

open TriangleSurface

/-- The crossing number of a cut edge given by its two ends. -/
def pairSup {α : Type*} [DecidableEq α] (N : α → ℕ) (p : α × α) : ℕ :=
  ({p.1, p.2} : Finset α).sup N

/-- The crossing numbers on the rim of a set of triangles of a level. -/
def rimIndices {α : Type*} [DecidableEq α] (N : α → ℕ) (C : Finset (Finset (α × α))) : Finset ℕ :=
  (vertices (boundary C)).image (pairSup N)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [LinearOrder E] {K₀ K : SimplicialComplex ℝ E} {v : E} {P : E → ℝ} {pos : Prop} {k : ℕ}
  {N : E → ℕ} {t e d : Finset E} {p p' : E × E} {C : Finset (Finset (E × E))}

namespace IsSignedSubdivision

variable (hK₀ : IsConeOnSurface K₀ v) (h : IsSignedSubdivision K₀ K v P pos)
  (hN : IsCrossingHeight h.finite v (baseTriangles K₀ v hK₀.finite) (posVertices K P h.finite) k N)
include hK₀ h

/-- A rim edge of the level over a triangle is cut from a triangle over one of its edges. -/
theorem mem_boundary_pieceSurface (ht : t ∈ baseTriangles K₀ v hK₀.finite)
    {X : Finset (E × E)} :
    X ∈ boundary (pieceSurface h.finite P v t) ↔
      ∃ e ∈ edges (baseTriangles K₀ v hK₀.finite), e ⊆ t ∧
        ∃ u ∈ sideTriangles h.finite v e, IsMixed (posVertices K P h.finite) u ∧
          X = grid (posVertices K P h.finite) u := by
  rw [pieceSurface, mem_boundary_frontier fun q hq ↦ (mem_pieceTetrahedra.1 hq).1.2]
  constructor
  · rintro ⟨u, hu, hm, hd, rfl⟩
    obtain ⟨e, he, het, hue⟩ := (h.degree_pieceTetrahedra_eq_one_iff hK₀ ht hu hm).1 hd
    exact ⟨e, he, het, u, hue, hm, rfl⟩
  · rintro ⟨e, he, het, u, hue, hm, rfl⟩
    have hu := (h.sideTriangle_subset hue).2.1
    exact ⟨u, hu, hm, (h.degree_pieceTetrahedra_eq_one_iff hK₀ ht hu hm).2 ⟨e, he, het, hue⟩, rfl⟩

/-- A cut edge over an edge of a triangle gives a point on the rim of the level over it. -/
theorem exists_rim_vertex (ht : t ∈ baseTriangles K₀ v hK₀.finite)
    (he : e ∈ edges (baseTriangles K₀ v hK₀.finite)) (het : e ⊆ t)
    (hd : d ∈ edges (sideTriangles h.finite v e)) (hm : IsMixed (posVertices K P h.finite) d) :
    ∃ p ∈ vertices (boundary (pieceSurface h.finite P v t)), ({p.1, p.2} : Finset E) = d := by
  obtain ⟨hc, u, hu, hdu⟩ := mem_edges.1 hd
  obtain ⟨a, ha⟩ := hm.1
  obtain ⟨b, hb⟩ := hm.2
  have ha' := Finset.mem_inter.1 ha
  have hb' := Finset.mem_sdiff.1 hb
  have hmu : IsMixed (posVertices K P h.finite) u :=
    ⟨⟨a, Finset.mem_inter.2 ⟨hdu ha'.1, ha'.2⟩⟩, ⟨b, Finset.mem_sdiff.2 ⟨hdu hb'.1, hb'.2⟩⟩⟩
  refine ⟨(a, b), mem_vertices.2 ⟨_, (h.mem_boundary_pieceSurface hK₀ ht).2
    ⟨e, he, het, u, hu, hmu, rfl⟩, Finset.mem_product.2
      ⟨Finset.mem_inter.2 ⟨hdu ha'.1, ha'.2⟩, Finset.mem_sdiff.2 ⟨hdu hb'.1, hb'.2⟩⟩⟩, ?_⟩
  refine Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, ha'.1, hb'.1]) ?_
  rw [Finset.card_pair fun hab : a = b ↦ hb'.2 (hab ▸ ha'.2), hc]

/-- A point on the rim is a cut edge over an edge of the triangle. -/
theorem exists_side_of_rim_vertex (ht : t ∈ baseTriangles K₀ v hK₀.finite)
    (hp : p ∈ vertices (boundary (pieceSurface h.finite P v t))) :
    ∃ e ∈ edges (baseTriangles K₀ v hK₀.finite), e ⊆ t ∧
      ({p.1, p.2} : Finset E) ∈ edges (sideTriangles h.finite v e) ∧
      IsMixed (posVertices K P h.finite) ({p.1, p.2} : Finset E) ∧
      p.1 ∈ posVertices K P h.finite ∧ p.2 ∉ posVertices K P h.finite := by
  obtain ⟨X, hX, hpX⟩ := mem_vertices.1 hp
  obtain ⟨e, he, het, u, hu, -, rfl⟩ := (h.mem_boundary_pieceSurface hK₀ ht).1 hX
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hpX
  rw [Finset.mem_inter] at h1
  rw [Finset.mem_sdiff] at h2
  refine ⟨e, he, het, mem_edges.2 ⟨Finset.card_pair fun h' ↦ h2.2 (h' ▸ h1.2), u, hu, ?_⟩,
    isMixed_pair_iff.2 (iff_of_true h1.2 h2.2), h1.2, h2.2⟩
  simp [Finset.insert_subset_iff, h1.1, h2.1]

include hN

/-- The crossing number is constant along each rim edge. -/
theorem pairSup_eq_of_mem_boundary (ht : t ∈ baseTriangles K₀ v hK₀.finite) {X : Finset (E × E)}
    (hX : X ∈ boundary (pieceSurface h.finite P v t)) (hp : p ∈ X) (hp' : p' ∈ X) :
    pairSup N p = pairSup N p' := by
  obtain ⟨e, he, -, u, hu, -, rfl⟩ := (h.mem_boundary_pieceSurface hK₀ ht).1 hX
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
  obtain ⟨h1', h2'⟩ := Finset.mem_product.1 hp'
  have heq : ∀ {x y}, x ∈ u → y ∈ u →
      (x ∈ posVertices K P h.finite ↔ y ∈ posVertices K P h.finite) → N x = N y := by
    intro x y hx hy hiff
    rcases eq_or_ne x y with rfl | hne
    · rfl
    have := hN.step e he x y hne (mem_edges.2 ⟨Finset.card_pair hne, u, hu,
      by simp [Finset.insert_subset_iff, hx, hy]⟩)
    rwa [if_neg (by rw [isMixed_pair_iff]; tauto)] at this
  rw [Finset.mem_inter] at h1 h1'
  rw [Finset.mem_sdiff] at h2 h2'
  simp only [pairSup, Finset.sup_insert, Finset.sup_singleton,
    heq h1.1 h1'.1 (iff_of_true h1.2 h1'.2), heq h2.1 h2'.1 (iff_of_false h2.2 h2'.2)]

/-- The crossing numbers on the rim lie between one and the number of crossings. -/
theorem rimIndices_subset (ht : t ∈ baseTriangles K₀ v hK₀.finite)
    (hC : C ∈ (pieceSurface h.finite P v t).image (component (pieceSurface h.finite P v t))) :
    rimIndices N C ⊆ Finset.Icc 1 k := by
  obtain ⟨Y, -, rfl⟩ := Finset.mem_image.1 hC
  intro i hi
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hi
  obtain ⟨X, hX, hpX⟩ := mem_vertices.1 hp
  obtain ⟨e, he, -, hd, hm, -⟩ := h.exists_side_of_rim_vertex hK₀ ht (mem_vertices.2 ⟨X,
    (((h.isSurface_pieceSurface hK₀ ht).isSaturated_component Y).mem_boundary_iff.1 hX).1, hpX⟩)
  exact hN.sup_mem e he _ hd hm

/-- Two points of the rim with one crossing number lie in one component. -/
theorem component_eq_of_pairSup_eq (ht : t ∈ baseTriangles K₀ v hK₀.finite)
    {Y Y' : Finset (E × E)}
    (hp : p ∈ vertices (boundary (component (pieceSurface h.finite P v t) Y)))
    (hp' : p' ∈ vertices (boundary (component (pieceSurface h.finite P v t) Y')))
    (heq : pairSup N p = pairSup N p') :
    component (pieceSurface h.finite P v t) Y = component (pieceSurface h.finite P v t) Y' := by
  have hS := h.isSurface_pieceSurface hK₀ ht
  set S := pieceSurface h.finite P v t
  set A := posVertices K P h.finite
  have hrim : ∀ {q Z}, q ∈ vertices (boundary (component S Z)) → q ∈ vertices (boundary S) := by
    intro q Z hq
    obtain ⟨X, hX, hqX⟩ := mem_vertices.1 hq
    exact mem_vertices.2 ⟨X, ((hS.isSaturated_component Z).mem_boundary_iff.1 hX).1, hqX⟩
  -- the points of an edge are crossed together
  let Cross : Finset E → Prop := fun d ↦
    ∀ q : E × E, q.1 ∈ A → q.2 ∉ A → ({q.1, q.2} : Finset E) = d → q ∈ vertices (component S Y)
  have hone : ∀ {q : E × E}, q ∈ vertices (component S Y) → q.1 ∈ A → q.2 ∉ A →
      Cross {q.1, q.2} := by
    intro q hq h1 h2 r hr1 hr2 hreq
    suffices r = q by rwa [this]
    have ha : r.1 ∈ ({q.1, q.2} : Finset E) := hreq ▸ by simp
    have hb : r.2 ∈ ({q.1, q.2} : Finset E) := hreq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    exact Prod.ext (ha.resolve_right fun hh ↦ h2 (hh ▸ hr1))
      (hb.resolve_left fun hh ↦ hr2 (hh ▸ h1))
  have hadj : ∀ {e}, e ∈ edges (baseTriangles K₀ v hK₀.finite) → e ⊆ t → ∀ {d d'},
      Relation.ReflTransGen (CutAdj (sideTriangles h.finite v e) A) d d' → Cross d → Cross d' := by
    intro e he het d d' hdd hd
    induction hdd with
    | refl => exact hd
    | @tail x y _ hxy ih =>
      intro q hq1 hq2 hqy
      obtain ⟨hmx, -, hx2, -, u, hu, hxu, hyu⟩ := hxy
      obtain ⟨a, ha⟩ := hmx.1
      obtain ⟨b, hb⟩ := hmx.2
      have ha' := Finset.mem_inter.1 ha
      have hb' := Finset.mem_sdiff.1 hb
      have hr : (a, b) ∈ vertices (component S Y) := ih (a, b) ha'.2 hb'.2
        (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, ha'.1, hb'.1])
          (by rw [Finset.card_pair fun hab : a = b ↦ hb'.2 (hab ▸ ha'.2), hx2]))
      have hqu : ({q.1, q.2} : Finset E) ⊆ u := hqy.symm ▸ hyu
      have hmu : IsMixed A u :=
        ⟨⟨a, Finset.mem_inter.2 ⟨hxu ha'.1, ha'.2⟩⟩, ⟨b, Finset.mem_sdiff.2 ⟨hxu hb'.1, hb'.2⟩⟩⟩
      have hX : grid A u ∈ boundary S :=
        (h.mem_boundary_pieceSurface hK₀ ht).2 ⟨e, he, het, u, hu, hmu, rfl⟩
      obtain ⟨-, Z, hZ, hXZ⟩ := mem_edges.1 (mem_boundary.1 hX).1
      have hmem : ∀ {x y : E}, x ∈ u → x ∈ A → y ∈ u → y ∉ A → (x, y) ∈ Z := fun hx hxA hy hyA ↦
        hXZ (Finset.mem_product.2 ⟨Finset.mem_inter.2 ⟨hx, hxA⟩, Finset.mem_sdiff.2 ⟨hy, hyA⟩⟩)
      exact mem_vertices.2 ⟨Z, (hS.isSaturated_component Y).2 Z hZ (a, b)
        (hmem (hxu ha'.1) ha'.2 (hxu hb'.1) hb'.2) hr,
        hmem (hqu (by simp)) hq1 (hqu (by simp)) hq2⟩
  obtain ⟨e, he, het, hd, hm, hp1, hp2⟩ := h.exists_side_of_rim_vertex hK₀ ht (hrim hp)
  obtain ⟨e', he', het', hd', hm', hp1', hp2'⟩ := h.exists_side_of_rim_vertex hK₀ ht (hrim hp')
  -- the two edges share an end, whose segment has a crossing with this number
  obtain ⟨w, hw⟩ : (e ∩ e').Nonempty := by
    rw [← Finset.card_pos]
    have := Finset.card_inter_add_card_union e e'
    have := Finset.card_le_card (Finset.union_subset het het')
    rw [(mem_edges.1 he).1, (mem_edges.1 he').1] at *
    rw [(hK₀.tetrahedron ht).2.2.2] at *
    omega
  obtain ⟨hwe, hwe'⟩ := Finset.mem_inter.1 hw
  obtain ⟨d, hdc, hd2, hdm, hds⟩ := hN.segment_sup w
    (vertices_edges_subset (mem_vertices.2 ⟨e, he, hwe⟩)) (pairSup N p) (hN.sup_mem e he _ hd hm)
  have hdT : ∀ {e}, e ∈ edges (baseTriangles K₀ v hK₀.finite) → w ∈ e →
      d ∈ edges (sideTriangles h.finite v e) := fun he hwe ↦
    (h.mem_edges_sideTriangles hK₀ he).2 ⟨(mem_carriedBy.1 hdc).1, hd2, (subset_convexHull ℝ _).trans
      ((convexHull_subset_of_openFace_subset (mem_carriedBy.1 hdc).2).trans
        (convexHull_mono (Finset.coe_subset.2 (Finset.insert_subset_insert v
          (Finset.singleton_subset_iff.2 hwe)))))⟩
  have h1 : Cross d := hadj he het (hN.joined e he _ hd hm d (hdT he hwe) hdm hds.symm)
    (hone (vertices_boundary_subset hp) hp1 hp2)
  have h2 : Cross {p'.1, p'.2} := hadj he' het'
    (hN.joined e' he' d (hdT he' hwe') hdm _ hd' hm' (hds.trans heq)) h1
  exact hS.component_eq_of_vertex (h2 p' hp1' hp2' rfl) (vertices_boundary_subset hp')

/-- A component caps the circles of its rim. -/
theorem eulerChar_component_le (ht : t ∈ baseTriangles K₀ v hK₀.finite)
    (hC : C ∈ (pieceSurface h.finite P v t).image (component (pieceSurface h.finite P v t))) :
    eulerChar C ≤ 2 - ((rimIndices N C).card : ℤ) := by
  classical
  obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hC
  have hS := h.isSurface_pieceSurface hK₀ ht
  have hD := (hS.isSaturated_component Y).isSurface hS
  have hconn := isConnected_component hY
  rcases (rimIndices N (component (pieceSurface h.finite P v t) Y)).eq_empty_or_nonempty with
    hne | ⟨i₀, hi₀⟩
  · refine (eulerChar_le hD.card_eq hD.degree_le hconn).trans ?_
    rw [hne]
    split_ifs <;> simp
  set J := rimIndices N (component (pieceSurface h.finite P v t) Y)
  let cls : E × E → J := fun p ↦ if hp : pairSup N p ∈ J then ⟨_, hp⟩ else ⟨i₀, hi₀⟩
  refine (eulerChar_le_two_sub_card (cls := cls) hD.card_eq hD.degree_le hconn
    (fun X hX a ha b hb ↦ ?_) fun i ↦ ?_).trans_eq (by rw [Fintype.card_coe])
  · have := h.pairSup_eq_of_mem_boundary hK₀ hN ht
      ((hS.isSaturated_component Y).mem_boundary_iff.1 hX).1 ha hb
    simp only [cls, this]
  · obtain ⟨p, hp, hpi⟩ := Finset.mem_image.1 i.2
    refine ⟨p, hp, ?_⟩
    simp only [cls, hpi, i.2, dif_pos, Subtype.coe_eta]

/-- The components over one triangle have no crossing number twice. -/
theorem sum_card_rimIndices_le (ht : t ∈ baseTriangles K₀ v hK₀.finite) :
    ∑ C ∈ (pieceSurface h.finite P v t).image (component (pieceSurface h.finite P v t)),
      (rimIndices N C).card ≤ k := by
  rw [← Finset.card_biUnion fun C hC D hD hne ↦ Finset.disjoint_left.2 fun i hi hi' ↦ by
    obtain ⟨Y, -, rfl⟩ := Finset.mem_image.1 hC
    obtain ⟨Y', -, rfl⟩ := Finset.mem_image.1 hD
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨p', hp', heq⟩ := Finset.mem_image.1 hi'
    exact hne (h.component_eq_of_pairSup_eq hK₀ hN ht hp hp' heq.symm)]
  exact (Finset.card_le_card (Finset.biUnion_subset.2 fun C hC ↦
    h.rimIndices_subset hK₀ hN ht hC)).trans (by simp)

/-- Each crossing number appears over each triangle. -/
theorem exists_component_of_index (ht : t ∈ baseTriangles K₀ v hK₀.finite) {i : ℕ}
    (hi : i ∈ Finset.Icc 1 k) :
    ∃ Y ∈ pieceSurface h.finite P v t,
      i ∈ rimIndices N (component (pieceSurface h.finite P v t) Y) := by
  obtain ⟨a, b, c, hab, -, -, rfl⟩ := Finset.card_eq_three.1 (hK₀.tetrahedron ht).2.2.2
  have he : {a, b} ∈ edges (baseTriangles K₀ v hK₀.finite) :=
    mem_edges.2 ⟨Finset.card_pair hab, _, ht, by grind⟩
  obtain ⟨d, hdc, hd2, hdm, hds⟩ :=
    hN.segment_sup a (mem_vertices.2 ⟨_, ht, by simp⟩) i hi
  obtain ⟨hdK, hdρ⟩ := mem_carriedBy.1 hdc
  obtain ⟨p, hp, hpd⟩ := h.exists_rim_vertex hK₀ ht he (by grind)
    ((h.mem_edges_sideTriangles hK₀ he).2 ⟨hdK, hd2, (subset_convexHull ℝ _).trans
      ((convexHull_subset_of_openFace_subset hdρ).trans
        (convexHull_mono (Finset.coe_subset.2 (by grind))))⟩) hdm
  obtain ⟨X, hX, hpX⟩ := mem_vertices.1 hp
  obtain ⟨hX2, Y, hY, hXY⟩ := mem_edges.1 (mem_boundary.1 hX).1
  refine ⟨Y, hY, Finset.mem_image.2 ⟨p, mem_vertices.2 ⟨X, ?_, hpX⟩, by rw [pairSup, hpd, hds]⟩⟩
  exact ((h.isSurface_pieceSurface hK₀ ht).isSaturated_component Y).mem_boundary_iff.2
    ⟨hX, mem_edges.2 ⟨hX2, Y, mem_component_self hY, hXY⟩⟩

variable (hconn : TriangleSurface.IsConnected (levelSurface K P h.finite)) (hk : 1 ≤ k)
include hconn hk

omit hk in
open Classical in
/-- In a connected level the components tie all the crossing numbers together. -/
theorem exists_link (ht : t ∈ baseTriangles K₀ v hK₀.finite) {Y : Finset (E × E)}
    (hY : Y ∈ pieceSurface h.finite P v t) {i : ℕ} (hi : i ∈ Finset.Icc 1 k) :
    ∃ l ∈ rimIndices N (component (pieceSurface h.finite P v t) Y),
      Relation.ReflTransGen (fun a b ↦ ∃ C ∈ (baseTriangles K₀ v hK₀.finite).biUnion fun t ↦
          (pieceSurface h.finite P v t).image (component (pieceSurface h.finite P v t)),
        a ∈ rimIndices N C ∧ b ∈ rimIndices N C) i l := by
  obtain ⟨t₀, ht₀⟩ := hK₀.isConnected.1
  obtain ⟨Y₀, hY₀, hi₀⟩ := h.exists_component_of_index hK₀ hN ht₀ hi
  have hS := h.isSurface_levelSurface hK₀
  suffices ∀ Z, Relation.ReflTransGen (Adj (levelSurface K P h.finite) fun _ ↦ True) Y₀ Z →
      ∀ t ∈ baseTriangles K₀ v hK₀.finite, Z ∈ pieceSurface h.finite P v t →
        ∃ l ∈ rimIndices N (component (pieceSurface h.finite P v t) Z),
          Relation.ReflTransGen (fun a b ↦ ∃ C ∈ (baseTriangles K₀ v hK₀.finite).biUnion fun t ↦
              (pieceSurface h.finite P v t).image (component (pieceSurface h.finite P v t)),
            a ∈ rimIndices N C ∧ b ∈ rimIndices N C) i l from
    this Y (hconn.2 _ ((h.mem_levelSurface_iff hK₀).2 ⟨t₀, ht₀, hY₀⟩) _
      ((h.mem_levelSurface_iff hK₀).2 ⟨t, ht, hY⟩)) t ht hY
  intro Z hZ
  induction hZ with
  | refl =>
    intro t ht hYt
    obtain rfl := h.pieceSurface_unique hK₀ ht₀ ht hY₀ hYt
    exact ⟨i, hi₀, .refl⟩
  | @tail Z Z' _ hadj ih =>
    intro t' ht' hZ't'
    obtain ⟨hZS, hZ'S, X, hX, -, hXZ, hXZ'⟩ := hadj
    obtain ⟨t, ht, hZt⟩ := (h.mem_levelSurface_iff hK₀).1 hZS
    obtain ⟨l, hl, hil⟩ := ih t ht hZt
    have hX2 := (mem_edges.1 hX).1
    by_cases htt : t = t'
    · subst htt
      refine ⟨l, ?_, hil⟩
      have : Adj (pieceSurface h.finite P v t) (fun _ ↦ True) Z Z' :=
        ⟨hZt, hZ't', X, mem_edges.2 ⟨hX2, Z, hZt, hXZ⟩, trivial, hXZ, hXZ'⟩
      rwa [component_eq_of_mem (mem_component.2 ⟨hZ't', .single this⟩)]
    -- the shared edge lies on both rims
    have hbd : ∀ {t Z Z' : _} (ht : t ∈ baseTriangles K₀ v hK₀.finite)
        (hZ : Z ∈ pieceSurface h.finite P v t) (hZ' : Z' ∈ levelSurface K P h.finite),
        Z' ∉ pieceSurface h.finite P v t → X ⊆ Z → X ⊆ Z' →
        X ∈ boundary (component (pieceSurface h.finite P v t) Z) := by
      intro t Z Z' ht hZ hZ' hnot hXZ hXZ'
      refine ((h.isSurface_pieceSurface hK₀ ht).isSaturated_component Z).mem_boundary_iff.2
        ⟨mem_boundary.2 ⟨mem_edges.2 ⟨hX2, Z, hZ, hXZ⟩, ?_⟩,
          mem_edges.2 ⟨hX2, Z, mem_component_self hZ, hXZ⟩⟩
      have h2 := hS.degree_le X hX
      rw [degree] at h2 ⊢
      have hsub : insert Z' ((pieceSurface h.finite P v t).filter (X ⊆ ·)) ⊆
          (levelSurface K P h.finite).filter (X ⊆ ·) := Finset.insert_subset
        (Finset.mem_filter.2 ⟨hZ', hXZ'⟩) fun W hW ↦ Finset.mem_filter.2
          ⟨(h.mem_levelSurface_iff hK₀).2 ⟨t, ht, (Finset.mem_filter.1 hW).1⟩,
            (Finset.mem_filter.1 hW).2⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem fun h' ↦ hnot (Finset.mem_filter.1 h').1] at this
      have : 0 < ((pieceSurface h.finite P v t).filter (X ⊆ ·)).card :=
        Finset.card_pos.2 ⟨Z, Finset.mem_filter.2 ⟨hZ, hXZ⟩⟩
      omega
    obtain ⟨p, hp⟩ := Finset.card_pos.1 (show 0 < X.card by omega)
    have hb := hbd ht hZt hZ'S (fun h' ↦ htt (h.pieceSurface_unique hK₀ ht ht' h' hZ't')) hXZ hXZ'
    have hb' := hbd ht' hZ't' hZS (fun h' ↦ htt (h.pieceSurface_unique hK₀ ht ht' hZt h')) hXZ' hXZ
    refine ⟨pairSup N p, Finset.mem_image_of_mem _ (mem_vertices.2 ⟨X, hb', hp⟩),
      hil.tail ⟨_, Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_image_of_mem _ hZt⟩, hl,
        Finset.mem_image_of_mem _ (mem_vertices.2 ⟨X, hb, hp⟩)⟩⟩

/-- **The bound on the Euler characteristic of a connected level in normal position.** -/
theorem eulerChar_le_of_crossingHeight :
    eulerChar (levelSurface K P h.finite) ≤
      k * eulerChar (baseTriangles K₀ v hK₀.finite) - 2 * ((k : ℤ) - 1) := by
  classical
  set L := baseTriangles K₀ v hK₀.finite
  set comps := fun t ↦ (pieceSurface h.finite P v t).image (component (pieceSurface h.finite P v t))
  have hdisj : (L : Set (Finset E)).PairwiseDisjoint comps := fun t ht t' ht' hne ↦
    Finset.disjoint_left.2 fun C hC hC' ↦ by
      obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hC
      obtain ⟨Y', -, heq⟩ := Finset.mem_image.1 hC'
      exact hne (h.pieceSurface_unique hK₀ ht ht' hY
        (mem_component.1 (heq.symm ▸ mem_component_self hY)).1)
  have hlink : (k : ℤ) - 1 ≤ ∑ C ∈ L.biUnion comps, (((rimIndices N C).card : ℤ) - 1) := by
    refine le_of_eq_of_le (by simp) (card_sub_one_le_sum (J := Finset.Icc 1 k)
      ⟨1, by simp [hk]⟩ (fun C hC ↦ ?_) (fun i hi j hj ↦ ?_) fun C hC ↦ ?_)
    · obtain ⟨t, ht, hC⟩ := Finset.mem_biUnion.1 hC
      obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hC
      obtain ⟨l, hl, -⟩ := h.exists_link hK₀ hN hconn ht hY (i := 1) (by simp [hk])
      exact ⟨l, hl⟩
    · obtain ⟨t₀, ht₀⟩ := hK₀.isConnected.1
      obtain ⟨Y, hY, hjY⟩ := h.exists_component_of_index hK₀ hN ht₀ hj
      obtain ⟨l, hl, hil⟩ := h.exists_link hK₀ hN hconn ht₀ hY hi
      exact hil.tail ⟨_, Finset.mem_biUnion.2 ⟨t₀, ht₀, Finset.mem_image_of_mem _ hY⟩, hl, hjY⟩
    · obtain ⟨t, ht, hC⟩ := Finset.mem_biUnion.1 hC
      exact h.rimIndices_subset hK₀ hN ht hC
  have hpieces : ∑ t ∈ L, eulerChar (pieceSurface h.finite P v t) ≤
      k * (L.card : ℤ) - 2 * ∑ C ∈ L.biUnion comps, (((rimIndices N C).card : ℤ) - 1) := by
    rw [Finset.sum_biUnion hdisj, Finset.mul_sum,
      show (k : ℤ) * L.card = ∑ t ∈ L, (k : ℤ) by simp [mul_comm], ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    rw [(h.isSurface_pieceSurface hK₀ ht).eulerChar_eq_sum_components]
    refine (Finset.sum_le_sum fun C hC ↦ h.eulerChar_component_le hK₀ hN ht hC).trans ?_
    have hsum := h.sum_card_rimIndices_le hK₀ hN ht
    zify at hsum
    simp only [comps, Finset.sum_sub_distrib, mul_sub, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  rw [h.eulerChar_levelSurface_eq hK₀ hN]
  simp only [eulerChar] at hpieces ⊢
  linarith [show (k : ℤ) * ((vertices L).card - (edges L).card + L.card) =
    k * ((vertices L).card - (edges L).card) + k * L.card by ring]

/-- With one crossing and the Euler characteristic of the base each piece is a disc. -/
theorem isDisc_pieceSurface (hk1 : k = 1)
    (heq : eulerChar (levelSurface K P h.finite) = eulerChar (baseTriangles K₀ v hK₀.finite))
    (ht : t ∈ baseTriangles K₀ v hK₀.finite) : IsDisc (pieceSurface h.finite P v t) := by
  classical
  subst hk1
  set L := baseTriangles K₀ v hK₀.finite
  -- one component over each triangle, with one circle
  have hone : ∀ t ∈ L, ∃ Y ∈ pieceSurface h.finite P v t,
      component (pieceSurface h.finite P v t) Y = pieceSurface h.finite P v t ∧
        1 ∈ rimIndices N (component (pieceSurface h.finite P v t) Y) := by
    intro t ht
    obtain ⟨Y, hY, hY1⟩ := h.exists_component_of_index hK₀ hN ht (i := 1) (by simp)
    refine ⟨Y, hY, Finset.Subset.antisymm (fun Z hZ ↦ (mem_component.1 hZ).1) fun Z hZ ↦ ?_, hY1⟩
    obtain ⟨l, hl, -⟩ := h.exists_link hK₀ hN hconn ht hZ (i := 1) (by simp)
    have hl1 : l = 1 := by
      simpa using h.rimIndices_subset hK₀ hN ht (Finset.mem_image_of_mem _ hZ) hl
    subst hl1
    obtain ⟨p, hp, hp1⟩ := Finset.mem_image.1 hl
    obtain ⟨p', hp', hp1'⟩ := Finset.mem_image.1 hY1
    exact h.component_eq_of_pairSup_eq hK₀ hN ht hp hp' (hp1.trans hp1'.symm) ▸
      mem_component_self hZ
  have hle : ∀ t ∈ L, eulerChar (pieceSurface h.finite P v t) ≤ 1 := fun t ht ↦ by
    obtain ⟨Y, hY, hcomp, hY1⟩ := hone t ht
    have := h.eulerChar_component_le hK₀ hN ht (Finset.mem_image_of_mem _ hY)
    have := Finset.card_pos.2 ⟨1, hY1⟩
    rw [hcomp] at *
    omega
  have hsum : ∑ t ∈ L, eulerChar (pieceSurface h.finite P v t) = ∑ t ∈ L, 1 := by
    have := h.eulerChar_levelSurface_eq hK₀ hN
    rw [heq] at this
    simp only [L, eulerChar, Nat.cast_one, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
      at this ⊢
    linarith
  obtain ⟨Y, hY, hcomp, hY1⟩ := hone t ht
  refine ⟨h.isSurface_pieceSurface hK₀ ht, ?_, ?_,
    ((Finset.sum_eq_sum_iff_of_le hle).1 hsum t ht)⟩
  · rw [← hcomp]
    exact isConnected_component hY
  · rw [← hcomp]
    obtain ⟨p, hp, -⟩ := Finset.mem_image.1 hY1
    obtain ⟨X, hX, -⟩ := mem_vertices.1 hp
    exact ⟨X, hX⟩

end IsSignedSubdivision

end Canon.Ends
