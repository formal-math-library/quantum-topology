/-
Links made of edges of a triangulation.
-/
import Canon.Other.Proofs.Lemmas.Manifold.PL.CellUnion
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Realization
import Canon.Topology.ThreeManifold.Moise.Proofs.Straightening.Rays
import Canon.Triangulation.Basic

/-!
# Links made of edges of a triangulation

A set of edges of a triangulation with two edges at each of its vertices fills a union of cells of
the realisation that is, near each of its points, the union of two different rays.

## Main definitions

* `TriangulationB.IsLinkEdges`, `TriangulationB.edgePolygon`.

## Main results

* `TriangulationB.IsLinkEdges.isCellUnion_edgePolygon`
* `TriangulationB.IsLinkEdges.isLocallyTwoRays_edgePolygon`
-/

open Set Filter Topology AbstractSimplicialComplex
open Canon (unitVertex openFace IsCellUnion IsLocallyTwoRays)

namespace TriangulationB

variable {M : Type*} [TopologicalSpace M] (T : TriangulationB M)

/-- A set of edges of a triangulation with two edges at each of its vertices. -/
structure IsLinkEdges (ℓ : Set (Finset (Fin T.numVertices))) : Prop where
  /-- The edges are simplices. -/
  subset_faces : ℓ ⊆ T.faces
  /-- An edge has two vertices. -/
  card_eq : ∀ l ∈ ℓ, l.card = 2
  /-- There are two edges at each vertex of one. -/
  ncard_eq : ∀ l ∈ ℓ, ∀ v ∈ l, {m ∈ ℓ | v ∈ m}.ncard = 2

/-- The points of the realisation on the edges of a set. -/
def edgePolygon (ℓ : Set (Finset (Fin T.numVertices))) : Set (Fin T.numVertices → ℝ) :=
  ⋃ l ∈ ℓ, closedFace l

variable {T} {ℓ : Set (Finset (Fin T.numVertices))} {x : Fin T.numVertices → ℝ}

/-- A point of the standard simplex is on the polygon exactly when its support lies in an edge. -/
theorem mem_edgePolygon_iff (hx : x ∈ stdSimplex ℝ (Fin T.numVertices)) :
    x ∈ T.edgePolygon ℓ ↔ ∃ l ∈ ℓ, ∀ v, x v ≠ 0 → v ∈ l := by
  simp only [edgePolygon, mem_iUnion, exists_prop, closedFace, mem_ofPred_eq, hx, true_and]
  exact exists_congr fun l => and_congr_right fun _ => forall_congr' fun v => not_imp_comm

theorem IsLinkEdges.edgePolygon_subset (h : T.IsLinkEdges ℓ) :
    T.edgePolygon ℓ ⊆ T.complex.stdRealization :=
  iUnion₂_subset fun l hl _ hx => mem_iUnion₂.2 ⟨l, h.subset_faces hl, hx⟩

/-- The polygon is a union of cells. -/
theorem IsLinkEdges.isCellUnion_edgePolygon (h : T.IsLinkEdges ℓ) :
    IsCellUnion
      (⟨T.numVertices, T.complex, T.toHomeomorph⟩ : Canon.Triangulation M).geometricComplex
      (T.edgePolygon ℓ) := by
  refine ⟨?_, ?_⟩
  · rw [Canon.Triangulation.space_geometricComplex]
    exact h.edgePolygon_subset
  rintro _ ⟨s, -, rfl⟩ ⟨y, ⟨w, hw, hw1, rfl⟩, hy⟩
  rw [Canon.convexHull_map_unitVertex]
  obtain ⟨l, hl, hlS⟩ := mem_iUnion₂.1 hy
  have hsl : s ⊆ l := fun v hv => by
    by_contra hvl
    have h0 := hlS.2 v hvl
    rw [Finset.sum_map, Finset.sum_apply, Finset.sum_eq_single v
      (fun u _ huv => by simp [Canon.unitVertex_apply, Ne.symm huv])
      fun hn => absurd hv hn] at h0
    simp [Canon.unitVertex_apply, (hw _ (Finset.mem_map_of_mem _ hv)).ne'] at h0
  exact fun z hz => mem_iUnion₂.2 ⟨l, hl, hz.1, fun v hv => hz.2 v fun hvs => hv (hsl hvs)⟩

/-- The direction of an edge from one vertex to the other. -/
private theorem eq_add_smul_of_mem_closedFace {a b : Fin T.numVertices} (hab : a ≠ b)
    {y : Fin T.numVertices → ℝ} (hy : y ∈ closedFace ({a, b} : Finset _)) :
    y = (Pi.single a 1 : Fin T.numVertices → ℝ) + y b • (Pi.single b 1 - Pi.single a 1) := by
  have hsum : y a + y b = 1 := by
    rw [← hy.1.2, ← Finset.sum_subset (Finset.subset_univ {a, b}) fun v _ hv => hy.2 v hv,
      Finset.sum_pair hab]
  funext v
  by_cases hva : v = a
  · subst hva
    simp [hab]
    linarith
  by_cases hvb : v = b
  · subst hvb
    simp [hva]
  simp [hva, hvb, hy.2 v (by simp [hva, hvb])]

/-- The polygon has two rays at each of its points. -/
theorem IsLinkEdges.isLocallyTwoRays_edgePolygon (h : T.IsLinkEdges ℓ) :
    IsLocallyTwoRays (T.edgePolygon ℓ) := by
  intro x hx
  obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 hx
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (h.card_eq l hl)
  have hpos : ∀ v, x v ≠ 0 → ∀ᶠ y in 𝓝 x, y v ≠ 0 := fun v hv =>
    (continuous_apply v).continuousAt.eventually_ne hv
  have hsum : x a + x b = 1 := by
    rw [← hxl.1.2, ← Finset.sum_subset (Finset.subset_univ {a, b}) fun v _ hv => hxl.2 v hv,
      Finset.sum_pair hab]
  by_cases hmid : x a ≠ 0 ∧ x b ≠ 0
  · -- inside an edge
    obtain ⟨ha, hb⟩ := hmid
    set d : Fin T.numVertices → ℝ := Pi.single b 1 - Pi.single a 1 with hd
    have hdb : d b = 1 := by simp [hd, hab.symm]
    have hd0 : d ≠ 0 := fun e => by simp [e] at hdb
    refine ⟨d, -d, hd0, neg_ne_zero.2 hd0, fun hs => ?_, ?_⟩
    · obtain h0 | h0 | ⟨r, hr, hrd⟩ := hs
      · exact hd0 h0
      · exact neg_ne_zero.2 hd0 h0
      · have := congrFun hrd.2.2 b
        simp [hdb] at this
        linarith [hrd.1, hrd.2.1]
    have hxeq := eq_add_smul_of_mem_closedFace hab hxl
    filter_upwards [hpos a ha, hpos b hb,
      ((continuous_apply a).continuousAt.eventually
        (eventually_gt_nhds ((hxl.1.1 a).lt_of_ne' ha))),
      ((continuous_apply b).continuousAt.eventually
        (eventually_gt_nhds ((hxl.1.1 b).lt_of_ne' hb)))] with y hya hyb hya' hyb'
    constructor
    · intro hy
      obtain ⟨m, hm, hym⟩ := mem_iUnion₂.1 hy
      have hsub : ({a, b} : Finset _) ⊆ m := Finset.insert_subset
        (not_imp_comm.1 (hym.2 a) hya) 
        (Finset.singleton_subset_iff.2 (not_imp_comm.1 (hym.2 b) hyb))
      obtain rfl := Finset.eq_of_subset_of_card_le hsub
        (by rw [h.card_eq m hm, Finset.card_pair hab])
      have hyeq := eq_add_smul_of_mem_closedFace hab hym
      have hxy : y = x + (y b - x b) • d := by
        refine hyeq.trans (Eq.trans ?_ (congrArg (· + (y b - x b) • d) hxeq.symm))
        simp only [← hd, sub_smul]
        abel
      rcases le_total (x b) (y b) with hle | hle
      · exact Or.inl ⟨y b - x b, sub_nonneg.2 hle, hxy⟩
      · exact Or.inr ⟨x b - y b, sub_nonneg.2 hle,
          hxy.trans (by rw [smul_neg, ← neg_smul, neg_sub])⟩
    · have key : ∀ r : ℝ, y = x + r • d → y ∈ T.edgePolygon ℓ := fun r hr => by
        refine mem_iUnion₂.2 ⟨_, hl, ⟨fun v => ?_, ?_⟩, fun v hv => ?_⟩
        · by_cases hv : v = a ∨ v = b
          · rcases hv with rfl | rfl
            exacts [hya'.le, hyb'.le]
          · push Not at hv
            simp [hr, hd, hv.1, hv.2, hxl.2 v (by simp [hv.1, hv.2])]
        · simp [hr, hd, Finset.sum_add_distrib, ← Finset.mul_sum, hxl.1.2]
        · obtain ⟨h1, h2⟩ : v ≠ a ∧ v ≠ b := by simpa using hv
          simp [hr, hd, h1, h2, hxl.2 v hv]
      rintro (⟨t, -, ht⟩ | ⟨t, -, ht⟩)
      · exact key t ht
      · exact key (-t) (by rw [ht, smul_neg, neg_smul])
  -- at a vertex
  obtain ⟨v, hv, hxv⟩ : ∃ v ∈ ({a, b} : Finset (Fin T.numVertices)),
      x = (Pi.single v 1 : Fin T.numVertices → ℝ) := by
    have key : ∀ a b : Fin T.numVertices, a ≠ b → x ∈ closedFace ({a, b} : Finset _) → x b = 0 →
        x = (Pi.single a 1 : Fin T.numVertices → ℝ) := fun a b hab hx hb => by
      rw [eq_add_smul_of_mem_closedFace hab hx, hb, zero_smul, add_zero]
    rcases not_and_or.1 hmid with h0 | h0
    · exact ⟨b, by simp, key b a hab.symm (by rwa [Finset.pair_comm]) (not_not.1 h0)⟩
    · exact ⟨a, by simp, key a b hab hxl (not_not.1 h0)⟩
  obtain ⟨m₁, m₂, hm, hset⟩ := Set.ncard_eq_two.1 (h.ncard_eq _ hl v hv)
  have hmem : ∀ m, m = m₁ ∨ m = m₂ → m ∈ ℓ ∧ v ∈ m := fun m hm' => by
    have : m ∈ {m ∈ ℓ | v ∈ m} := by rw [hset]; simpa using hm'
    exact this
  have hother : ∀ m, m = m₁ ∨ m = m₂ → ∃ w, w ≠ v ∧ m = {v, w} := fun m hm' => by
    obtain ⟨c, e, hce, rfl⟩ := Finset.card_eq_two.1 (h.card_eq m (hmem m hm').1)
    rcases Finset.mem_insert.1 (hmem _ hm').2 with rfl | he
    · exact ⟨e, hce.symm, rfl⟩
    · rw [Finset.mem_singleton] at he
      subst he
      exact ⟨c, hce, Finset.pair_comm _ _⟩
  obtain ⟨w₁, hw₁, rfl⟩ := hother m₁ (Or.inl rfl)
  obtain ⟨w₂, hw₂, rfl⟩ := hother m₂ (Or.inr rfl)
  have hw : w₁ ≠ w₂ := fun e => hm (e ▸ rfl)
  set e : Fin T.numVertices → Fin T.numVertices → ℝ := fun w => Pi.single w 1 - Pi.single v 1
  have he0 : ∀ w, w ≠ v → e w ≠ 0 := fun w hwv h0 => by
    have := congrFun h0 w
    simp [e, hwv] at this
  refine ⟨e w₁, e w₂, he0 _ hw₁, he0 _ hw₂, fun hs => ?_, ?_⟩
  · obtain h0 | h0 | ⟨r₁, r₂, hr₁, -, hr⟩ := hs
    · exact he0 _ hw₁ h0
    · exact he0 _ hw₂ h0
    · have := congrFun hr w₁
      simp [e, hw₁, hw] at this
      linarith
  subst hxv
  have hv0 : (Pi.single v 1 : Fin T.numVertices → ℝ) v ≠ 0 := by simp
  filter_upwards [hpos v hv0, (continuous_apply v).continuousAt.eventually
    (eventually_gt_nhds (show (0 : ℝ) < (Pi.single v 1 : Fin T.numVertices → ℝ) v by simp))]
    with y hyv hyv'
  constructor
  · intro hy
    obtain ⟨m, hm', hym⟩ := mem_iUnion₂.1 hy
    have hm2 : m ∈ ({{v, w₁}, {v, w₂}} : Set (Finset (Fin T.numVertices))) := by
      rw [← hset]
      exact ⟨hm', not_imp_comm.1 (hym.2 v) hyv⟩
    rcases hm2 with rfl | rfl
    · exact Or.inl ⟨y w₁, hym.1.1 _, eq_add_smul_of_mem_closedFace hw₁.symm hym⟩
    · exact Or.inr ⟨y w₂, hym.1.1 _, eq_add_smul_of_mem_closedFace hw₂.symm hym⟩
  · have key : ∀ w, w ≠ v → ({v, w} : Finset _) ∈ ℓ → ∀ t : ℝ, 0 ≤ t →
        y = (Pi.single v 1 : Fin T.numVertices → ℝ) + t • e w → y ∈ T.edgePolygon ℓ := by
      intro w hwv hwl t ht hy
      refine mem_iUnion₂.2 ⟨_, hwl, ⟨fun u => ?_, ?_⟩, fun u hu => ?_⟩
      · by_cases hu : u = v
        · exact hu ▸ hyv'.le
        · by_cases huw : u = w
          · simp [hy, e, huw, hwv, ht]
          · simp [hy, e, hu, huw]
      · simp [hy, e, Finset.sum_add_distrib, ← Finset.mul_sum]
      · obtain ⟨h1, h2⟩ : u ≠ v ∧ u ≠ w := by simpa using hu
        simp [hy, e, h1, h2]
    rintro (⟨t, ht, hy⟩ | ⟨t, ht, hy⟩)
    exacts [key w₁ hw₁ (hmem _ (Or.inl rfl)).1 t ht hy, key w₂ hw₂ (hmem _ (Or.inr rfl)).1 t ht hy]

end TriangulationB
