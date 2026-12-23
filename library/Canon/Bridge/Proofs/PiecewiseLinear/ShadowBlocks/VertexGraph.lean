/-
The graph of a shadow in the link of one of its vertices.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.VertexBase
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Uniqueness
import Canon.Topology.PiecewiseLinear.Shadow.Embedding
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.SimpleTriangulation
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.FacetConnected

/-!
# The graph in the link of a vertex

In a derived subdivision the vertices of the link of `v` in a full subcomplex with space a simple
polyhedron are the centres of the edges and of the triangles at `v`.  An isomorphism of full
subcomplexes carries these links onto each other, and commutes with leaving out the vertex.

## Main definitions and results

* `HandleCalculus.starCentres`: the centres of the faces of one size at a vertex.
* `HandleCalculus.mem_starCentres_union_iff`: they are the vertices of the link in the polyhedron.
* `HandleCalculus.exists_topFace_avoiding`: a top face at the vertex with no other vertex there.
-/

noncomputable section

open Set Function Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (chainSet restrict fullSet space_restrict fullSet_derived centre_mem_iff
  IsVertexIso)

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F]
  {K : SimplicialComplex ℝ E} {c : Finset E → E} {hc : IsCentreMap K c} {X : Set E} {v : E}

/-- The centres of the faces with `n` vertices that contain `v` properly and lie in `X`. -/
def starCentres (K : SimplicialComplex ℝ E) (c : Finset E → E) (X : Set E) (v : E) (n : ℕ) :
    Set E :=
  {z | ∃ τ ∈ K.faces, {v} ⊂ τ ∧ (τ : Set E) ⊆ X ∧ τ.card = n ∧ c τ = z}

/-- A vertex of the link of a vertex in a derived subdivision is the centre of a face around
it. -/
theorem exists_face_of_mem_link (hc : IsCentreMap K c) (hv : ({v} : Finset E) ∈ K.faces)
    {t : Finset E} (ht : t ∈ ((derived K c hc).link {v}).faces) {z : E} (hz : z ∈ t) :
    ∃ τ ∈ K.faces, {v} ⊂ τ ∧ c τ = z := by
  obtain ⟨C, hC, -, hCt⟩ := mem_derived.1 ht.2.2
  obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 (hCt.symm ▸ Finset.mem_union_right {v} hz)
  obtain ⟨q, hq, hqv⟩ := Finset.mem_image.1
    (hCt.symm ▸ Finset.mem_union_left t (Finset.mem_singleton_self v))
  obtain rfl := hc.injOn (hC.1 q hq) hv (hqv.trans (hc.apply_singleton hv).symm)
  have hne : τ ≠ {v} := fun h ↦ Finset.disjoint_singleton_left.1 ht.2.1
    (by rwa [h, hc.apply_singleton hv] at hz)
  refine ⟨τ, hC.1 τ hτ, ?_, rfl⟩
  rcases hC.2 _ hq τ hτ with h | h
  · exact h.ssubset_of_ne hne.symm
  · rcases Finset.subset_singleton_iff.1 h with rfl | rfl
    · exact absurd (hC.1 _ hτ) fun h0 ↦ (K.nonempty_of_mem_faces h0).ne_empty rfl
    · exact absurd rfl hne

/-- The centre of a face around a vertex is a vertex of its link. -/
theorem singleton_centre_mem_link (hv : ({v} : Finset E) ∈ K.faces) {τ : Finset E}
    (hτ : τ ∈ K.faces) (hvτ : {v} ⊂ τ) :
    ({c τ} : Finset E) ∈ ((derived K c hc).link {v}).faces := by
  have hne : c τ ≠ v := fun h ↦
    hvτ.ne (hc.injOn hv hτ ((hc.apply_singleton hv).trans h.symm))
  refine ⟨singleton_mem_derived.2 ⟨τ, hτ, rfl⟩, ?_, mem_derived.2 ⟨{{v}, τ}, ⟨?_, ?_⟩,
    Finset.insert_nonempty _ _, ?_⟩⟩
  · exact Finset.disjoint_singleton.2 hne.symm
  · simp [hv, hτ]
  · intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hvτ.subset]
  · simp [Finset.image_insert, hc.apply_singleton hv]

variable (hK : K.faces.Finite) (hfull : fullSet K X = X) (hX : IsClosedPLSimplePolyhedron X)

include hfull hX

omit [DecidableEq E] in
/-- A face in a simple polyhedron has at most three vertices. -/
theorem card_le_three_of_subset {τ : Finset E} (hτ : τ ∈ K.faces) (hτX : (τ : Set E) ⊆ X) :
    τ.card ≤ 3 := by
  have hsp : (restrict K X).space = X := space_restrict.trans hfull
  exact Shadow.card_le_three (K := restrict K X) (by rwa [hsp]) ⟨hτ, hτX⟩

include hK in
/-- A vertex of the polyhedron lies in a triangle there. -/
theorem exists_triangle [FiniteDimensional ℝ E] (hv : ({v} : Finset E) ∈ K.faces) (hvX : v ∈ X) :
    ∃ t ∈ K.faces, (t : Set E) ⊆ X ∧ {v} ⊂ t := by
  have hsp : (restrict K X).space = X := space_restrict.trans hfull
  obtain ⟨-, htri, -⟩ := Shadow.triangles_of_isClosedPLSimplePolyhedron
    (K := restrict K X) (hK.subset fun s hs ↦ hs.1) (by rwa [hsp])
  obtain ⟨t, ht, htc, hvt⟩ := htri {v} ⟨hv, by simpa using hvX⟩
  exact ⟨t, ht.1, ht.2, hvt.ssubset_of_ne fun h ↦ by simp [← h] at htc⟩

/-- The centres of edges and triangles at `v` in the polyhedron are the vertices of the link
there. -/
theorem mem_starCentres_union_iff (hv : ({v} : Finset E) ∈ K.faces) {z : E} :
    z ∈ starCentres K c X v 2 ∪ starCentres K c X v 3 ↔
      ({z} : Finset E) ∈ ((derived K c hc).link {v}).faces ∧ z ∈ X := by
  constructor
  · rintro (⟨τ, hτ, hvτ, hτX, -, rfl⟩ | ⟨τ, hτ, hvτ, hτX, -, rfl⟩) <;>
      exact ⟨singleton_centre_mem_link hv hτ hvτ, (centre_mem_iff hc hfull hτ).2 hτX⟩
  · rintro ⟨hz, hzX⟩
    obtain ⟨τ, hτ, hvτ, rfl⟩ := exists_face_of_mem_link hc hv hz (Finset.mem_singleton_self z)
    have hτX := (centre_mem_iff hc hfull hτ).1 hzX
    have h2 : 1 < τ.card := by simpa using Finset.card_lt_card hvτ
    have h3 := card_le_three_of_subset hfull hX hτ hτX
    by_cases h : τ.card = 2
    · exact .inl ⟨τ, hτ, hvτ, hτX, h, rfl⟩
    · exact .inr ⟨τ, hτ, hvτ, hτX, by omega, rfl⟩

omit hfull hX in
/-- Centres of faces of one size are not adjacent in the link. -/
theorem starCentres_separated {n : ℕ} {u w : E} (hu : u ∈ starCentres K c X v n)
    (hw : w ∈ starCentres K c X v n)
    (h : ({u, w} : Finset E) ∈ ((derived K c hc).link {v}).faces) : u = w := by
  obtain ⟨τ, hτ, -, -, hτn, rfl⟩ := hu
  obtain ⟨σ, hσ, -, -, hσn, rfl⟩ := hw
  obtain ⟨C, hC, -, hCe⟩ := mem_derived.1 h.1
  obtain ⟨a, ha, hea⟩ := Finset.mem_image.1 (hCe.symm ▸ Finset.mem_insert_self (c τ) {c σ})
  obtain ⟨b, hb, heb⟩ := Finset.mem_image.1
    (hCe.symm ▸ (by simp : c σ ∈ ({c τ, c σ} : Finset E)))
  obtain rfl := hc.injOn (hC.1 a ha) hτ hea
  obtain rfl := hc.injOn (hC.1 b hb) hσ heb
  rcases hC.2 a ha b hb with hab | hab
  · rw [Finset.eq_of_subset_of_card_le hab (hσn.trans hτn.symm).le]
  · rw [Finset.eq_of_subset_of_card_le hab (hτn.trans hσn.symm).le]

/-- In the link, the faces on those centres are the faces in the polyhedron. -/
theorem coe_subset_starCentres_iff (hv : ({v} : Finset E) ∈ K.faces) {t : Finset E}
    (ht : t ∈ ((derived K c hc).link {v}).faces) :
    (t : Set E) ⊆ starCentres K c X v 2 ∪ starCentres K c X v 3 ↔ (t : Set E) ⊆ X :=
  ⟨fun h _ hz ↦ ((mem_starCentres_union_iff (hc := hc) hfull hX hv).1 (h hz)).2, fun h z hz ↦
    (mem_starCentres_union_iff (hc := hc) hfull hX hv).2 ⟨((derived K c hc).link {v}).down_closed ht
      (Finset.singleton_subset_iff.2 hz) (Finset.singleton_nonempty z), h hz⟩⟩

include hK in
/-- **A top face off the polyhedron.**  In a derived subdivision of a 4-manifold a vertex of the
polyhedron lies in a top face with no other vertex in the polyhedron. -/
theorem exists_topFace_avoiding [FiniteDimensional ℝ E]
    (hKm : K.IsCombinatorialManifoldWithBoundary 4) {c : Finset E → E}
    (hc : IsCentreMap K c) (hv : ({v} : Finset E) ∈ K.faces) :
    ∃ u ∈ (derived K c hc).faces, v ∈ u ∧ u.card = 5 ∧ ∀ z ∈ u, z ≠ v → z ∉ X := by
  have hDm : (derived K c hc).IsCombinatorialManifoldWithBoundary 4 :=
    isCombinatorialManifoldWithBoundary_of_bijOn (m := 3) hKm (finite_derived hK) (f := id)
      ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _,
        (isSubdivision_derived hc).space_eq.symm ▸ bijOn_id _⟩
  obtain ⟨s, hs, hvs, hsc⟩ := exists_topFace (m := 3) hKm hv
  obtain ⟨w, hw, hwX⟩ : ∃ w ∈ s, w ∉ X := by
    by_contra! h
    have := card_le_three_of_subset hfull hX hs h
    omega
  have hvs' : v ∈ s := Finset.singleton_subset_iff.1 hvs
  have hvw : ({v, w} : Finset E) ∈ K.faces :=
    K.down_closed hs (by simp [Finset.insert_subset_iff, hvs', hw]) (Finset.insert_nonempty _ _)
  have hC : IsFaceChain K {{v}, {v, w}} := by
    refine ⟨by simp [hv, hvw], fun a ha b hb ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  obtain ⟨u, hu, hsub, huc⟩ := exists_topFace (m := 3) hDm
    (mem_derived.2 ⟨_, hC, Finset.insert_nonempty _ _, rfl⟩)
  obtain ⟨C, hC', -, rfl⟩ := mem_derived.1 hu
  have hmem : ∀ r ∈ ({{v}, {v, w}} : Finset (Finset E)), r ∈ C := fun r hr ↦ by
    obtain ⟨q, hq, he⟩ := Finset.mem_image.1 (hsub (Finset.mem_image_of_mem c hr))
    exact hc.injOn (hC'.1 q hq) (hC.1 r hr) he ▸ hq
  refine ⟨_, hu, ?_, huc, ?_⟩
  · exact hc.apply_singleton hv ▸ Finset.mem_image_of_mem c (hmem {v} (by simp))
  · simp only [Finset.forall_mem_image]
    intro r hr hne hrX
    have hrX' := (centre_mem_iff hc hfull (hC'.1 r hr)).1 hrX
    have hwv : w ∉ r := fun h ↦ hwX (hrX' (Finset.mem_coe.2 h))
    rcases hC'.2 _ (hmem {v, w} (by simp)) r hr with h | h
    · exact hwv (h (by simp))
    · have hrv : r ⊆ {v} := fun z hz ↦ by
        rcases Finset.mem_insert.1 (h hz) with h' | h'
        · exact Finset.mem_singleton.2 h'
        · exact absurd (Finset.mem_singleton.1 h' ▸ hz) hwv
      obtain rfl := (Finset.subset_singleton_iff.1 hrv).resolve_left
        (K.nonempty_of_mem_faces (hC'.1 r hr)).ne_empty
      exact hne (hc.apply_singleton hv)

end HandleCalculus
