/-
The stars of the original vertices in a subdivided gluing.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.VertexCones
import Canon.Lemmas.Topology.SpineModels.Realisation
import Canon.Lemmas.Topology.TetrahedralGluing.SimplicialNames

/-!
# Original vertices as cone points

The realisation of the subdivision of a coloured gluing has two tetrahedra at each triangle and
connected links of edges, and of vertices as corners are identified only across faces at them.  In
a second subdivision the original vertices have the lowest colour, so no edge joins two of them,
and their closed stars are cones over closed connected surfaces.

## Main results

* `TetrahedralGluing.isTetrahedralPseudomanifold_realise`: subdivided coloured gluings.
* `TetrahedralGluing.hasConeStars_secondSubdivision`: the original vertices.
-/

open Equiv Finset Canon Canon.Ends Canon.GluingSpines SpineModels

noncomputable section

namespace TetrahedralGluing

variable {σ : Type} (L : TetrahedralGluing σ) [Fintype (subdivision L).Vertices]
  [DecidableEq (subdivision L).Vertices] [DecidableEq ((subdivision L).Vertices → ℝ)]

/-- The point of a corner in the realisation. -/
def cornerPosition (c : (σ × Perm (Fin 4)) × Fin 4) : (subdivision L).Vertices → ℝ :=
  SpineModels.corner ((subdivision L).cornerVertex c)

/-- The points of a tetrahedron in the realisation. -/
def facetPoints (x : σ × Perm (Fin 4)) : Finset ((subdivision L).Vertices → ℝ) :=
  univ.image fun i => L.cornerPosition (x, i)

omit [Fintype (subdivision L).Vertices] in
/-- The realised tetrahedra are the sets of points of their corners. -/
theorem image_corner_facet (x : σ × Perm (Fin 4)) :
    ((subdivision L).facet x).image SpineModels.corner = L.facetPoints x := by
  rw [L.facet_eq, image_image]
  rfl

/-- The faces of the realisation. -/
theorem mem_faces_iff_facetPoints {s : Finset ((subdivision L).Vertices → ℝ)} :
    s ∈ (realise (subdivision L).simplicialComplex.toPreAbstractSimplicialComplex).faces ↔
      s.Nonempty ∧ ∃ x, s ⊆ L.facetPoints x := by
  rw [mem_faces_realise_iff]
  constructor
  · rintro ⟨a, ⟨ha, x, hax⟩, rfl⟩
    refine ⟨?_, x, ?_⟩
    · convert ha.image SpineModels.corner
    · rw [← image_corner_facet]
      convert image_subset_image (f := SpineModels.corner) hax
  · rintro ⟨hs, x, hsx⟩
    obtain ⟨a, hax, rfl⟩ := subset_image_iff.1 (L.image_corner_facet x ▸ hsx)
    exact ⟨a, ⟨by simpa using hs, x, hax⟩, by convert rfl⟩

omit [Fintype (subdivision L).Vertices] [DecidableEq ((subdivision L).Vertices → ℝ)] in
/-- Points of corners are equal when the classes are. -/
theorem cornerPosition_eq_iff {c d : (σ × Perm (Fin 4)) × Fin 4} :
    L.cornerPosition c = L.cornerPosition d ↔
      (subdivision L).cornerClass c = (subdivision L).cornerClass d :=
  ⟨fun h => congrArg Subtype.val (SpineModels.corner_injective h),
    fun h => congrArg SpineModels.corner (Subtype.ext h)⟩

omit [Fintype (subdivision L).Vertices] [DecidableEq ((subdivision L).Vertices → ℝ)] in
/-- Crossing a face keeps the points off it. -/
theorem cornerPosition_flagStep {a i : Fin 4} (h : a ≠ i) (x : σ × Perm (Fin 4)) :
    L.cornerPosition (L.flagStep a x, i) = L.cornerPosition (x, i) :=
  L.cornerPosition_eq_iff.2 ((subdivision L).endPair_map h h)

variable (hL : ∀ f, L.vertexMap f = 1)
include hL

omit [Fintype (subdivision L).Vertices] [DecidableEq ((subdivision L).Vertices → ℝ)] in
/-- A tetrahedron has four points. -/
theorem cornerPosition_injective (x : σ × Perm (Fin 4)) :
    Function.Injective fun i => L.cornerPosition (x, i) :=
  fun _ _ h => (L.cellLabels_eq hL (L.cornerPosition_eq_iff.1 h)).1

omit [Fintype (subdivision L).Vertices] in
/-- The tetrahedra are known by their points. -/
theorem facetPoints_injective : Function.Injective L.facetPoints := fun x y h => by
  refine L.flag_eq_of_cornerClass hL fun i => ?_
  obtain ⟨j, -, hj⟩ := mem_image.1 (h.subset (mem_image_of_mem _ (mem_univ i)))
  obtain rfl : j = i := (L.cellLabels_eq hL (L.cornerPosition_eq_iff.1 hj)).1
  exact (L.cornerPosition_eq_iff.1 hj).symm

omit [Fintype (subdivision L).Vertices] in
/-- A common point of two tetrahedra has one label in both. -/
theorem cornerPosition_eq_of_mem {x y : σ × Perm (Fin 4)} {i : Fin 4}
    (h : L.cornerPosition (x, i) ∈ L.facetPoints y) : L.cornerPosition (y, i) = L.cornerPosition (x, i) := by
  obtain ⟨j, -, hj⟩ := mem_image.1 h
  obtain rfl : j = i := (L.cellLabels_eq hL (L.cornerPosition_eq_iff.1 hj)).1
  exact hj

variable [Fintype σ]

/-- Subdivided coloured gluings realise complexes with two tetrahedra at each triangle and
connected links. -/
theorem isTetrahedralPseudomanifold_realise :
    IsTetrahedralPseudomanifold
      (realise (subdivision L).simplicialComplex.toPreAbstractSimplicialComplex) := by
  set X := realise (subdivision L).simplicialComplex.toPreAbstractSimplicialComplex
  have hX : X.faces.Finite := finite_faces_realise _
  have hcard : ∀ x, (L.facetPoints x).card = 4 := fun x => by
    rw [facetPoints, card_image_of_injective _ (L.cornerPosition_injective hL x), card_univ,
      Fintype.card_fin]
  have hmem : ∀ x i, L.cornerPosition (x, i) ∈ L.facetPoints x := fun x i =>
    mem_image_of_mem _ (mem_univ i)
  have hT : ∀ x, L.facetPoints x ∈ X.faces := fun x =>
    L.mem_faces_iff_facetPoints.2 ⟨⟨_, hmem x 0⟩, x, subset_rfl⟩
  have htop : ∀ q, q ∈ topFaces hX 3 ↔ ∃ x, L.facetPoints x = q := fun q => by
    rw [mem_topFaces]
    refine ⟨fun ⟨hq, hc⟩ => ?_, fun ⟨x, hx⟩ => hx ▸ ⟨hT x, hcard x⟩⟩
    obtain ⟨-, x, hqx⟩ := L.mem_faces_iff_facetPoints.1 hq
    exact ⟨x, (eq_of_subset_of_card_le hqx (by rw [hcard, hc])).symm⟩
  -- tetrahedra with three common points are one or adjacent
  have hadj : ∀ {x y t u}, t ⊆ L.facetPoints x → t ⊆ L.facetPoints y → u ⊆ L.facetPoints x →
      u ⊆ L.facetPoints y → u.card = 3 →
      Relation.ReflTransGen (AdjAround X 3 t) (L.facetPoints x) (L.facetPoints y) := by
    intro x y t u htx hty hux huy hc
    rcases eq_or_ne (L.facetPoints x) (L.facetPoints y) with e | e
    · rw [e]
    refine .single ⟨⟨hT x, htx, hcard x⟩, ⟨hT y, hty, hcard y⟩, le_antisymm ?_ ?_⟩
    · by_contra! hlt
      exact e ((eq_of_subset_of_card_le inter_subset_left (by rw [hcard]; omega)).symm.trans
        (eq_of_subset_of_card_le inter_subset_right (by rw [hcard]; omega)))
    · exact hc ▸ card_le_card (subset_inter hux huy)
  refine ⟨hX, fun s hs => ?_, fun r hr hrc => ?_, ?_, ?_⟩
  · obtain ⟨-, x, hsx⟩ := L.mem_faces_iff_facetPoints.1 hs
    exact ⟨_, (htop _).2 ⟨x, rfl⟩, hsx⟩
  · obtain ⟨-, x, hrx⟩ := L.mem_faces_iff_facetPoints.1 hr
    obtain ⟨p, hp, hpr⟩ := exists_mem_notMem_of_card_lt_card
      (show r.card < (L.facetPoints x).card by rw [hcard]; omega)
    obtain ⟨a, -, rfl⟩ := mem_image.1 hp
    have hr' : r = (univ.erase a).image fun i => L.cornerPosition (x, i) := by
      refine eq_of_subset_of_card_le (fun y hy => ?_) ?_
      · obtain ⟨i, -, rfl⟩ := mem_image.1 (hrx hy)
        exact mem_image_of_mem _ (mem_erase.2 ⟨fun e => hpr (by rw [← e]; exact hy), mem_univ i⟩)
      · rw [card_image_of_injective _ (L.cornerPosition_injective hL x), card_erase_of_mem
          (mem_univ a), card_univ, Fintype.card_fin, hrc]
    have hi : ∀ i, i ≠ a → L.cornerPosition (x, i) ∈ r := fun i hi => by
      rw [hr']
      exact mem_image_of_mem _ (mem_erase.2 ⟨hi, mem_univ i⟩)
    have hne : L.facetPoints x ≠ L.facetPoints (L.flagStep a x) := fun e =>
      L.flagStep_ne a x (L.facetPoints_injective hL e).symm
    rw [card_eq_two]
    refine ⟨_, _, hne, Finset.ext fun q => ?_⟩
    rw [mem_filter, htop, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨y, rfl⟩, hry⟩
      exact (L.flag_eq_or_eq_flagStep hL fun i hia => (L.cornerPosition_eq_iff.1
        (L.cornerPosition_eq_of_mem hL (hry (hi i hia)))).symm).imp (congrArg _) (congrArg _)
    · rintro (rfl | rfl)
      · exact ⟨⟨x, rfl⟩, hrx⟩
      · refine ⟨⟨_, rfl⟩, fun y hy => ?_⟩
        rw [hr'] at hy
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
        exact L.cornerPosition_flagStep (mem_erase.1 hi).1.symm x ▸ hmem _ i
  · intro v w hvw q hq hvq q' hq' hvq'
    obtain ⟨x, rfl⟩ := (htop q).1 hq
    obtain ⟨y, rfl⟩ := (htop q').1 hq'
    obtain ⟨i, -, rfl⟩ := mem_image.1 (hvq (mem_insert_self v {w}))
    obtain ⟨j, -, rfl⟩ := mem_image.1 (hvq (mem_insert_of_mem (mem_singleton_self w)))
    have hof : ∀ {z c}, (subdivision L).cornerVertex c ∈ (subdivision L).facet z →
        L.cornerPosition c ∈ L.facetPoints z := fun {z c} hc =>
      L.image_corner_facet z ▸ mem_image_of_mem SpineModels.corner hc
    have hto : ∀ {z c}, L.cornerPosition c ∈ L.facetPoints z →
        (subdivision L).cornerVertex c ∈ (subdivision L).facet z := fun {z c} hc => by
      obtain ⟨m, -, hm⟩ := mem_image.1 hc
      exact SpineModels.corner_injective hm ▸ (by simp [facet])
    have key := L.edgesConnected_subdivision hL ((subdivision L).cornerVertex (x, i))
      ((subdivision L).cornerVertex (x, j)) (fun e => hvw (congrArg SpineModels.corner e))
      (fun s => Relation.ReflTransGen
        (AdjAround X 3 {L.cornerPosition (x, i), L.cornerPosition (x, j)}) (L.facetPoints x)
          (s.image SpineModels.corner))
      (fun s hs s' hs' his hjs his' hjs' hsh hp => by
        obtain ⟨a, -, rfl⟩ := mem_image.1 hs
        obtain ⟨b, -, rfl⟩ := mem_image.1 hs'
        obtain ⟨p, hpi, hpj, hpa, hpb⟩ := hsh
        simp only [image_corner_facet] at hp ⊢
        have ha : ({L.cornerPosition (x, i), L.cornerPosition (x, j)} : Finset _) ⊆ L.facetPoints a :=
          insert_subset (hof his) (singleton_subset_iff.2 (hof hjs))
        have hb : ({L.cornerPosition (x, i), L.cornerPosition (x, j)} : Finset _) ⊆ L.facetPoints b :=
          insert_subset (hof his') (singleton_subset_iff.2 (hof hjs'))
        refine hp.trans (hadj (u := insert (SpineModels.corner p) _) ha hb
          (insert_subset (L.image_corner_facet a ▸ mem_image_of_mem _ hpa) ha)
          (insert_subset (L.image_corner_facet b ▸ mem_image_of_mem _ hpb) hb) ?_)
        have hpi' : SpineModels.corner p ≠ L.cornerPosition (x, i) :=
          fun e => hpi (SpineModels.corner_injective e)
        have hpj' : SpineModels.corner p ≠ L.cornerPosition (x, j) :=
          fun e => hpj (SpineModels.corner_injective e)
        rw [card_insert_of_notMem (by simp [hpi', hpj']), card_pair hvw])
      _ (mem_image_of_mem _ (mem_univ x)) _ (mem_image_of_mem _ (mem_univ y)) (hto (hmem x i))
      (hto (hmem x j)) (hto (hvq' (by simp))) (hto (hvq' (by simp)))
      (by rw [image_corner_facet])
    rwa [image_corner_facet] at key
  · intro v q hq hvq q' hq' hvq'
    obtain ⟨x, rfl⟩ := (htop q).1 hq
    obtain ⟨y, rfl⟩ := (htop q').1 hq'
    obtain ⟨i, -, rfl⟩ := mem_image.1 hvq
    have hy := L.cornerPosition_eq_of_mem hL hvq'
    let F : (σ × Perm (Fin 4)) × Fin 4 × Fin 4 → Prop := fun u =>
      L.cornerPosition (u.1, u.2.1) = L.cornerPosition (x, i) ∧
        Relation.ReflTransGen (AdjAround X 3 {L.cornerPosition (x, i)}) (L.facetPoints x)
          (L.facetPoints u.1)
    have step : ∀ z a j, a ≠ j → F (z, j, j) → F (L.flagStep a z, j, j) := by
      rintro z a j haj ⟨hz, hr⟩
      refine ⟨(L.cornerPosition_flagStep haj z).trans hz, hr.trans (hadj
        (u := (univ.erase a).image fun k => L.cornerPosition (z, k))
        (singleton_subset_iff.2 (hz ▸ hmem z j))
        (singleton_subset_iff.2 (((L.cornerPosition_flagStep haj z).trans hz) ▸ hmem _ j))
        (image_subset_image (erase_subset a univ)) (fun p hp => ?_) ?_)⟩
      · obtain ⟨m, hm, rfl⟩ := mem_image.1 hp
        exact L.cornerPosition_flagStep (mem_erase.1 hm).1.symm z ▸ hmem _ m
      · rw [card_image_of_injective _ (L.cornerPosition_injective hL z), card_erase_of_mem
          (mem_univ a), card_univ, Fintype.card_fin]
    have hF := L.flag_invariant (fun u => u.2.1 = u.2.2 ∧ F u) (fun z a j k hj hk => propext
      ⟨fun ⟨(e : j = k), h⟩ => by
        subst e
        exact ⟨rfl, L.flagStep_flagStep a z ▸ step _ a j hj h⟩,
      fun ⟨(e : j = k), h⟩ => by
        subst e
        exact ⟨rfl, step z a j hj h⟩⟩)
      (L.cornerPosition_eq_iff.1 hy.symm)
    exact (hF.mp ⟨rfl, rfl, .refl⟩).2.2

omit L hL [Fintype σ] in
/-- In a second subdivision the original vertices have cones over surfaces as stars. -/
theorem hasConeStars_secondSubdivision (K : TetrahedralGluing σ) [Finite σ]
    [Fintype (secondSubdivision K).Vertices] [DecidableEq (secondSubdivision K).Vertices]
    [LinearOrder ((secondSubdivision K).Vertices → ℝ)]
    {V : Finset ((secondSubdivision K).Vertices → ℝ)}
    (hV : (V : Set ((secondSubdivision K).Vertices → ℝ)) =
      SpineModels.corner '' originalVertices K) :
    HasConeStars
      (realise (secondSubdivision K).simplicialComplex.toPreAbstractSimplicialComplex) V := by
  let _ : DecidableEq ((secondSubdivision K).Vertices → ℝ) := LinearOrder.toDecidableEq
  have := Fintype.ofFinite σ
  have hL : ∀ f, (subdivision K).vertexMap f = 1 := fun _ => rfl
  have hroot : ∀ p ∈ V, ∃ x, p = (subdivision K).cornerPosition (x, 0) := fun p hp => by
    obtain ⟨u, ⟨⟨x, i⟩, ⟨(hi : i = 0), -⟩, hc⟩, rfl⟩ := hV.subset (mem_coe.2 hp)
    exact ⟨x, congrArg SpineModels.corner (Subtype.ext (by rw [← hc, hi]; rfl))⟩
  refine IsTetrahedralPseudomanifold.hasConeStars
    ((subdivision K).isTetrahedralPseudomanifold_realise hL)
    (fun p hp => ?_) fun p hp q hq hne hpq => ?_
  · obtain ⟨x, rfl⟩ := hroot p hp
    exact (subdivision K).mem_faces_iff_facetPoints.2 ⟨singleton_nonempty _, x,
      singleton_subset_iff.2 (mem_image_of_mem _ (mem_univ 0))⟩
  · obtain ⟨x, rfl⟩ := hroot p hp
    obtain ⟨y, rfl⟩ := hroot q hq
    obtain ⟨-, z, hz⟩ := (subdivision K).mem_faces_iff_facetPoints.1 hpq
    exact hne (((subdivision K).cornerPosition_eq_of_mem hL (hz (mem_insert_self _ _))).symm.trans
      ((subdivision K).cornerPosition_eq_of_mem hL (hz (mem_insert_of_mem (mem_singleton_self _)))))

end TetrahedralGluing

end
