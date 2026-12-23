/-
The glued space of a second barycentric subdivision as a polyhedron.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SubdivisionSpace
import Canon.Lemmas.Topology.SpineModels.Realisation
import Canon.Lemmas.Topology.TetrahedralGluing.SimplicialNames
import Canon.Other.Proofs.Manifold.Triangulation

/-!
# The polyhedron of a subdivided gluing

In the subdivision of a coloured gluing a point is known by its weights at the vertices, so the
glued space is the polyhedron of the sets of vertices of the tetrahedra.  For the second
subdivision of any gluing this polyhedron is the glued space of the gluing, and the original
vertices are the corners of their names.

## Main results

* `TetrahedralGluing.exists_homeomorph_realisation`: coloured gluings, once subdivided.
* `TetrahedralGluing.exists_homeomorph_secondSubdivision`: all gluings, twice subdivided.
-/

open Equiv Finset Topology

noncomputable section

namespace TetrahedralGluing

variable {σ : Type} (G : TetrahedralGluing σ)

/-- Points that differ by a step of a flag across a face where they vanish are glued. -/
theorem mk_flagStep {x : σ × Perm (Fin 4)} {a : Fin 4} (y : stdSimplex ℝ (Fin 4))
    (ha : (y : Fin 4 → ℝ) a = 0) :
    Quot.mk (subdivision G).Glued ⟨G.flagStep a x, y⟩ =
      Quot.mk (subdivision G).Glued ⟨x, y⟩ :=
  (Quot.sound ⟨a, ha, rfl, fun c => by simp [subdivision]⟩).symm

/-- The nonzero weights are at one or two labels or at all but one. -/
theorem exists_support_cases : ∀ S : Finset (Fin 4), S.Nonempty →
    (∃ i j, ∀ k, k ∈ S ↔ k = i ∨ k = j) ∨ ∃ a, ∀ i, i ≠ a → i ∈ S := by
  decide

variable (L : TetrahedralGluing σ) [DecidableEq (subdivision L).Vertices]

/-- The weights of a point at the vertices. -/
def vertexWeights (p : Σ _ : σ × Perm (Fin 4), stdSimplex ℝ (Fin 4)) :
    (subdivision L).Vertices → ℝ :=
  fun v => ∑ i, if (subdivision L).cornerVertex (p.1, i) = v then (p.2 : Fin 4 → ℝ) i else 0

/-- Glued points have the same weights. -/
theorem vertexWeights_eq_of_glued {p q : Σ _ : σ × Perm (Fin 4), stdSimplex ℝ (Fin 4)}
    (h : (subdivision L).Glued p q) : L.vertexWeights p = L.vertexWeights q := by
  obtain ⟨x, y⟩ := p
  obtain ⟨a, ha, hx, hy⟩ := h
  obtain ⟨x', y'⟩ := q
  subst hx
  obtain rfl : y' = y := DFunLike.ext _ _ fun c => by simpa [subdivision] using hy c
  funext v
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i = a
  · subst hi
    simp only [ha, ite_self]
  · have hc : (subdivision L).cornerClass (((subdivision L).partner (x, a)).1, i) =
        (subdivision L).cornerClass (x, i) :=
      (subdivision L).endPair_map (Ne.symm hi) (Ne.symm hi)
    simp only [L.cornerVertex_eq_iff.2 hc]

variable (hL : ∀ f, L.vertexMap f = 1)
include hL

/-- The weight at a corner is the coordinate. -/
theorem vertexWeights_apply (p : Σ _ : σ × Perm (Fin 4), stdSimplex ℝ (Fin 4)) (i : Fin 4) :
    L.vertexWeights p ((subdivision L).cornerVertex (p.1, i)) = (p.2 : Fin 4 → ℝ) i := by
  rw [vertexWeights, sum_eq_single i (fun j _ hj => if_neg fun h => hj
    (L.cellLabels_eq hL (L.cornerVertex_eq_iff.1 h)).1) (by simp), if_pos rfl]

/-- A point is known by its weights. -/
theorem eq_of_vertexWeights_eq {p q : Σ _ : σ × Perm (Fin 4), stdSimplex ℝ (Fin 4)}
    (h : L.vertexWeights p = L.vertexWeights q) :
    Quot.mk (subdivision L).Glued p = Quot.mk (subdivision L).Glued q := by
  classical
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  have hy1 : ∑ k, (y : Fin 4 → ℝ) k = 1 := y.2.2
  have hy1' : ∑ k, (y' : Fin 4 → ℝ) k = 1 := y'.2.2
  have key : ∀ i, (y : Fin 4 → ℝ) i ≠ 0 → (y' : Fin 4 → ℝ) i = (y : Fin 4 → ℝ) i ∧
      (subdivision L).cornerClass (x, i) = (subdivision L).cornerClass (x', i) := by
    intro i hi
    have e := congrFun h ((subdivision L).cornerVertex (x, i))
    rw [L.vertexWeights_apply hL ⟨x, y⟩ i] at e
    obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero (show L.vertexWeights ⟨x', y'⟩
      ((subdivision L).cornerVertex (x, i)) ≠ 0 from e ▸ hi)
    rw [ite_ne_right_iff] at hj
    have hc := L.cornerVertex_eq_iff.1 hj.1
    obtain rfl : j = i := (L.cellLabels_eq hL hc).1
    rw [← L.cornerVertex_eq_iff.2 hc, L.vertexWeights_apply hL ⟨x', y'⟩] at e
    exact ⟨e.symm, hc.symm⟩
  obtain rfl : y = y' := by
    refine DFunLike.ext _ _ fun i => Eq.symm ?_
    by_cases hi : (y : Fin 4 → ℝ) i = 0
    · by_contra hne
      have hs : ∑ k, (y : Fin 4 → ℝ) k < ∑ k, (y' : Fin 4 → ℝ) k := by
        refine sum_lt_sum (fun k _ => ?_) ⟨i, mem_univ i, ?_⟩
        · by_cases hk : (y : Fin 4 → ℝ) k = 0
          · exact hk ▸ y'.2.1 k
          · exact (key k hk).1.ge
        · exact hi ▸ lt_of_le_of_ne (y'.2.1 i) fun e => hne (e.symm.trans hi.symm)
      rw [hy1, hy1'] at hs
      exact lt_irrefl _ hs
    · exact (key i hi).1
  have hS : (univ.filter fun i => (y : Fin 4 → ℝ) i ≠ 0).Nonempty := by
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := (y : Fin 4 → ℝ))
      (by rw [hy1]; exact one_ne_zero)
    exact ⟨i, mem_filter.2 ⟨mem_univ i, hi⟩⟩
  rcases exists_support_cases _ hS with ⟨i, j, hij⟩ | ⟨a, ha⟩
  · have hne : ∀ k, k = i ∨ k = j → (y : Fin 4 → ℝ) k ≠ 0 := fun k hk =>
      (mem_filter.1 ((hij k).2 hk)).2
    have hzero : ∀ a, a ≠ i → a ≠ j → (y : Fin 4 → ℝ) a = 0 := fun a hai haj => by
      by_contra hne'
      exact ((hij a).1 (mem_filter.2 ⟨mem_univ a, hne'⟩)).elim hai haj
    have he : (subdivision L).endPair (x, i, j) = (subdivision L).endPair (x', i, j) := by
      by_cases hd : i = j
      · subst hd
        exact (key i (hne i (.inl rfl))).2
      · exact L.endPair_eq_of_cornerClass hL hd (key i (hne i (.inl rfl))).2
          (key j (hne j (.inr rfl))).2
    have := L.flag_invariant (fun u => if u.2 = (i, j)
      then some (Quot.mk (subdivision L).Glued ⟨u.1, y⟩) else none) (fun z a k l hk hl => ?_) he
    · simpa using this
    · by_cases hkl : ((k, l) : Fin 4 × Fin 4) = (i, j)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkl
        simp [L.mk_flagStep y (hzero a hk hl)]
      · simp [hkl]
  · have hne : ∀ i, i ≠ a → (y : Fin 4 → ℝ) i ≠ 0 := fun i hi => (mem_filter.1 (ha i hi)).2
    by_cases h0 : (y : Fin 4 → ℝ) a = 0
    · rcases L.flag_eq_or_eq_flagStep hL fun i hi => (key i (hne i hi)).2 with rfl | rfl
      · rfl
      · exact (L.mk_flagStep y h0).symm
    · obtain rfl : x = x' := L.flag_eq_of_cornerClass hL fun i => (key i
        (if hi : i = a then hi ▸ h0 else hne i hi)).2
      rfl

variable [Finite σ] [Fintype (subdivision L).Vertices]

omit [Finite σ] in
/-- The weights of the points fill the polyhedron. -/
theorem range_vertexWeights :
    Set.range L.vertexWeights =
      (SpineModels.realise
        (subdivision L).simplicialComplex.toPreAbstractSimplicialComplex).space := by
  have hinj : ∀ x, Function.Injective fun i => (subdivision L).cornerVertex (x, i) :=
    fun x i j h => (L.cellLabels_eq hL (L.cornerVertex_eq_iff.1 h)).1
  refine Set.Subset.antisymm (Set.range_subset_iff.2 fun p => ?_) fun z hz => ?_
  · refine SpineModels.mem_space_realise_iff.2 ⟨fun v => sum_nonneg fun i _ => ?_, ?_, ?_, p.1,
      fun v hv => ?_⟩
    · split_ifs
      exacts [p.2.2.1 i, le_rfl]
    · simp only [vertexWeights]
      rw [sum_comm]
      simp
    · obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (s := univ)
        (f := (p.2 : Fin 4 → ℝ)) (p.2.2.2.trans_ne one_ne_zero)
      exact ⟨(subdivision L).cornerVertex (p.1, i),
        mem_filter.2 ⟨mem_univ _, by rwa [L.vertexWeights_apply hL]⟩⟩
    · obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (mem_filter.1 hv).2
      rw [L.facet_eq]
      exact mem_image.2 ⟨i, mem_univ i, (ite_ne_right_iff.1 hi).1⟩
  · obtain ⟨h0, h1, -, x, hx⟩ := SpineModels.mem_space_realise_iff.1 hz
    have hout : ∀ v, v ∉ (subdivision L).facet x → z v = 0 := fun v hv => by
      by_contra hne
      exact hv (hx (mem_filter.2 ⟨mem_univ v, hne⟩))
    have hsum : ∑ i, z ((subdivision L).cornerVertex (x, i)) = 1 := by
      rw [← h1, ← sum_subset ((subdivision L).facet x).subset_univ fun v _ hv => hout v hv,
        L.facet_eq, sum_image fun i _ j _ h => hinj x h]
    refine ⟨⟨x, fun i => z ((subdivision L).cornerVertex (x, i)), fun _ => h0 _, hsum⟩,
      funext fun v => ?_⟩
    by_cases hv : v ∈ (subdivision L).facet x
    · rw [L.facet_eq] at hv
      obtain ⟨i, -, rfl⟩ := mem_image.1 hv
      exact L.vertexWeights_apply hL _ i
    · rw [hout v hv, vertexWeights]
      refine sum_eq_zero fun i _ => if_neg fun h => hv ?_
      rw [L.facet_eq]
      exact mem_image.2 ⟨i, mem_univ i, h⟩

/-- The glued space of a subdivided coloured gluing is the polyhedron of its tetrahedra, each
vertex going to the unit vector of its name. -/
theorem exists_homeomorph_realisation :
    ∃ h : (subdivision L).space ≃ₜ
        ↥(SpineModels.realise
          (subdivision L).simplicialComplex.toPreAbstractSimplicialComplex).space,
      ∀ x i, (h ((subdivision L).vertex x i) : (subdivision L).Vertices → ℝ) =
        SpineModels.corner ((subdivision L).cornerVertex (x, i)) := by
  classical
  set S := (SpineModels.realise
    (subdivision L).simplicialComplex.toPreAbstractSimplicialComplex).space with hS
  have hmem : ∀ p, L.vertexWeights p ∈ S := fun p => by
    rw [hS, ← L.range_vertexWeights hL]
    exact Set.mem_range_self p
  let Φ : (subdivision L).space → S := Quot.lift (fun p => ⟨L.vertexWeights p, hmem p⟩)
    fun p q h => Subtype.ext (L.vertexWeights_eq_of_glued h)
  have hinjΦ : Function.Injective Φ := by
    rintro ⟨p⟩ ⟨q⟩ h
    exact L.eq_of_vertexWeights_eq hL (congrArg Subtype.val h)
  have hsurj : Function.Surjective Φ := by
    rintro ⟨z, hz⟩
    obtain ⟨p, hp⟩ := (L.range_vertexWeights hL).symm.subset hz
    exact ⟨Quot.mk _ p, Subtype.ext hp⟩
  have hcont : Continuous Φ := by
    refine continuous_quot_lift _ (continuous_sigma fun x => ?_)
    refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
    refine continuous_finsetSum _ fun i _ => ?_
    by_cases h : (subdivision L).cornerVertex (x, i) = v
    · simp only [if_pos h]
      exact (continuous_apply i).comp continuous_subtype_val
    · simp only [if_neg h]
      exact continuous_const
  refine ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ ⟨hinjΦ, hsurj⟩), fun x i => ?_⟩
  show L.vertexWeights _ = _
  funext v
  rw [vertexWeights, sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
  simp [SpineModels.corner, Pi.single_apply, eq_comm]

variable {σ : Type} [Finite σ] (K : TetrahedralGluing σ)
  [Fintype (secondSubdivision K).Vertices] [DecidableEq (secondSubdivision K).Vertices]

omit hL in
/-- The polyhedron of the second subdivision is the glued space, the unit vectors of the original
vertices going onto the vertices. -/
theorem exists_homeomorph_secondSubdivision :
    ∃ h : ↥(SpineModels.realise
        (secondSubdivision K).simplicialComplex.toPreAbstractSimplicialComplex).space ≃ₜ K.space,
      ∀ p, h p ∈ Set.range (fun x : σ × Fin 4 => K.vertex x.1 x.2) ↔
        (p : (secondSubdivision K).Vertices → ℝ) ∈
          SpineModels.corner '' K.originalVertices := by
  obtain ⟨h₁, hh₁⟩ := (subdivision K).exists_homeomorph_subdivision
  obtain ⟨h₂, hh₂⟩ := K.exists_homeomorph_subdivision
  obtain ⟨r, hr⟩ := (subdivision K).exists_homeomorph_realisation fun _ => rfl
  refine ⟨r.symm.trans (h₁.trans h₂), fun p => ?_⟩
  have hvert : ∀ t (π ρ : Perm (Fin 4)), ρ 0 = 0 →
      h₂ (h₁ ((secondSubdivision K).vertex ((t, π), ρ) 0)) = K.vertex t (π 0) := fun t π ρ hρ => by
    rw [hh₁, hρ, hh₂]
  constructor
  · rintro ⟨⟨t, i⟩, hti⟩
    refine ⟨(secondSubdivision K).cornerVertex (((t, swap 0 i), 1), 0),
      ⟨(((t, swap 0 i), 1), 0), ⟨rfl, rfl, trivial⟩, rfl⟩, ?_⟩
    rw [← hr]
    congr 1
    apply r.symm.injective
    rw [r.symm_apply_apply]
    apply (h₁.trans h₂).injective
    exact ((hvert t (swap 0 i) 1 rfl).trans (by rw [swap_apply_left])).trans hti
  · rintro ⟨v, ⟨⟨⟨⟨t, π⟩, ρ⟩, i⟩, ⟨hi, hρ, -⟩, hc⟩, hv⟩
    simp only at hi hρ
    subst hi
    refine ⟨(t, π 0), ?_⟩
    have hp : p = r ((secondSubdivision K).vertex ((t, π), ρ) 0) := Subtype.ext (by
      rw [hr, ← hv]
      exact congrArg SpineModels.corner (Subtype.ext hc.symm))
    subst hp
    simpa using (hvert t π ρ hρ).symm

end TetrahedralGluing
