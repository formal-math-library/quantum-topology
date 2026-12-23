/-
The barycentric subdivision of a complex, halved at a subcomplex.
-/
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.Staircase
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Realization
import Mathlib.Data.Fintype.EquivFin

/-!
# The halved complex

Let `J` be the faces of a finite complex and `L` those of a subcomplex, as sets of vertices.  In
the barycentric subdivision the part where the weight on `L` is at most one half is cut into
products of simplices.  Their staircase triangulation has as vertices the pairs `(a, u)` with `a`
in `L` or empty and `u` in `J` but not in `L` around it: `(∅, u)` is the barycentre of `u` and
`(a, u)` the midpoint between those of `a` and `u`.  A simplex is a set of pairs linearly ordered
componentwise in which each first member is in each second one.

## Main definitions

* `LowDimensionalTopology.subdivisionTriangulation`: the barycentric subdivision.
* `LowDimensionalTopology.halvedTriangulation`: the halved complex, with `LowDimensionalTopology.halvedMap` to it.

## Main results

* `LowDimensionalTopology.bijOn_halvedMap`: the halved complex is the part of weight at most one half on `L`.
-/

open Canon Finset

namespace LowDimensionalTopology

variable {ι : Type*} [DecidableEq ι] {J L : Finset (Finset ι)}

/-- The vertex of the subdivision with the given number. -/
noncomputable def subdivisionFace (J : Finset (Finset ι)) (i : Fin J.card) : Finset ι :=
  (J.equivFin.symm i : Finset ι)

omit [DecidableEq ι] in
/-- The vertices of the subdivision are faces. -/
theorem subdivisionFace_mem (i : Fin J.card) : subdivisionFace J i ∈ J :=
  (J.equivFin.symm i).2

omit [DecidableEq ι] in
/-- Different vertices are different faces. -/
theorem subdivisionFace_injective : Function.Injective (subdivisionFace J) :=
  Subtype.val_injective.comp J.equivFin.symm.injective

omit [DecidableEq ι] in
/-- Every face is a vertex of the subdivision. -/
theorem exists_subdivisionFace_eq {σ : Finset ι} (hσ : σ ∈ J) :
    ∃ i, subdivisionFace J i = σ :=
  ⟨J.equivFin ⟨σ, hσ⟩, by simp [subdivisionFace]⟩

/-- The barycentric subdivision: the chains of faces. -/
noncomputable def subdivisionComplex (J : Finset (Finset ι)) :
    AbstractSimplicialComplex (Fin J.card) where
  faces := {s | s.Nonempty ∧ IsChain (α := Finset ι) (· ⊆ ·) (subdivisionFace J '' s)}
  isRelLowerSet_faces := fun s hs => ⟨hs.1, fun t hts ht =>
    ⟨ht, hs.2.mono (Set.image_mono (Finset.coe_subset.2 hts : (t : Set (Fin J.card)) ⊆ s))⟩⟩
  singleton_mem _ := ⟨singleton_nonempty _, by simp⟩

/-- The subdivision as a triangulation of its realisation. -/
noncomputable def subdivisionTriangulation (J : Finset (Finset ι)) :
    Triangulation (geometricRealization (subdivisionComplex J)) :=
  ⟨J.card, subdivisionComplex J, Homeomorph.refl _⟩

/-- The pairs that are the vertices of the halved complex. -/
def halvedVertices (J L : Finset (Finset ι)) : Finset (Finset ι × Finset ι) :=
  {p ∈ insert ∅ L ×ˢ (J \ L) | p.1 ⊆ p.2}

/-- The pair of the vertex with the given number. -/
noncomputable def halvedPair (J L : Finset (Finset ι)) (v : Fin (halvedVertices J L).card) :
    Finset ι × Finset ι :=
  ((halvedVertices J L).equivFin.symm v : Finset ι × Finset ι)

/-- The pairs of different vertices differ. -/
theorem halvedPair_injective : Function.Injective (halvedPair J L) :=
  Subtype.val_injective.comp (halvedVertices J L).equivFin.symm.injective

/-- What the pair of a vertex satisfies. -/
theorem halvedPair_spec (v : Fin (halvedVertices J L).card) :
    ((halvedPair J L v).1 = ∅ ∨ (halvedPair J L v).1 ∈ L) ∧ (halvedPair J L v).2 ∈ J ∧
      (halvedPair J L v).2 ∉ L ∧ (halvedPair J L v).1 ⊆ (halvedPair J L v).2 := by
  have h : halvedPair J L v ∈ halvedVertices J L := ((halvedVertices J L).equivFin.symm v).2
  simpa [halvedVertices, and_assoc] using h

/-- Every admissible pair is a vertex. -/
theorem exists_halvedPair_eq {p : Finset ι × Finset ι} (h₁ : p.1 = ∅ ∨ p.1 ∈ L) (h₂ : p.2 ∈ J)
    (h₃ : p.2 ∉ L) (h₄ : p.1 ⊆ p.2) : ∃ v, halvedPair J L v = p :=
  ⟨(halvedVertices J L).equivFin ⟨p, by simp [halvedVertices, h₁, h₂, h₃, h₄]⟩,
    by simp [halvedPair]⟩

/-- The halved complex. -/
noncomputable def halvedComplex (J L : Finset (Finset ι)) :
    AbstractSimplicialComplex (Fin (halvedVertices J L).card) where
  faces := {s | s.Nonempty ∧ IsChain (· ≤ ·) (halvedPair J L '' s) ∧
    ∀ v ∈ s, ∀ w ∈ s, (halvedPair J L v).1 ⊆ (halvedPair J L w).2}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht => ⟨ht,
    hs.2.1.mono (Set.image_mono (Finset.coe_subset.2 hts)),
    fun v hv w hw => hs.2.2 v (hts hv) w (hts hw)⟩⟩
  singleton_mem v := ⟨singleton_nonempty _, by simp, fun a ha b hb => by
    rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb]
    exact (halvedPair_spec v).2.2.2⟩

/-- The halved complex as a triangulation of its realisation. -/
noncomputable def halvedTriangulation (J L : Finset (Finset ι)) :
    Triangulation (geometricRealization (halvedComplex J L)) :=
  ⟨(halvedVertices J L).card, halvedComplex J L, Homeomorph.refl _⟩

/-- The share of a vertex in each of its two barycentres. -/
noncomputable def halvedFactor (J L : Finset (Finset ι)) (v : Fin (halvedVertices J L).card) : ℝ :=
  if (halvedPair J L v).1 = ∅ then 1 else 1 / 2

/-- The linear map of the halved complex into the subdivision. -/
noncomputable def halvedMap (J L : Finset (Finset ι)) (x : Fin (halvedVertices J L).card → ℝ)
    (i : Fin J.card) : ℝ :=
  ∑ v, x v * halvedFactor J L v *
    ((if (halvedPair J L v).1 = subdivisionFace J i then 1 else 0) +
      if (halvedPair J L v).2 = subdivisionFace J i then 1 else 0)

/-- The shares are positive. -/
theorem halvedFactor_pos (v : Fin (halvedVertices J L).card) : 0 < halvedFactor J L v := by
  unfold halvedFactor
  split_ifs <;> norm_num

/-- The map is continuous. -/
@[fun_prop]
theorem continuous_halvedMap (J L : Finset (Finset ι)) : Continuous (halvedMap J L) := by
  unfold halvedMap
  fun_prop

/-- Membership of the realisation of the halved complex. -/
theorem mem_realization_halved {x : Fin (halvedVertices J L).card → ℝ} :
    x ∈ geometricRealization (halvedComplex J L) ↔ x ∈ stdSimplex ℝ _ ∧
      IsChain (· ≤ ·) (halvedPair J L '' {v | x v ≠ 0}) ∧
        ∀ v, x v ≠ 0 → ∀ w, x w ≠ 0 → (halvedPair J L v).1 ⊆ (halvedPair J L w).2 := by
  classical
  simp only [geometricRealization, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨s, ⟨-, hs₁, hs₂⟩, hx, hz⟩
    have hsub : ∀ v, x v ≠ 0 → v ∈ s := fun v hv => by_contra fun h => hv (hz v h)
    exact ⟨hx, hs₁.mono (Set.image_mono hsub), fun v hv w hw => hs₂ v (hsub v hv) w (hsub w hw)⟩
  · rintro ⟨hx, h₁, h₂⟩
    refine ⟨({v | x v ≠ 0} : Finset _), ⟨?_, ?_, fun v hv w hw => ?_⟩, hx, fun v hv => by
      simpa using hv⟩
    · by_contra h
      rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
      exact zero_ne_one ((Finset.sum_eq_zero fun v _ => by simpa using h (mem_univ v)).symm.trans
        hx.2)
    · convert h₁ using 2
      simp
    · exact h₂ v (mem_filter.1 hv).2 w (mem_filter.1 hw).2

omit [DecidableEq ι] in
/-- Membership of the realisation of the subdivision. -/
theorem mem_realization_subdivision {y : Fin J.card → ℝ} :
    y ∈ geometricRealization (subdivisionComplex J) ↔ y ∈ stdSimplex ℝ _ ∧
      IsChain (α := Finset ι) (· ⊆ ·) (subdivisionFace J '' {i | y i ≠ 0}) := by
  classical
  simp only [geometricRealization, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨s, ⟨-, hs⟩, hy, hz⟩
    exact ⟨hy, hs.mono (Set.image_mono fun i hi => by_contra fun h => hi (hz i h))⟩
  · rintro ⟨hy, h⟩
    refine ⟨({i | y i ≠ 0} : Finset _), ⟨?_, ?_⟩, hy, fun i hi => by simpa using hi⟩
    · by_contra h'
      rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h'
      exact zero_ne_one ((Finset.sum_eq_zero fun v _ => by simpa using h' (mem_univ v)).symm.trans
        hy.2)
    · convert h using 2
      simp

/-- The weight on `L` of a point of the subdivision. -/
noncomputable def weightOn (J L : Finset (Finset ι)) (y : Fin J.card → ℝ) : ℝ :=
  ∑ i with subdivisionFace J i ∈ L, y i

/-- The coordinate at a face in `L` counts the vertices with that first member, at another face
those with that second member. -/
theorem halvedMap_apply (x : Fin (halvedVertices J L).card → ℝ) (i : Fin J.card)
    (hne : (subdivisionFace J i).Nonempty) :
    halvedMap J L x i = if subdivisionFace J i ∈ L then
      ∑ v with (halvedPair J L v).1 = subdivisionFace J i, x v * halvedFactor J L v
    else ∑ v with (halvedPair J L v).2 = subdivisionFace J i, x v * halvedFactor J L v := by
  rw [halvedMap, Finset.sum_filter, Finset.sum_filter]
  split_ifs with hL <;> refine sum_congr rfl fun v _ => ?_ <;>
    obtain ⟨h₁, -, h₃, -⟩ := halvedPair_spec v
  · rw [if_neg fun e : (halvedPair J L v).2 = _ => h₃ (e ▸ hL), add_zero, mul_ite, mul_one,
      mul_zero]
  · rw [if_neg fun e : (halvedPair J L v).1 = _ => h₁.elim
      (fun h => hne.ne_empty (e.symm.trans h)) fun h => hL (e ▸ h), zero_add, mul_ite, mul_one,
      mul_zero]

variable [Fintype ι]

/-- The halved complex maps onto the part of weight at most one half on `L`, one to one. -/
theorem bijOn_halvedMap (hne : ∀ σ ∈ J, σ.Nonempty) (hLJ : L ⊆ J)
    (hL : ∀ σ ∈ L, ∀ τ ∈ J, τ ⊆ σ → τ ∈ L) :
    Set.BijOn (halvedMap J L) (geometricRealization (halvedComplex J L))
      {y ∈ geometricRealization (subdivisionComplex J) | weightOn J L y ≤ 1 / 2} := by
  classical
  have hLne : ∀ σ ∈ L, σ ≠ ∅ := fun σ h => (hne σ (hLJ h)).ne_empty
  have hcoord : ∀ (x : Fin (halvedVertices J L).card → ℝ) i, halvedMap J L x i = _ :=
    fun x i => halvedMap_apply x i (hne _ (subdivisionFace_mem i))
  -- the coordinates on `L` of an image
  have hq : ∀ x : Fin (halvedVertices J L).card → ℝ, weightOn J L (halvedMap J L x) =
      ∑ v with (halvedPair J L v).1 ≠ ∅, x v * halvedFactor J L v := fun x => by
    rw [weightOn, sum_congr rfl fun i hi => (hcoord x i).trans (if_pos (mem_filter.1 hi).2),
      ← sum_image (f := fun σ => ∑ v with (halvedPair J L v).1 = σ, x v * halvedFactor J L v)
        subdivisionFace_injective.injOn, sum_fiberwise_eq_sum_filter]
    refine sum_congr (Finset.filter_congr fun v _ => ?_) fun _ _ => rfl
    simp only [Finset.mem_image, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨i, hi, e⟩ => e ▸ hLne _ hi, fun h => ?_⟩
    obtain ⟨i, hi⟩ := exists_subdivisionFace_eq (hLJ ((halvedPair_spec v).1.resolve_left h))
    exact ⟨i, hi ▸ (halvedPair_spec v).1.resolve_left h, hi⟩
  -- from a point to the staircase behind it
  let γ (x : Fin (halvedVertices J L).card → ℝ) (p : Finset ι × Finset ι) : ℝ :=
    ∑ v with halvedPair J L v = p, x v * halvedFactor J L v
  have hγrow : ∀ x a, ∑ u, γ x (a, u) = ∑ v with (halvedPair J L v).1 = a,
      x v * halvedFactor J L v := fun x a => by
    rw [← sum_fiberwise ({v | (halvedPair J L v).1 = a} : Finset _)
      (fun v => (halvedPair J L v).2)]
    refine sum_congr rfl fun u _ => sum_congr (Finset.ext fun v => ?_) fun _ _ => rfl
    simp [Prod.ext_iff]
  have hγcol : ∀ x u, ∑ a, γ x (a, u) = ∑ v with (halvedPair J L v).2 = u,
      x v * halvedFactor J L v := fun x u => by
    rw [← sum_fiberwise ({v | (halvedPair J L v).2 = u} : Finset _)
      (fun v => (halvedPair J L v).1)]
    refine sum_congr rfl fun a _ => sum_congr (Finset.ext fun v => ?_) fun _ _ => rfl
    simp [Prod.ext_iff, and_comm]
  have hγv : ∀ x v, γ x (halvedPair J L v) = x v * halvedFactor J L v := fun x v => by
    refine sum_eq_single v (fun w hw hne => absurd (halvedPair_injective (mem_filter.1 hw).2) hne)
      (by simp)
  -- the weight not on `L`, twice
  have hsum : ∀ x : Fin (halvedVertices J L).card → ℝ, ∑ v, x v = 1 →
      ∑ v with (halvedPair J L v).1 = ∅, x v * halvedFactor J L v =
        1 - 2 * weightOn J L (halvedMap J L x) := fun x hx => by
    rw [hq, ← hx, ← sum_filter_add_sum_filter_not univ (fun v => (halvedPair J L v).1 = ∅) x,
      mul_sum]
    have e₁ : ∀ v ∈ ({v | (halvedPair J L v).1 = ∅} : Finset _),
        x v * halvedFactor J L v = x v := fun v hv => by
      rw [halvedFactor, if_pos (mem_filter.1 hv).2, mul_one]
    have e₂ : ∀ v ∈ ({v | ¬ (halvedPair J L v).1 = ∅} : Finset _),
        2 * (x v * halvedFactor J L v) = x v := fun v hv => by
      rw [halvedFactor, if_neg (mem_filter.1 hv).2]
      ring
    rw [sum_congr rfl e₁, sum_congr rfl e₂]
    ring
  refine ⟨fun x hx => ?_, fun x hx x' hx' he => ?_, fun y hy => ?_⟩
  · rw [mem_realization_halved] at hx
    obtain ⟨⟨hx0, hx1⟩, hchain, hcross⟩ := hx
    have hnn : ∀ v, 0 ≤ x v * halvedFactor J L v := fun v =>
      mul_nonneg (hx0 v) (halvedFactor_pos v).le
    have htot : ∑ i, halvedMap J L x i = 1 := by
      rw [← hx1]
      simp only [halvedMap]
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      obtain ⟨h₁, h₂, -, -⟩ := halvedPair_spec v
      rw [← mul_sum, sum_add_distrib, sum_ite_eq_of_injective h₂, halvedFactor]
      rcases h₁ with h | h
      · rw [if_pos h, sum_eq_zero fun i _ => if_neg fun e =>
          (hne _ (subdivisionFace_mem i)).ne_empty (e.symm.trans h)]
        ring
      · rw [if_neg (hLne _ h), sum_ite_eq_of_injective (hLJ h)]
        ring
    have hw : weightOn J L (halvedMap J L x) ≤ 1 / 2 := by
      have := hsum x hx1
      have : 0 ≤ ∑ v with (halvedPair J L v).1 = ∅, x v * halvedFactor J L v :=
        sum_nonneg fun v _ => hnn v
      linarith
    refine ⟨mem_realization_subdivision.2 ⟨⟨fun i => ?_, htot⟩, ?_⟩, hw⟩
    · rw [hcoord]
      split_ifs <;> exact sum_nonneg fun v _ => hnn v
    · have hmem : ∀ i, halvedMap J L x i ≠ 0 → ∃ v, x v ≠ 0 ∧
          (((halvedPair J L v).1 = subdivisionFace J i ∧ subdivisionFace J i ∈ L) ∨
            ((halvedPair J L v).2 = subdivisionFace J i ∧ subdivisionFace J i ∉ L)) :=
        fun i hi => by
          rw [hcoord] at hi
          split_ifs at hi with hiL <;> obtain ⟨v, hv, hne'⟩ := exists_ne_zero_of_sum_ne_zero hi
          · exact ⟨v, left_ne_zero_of_mul hne', .inl ⟨(mem_filter.1 hv).2, hiL⟩⟩
          · exact ⟨v, left_ne_zero_of_mul hne', .inr ⟨(mem_filter.1 hv).2, hiL⟩⟩
      rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ -
      obtain ⟨v, hv, hiv⟩ := hmem i hi
      obtain ⟨w, hw', hjw⟩ := hmem j hj
      have hle := hchain.total (Set.mem_image_of_mem _ hv) (Set.mem_image_of_mem _ hw')
      rcases hiv with ⟨hiv, -⟩ | ⟨hiv, -⟩ <;> rcases hjw with ⟨hjw, -⟩ | ⟨hjw, -⟩ <;>
        rw [← hiv, ← hjw]
      · exact hle.imp (·.1) (·.1)
      · exact .inl (hcross v hv w hw')
      · exact .inr (hcross w hw' v hv)
      · exact hle.imp (·.2) (·.2)
  · rw [mem_realization_halved] at hx hx'
    have hchain : ∀ z, z ∈ stdSimplex ℝ (Fin (halvedVertices J L).card) →
        IsChain (· ≤ ·) (halvedPair J L '' {v | z v ≠ 0}) →
        (∀ p, 0 ≤ γ z p) ∧ IsChain (· ≤ ·) {p | γ z p ≠ 0} := fun z hz hc =>
      ⟨fun p => sum_nonneg fun v _ => mul_nonneg (hz.1 v) (halvedFactor_pos v).le,
        hc.mono fun p hp => by
          obtain ⟨v, hv, hne'⟩ := exists_ne_zero_of_sum_ne_zero hp
          exact ⟨v, left_ne_zero_of_mul hne', (mem_filter.1 hv).2⟩⟩
    have hkey : γ x = γ x' := by
      refine staircase_unique (hchain x hx.1 hx.2.1).1 (hchain x' hx'.1 hx'.2.1).1
        (hchain x hx.1 hx.2.1).2 (hchain x' hx'.1 hx'.2.1).2 (fun a => ?_) fun u => ?_
      · rw [hγrow, hγrow]
        by_cases ha : a = ∅
        · subst ha
          rw [hsum x hx.1.2, hsum x' hx'.1.2, he]
        by_cases haL : a ∈ L
        · obtain ⟨i, rfl⟩ := exists_subdivisionFace_eq (hLJ haL)
          have := congrFun he i
          rwa [hcoord, hcoord, if_pos haL, if_pos haL] at this
        · rw [sum_eq_zero fun v hv => absurd ((mem_filter.1 hv).2 ▸ (halvedPair_spec v).1)
            (by simp [ha, haL]), sum_eq_zero fun v hv =>
            absurd ((mem_filter.1 hv).2 ▸ (halvedPair_spec v).1) (by simp [ha, haL])]
      · rw [hγcol, hγcol]
        by_cases hu : u ∈ J ∧ u ∉ L
        · obtain ⟨i, rfl⟩ := exists_subdivisionFace_eq hu.1
          have := congrFun he i
          rwa [hcoord, hcoord, if_neg hu.2, if_neg hu.2] at this
        · have hz : ∀ z : Fin (halvedVertices J L).card → ℝ,
              ∑ v with (halvedPair J L v).2 = u, z v * halvedFactor J L v = 0 := fun z =>
            sum_eq_zero fun v hv => by
              obtain ⟨-, rfl⟩ := mem_filter.1 hv
              exact absurd ⟨(halvedPair_spec v).2.1, (halvedPair_spec v).2.2.1⟩ hu
          rw [hz, hz]
    funext v
    have := congrFun hkey (halvedPair J L v)
    rw [hγv, hγv] at this
    exact mul_right_cancel₀ (halvedFactor_pos v).ne' this
  · obtain ⟨hy, hyw⟩ := hy
    rw [mem_realization_subdivision] at hy
    obtain ⟨⟨hy0, hy1⟩, hyc⟩ := hy
    set q := weightOn J L y with hqdef
    let f : Finset ι → ℝ := fun a => if a = ∅ then 1 - 2 * q else
      if a ∈ L then ∑ i with subdivisionFace J i = a, y i else 0
    let g : Finset ι → ℝ := fun u => if u ∈ J ∧ u ∉ L then ∑ i with subdivisionFace J i = u, y i
      else 0
    have hf1 : ∀ a, f a ≠ 0 → a = ∅ ∨ (a ∈ L ∧ ∃ i, y i ≠ 0 ∧ subdivisionFace J i = a) :=
      fun a ha => by
        simp only [f] at ha
        split_ifs at ha with h₁ h₂
        · exact .inl h₁
        · obtain ⟨i, hi, hyi⟩ := exists_ne_zero_of_sum_ne_zero ha
          exact .inr ⟨h₂, i, hyi, (mem_filter.1 hi).2⟩
        · exact absurd rfl ha
    have hg1 : ∀ u, g u ≠ 0 → (u ∈ J ∧ u ∉ L) ∧ ∃ i, y i ≠ 0 ∧ subdivisionFace J i = u :=
      fun u hu => by
        simp only [g] at hu
        split_ifs at hu with h
        · obtain ⟨i, hi, hyi⟩ := exists_ne_zero_of_sum_ne_zero hu
          exact ⟨h, i, hyi, (mem_filter.1 hi).2⟩
        · exact absurd rfl hu
    have hcross : ∀ a u, f a ≠ 0 → g u ≠ 0 → a ⊆ u := fun a u ha hu => by
      rcases hf1 a ha with rfl | ⟨haL, i, hi, rfl⟩
      · exact Finset.empty_subset _
      obtain ⟨⟨-, huL⟩, j, hj, rfl⟩ := hg1 u hu
      exact (hyc.total (Set.mem_image_of_mem _ hi) (Set.mem_image_of_mem _ hj)).resolve_right
        fun h => huL (hL _ haL _ (subdivisionFace_mem j) h)
    obtain ⟨γ₀, hγ0, hγc, hγs, hγa, hγb⟩ := exists_staircase f g
      (fun a => by
        simp only [f]
        split_ifs
        · linarith
        · exact sum_nonneg fun i _ => hy0 i
        · exact le_rfl)
      (fun u => by
        simp only [g]
        split_ifs
        · exact sum_nonneg fun i _ => hy0 i
        · exact le_rfl)
      (fun a ha b hb _ => by
        rcases hf1 a ha with rfl | ⟨-, i, hi, rfl⟩
        · exact .inl (Finset.empty_subset _)
        rcases hf1 b hb with rfl | ⟨-, j, hj, rfl⟩
        · exact .inr (Finset.empty_subset _)
        exact hyc.total (Set.mem_image_of_mem _ hi) (Set.mem_image_of_mem _ hj))
      (fun a ha b hb _ => by
        obtain ⟨-, i, hi, rfl⟩ := hg1 a ha
        obtain ⟨-, j, hj, rfl⟩ := hg1 b hb
        exact hyc.total (Set.mem_image_of_mem _ hi) (Set.mem_image_of_mem _ hj))
      (by
        have eL : ∑ a ∈ L, ∑ i with subdivisionFace J i = a, y i = q :=
          sum_fiberwise_eq_sum_filter univ L (subdivisionFace J) y
        have eM : ∑ u with u ∈ J ∧ u ∉ L, ∑ i with subdivisionFace J i = u, y i = 1 - q := by
          rw [sum_fiberwise_eq_sum_filter, hqdef, weightOn, eq_sub_iff_add_eq', ← hy1,
            ← sum_filter_add_sum_filter_not univ (fun i => subdivisionFace J i ∈ L)]
          congr 1
          exact sum_congr (Finset.filter_congr fun i _ => by simp [subdivisionFace_mem i])
            fun _ _ => rfl
        have hf : ∀ a, f a = (if a = ∅ then 1 - 2 * q else 0) +
            if a ∈ L then ∑ i with subdivisionFace J i = a, y i else 0 := fun a => by
          by_cases ha : a = ∅
          · subst ha
            have h0 : (∅ : Finset ι) ∉ L := fun h => hLne ∅ h rfl
            simp [f, h0]
          · simp [f, ha]
        simp only [hf, sum_add_distrib, sum_ite_eq', mem_univ, if_true, ← sum_filter, g]
        rw [Finset.filter_mem_eq_inter, univ_inter, eL, eM]
        ring)
    refine ⟨fun v => γ₀ (halvedPair J L v) / halvedFactor J L v, ?_, ?_⟩
    · have hp : ∀ p, γ₀ p ≠ 0 → ∃ v, halvedPair J L v = p := fun p hp => by
        obtain ⟨ha, hu⟩ := hγs p hp
        exact exists_halvedPair_eq ((hf1 _ ha).imp id (·.1)) (hg1 _ hu).1.1 (hg1 _ hu).1.2
          (hcross _ _ ha hu)
      have hne' : ∀ v, γ₀ (halvedPair J L v) / halvedFactor J L v ≠ 0 →
          γ₀ (halvedPair J L v) ≠ 0 := fun v h =>
        left_ne_zero_of_mul (div_eq_mul_inv (G := ℝ) _ _ ▸ h)
      rw [mem_realization_halved]
      refine ⟨⟨fun v => div_nonneg (hγ0 _) (halvedFactor_pos v).le, ?_⟩, hγc.mono ?_,
        fun v hv w hw => hcross _ _ (hγs _ (hne' v hv)).1 (hγs _ (hne' w hw)).2⟩
      · have hfac : ∀ v, γ₀ (halvedPair J L v) / halvedFactor J L v =
            (fun p : Finset ι × Finset ι => γ₀ p * (if p.1 = ∅ then 1 else 2)) (halvedPair J L v) :=
          fun v => by
            simp only [halvedFactor]
            split_ifs <;> ring
        simp only [hfac]
        rw [← sum_image (f := fun p : Finset ι × Finset ι => γ₀ p * (if p.1 = ∅ then 1 else 2))
          halvedPair_injective.injOn, sum_subset (Finset.subset_univ _) fun p _ hp' => by
            rw [by_contra fun h => hp' (Finset.mem_image.2 ⟨_, mem_univ _, (hp p h).choose_spec⟩),
              zero_mul], Fintype.sum_prod_type]
        rw [Finset.sum_congr rfl fun a _ => show _ = f a * (if a = ∅ then 1 else 2) by
          rw [← hγa a, sum_mul]]
        have : ∀ a, f a * (if a = ∅ then 1 else 2) = (if a = ∅ then 1 - 2 * q else 0) +
            2 * if a ∈ L then ∑ i with subdivisionFace J i = a, y i else 0 := fun a => by
          by_cases ha : a = ∅
          · subst ha
            have h0 : (∅ : Finset ι) ∉ L := fun h => hLne ∅ h rfl
            simp [f, h0]
          · simp [f, ha, mul_comm]
        simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, if_true, ← mul_sum, ← sum_filter]
        rw [Finset.filter_mem_eq_inter, univ_inter, sum_fiberwise_eq_sum_filter]
        show 1 - 2 * q + 2 * weightOn J L y = 1
        ring
      · rintro _ ⟨v, hv, rfl⟩
        exact hne' v hv
    · funext i
      rw [hcoord]
      have hv : ∀ v, γ₀ (halvedPair J L v) / halvedFactor J L v * halvedFactor J L v =
          γ₀ (halvedPair J L v) := fun v => div_mul_cancel₀ _ (halvedFactor_pos v).ne'
      have hi : ∀ (σ : Finset ι), σ = subdivisionFace J i →
          ∑ j with subdivisionFace J j = σ, y j = y i := fun σ hσ =>
        sum_eq_single i (fun j hj hne'' => absurd
          (subdivisionFace_injective ((mem_filter.1 hj).2.trans hσ)) hne'') (by simp [hσ])
      have hp : ∀ p, γ₀ p ≠ 0 → ∃ v, halvedPair J L v = p := fun p hp => by
        obtain ⟨ha, hu⟩ := hγs p hp
        exact exists_halvedPair_eq ((hf1 _ ha).imp id (·.1)) (hg1 _ hu).1.1 (hg1 _ hu).1.2
          (hcross _ _ ha hu)
      have hsel : ∀ P : Finset ι × Finset ι → Prop, [DecidablePred P] →
          ∑ v with P (halvedPair J L v), γ₀ (halvedPair J L v) = ∑ p with P p, γ₀ p :=
        fun P _ => by
          rw [← sum_image (f := γ₀) halvedPair_injective.injOn]
          refine sum_subset (fun p hp' => ?_) fun p hpP hp' => by_contra fun h => hp' ?_
          · obtain ⟨v, hv', rfl⟩ := Finset.mem_image.1 hp'
            exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv').2⟩
          · obtain ⟨v, rfl⟩ := hp p h
            exact Finset.mem_image.2 ⟨v, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hpP).2⟩, rfl⟩
      split_ifs with hiL
      · rw [sum_congr rfl fun v _ => hv v, hsel (fun p => p.1 = subdivisionFace J i)]
        rw [sum_filter, Fintype.sum_prod_type]
        rw [sum_eq_single (subdivisionFace J i) (fun a _ ha => sum_eq_zero fun b _ => if_neg ha)
          (fun h => absurd (mem_univ _) h)]
        simp only [if_true, hγa, f, if_neg (hLne _ hiL), if_pos hiL, hi _ rfl]
      · rw [sum_congr rfl fun v _ => hv v, hsel (fun p => p.2 = subdivisionFace J i)]
        rw [sum_filter, Fintype.sum_prod_type, sum_comm]
        rw [sum_eq_single (subdivisionFace J i) (fun a _ ha => sum_eq_zero fun b _ => if_neg ha)
          (fun h => absurd (mem_univ _) h)]
        simp only [if_true, hγb, g]
        rw [if_pos ⟨subdivisionFace_mem i, hiL⟩, hi _ rfl]
where
  sum_ite_eq_of_injective {σ : Finset ι} (hσ : σ ∈ J) :
      ∑ i, (if σ = subdivisionFace J i then (1 : ℝ) else 0) = 1 := by
    obtain ⟨i, rfl⟩ := exists_subdivisionFace_eq hσ
    simp [subdivisionFace_injective.eq_iff]

end LowDimensionalTopology
