/-
The relative intersection number is additive.
-/
import Canon.Lemmas.EmbeddedContact.DisjointUnion
import Canon.Lemmas.EmbeddedContact.Intersection.Symm
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# The relative intersection number is additive

## Main results

* `EmbeddedContact.HasRelativeIntersection.sum_left`,
  `EmbeddedContact.HasRelativeIntersection.sum_right`: additivity under disjoint unions.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x}
  {u u' v v' : Parametrisation M} {q q' : ℤ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential on the first surface of a disjoint union. -/
theorem pairDeriv_sum_inl (z : u.Domain) (h : ℂ) :
    pairDeriv (u.sum u').map (Sum.inl z : u.Domain ⊕ u'.Domain) h = pairDeriv u.map z h := by
  have h1 := Manifold.mfderiv_comp_inl (I := 𝓘(ℝ, ℂ)) (I₂ := 𝓘(ℝ, ℝ))
    (fun z' : u.Domain ⊕ u'.Domain => ((u.sum u').map z').1) z
  have h2 := Manifold.mfderiv_comp_inl (I := 𝓘(ℝ, ℂ)) (I₂ := 𝓡 3)
    (fun z' : u.Domain ⊕ u'.Domain => ((u.sum u').map z').2) z
  exact Prod.ext (DFunLike.congr_fun h1.symm h) (DFunLike.congr_fun h2.symm h)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential on the second surface of a disjoint union. -/
theorem pairDeriv_sum_inr (z : u'.Domain) (h : ℂ) :
    pairDeriv (u.sum u').map (Sum.inr z : u.Domain ⊕ u'.Domain) h = pairDeriv u'.map z h := by
  have h1 := Manifold.mfderiv_comp_inr (I := 𝓘(ℝ, ℂ)) (I₂ := 𝓘(ℝ, ℝ))
    (fun z' : u.Domain ⊕ u'.Domain => ((u.sum u').map z').1) z
  have h2 := Manifold.mfderiv_comp_inr (I := 𝓘(ℝ, ℂ)) (I₂ := 𝓡 3)
    (fun z' : u.Domain ⊕ u'.Domain => ((u.sum u').map z').2) z
  exact Prod.ext (DFunLike.congr_fun h1.symm h) (DFunLike.congr_fun h2.symm h)

/-- A number of intersections with a disjoint union is the sum of those with its two parts. -/
theorem IsCount.exists_add_eq {g : v.Domain → ℝ × M} (h : IsCount α (u.sum u').map g q) :
    ∃ q₁ q₂, IsCount α u.map g q₁ ∧ IsCount α u'.map g q₂ ∧ q₁ + q₂ = q := by
  obtain ⟨(S : Finset ((u.Domain ⊕ u'.Domain) × v.Domain)), hS, hS0, rfl⟩ := h
  let e := Equiv.sumProdDistrib u.Domain u'.Domain v.Domain
  let S' := S.map e.toEmbedding
  have hl : ∀ r : u.Domain × v.Domain, r ∈ S'.toLeft ↔
      r ∈ {r ∈ u.interior ×ˢ v.interior | u.map r.1 = g r.2} := fun r =>
    (Finset.mem_toLeft.trans Finset.mem_map_equiv).trans
      ((Set.ext_iff.1 hS (Sum.inl r.1, r.2)).trans
        (and_congr_left fun _ => and_congr_left fun _ => Parametrisation.inl_mem_interior))
  have hr : ∀ r : u'.Domain × v.Domain, r ∈ S'.toRight ↔
      r ∈ {r ∈ u'.interior ×ˢ v.interior | u'.map r.1 = g r.2} := fun r =>
    (Finset.mem_toRight.trans Finset.mem_map_equiv).trans
      ((Set.ext_iff.1 hS (Sum.inr r.1, r.2)).trans
        (and_congr_left fun _ => and_congr_left fun _ => Parametrisation.inr_mem_interior))
  have hls : ∀ r : u.Domain × v.Domain, intersectionSign α (u.sum u').map g
      (Sum.inl r.1 : u.Domain ⊕ u'.Domain) r.2 = intersectionSign α u.map g r.1 r.2 := fun r => by
    simp only [intersectionSign, pairDeriv_sum_inl]
    rfl
  have hrs : ∀ r : u'.Domain × v.Domain, intersectionSign α (u.sum u').map g
      (Sum.inr r.1 : u.Domain ⊕ u'.Domain) r.2 = intersectionSign α u'.map g r.1 r.2 := fun r => by
    simp only [intersectionSign, pairDeriv_sum_inr]
    rfl
  refine ⟨_, _, ⟨S'.toLeft, Set.ext hl, fun r h => ?_, rfl⟩,
    ⟨S'.toRight, Set.ext hr, fun r h => ?_, rfl⟩, ?_⟩
  · exact (hls r).symm.trans_ne (hS0 (Sum.inl r.1, r.2)
      (Finset.mem_map_equiv.1 (Finset.mem_toLeft.1 h)))
  · exact (hrs r).symm.trans_ne (hS0 (Sum.inr r.1, r.2)
      (Finset.mem_map_equiv.1 (Finset.mem_toRight.1 h)))
  · let F : (u.Domain ⊕ u'.Domain) × v.Domain → ℤ := fun r =>
      intersectionSign α (u.sum u').map g r.1 r.2
    calc
      _ = ∑ r ∈ S'.toLeft, F (e.symm (Sum.inl r)) + ∑ r ∈ S'.toRight, F (e.symm (Sum.inr r)) :=
        congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ => (hls r).symm)
          (Finset.sum_congr rfl fun r _ => (hrs r).symm)
      _ = ∑ r ∈ S'.toLeft.disjSum S'.toRight, F (e.symm r) :=
        (Finset.sum_disjSum S'.toLeft S'.toRight fun r => F (e.symm r)).symm
      _ = ∑ r ∈ S, F r := by
        rw [Finset.toLeft_disjSum_toRight, Finset.sum_map]
        exact Finset.sum_congr rfl fun r _ => congrArg F (e.symm_apply_apply r)

/-- **Additivity in the first surface**: the relative intersection number of a disjoint union with a
surface is the sum of those of its parts. -/
theorem HasRelativeIntersection.sum_left [T2Space M] [CompactSpace M]
    (hα : Manifold3.IsContactForm o α) (h : HasRelativeIntersection α ψ u v q)
    (h' : HasRelativeIntersection α ψ u' v q') :
    HasRelativeIntersection α ψ (u.sum u') v (q + q') := by
  obtain ⟨hu, hv, P, hP, hP0, hP1, -⟩ := id h
  have hs := hu.sum h'.1
  obtain ⟨r, hr⟩ := exists_hasRelativeIntersection_of_motion hα hs hv hP hP0 hP1
  obtain ⟨ε, h1, h2, h3, -, Ψ, -, hg, r', hr'⟩ := ((h.eventually_eq hα hP hP0 hP1).and
    ((h'.eventually_eq hα hP hP0 hP1).and ((hr.eventually_eq hα hP hP0 hP1).and
      (eventually_exists_isotopy_isCount hα hs hv hP hP0 hP1)))).exists
  obtain ⟨q₁, q₂, hq₁, hq₂, rfl⟩ := hr'.exists_add_eq
  rw [← h1 _ _ hg hq₁, ← h2 _ _ hg hq₂, h3 _ _ hg hr']
  exact hr

/-- **Additivity in the second surface.** -/
theorem HasRelativeIntersection.sum_right [T2Space M] [CompactSpace M]
    (hα : Manifold3.IsContactForm o α) (h : HasRelativeIntersection α ψ u v q)
    (h' : HasRelativeIntersection α ψ u v' q') :
    HasRelativeIntersection α ψ u (v.sum v') (q + q') :=
  ((h.symm hα).sum_left hα (h'.symm hα)).symm hα

end EmbeddedContact
