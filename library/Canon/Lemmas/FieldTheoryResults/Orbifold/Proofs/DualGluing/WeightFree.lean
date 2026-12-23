/-
Dual weights as weights read from the boundary.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Value
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.StateGluing

/-!
# Dual weights and weightings

A simplex of a triangulated bordism lies in the boundary exactly when it is a simplex of one of
the two ends.  So exponents with the dual weights are weightings of the triangulation in the
reversed order, and when weightings do not change the map of a system, the map of the system of
a triangulated bordism does not depend on such exponents.

## Main results

* `FieldTheoryResults.Orbifold.boundaryWeight_eq_dualWeight`: the two weights agree.
* `FieldTheoryResults.Orbifold.isWeighting_reversed_iff`: weightings in the reversed order.
* `FieldTheoryResults.Orbifold.ignoresExponents_of_isWeightFree`: independence of the exponents.
-/

open Set Function AbstractSimplicialComplex CategoryTheory MonoidalCategory
open scoped Manifold
open DGGPR DefectTQFT DefectTQFT.SpecialOrbifoldDatum

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold

section End

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N] {T : TriangulationB M}
  {R : TriangulationB N} {ι : Fin R.numVertices → Fin T.numVertices} {incl : N → M}
  (hι : Function.Injective ι) (hmem : ∀ q ∈ R.faces, q.image ι ∈ T.faces)
  (happly : ∀ (y : R.complex.stdRealization) (y' : T.complex.stdRealization),
    (∀ v, (y' : Fin T.numVertices → ℝ) (ι v) = (y : Fin R.numVertices → ℝ) v) →
      T.toHomeomorph y' = incl (R.toHomeomorph y))

include hι happly in
/-- The closed face of a simplex of an end goes into the end. -/
theorem mem_range_of_mem_closedFace_image {q : Finset (Fin R.numVertices)} (hq : q ∈ R.faces)
    {z : T.complex.stdRealization}
    (hz : (z : Fin T.numVertices → ℝ) ∈ closedFace (q.image ι)) :
    T.toHomeomorph z ∈ range incl := by
  classical
  have hy : (fun v => (z : Fin T.numVertices → ℝ) (ι v)) ∈ closedFace q := by
    refine ⟨⟨fun v => hz.1.1 _, ?_⟩, fun v hv => hz.2 _ fun h => hv ?_⟩
    · calc ∑ v, (z : Fin T.numVertices → ℝ) (ι v)
          = ∑ w ∈ Finset.univ.image ι, (z : Fin T.numVertices → ℝ) w :=
            (Finset.sum_image hι.injOn).symm
        _ = ∑ w, (z : Fin T.numVertices → ℝ) w :=
            Finset.sum_subset (Finset.subset_univ _) fun w _ hw =>
              hz.2 w fun h => hw (Finset.image_subset_image (Finset.subset_univ q) h)
        _ = 1 := hz.1.2
    · obtain ⟨x, hx, e⟩ := Finset.mem_image.1 h
      exact hι e ▸ hx
  exact ⟨_, (happly ⟨_, closedFace_subset_realization R.complex hq hy⟩ z fun v => rfl).symm⟩

include hι hmem happly in
/-- A simplex whose barycentre goes into an end is the image of a simplex of that end. -/
theorem exists_image_eq_of_mem_range {e : Finset (Fin T.numVertices)}
    {z : T.complex.stdRealization}
    (hz : ∀ v, (z : Fin T.numVertices → ℝ) v ≠ 0 ↔ v ∈ e)
    (h : T.toHomeomorph z ∈ range incl) : ∃ q ∈ R.faces, q.image ι = e := by
  classical
  obtain ⟨p, hp⟩ := h
  obtain ⟨y, rfl⟩ := R.toHomeomorph.surjective p
  obtain ⟨z', hz'⟩ := HQFT.StateSum.exists_extend_mem_stdRealization hι hmem y
  have hzy : z' = z := T.toHomeomorph.injective
    ((happly y z' fun v => by rw [hz']; exact hι.extend_apply _ _ v).trans hp)
  subst hzy
  obtain ⟨s, hs, hys⟩ := Set.mem_iUnion₂.1 y.2
  refine ⟨Finset.univ.filter fun v => (y : Fin R.numVertices → ℝ) v ≠ 0, R.down_closed s hs _
    (fun v hv => by_contra fun hvs => (Finset.mem_filter.1 hv).2 (hys.2 v hvs)) ?_, ?_⟩
  · by_contra hne
    have h0 : ∀ v, (y : Fin R.numVertices → ℝ) v = 0 := fun v => by_contra fun hv =>
      hne ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩⟩
    exact one_ne_zero (hys.1.2.symm.trans (Finset.sum_eq_zero fun v _ => h0 v))
  · ext w
    rw [← hz w, hz']
    by_cases hw : ∃ v, ι v = w
    · obtain ⟨v, rfl⟩ := hw
      simp [hι.extend_apply, hι.eq_iff]
    · simp only [Function.extend_apply' _ _ _ hw, Pi.zero_apply, ne_eq, not_true, iff_false,
        Finset.mem_image, not_exists, not_and]
      exact fun v _ e' => hw ⟨v, e'⟩

end End

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y} {τ : OrderedTriangulation X}
  {τ' : OrderedTriangulation Y} (t : BordismTriangulation W τ τ')

/-- **The weight read from the boundary is the Euler weight of the dual stratum.** -/
theorem boundaryWeight_eq_dualWeight {e : Finset (Fin t.toTriangulation.numVertices)}
    (he : e ∈ t.toTriangulation.faces) :
    boundaryWeight t.toTriangulation e = dualWeight t e := by
  classical
  have hin := fun y y' h =>
    t.inVertex_apply y y' (Manifold.halfLineMk 0) (Manifold.halfLineCoord_mk_of_nonneg le_rfl) h
  have hout := fun y y' h =>
    t.outVertex_apply y y' (Manifold.halfLineMk 0) (Manifold.halfLineCoord_mk_of_nonneg le_rfl) h
  unfold boundaryWeight dualWeight
  refine if_congr ⟨fun hall => ?_, ?_⟩ rfl rfl
  · obtain ⟨v, hv⟩ := t.toTriangulation.nonempty_of_mem e he
    let b : Fin t.toTriangulation.numVertices → ℝ := fun w =>
      if w ∈ e then (e.card : ℝ)⁻¹ else 0
    have hb : b ∈ closedFace e := ⟨⟨fun w => by
      show 0 ≤ b w
      simp only [b]
      split_ifs <;> positivity, by
      simp only [b, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hv))⟩,
      fun w hw => if_neg hw⟩
    let z : t.toTriangulation.complex.stdRealization :=
      ⟨b, closedFace_subset_realization t.toTriangulation.complex he hb⟩
    have hz : ∀ w, (z : Fin t.toTriangulation.numVertices → ℝ) w ≠ 0 ↔ w ∈ e := fun w => by
      show b w ≠ 0 ↔ _
      by_cases hw : w ∈ e
      · simp [b, hw, Finset.card_ne_zero_of_mem hv]
      · simp [b, hw]
    rcases (Set.ext_iff.1 W.boundary_eq _).1 (hall z hb) with ⟨⟨u, p⟩, hu, hp⟩ | ⟨⟨u, p⟩, hu, hp⟩
    · obtain rfl := (BordismB.halfLine_coord_eq_zero_iff u).1 hu
      exact Or.inl (exists_image_eq_of_mem_range t.strictMono_inVertex.injective t.inVertex_mem
        (incl := fun p => W.inCollar (Manifold.halfLineMk 0, p)) hin hz ⟨p, hp⟩)
    · obtain rfl := (BordismB.halfLine_coord_eq_zero_iff u).1 hu
      exact Or.inr (exists_image_eq_of_mem_range t.strictMono_outVertex.injective t.outVertex_mem
        (incl := fun p => W.outCollar (Manifold.halfLineMk 0, p)) hout hz ⟨p, hp⟩)
  · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) z hz
    · obtain ⟨p, hp⟩ := mem_range_of_mem_closedFace_image t.strictMono_inVertex.injective
        (incl := fun p => W.inCollar (Manifold.halfLineMk 0, p)) hin hq hz
      rw [← hp]
      exact (Set.ext_iff.1 W.boundary_eq _).2
        (Or.inl ⟨_, Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩)
    · obtain ⟨p, hp⟩ := mem_range_of_mem_closedFace_image t.strictMono_outVertex.injective
        (incl := fun p => W.outCollar (Manifold.halfLineMk 0, p)) hout hq hz
      rw [← hp]
      exact (Set.ext_iff.1 W.boundary_eq _).2
        (Or.inr ⟨_, Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩)

section Reversed

variable {M : Type} [TopologicalSpace M] (T : TriangulationB M)

/-- The share of an edge in the reversed order. -/
theorem edgeShare_reversed (n : T.Simplex 3 → Fin 4 → Fin 4 → ℕ)
    (e : Finset (Fin T.numVertices)) (s : T.Simplex 3) :
    edgeShare (reversed T) (fun r => reversedExponent (n (reversedSimplex.symm r)))
      (e.map Fin.revPerm.toEmbedding) (reversedSimplex s) = edgeShare T n e s := by
  classical
  let ρ : Fin 4 × Fin 4 ≃ Fin 4 × Fin 4 :=
    (Equiv.prodComm _ _).trans (Fin.revPerm.prodCongr Fin.revPerm)
  unfold edgeShare
  rw [← ρ.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨a, b⟩ := x
  simp only [ρ, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    Equiv.prodCongr_apply, Prod.map_apply, Fin.revPerm_apply, reversedSimplex_vertex, Fin.rev_rev,
    Equiv.symm_apply_apply, Fin.rev_lt_rev, reversedExponent]
  refine if_congr (and_congr_right' ?_) rfl rfl
  refine Iff.trans ?_ (Finset.map_injective Fin.revPerm.toEmbedding).eq_iff
  rw [Finset.map_insert, Finset.map_singleton, Finset.pair_comm]
  rfl

variable [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]

/-- Reversing the order keeps the weights. -/
theorem boundaryWeight_reversed (e : Finset (Fin T.numVertices)) :
    boundaryWeight (reversed T) (e.map Fin.revPerm.toEmbedding) = boundaryWeight T e := by
  classical
  refine if_congr ⟨fun h z hz => ?_, fun h z hz => ?_⟩ rfl rfl
  · let r := (TriangulationB.reindexHomeomorph T.faces (Fin.revPerm : Equiv.Perm _)).symm z
    have hr := h r ⟨⟨fun i => hz.1.1 _, (Equiv.sum_comp _ _).trans hz.1.2⟩, fun i hi =>
      hz.2 _ fun he => hi (Finset.mem_map.2 ⟨_, he, Equiv.apply_symm_apply _ _⟩)⟩
    have e' : (reversed T).toHomeomorph r = T.toHomeomorph z :=
      congrArg T.toHomeomorph
        ((TriangulationB.reindexHomeomorph T.faces (Fin.revPerm : Equiv.Perm _)).apply_symm_apply z)
    rwa [e'] at hr
  · exact h (TriangulationB.reindexHomeomorph T.faces (Fin.revPerm : Equiv.Perm _) z)
      ⟨⟨fun i => hz.1.1 _, (Equiv.sum_comp _ _).trans hz.1.2⟩, fun i hi =>
        hz.2 _ fun he => hi (by
          obtain ⟨j, hj, e'⟩ := Finset.mem_map.1 he
          exact (Equiv.injective _ e') ▸ hj)⟩

end Reversed

/-- **Exponents with the dual weights are weightings in the reversed order.** -/
theorem isWeighting_reversed_iff (n : t.toTriangulation.Simplex 3 → Fin 4 → Fin 4 → ℕ) :
    IsWeighting (reversed t.toTriangulation)
      (fun r => reversedExponent (n (reversedSimplex.symm r))) ↔ HasDualWeights t n := by
  unfold IsWeighting HasDualWeights
  rw [(reversedSimplex (T := t.toTriangulation) (d := 1)).forall_congr_left]
  refine forall_congr' fun e => ?_
  obtain ⟨r, rfl⟩ := (reversedSimplex (T := t.toTriangulation) (d := 1)).surjective e
  simp only [Equiv.symm_apply_apply]
  rw [← boundaryWeight_eq_dualWeight t r.2.1]
  refine iff_of_eq (congrArg₂ (· = ·)
    ((Equiv.sum_comp (reversedSimplex (T := t.toTriangulation) (d := 3)) _).symm.trans
      (Finset.sum_congr rfl fun s _ => ?_)) ?_)
  · exact edgeShare_reversed t.toTriangulation n r.1 s
  · exact boundaryWeight_reversed t.toTriangulation r.1

section Free

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} {D : SpecialOrbifoldDatum k θ}
  {Z : RTTheory k θ r}

/-- **When weightings do not change the map, the exponents do not either.** -/
theorem ignoresExponents_of_isWeightFree (h : IsWeightFree D Z) : IgnoresExponents D Z :=
  fun {S S'} W τ τ' t n n' hn hn' g hg =>
    h (S := halfDualSurface D S τ) (S' := halfDualSurface D S' τ') W.toBordismB
      (reversed t.toTriangulation) (reversedSign t.sign)
      (isFundamentalCycle_reversedSign t.isOfClass t.isFundamentalCycle) _ _
      ((isWeighting_reversed_iff t n).2 hn) ((isWeighting_reversed_iff t n').2 hn') W.weight g hg

end Free

end FieldTheoryResults.Orbifold

end
