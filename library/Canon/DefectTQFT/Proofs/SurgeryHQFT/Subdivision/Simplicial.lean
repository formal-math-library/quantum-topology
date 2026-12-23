/-
The triangulation of a glued system with numbered vertices.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Flags

/-!
# Numbered vertices give a triangulation

In a glued system with numbered vertices two points of tetrahedra are one point of the space
exactly when they have the same coordinates on the numbers, so the space is the realisation of
the complex of the sets of numbers, and the tetrahedra are its simplices of dimension three.

## Main results

* `DefectTQFT.TetraSystem.IsVertexNumbering.exists_triangulation`: the triangulation.
-/

open Function Set Topology

noncomputable section

namespace DefectTQFT.TetraSystem.IsVertexNumbering

variable {W : Type} [TopologicalSpace W] {B : Set W} {T : TetraSystem W B} {N : ℕ}
  {v : Fin T.card → Fin 4 → Fin N} (h : T.IsVertexNumbering v)

/-- A coordinate at a number of a vertex. -/
theorem map_apply (h : T.IsVertexNumbering v) (t : Fin T.card) (y : stdSimplex ℝ (Fin 4))
    (p : Fin 4) : stdSimplex.map (v t) y (v t p) = y p := by
  classical
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single p]
  · exact fun q hq hne => absurd ((h.strictMono t).injective (Finset.mem_filter.1 hq).2) hne
  · simp

/-- No coordinate elsewhere. -/
theorem map_apply_eq_zero (t : Fin T.card) (y : stdSimplex ℝ (Fin 4)) {i : Fin N}
    (hi : ∀ p, y p ≠ 0 → v t p ≠ i) : stdSimplex.map (v t) y i = 0 := by
  classical
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_zero fun q hq =>
    by_contra fun hne => hi q hne (Finset.mem_filter.1 hq).2

include h in
/-- **The points are told apart by their coordinates on the numbers.** -/
theorem cell_eq_iff (hT : T.IsGlued) (t t' : Fin T.card) (y y' : stdSimplex ℝ (Fin 4)) :
    T.cell t y = T.cell t' y' ↔ stdSimplex.map (v t) y = stdSimplex.map (v t') y' := by
  classical
  constructor
  · intro e
    have : ∀ x x', Relation.EqvGen T.Glue x x' →
        stdSimplex.map (v x.1) x.2 = stdSimplex.map (v x'.1) x'.2 := by
      intro x x' hxx
      induction hxx with
      | rel x x' hx =>
        obtain ⟨j, j', q, hm, hx₁, hx₂⟩ := hx
        rw [hx₁, hx₂, stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
        exact congrArg (fun f => stdSimplex.map f q) (funext fun i => h.agree _ _ hm i)
      | refl x => rfl
      | symm x x' _ ih => exact ih.symm
      | trans x x' x'' _ _ ih ih' => exact ih.trans ih'
    simpa only using this (t, y) (t', y') (hT (t, y) (t', y') e)
  · intro e
    have key : ∀ {t t'} {y y' : stdSimplex ℝ (Fin 4)},
        stdSimplex.map (v t) y = stdSimplex.map (v t') y' → ∀ p, y p ≠ 0 →
        v t p = v t' p ∧ y p = y' p := by
      intro t t' y y' e p hp
      have hz : stdSimplex.map (v t') y' (v t p) ≠ 0 := by rwa [← e, h.map_apply]
      obtain ⟨q, hq⟩ : ∃ q, v t' q = v t p := by
        by_contra hn
        push Not at hn
        exact hz (map_apply_eq_zero t' y' fun q _ => hn q)
      obtain rfl := h.position _ _ _ _ hq
      exact ⟨hq.symm, by rw [← h.map_apply t y q, ← h.map_apply t' y' q, e, hq]⟩
    obtain rfl : y = y' := stdSimplex.ext (funext fun p => by
      by_cases hp : y p = 0
      · by_contra hne
        have := (key e.symm p fun h0 => hne (hp.trans h0.symm)).2
        exact hne this.symm
      · exact (key e p hp).2)
    exact T.eq_of_eqvGen_cell (h.connected t t' y fun p hp => (key e p hp).1)

include h in
/-- A tetrahedron is known by its numbers. -/
theorem eq_of_numbers (hT : T.IsGlued) {t t' : Fin T.card} (e : v t = v t') : t = t' := by
  have hc : (Finset.univ.filter fun i => (centre : stdSimplex ℝ (Fin 4)) i = 0).card ≤ 1 := by
    rw [Finset.filter_false_of_mem fun i _ => ?_]
    · simp
    · show (1 : ℝ) / 4 ≠ 0
      norm_num
  rcases T.cell_injective t t' centre centre hc ((h.cell_eq_iff hT t t' _ _).2 (by rw [e])) with
    he | ⟨j, -, -, hj, -⟩
  · exact he.1
  · exact absurd hj (show (1 : ℝ) / 4 ≠ 0 by norm_num)

variable [T2Space W] [CompactSpace W]

include h in
/-- The space is a realisation, by the coordinates on the numbers. -/
theorem exists_homeomorph (hT : T.IsGlued) (K : AbstractSimplicialComplex (Fin N))
    (himg : ∀ t, Finset.univ.image (v t) ∈ K.faces)
    (hsub : ∀ s ∈ K.faces, ∃ t, s ⊆ Finset.univ.image (v t)) :
    ∃ Θ : W ≃ₜ K.stdRealization, ∀ t y, (Θ (T.cell t y) : Fin N → ℝ) = stdSimplex.map (v t) y := by
  classical
  let q : C((Σ _ : Fin T.card, stdSimplex ℝ (Fin 4)), W) :=
    ⟨fun z => T.cell z.1 z.2, continuous_sigma fun t => (T.cell t).continuous⟩
  have hq : IsQuotientMap q := IsQuotientMap.of_surjective_continuous (fun x => by
    obtain ⟨t, y, hy⟩ := T.cell_surjective x
    exact ⟨⟨t, y⟩, hy⟩) q.continuous
  let F : C((Σ _ : Fin T.card, stdSimplex ℝ (Fin 4)), K.stdRealization) :=
    ⟨fun z => ⟨(stdSimplex.map (v z.1) z.2 : Fin N → ℝ),
      K.map_mem_realization (v z.1) (himg z.1)
        (fun p => Finset.mem_image_of_mem _ (Finset.mem_univ p)) z.2⟩,
      continuous_sigma fun t =>
        ((continuous_subtype_val.comp (stdSimplex.continuous_map (v t))).subtype_mk _)⟩
  have hF : FactorsThrough F q := fun z z' e =>
    Subtype.ext (congrArg (fun x : stdSimplex ℝ (Fin N) => (x : Fin N → ℝ))
      ((h.cell_eq_iff hT _ _ _ _).1 e))
  obtain ⟨Ψ, hΨF⟩ : ∃ Ψ : C(W, K.stdRealization), Ψ.comp q = F :=
    ⟨hq.lift F hF, hq.lift_comp F hF⟩
  have hΨ : ∀ t y, (Ψ (T.cell t y) : Fin N → ℝ) = stdSimplex.map (v t) y := fun t y =>
    congrArg Subtype.val (DFunLike.congr_fun hΨF ⟨t, y⟩)
  have hbij : Bijective Ψ := by
    refine ⟨fun x x' e => ?_, fun z => ?_⟩
    · obtain ⟨t, y, rfl⟩ := T.cell_surjective x
      obtain ⟨t', y', rfl⟩ := T.cell_surjective x'
      have := congrArg Subtype.val e
      rw [hΨ, hΨ] at this
      exact (h.cell_eq_iff hT t t' y y').2 (stdSimplex.ext this)
    · obtain ⟨s, hs, hz⟩ := mem_iUnion₂.1 z.2
      obtain ⟨t, hst⟩ := hsub s hs
      let y : Fin 4 → ℝ := fun p => (z : Fin N → ℝ) (v t p)
      have hout : ∀ i ∉ Finset.univ.image (v t), (z : Fin N → ℝ) i = 0 := fun i hi =>
        hz.2 i fun his => hi (hst his)
      have hsum : ∑ p, y p = 1 := by
        rw [← hz.1.2, ← Finset.sum_image (g := v t) (f := (z : Fin N → ℝ))
          fun p _ p' _ e => (h.strictMono t).injective e]
        exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hout i hi
      refine ⟨T.cell t ⟨y, fun p => hz.1.1 _, hsum⟩, Subtype.ext (funext fun i => ?_)⟩
      rw [hΨ]
      by_cases hi : i ∈ Finset.univ.image (v t)
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hi
        rw [h.map_apply]
        rfl
      · rw [map_apply_eq_zero t _ fun p _ e => hi
          (Finset.mem_image.2 ⟨p, Finset.mem_univ p, e⟩), hout i hi]
  exact ⟨Ψ.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Ψ hbij), hΨ⟩

include h in
/-- **The triangulation of a glued system with numbered vertices.** -/
theorem exists_triangulation (hT : T.IsGlued) :
    ∃ (S : TriangulationB W) (σ : Fin T.card ≃ S.Simplex 3),
      (∀ t, (σ t).toSingular = T.cell t) ∧ ∀ s ∈ S.faces, ∃ t, s ⊆ (σ t).1 := by
  classical
  let K : AbstractSimplicialComplex (Fin N) :=
    { faces := {s | s.Nonempty ∧ ∃ t, s ⊆ Finset.univ.image (v t)}
      isRelLowerSet_faces := fun s hs =>
        ⟨hs.1, fun r hr hne => ⟨hne, hs.2.imp fun t ht => Finset.Subset.trans hr ht⟩⟩
      singleton_mem := fun i => by
        obtain ⟨t, p, rfl⟩ := h.surjective i
        exact ⟨Finset.singleton_nonempty _, t, by simp⟩ }
  have himg : ∀ t, Finset.univ.image (v t) ∈ K.faces := fun t =>
    ⟨Finset.univ_nonempty.image _, t, subset_rfl⟩
  obtain ⟨Θ, hΘ⟩ := h.exists_homeomorph hT K himg fun s hs => hs.2
  let S : TriangulationB W := TriangulationB.ofHomeomorph K Θ.symm
  let φ : Fin T.card → S.Simplex 3 := fun t => ⟨Finset.univ.image (v t), himg t,
    (Finset.card_image_of_injective _ (h.strictMono t).injective).trans (Finset.card_fin 4)⟩
  have hvert : ∀ t p, (φ t).vertex p = v t p := fun t p =>
    (congrFun (Finset.orderEmbOfFin_unique (φ t).2.2 (f := v t)
      (fun p => Finset.mem_image_of_mem _ (Finset.mem_univ p)) (h.strictMono t)) p).symm
  have hφ : Bijective φ := by
    refine ⟨fun t t' e => h.eq_of_numbers hT (funext fun p => ?_), fun s => ?_⟩
    · rw [← hvert, ← hvert, e]
    · obtain ⟨-, t, ht⟩ := s.2.1
      exact ⟨t, Subtype.ext (Finset.eq_of_subset_of_card_le ht
        (le_of_eq ((φ t).2.2.trans s.2.2.symm))).symm⟩
  refine ⟨S, Equiv.ofBijective φ hφ, fun t => ContinuousMap.ext fun y => ?_,
    fun s hs => hs.2⟩
  show Θ.symm ⟨stdSimplex.map (φ t).vertex y, _⟩ = T.cell t y
  rw [Homeomorph.symm_apply_eq]
  refine Subtype.ext ((congrArg (fun f => (stdSimplex.map f y : Fin N → ℝ))
    (funext (hvert t))).trans (hΘ t y).symm)

end DefectTQFT.TetraSystem.IsVertexNumbering

end
