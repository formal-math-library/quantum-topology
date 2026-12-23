/-
Compact three-manifolds as polyhedra with a given boundary.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Polyhedra
import Canon.Lemmas.FurtherTheory.SmoothTriangulation.Complex
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Proofs.Extension

/-!
# Polyhedral three-manifolds with a given boundary

A compact topological three-manifold whose boundary is a polyhedron `Y` of a space `F` embeds as a
polyhedron in a product of `F` with a further space, the boundary being the product of `0` with
`Y`, the part at `0`.

Route: a triangulation of `Y` extends over the manifold (Moise), and its vertices off the boundary
go to independent directions of the further space.

## Main results

* `FurtherTheorems.ShadowExistence.exists_polyhedral_extension`
-/

open Set Filter Topology AbstractSimplicialComplex Geometry.SimplicialComplex Canon.GluingSpines

namespace FurtherTheorems.ShadowExistence

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n m : ℕ}

open Classical in
/-- The map that sends the vertex `e v` to `p v` in `F` and the others to independent
directions. -/
noncomputable def positionMap (e : Fin n ↪ Fin m) (p : Fin n → F) :
    (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) × F :=
  (LinearMap.pi fun i => if i ∈ range e then 0 else LinearMap.proj i).prod
    (Fintype.linearCombination ℝ p ∘ₗ LinearMap.funLeft ℝ ℝ e)

/-- The component in `F` only depends on the coordinates at the vertices `e v`. -/
theorem positionMap_snd (e : Fin n ↪ Fin m) (p : Fin n → F) (y : Fin m → ℝ) :
    (positionMap e p y).2 = Fintype.linearCombination ℝ p fun v => y (e v) := rfl

/-- The coordinates at the other vertices are kept. -/
theorem positionMap_fst_of_notMem (e : Fin n ↪ Fin m) (p : Fin n → F) (y : Fin m → ℝ) {i : Fin m}
    (hi : i ∉ range e) : (positionMap e p y).1 i = y i :=
  congrArg (fun l : (Fin m → ℝ) →ₗ[ℝ] ℝ => l y) (if_neg hi)

/-- The coordinates at the vertices `e v` are dropped. -/
theorem positionMap_fst_of_mem (e : Fin n ↪ Fin m) (p : Fin n → F) (y : Fin m → ℝ) (v : Fin n) :
    (positionMap e p y).1 (e v) = 0 :=
  congrArg (fun l : (Fin m → ℝ) →ₗ[ℝ] ℝ => l y) (if_pos (mem_range_self v))

/-- The coordinates of a point of the realisation at the vertices `e v`, divided by their sum, are
a point of the realisation of the full subcomplex on these vertices. -/
theorem inv_smul_mem_stdRealization {K : AbstractSimplicialComplex (Fin n)}
    {L : AbstractSimplicialComplex (Fin m)} {e : Fin n ↪ Fin m}
    (he : ∀ t, t.map e ∈ L.faces ↔ t ∈ K.faces) {y : Fin m → ℝ} (hy : y ∈ L.stdRealization)
    (h0 : ∑ v, y (e v) ≠ 0) : (fun v => (∑ v, y (e v))⁻¹ * y (e v)) ∈ K.stdRealization := by
  classical
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy
  have hnn : ∀ i, 0 ≤ y i := hys.1.1
  have hpos : 0 < ∑ v, y (e v) := (Finset.sum_nonneg fun v _ => hnn _).lt_of_ne' h0
  let t : Finset (Fin n) := Finset.univ.filter fun v => e v ∈ s
  have hts : t.map e ⊆ s := fun i hi => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hi
    exact (Finset.mem_filter.1 hv).2
  have ht : t.Nonempty := by
    obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, not_not.1 fun h => hv (hys.2 _ h)⟩⟩
  refine mem_iUnion₂.2 ⟨t, (he t).1 ((L.isRelLowerSet_faces hs).2 hts (ht.map (f := e))),
    ⟨fun v => mul_nonneg (inv_nonneg.2 hpos.le) (hnn _), ?_⟩, fun v hv => ?_⟩
  · rw [← Finset.mul_sum, inv_mul_cancel₀ h0]
  · exact mul_eq_zero_of_right _ (hys.2 (e v) fun h => hv (Finset.mem_filter.2
      ⟨Finset.mem_univ v, h⟩))

/-- **Polyhedral extension.**  A compact topological three-manifold whose boundary is a polyhedron
`Y` of `F` is a polyhedron of `ℝᴺ × F`, with boundary `0 × Y`, its part at `0`. -/
theorem exists_polyhedral_extension {X : Type} [TopologicalSpace X] [CompactSpace X]
    (hX : TopManifold.IsTopologicalManifold 3 X) {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {Y : Set F} (hY : IsCompactPolyhedron Y) {j : Y → X}
    (hj : IsEmbedding j)
    (hjb : range j = TopManifold.boundary 3 X) :
    ∃ (N : ℕ) (g : X → (Fin N → ℝ) × F), Continuous g ∧ Function.Injective g ∧
      IsCompactPolyhedron (range g) ∧ (∀ y : Y, g (j y) = (0, (y : F))) ∧
        ∀ x, (g x).1 = 0 → x ∈ range j := by
  classical
  obtain ⟨K, hK, hKY⟩ := hY
  obtain ⟨TY, p, hp, hTY⟩ := FurtherTheory.SmoothTriangulation.exists_triangulation_of_space K hK
    (Homeomorph.setCongr hKY)
  obtain ⟨-, -, T, e, -, -, he, hext⟩ :=
    ShortProofs.TuraevViroExtended.exists_triangulation_extending hX TY hj hjb
  have hval : ∀ z : TY.complex.stdRealization,
      (TY.toHomeomorph z : F) = Fintype.linearCombination ℝ p (z : Fin TY.numVertices → ℝ) := by
    intro z
    obtain ⟨hz, h⟩ := hTY z
    rw [h]
    rfl
  let L := positionMap e p
  have hinj : InjOn L T.complex.stdRealization := by
    intro y hy y' hy' h
    have hout : ∀ i ∉ range e, y i = y' i := fun i hi => by
      rw [← positionMap_fst_of_notMem e p y hi, ← positionMap_fst_of_notMem e p y' hi]
      exact congrFun (congrArg Prod.fst h) i
    have hsplit : ∀ z ∈ T.complex.stdRealization,
        ∑ v, z (e v) = 1 - ∑ i ∈ Finset.univ.filter (· ∉ range e), z i := by
      intro z hz
      obtain ⟨s, -, hzs⟩ := mem_iUnion₂.1 hz
      rw [← hzs.1.2, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ range e),
        add_sub_cancel_right]
      refine (Finset.sum_map Finset.univ e z).symm.trans (Finset.sum_congr ?_ fun _ _ => rfl)
      ext i
      simp
    have hsum : ∑ v, y (e v) = ∑ v, y' (e v) := by
      rw [hsplit y hy, hsplit y' hy']
      exact congrArg _ (Finset.sum_congr rfl fun i hi => hout i (Finset.mem_filter.1 hi).2)
    have hin : ∀ v, y (e v) = y' (e v) := by
      by_cases h0 : ∑ v, y (e v) = 0
      · have hz : ∀ z ∈ T.complex.stdRealization, ∑ v, z (e v) = 0 → ∀ v, z (e v) = 0 := by
          intro z hz h v
          obtain ⟨s, -, hzs⟩ := mem_iUnion₂.1 hz
          exact (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hzs.1.1 (e v)).1 h v
            (Finset.mem_univ v)
        exact fun v => (hz y hy h0 v).trans (hz y' hy' (hsum ▸ h0) v).symm
      · have h1 := inv_smul_mem_stdRealization (K := TY.complex) he hy h0
        have h2 := inv_smul_mem_stdRealization (K := TY.complex) he hy' (hsum ▸ h0)
        have hlin : ∀ z : Fin T.numVertices → ℝ, ∀ c : ℝ,
            Fintype.linearCombination ℝ p (fun v => c * z (e v)) = c • (L z).2 := fun z c => by
          rw [positionMap_snd, ← map_smul]
          rfl
        have h3 : TY.toHomeomorph ⟨_, h1⟩ = TY.toHomeomorph ⟨_, h2⟩ := Subtype.ext (by
          rw [hval, hval, hlin, hlin, hsum, h])
        intro v
        have h4 := congrFun (congrArg Subtype.val (TY.toHomeomorph.injective h3)) v
        simp only [← hsum] at h4
        exact mul_left_cancel₀ (inv_ne_zero h0) h4
    funext i
    by_cases hi : i ∈ range e
    · obtain ⟨v, rfl⟩ := hi
      exact hin v
    · exact hout i hi
  refine ⟨T.numVertices, fun x => L (T.toHomeomorph.symm x : Fin T.numVertices → ℝ), ?_, ?_, ?_, ?_,
    ?_⟩
  · exact (LinearMap.continuous_on_pi L).comp
      (continuous_subtype_val.comp T.toHomeomorph.symm.continuous)
  · exact fun x x' h => T.toHomeomorph.symm.injective (Subtype.ext (hinj (Subtype.coe_prop _)
      (Subtype.coe_prop _) h))
  · have : range (fun x => L (T.toHomeomorph.symm x : Fin T.numVertices → ℝ)) =
        ⋃ s : T.faces, convexHull ℝ
          ((fun i => L (Pi.single i 1)) '' (s.1 : Set (Fin T.numVertices))) := by
      have h1 : range (fun x => L (T.toHomeomorph.symm x : Fin T.numVertices → ℝ)) =
          L '' T.complex.stdRealization := by
        ext q
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨_, Subtype.coe_prop _, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          exact ⟨T.toHomeomorph ⟨y, hy⟩, by simp⟩
      have h2 : (L : (Fin T.numVertices → ℝ) → _) =
          Fintype.linearCombination ℝ fun i => L (Pi.single i 1) :=
        funext fun y => by
          rw [LinearMap.pi_apply_eq_sum_univ L y, Fintype.linearCombination_apply]
          refine Finset.sum_congr rfl fun i _ => congrArg _ (congrArg L (funext fun k => ?_))
          rw [Pi.single_apply]
          exact if_congr eq_comm rfl rfl
      rw [h1, stdRealization, image_iUnion₂, ← iUnion_subtype (fun s => s ∈ T.faces)
        fun s : T.faces => L '' closedFace (s : Finset _)]
      refine iUnion_congr fun s => ?_
      rw [← TriangulationB.linearCombination_image_closedFace, ← h2]
    rw [this]
    have : Finite T.faces := Subtype.finite
    exact isCompactPolyhedron_iUnion fun s =>
      isCompactPolyhedron_convexHull (s.1.finite_toSet.image _)
  · intro y
    let z := TY.toHomeomorph.symm y
    obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.1 z.2
    let y' : Fin T.numVertices → ℝ := Function.extend e (z : Fin TY.numVertices → ℝ) 0
    have hy'e : ∀ v, y' (e v) = z.1 v := fun v => e.injective.extend_apply _ _ v
    have hy'0 : ∀ i ∉ range e, y' i = 0 := fun i hi => Function.extend_apply' _ _ i hi
    have hy' : y' ∈ T.complex.stdRealization := by
      refine mem_iUnion₂.2 ⟨t.map e, (he t).2 ht, ⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩
      · by_cases hi : i ∈ range e
        · obtain ⟨v, rfl⟩ := hi
          exact (hy'e v).symm ▸ hzt.1.1 v
        · exact (hy'0 i hi).ge
      · rw [← hzt.1.2, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) fun i _ hi =>
          hy'0 i fun ⟨v, hv⟩ => hi (hv ▸ Finset.mem_map_of_mem e (Finset.mem_univ v)),
          Finset.sum_map]
        exact Finset.sum_congr rfl fun v _ => hy'e v
      · by_cases hie : i ∈ range e
        · obtain ⟨v, rfl⟩ := hie
          exact (hy'e v).trans (hzt.2 v fun h => hi (Finset.mem_map_of_mem e h))
        · exact hy'0 i hie
    have h1 : T.toHomeomorph ⟨y', hy'⟩ = j y :=
      (hext z ⟨y', hy'⟩ hy'e).trans (congrArg j (TY.toHomeomorph.apply_symm_apply y))
    have h2 : (T.toHomeomorph.symm (j y) : Fin T.numVertices → ℝ) = y' := by
      rw [← h1, Homeomorph.symm_apply_apply]
    refine (congrArg L h2).trans (Prod.ext (funext fun i => ?_) ?_)
    · by_cases hi : i ∈ range e
      · obtain ⟨v, rfl⟩ := hi
        exact positionMap_fst_of_mem e p y' v
      · exact (positionMap_fst_of_notMem e p y' hi).trans (hy'0 i hi)
    · rw [positionMap_snd, funext hy'e, ← hval, TY.toHomeomorph.apply_symm_apply]
  · intro x hx
    let y := T.toHomeomorph.symm x
    obtain ⟨s, -, hys⟩ := mem_iUnion₂.1 y.2
    have hy0 : ∀ i ∉ range e, y.1 i = 0 := fun i hi =>
      (positionMap_fst_of_notMem e p y hi).symm.trans (congrFun hx i)
    have h1 : ∑ v, y.1 (e v) = 1 := by
      rw [← hys.1.2, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) fun i _ hi =>
        hy0 i fun ⟨v, hv⟩ => hi (hv ▸ Finset.mem_map_of_mem e (Finset.mem_univ v)),
        Finset.sum_map]
    have hz := inv_smul_mem_stdRealization (K := TY.complex) (L := T.complex) he y.2
      (h1 ▸ one_ne_zero)
    refine ⟨_, (hext ⟨_, hz⟩ y fun v => ?_).symm.trans (T.toHomeomorph.apply_symm_apply x)⟩
    simp [h1]

end FurtherTheorems.ShadowExistence
