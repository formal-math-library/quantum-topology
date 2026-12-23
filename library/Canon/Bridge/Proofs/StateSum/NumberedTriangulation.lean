import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Oriented

/-!
# Oriented triangulations ordered by the numbering of their vertices

The two existence proofs of the other part of the library's `TriangulatedManifold` files order the simplices
by the numbers of their vertices, and their statements do not say so. Here they are carried out
again with that clause in the statements; the arguments are theirs.

## Main results

* `Canon.Triangulation.exists_orientedSingularManifold_numbered`
* `Canon.exists_isOrientedTriangulation_numbered`
-/

noncomputable section

open Set Filter Module Geometry
open scoped Manifold ContDiff Topology

namespace Canon

namespace Triangulation

variable {M : Type*} [TopologicalSpace M] (T : Triangulation M)

/-- A triangulation of an orientable three-manifold without boundary carries an oriented singular
manifold ordered by the numbering of the vertices. -/
theorem exists_orientedSingularManifold_numbered (hor : IsOrientableManifold 3 M)
    (hb : manifoldBoundary 3 M = ∅) :
    ∃ S : OrientedSingularManifold (Fin T.numVertices),
      S.toAbstractSimplicialComplex = T.complex ∧
        ∀ v w, S.rel v w ↔ v < w ∧ {v, w} ∈ S.faces := by
  classical
  have hM := hor.1
  have hX := T.isPLManifoldSet_geometricComplex hM
  obtain ⟨ε, hε⟩ := T.exists_isOrientation_of_injective hor continuous_id Function.injective_id
  let K : OrderedSimplicialComplex (Fin T.numVertices) :=
    { toAbstractSimplicialComplex := T.complex
      rel := fun v w ↦ v < w ∧ {v, w} ∈ T.complex.faces
      mem_of_rel := fun h ↦ h.2
      rel_irrefl := fun v h ↦ lt_irrefl v h.1
      rel_trans := fun hs u hu v _ w hw huv hvw ↦ ⟨huv.1.trans hvw.1,
        (T.complex.isRelLowerSet_faces hs).2
          (Finset.insert_subset hu (Finset.singleton_subset_iff.2 hw)) (Finset.insert_nonempty _ _)⟩
      rel_or_rel := fun hs v hv w hw hne ↦ hne.lt_or_gt.imp
        (fun h ↦ ⟨h, (T.complex.isRelLowerSet_faces hs).2
          (Finset.insert_subset hv (Finset.singleton_subset_iff.2 hw))
          (Finset.insert_nonempty _ _)⟩)
        fun h ↦ ⟨h, (T.complex.isRelLowerSet_faces hs).2
          (Finset.insert_subset hw (Finset.singleton_subset_iff.2 hv))
          (Finset.insert_nonempty _ _)⟩ }
  have hmono : ∀ t : K.Simplex 3, StrictMono t.1 := fun t _ _ h ↦ (t.2.1 _ _ h).1
  have hcount : ∀ i : Fin 4,
      ∑ k : Fin 3, (if i.succAbove k < i then (1 : ZMod 2) else 0) = ((i : ℕ) : ZMod 2) := by
    decide
  have hface : ∀ (t : K.Simplex 3) (i : Fin 4),
      TetraComplex.faceSign t.vertices (t.face i).vertices = ((i : ℕ) : ZMod 2) := by
    intro t i
    have hd : t.vertices \ (t.face i).vertices = {t.1 i} := by
      rw [OrderedSimplicialComplex.Simplex.vertices_face,
        Finset.sdiff_erase (show t.1 i ∈ t.vertices from
          Finset.mem_image_of_mem _ (Finset.mem_univ i)), Finset.sdiff_self]
      rfl
    rw [TetraComplex.faceSign, hd, Finset.sum_singleton, ← hcount i]
    refine (Finset.sum_image fun a _ b _ h ↦ (t.face i).injective h).trans ?_
    exact Finset.sum_congr rfl fun k _ ↦ if_congr (hmono t).lt_iff_lt rfl rfl
  let u : ZMod 2 → ℤˣ := fun a ↦ if a = 0 then 1 else -1
  have hu : ∀ (a b : ZMod 2) (i j : Fin 4),
      a + ((i : ℕ) : ZMod 2) + (b + ((j : ℕ) : ZMod 2)) = 1 →
        u b * (-1) ^ (j : ℕ) = -(u a * (-1) ^ (i : ℕ)) := by
    decide
  refine ⟨{ toOrderedSimplicialComplex := K, isSingularManifold := T.isSingularManifold hM hb,
            sign := fun t ↦ u (ε t.vertices), sign_coherent := fun t t' i j hne he ↦ ?_ },
    rfl, fun _ _ ↦ Iff.rfl⟩
  refine hu _ _ i j ?_
  rw [← hface t i, ← hface t' j, ← he]
  have hmem : ∀ (r : K.Simplex 3) (l : Fin 4), r.face l = t.face i →
      r.vertices ∈ T.tetraComplex.tetsAt (t.face i).vertices := fun r l h ↦ by
    refine Finset.mem_filter.2 ⟨T.mem_tets.2 ⟨r.2.2, r.card_vertices⟩, ?_⟩
    rw [← h, OrderedSimplicialComplex.Simplex.vertices_face]
    exact Finset.erase_subset _ _
  refine hε _ ((mem_triangles_iff hX).2 ⟨(t.face i).2.2, (t.face i).card_vertices⟩)
    _ (hmem t i rfl) _ (hmem t' j he.symm) fun h ↦ hne ?_
  exact OrderedSimplicialComplex.Simplex.eq_of_vertices_eq h

end Triangulation

/-- A closed oriented smooth three-manifold has an oriented triangulation ordered by the numbering
of its vertices. -/
theorem exists_isOrientedTriangulation_numbered (M : Type) [TopologicalSpace M] [T2Space M]
    [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : ManifoldOrientation (𝓡 3) M) :
    ∃ (n : ℕ) (S : OrientedSingularManifold (Fin n))
      (h : geometricRealization S.toAbstractSimplicialComplex ≃ₜ M),
      S.IsOrientedTriangulation h o ∧ ∀ v w, S.rel v w ↔ v < w ∧ {v, w} ∈ S.faces := by
  classical
  rcases isEmpty_or_nonempty M with hE | hne
  · let K : OrderedSimplicialComplex (Fin 0) :=
      { toAbstractSimplicialComplex := ⊥
        rel := fun _ _ ↦ False
        mem_of_rel := fun h ↦ h.elim
        rel_irrefl := fun _ h ↦ h
        rel_trans := fun _ u ↦ u.elim0
        rel_or_rel := fun _ u ↦ u.elim0 }
    let S : OrientedSingularManifold (Fin 0) :=
      { K with
        isSingularManifold :=
          { card_le := fun s _ ↦ le_trans (Finset.card_le_univ s) (by simp)
            edge_link_connected := fun s _ h ↦ by simp [Finset.eq_empty_of_isEmpty s] at h
            edge_link_degree := fun s _ h ↦ by simp [Finset.eq_empty_of_isEmpty s] at h
            triangle_link := fun s _ h ↦ by simp [Finset.eq_empty_of_isEmpty s] at h }
        sign := fun _ ↦ 1
        sign_coherent := fun a ↦ (a.1 0).elim0 }
    have : IsEmpty (geometricRealization S.toAbstractSimplicialComplex) :=
      ⟨fun x ↦ by obtain ⟨s, -, hx⟩ := mem_iUnion₂.1 x.2; simpa using hx.1.2⟩
    refine ⟨0, S, Homeomorph.empty, ⟨?_, fun x ↦ isEmptyElim x⟩, fun v ↦ v.elim0⟩
    have : IsEmpty (S.Simplex 3) := ⟨fun t ↦ (t.1 0).elim0⟩
    simp
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨m, K, g, T, ι, hh, hT, hTg⟩ := exists_smooth_triangulation (M := M)
  obtain ⟨S, hS, hrel⟩ := T.exists_orientedSingularManifold_numbered
    (isOrientableManifold_of_manifoldOrientation o)
    (manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace)
  let h : geometricRealization S.toAbstractSimplicialComplex ≃ₜ M :=
    (Homeomorph.setCongr (by rw [hS])).trans T.homeo
  have hM := isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ (n := 3) (M := M)
    manifoldInterior_eq_univ_of_chartedSpace
  let τ : S.Simplex 3 → SingularSimplex M 3 := fun r ↦
    ContinuousMap.comp ⟨h, h.continuous⟩ r.toRealization
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : stdSimplex ℝ (Fin 4), ∀ k, 0 < s₀ k :=
    ⟨⟨fun _ ↦ 1 / 4, fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_four]⟩,
      fun _ ↦ show (0 : ℝ) < 1 / 4 by norm_num⟩
  have hclass : ∀ t, HasLocalOrientationClass o (τ t s₀) (τ t).toChain ∨
      HasLocalOrientationClass (-o) (τ t s₀) (τ t).toChain := fun t ↦
    hh.hasLocalOrientationClass_or o (u := fun k ↦ ι (t.1 k))
      (ι.injective.comp t.injective) ((hT _).1 (hS ▸ t.2.2 : t.vertices ∈ T.complex.faces))
      (by simp [OrderedSimplicialComplex.Simplex.vertices, Set.range_comp'])
      (fun s ↦ by
        rw [← t.sum_toRealization_smul s fun i ↦ ι i]
        exact hTg _)
      hs₀
  have hcyc : ∀ R : OrientedSingularManifold (Fin T.numVertices),
      ∀ k : geometricRealization R.toAbstractSimplicialComplex ≃ₜ M,
        singularBoundary M 2 (∑ r : R.Simplex 3, (R.sign r : ℤ) • SingularSimplex.toChain
          (ContinuousMap.comp ⟨k, k.continuous⟩ r.toRealization)) = 0 := fun R k ↦
    R.singularBoundary_signedSum _ (fun r ↦ ContinuousMap.comp ⟨k, k.continuous⟩ r.toRealization)
      fun r i ↦ ContinuousMap.ext fun s ↦ congrArg k (Subtype.ext
        (congrArg (fun p : stdSimplex ℝ _ ↦ ⇑p)
          (stdSimplex.map_comp_apply (S := ℝ) i.succAbove r.1 s)))
  have halone : ∀ t r, r ≠ t → τ t s₀ ∉ range (τ r) := fun t r hr ⟨s', he⟩ ↦
    OrderedSimplicialComplex.Simplex.toRealization_ne hr hs₀ s' (h.injective he)
  obtain ⟨z, hz⟩ := exists_isFundamentalCycle (m := 2) o
  have hdiff : ∀ (R : OrientedSingularManifold (Fin T.numVertices))
      (k : geometricRealization R.toAbstractSimplicialComplex ≃ₜ M),
      IsSingularCycle ((∑ r : R.Simplex 3, (R.sign r : ℤ) • SingularSimplex.toChain
        (ContinuousMap.comp ⟨k, k.continuous⟩ r.toRealization)) - z) := fun R k ↦ by
    refine isSingularCycle_succ.2 ?_
    rw [map_sub, hcyc R k, isSingularCycle_succ.1 hz.isSingularCycle, sub_zero]
  -- where the coherent signs give the class of the orientation, they are kept
  let U : Set M := {x | IsNullAway {x} ((∑ r, (S.sign r : ℤ) • (τ r).toChain) - z)}
  have hU : IsClopen U := isClopen_setOf_isNullAway (hdiff S h)
  have hside : ∀ {W : Set M}, IsClopen W → ∀ (t : S.Simplex 3) {x}, x.1 ∈ closedSimplex t.vertices →
      (h x ∈ W ↔ τ t s₀ ∈ W) := fun {W} hW t {x} hx ↦
    OrderedSimplicialComplex.mem_iff_of_mem_closedSimplex (⟨h, h.continuous⟩ : C(_, M)) hW t.2.2
      hx ⟨(stdSimplex.map t.1 s₀).2,
        fun _ hv ↦ t.toRealization_apply_eq_zero s₀ hv⟩
  let R : OrientedSingularManifold (Fin T.numVertices) :=
    { S with
      sign := fun r ↦ if τ r s₀ ∈ U then S.sign r else -S.sign r
      sign_coherent := fun a b i j hne he ↦ by
        have hv : ∀ (t : S.Simplex 3) (l : Fin 4), (t.face l).1 0 ∈ t.vertices := fun t l ↦
          Finset.mem_image_of_mem t.1 (Finset.mem_univ (l.succAbove 0))
        have hb : (a.face i).1 0 ∈ b.vertices := by rw [he]; exact hv b j
        have hab : τ a s₀ ∈ U ↔ τ b s₀ ∈ U :=
          (hside hU a (x := S.vertexPoint _) (S.vertexPoint_mem_closedSimplex (hv a i))).symm.trans
            (hside hU b (S.vertexPoint_mem_closedSimplex hb))
        by_cases ha : τ a s₀ ∈ U
        · rw [if_pos ha, if_pos (hab.1 ha)]
          exact S.sign_coherent a b i j hne he
        · rw [if_neg ha, if_neg (mt hab.2 ha), neg_mul, neg_mul,
            S.sign_coherent a b i j hne he] }
  refine ⟨_, R, h, ⟨?_, fun x _ ↦ ?_⟩, hrel⟩
  · rw [show (singularChainComplex M).d 3 (3 - 1) _ = 0 from isSingularCycle_succ.2 (hcyc R h)]
    exact zero_mem _
  let W : Set M := {x | IsNullAway {x} ((∑ r, (R.sign r : ℤ) • (τ r).toChain) - z)}
  have hW : IsClopen W := isClopen_setOf_isNullAway (hdiff R h)
  have hbary : ∀ t, τ t s₀ ∈ W := fun t ↦ by
    have hzt := hz.hasLocalOrientationClass (τ t s₀)
    have hone : ∀ f : S.Simplex 3 → ℤ, IsNullAway {τ t s₀}
        (∑ r, f r • (τ r).toChain - f t • (τ t).toChain) := fun f ↦
      isNullAway_sum_sub_single (halone t)
    suffices hc : HasLocalOrientationClass o (τ t s₀) ((R.sign t : ℤ) • (τ t).toChain) from
      (hc.congr (hone fun r ↦ (R.sign r : ℤ))).isNullAway_sub
        BoundarylessManifold.isInteriorPoint hzt
    show HasLocalOrientationClass o (τ t s₀)
      (((if τ t s₀ ∈ U then S.sign t else -S.sign t : ℤˣ) : ℤ) • (τ t).toChain)
    by_cases ht : τ t s₀ ∈ U
    · rw [if_pos ht]
      exact (hzt.congr ht).congr (by simpa using (hone fun r ↦ (S.sign r : ℤ)).neg)
    · have hnot : ¬ HasLocalOrientationClass o (τ t s₀) ((S.sign t : ℤ) • (τ t).toChain) :=
        fun hc ↦ ht ((hc.congr (hone fun r ↦ (S.sign r : ℤ))).isNullAway_sub
          BoundarylessManifold.isInteriorPoint hzt)
      rw [if_neg ht]
      rcases Int.units_eq_one_or (S.sign t) with e | e <;> rcases hclass t with hc | hc
      · exact absurd (by simpa [e] using hc) hnot
      · simpa [e, neg_neg] using hc.neg
      · simpa [e] using hc
      · exact absurd (by simpa [e, neg_neg] using hc.neg) hnot
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 (h.symm x).2
  obtain ⟨q, hq, hsq⟩ := Triangulation.exists_tet_superset
    (T.isPLManifoldSet_geometricComplex hM) (hS ▸ hs : s ∈ T.complex.faces)
  obtain ⟨t, rfl⟩ := OrderedSimplicialComplex.exists_simplex (K := S.toOrderedSimplicialComplex)
    (n := 3) (hS.symm ▸ (T.mem_tets.1 hq).1) (T.mem_tets.1 hq).2
  have hxW : x ∈ W := by
    have := (hside hW t (x := h.symm x) (closedSimplex_mono hsq hxs)).2 (hbary t)
    rwa [h.apply_symm_apply] at this
  obtain ⟨σ, e, hσ, b, hb⟩ := (hz.hasLocalOrientationClass x).congr hxW
  exact ⟨σ, e, b, hσ, hb⟩

end Canon
