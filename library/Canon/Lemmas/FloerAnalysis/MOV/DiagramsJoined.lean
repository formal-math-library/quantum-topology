/-
Two diagrams with one basepoint on diffeomorphic surfaces with joined systems are joined by
admissible moves.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Diagrams

/-!
# Joined diagrams on diffeomorphic surfaces

The circles of a diagram with one basepoint form systems off the basepoint and off any points
that miss them.  A diffeomorphism of two such surfaces that carries the marked points to the
marked points, and each family to one joined with that of the other diagram, joins the diagrams.

## Main results

* `FloerAnalysis.MOV.isSystem_lower`, `FloerAnalysis.MOV.isSystem_upper`.
* `FloerAnalysis.MOV.areJoined_of_diffeomorph`.
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

open HeegaardFloer.CurveFamily

/-- With one basepoint the complement of a family is preconnected when each of its components
holds a basepoint. -/
theorem isPreconnected_of_component {X : Type*} [TopologicalSpace X] {k : ℕ} (hk : k = 1)
    {C : Set X} {w : Fin k → X} (h : ∀ p ∈ C, ∃! m, w m ∈ connectedComponentIn C p) :
    IsPreconnected C := by
  subst hk
  refine isPreconnected_of_forall (w 0) fun p hp => ?_
  obtain ⟨m, hm, -⟩ := h p hp
  rw [Fin.eq_zero m] at hm
  exact ⟨connectedComponentIn C p, connectedComponentIn_subset C p, hm,
    mem_connectedComponentIn hp, isPreconnected_connectedComponentIn⟩

variable {D D' : PointedDiagram} {z : Set D.Surface} {z' : Set D'.Surface}

/-- The lower circles form a system off the basepoint and points missing them. -/
theorem isSystem_lower (hk : D.k = 1) (hz : ∀ i, Disjoint (range (D.lower i)) z) :
    IsSystem (range D.w ∪ z) D.lower :=
  ⟨D.lower_isSmoothEmbedding, D.lower_disjoint, fun i => disjoint_union_right.2
    ⟨disjoint_right.2 (by
      rintro _ ⟨m, rfl⟩ hm
      exact D.w_notMem m (Or.inl (mem_iUnion.2 ⟨i, hm⟩))), hz i⟩,
    isPreconnected_of_component hk D.lower_component⟩

/-- The upper circles form a system off the basepoint and points missing them. -/
theorem isSystem_upper (hk : D.k = 1) (hz : ∀ i, Disjoint (range (D.upper i)) z) :
    IsSystem (range D.w ∪ z) D.upper :=
  ⟨D.upper_isSmoothEmbedding, D.upper_disjoint, fun i => disjoint_union_right.2
    ⟨disjoint_right.2 (by
      rintro _ ⟨m, rfl⟩ hm
      exact D.w_notMem m (Or.inr (mem_iUnion.2 ⟨i, hm⟩))), hz i⟩,
    isPreconnected_of_component hk D.upper_component⟩

/-- A renumbered system is a system. -/
theorem IsSystem.reindex {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {avoid : Set X}
    {n m : ℕ} {γ : Fin m → Circle → X} (h : IsSystem avoid γ) (σ : Fin n ≃ Fin m) :
    IsSystem avoid fun i => γ (σ i) :=
  ⟨fun i => h.isSmoothEmbedding _, fun _ _ hij => h.disjoint (σ.injective.ne hij),
    fun i => h.disjoint_avoid _, by
      rw [σ.surjective.iUnion_comp fun j => range (γ j)]
      exact h.isPreconnected_compl⟩

/-- The identity of a surface preserves orientation. -/
theorem isOrientationPreservingOn_refl (D : PointedDiagram) :
    IsOrientationPreservingOn (Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞) univ := by
  intro x _
  have h : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⇑(Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞)) x =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) x) := by
    rw [Diffeomorph.coe_refl]
    exact mfderiv_id
  rw [h]
  change 0 < LinearMap.det (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
  rw [LinearMap.det_id]
  exact one_pos

/-- Two admissible diagrams with one basepoint are joined when an orientation preserving
diffeomorphism of their surfaces carries the marked points of the first to those of the second
and each of the two systems to a system joined with that of the second, given that every system
on the second surface can be isotoped to cross two given ones and to be admissible with them. -/
theorem areJoined_of_diffeomorph (hk : D.k = 1) (hk' : D'.k = 1) (hd : D.d = D'.d)
    (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
    (hzl : ∀ i, Disjoint (range (D.lower i)) z) (hzu : ∀ i, Disjoint (range (D.upper i)) z)
    (hzl' : ∀ i, Disjoint (range (D'.lower i)) z') (hzu' : ∀ i, Disjoint (range (D'.upper i)) z')
    (φ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface) (hφ : IsOrientationPreservingOn φ univ)
    (hw : φ '' range D.w = range D'.w) (hz : φ '' z = z')
    (hwind : ∀ (a a' b : Fin D.d → Circle → D'.Surface), IsSystem (range D'.w ∪ z') a →
      IsSystem (range D'.w ∪ z') a' → IsSystem (range D'.w ∪ z') b →
      ∃ b', IsSystem (range D'.w ∪ z') b' ∧ IsSmoothCircleIsotopy (range D'.w ∪ z') b b' ∧
        Crosses a b' ∧ Crosses a' b' ∧ IsAdmissiblePair D' a b' ∧ IsAdmissiblePair D' a' b' ∧
        IsAdmissiblePair D' b' a ∧ IsAdmissiblePair D' b' a')
    (hl : SystemsJoined (range D'.w ∪ z') (fun i => φ ∘ D.lower i)
      fun i => D'.lower (Fin.cast hd i))
    (hu : SystemsJoined (range D'.w ∪ z') (fun i => φ ∘ D.upper i)
      fun i => D'.upper (Fin.cast hd i)) :
    D.AreJoinedByAdmissibleMoves z D' z' := by
  have havoid : φ '' (range D.w ∪ z) = range D'.w ∪ z' := by rw [image_union, hw, hz]
  have g₀ : IsGoodPair D' (range D'.w ∪ z') (fun i => φ ∘ D.lower i) fun i => φ ∘ D.upper i := by
    refine ⟨havoid ▸ (isSystem_lower hk hzl).map φ, havoid ▸ (isSystem_upper hk hzu).map φ,
      crosses_comp φ (fun i => (D.lower_isSmoothEmbedding i).contMDiff)
        (fun i => (D.upper_isSmoothEmbedding i).contMDiff) D.transverse, ?_⟩
    have h := Manifold3.IsAdmissibleDiagram.image φ.toHomeomorph.isEmbedding hD
    rwa [image_univ, Diffeomorph.coe_toHomeomorph, show range φ = univ from φ.surjective.range_eq, hw] at h
  have g₁ : IsGoodPair D' (range D'.w ∪ z') (fun i => D'.lower (Fin.cast hd i))
      fun i => D'.upper (Fin.cast hd i) := by
    refine ⟨(isSystem_lower hk' hzl').reindex (finCongr hd),
      (isSystem_upper hk' hzu').reindex (finCongr hd),
      fun i j => D'.transverse _ _, ?_⟩
    have hc : ∀ γ : Fin D'.d → Circle → D'.Surface,
        Manifold3.circleSet (fun i => γ (Fin.cast hd i)) = Manifold3.circleSet γ := fun γ =>
      (finCongr hd).surjective.iUnion_comp fun j => range (γ j)
    have h : D'.IsAdmissible := hD'
    simpa only [IsAdmissiblePair, Manifold3.IsAdmissibleDiagram, PointedDiagram.IsAdmissible,
      hc] using h
  have hk'' : D'.k = 1 := hk'
  have first : D.IsMove z (g₀.diagram hk'' hd) z' :=
    .inl ⟨φ, ⟨hφ, rfl, rfl, hw⟩, hz⟩
  have last : (g₁.diagram hk'' hd).IsMove z' D' z' := by
    refine .inl ⟨Diffeomorph.refl 𝓘(ℝ, ℂ) D'.Surface ∞, ⟨?_, ?_, ?_, image_id _⟩, image_id _⟩
    · exact isOrientationPreservingOn_refl D'
    · exact (finCongr hd).surjective.range_comp fun j => range (D'.lower j)
    · exact (finCongr hd).surjective.range_comp fun j => range (D'.upper j)
  exact areJoined_trans (areJoined_of_isMove hD (g₀.isAdmissible hk'' hd) first)
    (areJoined_trans (areJoined_of_goodPairs hk'' hd hwind g₀ g₁ hl hu)
      (areJoined_of_isMove (g₁.isAdmissible hk'' hd) hD' last))

end FloerAnalysis.MOV

end
