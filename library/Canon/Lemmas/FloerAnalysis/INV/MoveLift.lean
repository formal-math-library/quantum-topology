/-
Free stabilisations follow the admissible moves of a diagram.
-/
import Canon.Lemmas.FloerAnalysis.INV.PointsJoined

/-!
# Free stabilisations along moves

Near each basepoint the points can be kept as further points by a given move.  As every point is
free joined to points near a basepoint, the free stabilisations at any point of an admissible
diagram follow every sequence of admissible moves.

## Main results

* `FloerAnalysis.INV.eventually_exists_isMove`: a move keeps a point near a basepoint.
* `FloerAnalysis.INV.exists_freeJoined_of_areJoined`: free stabilisations follow admissible moves.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.INV

/-- An isotopy of circles avoids every set off its closed track. -/
theorem exists_track_of_isSmoothCircleIsotopy {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace ℂ S] {avoid : Set S} {n m : ℕ} {γ : Fin n → Circle → S}
    {γ' : Fin m → Circle → S} (h : IsSmoothCircleIsotopy avoid γ γ') :
    ∃ T : Set S, IsClosed T ∧ Disjoint T avoid ∧
      ∀ avoid', Disjoint avoid' T → IsSmoothCircleIsotopy avoid' γ γ' := by
  obtain ⟨F, hF, h0, h1, ht⟩ := h
  refine ⟨⋃ i, F i '' (Icc (0 : ℝ) 1 ×ˢ univ), isClosed_iUnion_of_finite fun i =>
    ((isCompact_Icc.prod isCompact_univ).image (hF i).continuous).isClosed,
    disjoint_iUnion_left.2 fun i => disjoint_left.2 ?_, fun avoid' ha => ⟨F, hF, h0, h1,
      fun t hmem => ⟨fun i => ⟨((ht t hmem).1 i).1, disjoint_left.2 ?_⟩, (ht t hmem).2⟩⟩⟩
  · rintro _ ⟨⟨t, u⟩, ⟨hmem, -⟩, rfl⟩ hx
    exact disjoint_left.1 ((ht t hmem).1 i).2 ⟨u, rfl⟩ hx
  · rintro _ ⟨u, rfl⟩ hx
    exact disjoint_left.1 ha hx (mem_iUnion.2 ⟨i, (t, u), ⟨hmem, trivial⟩, rfl⟩)

/-- A handleslide avoids every set off its closed pair of pants. -/
theorem exists_track_of_isSmoothHandleslide {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace ℂ S] {avoid : Set S} {n m : ℕ} {γ : Fin n → Circle → S}
    {γ' : Fin m → Circle → S} (h : IsSmoothHandleslide avoid γ γ') :
    ∃ T : Set S, IsClosed T ∧ Disjoint T avoid ∧
      ∀ avoid', Disjoint avoid' T → IsSmoothHandleslide avoid' γ γ' := by
  obtain ⟨σ, i, j, hij, hl, U, P, hU, hsub, hinj, hP, hd, hav, hdis, hbd⟩ := h
  exact ⟨P '' Manifold3.discWithHoles 2,
    ((Manifold3.isCompact_discWithHoles 2).image_of_continuousOn
      (hP.continuousOn.mono hsub)).isClosed, hav,
    fun avoid' ha => ⟨σ, i, j, hij, hl, U, P, hU, hsub, hinj, hP, hd, ha.symm, hdis, hbd⟩⟩

variable {D D' : PointedDiagram}

/-- A biholomorphism carrying basepoints to basepoints takes the points near a basepoint off a
closed set that misses the basepoints. -/
theorem eventually_disjoint (e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface)
    (hw : e '' range D.w = range D'.w) {T : Set D'.Surface} (hT : IsClosed T)
    (hd : Disjoint T (range D'.w)) (m : Fin D.k) :
    ∀ᶠ p in 𝓝 (D.w m), Disjoint (range D'.w ∪ {e p}) T := by
  have h1 : e (D.w m) ∉ T := disjoint_right.1 hd (hw ▸ mem_image_of_mem e (mem_range_self m))
  filter_upwards [e.contMDiff.continuous.continuousAt.eventually (hT.isOpen_compl.mem_nhds h1)]
    with p hp
  exact hd.symm.union_left (disjoint_singleton_left.2 hp)

/-- **A move keeps a point near a basepoint.** -/
theorem eventually_exists_isMove (h : D.IsMove ∅ D' ∅) (m : Fin D.k) :
    ∀ᶠ p in 𝓝 (D.w m), ∃ q : D'.Surface, D.IsMove {p} D' {q} := by
  rcases h with ⟨e, he, -⟩ | ⟨e, hw, -, hl, hu⟩ | ⟨e, hw, -, hcases⟩ | h | h
  · exact Eventually.of_forall fun p => ⟨e p, Or.inl ⟨e, he, image_singleton⟩⟩
  · obtain ⟨Tl, hTl, hTla, hl'⟩ := exists_track_of_isSmoothCircleIsotopy hl
    obtain ⟨Tu, hTu, hTua, hu'⟩ := exists_track_of_isSmoothCircleIsotopy hu
    filter_upwards [eventually_disjoint e hw hTl (hTla.mono_right subset_union_left) m,
      eventually_disjoint e hw hTu (hTua.mono_right subset_union_left) m] with p hpl hpu
    exact ⟨e p, Or.inr (Or.inl ⟨e, hw, image_singleton, hl' _ hpl, hu' _ hpu⟩)⟩
  · rcases hcases with ⟨hsame, hs⟩ | ⟨hsame, hs⟩ <;>
      obtain ⟨T, hT, hTa, hs'⟩ := exists_track_of_isSmoothHandleslide hs <;>
      filter_upwards [eventually_disjoint e hw hT (hTa.mono_right subset_union_left) m] with p hp
    · exact ⟨e p, Or.inr (Or.inr (Or.inl ⟨e, hw, image_singleton, Or.inl ⟨hsame, hs' _ hp⟩⟩))⟩
    · exact ⟨e p, Or.inr (Or.inr (Or.inl ⟨e, hw, image_singleton, Or.inr ⟨hsame, hs' _ hp⟩⟩))⟩
  · obtain ⟨c₀, a, b, c, f, hc, h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := h
    have hne : D.w m ≠ c₀ := fun e => hc (Or.inl (Or.inr ⟨m, e⟩))
    filter_upwards [eventually_ne_nhds hne] with p hp
    refine ⟨f p, Or.inr (Or.inr (Or.inr (Or.inl ⟨c₀, a, b, c, f, ?_, h1, h2, h3, h4, h5, h6, h7,
      h8, h9, image_singleton⟩)))⟩
    rintro (hx | hx)
    · exact hc (Or.inl hx)
    · exact hp hx.symm
  · obtain ⟨c₀, a, b, c, f, hc, h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := h
    obtain ⟨x, ⟨m', rfl⟩, hx⟩ : D.w m ∈ f '' range D'.w := h9 ▸ mem_range_self m
    have hxs : D'.w m' ∈ f.source := by
      rw [h2]
      exact fun e => hc (Or.inl (Or.inr ⟨m', e⟩))
    filter_upwards [f.open_target.mem_nhds (hx ▸ f.map_source hxs)] with p hp
    have hq : f.symm p ≠ c₀ := by simpa [h2] using f.map_target hp
    refine ⟨f.symm p, Or.inr (Or.inr (Or.inr (Or.inr ⟨c₀, a, b, c, f, ?_, h1, h2, h3, h4, h5, h6,
      h7, h8, h9, by rw [image_singleton, f.right_inv hp]⟩)))⟩
    rintro (hx | hx)
    · exact hc (Or.inl hx)
    · exact hq hx.symm

/-- **One move.**  Every point of an admissible diagram is free joined to a point of each
diagram obtained from it by an admissible move. -/
theorem exists_freeJoined_of_isMove (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
    (h : D.IsMove ∅ D' ∅) {p : D.Surface} (hp : p ∉ marks D) :
    ∃ q, q ∉ marks D' ∧ FreeJoined D p D' q := by
  obtain ⟨m, hm⟩ := exists_freeJoined_near_basepoint hD hp
  obtain ⟨r, ⟨r', hr⟩, hrm, hpr⟩ := hm _ (eventually_exists_isMove h m)
  have hZ : BP.IsFurtherPoints D {r} :=
    ⟨finite_singleton r, disjoint_singleton_left.2 hrm⟩
  obtain ⟨hZ', q, hq, ψ, O, ψ', O', hd, hd', hmove⟩ :=
    BP.exists_stabilisationMove_of_isMove hZ hr (mem_singleton r)
  exact ⟨q, fun hqm => disjoint_left.1 hZ'.disjoint hq hqm,
    hpr.trans hrm (FreeJoined.of_isMove hD hD' hd hd' hmove)⟩

/-- **Free stabilisations follow admissible moves.**  Every point of the first of two diagrams
joined by admissible moves is free joined to points of the second near one of its basepoints. -/
theorem exists_freeJoined_of_areJoined (h : D.AreJoinedByAdmissibleMoves ∅ D' ∅) {p : D.Surface}
    (hp : p ∉ marks D) :
    ∃ m, ∀ N ∈ 𝓝 (D'.w m), ∃ q ∈ N, q ∉ marks D' ∧ FreeJoined D p D' q := by
  obtain ⟨hD, hchain⟩ := h
  suffices ∀ Q : Σ E : PointedDiagram, Set E.Surface,
      Relation.ReflTransGen (fun P Q : Σ E : PointedDiagram, Set E.Surface =>
        PointedDiagram.IsMove P.1 P.2 Q.1 Q.2 ∧ Q.1.IsAdmissible) ⟨D, ∅⟩ Q →
      Q.1.IsAdmissible ∧ ∃ q, q ∉ marks Q.1 ∧ FreeJoined D p Q.1 q by
    obtain ⟨hD', q, hq, hj⟩ := this _ hchain
    obtain ⟨m, hm⟩ := exists_freeJoined_near_basepoint hD' hq
    refine ⟨m, fun N hN => ?_⟩
    obtain ⟨r, hrN, hr, hqr⟩ := hm N hN
    exact ⟨r, hrN, hr, hj.trans hq hqr⟩
  intro Q hQ
  induction hQ with
  | refl => exact ⟨hD, p, hp, FreeJoined.refl hD p⟩
  | tail _ hstep ih =>
    obtain ⟨hQ, q, hq, hj⟩ := ih
    obtain ⟨r, hr, hqr⟩ := exists_freeJoined_of_isMove hQ hstep.2 (isMove_empty hstep.1) hq
    exact ⟨hstep.2, r, hr, hj.trans hq hqr⟩

end FloerAnalysis.INV

end
