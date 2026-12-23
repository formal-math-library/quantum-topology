/-
Two admissible diagrams placed at the low side of one node are joined by admissible moves.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlacedPair
import Canon.Lemmas.FloerAnalysis.MOV.AdmissibleIsotopy
import Canon.Lemmas.FloerAnalysis.MOV.DiagramsJoined
import Canon.Bridge.Proofs.Heegaard.Stable.Confluence

/-!
# Diagrams placed at one node

The circles of two diagrams placed at the low side of a node bound discs off the knot in the two
closed sides.  Given that such systems on the middle surface are joined off the knot, for this
node and for the reversed one, the two diagrams are joined by admissible moves.

## Main results

* `FloerAnalysis.MOV.closure_compl_closure_lowSide`, `FloerAnalysis.MOV.HasJoinedSystems`.
* `FloerAnalysis.MOV.areJoined_of_isKnotPlaced`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.MOV

open Canon HeegaardFloer.CurveFamily

variable {M : ClosedOrientedManifold 3}

/-- The open upper side of a node is dense in the closed upper side. -/
theorem closure_compl_closure_lowSide (N : SplittingNode M) :
    closure (closure N.middle.lowSide)ᶜ = N.middle.lowSideᶜ := by
  refine Subset.antisymm (closure_minimal (compl_subset_compl.2 subset_closure)
    N.middle.isOpen_lowSide.isClosed_compl) fun x hx => ?_
  by_cases hcl : x ∈ closure N.middle.lowSide
  swap
  · exact subset_closure hcl
  have hfr : x ∈ frontier N.middle.lowSide := ⟨hcl, fun h => hx (interior_subset h)⟩
  obtain ⟨c, -, hxc, hc0, hside⟩ := (Bridge.Stable.isFlatSide_lowSide N).2 x hfr
  have hopen : IsOpen (c.source ∩ c ⁻¹' {q | 0 < q 0}) :=
    c.continuousOn.isOpen_inter_preimage c.open_source
      (isOpen_lt continuous_const (by fun_prop))
  have hsub : c.source ∩ c ⁻¹' {q | 0 < q 0} ⊆ (closure N.middle.lowSide)ᶜ := by
    intro y hy hy'
    obtain ⟨y', ⟨hy's, hy'p⟩, hy'U⟩ := mem_closure_iff.1 hy' _ hopen hy
    exact ((hside y' hy's).1 hy'U).not_gt hy'p
  refine closure_mono hsub ?_
  have hlim : Tendsto (fun s : ℝ => c.symm (s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
      (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have h1 : ContinuousAt c.symm (0 : EuclideanSpace ℝ (Fin 3)) :=
      c.continuousAt_symm (hc0 ▸ c.map_source hxc)
    have h2 : Tendsto (fun s : ℝ => s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (𝓝[>] (0 : ℝ))
        (𝓝 (0 : EuclideanSpace ℝ (Fin 3))) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact Continuous.tendsto' (by fun_prop) 0 0 (by simp)
    have h3 : c.symm (0 : EuclideanSpace ℝ (Fin 3)) = x := hc0 ▸ c.left_inv hxc
    exact h3 ▸ h1.tendsto.comp h2
  refine mem_closure_of_tendsto hlim ?_
  have htgt : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ c.target := by
    refine nhdsWithin_le_nhds ?_
    have : Continuous fun s : ℝ => s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by fun_prop
    exact this.continuousAt.preimage_mem_nhds
      (c.open_target.mem_nhds (by simpa [hc0] using c.map_source hxc))
  filter_upwards [htgt, self_mem_nhdsWithin] with s hs hs0
  refine ⟨c.map_target hs, ?_⟩
  simpa [c.right_inv hs] using hs0

/-- The middle surfaces of nodes that carry a knot have joined systems when the circles bound
discs off the knot in the closed low side. -/
def HasJoinedSystems : Prop :=
  ∀ (M' : ClosedOrientedManifold 3) (N : SplittingNode M') (K : Circle → M'.carrier),
    N.flow.toLinearZeroFlow.CarriesKnot K → ∀ (P : PointedDiagram)
      (e : P.Surface → M'.carrier), P.k = 1 →
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ e → range e = frontier N.middle.lowSide →
    ∀ γ γ' : Fin P.d → Circle → P.Surface, IsSystem (e ⁻¹' range K) γ →
    IsSystem (e ⁻¹' range K) γ' →
    (∀ i, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M'.carrier),
      range F ⊆ closure N.middle.lowSide \ range K ∧
      ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (γ i u)) →
    (∀ i, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M'.carrier),
      range F ⊆ closure N.middle.lowSide \ range K ∧
      ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (γ' i u)) →
    SystemsJoined (e ⁻¹' range K) γ γ'

/-- The closed lower side has the frontier of the open one. -/
theorem frontier_closure_lowSide (N : SplittingNode M) :
    frontier (closure N.middle.lowSide) = frontier N.middle.lowSide := by
  rw [frontier_eq_closure_inter_closure, closure_closure, closure_compl_closure_lowSide,
    frontier, N.middle.isOpen_lowSide.interior_eq, sdiff_eq]

/-- Joined systems stay joined when their circles are numbered by an equal number. -/
theorem systemsJoined_cast {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {avoid : Set X}
    {n m : ℕ} (h : n = m) {γ γ' : Fin m → Circle → X} (hj : SystemsJoined avoid γ γ') :
    SystemsJoined avoid (fun i => γ (Fin.cast h i)) fun i => γ' (Fin.cast h i) := by
  subst h
  exact hj

variable {D D' : PointedDiagram} {z : Set D.Surface} {z' : Set D'.Surface}

/-- A circle which bounds a disc off the knot misses the points of the knot. -/
theorem disjoint_of_null {K A : Set M.carrier} {e : D.Surface → M.carrier} {c : Circle → D.Surface}
    (h : ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier), range F ⊆ A \ K ∧
      ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (c u))
    {s : Set D.Surface} (hs : e '' s ⊆ K) : Disjoint (range c) s := by
  obtain ⟨F, hF, hFc⟩ := h
  refine disjoint_left.2 ?_
  rintro _ ⟨u, rfl⟩ hu
  have hmem : (u : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.2 (Circle.norm_coe u).le
  have := hF (mem_range_self ⟨(u : ℂ), hmem⟩)
  rw [hFc ⟨(u : ℂ), hmem⟩ u rfl] at this
  exact this.2 (hs (mem_image_of_mem e hu))

/-- The further points of a placed diagram miss the circles. -/
theorem IsKnotPlaced.disjoint {K : Circle → M.carrier} {U : Set M.carrier}
    {e : D.Surface → M.carrier} (h : IsKnotPlaced D z K U e) (i : Fin D.d) :
    Disjoint (range (D.lower i)) z ∧ Disjoint (range (D.upper i)) z := by
  have hs : e '' z ⊆ range K := fun p hp =>
    (h.inter_eq.ge (image_mono subset_union_right hp)).1
  exact ⟨disjoint_of_null (h.lower_null i) hs, disjoint_of_null (h.upper_null i) hs⟩

/-- The circles of two diagrams placed at the low side of a node that carries the knot, pushed
to the second surface, are joined off the marks. -/
theorem systemsJoined_of_isKnotPlaced_lowSide (hsame : HasJoinedSystems) (N : SplittingNode M)
    {K : Circle → M.carrier} (hK : N.flow.toLinearZeroFlow.CarriesKnot K)
    {e : D.Surface → M.carrier} {e' : D'.Surface → M.carrier}
    (h : IsKnotPlaced D z K N.middle.lowSide e) (h' : IsKnotPlaced D' z' K N.middle.lowSide e')
    (φ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface) (hφe : ∀ x, e' (φ x) = e x)
    (hd : D.d = D'.d) :
    SystemsJoined (range D'.w ∪ z') (fun i => φ ∘ D.lower (Fin.cast hd.symm i)) D'.lower ∧
      SystemsJoined (range D'.w ∪ z') (fun i => φ ∘ D.upper (Fin.cast hd.symm i)) D'.upper := by
  obtain ⟨hw, hz⟩ := h.image_eq hK.injective h' hφe φ.surjective
  have hpre : e' ⁻¹' range K = range D'.w ∪ z' := by
    rw [← preimage_image_eq (range D'.w ∪ z') h'.isEmbedding.injective, ← h'.inter_eq,
      preimage_inter, ← h'.range_eq, preimage_range, inter_univ]
  have hzd := h.disjoint
  have hzd' := h'.disjoint
  have hl : IsSystem (e' ⁻¹' range K) (fun i => φ ∘ D.lower i) := by
    rw [hpre, ← hw, ← hz, ← image_union]
    exact (isSystem_lower h.k_eq_one fun i => (hzd i).1).map φ
  have hu : IsSystem (e' ⁻¹' range K) (fun i => φ ∘ D.upper i) := by
    rw [hpre, ← hw, ← hz, ← image_union]
    exact (isSystem_upper h.k_eq_one fun i => (hzd i).2).map φ
  have hrev : range (fun z : Circle => K (-z)) = range K :=
    (Equiv.neg Circle).surjective.range_comp K
  rw [← hpre]
  refine ⟨hsame M N K hK D' e' h'.k_eq_one h'.toIsPlaced.isSmoothEmbedding h'.range_eq
      (fun i => φ ∘ D.lower (Fin.cast hd.symm i)) D'.lower (hl.reindex (finCongr hd.symm))
      (hpre ▸ isSystem_lower h'.k_eq_one fun i => (hzd' i).1)
      (fun i => by
        obtain ⟨F, hF, hFc⟩ := h.lower_null (Fin.cast hd.symm i)
        exact ⟨F, hF, fun ζ u hu => (hFc ζ u hu).trans (hφe _).symm⟩) h'.lower_null, ?_⟩
  have hrange : range e' = frontier (N.middle.reverse).lowSide := by
    rw [h'.range_eq, N.middle.lowSide_reverse, frontier_compl]
    exact (frontier_closure_lowSide N).symm
  have hcl : closure (N.middle.reverse).lowSide = N.middle.lowSideᶜ := by
    rw [N.middle.lowSide_reverse]
    exact closure_compl_closure_lowSide N
  have key := hsame M.reverse ⟨N.flow.reverse, N.middle.reverse⟩ (fun z => K (-z))
    hK.reverse D' e' h'.k_eq_one h'.toIsPlaced.isSmoothEmbedding hrange
    (fun i => φ ∘ D.upper (Fin.cast hd.symm i)) D'.upper
    (by rw [hrev]; exact hu.reindex (finCongr hd.symm))
    (by rw [hrev]; exact hpre ▸ isSystem_upper h'.k_eq_one fun i => (hzd' i).2)
    (fun i => by
      obtain ⟨F, hF, hFc⟩ := h.upper_null (Fin.cast hd.symm i)
      exact ⟨F, (hrev.symm ▸ hcl.symm ▸ hF :), fun ζ u hu => (hFc ζ u hu).trans (hφe _).symm⟩)
    (fun i => by
      obtain ⟨F, hF, hFc⟩ := h'.upper_null i
      exact ⟨F, (hrev.symm ▸ hcl.symm ▸ hF :), hFc⟩)
  rwa [hrev] at key

/-- Two admissible diagrams placed at the low side of a node that carries the knot are joined,
given that systems bounding discs off the knot on one side of such a node are joined. -/
theorem areJoined_of_isKnotPlaced_lowSide
    (hsame : HasJoinedSystems)
    (N : SplittingNode M) {K : Circle → M.carrier} (hK : N.flow.toLinearZeroFlow.CarriesKnot K)
    {e : D.Surface → M.carrier} {e' : D'.Surface → M.carrier}
    (h : IsKnotPlaced D z K N.middle.lowSide e) (h' : IsKnotPlaced D' z' K N.middle.lowSide e')
    (hD : D.IsAdmissible) (hD' : D'.IsAdmissible) : D.AreJoinedByAdmissibleMoves z D' z' := by
  obtain ⟨φ, hφ, hφe⟩ := exists_diffeomorph_of_isPlaced N h.toIsPlaced h'.toIsPlaced
  obtain ⟨hw, hz⟩ := h.image_eq hK.injective h' hφe φ.surjective
  have hd : D.d = D'.d := d_eq_of_equiv φ.toHomeomorph hw
  obtain ⟨hlj, huj⟩ := systemsJoined_of_isKnotPlaced_lowSide hsame N hK h h' φ hφe hd
  exact areJoined_of_diffeomorph h.k_eq_one h'.k_eq_one hd hD hD' (fun i => (h.disjoint i).1)
    (fun i => (h.disjoint i).2) (fun i => (h'.disjoint i).1) (fun i => (h'.disjoint i).2) φ hφ hw
    hz (exists_admissiblePartner h'.k_eq_one h'.subsingleton.finite)
    (systemsJoined_cast hd hlj) (systemsJoined_cast hd huj)

end FloerAnalysis.MOV

end
