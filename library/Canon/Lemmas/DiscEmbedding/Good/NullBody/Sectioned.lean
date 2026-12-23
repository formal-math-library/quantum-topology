/-
A sectioned open set round three levels of a storey with null third sockets.
-/
import Canon.Lemmas.DiscEmbedding.Good.NullBody.BodyNode
import Canon.Lemmas.DiscEmbedding.Good.NullBody.ConnectedSection
import Canon.Lemmas.DiscEmbedding.Good.NullBody.FlatBody
import Canon.Lemmas.DiscEmbedding.Good.NullBody.Lift
import Canon.Lemmas.DiscEmbedding.Good.NullBody.Region
import Canon.Lemmas.DiscEmbedding.Grope.StoreyRestrict

/-!
# A sectioned body with null sockets

Let `p` be a quotient covering of a four-manifold by a commutative group and a local
diffeomorphism, and let `X` be closed. Three levels of a storey of height four on circles in `X`
have, off `X`, an open neighbourhood in the interior with a section of `p` in which all small
pushes of the sockets of the third level die off the three levels.  If the interior off `X` is
path connected, the neighbourhood can be chosen path connected too.

## Main results

* `DiscEmbedding.StoreyLevels.exists_pieces`: the connected pieces of the body off `X`.
* `DiscEmbedding.StoreyLevels.exists_sectioned_body`: this neighbourhood.
* `DiscEmbedding.IsStorey.exists_sectioned_levels`: the same for a storey of height four.
-/

open Set Filter Function Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] [IsManifold J ∞ M]
  {G : Type*} [CommGroup G] {E : Type*} [TopologicalSpace E] [ChartedSpace HM E]
  [IsManifold J ∞ E] [T2Space E] [LocallyPathConnectedSpace E] [MulAction G E] {p : E → M}
  {κ : Type} [Finite κ] {X : Set M} {C : κ → ℂ × ℂ → M} {S : Set M}

omit [FiniteDimensional ℝ EM] [IsManifold J ∞ M] [Finite κ] in
/-- The body off `X` is made of finitely many preconnected pieces, closed off `X`: first stages
less their rims, second stages and roots. -/
theorem StoreyLevels.exists_pieces (L : StoreyLevels J X C S) :
    ∃ P : κ ⊕ ((Σ _ : Bool, {pq // pq ∈ L.first.pairs}) ⊕
        Σ h, Σ _ : Bool, {pq // pq ∈ (L.second h).pairs}) → Set M,
      (∀ i, IsPreconnected (P i)) ∧ (∀ i, P i ⊆ L.body \ X) ∧
        (∀ i, closure (P i) ∩ Xᶜ ⊆ P i) ∧ L.body \ X ⊆ ⋃ i, P i := by
  have hfirst : ∀ k, L.first.stage k \ L.first.rim k = L.first.stage k \ X := fun k => by
    rw [← L.first.stage_inter_eq_rim L.attachedTo_first
      (fun pq hpq => L.bulges_first.mono_left fun _ hz => mem_iUnion₂.2 ⟨pq, hpq, hz⟩) k,
      sdiff_self_inter]
  have hsecond : ∀ h, Disjoint (L.second h).stages X := fun h => disjoint_left.2 fun y hy hyX => by
    obtain ⟨q, hq⟩ := mem_iUnion.1 (L.second_inter_subset h ⟨hy, Or.inl hyX⟩)
    exact disjoint_left.1 L.bulges_first (L.first.socket_core_subset_bulges _ q hq) hyX
  have hroot : ∀ h h', Disjoint (L.node h h').root.stages X := fun h h' =>
    (L.whole_below h h').mono subset_union_left fun _ hy => Or.inl (Or.inl hy)
  refine ⟨Sum.elim (fun k => L.first.stage k \ X) (Sum.elim (fun i => (L.second i.1).stage i.2)
    fun i => (L.node i.1 i.2.1).root.stage i.2.2), ?_, ?_, ?_, ?_⟩
  · rintro (k | ⟨h, q⟩ | ⟨h, h', q⟩)
    exacts [show IsPreconnected (L.first.stage k \ X) from
        hfirst k ▸ L.first.isPreconnected_stage_diff_rim k,
      (L.second h).isPreconnected_stage q, (L.node h h').root.isPreconnected_stage q]
  · rintro (k | ⟨h, q⟩ | ⟨h, h', q⟩) y hy
    · exact ⟨Or.inl (Or.inl (L.first.stage_subset_stages k hy.1)), hy.2⟩
    · exact ⟨Or.inl (Or.inr (mem_iUnion.2 ⟨h, (L.second h).stage_subset_stages q hy⟩)),
        disjoint_left.1 (hsecond h) ((L.second h).stage_subset_stages q hy)⟩
    · exact ⟨Or.inr (mem_iUnion₂.2 ⟨h, h', (L.node h h').root.stage_subset_stages q hy⟩),
        disjoint_left.1 (hroot h h') ((L.node h h').root.stage_subset_stages q hy)⟩
  · rintro (k | ⟨h, q⟩ | ⟨h, h', q⟩) y ⟨hy, hyX⟩
    exacts [⟨closure_minimal sdiff_subset (L.first.isCompact_stage k).isClosed hy, hyX⟩,
      ((L.second h).isCompact_stage q).isClosed.closure_subset hy,
      ((L.node h h').root.isCompact_stage q).isClosed.closure_subset hy]
  · rintro y ⟨(hy | hy) | hy, hyX⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hy
      exact mem_iUnion.2 ⟨Sum.inl k, hk, hyX⟩
    · obtain ⟨h, hy⟩ := mem_iUnion.1 hy
      obtain ⟨q, hq⟩ := mem_iUnion.1 hy
      exact mem_iUnion.2 ⟨Sum.inr (Sum.inl ⟨h, q⟩), hq⟩
    · obtain ⟨h, h', hy⟩ := mem_iUnion₂.1 hy
      obtain ⟨q, hq⟩ := mem_iUnion.1 hy
      exact mem_iUnion.2 ⟨Sum.inr (Sum.inr ⟨h, h', q⟩), hq⟩

/-- **The sectioned neighbourhood of the body** with null small pushes of the third sockets. -/
theorem StoreyLevels.exists_sectioned_body (L : StoreyLevels J X C S)
    (hp : IsQuotientCoveringMap p G) (hloc : IsLocalDiffeomorph J J ∞ p)
    (hdim : 3 < finrank ℝ EM) (hX : IsClosed X) (hc : IsPathConnected (J.interior M \ X)) :
    ∃ (U : Set M) (s : M → E), IsOpen U ∧ U ⊆ J.interior M \ X ∧ L.body \ X ⊆ U ∧
      IsPathConnected U ∧
      ContinuousOn s U ∧ (∀ a ∈ U, p (s a) = a) ∧
      ∀ (h h' t : Bool) (pq : {pq // pq ∈ (L.node h h').root.pairs}),
        ∀ᶠ w in 𝓝[≠] (0 : ℂ),
          IsNullIn (U \ L.body) ((L.node h h').root.socket t pq) 0 1 w := by
  obtain ⟨w, hw⟩ := hc.nonempty
  have : Nonempty E := ⟨(hp.surjective w).choose⟩
  obtain ⟨σ, hσ, hpσ⟩ := L.exists_section_body hp.isCoveringMap hp.surjective
  have hJ : IsOpen (J.interior M) := J.isOpen_interior (n := ∞) (by simp)
  obtain ⟨U₀, s₀, hU₀, hU₀i, hbU₀, hs₀, hps₀, -, D, hD, hDU₀, hnull⟩ := L.exists_region hp
    hJ hX hσ hpσ fun h h' Z hZ hZsu hZr =>
      (L.node h h').exists_bodyNode hp hloc hdim L.isCompact_body L.body_subset_interior hσ hpσ
        (subset_union_left.trans (L.body_eq_union_otherBody h h').superset)
        (L.isClosed_otherBody h h') (L.body_eq_union_otherBody h h').subset
        (L.hasCollar_node h h') (L.meetsInRealFibres_otherBody h h')
        (L.root_stage_inter_otherBody h h') (L.disjoint_upper_otherBody h h') hZ hZr
        (hZsu.mono_right subset_union_right)
  -- the body off `X` has finitely many connected pieces, so is held by a connected set
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional J
  have : LocallyPathConnectedSpace M :=
    ⟨fun x => (Filter.hasBasis_self).2 fun A hA => by
      obtain ⟨B, hBA, hB, hxB, hBs⟩ := Port.exists_isOpen_isSimplyConnected_subset J x A hA
      exact ⟨B, hB.mem_nhds hxB, hBs.isPathConnected, hBA⟩⟩
  obtain ⟨P, hPc, hPb, hPX, hbP⟩ := L.exists_pieces
  obtain ⟨U, s, hU, hUi, hcU, hs, hps, hpU, hDU⟩ := exists_connected_section_of_isCompact hp
    (hJ.sdiff hX) hc.nonempty
    (fun x hx y hy => exists_injOn_arc (J := J) (by omega) (hJ.sdiff hX) sdiff_subset
      hc.isConnected.isPreconnected hx hy)
    hU₀ hU₀i hs₀ hps₀ P hPc (fun i => (hPb i).trans hbU₀)
    (fun i y hy => hPX i ⟨hy.1, hy.2.2⟩) hD hDU₀
  have hbU : L.body \ X ⊆ U := hbP.trans (iUnion_subset hpU)
  refine ⟨U, s, hU, hUi, hbU, hcU, hs, hps, fun h h' t pq => ?_⟩
  obtain ⟨w, hw, hseg, hoff, hn⟩ := hnull h h' t pq
  exact L.eventually_isNullIn_socket hU hbU h h' t pq hw
    (fun y r hr => ⟨hDU (hseg y r (Ioc_subset_Icc_self hr)), hoff y r hr⟩)
    (hn.mono fun y hy => ⟨hDU hy.1, hy.2⟩)

/-- **The levels of a storey of height four in a sectioned open set**, with the small imaginary
pushes of the sockets of the third level null there, as the descent down the levels wants them. -/
theorem IsStorey.exists_sectioned_levels {P : Set (Σ ι : Type, PlumbedDiscs J M ι)}
    (h : IsStorey J X C 4 P S) (hp : IsQuotientCoveringMap p G)
    (hloc : IsLocalDiffeomorph J J ∞ p) (hdim : 3 < finrank ℝ EM) (hX : IsClosed X)
    (hc : IsPathConnected (J.interior M \ X)) :
    ∃ (L : StoreyLevels J X C S) (U : Set M) (s : M → E), IsOpen U ∧ U ⊆ J.interior M \ X ∧
      L.body \ X ⊆ U ∧ IsPathConnected U ∧ ContinuousOn s U ∧ (∀ a ∈ U, p (s a) = a) ∧
      ∀ (d d' t : Bool) (pq : {pq // pq ∈ (L.node d d').root.pairs}),
        ∀ᶠ η : ℝ in 𝓝[≠] 0,
          IsNullIn (U \ L.body) ((L.node d d').root.socket t pq) 0 1 ((η : ℂ) * Complex.I) := by
  obtain ⟨L⟩ := h.exists_storeyLevels
  obtain ⟨U, s, hU, hUi, hbU, hcU, hs, hps, hnull⟩ := L.exists_sectioned_body hp hloc hdim hX hc
  exact ⟨L, U, s, hU, hUi, hbU, hcU, hs, hps, fun d d' t pq =>
    eventually_isNullIn_mul (hnull d d' t pq) Complex.I_ne_zero⟩

end DiscEmbedding
