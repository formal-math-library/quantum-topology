/-
The cells of a stage on a ball have the Euler characteristic of the sphere.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.BallStep
import Canon.Lemmas.Manifold3.Pattern.SphereEuler
import Canon.Other.Proofs.Lemmas.Topology.TwoSidedLift

/-!
# The Euler characteristic of a stage on a ball

On a ball with closed cusp part and closed sides every region of a stage is the region of one cell.
The places are disjoint continua in the lifted boundary sphere, none of which separates it, so
together they do not separate it by Janiszewski's theorem; places and links are then an arc system
on the sphere with as many regions as cells, and Euler's formula gives two.

## Main results

* `Manifold3.Pattern.Stage.patternEuler_eq_two`: the characteristic.
-/

open Set Metric Topology TopManifold SphereArcs
open Canon.TwoSidedLift (isClosed_connectedComponentIn_of_isClosed)

noncomputable section

namespace Manifold3.Pattern

/-- An injective inducing map carries components to components within its range. -/
theorem image_connectedComponentIn_preimage {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} (hf : IsEmbedding f) {s : Set β} (hs : s ⊆ range f) {x : α} (hx : f x ∈ s) :
    f '' connectedComponentIn (f ⁻¹' s) x = connectedComponentIn s (f x) := by
  refine subset_antisymm ((isPreconnected_connectedComponentIn.image f
    hf.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem f (mem_connectedComponentIn (F := f ⁻¹' s) hx))
      (image_subset_iff.2 (connectedComponentIn_subset _ _))) fun y hy => ?_
  obtain ⟨a, rfl⟩ := hs (connectedComponentIn_subset _ _ hy)
  have hpre : IsPreconnected (f ⁻¹' connectedComponentIn s (f x)) := by
    refine hf.isInducing.isPreconnected_image.1 ?_
    rw [image_preimage_eq_inter_range,
      inter_eq_left.2 ((connectedComponentIn_subset _ _).trans hs)]
    exact isPreconnected_connectedComponentIn
  exact mem_image_of_mem f (hpre.subset_connectedComponentIn (mem_connectedComponentIn hx)
    (preimage_mono (connectedComponentIn_subset _ _)) hy)

/-- A cell has two different faces. -/
theorem IsCell.exists_ne {F : Type} {D : SimpleGraph F} {s : Set F} (h : IsCell D s) (u : F) :
    ∃ v ∈ s, v ≠ u := by
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, D.Adj a b ∧ a ∈ s ∧ b ∈ s := by
    rcases h with ⟨a, b, c, hab, -, -, rfl⟩ | ⟨a, b, c, d, hsq, rfl⟩
    · exact ⟨a, b, hab, by simp, by simp⟩
    · exact ⟨a, b, hsq.1, by simp, by simp⟩
  by_cases e : a = u
  · exact ⟨b, hb, fun e' => hab.ne (e.trans e'.symm)⟩
  · exact ⟨a, ha, e⟩

/-- The cells are the triangles and the square sets. -/
theorem ncard_setOf_isCell {F : Type} [Finite F] [DecidableEq F] (D : SimpleGraph F) :
    {s : Set F | IsCell D s}.ncard = Nat.card {t : Finset F // D.IsNClique 3 t} +
      Nat.card {s : Finset F // IsSquareSet D s} := by
  have h : {s : Set F | IsCell D s} =
      (fun t : Finset F => (t : Set F)) '' ({t | D.IsNClique 3 t} ∪ {t | IsSquareSet D t}) := by
    ext s
    constructor
    · rintro (⟨a, b, c, hab, hbc, hca, rfl⟩ | ⟨a, b, c, d, hsq, rfl⟩)
      · exact ⟨{a, b, c}, .inl (SimpleGraph.is3Clique_triple_iff.2 ⟨hab, hca.symm, hbc⟩), by simp⟩
      · exact ⟨{a, b, c, d}, .inr hsq.isSquareSet, by simp⟩
    · rintro ⟨t, ht | ⟨a, b, c, d, hsq, rfl⟩, rfl⟩
      · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
        exact .inl ⟨a, b, c, hab, hbc, hac.symm, by simp⟩
      · exact .inr ⟨a, b, c, d, hsq, by simp⟩
  rw [h, ncard_image_of_injective _ Finset.coe_injective, ncard_union_eq, ← Nat.card_coe_set_eq,
    ← Nat.card_coe_set_eq]
  · rfl
  · rw [disjoint_left]
    rintro t ht ⟨a, b, c, d, ⟨h1, -, -, -, hac, -, hn, -⟩, rfl⟩
    exact hn (ht.isClique (by simp) (by simp) hac)

namespace Stage

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {m : Marking X} {p : W → X}
  {G : Type} [Group G] {F : Type} [MulAction G F] {D : SimpleGraph F} (st : Stage m p G D)

/-- The lifted boundary of a ball is an embedded sphere. -/
theorem exists_sphereEmbedding (hp : Canon.IsUniversalCover p)
    (e : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ X) :
    T2Space W ∧ CompactSpace W ∧ ∃ ψ : S2 → W, IsClosedEmbedding ψ ∧
      range ψ = p ⁻¹' boundary 3 X ∧ p ⁻¹' m.patterned ⊆ p ⁻¹' boundary 3 X := by
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : SimplyConnectedSpace X := e.symm.toHomotopyEquiv.simplyConnectedSpace
  have := hp.simplyConnectedSpace
  have := e.t2Space
  have := e.compactSpace
  let P : W ≃ₜ X := (Equiv.ofBijective p ⟨hp.isCoveringMap.injective_of_simplyConnectedSpace,
    hp.surjective⟩).toHomeomorphOfContinuousOpen
    hp.isCoveringMap.continuous hp.isCoveringMap.isLocalHomeomorph.isOpenMap
  have := P.symm.t2Space
  have := P.symm.compactSpace
  let ι : S2 → X := fun x => e ⟨x.1, sphere_subset_closedBall x.2⟩
  have hι : IsClosedEmbedding ι := Continuous.isClosedEmbedding (by fun_prop) fun a b h =>
    Subtype.ext (congrArg (fun z : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 => z.1)
      (e.injective h))
  have hr : range ι = boundary 3 X := by
    rw [← image_boundary e, boundary_closedBall]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨⟨x.1, sphere_subset_closedBall x.2⟩, mem_sphere_zero_iff_norm.1 x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x.1, mem_sphere_zero_iff_norm.2 hx⟩, rfl⟩
  refine ⟨inferInstance, inferInstance, P.symm ∘ ι, P.symm.isClosedEmbedding.comp hι, ?_,
    preimage_mono ((closure_mono sdiff_subset).trans (hr ▸ hι.isClosed_range.closure_eq.le))⟩
  rw [range_comp, hr, P.symm.image_eq_preimage_symm]
  rfl

/-- A link and a place of a face that is none of its two do not meet. -/
theorem eq_or_eq_of_mem_link {a b u : F} (h : D.Adj a b) {z : W} (hl : z ∈ st.link a b)
    (hu : z ∈ st.place u) : u = a ∨ u = b := by
  by_contra hne
  push Not at hne
  exact disjoint_left.1 (st.disjoint_link_place a b u h) ⟨hl, fun hz => hz.elim
    (fun hz => disjoint_left.1 (st.disjoint_place u a hne.1) hu hz)
    fun hz => disjoint_left.1 (st.disjoint_place u b hne.2) hu hz⟩ hu

/-- A link stays connected without one of the two places. -/
theorem isPreconnected_link_diff_left {a b : F} (h : D.Adj a b) :
    IsPreconnected (st.link a b \ st.place a) := by
  obtain ⟨f, hf, -, hr, h0, -⟩ := st.link_arc a b h
  have : st.link a b \ st.place a = f '' Ioi 0 := by
    ext y
    constructor
    · rintro ⟨hy, hn⟩
      obtain ⟨t, rfl⟩ := hr.symm ▸ hy
      exact ⟨t, unitInterval.pos_iff_ne_zero.2 fun e => hn ((Set.ext_iff.1 h0 t).2 e), rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨hr ▸ mem_range_self t, fun hn => ht.ne' ((Set.ext_iff.1 h0 t).1 hn)⟩
  exact this ▸ isPreconnected_Ioi.image f hf.continuousOn

/-- A cell with a region is determined by it. -/
theorem cell_subset {c : Set W} (hc : c ⊆ (web D st.place st.link univ)ᶜ) {s t : Set F}
    (hs : IsCellRegion D st.place st.link s c) (ht : IsCellRegion D st.place st.link t c) :
    s ⊆ t := by
  intro u hu
  obtain ⟨z, hz, hzu⟩ := hs.meets_place u hu
  rcases ht.frontier_subset ⟨hz, fun h => hc h (.inl (mem_biUnion (mem_univ u) hzu))⟩ with h | h
  · obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.1 h
    by_cases e : u = v
    · exact e ▸ hv
    · exact absurd hzv (disjoint_left.1 (st.disjoint_place u v e) hzu)
  · simp only [mem_iUnion] at h
    obtain ⟨a, ha, b, hb, hab, hzl⟩ := h
    rcases st.eq_or_eq_of_mem_link hab hzl hzu with rfl | rfl <;> assumption

/-- No place separates the lifted boundary if all regions are regions of cells. -/
theorem isPreconnected_diff_place (hconn : D.Connected) {B : Set W}
    (hB : p ⁻¹' m.patterned ⊆ B) (hBdef : B = p ⁻¹' boundary 3 X)
    (hcell : ∀ c ∈ regions p D st.place st.link,
      ∃ s, IsCell D s ∧ IsCellRegion D st.place st.link s c) (u : F) :
    IsPreconnected (B \ st.place u) := by
  classical
  have hpl : ∀ v, v ≠ u → st.place v ⊆ B \ st.place u := fun v hv z hz =>
    ⟨hB (st.place_subset v hz), disjoint_left.1 (st.disjoint_place v u hv) hz⟩
  choose pt hpt using fun v => st.place_nonempty v
  let C : F → Set W := fun v => connectedComponentIn (B \ st.place u) (pt v)
  have hplC : ∀ v, v ≠ u → st.place v ⊆ C v := fun v hv =>
    (st.isPreconnected_place v).subset_connectedComponentIn (hpt v) (hpl v hv)
  have hlink : ∀ a b, D.Adj a b → b ≠ u → st.link a b \ st.place u ⊆ C b := by
    intro a b hab hb x hx
    have hsub : st.link a b \ st.place u ⊆ B \ st.place u :=
      sdiff_le_sdiff_right ((st.link_subset a b hab).trans hB)
    have hpre : IsPreconnected (st.link a b \ st.place u) := by
      by_cases ha : a = u
      · exact ha ▸ st.isPreconnected_link_diff_left hab
      · have : Disjoint (st.link a b) (st.place u) := disjoint_left.2 fun z hz hzu =>
          (st.eq_or_eq_of_mem_link hab hz hzu).elim (fun e => ha e.symm) fun e => hb e.symm
        rw [this.sdiff_eq_left]
        exact st.isPreconnected_link a b hab
    obtain ⟨z, hz, hzb⟩ := st.link_meets b a hab.symm
    rw [← st.link_comm a b] at hz
    have hzC : z ∈ C b := hplC b hb hzb
    rw [show C b = connectedComponentIn (B \ st.place u) z from connectedComponentIn_eq hzC]
    exact hpre.subset_connectedComponentIn ⟨hz, (hpl b hb hzb).2⟩ hsub hx
  have hadj : ∀ a b, D.Adj a b → a ≠ u → b ≠ u → C a = C b := by
    intro a b hab ha hb
    obtain ⟨z, hz, hza⟩ := st.link_meets a b hab
    have h1 : z ∈ C a := hplC a ha hza
    have h2 : z ∈ C b := hlink a b hab hb ⟨hz, (hpl a ha hza).2⟩
    exact (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm
  have hround : ∀ a b, D.Adj u a → D.Adj u b → C a = C b := by
    intro a b ha hb
    have h := st.isSurfacePattern.link_connected u a b ha hb
    clear hb
    induction h with
    | refl => rfl
    | @tail b c _ hbc ih =>
      refine ih.trans ?_
      obtain ⟨hub, huc, hadj' | ⟨d, h1, -, h3, h4, -, hud, -, -⟩⟩ := hbc
      · exact hadj b c hadj' hub.ne' huc.ne'
      · exact (hadj b d h4.symm hub.ne' hud.symm).trans (hadj d c h3.symm hud.symm huc.ne')
  let C' : F → Set W := fun v =>
    if v = u then if h : ∃ a, D.Adj u a then C h.choose else ∅ else C v
  have hC'u : ∀ b, D.Adj u b → C' u = C b := fun b hb => by
    have hex : ∃ a, D.Adj u a := ⟨b, hb⟩
    simp only [C', if_true, dif_pos hex]
    exact hround _ _ hex.choose_spec hb
  have hedge : ∀ a b, D.Adj a b → C' a = C' b := by
    intro a b hab
    by_cases ha : a = u
    · subst ha
      exact (hC'u b hab).trans (if_neg hab.ne').symm
    by_cases hb : b = u
    · subst hb
      exact (if_neg ha).trans (hC'u a hab.symm).symm
    simpa only [C', if_neg ha, if_neg hb] using hadj a b hab ha hb
  have hconst : ∀ v, v ≠ u → C v = C' u := by
    intro v hv
    rw [show C v = C' v from (if_neg hv).symm]
    have hwalk : ∀ {a b : F}, D.Walk a b → C' a = C' b := fun w => by
      induction w with
      | nil => rfl
      | cons h _ ih => exact (hedge _ _ h).trans ih
    exact hwalk (hconn.preconnected v u).some
  have hkey : ∀ x ∈ B \ st.place u, ∃ v, v ≠ u ∧ x ∈ C v := by
    intro x hx
    by_cases hw : x ∈ web D st.place st.link univ
    · rcases hw with h | h
      · obtain ⟨v, -, hv⟩ := mem_iUnion₂.1 h
        have hne : v ≠ u := fun e => hx.2 (e ▸ hv)
        exact ⟨v, hne, hplC v hne hv⟩
      · simp only [mem_iUnion] at h
        obtain ⟨a, -, b, -, hab, hl⟩ := h
        by_cases hb : b = u
        · have ha : a ≠ u := fun e => hab.ne (e.trans hb.symm)
          exact ⟨a, ha, hlink b a hab.symm ha ⟨st.link_comm a b ▸ hl, hx.2⟩⟩
        · exact ⟨b, hb, hlink a b hab hb ⟨hl, hx.2⟩⟩
    · subst hBdef
      set c := connectedComponentIn (p ⁻¹' boundary 3 X \ web D st.place st.link univ) x
      obtain ⟨s, hs, hreg⟩ := hcell c ⟨x, ⟨hx.1, hw⟩, rfl⟩
      obtain ⟨v, hv, hne⟩ := hs.exists_ne u
      obtain ⟨z, hz, hzv⟩ := hreg.meets_place v hv
      refine ⟨v, hne, ?_⟩
      have hpre : IsPreconnected (insert z c) :=
        isPreconnected_connectedComponentIn.subset_closure (subset_insert z c)
          (insert_subset hz subset_closure)
      have hsub : insert z c ⊆ (p ⁻¹' boundary 3 X) \ st.place u :=
        insert_subset (hpl v hne hzv) fun y hy => ⟨(connectedComponentIn_subset _ _ hy).1,
          fun h => (connectedComponentIn_subset _ _ hy).2 (.inl (mem_biUnion (mem_univ u) h))⟩
      rw [show C v = connectedComponentIn _ z from connectedComponentIn_eq (hplC v hne hzv)]
      exact hpre.subset_connectedComponentIn (mem_insert z c) hsub
        (mem_insert_of_mem z (mem_connectedComponentIn ⟨hx.1, hw⟩))
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  obtain ⟨v, hv, hxv⟩ := hkey x hx
  obtain ⟨w, hw, hyw⟩ := hkey y hy
  exact ⟨C v, connectedComponentIn_subset _ _, hxv, (hconst v hv).trans (hconst w hw).symm ▸ hyw,
    isPreconnected_connectedComponentIn⟩

include st in
/-- **A stage on a ball has Euler characteristic two.** -/
theorem patternEuler_eq_two (hp : Canon.IsUniversalCover p)
    (e : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ X) (hcusp : IsClosed m.cusp)
    (hsides : IsClosed m.sides) (hconn : IsPreconnected m.patterned)
    (hoff : (m.patterned \ m.traces).Nonempty) : patternEuler G D = 2 := by
  classical
  obtain ⟨_, _, -, hD, hiso⟩ := st.ball_pattern hp e hconn hoff
  obtain ⟨_, _, ψ, hψ, hrange, hpat⟩ := exists_sphereEmbedding (m := m) hp e
  have hcell : ∀ c ∈ regions p D st.place st.link,
      ∃ s, IsCell D s ∧ IsCellRegion D st.place st.link s c := by
    intro c hc
    refine (st.region_cases c hc).resolve_right ?_
    rintro ⟨v, -, hv, -⟩
    exact hv (isClosed_connectedComponentIn_of_isClosed
      (hcusp.preimage hp.isCoveringMap.continuous) v).isCompact
  have hplace : ∀ u, IsClosed (st.place u) := fun u => by
    rcases st.place_cases u with ⟨w, hw⟩ | ⟨w, -, hw⟩
    · exact hw ▸ isClosed_singleton
    · exact hw ▸ isClosed_connectedComponentIn_of_isClosed
        (hsides.preimage hp.isCoveringMap.continuous) w
  have hplsub : ∀ u, st.place u ⊆ range ψ := fun u =>
    (st.place_subset u).trans (hrange ▸ hpat)
  have hlsub : ∀ a b, D.Adj a b → st.link a b ⊆ range ψ := fun a b h =>
    (st.link_subset a b h).trans (hrange ▸ hpat)
  have himage : ∀ u, ψ '' (ψ ⁻¹' st.place u) = st.place u := fun u =>
    image_preimage_eq_of_subset (hplsub u)
  have hone : ∀ u, IsPreconnected (ψ ⁻¹' st.place u)ᶜ := fun u => by
    rw [← hψ.isInducing.isPreconnected_image, ← preimage_compl, image_preimage_eq_inter_range,
      inter_comm, ← Set.sdiff_eq, hrange]
    exact st.isPreconnected_diff_place hD hpat rfl hcell u
  have : Fintype F := Fintype.ofFinite F
  have hall : ∀ S : Finset F, IsPreconnected (⋃ u ∈ S, ψ ⁻¹' st.place u)ᶜ := by
    intro S
    induction S using Finset.induction with
    | empty =>
      have := preconnectedSpace_S2
      simpa using isPreconnected_univ (α := S2)
    | insert u S hu ih =>
      rw [Finset.set_biUnion_insert]
      refine isPreconnected_of_forall_pair fun x hx y hy => ?_
      rw [compl_union] at hx hy
      refine ⟨connectedComponentIn (ψ ⁻¹' st.place u ∪ ⋃ v ∈ S, ψ ⁻¹' st.place v)ᶜ x,
        connectedComponentIn_subset _ _, mem_connectedComponentIn (by rwa [compl_union]), ?_,
        isPreconnected_connectedComponentIn⟩
      refine mem_connectedComponentIn_compl_union ((hplace u).preimage hψ.continuous)
        (isClosed_biUnion_finset fun v _ => (hplace v).preimage hψ.continuous) ?_
        ((hone u).subset_connectedComponentIn hx.1 subset_rfl hy.1)
        (ih.subset_connectedComponentIn hx.2 subset_rfl hy.2)
      rw [disjoint_iff_inter_eq_empty.1 (disjoint_left.2 fun z hz hz' => by
        obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.1 hz'
        exact disjoint_left.1 (st.disjoint_place u v fun e => hu (e ▸ hv)) hz hzv)]
      exact isPreconnected_empty
  -- the ends and parametrisations of the arcs
  let fst' : D.edgeSet → F := fun ε => ε.1.out.1
  let lst' : D.edgeSet → F := fun ε => ε.1.out.2
  have hends : ∀ ε : D.edgeSet, s(fst' ε, lst' ε) = ε.1 := fun ε => Quot.out_eq _
  have hadj : ∀ ε, D.Adj (fst' ε) (lst' ε) := fun ε =>
    (SimpleGraph.mem_edgeSet D).1 ((hends ε).symm ▸ ε.2)
  choose f hf hinj hr h0 h1 using fun ε => st.link_arc _ _ (hadj ε)
  have hmem : ∀ ε t, f ε t ∈ range ψ := fun ε t =>
    hlsub _ _ (hadj ε) (hr ε ▸ mem_range_self t)
  let g : D.edgeSet → ℝ → S2 := fun ε t => (hmem ε (projIcc 0 1 zero_le_one t)).choose
  have hg : ∀ ε t, ψ (g ε t) = f ε (projIcc 0 1 zero_le_one t) := fun ε t =>
    (hmem ε (projIcc 0 1 zero_le_one t)).choose_spec
  have hgc : ∀ ε, Continuous (g ε) := fun ε => by
    rw [hψ.isInducing.continuous_iff, show ψ ∘ g ε = f ε ∘ projIcc 0 1 zero_le_one from funext (hg ε)]
    exact (hf ε).comp continuous_projIcc
  have hgimg : ∀ ε, ψ '' (g ε '' Icc 0 1) = st.link (fst' ε) (lst' ε) := fun ε => by
    rw [← image_comp, ← hr ε]
    ext z
    constructor
    · rintro ⟨t, -, rfl⟩
      exact ⟨_, (hg ε t).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.2, (hg ε t).trans (by rw [projIcc_val])⟩
  have hin : ∀ ε, ∀ t ∈ Ioo (0 : ℝ) 1, ψ (g ε t) ∈ st.link (fst' ε) (lst' ε) \
      (st.place (fst' ε) ∪ st.place (lst' ε)) := by
    intro ε t ht
    rw [hg, projIcc_of_mem _ (Ioo_subset_Icc_self ht)]
    refine ⟨hr ε ▸ mem_range_self _, fun h => h.elim (fun h => ?_) fun h => ?_⟩
    · exact ht.1.ne' (congrArg Subtype.val ((Set.ext_iff.1 (h0 ε) _).1 h))
    · exact ht.2.ne (congrArg Subtype.val ((Set.ext_iff.1 (h1 ε) _).1 h))
  have hnot : ∀ ε v, ∀ t ∈ Ioo (0 : ℝ) 1, ψ (g ε t) ∉ st.place v := fun ε v t ht =>
    disjoint_left.1 (st.disjoint_link_place _ _ v (hadj ε)) (hin ε t ht)
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hne : (⋃ u, ψ ⁻¹' st.place u)ᶜ.Nonempty := by
    obtain ⟨a, b, c, d, hsq, -⟩ := hiso
    refine ⟨g ⟨s(a, b), hsq.1⟩ (1 / 2), fun h => ?_⟩
    obtain ⟨v, hv⟩ := mem_iUnion.1 h
    exact hnot _ v _ hhalf hv
  let A : SphereArcs.ArcSystem F D.edgeSet :=
    { piece := fun u => ψ ⁻¹' st.place u
      arc := g
      first := fst'
      last := lst'
      isClosed_piece := fun u => (hplace u).preimage hψ.continuous
      isPreconnected_piece := fun u => hψ.isInducing.isPreconnected_image.1
        ((himage u).symm ▸ st.isPreconnected_place u)
      piece_nonempty := fun u => by
        obtain ⟨z, hz⟩ := st.place_nonempty u
        obtain ⟨a, rfl⟩ := hplsub u hz
        exact ⟨a, hz⟩
      piece_disjoint := fun u v huv => (st.disjoint_place u v huv).preimage ψ
      isPreconnected_compl := by simpa using hall Finset.univ
      compl_nonempty := hne
      continuousOn_arc := fun ε => (hgc ε).continuousOn
      injOn_arc := fun ε t ht t' ht' h => by
        have := congrArg ψ h
        rw [hg, hg, projIcc_of_mem _ ht, projIcc_of_mem _ ht'] at this
        exact congrArg Subtype.val (hinj ε this)
      arc_zero := fun ε => by
        show ψ (g ε 0) ∈ st.place (fst' ε)
        rw [hg, projIcc_of_mem _ (left_mem_Icc.2 zero_le_one)]
        exact (Set.ext_iff.1 (h0 ε) _).2 rfl
      arc_one := fun ε => by
        show ψ (g ε 1) ∈ st.place (lst' ε)
        rw [hg, projIcc_of_mem _ (right_mem_Icc.2 zero_le_one)]
        exact (Set.ext_iff.1 (h1 ε) _).2 rfl
      arc_notMem := fun ε v t ht => hnot ε v t ht
      arc_ne := fun ε ε' hne t ht s hs h => by
        have hl : ψ (g ε' s) ∈ st.link (fst' ε') (lst' ε') :=
          hgimg ε' ▸ mem_image_of_mem ψ (mem_image_of_mem (g ε') hs)
        refine disjoint_left.1 (st.disjoint_link _ _ _ _ (hadj ε) (hadj ε')
          fun he => hne (Subtype.ext ((hends ε).symm.trans (he.trans (hends ε')))))
          (hin ε t ht) ⟨h ▸ hl, ?_⟩
        rw [← h] at *
        exact fun hu => hu.elim (hnot ε _ t ht) (hnot ε _ t ht) }
  refine patternEuler_eq_two_of_arcSystem hD A hends ?_
  have hcarrier : ψ '' A.carrier Finset.univ = web D st.place st.link univ := by
    rw [SphereArcs.ArcSystem.carrier, web, image_union, image_iUnion, image_iUnion₂]
    congr 1
    · simp only [A, himage, mem_univ, iUnion_true]
    · ext z
      simp only [A, hgimg, mem_iUnion, Finset.mem_univ, exists_prop, true_and, mem_univ]
      constructor
      · rintro ⟨ε, h⟩
        exact ⟨_, _, hadj ε, h⟩
      · rintro ⟨a, b, hab, h⟩
        refine ⟨⟨s(a, b), hab⟩, ?_⟩
        rcases Sym2.eq_iff.1 (hends ⟨s(a, b), hab⟩) with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rwa [ha, hb]
        · rwa [ha, hb, st.link_comm]
  have hset : ψ ⁻¹' (p ⁻¹' boundary 3 X \ web D st.place st.link univ) =
      (A.carrier Finset.univ)ᶜ := by
    ext a
    simp only [mem_preimage, mem_sdiff, mem_compl_iff, ← hcarrier,
      hψ.injective.mem_set_image, ← hrange, mem_range_self, true_and]
  have hregions : regions p D st.place st.link = image ψ '' A.regions Finset.univ := by
    rw [SphereArcs.ArcSystem.regions, regions, ← hset, ← image_comp]
    ext c
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨a, rfl⟩ : z ∈ range ψ := hrange ▸ hz.1
      exact ⟨a, hz, image_connectedComponentIn_preimage hψ.isEmbedding
        (sdiff_subset.trans hrange.ge) hz⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨ψ a, ha, (image_connectedComponentIn_preimage hψ.isEmbedding
        (sdiff_subset.trans hrange.ge) ha).symm⟩
  rw [← ncard_image_of_injective (A.regions Finset.univ) hψ.injective.image_injective,
    ← hregions, ← ncard_setOf_isCell D]
  have hoffweb : ∀ c ∈ regions p D st.place st.link, c ⊆ (web D st.place st.link univ)ᶜ := by
    rintro _ ⟨z, -, rfl⟩ y hy
    exact (connectedComponentIn_subset _ _ hy).2
  choose cellOf hcellOf hregOf using hcell
  refine ncard_congr cellOf hcellOf (fun c c' hc hc' he => ?_) fun s hs => ?_
  · exact (st.cell_region _ (hcellOf c hc)).unique ⟨hc, hregOf c hc⟩ ⟨hc', he ▸ hregOf c' hc'⟩
  · obtain ⟨c, ⟨hc, hreg⟩, -⟩ := st.cell_region s hs
    exact ⟨c, hc, (st.cell_subset (hoffweb c hc) (hregOf c hc) hreg).antisymm
      (st.cell_subset (hoffweb c hc) hreg (hregOf c hc))⟩

end Stage

end Manifold3.Pattern

end
