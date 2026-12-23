/-
Drawn networks in larger discs.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Agreement.Linking
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Agreement.Point

/-!
# The discs of a drawing may be enlarged

In a larger disc around one of the small discs, in which the net is still a star, the ribbon
through a point outside the small disc runs inside the larger one to the rim of the small one.  So
the ribbons start and end in the larger discs as they do in the small ones.

## Main results

* `DefectTQFT.FRS.IsDrawnAlong.resize`: the discs may be enlarged.
-/

open CategoryTheory MonoidalCategory Set Filter Metric
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT

/-- In a compact connected set, the part of a point outside an open set reaches a closed set
around it. -/
theorem Net.exists_mem_connectedComponentIn_sdiff {X : Type*} [TopologicalSpace X] [T2Space X]
    {A O K : Set X} (hA : IsCompact A) (hAp : IsPreconnected A) (hO : IsOpen O) (hK : IsClosed K)
    (hOK : O ⊆ K) {x y : X} (hx : x ∈ A \ O) (hy : y ∈ A ∩ O) :
    ∃ p ∈ connectedComponentIn (A \ O) x, p ∈ K := by
  by_contra hno
  push Not at hno
  have hF : IsCompact (A \ O) := hA.diff hO
  have : CompactSpace ↥(A \ O) := isCompact_iff_compactSpace.1 hF
  set x' : ↥(A \ O) := ⟨x, hx⟩ with hx'
  obtain ⟨Z, hZ, hxZ, hZK⟩ : ∃ Z : Set ↥(A \ O), IsClopen Z ∧ x' ∈ Z ∧
      ∀ a ∈ Z, (a : X) ∉ K := by
    have H1 := (hK.preimage (continuous_subtype_val :
      Continuous ((↑) : ↥(A \ O) → X))).isCompact.inter_iInter_nonempty
        (fun s : { s : Set ↥(A \ O) // IsClopen s ∧ x' ∈ s } => (s : Set ↥(A \ O)))
        fun s => s.2.1.1
    rw [← not_disjoint_iff_nonempty_inter, imp_not_comm, not_forall] at H1
    obtain ⟨si, H2⟩ := H1 (by
      rw [← connectedComponent_eq_iInter_isClopen, disjoint_left]
      refine fun a ha hac => hno a ?_ ha
      rw [connectedComponentIn_eq_image hx]
      exact ⟨a, hac, rfl⟩)
    exact ⟨⋂ s ∈ si, (s : Set ↥(A \ O)), isClopen_biInter_finset fun s _ => s.2.1,
      mem_iInter₂.2 fun s _ => s.2.2, fun a ha ha' => H2 ⟨a, ha', ha⟩⟩
  have hZc : IsClosed (((↑) : ↥(A \ O) → X) '' Z) :=
    (hZ.1.isCompact.image continuous_subtype_val).isClosed
  have hRc : IsClosed (((↑) : ↥(A \ O) → X) '' Zᶜ ∪ A ∩ K) :=
    (hZ.compl.1.isCompact.image continuous_subtype_val).isClosed.union (hA.isClosed.inter hK)
  have hdis : ∀ z, z ∉ A ∩ (((↑) : ↥(A \ O) → X) '' Z ∩
      (((↑) : ↥(A \ O) → X) '' Zᶜ ∪ A ∩ K)) := by
    rintro z ⟨-, ⟨a, ha, rfl⟩, ⟨b, hb, e⟩ | hb⟩
    · exact hb (by rwa [show b = a from Subtype.ext e])
    · exact hZK a ha hb.2
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hAp _ _ hZc hRc
    (fun z hz => by
      by_cases hzO : z ∈ O
      · exact Or.inr (Or.inr ⟨hz, hOK hzO⟩)
      · by_cases h : (⟨z, hz, hzO⟩ : ↥(A \ O)) ∈ Z
        exacts [Or.inl ⟨_, h, rfl⟩, Or.inr (Or.inl ⟨_, h, rfl⟩)])
    (eq_empty_of_forall_notMem hdis) with h | h
  · obtain ⟨a, -, rfl⟩ := h hy.1
    exact a.2.2 hy.2
  · rcases h hx.1 with ⟨a, ha, e⟩ | h'
    · exact ha (by rwa [show a = x' from Subtype.ext e])
    · exact hZK x' hxZ h'.2

/-- A star has points in the open disc as near as wished to each of its points on the rim. -/
theorem Net.IsStar.mem_closure_openPart {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {n : ℕ} {G : Set X} {D : Net.Disc X}
    {θ : Fin n → ℝ → ℝ} (h : Net.IsStar G D θ) {p : X} (hp : p ∈ G ∩ D.rim) :
    p ∈ closure (G ∩ D.openPart) := by
  by_contra hne
  have hR : IsClosed (closure (G ∩ D.openPart) ∪ (G ∩ D.rim) \ {p}) :=
    isClosed_closure.union (h.finite_inter_rim.subset sdiff_subset).isClosed
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 h.isConnected_inter_carrier.isPreconnected
    {p} _ isClosed_singleton hR
    (fun z hz => by
      rcases D.openPart_union_rim.symm ▸ hz.2 with ho | hr
      · exact Or.inr (Or.inl (subset_closure ⟨hz.1, ho⟩))
      · by_cases e : z = p
        exacts [Or.inl e, Or.inr (Or.inr ⟨⟨hz.1, hr⟩, e⟩)])
    (eq_empty_of_forall_notMem fun z hz => by
      obtain ⟨-, hzp, hz'⟩ := hz
      obtain rfl : z = p := hzp
      exact hz'.elim hne fun hh => hh.2 rfl) with h' | h'
  · have e := h' ⟨h.centrePt_mem, D.openPart_subset_carrier D.centrePt_mem_openPart⟩
    rw [mem_singleton_iff] at e
    exact (mem_ball.1 D.centrePt_mem_openPart.2).ne (mem_sphere.1 (e ▸ hp.2).2)
  · exact (h' ⟨hp.1, D.rim_subset_carrier hp.2⟩).elim hne fun hh => hh.2 rfl

namespace FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {P : Model D} {G V E : Set X.carrier} {disc : X.carrier → Net.Disc X.carrier} {K : Network X}

namespace IsDrawnAlong

/-- Along a connected part of the net off the discs one ribbon passes all points, during the
times between. -/
theorem exists_time_of_isPreconnected (hK : IsDrawnAlong P G V E disc K) {S : Set X.carrier}
    (hS : IsPreconnected S) (hSG : S ⊆ G) (hoff : ∀ z ∈ S, ∀ q ∈ V ∪ E, z ∉ (disc q).openPart)
    {x p : X.carrier} (hx : x ∈ S) (hp : p ∈ S) {r : Fin K.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (he : (K.strand r s).1 = P.push x) :
    ∃ u ∈ Icc (0 : ℝ) 1, (K.strand r u).1 = P.push p ∧
      ∀ v ∈ uIcc s u, ∃ z ∈ S, (K.strand r v).1 = P.push z := by
  have hex : ∀ z ∈ S, ∃ ρ, ∃ t ∈ Icc (0 : ℝ) 1, (K.strand ρ t).1 = P.push z := fun z hz => by
    obtain ⟨ρ, t, ht, e⟩ := hK.exists_strand_of_off (hoff z hz) (hSG hz)
    exact ⟨ρ, t, Ioo_subset_Icc_self ht, e⟩
  have : Nonempty (Fin K.graph.ribbons) := ⟨r⟩
  choose! ρ τ hτ hρ using hex
  have huniq : ∀ z ∈ S, ∀ ρ', ∀ t ∈ Icc (0 : ℝ) 1, (K.strand ρ' t).1 = P.push z →
      ρ' = ρ z ∧ t = τ z := fun z hz ρ' t ht e => by
    have hr := (hK.eventually_mem_reach_of_off (hoff z hz)).self_of_nhds
    exact K.strand_injective ρ' (ρ z) t ht (τ z) (hτ z hz) (Prod.ext (e.trans (hρ z hz).symm)
      ((hK.planar.slice ρ' t ht (by rw [e]; exact hr)).trans
        (hK.planar.slice (ρ z) (τ z) (hτ z hz) (by rw [hρ z hz]; exact hr)).symm))
  have hloc : ∀ z ∈ S, ∀ η > 0, ∀ᶠ z' in 𝓝[S] z, ρ z' = ρ z ∧
      τ z' ∈ Ioo (τ z - η) (τ z + η) := fun z hz η hη => by
    filter_upwards [nhdsWithin_le_nhds (P.continuous_push.continuousAt.preimage_mem_nhds
      (hK.eventually_eq_strand (hoff z hz) (hτ z hz) (hρ z hz) hη)), self_mem_nhdsWithin]
      with z' hz' hz'S using hz' (ρ z') (τ z') (hτ z' hz'S) (hρ z' hz'S)
  have hcont : ContinuousOn τ S := fun z hz => by
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro η hη
    filter_upwards [hloc z hz η hη] with z' hz'
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hz'.2.1, hz'.2.2]
  let _ : TopologicalSpace (Fin K.graph.ribbons) := ⊥
  have : DiscreteTopology (Fin K.graph.ribbons) := ⟨rfl⟩
  have hconst : ∀ z ∈ S, ρ z = ρ x := fun z hz => hS.constant (fun z hz => by
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
    exact (hloc z hz 1 one_pos).mono fun _ h => h.1) hz hx
  obtain ⟨rfl, rfl⟩ := huniq x hx r s hs he
  refine ⟨τ p, hτ p hp, hconst p hp ▸ hρ p hp, fun v hv => ?_⟩
  obtain ⟨z, hz, rfl⟩ := (hS.image τ hcont).ordConnected.uIcc_subset (mem_image_of_mem τ hx)
    (mem_image_of_mem τ hp) hv
  exact ⟨z, hz, hconst z hz ▸ hρ z hz⟩

variable (hK : IsDrawnAlong P G V E disc K) {q : X.carrier} (hq : q ∈ V ∪ E)
  {W : Net.Disc X.carrier} {n : ℕ} {θ : Fin n → ℝ → ℝ} (hW : Net.IsStar G W θ)
  (hsub : (disc q).carrier ⊆ W.openPart)
  (hsep : ∀ q' ∈ V ∪ E, q' ≠ q → Disjoint (disc q').carrier W.carrier)
include hK hq hW hsub hsep

/-- The ribbon through a point of the larger disc outside the small one reaches the rim of the
small one without leaving the larger one. -/
theorem exists_time_to_rim {x : X.carrier} (hx : x ∈ W.carrier) (hxo : x ∉ (disc q).openPart)
    {r : Fin K.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (he : (K.strand r s).1 = P.push x) :
    ∃ u ∈ Icc (0 : ℝ) 1, ∃ p ∈ (disc q).rim, (K.strand r u).1 = P.push p ∧
      ∀ v ∈ uIcc s u, ∃ z ∈ W.carrier,
        (x ∈ W.openPart → z ∈ W.openPart) ∧ (K.strand r v).1 = P.push z := by
  have hoff : ∀ z ∈ W.carrier, z ∉ (disc q).openPart → ∀ q' ∈ V ∪ E, z ∉ (disc q').openPart :=
    fun z hz hzo q' hq' h => by
      rcases eq_or_ne q' q with rfl | e
      exacts [hzo h, disjoint_left.1 (hsep q' hq' e) ((disc q').openPart_subset_carrier h) hz]
  have hxG : x ∈ G := (hK.eventually_trace_iff (hoff x hx hxo)).self_of_nhds.1
    (Or.inr (mem_iUnion.2 ⟨r, s, hs, he⟩))
  obtain ⟨y₀, hy₀, hmax⟩ := (disc q).isCompact_carrier.exists_isMaxOn
    ⟨q, (disc q).openPart_subset_carrier (hK.mem_openPart hq)⟩
    ((continuous_id.dist continuous_const).comp_continuousOn
      (W.continuousOn_coord.mono (hsub.trans W.openPart_subset_carrier)) :
      ContinuousOn (fun y => dist (W.coord y) W.centre) (disc q).carrier)
  set R := max (max (dist (W.coord x) W.centre) (dist (W.coord y₀) W.centre)) (W.radius / 2)
    with hR
  have hRpos : 0 < R := lt_of_lt_of_le (half_pos W.radius_pos) (le_max_right _ _)
  have hRle : R ≤ W.radius := max_le (max_le (mem_closedBall.1 hx.2)
    (mem_closedBall.1 (W.openPart_subset_carrier (hsub hy₀)).2)) (half_le_self W.radius_pos.le)
  set A := G ∩ (W.shrink R hRpos hRle).carrier with hA
  have hAc : IsCompact A := (W.shrink R hRpos hRle).isCompact_carrier.inter_left hK.isClosed_net
  have hin : ∀ z ∈ (disc q).carrier, z ∈ (W.shrink R hRpos hRle).carrier := fun z hz =>
    ⟨(hsub hz).1, mem_closedBall.2 ((hmax hz).trans ((le_max_right _ _).trans (le_max_left _ _)))⟩
  have hxA : x ∈ A := ⟨hxG, hx.1, mem_closedBall.2 ((le_max_left _ _).trans (le_max_left _ _))⟩
  obtain ⟨p, hpS, hpd⟩ := Net.exists_mem_connectedComponentIn_sdiff hAc
    (hW.shrink hRpos hRle).isConnected_inter_carrier.isPreconnected (disc q).isOpen_openPart
    (disc q).isClosed_carrier (disc q).openPart_subset_carrier ⟨hxA, hxo⟩ (y := q)
    ⟨⟨hq.elim (fun h => hK.division.subset h) fun h => hK.division.subset' h,
      hin q ((disc q).openPart_subset_carrier (hK.mem_openPart hq))⟩, hK.mem_openPart hq⟩
  have hSW : ∀ z ∈ connectedComponentIn (A \ (disc q).openPart) x, z ∈ G ∧ z ∈ W.carrier ∧
      z ∉ (disc q).openPart ∧ (x ∈ W.openPart → z ∈ W.openPart) := fun z hz => by
    obtain ⟨⟨hzG, hzR⟩, hzo⟩ := connectedComponentIn_subset _ _ hz
    refine ⟨hzG, W.carrier_shrink_subset hRpos hRle hzR, hzo, fun hxW => ⟨hzR.1, ?_⟩⟩
    refine mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hzR.2) ?_)
    exact max_lt (max_lt (mem_ball.1 hxW.2) (mem_ball.1 (hsub hy₀).2)) (half_lt_self W.radius_pos)
  obtain ⟨u, hu, hup, huv⟩ := hK.exists_time_of_isPreconnected
    isPreconnected_connectedComponentIn (fun z hz => (hSW z hz).1)
    (fun z hz => hoff z (hSW z hz).2.1 (hSW z hz).2.2.1)
    (mem_connectedComponentIn ⟨hxA, hxo⟩) hpS hs he
  refine ⟨u, hu, p, ((disc q).openPart_union_rim.symm ▸ hpd).resolve_left (hSW p hpS).2.2.1, hup,
    fun v hv => ?_⟩
  obtain ⟨z, hz, e⟩ := huv v hv
  exact ⟨z, (hSW z hz).2.1, (hSW z hz).2.2.2, e⟩

/-- In the larger disc the ribbons of `A` start, as in the small one. -/
theorem starts_of_enlarge (hqV : q ∈ V) {r : Fin K.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hA : K.colouring.ribbon r = A)
    (hin : (K.strand r s).1 ∈ P.push '' (W.carrier \ P.zones))
    (hdepth : 1 < P.depth (K.strand r s).1) :
    ∀ s' ∈ Icc (0 : ℝ) 1, s' ≤ s → (K.strand r s').1 ∈ P.reach W.carrier := by
  intro s' hs' hle
  obtain ⟨x, ⟨hx, hxz⟩, he⟩ := hin
  have hmono : P.reach (disc q).carrier ⊆ P.reach W.carrier :=
    P.reach_mono (hsub.trans W.openPart_subset_carrier)
  by_cases hxo : x ∈ (disc q).openPart
  · exact hmono (hK.starts q hqV r s hs hA
      ⟨x, ⟨(disc q).openPart_subset_carrier hxo, hxz⟩, he⟩ hdepth s' hs' hle)
  obtain ⟨u, hu, p, hp, hup, huv⟩ :=
    hK.exists_time_to_rim hq hW hsub hsep hx hxo hs he.symm
  have hzp : p ∉ P.zones := hK.notMem_zones hq hp
  by_cases hsu : s' ≤ u
  · refine hmono (hK.starts q hqV r u hu hA
      (hup ▸ mem_image_of_mem _ ⟨(disc q).rim_subset_carrier hp, hzp⟩) ?_ s' hs' hsu)
    rw [hup]
    refine lt_of_le_of_ne (P.one_le_depth_push p) fun e => hdepth.ne ?_
    obtain ⟨hm, -⟩ := hK.planar.line r u hu (by rw [hup]; exact P.push_mem_reach_iff.2 hzp)
      (by rw [hup]; exact e.symm)
    exact (hK.module_line r hm s hs).symm
  · obtain ⟨z, hz, -, e⟩ := huv s' (mem_uIcc.2 (Or.inr ⟨le_of_not_ge hsu, hle⟩))
    exact e ▸ P.push_mem_reach_iff.2 hz

/-- In the larger disc the ribbons end, as in the small one. -/
theorem ends_of_enlarge (hqE : q ∈ E) {r : Fin K.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hin : (K.strand r s).1 ∈ P.push '' W.carrier) :
    ∀ s' ∈ Icc (0 : ℝ) 1, s ≤ s' → (K.strand r s').1 ∈ P.push '' W.carrier := by
  intro s' hs' hle
  obtain ⟨x, hx, he⟩ := hin
  have hmono : P.push '' (disc q).carrier ⊆ P.push '' W.carrier :=
    image_mono (hsub.trans W.openPart_subset_carrier)
  by_cases hxo : x ∈ (disc q).openPart
  · exact hmono (hK.ends q hqE r s hs ⟨x, (disc q).openPart_subset_carrier hxo, he⟩ s' hs' hle)
  obtain ⟨u, hu, p, hp, hup, huv⟩ :=
    hK.exists_time_to_rim hq hW hsub hsep hx hxo hs he.symm
  by_cases hsu : u ≤ s'
  · exact hmono (hK.ends q hqE r u hu
      (hup ▸ mem_image_of_mem _ ((disc q).rim_subset_carrier hp)) s' hs' hsu)
  · obtain ⟨z, hz, -, e⟩ := huv s' (mem_uIcc.2 (Or.inl ⟨hle, le_of_not_ge hsu⟩))
    exact ⟨z, hz, e.symm⟩

/-- Each ribbon is outside the larger disc during one interval at most. -/
theorem interval_of_enlarge (r : Fin K.graph.ribbons) :
    OrdConnected {s ∈ Icc (0 : ℝ) 1 | (K.strand r s).1 ∉ P.reach W.openPart} := by
  refine ⟨fun a ha b hb m hm => ⟨⟨ha.1.1.trans hm.1, hm.2.trans hb.1.2⟩, fun hin => ?_⟩⟩
  have hmI : m ∈ Icc (0 : ℝ) 1 := ⟨ha.1.1.trans hm.1, hm.2.trans hb.1.2⟩
  have hmono : P.reach (disc q).openPart ⊆ P.reach W.openPart :=
    P.reach_mono ((disc q).openPart_subset_carrier.trans hsub)
  have hold : ∀ v ∈ Icc a b, (K.strand r v).1 ∉ P.reach (disc q).openPart := fun v hv =>
    ((hK.interval q hq r).out ⟨ha.1, fun h => ha.2 (hmono h)⟩ ⟨hb.1, fun h => hb.2 (hmono h)⟩
      hv).2
  rcases hin with ⟨x, hx, he⟩ | ⟨h1, h2, h3⟩
  · obtain ⟨u, hu, p, hp, hup, huv⟩ := hK.exists_time_to_rim hq hW hsub hsep
      (W.openPart_subset_carrier hx)
      (fun h => hold m hm (he ▸ P.push_mem_reach_iff.2 h)) hmI he.symm
    have hseg : ∀ v ∈ uIcc m u, (K.strand r v).1 ∈ P.reach W.openPart := fun v hv => by
      obtain ⟨z, -, hzo, e⟩ := huv v hv
      exact e ▸ P.push_mem_reach_iff.2 (hzo hx)
    have hau : a < u := lt_of_not_ge fun h => ha.2 (hseg a (mem_uIcc.2 (Or.inr ⟨h, hm.1⟩)))
    have hub : u < b := lt_of_not_ge fun h => hb.2 (hseg b (mem_uIcc.2 (Or.inl ⟨hm.2, h⟩)))
    -- just after touching the rim the ribbon is inside
    have hpoff : ∀ q' ∈ V ∪ E, p ∉ (disc q').openPart := fun q' hq' h => by
      rcases eq_or_ne q' q with rfl | e
      · exact (mem_ball.1 h.2).ne (mem_sphere.1 hp.2)
      · exact disjoint_left.1 (hK.apart q' hq' q hq e) ((disc q').openPart_subset_carrier h)
          ((disc q).rim_subset_carrier hp)
    have hpG : p ∈ G := (hK.eventually_trace_iff hpoff).self_of_nhds.1
      (Or.inr (mem_iUnion.2 ⟨r, u, hu, hup⟩))
    have hev : ∀ᶠ z in 𝓝 p, (P.push z ∈ K.trace ↔ z ∈ G) ∧
        (∀ c, P.push z ∉ K.plaque c '' RibbonGraphB.unitSquare) ∧
        ∀ ρ, ∀ v ∈ Icc (0 : ℝ) 1, (K.strand ρ v).1 = P.push z →
          ρ = r ∧ v ∈ Ioo (u - min (u - a) (b - u)) (u + min (u - a) (b - u)) :=
      (hK.eventually_trace_iff hpoff).and (P.continuous_push.continuousAt.preimage_mem_nhds
        ((eventually_all.2 fun c => ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
          (K.plaque_contMDiffOn c).continuousOn).isClosed.isOpen_compl.mem_nhds
            (hK.push_notMem_plaque_of_off hpoff c)).and
          (hK.eventually_eq_strand hpoff hu hup
            (lt_min (sub_pos.2 hau) (sub_pos.2 hub)))))
    obtain ⟨k, θ', hstar⟩ := hK.star q hq
    obtain ⟨z, ⟨hiff, hnc, hstr⟩, hzG, hzo⟩ :=
      mem_closure_iff_nhds.1 (hstar.mem_closure_openPart ⟨hpG, hp⟩) _ hev
    rcases hiff.2 hzG with h | h
    · obtain ⟨c, hc⟩ := mem_iUnion.1 h
      exact hnc c hc
    · obtain ⟨ρ, v, hv, e⟩ := mem_iUnion.1 h
      replace e : (K.strand ρ v).1 = P.push z := e
      obtain ⟨rfl, hv'⟩ := hstr ρ v hv e
      have hd₁ := min_le_left (u - a) (b - u)
      have hd₂ := min_le_right (u - a) (b - u)
      exact hold v ⟨by linarith [hv'.1], by linarith [hv'.2]⟩
        (e ▸ P.push_mem_reach_iff.2 hzo)
  · obtain ⟨i, -, hi⟩ := hK.strand_leg hmI h1 h2
    refine hold m hm (Or.inr ⟨h1, h2, ?_⟩)
    rcases eq_or_ne (X.bdryPt i) q with e | e
    · rw [hi, e]
      exact hK.mem_openPart hq
    · exact absurd (W.openPart_subset_carrier h3) fun h => disjoint_left.1
        (hsep _ (hK.bdryPt_mem_union i) e)
        ((disc _).openPart_subset_carrier (hK.mem_openPart (hK.bdryPt_mem_union i))) (hi ▸ h)

end IsDrawnAlong

/-- **The discs may be enlarged** as long as they keep the properties of discs of a drawing. -/
theorem IsDrawnAlong.resize (hK : IsDrawnAlong P G V E disc K)
    (disc₁ : X.carrier → Net.Disc X.carrier)
    (hsub : ∀ q ∈ V ∪ E, (disc q).carrier ⊆ (disc₁ q).openPart ∨ disc₁ q = disc q)
    (hcentre : ∀ q ∈ V ∪ E, (disc₁ q).centrePt = q)
    (hstar : ∀ q ∈ V ∪ E, ∃ (n : ℕ) (θ : Fin n → ℝ → ℝ), Net.IsStar G (disc₁ q) θ)
    (hapart : ∀ q ∈ V ∪ E, ∀ q' ∈ V ∪ E, q ≠ q' →
      Disjoint (disc₁ q).carrier (disc₁ q').carrier)
    (hcuts : ∀ q ∈ V ∪ E, Net.CutsCleanly ∅ G (disc₁ q))
    (hmarks : ∀ q ∈ V ∪ E, markSet X ∩ (disc₁ q).carrier ⊆ {q})
    (hinner : ∀ q ∈ V ∪ E, q ∈ (𝓡∂ 2).interior X.carrier →
      (disc₁ q).carrier ⊆ (𝓡∂ 2).interior X.carrier)
    (hchart : ∀ b, (disc₁ (X.bulkPt b)).chart = (P.zone b).chart ∧
      (disc₁ (X.bulkPt b)).centre = (P.zone b).centre)
    (hrest : ∀ b, ∀ x ∈ (disc₁ (X.bulkPt b)).carrier, P.push x = x)
    (hcut : ∀ b, ∃ t : ℝ → ℝ,
      ContDiffOn ℝ ∞ t (Icc (P.zone b).radius (disc₁ (X.bulkPt b)).radius) ∧
      ∀ ρ ∈ Icc (P.zone b).radius (disc₁ (X.bulkPt b)).radius,
        P.push ((P.zone b).coord.symm (Net.polar (P.zone b).centre ρ (t ρ))) ∉ K.trace ∧
          (P.zone b).coord.symm (Net.polar (P.zone b).centre ρ (t ρ)) ∉ G) :
    IsDrawnAlong P G V E disc₁ K := by
  have hoo : ∀ q ∈ V ∪ E, (disc q).openPart ⊆ (disc₁ q).openPart := fun q hq =>
    (hsub q hq).elim (fun h => (disc q).openPart_subset_carrier.trans h) fun h => h ▸ Subset.rfl
  have hcc : ∀ q ∈ V ∪ E, (disc q).carrier ⊆ (disc₁ q).carrier := fun q hq =>
    (hsub q hq).elim (fun h => h.trans (disc₁ q).openPart_subset_carrier) fun h => h ▸ Subset.rfl
  have hsep : ∀ q ∈ V ∪ E, ∀ q' ∈ V ∪ E, q' ≠ q →
      Disjoint (disc q').carrier (disc₁ q).carrier := fun q hq q' hq' e =>
    (hapart q' hq' q hq e).mono_left (hcc q' hq')
  exact
    { division := hK.division
      centre := hcentre
      star := hstar
      apart := hapart
      cuts := hcuts
      marks_centre := hmarks
      inner := hinner
      zone_subset := fun b => (hK.zone_subset b).trans (hoo _ (hK.bulkPt_mem_union b))
      zone_chart := hchart
      zone_rest := hrest
      zone_exit := hK.zone_exit
      zone_cut := hcut
      fragment := hK.fragment
      column := hK.column
      agree := hK.agree
      planar := hK.planar
      coupon_in_disc := fun c hc => by
        obtain ⟨q, hq, h⟩ := hK.coupon_in_disc c hc
        exact ⟨q, hq, h.trans (P.reach_mono (hoo q hq))⟩
      trace_eq := fun x hx => hK.trace_eq x fun h => hx <| by
        obtain ⟨q, hq, h⟩ := mem_iUnion₂.1 h
        exact mem_biUnion hq (hoo q hq h)
      trace_near := fun q hq x hx => by
        rcases hsub q hq with h | h
        · refine hK.eventually_trace_iff fun q' hq' hx' => ?_
          rcases eq_or_ne q' q with rfl | e
          · exact (mem_ball.1 (h ((disc q').openPart_subset_carrier hx')).2).ne
              (mem_sphere.1 hx.2)
          · exact disjoint_left.1 (hsep q hq q' hq' e)
              ((disc q').openPart_subset_carrier hx') ((disc₁ q).rim_subset_carrier hx)
        · exact hK.trace_near q hq x (h ▸ hx)
      outer := fun x h1 h2 hx => (hK.outer x h1 h2 hx).imp id fun ⟨q, hq, h⟩ =>
        ⟨q, hq, P.reach_mono (hoo q hq) h⟩
      covered := hK.covered
      connected := fun q hq => by
        rcases hsub q hq with h | h
        · have hc : IsPreconnected (P.push ⁻¹' K.trace ∩ ((disc₁ q).carrier \ P.zones)) := by
            rw [← inter_sdiff_assoc]
            refine hK.isPreconnected_outside_zones _ (fun q' hq' => ?_) ?_
            · rcases eq_or_ne q' q with rfl | e
              exacts [Or.inl h, Or.inr (hsep q hq q' hq' e)]
            · obtain ⟨n, θ, hs⟩ := hstar q hq
              exact hs.isConnected_inter_carrier.isPreconnected
          have := hc.image P.push P.continuous_push.continuousOn
          rwa [image_preimage_inter] at this
        · rw [h]
          exact hK.connected q hq
      starts := fun q hqV r s hs hA hin hd => by
        obtain ⟨n, θ, hst⟩ := hstar q (Or.inl hqV)
        rcases hsub q (Or.inl hqV) with h | h
        · exact hK.starts_of_enlarge (Or.inl hqV) hst h (hsep q (Or.inl hqV)) hqV hs hA hin hd
        · rw [h] at hin ⊢
          exact hK.starts q hqV r s hs hA hin hd
      ends := fun q hqE r s hs hin => by
        obtain ⟨n, θ, hst⟩ := hstar q (Or.inr hqE)
        rcases hsub q (Or.inr hqE) with h | h
        · exact hK.ends_of_enlarge (Or.inr hqE) hst h (hsep q (Or.inr hqE)) hqE hs hin
        · rw [h] at hin ⊢
          exact hK.ends q hqE r s hs hin
      interval := fun q hq r => by
        obtain ⟨n, θ, hst⟩ := hstar q hq
        rcases hsub q hq with h | h
        · exact hK.interval_of_enlarge hq hst h (hsep q hq) r
        · rw [h]
          exact hK.interval q hq r
      free_end := hK.free_end
      module_forward := hK.module_forward
      leg_line := hK.leg_line
      leg_depth := hK.leg_depth
      leg := hK.leg
      field := hK.field
      module_line := hK.module_line }

end FRS

end DefectTQFT

end
