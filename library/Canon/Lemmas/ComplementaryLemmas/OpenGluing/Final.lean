/-
Matching last stages in the gluing of nodal surfaces present isomorphic surfaces.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.AnnulusHomeo
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Rims
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Transport

/-!
# The surfaces of matching stages

If two stages match, the surfaces that they present are isomorphic.  The pieces of the stages are
isomorphic, and the exceptional annuli are homeomorphic with the labels of their boundary circles.

## Main results

* `Presentation.iso`, `Matching.agree`: the presented surfaces are isomorphic.
-/

open Filter Function Set Topology
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas.GluingStage

open BorderedNodalSurface (specialPoints)

section Labels

variable {L : Type*} {F F' : Circle → L} {ζ : Circle} {l l' k k' : L}

/-- The labels on the two sides of a point are those that occur near it. -/
theorem pair_eq_setOf_frequently (ha : After F ζ l) (hb : Before F ζ l') :
    {l, l'} = {x | ∃ᶠ η in 𝓝[≠] ζ, F η = x} := by
  ext x
  constructor
  · rintro (rfl | rfl)
    · exact (tendsto_mul_exp ζ).frequently (Eventually.frequently ha)
    · exact (tendsto_mul_exp_neg ζ).frequently (Eventually.frequently hb)
  · intro hx
    have h : ∀ᶠ η in 𝓝[≠] ζ, (F η = l ∨ F η = l') = True :=
      eventually_of_sides (hb.mono fun t ht => eq_true (.inr ht))
        (ha.mono fun t ht => eq_true (.inl ht))
    obtain ⟨η, h1, h2⟩ := (hx.and_eventually h).exists
    exact (of_eq_true h2).imp h1.symm.trans h1.symm.trans

/-- A homeomorphism that keeps labels keeps the labels on the two sides of a point, perhaps
exchanged. -/
theorem pair_eq_of_finite {ψ : Circle ≃ₜ Circle} (h : {ζ | F' (ψ ζ) ≠ F ζ}.Finite)
    (ha : After F ζ l) (hb : Before F ζ l') (ha' : After F' (ψ ζ) k) (hb' : Before F' (ψ ζ) k') :
    ({l, l'} : Set L) = {k, k'} := by
  rw [pair_eq_setOf_frequently ha hb, pair_eq_setOf_frequently ha' hb', ← ψ.map_punctured_nhds_eq]
  ext x
  refine frequently_congr ?_
  filter_upwards [nhdsNE_le_cofinite ζ h.compl_mem_cofinite] with η hη
  rw [not_not.1 hη]

end Labels

variable {Λ : Type*} {α β γ : OpenClosedBoundary Λ} {S S' : BorderedNodalSurface α β}
  {T T' : BorderedNodalSurface β γ} {A : GluingStage S T} {B : GluingStage S' T'}
  {U V : BorderedNodalSurface α γ}

/-- The labels on the two sides of either branch of a node, if the node lies on one disc without
other special points. -/
theorem Listing.pair_eq (L : Listing A) {i : Fin S.holes ⊕ Fin T.holes} (hi : i ∈ A.loops)
    {x y : (Fin S.holes ⊕ Fin T.holes) × Circle} (hx : x ∈ A.special i) (hy : y ∈ A.special i)
    {l l' k k' : Λ} (ha : After (circleLabel S T i) x.2 l) (hb : Before (circleLabel S T i) x.2 l')
    (ha' : After (circleLabel S T i) y.2 k) (hb' : Before (circleLabel S T i) y.2 k') :
    ({l, l'} : Set Λ) = {k, k'} := by
  obtain ⟨n, hn⟩ := L.exists_loop hi
  obtain ⟨h1, u, rfl⟩ := (L.mem_special_iff i x).1 hx
  obtain ⟨h2, v, rfl⟩ := (L.mem_special_iff i y).1 hy
  obtain ⟨b, rfl⟩ := (hn u).1 h1
  obtain ⟨d, rfl⟩ := (hn v).1 h2
  have e1 := ha.unique (h1 ▸ L.after_point _)
  have e2 := hb.unique (h1 ▸ L.before_point _)
  have e3 := ha'.unique (h2 ▸ L.after_point _)
  have e4 := hb'.unique (h2 ▸ L.before_point _)
  have h3 := L.node_label n b
  have h4 := L.node_label n (!b)
  rw [Bool.not_not] at h4
  by_cases hbd : d = b
  · subst hbd
    rw [e1, e2, e3, e4]
  · rw [Bool.eq_not.2 hbd] at e3 e4
    rw [e1, e2, e3, e4, h3, h4, pair_comm]

/-- Two families with corresponding ranges have corresponding indices. -/
theorem exists_equiv_of_range_eq {I J Z W : Type*} {a : I → Z} {b : J → W} {g : Z → W}
    (ha : Injective a) (hb : Injective b) (hg : Injective g) (h : range b = g '' range a) :
    ∃ τ : I ≃ J, ∀ k, b (τ k) = g (a k) := by
  have h1 : ∀ k, g (a k) ∈ range b := fun k => h ▸ ⟨_, ⟨k, rfl⟩, rfl⟩
  choose t ht using h1
  refine ⟨Equiv.ofBijective t ⟨fun k k' hk => ha (hg ?_), fun l => ?_⟩, ht⟩
  · rw [← ht, ← ht, hk]
  · obtain ⟨_, ⟨k, rfl⟩, hk⟩ : b l ∈ g '' range a := h ▸ ⟨l, rfl⟩
    exact ⟨k, hb ((ht k).trans hk)⟩

theorem injective_node (U : BorderedNodalSurface α γ) :
    Injective fun k => s((U.node k).1, (U.node k).2) := fun k k' h => by
  rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
  · simpa using @U.injective_special (.inr (.inr (k, false))) (.inr (.inr (k', false))) h1
  · simpa using @U.injective_special (.inr (.inr (k, false))) (.inr (.inr (k', true))) h1

/-- The boundary circles of an exceptional annulus. -/
theorem mem_annulus_iff {i j : Fin U.holes} (h : U.IsExceptionalAnnulus i) (hj : j ≠ i)
    (hj' : U.coords.point j ∈ connectedComponent (U.coords.point i)) (k : Fin U.holes) :
    U.coords.point k ∈ connectedComponent (U.coords.point i) ↔ k = i ∨ k = j := by
  have h1 : ({i, j} : Set _) = {k | U.coords.point k ∈ connectedComponent (U.coords.point i)} := by
    refine eq_of_subset_of_ncard_le ?_ ?_
    · rintro _ (rfl | rfl)
      exacts [mem_connectedComponent, hj']
    · rw [ncard_pair hj.symm]
      exact h.2.1.le
  exact (Set.ext_iff.1 h1 k).symm

/-- The boundary circles of an exceptional annulus in the disjoint union. -/
theorem IsAnnular.spec {i : Fin S.holes ⊕ Fin T.holes} (h : IsAnnular S T i) :
    Surface.HasGenus (connectedComponent (centre S T i)) 0 ∧
      {j | centre S T j ∈ connectedComponent (centre S T i)}.ncard = 2 ∧
      ∀ j, centre S T j ∈ connectedComponent (centre S T i) →
        (∀ c, j ≠ .inr (T.closedOut c)) ∧ (nodal S T).special j = ∅ := by
  rcases i with i | i
  · refine ⟨(hasGenus_image .inl isClosed_range_inl _ 0).2 h.1, ?_, ?_⟩
    · refine Eq.trans (congrArg ncard (Set.ext ?_)) ((ncard_image_of_injective
        {j | S.coords.point j ∈ connectedComponent (S.coords.point i)} (Sum.inl_injective
          (β := Fin T.holes))).trans ((Nat.card_coe_set_eq _).symm.trans h.2.1))
      rintro (j | j)
      · rw [Sum.inl_injective.mem_set_image]
        exact apply_mem_connectedComponent .inl isClosed_range_inl _ _
      · refine iff_of_false (inr_notMem_connectedComponent_inl _ _) ?_
        rintro ⟨k, -, hk⟩
        exact Sum.inl_ne_inr hk
    · rintro (j | j) hj
      · have h1 := h.2.2 j ((apply_mem_connectedComponent .inl isClosed_range_inl _ _).1 hj)
        refine ⟨fun c => Sum.inl_ne_inr, ?_⟩
        rw [special_nodal_inl, image_eq_empty]
        refine eq_empty_of_forall_notMem ?_
        rintro _ ⟨h2, s, rfl⟩
        exact h1.2 s h2
      · exact absurd hj (inr_notMem_connectedComponent_inl _ _)
  · refine ⟨(hasGenus_image .inr isClosed_range_inr _ 0).2 h.1, ?_, ?_⟩
    · refine Eq.trans (congrArg ncard (Set.ext ?_)) ((ncard_image_of_injective
        {j | T.coords.point j ∈ connectedComponent (T.coords.point i)} (Sum.inr_injective
          (α := Fin S.holes))).trans ((Nat.card_coe_set_eq _).symm.trans h.2.1))
      rintro (j | j)
      · refine iff_of_false (inl_notMem_connectedComponent_inr _ _) ?_
        rintro ⟨k, -, hk⟩
        exact Sum.inr_ne_inl hk
      · rw [Sum.inr_injective.mem_set_image]
        exact apply_mem_connectedComponent .inr isClosed_range_inr _ _
    · rintro (j | j) hj
      · exact absurd hj (inl_notMem_connectedComponent_inr _ _)
      · have h1 := h.2.2 j ((apply_mem_connectedComponent .inr isClosed_range_inr _ _).1 hj)
        refine ⟨fun c hc => h1.1 ⟨c, (Sum.inr_injective hc).symm⟩, ?_⟩
        rw [special_nodal_inr, image_eq_empty]
        refine eq_empty_of_forall_notMem ?_
        rintro _ ⟨h2, s, rfl⟩
        exact h1.2 s h2

/-- The special points of a circle correspond. -/
theorem Matching.toFun_mem_special_iff (M : Matching A B) (L : Listing A)
    {i : Fin S.holes ⊕ Fin T.holes} (hi : i ∉ A.contracted) (ζ : Circle) :
    (M.σ i, M.ψ i ζ) ∈ B.special (M.σ i) ↔ (i, ζ) ∈ A.special i := by
  rw [M.special_eq L hi]
  refine ⟨?_, fun h => ⟨_, h, rfl⟩⟩
  rintro ⟨⟨j, η⟩, h1, h2⟩
  obtain rfl : j = i := h1.1
  obtain rfl : η = ζ := (M.ψ j).injective (Prod.ext_iff.1 h2).2
  exact h1

namespace Presentation

variable {e : U.carrier → S.carrier ⊕ T.carrier} {σ : Fin S.holes ⊕ Fin T.holes → Fin U.holes}
  {e' : V.carrier → S'.carrier ⊕ T'.carrier} {σ' : Fin S'.holes ⊕ Fin T'.holes → Fin V.holes}
  (P : Presentation A U e σ) (P' : Presentation B V e' σ') (M : Matching A B) (L : Listing A)
  (L' : Listing B)

include P in
/-- The labels of the presented surface are those of the two surfaces, except at a few points. -/
theorem finite_label_ne {i : Fin S.holes ⊕ Fin T.holes} (hi : i ∉ A.contracted)
    (hi' : i ∉ A.loops) : {ζ | U.label (σ i, ζ) ≠ circleLabel S T i ζ}.Finite := by
  obtain ⟨N⟩ := nonempty_listing_nodal (S := S) (T := T)
  have h1 : ((nodal S T).special i).Finite :=
    (finite_range N.point).subset fun p hp => ((N.mem_special_iff i p).1 hp).2
  refine (h1.preimage (Prod.mk_right_injective i).injOn).subset fun ζ hζ => ?_
  by_contra h
  exact hζ (P.label_eq i hi hi' ζ h)

include P P' M L L' in
/-- Surfaces presented by matching stages have the same labels. -/
theorem label_matching {i : Fin S.holes ⊕ Fin T.holes} (hi : i ∉ A.contracted)
    (hi' : i ∉ A.loops) (hA : ∀ c, .inr (T.closedOut c) ∉ A.contracted) {ζ : Circle}
    (hc : σ i ∉ range U.closedOut)
    (hζ : (σ i, ζ) ∉ range (specialPoints U.openIn U.openOut U.node)) :
    V.label (σ' (M.σ i), M.ψ i ζ) = U.label (σ i, ζ) := by
  have hMi := M.bijOn.mapsTo hi
  have hMi' : M.σ i ∉ B.loops := fun h => hi' ((M.mem_loops_iff L hi).1 h)
  have hic : ∀ c, i ≠ .inr (T.closedOut c) := by
    rintro c rfl
    exact hc ⟨c, (P.closed c).1⟩
  have h1 := U.label_locallyConstant (σ i) ζ hc hζ
  have h2 : ∀ᶠ η in 𝓝 (M.ψ i ζ), V.label (σ' (M.σ i), η) = V.label (σ' (M.σ i), M.ψ i ζ) := by
    refine V.label_locallyConstant _ _ ?_ fun h => hζ ?_
    · rintro ⟨c, h⟩
      rw [(P'.closed c).1, ← (M.closed c).1] at h
      exact hic c (M.bijOn.injOn hi (hA c) (P'.injOn (M.bijOn.mapsTo (hA c)) hMi h).symm)
    · rwa [P.mem_special_iff L hi hi', ← M.toFun_mem_special_iff L hi,
        ← P'.mem_special_iff L' hMi hMi']
  have h3 := (P'.finite_label_ne hMi hMi').preimage (M.ψ i).injective.injOn
  have h4 := nhdsNE_le_cofinite ζ
    (((P.finite_label_ne hi hi').union h3).union (M.label i hi hic)).compl_mem_cofinite
  have := (tendsto_mul_exp ζ).neBot
  obtain ⟨η, ⟨h5, h6⟩, h7⟩ := (((h1.and ((M.ψ i).continuous.continuousAt.eventually h2)).filter_mono
    nhdsWithin_le_nhds).and h4).exists
  simp only [mem_union, mem_preimage, mem_ofPred, not_or, not_not] at h7
  exact h6.symm.trans (h7.1.2.trans (h7.2.trans (h7.1.1.symm.trans h5)))

include P L in
/-- Exceptional annuli of the two surfaces are exceptional annuli of the presented surface. -/
theorem isExceptionalAnnulus {i : Fin S.holes ⊕ Fin T.holes} (hi : i ∉ A.contracted)
    (hA : ∀ c, .inr (T.closedOut c) ∉ A.contracted) (h : IsAnnular S T i) :
    U.IsExceptionalAnnulus (σ i) := by
  obtain ⟨h1, h2, h3⟩ := h.spec
  have hi' : i ∉ A.loops := fun hl => by
    have : {j | centre S T j ∈ connectedComponent (centre S T i)} ⊆ {i} := hl.1.2
    have := ncard_le_ncard this
    rw [h2, ncard_singleton] at this
    exact absurd this (by decide)
  have hj : ∀ j, centre S T j ∈ connectedComponent (centre S T i) → j ∉ A.contracted :=
    fun j hj hc => hi ((L.isDisc j hc).2 i
      (connectedComponent_eq hj ▸ mem_connectedComponent) ▸ hc)
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · rwa [← hasGenus_image P.isOpenEmbedding P.isClosed_range, P.point_eq i hi]
  · refine (Nat.card_coe_set_eq _).trans (Eq.trans ?_ ((P.injOn.mono hj).ncard_image.trans h2))
    congr 1
    ext k
    constructor
    · intro hk
      obtain ⟨j, -, -, rfl, h⟩ := P.exists_of_mem hi hi' hk
      exact ⟨j, h, rfl⟩
    · rintro ⟨j, h, rfl⟩
      exact (P.mem_component_iff hi (hj j h)).1 h
  · obtain ⟨j, hjc, -, rfl, h⟩ := P.exists_of_mem hi hi' hk
    constructor
    · rintro ⟨c, hc⟩
      rw [(P.closed c).1] at hc
      exact (h3 j h).1 c (P.injOn (hA c) hjc hc).symm
    · intro s hs
      obtain ⟨u, hu, hu'⟩ := (P.mem_range_specialPoints_iff L).1 ⟨s, rfl⟩
      rw [hu'] at hs
      obtain rfl := P.injOn (L.notMem_contracted u) hjc hs
      exact ((h3 _ h).2 ▸ L.mem_special u : L.point u ∈ (∅ : Set _)).elim

attribute [local instance] BorderedNodalSurface.compactSpace

include P P' M in
/-- The pieces of surfaces presented by matching stages are isomorphic. -/
theorem exists_pieceMap {i : Fin S.holes ⊕ Fin T.holes} (hi : i ∉ A.contracted)
    (hi' : i ∉ A.loops) (hMi' : M.σ i ∉ B.loops) : ∃ Φ Ψ,
      PieceMap (¬ IsAnnular S T i) (piece U.coords (σ i)) (piece V.coords (σ' (M.σ i))) Φ Ψ ∧
      ∀ j ∉ A.contracted, centre S T j ∈ connectedComponent (centre S T i) → ∀ ζ,
        Φ (U.coords.boundaryParam (σ j) ζ) = V.coords.boundaryParam (σ' (M.σ j)) (M.ψ j ζ) := by
  obtain ⟨Φ, Ψ, hm, hΦ⟩ := M.exists_map i hi
  have hMi := M.bijOn.mapsTo hi
  have : Nonempty U.carrier := ⟨U.coords.point (σ i)⟩
  have : Nonempty V.carrier := ⟨V.coords.point (σ' (M.σ i))⟩
  have h1 := PieceMap.of_isOpenEmbedding (h := ¬ IsAnnular S T i) P.mdifferentiable
    P.isOpenEmbedding (piece U.coords (σ i))
  have h2 := (PieceMap.of_isOpenEmbedding (h := ¬ IsAnnular S T i) P'.mdifferentiable
    P'.isOpenEmbedding (piece V.coords (σ' (M.σ i)))).symm
  rw [P.image_piece_eq hi hi'] at h1
  rw [P'.image_piece_eq hMi hMi'] at h2
  refine ⟨_, _, h2.comp (hm.comp h1), fun j hj hji ζ => ?_⟩
  change invFun e' (Φ (e _)) = _
  rw [P.rim_eq j hj, (hΦ j hji).2, ← P'.rim_eq _ (M.bijOn.mapsTo hj)]
  exact leftInverse_invFun P'.isOpenEmbedding.injective _

include P P' M L L' in
/-- The exceptional annuli of surfaces presented by matching stages are homeomorphic, with their
labels. -/
theorem exists_annulusMap {i : Fin S.holes ⊕ Fin T.holes} (hi : i ∈ A.loops)
    (hic : i ∉ A.contracted) : ∃ Φ Ψ,
      PieceMap False (piece U.coords (σ i)) (piece V.coords (σ' (M.σ i))) Φ Ψ ∧
      ∀ j, U.coords.point j ∈ connectedComponent (U.coords.point (σ i)) →
        ∃ (k : Fin V.holes) (ψ : Circle ≃ₜ Circle), (∀ ζ, V.label (k, ψ ζ) = U.label (j, ζ)) ∧
          ∀ ζ, Φ (U.coords.boundaryParam j ζ) = V.coords.boundaryParam k (ψ ζ) := by
  have hMi := (M.mem_loops_iff L hic).2 hi
  obtain ⟨hU, q, r, j, hqr, rfl, hj, hj', l, l', ha, hb, hl⟩ := P.loop i hi
  obtain ⟨hV, q', r', k, hqr', hq', hk, hk', m, m', ha', hb', hm⟩ := P'.loop _ hMi
  have hpair : ({l, l'} : Set Λ) = {m, m'} := by
    have hq := mem_special_of_mem_node hqr (Sym2.mem_mk_left q r)
    have h1 : M.toFun q ∈ B.special (M.σ q.1) := (M.toFun_mem_special_iff L hic q.2).2 hq
    have h2 : q' ∈ B.special (M.σ q.1) :=
      hq' ▸ mem_special_of_mem_node hqr' (Sym2.mem_mk_left q' r')
    obtain ⟨-, u, hu⟩ := (L'.mem_special_iff _ _).1 h1
    have h3 := L'.after_point u
    have h4 := L'.before_point u
    rw [hu] at h3 h4
    have hfin := M.label q.1 hic fun c h => L.closedOut_notMem_loops c (h ▸ hi)
    exact (pair_eq_of_finite hfin ha hb h3 h4).trans (L'.pair_eq hMi h1 h2 h3 h4 ha' hb')
  have hUj := mem_annulus_iff hU hj hj'
  have hVk := mem_annulus_iff hV hk hk'
  rcases Set.pair_eq_pair_iff.1 hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨Φ, Ψ, ψ₁, ψ₂, h1, h2, h3, h4, h5, h6⟩ :=
      exists_annulusHomeo hj.symm hk.symm hU.1 hV.1 hUj hVk
    refine ⟨Φ, Ψ, ⟨h1, h2, h3, h4, False.elim⟩, fun a ha => ?_⟩
    rcases (hUj a).1 ha with rfl | rfl
    · exact ⟨_, ψ₁, fun ζ => (hm _).1.trans (hl _).1.symm, h5⟩
    · exact ⟨_, ψ₂, fun ζ => (hm _).2.trans (hl _).2.symm, h6⟩
  · have hcc := connectedComponent_eq hk'
    obtain ⟨Φ, Ψ, ψ₁, ψ₂, h1, h2, h3, h4, h5, h6⟩ :=
      exists_annulusHomeo (c := U.coords) (c' := V.coords) hj.symm hk hU.1 (hcc ▸ hV.1) hUj
        fun a => by rw [← hcc, hVk, or_comm]
    rw [show piece V.coords k = piece V.coords (σ' (M.σ q.1)) from
      congrArg (· ∩ V.coords.surface) hcc.symm] at h1 h2 h4
    refine ⟨Φ, Ψ, ⟨h1, h2, h3, h4, False.elim⟩, fun a ha => ?_⟩
    rcases (hUj a).1 ha with rfl | rfl
    · exact ⟨_, ψ₁, fun ζ => (hm _).2.trans (hl _).1.symm, h5⟩
    · exact ⟨_, ψ₂, fun ζ => (hm _).1.trans (hl _).2.symm, h6⟩

include P in
/-- Every component of the presented surface has a circle of the stage. -/
theorem exists_circle (k : Fin U.holes) : ∃ i ∉ A.contracted,
    connectedComponent (U.coords.point (σ i)) = connectedComponent (U.coords.point k) := by
  by_cases h : k ∈ σ '' A.contractedᶜ
  · obtain ⟨i, hi, rfl⟩ := h
    exact ⟨i, hi, rfl⟩
  · obtain ⟨i, -, h1⟩ := P.other k h
    have hi : i ∉ A.contracted :=
      P.notMem_contracted (U.coords.point k) (connectedComponent_eq h1 ▸ mem_connectedComponent)
    exact ⟨i, hi, connectedComponent_eq ((P.apply_mem_iff hi _).1 h1)⟩

include P P' M L in
/-- The nodes of surfaces presented by matching stages correspond. -/
theorem node_matching {f : Fin U.holes × Circle → Fin V.holes × Circle} (hf : ∀ i ∉ A.contracted,
    i ∉ A.loops → ∀ ζ, f (σ i, ζ) = (σ' (M.σ i), M.ψ i ζ)) :
    range (fun k => s((V.node k).1, (V.node k).2)) =
      Sym2.map f '' range fun k => s((U.node k).1, (U.node k).2) := by
  have hnode : {z ∈ B.node | ∀ p ∈ z, p.1 ∉ B.loops} =
      Sym2.map M.toFun '' {z ∈ A.node | ∀ p ∈ z, p.1 ∉ A.loops} := by
    have h1 : ∀ z ∈ A.node, ∀ p ∈ z, (M.toFun p).1 ∈ B.loops ↔ p.1 ∈ A.loops := fun z hz p hp =>
      M.mem_loops_iff L (L.notMem_contracted_of_mem_node hz hp)
    ext z
    constructor
    · rintro ⟨hz, hz'⟩
      rw [M.node] at hz
      obtain ⟨z, hz, rfl⟩ := hz
      exact ⟨z, ⟨hz, fun p hp h => hz' _ (Sym2.mem_map.2 ⟨p, hp, rfl⟩) ((h1 z hz p hp).2 h)⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
      refine ⟨M.node ▸ ⟨z, hz, rfl⟩, fun p hp h => ?_⟩
      obtain ⟨p, hp', rfl⟩ := Sym2.mem_map.1 hp
      exact hz' p hp' ((h1 z hz p hp').1 h)
  rw [P'.node_eq, P.node_eq, hnode, image_image, image_image]
  refine image_congr fun z hz => ?_
  rw [Sym2.map_map, Sym2.map_map]
  exact Sym2.map_congr fun p hp => (hf p.1 (L.notMem_contracted_of_mem_node hz.1 hp)
    (hz.2 p hp) p.2).symm

include P P' M L L' in
/-- The pieces of surfaces presented by matching stages correspond, with their labels. -/
theorem exists_map (hA : ∀ c, .inr (T.closedOut c) ∉ A.contracted) {i : Fin S.holes ⊕ Fin T.holes}
    (hi : i ∉ A.contracted) : ∃ Φ Ψ, PieceMap (¬ U.IsExceptionalAnnulus (σ i))
      (piece U.coords (σ i)) (piece V.coords (σ' (M.σ i))) Φ Ψ ∧
      ∀ k, U.coords.point k ∈ connectedComponent (U.coords.point (σ i)) →
        ∃ (l : Fin V.holes) (ψ : Circle ≃ₜ Circle),
          ((∀ j ∉ A.contracted, j ∉ A.loops → σ j = k → l = σ' (M.σ j) ∧ ψ = M.ψ j) ∧
            ∀ ζ, k ∉ range U.closedOut → (k, ζ) ∉ range (specialPoints U.openIn U.openOut U.node) →
              V.label (l, ψ ζ) = U.label (k, ζ)) ∧
          ∀ ζ, Φ (U.coords.boundaryParam k ζ) = V.coords.boundaryParam l (ψ ζ) := by
  by_cases hl : i ∈ A.loops
  · obtain ⟨Φ, Ψ, hm, hΦ⟩ := P.exists_annulusMap P' M L L' hl hi
    refine ⟨Φ, Ψ, hm.mono fun h => h (P.loop i hl).1, fun k hk => ?_⟩
    obtain ⟨l, ψ, h1, h2⟩ := hΦ k hk
    refine ⟨l, ψ, ⟨?_, fun ζ _ _ => h1 ζ⟩, h2⟩
    rintro j hj hj' rfl
    exact absurd (hl.1.2 j ((P.mem_component_iff hi hj).2 hk) ▸ hl) hj'
  · have hMl : M.σ i ∉ B.loops := fun h => hl ((M.mem_loops_iff L hi).1 h)
    obtain ⟨Φ, Ψ, hm, hΦ⟩ := P.exists_pieceMap P' M hi hl hMl
    refine ⟨Φ, Ψ, hm.mono fun h h' => h (P.isExceptionalAnnulus L hi hA h'), fun k hk => ?_⟩
    obtain ⟨j, hj, hj', rfl, hji⟩ := P.exists_of_mem hi hl hk
    refine ⟨_, M.ψ j, ⟨fun j' h1 _ h2 => ?_, fun ζ h1 h2 =>
      P.label_matching P' M L L' hj hj' hA h1 h2⟩, hΦ j hj hji⟩
    rw [P.injOn h1 hj h2]
    exact ⟨rfl, rfl⟩

include P P' M L L' in
/-- **Surfaces presented by matching stages are isomorphic.** -/
theorem iso (hA : ∀ c, .inr (T.closedOut c) ∉ A.contracted) : U.Iso V := by
  choose ι hι hιc using P.exists_circle
  have hM := fun i (hi : i ∉ A.contracted) => M.bijOn.mapsTo hi
  have hκ : ∀ i ∉ A.contracted, ∀ j ∉ A.contracted,
      (connectedComponent (V.coords.point (σ' (M.σ i))) =
        connectedComponent (V.coords.point (σ' (M.σ j))) ↔
      connectedComponent (U.coords.point (σ i)) = connectedComponent (U.coords.point (σ j))) :=
    fun i hi j hj => by
      rw [connectedComponent_eq_iff_mem, connectedComponent_eq_iff_mem,
        ← P'.mem_component_iff (hM j hj) (hM i hi), M.mem_component_iff L.isDisc hj hi,
        P.mem_component_iff hj hi]
  have H := fun k => P.exists_map P' M L L' hA (hι k)
  have hpiece : ∀ k, piece U.coords (σ (ι k)) = piece U.coords k := fun k =>
    congrArg (· ∩ U.coords.surface) (hιc k)
  have hexc : ∀ k, U.IsExceptionalAnnulus (σ (ι k)) ↔ U.IsExceptionalAnnulus k := fun k =>
    ⟨fun h => isExceptionalAnnulus_of_mem h (hιc k).symm,
      fun h => isExceptionalAnnulus_of_mem h (hιc k)⟩
  simp only [hpiece, hιc, hexc] at H
  obtain ⟨Φ, Ψ, s, ψ, h1, h2, h3, h4, h5, h6⟩ := exists_assembled U.coords V.coords
    (fun x => (exists_free_hole U x).imp fun _ h => h.2)
    (fun x => (exists_free_hole V x).imp fun _ h => h.2) _ _ _ (fun i j => by
      rw [← connectedComponent_eq_iff_mem, hκ _ (hι i) _ (hι j), hιc, hιc,
        connectedComponent_eq_iff_mem]) (fun k => by
      obtain ⟨i', hi', h'⟩ := P'.exists_circle k
      obtain ⟨i, hi, rfl⟩ := M.bijOn.surjOn hi'
      refine ⟨σ i, connectedComponent_eq_iff_mem.1 (h'.symm.trans ?_)⟩
      exact (hκ i hi _ (hι _)).2 (hιc _).symm) H
  have hs : ∀ i ∉ A.contracted, i ∉ A.loops → ∀ ζ, (s (σ i), ψ (σ i) ζ) =
      (σ' (M.σ i), M.ψ i ζ) := fun i hi hi' ζ => by
    obtain ⟨e1, e2⟩ := (h6 (σ i)).1.1 i hi hi' rfl
    rw [e1, e2]
  have hf : Injective fun p : Fin U.holes × Circle => (s p.1, ψ p.1 p.2) := by
    rintro ⟨i, ζ⟩ ⟨j, η⟩ h
    obtain rfl := s.injective (Prod.ext_iff.1 h).1
    exact Prod.ext rfl ((ψ i).injective (Prod.ext_iff.1 h).2)
  obtain ⟨τ, hτ⟩ := exists_equiv_of_range_eq (injective_node U) (injective_node V)
    (Sym2.map.injective hf) (P.node_matching P' M L hs)
  refine ⟨Φ, Ψ, s, ψ, τ, h1, h2, h3, h4, ?_, fun i => (h6 i).2, fun k => ?_, fun c => ?_,
    fun o => ?_, fun o => ?_, fun p => (h6 p.1).1.2 p.2⟩
  · simpa only [not_not] using h5
  · rcases Sym2.eq_iff.1 (hτ k) with ⟨e1, e2⟩ | ⟨e1, e2⟩
    exacts [.inl (Prod.ext e1 e2), .inr (Prod.ext e1 e2)]
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hs _ (hA c) (L.closedOut_notMem_loops c) (T.closedMark c))
    rw [(P'.closed c).1, (P'.closed c).2, (P.closed c).1, (P.closed c).2, ← (M.closed c).1,
      (M.closed c).2]
    exact ⟨e1.symm, e2.symm⟩
  · rw [P'.openIn_eq, P.openIn_eq, M.openIn, L.openIn_eq]
    exact (hs _ (L.notMem_contracted _) (L.notMem_loops_inl _) _).symm
  · rw [P'.openOut_eq, P.openOut_eq, M.openOut, L.openOut_eq]
    exact (hs _ (L.notMem_contracted _) (L.notMem_loops_inl _) _).symm

end Presentation

/-- **Matching stages present isomorphic surfaces.** -/
theorem Matching.agree (M : Matching A B) (hA : Relation.ReflTransGen Contracts (nodal S T) A)
    (hB : Relation.ReflTransGen Contracts (nodal S' T') B) : Agree A B := fun U V hU hV => by
  obtain ⟨e, σ, P⟩ := hU.exists_presentation
  obtain ⟨e', σ', P'⟩ := hV.exists_presentation
  obtain ⟨L⟩ := nonempty_listing hA
  obtain ⟨L'⟩ := nonempty_listing hB
  exact Quot.sound (P.iso P' M L L' fun c hc => (contracted_aux hA).1 _ hc c rfl)

end ComplementaryLemmas.GluingStage
