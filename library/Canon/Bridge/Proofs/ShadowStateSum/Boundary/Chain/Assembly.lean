/-
The figure of a tree of blocks.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Chain.BlockTree

/-!
# The figure of a tree of blocks

A tree of blocks has a figure: the balls are glued leaf by leaf along the discs of the joints.  A
pair of balls with that figure on both spheres is cut into one pair for each block, two of which
meet only over the node of their joint.

## Main results

* `Canon.ShadowRow.BlockTree.exists_assembly`: the figure and the places of the balls;
* `Canon.ShadowRow.BlockTree.IsAssembly.exists_cut`: the pairs of the blocks;
* `Canon.ShadowRow.BlockTree.IsAssembly.toBall_join_iff`: what two of them have over a joint.
-/

open Set Metric Function Topology

noncomputable section

namespace Canon.ShadowRow

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The part of a joined band on the first surface is a half of it. -/
theorem Joint.joinedBand_left {X₁ X₂ X N₁ B₁ N₂ B₂ : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] [TopologicalSpace X] {F₁ : RibbonFigure X₁ N₁ B₁}
    {F₂ : RibbonFigure X₂ N₂ B₂} {J : Joint F₁.ends F₂.ends} {g₁ : X₁ → X} {g₂ : X₂ → X} {e : B₁}
    (h : ∃ b, F₁.ends e b = J.node₁) {p : ℝ × ℝ} (hp : p ∈ bandDomain) :
    g₁ (F₁.band e p) = J.joinedBand g₁ g₂ e
      (bandPlace (cond (J.endAt₁ e) 0 (1 / 2)) (cond (J.endAt₁ e) (1 / 2) 1) false p) := by
  obtain ⟨⟨h₀, h₁⟩, -⟩ := hp
  rw [Joint.joinedBand_of_mem h, comp_apply]
  cases hr : J.endAt₁ e <;> simp only [bandTurn, bandPlace, bandFlip_false, cond_false, cond_true,
    Bool.not_false, Bool.not_true]
  · rw [bandConcat_of_le _ _ (by simp; linarith), Joint.leftPart, hr]
    simp only [bandTurn, Bool.not_false, cond_true]
    congr 2
    exact Prod.ext (by simp; ring) rfl
  · rw [bandConcat_of_le _ _ (by simp; linarith), Joint.leftPart, hr]
    simp only [bandTurn, Bool.not_true, cond_false]
    congr 2
    exact Prod.ext (by simp) rfl

/-- The part of a joined band on the second surface is the other half. -/
theorem Joint.joinedBand_right {X₁ X₂ X N₁ B₁ N₂ B₂ : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] [TopologicalSpace X] {F₁ : RibbonFigure X₁ N₁ B₁}
    {F₂ : RibbonFigure X₂ N₂ B₂} {J : Joint F₁.ends F₂.ends} {g₁ : X₁ → X} {g₂ : X₂ → X}
    (hg : IsCircleGluing (F₁.node J.node₁) (F₂.node J.node₂) g₁ g₂) (hJ : J.IsMatched) {e : B₁}
    (h : ∃ b, F₁.ends e b = J.node₁) :
    ∃ lo hi : ℝ, lo ≠ hi ∧ lo ∈ Icc (0 : ℝ) 1 ∧ hi ∈ Icc (0 : ℝ) 1 ∧ ∀ q ∈ bandDomain,
      g₂ (F₂.band (J.partner e) q) =
        J.joinedBand g₁ g₂ e (bandPlace lo hi (J.turned e) q) := by
  set c₁ := J.endAt₁ e with hc₁
  set c₂ := J.endAt₂ (J.partner e) with hc₂
  refine ⟨cond c₁ (cond c₂ 1 (1 / 2)) (cond c₂ 0 (1 / 2)),
    cond c₁ (cond c₂ (1 / 2) 1) (cond c₂ (1 / 2) 0), ?_, ?_, ?_, fun q hq => ?_⟩
  · cases c₁ <;> cases c₂ <;> norm_num
  · cases c₁ <;> cases c₂ <;> norm_num
  · cases c₁ <;> cases c₂ <;> norm_num
  set x := bandFlip (J.turned e) (bandTurn c₂ q) with hx
  have hxd : x ∈ bandDomain := bandFlip_mem (bandTurn_mem hq)
  have hx' : ((x.1 + 1) / 2, x.2) ∈ bandDomain :=
    ⟨⟨by linarith [hxd.1.1], by linarith [hxd.1.2]⟩, hxd.2⟩
  have e1 : bandTurn (!c₁) ((x.1 + 1) / 2, x.2) =
      bandPlace (cond c₁ (cond c₂ 1 (1 / 2)) (cond c₂ 0 (1 / 2)))
        (cond c₁ (cond c₂ (1 / 2) 1) (cond c₂ (1 / 2) 0)) (J.turned e) q := by
    clear_value x
    subst hx
    clear_value c₁ c₂
    cases c₁ <;> cases c₂ <;> cases J.turned e <;>
      exact Prod.ext (by simp [bandTurn, bandPlace, bandFlip]; ring)
        (by simp [bandTurn, bandPlace, bandFlip])
  rw [← e1, Joint.joinedBand_of_mem h, comp_apply, ← hc₁, bandTurn_bandTurn,
    bandConcat_of_ge (fun a => Joint.parts_agree hg hJ h) hx'
      (show 1 / 2 ≤ (x.1 + 1) / 2 by linarith [hxd.1.1]), Joint.rightPart, ← hc₂]
  congr 2
  rw [show (2 * ((x.1 + 1) / 2) - 1, x.2) = x from Prod.ext (by ring) rfl, hx]
  simp

namespace BlockTree

variable {ι : Type} {Node Band : ι → Type} {G : ∀ i, RibbonFigure TwoSphere (Node i) (Band i)}
  {T : BlockTree G}

/-- A root alone. -/
theorem exists_assembly_root {N B : Type} {outer : N → Σ k, Node k}
    {label : (Σ k, Band k) → B} (hN : BijOn outer univ (T.outerNodes {T.root}))
    (hB : BijOn label (T.topBands {T.root}) univ) :
    ∃ F piece, T.IsAssembly {T.root} outer label F piece := by
  have hout : ∀ x : Σ k, Node k, x.1 = T.root → x ∈ T.outerNodes {T.root} := fun x hx =>
    ⟨Finset.mem_singleton.2 hx, fun ⟨i, hi, h, _⟩ => h (Finset.mem_singleton.1 hi)⟩
  have htop : ∀ e, (⟨T.root, e⟩ : Σ k, Band k) ∈ T.topBands {T.root} :=
    fun e => ⟨Finset.mem_singleton_self _, fun h => absurd rfl h⟩
  choose fN _ hfN using fun k : Node T.root => hN.surjOn (hout ⟨T.root, k⟩ rfl)
  have hfNb : Bijective fN := by
    refine ⟨fun k k' h => ?_, fun n => ?_⟩
    · have := (hfN k).symm.trans ((congrArg outer h).trans (hfN k'))
      exact eq_of_heq (Sigma.mk.inj this).2
    · rcases h : outer n with ⟨i, k⟩
      have hi := (hN.mapsTo (mem_univ n)).1
      rw [h, Finset.mem_singleton] at hi
      dsimp only at hi
      subst hi
      exact ⟨k, hN.injOn (mem_univ _) (mem_univ _) ((hfN k).trans h.symm)⟩
  have hfBb : Bijective fun e => label ⟨T.root, e⟩ := by
    refine ⟨fun e e' h => ?_, fun β => ?_⟩
    · exact eq_of_heq (Sigma.mk.inj (hB.injOn (htop e) (htop e') h)).2
    · obtain ⟨⟨i, e⟩, hx, rfl⟩ := hB.surjOn (mem_univ β)
      obtain rfl : i = T.root := Finset.mem_singleton.1 hx.1
      exact ⟨e, rfl⟩
  let eN := (Equiv.ofBijective fN hfNb).symm
  let eB := (Equiv.ofBijective _ hfBb).symm
  have hs : ∀ {i}, i ∈ ({T.root} : Finset ι) → i = T.root := fun h => Finset.mem_singleton.1 h
  refine ⟨(G T.root).relabel eN eB, fun _ => id, ⟨fun n => hN.mapsTo (mem_univ n), ?_,
    fun β h => T.ends_ne _ _ (eN.symm.injective h), fun _ _ => continuousOn_id,
    fun _ _ => injOn_id _, by simp, fun i hi j hj h => absurd ((hs hi).trans (hs hj).symm) h,
    fun k hk h => absurd (hs hk) h, fun i hi x _ => ?_, fun n z _ => ?_, ?_, fun β p hp => ?_,
    fun i hi x _ => ?_⟩⟩
  · rw [RibbonFigure.free_relabel]
    exact T.isClosed_free _
  · exact ⟨fun h => ⟨h, fun k ⟨j, hj, hr, _⟩ => absurd (hs hj) hr⟩, fun h => h.1⟩
  · obtain ⟨k, rfl⟩ := hfNb.2 n
    rw [hfN]
    simp [nodeMap, eN]
  · rintro ⟨i, e⟩ hi
    obtain rfl : i = T.root := hs hi
    exact ⟨0, 1, false, zero_ne_one, ⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩,
      fun p _ => by simp [eB]⟩
  · obtain ⟨e, rfl⟩ := hfBb.2 β
    exact ⟨⟨T.root, e⟩, Finset.mem_singleton_self _, rfl, p, hp, by simp [eB]⟩
  · obtain rfl : i = T.root := hs hi
    rw [RibbonFigure.free_relabel]
    rfl

/-- One block more, put on at a leaf. -/
theorem IsAssembly.exists_extend [∀ i, Nonempty (Band i)] [DecidableEq ι] {S : Finset ι}
    (hS : T.IsRooted S) {i : ι} (hiS : i ∉ S) (hi : i ≠ T.root) (hpar : T.parent i ∈ S)
    {N N' B B' : Type} {outer : N → Σ k, Node k} {outer' : N' → Σ k, Node k}
    {label : (Σ k, Band k) → B} {label' : (Σ k, Band k) → B'} {val : B' → B}
    (hN : BijOn outer univ (T.outerNodes (insert i S)))
    (hN' : BijOn outer' univ (T.outerNodes S))
    (hB : BijOn label (T.topBands (insert i S)) univ) (hval : Injective val)
    (hrange : range val = label '' T.topBands S)
    (hlab : ∀ x : Σ k, Band k, x.1 ∈ S → val (label' x) = label x)
    (hlabel : T.IsPathLabel (insert i S) label)
    {F' : RibbonFigure TwoSphere N' B'} {piece' : ι → E3 → E3}
    (hA : T.IsAssembly S outer' label' F' piece') :
    ∃ F piece, T.IsAssembly (insert i S) outer label F piece := by
  classical
  have hnoChild : ∀ k ∈ insert i S, ∀ h : k ≠ T.root, T.parent k ≠ i := fun k hk h e => by
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact (T.rank_parent k h).ne (congrArg T.rank e)
    · exact hiS (e ▸ hS.2 k hk h)
  have hUp : T.upNode hi ∈ T.outerNodes S := by
    refine ⟨hpar, ?_⟩
    rintro ⟨k, hk, h, e | e⟩
    exacts [hiS (T.upNode_inj i k hi h e ▸ hk), T.upNode_ne i k hi h e]
  obtain ⟨n₁, -, hn₁⟩ := hN'.surjOn hUp
  have hn₁z : ∀ z ∈ closedBall (0 : ℂ) 1,
      piece' (T.parent i) (nodeMap (G := G) (T.upNode hi) z) = F'.node n₁ z := fun z hz => by
    rw [← hA.node_eq n₁ z hz, hn₁]
    rfl
  set J₀ := T.joint i hi with hJ₀
  -- the bands that go on to the new block
  have hends : ∀ β, (∃ c, F'.ends β c = n₁) ↔
      ∃ e, (∃ b, (G (T.parent i)).ends e b = J₀.node₁) ∧ label' ⟨_, e⟩ = β := fun β => by
    rw [hA.exists_ends_eq_iff, hn₁]
    rfl
  have hinj : ∀ {e f b b'}, (G (T.parent i)).ends e b = J₀.node₁ →
      (G (T.parent i)).ends f b' = J₀.node₁ → label' ⟨_, e⟩ = label' ⟨_, f⟩ → e = f := by
    have key : ∀ {x : Σ k, Node k}, x = outer' n₁ → ∀ {e f b b'}, (G x.1).ends e b = x.2 →
        (G x.1).ends f b' = x.2 → label' ⟨_, e⟩ = label' ⟨_, f⟩ → e = f := by
      rintro _ rfl e f b b' he hf hl
      exact hA.label_inj he hf hl
    intro e f b b' he hf hl
    exact key (x := T.upNode hi) hn₁.symm he hf hl
  have hne₁ : ∀ β c, F'.ends β c = n₁ → F'.ends β (!c) ≠ n₁ := fun β c h h' => by
    cases c
    exacts [hA.ends_ne β (h.trans h'.symm), hA.ends_ne β (h'.trans h.symm)]
  have hne₂ : ∀ f b, (G i).ends f b = J₀.node₂ → (G i).ends f (!b) ≠ J₀.node₂ := J₀.one_end₂
  let seg : B' → Band (T.parent i) := fun β =>
    if h : ∃ e, (∃ b, (G (T.parent i)).ends e b = J₀.node₁) ∧ label' ⟨_, e⟩ = β then h.choose
    else Classical.arbitrary _
  have hseg : ∀ β, (∃ c, F'.ends β c = n₁) →
      (∃ b, (G (T.parent i)).ends (seg β) b = J₀.node₁) ∧ label' ⟨_, seg β⟩ = β := fun β h => by
    simp only [seg, dif_pos ((hends β).1 h)]
    exact ((hends β).1 h).choose_spec
  choose lo hi' σ hlohi hlo hhi hplace using
    fun e => hA.band_eq ⟨T.parent i, e⟩ hpar
  dsimp only at hplace
  let J : Joint F'.ends (G i).ends :=
    { node₁ := n₁
      node₂ := J₀.node₂
      partner := fun β => J₀.partner (seg β)
      turned := fun β => xor (σ (seg β)) (J₀.turned (seg β))
      one_end₁ := hne₁
      one_end₂ := hne₂
      bijOn_partner := by
        refine ⟨fun β h => J₀.bijOn_partner.mapsTo (hseg β h).1, fun β h β' h' e => ?_,
          fun f hf => ?_⟩
        · rw [← (hseg β h).2, J₀.bijOn_partner.injOn (hseg β h).1 (hseg β' h').1 e, (hseg β' h').2]
        · obtain ⟨e, ⟨b, he⟩, rfl⟩ := J₀.bijOn_partner.surjOn hf
          have h := (hends _).2 ⟨e, ⟨b, he⟩, rfl⟩
          refine ⟨_, h, congrArg J₀.partner ?_⟩
          obtain ⟨⟨b', hb'⟩, hl⟩ := hseg _ h
          exact hinj hb' he hl }
  have hmatch : J.IsMatched := fun β hβ a ha => by
    obtain ⟨⟨b, hb⟩, hl⟩ := hseg β hβ
    set e := seg β
    obtain ⟨c, hc, hcn⟩ : ∃ c, lo e + (hi' e - lo e) * endTime b = endTime c ∧
        F'.ends β c = n₁ := by
      have key : ∀ {x : Σ k, Node k}, x = outer' n₁ → ∀ (f : Band x.1) {b},
          (G x.1).ends f b = x.2 → ∀ {l r s}, l ∈ Icc (0 : ℝ) 1 → r ∈ Icc (0 : ℝ) 1 →
          (∀ p ∈ bandDomain, piece' x.1 ((G x.1).band f p) =
            F'.band (label' ⟨_, f⟩) (bandPlace l r s p)) →
          ∃ c, l + (r - l) * endTime b = endTime c ∧ F'.ends (label' ⟨_, f⟩) c = n₁ := by
        rintro _ rfl f b hf l r s hl hr hp
        exact hA.place_end hf hl hr hp
      rw [← hl]
      exact key (x := T.upNode hi) hn₁.symm e hb (hlo e) (hhi e) (hplace e)
    have hm : (bandFlip (σ e) (0, a)).2 ∈ Icc (-1 : ℝ) 1 :=
      (bandFlip_mem ⟨⟨le_rfl, zero_le_one⟩, ha⟩).2
    obtain ⟨w, hw, h₁, h₂⟩ := T.isMatched i hi e ⟨b, hb⟩ _ hm
    refine ⟨w, hw, Subtype.ext ?_, ?_⟩
    · rw [← hn₁z w (sphere_subset_closedBall hw), nodeMap, upNode, ← h₁, ← hJ₀, J₀.endAt₁_eq hb,
        hplace e (endTime b, (bandFlip (σ e) (0, a)).2) ⟨endTime_mem b, hm⟩, hl,
        J.endAt₁_eq hcn]
      congr 2
      exact Prod.ext hc.symm (by cases σ e <;> simp [bandPlace, bandFlip])
    · rw [← h₂, ← hJ₀]
      congr 1
      show bandFlip (xor (σ e) (J₀.turned e)) (endTime (J.endAt₂ (J₀.partner e)), a) = _
      rw [show J.endAt₂ (J₀.partner e) = J₀.endAt₂ (J₀.partner e) from rfl]
      cases σ e <;> cases J₀.turned e <;> simp [bandFlip]
  obtain ⟨g, hg⟩ := exists_isBallGluing (d := F'.node n₁) (d' := (G i).node J₀.node₂)
    ⟨F'.continuousOn_node n₁, F'.injOn_node n₁⟩
    ⟨(G i).continuousOn_node _, (G i).injOn_node _⟩
  have hcg : IsCircleGluing (F'.node J.node₁) ((G i).node J.node₂) (glueSphere (g false))
      (glueSphere (g true)) := hg.isCircleGluing
  set Fj := Joint.figure hcg hmatch with hFj
  -- the new names
  have hinS : ∀ x : Σ k, Node k, x ∈ T.outerNodes (insert i S) → x.1 ∈ S →
      ∃ n : N', n ≠ n₁ ∧ outer' n = x := fun x hx hxS => by
    obtain ⟨n, -, hn⟩ := hN'.surjOn (show x ∈ T.outerNodes S from
      ⟨hxS, fun ⟨k, hk, h, e⟩ => hx.2 ⟨k, Finset.mem_insert_of_mem hk, h, e⟩⟩)
    refine ⟨n, fun e => hx.2 ⟨i, Finset.mem_insert_self i S, hi, .inl ?_⟩, hn⟩
    rw [← hn, e, hn₁]
  have hnodes : ∀ ν : J.Nodes,
      Sum.elim (fun n => outer' n.1) (fun k => ⟨i, k.1⟩) ν ∈ T.outerNodes (insert i S) := by
    rintro (n | k)
    · obtain ⟨hnS, hn⟩ := hN'.mapsTo (mem_univ n.1)
      refine ⟨Finset.mem_insert_of_mem hnS, ?_⟩
      rintro ⟨j, hj, h, e⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · rcases e with e | e
        · exact n.2 (hN'.injOn (mem_univ _) (mem_univ _) (e.trans hn₁.symm))
        · simp only [Sum.elim_inl] at e
          rw [e] at hnS
          exact hiS hnS
      · exact hn ⟨j, hj, h, e⟩
    · refine ⟨Finset.mem_insert_self i S, ?_⟩
      rintro ⟨j, hj, h, e | e⟩
      · exact hnoChild j hj h (congrArg Sigma.fst e).symm
      · obtain rfl : i = j := congrArg Sigma.fst e
        exact k.2 (eq_of_heq (Sigma.mk.inj e).2)
  choose fN _ hfN using fun ν : J.Nodes => hN.surjOn (hnodes ν)
  have hfNb : Bijective fN := by
    refine ⟨fun ν ν' h => ?_, fun n => ?_⟩
    · have e := (hfN ν).symm.trans ((congrArg outer h).trans (hfN ν'))
      rcases ν with n | k <;> rcases ν' with n' | k' <;> simp only [Sum.elim_inl, Sum.elim_inr] at e
      · exact congrArg Sum.inl (Subtype.ext (hN'.injOn (mem_univ _) (mem_univ _) e))
      · have hm := (hN'.mapsTo (mem_univ n.1)).1
        rw [e] at hm
        exact absurd hm hiS
      · have hm := (hN'.mapsTo (mem_univ n'.1)).1
        rw [← e] at hm
        exact absurd hm hiS
      · exact congrArg Sum.inr (Subtype.ext (eq_of_heq (Sigma.mk.inj e).2))
    · have hn := hN.mapsTo (mem_univ n)
      by_cases hS' : (outer n).1 ∈ S
      · obtain ⟨n', hn', e⟩ := hinS _ hn hS'
        exact ⟨.inl ⟨n', hn'⟩, hN.injOn (mem_univ _) (mem_univ _)
          ((hfN (.inl ⟨n', hn'⟩)).trans e)⟩
      · rcases hx : outer n with ⟨j, k⟩
        rw [hx] at hn hS'
        obtain rfl : j = i := (Finset.mem_insert.1 hn.1).resolve_right hS'
        have hk : k ≠ J.node₂ := fun e => hn.2 ⟨j, Finset.mem_insert_self j S, hi, .inr (by
          subst e; rfl)⟩
        exact ⟨.inr ⟨k, hk⟩, hN.injOn (mem_univ _) (mem_univ _)
          ((hfN (.inr ⟨k, hk⟩)).trans hx.symm)⟩
  let fB : J.Bands → B := Sum.elim val fun f => label ⟨i, f.1⟩
  have htopS : T.topBands S ⊆ T.topBands (insert i S) :=
    fun x hx => ⟨Finset.mem_insert_of_mem hx.1, hx.2⟩
  have hfBb : Bijective fB := by
    have htopI : ∀ f : {f // ∀ b, (G i).ends f b ≠ J.node₂},
        (⟨i, f.1⟩ : Σ k, Band k) ∈ T.topBands (insert i S) :=
      fun f => ⟨Finset.mem_insert_self i S, fun _ => f.2⟩
    have hcross : ∀ β (f : {f // ∀ b, (G i).ends f b ≠ J.node₂}),
        val β ≠ label ⟨i, f.1⟩ := fun β f e => by
      obtain ⟨x, hx, hxl⟩ := hrange.subset (mem_range_self β)
      have h := hB.injOn (htopS hx) (htopI f) (hxl.trans e)
      have hm := hx.1
      rw [h] at hm
      exact hiS hm
    refine ⟨?_, fun β => ?_⟩
    · rintro (β | f) (β' | f') h <;> simp only [fB, Sum.elim_inl, Sum.elim_inr] at h
      · exact congrArg Sum.inl (hval h)
      · exact absurd h (hcross β f')
      · exact absurd h.symm (hcross β' f)
      · exact congrArg Sum.inr (Subtype.ext (eq_of_heq
          (Sigma.mk.inj (hB.injOn (htopI f) (htopI f') h)).2))
    · obtain ⟨⟨j, f⟩, ⟨hj, hf⟩, rfl⟩ := hB.surjOn (mem_univ β)
      rcases Finset.mem_insert.1 hj with rfl | hj'
      · exact ⟨.inr ⟨f, hf hi⟩, rfl⟩
      · obtain ⟨β', hβ'⟩ := hrange.superset
          (mem_image_of_mem label (show (⟨j, f⟩ : Σ k, Band k) ∈ T.topBands S from ⟨hj', hf⟩))
        exact ⟨.inl β', hβ'⟩
  let eN := (Equiv.ofBijective fN hfNb).symm
  let eB := (Equiv.ofBijective fB hfBb).symm
  let piece : ι → E3 → E3 := fun j => if j = i then g true else g false ∘ piece' j
  have hpi : piece i = g true := if_pos rfl
  have hpS : ∀ {j}, j ∈ S → piece j = g false ∘ piece' j := fun {j} h =>
    if_neg (ne_of_mem_of_not_mem h hiS)
  have hdisc : ∀ w, ((F'.node n₁ w : TwoSphere) : E3) ∈ closedBall (0 : E3) 1 :=
    fun w => sphere_subset_closedBall (F'.node n₁ w).2
  -- where a point of the old balls is on the disc of the joint
  have hold : ∀ {j}, j ∈ S → ∀ {x}, x ∈ closedBall (0 : E3) 1 → ∀ {w}, w ∈ closedBall (0 : ℂ) 1 →
      piece' j x = F'.node n₁ w → j = T.parent i ∧ x = nodeMap (G := G) (T.upNode hi) w := by
    intro j hj x hx w hw e
    obtain ⟨h₁, h₂⟩ := hA.eq_of_piece_eq_node hj hx hw e
    rw [hn₁] at h₁ h₂
    exact ⟨h₁, h₂⟩
  refine ⟨Fj.relabel eN eB, piece, ⟨fun n => hN.mapsTo (mem_univ n), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- closed free part
    rw [RibbonFigure.free_relabel, hFj, (Joint.free_figure hcg hmatch).1]
    have hcl : ∀ (s : Bool) {A : Set TwoSphere}, IsClosed A →
        (∀ x ∈ A, x ∉ cond s ((G i).node J.node₂) (F'.node J.node₁) '' ball 0 1) →
        IsClosed (glueSphere (g s) '' A) := fun s A hA' hoff =>
      (hA'.isCompact.image_of_continuousOn (by
        cases s
        exacts [hcg.continuousOn₁.mono hoff, hcg.continuousOn₂.mono hoff])).isClosed
    exact (hcl false hA.isClosed_free fun x hx ⟨z, hz, e⟩ =>
        (F'.mem_free_iff.1 hx).1 _ z hz e).union
      (hcl true (T.isClosed_free i) fun x hx ⟨z, hz, e⟩ => ((G i).mem_free_iff.1 hx).1 _ z hz e)
  · -- loopless
    intro β e
    have h : J.ends (eB β) false = J.ends (eB β) true := eN.symm.injective e
    revert h
    generalize eB β = ν
    rcases ν with β' | f <;> simp only [Joint.ends]
    · split_ifs with h₀ h₁
      · exact fun _ => hA.ends_ne β' (h₀.trans h₁.symm)
      · simp
      · simp
      · exact fun h => hA.ends_ne β' (congrArg Subtype.val (Sum.inl.inj h))
    · exact fun h => T.ends_ne i f.1 (congrArg Subtype.val (Sum.inr.inj h))
  · intro j hj
    rcases Finset.mem_insert.1 hj with rfl | hj
    · rw [hpi]; exact hg.continuousOn true
    · rw [hpS hj]
      exact (hg.continuousOn false).comp (hA.continuousOn_piece j hj) fun x => hA.piece_mem hj
  · intro j hj
    rcases Finset.mem_insert.1 hj with rfl | hj
    · rw [hpi]; exact hg.injOn true
    · rw [hpS hj]
      exact (hg.injOn false).comp (hA.injOn_piece j hj) fun x => hA.piece_mem hj
  · have h1 : ⋃ j ∈ S, piece j '' closedBall 0 1 = g false '' closedBall 0 1 := by
      calc ⋃ j ∈ S, piece j '' closedBall 0 1
          = ⋃ j ∈ S, g false '' (piece' j '' closedBall 0 1) :=
            iUnion₂_congr fun j hj => by rw [hpS hj, image_comp]
        _ = g false '' ⋃ j ∈ S, piece' j '' closedBall 0 1 := (image_iUnion₂ _ _).symm
        _ = g false '' closedBall 0 1 := by rw [hA.cover]
    rw [Finset.set_biUnion_insert, hpi, h1, union_comm, hg.cover]
  · intro j hj j' hj' hne x hx y hy e
    rcases Finset.mem_insert.1 hj with hji | hjS <;> rcases Finset.mem_insert.1 hj' with hji' | hjS'
    · exact absurd (hji.trans hji'.symm) hne
    · subst hji
      rw [hpi, hpS hjS', comp_apply] at e
      obtain ⟨w, hw, h₁, h₂⟩ := (hg.eq_iff _ (hA.piece_mem hjS' hy) x hx).1 e.symm
      obtain ⟨h₃, h₄⟩ := hold hjS' hy hw h₁
      exact ⟨j, Finset.mem_insert_self j S, hi, w, hw, .inr ⟨h₃, rfl, h₄, h₂⟩⟩
    · subst hji'
      rw [hpi, hpS hjS, comp_apply] at e
      obtain ⟨w, hw, h₁, h₂⟩ := (hg.eq_iff _ (hA.piece_mem hjS hx) y hy).1 e
      obtain ⟨h₃, h₄⟩ := hold hjS hx hw h₁
      exact ⟨j', Finset.mem_insert_self j' S, hi, w, hw, .inl ⟨h₃, rfl, h₄, h₂⟩⟩
    · rw [hpS hjS, hpS hjS', comp_apply, comp_apply] at e
      obtain ⟨k, hk, h⟩ := hA.eq_imp j hjS j' hjS' hne x hx y hy
        (hg.injOn false (hA.piece_mem hjS hx) (hA.piece_mem hjS' hy) e)
      exact ⟨k, Finset.mem_insert_of_mem hk, h⟩
  · intro k hk h w hw
    rcases Finset.mem_insert.1 hk with rfl | hk
    · rw [hpi, hpS hpar, comp_apply, hn₁z w hw]
      exact (hg.eq_iff _ (hdisc w) _ (nodeMap_mem _ w)).2 ⟨w, hw, rfl, rfl⟩
    · rw [hpS hk, hpS (hS.2 k hk h), comp_apply, comp_apply, hA.join k hk h w hw]
  · -- the boundary sphere
    intro j hj x hx
    rcases Finset.mem_insert.1 hj with hji | hjS
    · subst hji
      rw [hpi, hg.norm_eq_one_iff true x hx]
      refine and_congr_right fun _ => ⟨fun h k hk => ?_, fun h w hw => ?_⟩
      · obtain ⟨l, hl, hl', e | e⟩ := hk
        · exact absurd (congrArg Sigma.fst e).symm (hnoChild l hl hl')
        · obtain rfl : j = l := congrArg Sigma.fst e
          rw [show k = J₀.node₂ from eq_of_heq (Sigma.mk.inj e).2]
          exact h
      · exact h _ ⟨j, Finset.mem_insert_self j S, hi, .inr rfl⟩ w hw
    · rw [hpS hjS, comp_apply, hg.norm_eq_one_iff false _ (hA.piece_mem hjS hx),
        hA.norm_eq_one_iff j hjS x hx]
      refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun k hk w hw e => ?_⟩, fun ⟨h1, h2⟩ =>
        ⟨⟨h1, fun k ⟨l, hl, hl', e⟩ => h2 k ⟨l, Finset.mem_insert_of_mem hl, hl', e⟩⟩,
          fun w hw e => ?_⟩⟩
      · obtain ⟨l, hl, hl', he⟩ := hk
        rcases Finset.mem_insert.1 hl with rfl | hl
        · rcases he with he | he
          · obtain rfl : j = T.parent l := congrArg Sigma.fst he
            refine h3 w hw ?_
            rw [e, show k = J₀.node₁ from eq_of_heq (Sigma.mk.inj he).2]
            exact hn₁z w (ball_subset_closedBall hw)
          · obtain rfl : j = l := congrArg Sigma.fst he
            exact hiS hjS
        · exact h2 k ⟨l, hl, hl', he⟩ w hw e
      · obtain ⟨rfl, hxw⟩ := hold hjS hx (ball_subset_closedBall hw) e
        exact h2 _ ⟨i, Finset.mem_insert_self i S, hi, .inl rfl⟩ w hw hxw
  · -- nodes
    intro n z hz
    obtain ⟨ν, rfl⟩ := hfNb.2 n
    rw [hfN, show (Fj.relabel eN eB).node (fN ν) = Fj.node ν from
      congrArg Fj.node ((Equiv.ofBijective fN hfNb).symm_apply_apply ν), hFj, Joint.figure_node]
    rcases ν with n' | k
    · simp only [Sum.elim_inl, Joint.nodeChart, comp_apply]
      rw [hpS (hA.outer_mem n'.1).1, comp_apply, hA.node_eq n'.1 z hz,
        hg.coe_glueSphere (s := false) (F'.node_notMem_ball n'.2 hz)]
    · simp only [Sum.elim_inr, Joint.nodeChart, comp_apply]
      rw [hpi, hg.coe_glueSphere (s := true) ((G i).node_notMem_ball k.2 hz)]
      rfl
  · -- bands
    have hband : ∀ ν, (Fj.relabel eN eB).band (fB ν) = Fj.band ν := fun ν =>
      congrArg Fj.band ((Equiv.ofBijective fB hfBb).symm_apply_apply ν)
    have hleft : ∀ β p, p ∈ bandDomain →
        g false (F'.band β p : E3) = glueSphere (g false) (F'.band β p) := fun β p hp =>
      (hg.coe_glueSphere (s := false) (F'.band_notMem_ball _ hp)).symm
    have hright : ∀ f p, p ∈ bandDomain →
        g true ((G i).band f p : E3) = glueSphere (g true) ((G i).band f p) := fun f p hp =>
      (hg.coe_glueSphere (s := true) ((G i).band_notMem_ball _ hp)).symm
    rintro ⟨j, f⟩ hj
    rcases Finset.mem_insert.1 hj with rfl | hjS
    · rw [hpi]
      by_cases hf : ∃ b, (G j).ends f b = J.node₂
      · obtain ⟨β, hβ, hβf⟩ := J.bijOn_partner.surjOn hf
        rw [← hβf]
        obtain ⟨l, r, hlr, hl, hr, hp⟩ := Joint.joinedBand_right hcg hmatch hβ
        refine ⟨l, r, J.turned β, hlr, hl, hr, fun q hq => ?_⟩
        have hlabβ : fB (.inl β) = label ⟨j, J.partner β⟩ := by
          obtain ⟨he, hle⟩ := hseg β hβ
          rw [show J.partner β = J₀.partner (seg β) from rfl,
            hlabel j (Finset.mem_insert_self j S) hi _ he, ← hlab _ hpar, hle]
          rfl
        rw [hright _ q hq, ← hlabβ, hband, hp q hq]
        rfl
      · refine ⟨0, 1, false, zero_ne_one, ⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩,
          fun q hq => ?_⟩
        rw [hright _ q hq, ← show fB (.inr ⟨f, fun b h => hf ⟨b, h⟩⟩) = label ⟨j, f⟩ from rfl, hband,
          bandPlace_zero_one]
        rfl
    · obtain ⟨l, r, s, hlr, hl, hr, hp⟩ := hA.band_eq ⟨j, f⟩ hjS
      set β := label' ⟨j, f⟩
      have hlabβ : fB (.inl β) = label ⟨j, f⟩ := hlab ⟨j, f⟩ hjS
      rw [hpS hjS, ← hlabβ, hband]
      by_cases hβ : ∃ c, F'.ends β c = J.node₁
      · set l₁ : ℝ := cond (J.endAt₁ β) 0 (1 / 2) with hl₁
        set r₁ : ℝ := cond (J.endAt₁ β) (1 / 2) 1 with hr₁
        have h01 : l₁ ∈ Icc (0 : ℝ) 1 ∧ r₁ ∈ Icc (0 : ℝ) 1 ∧ r₁ - l₁ = 1 / 2 := by
          rw [hl₁, hr₁]; cases J.endAt₁ β <;> norm_num
        refine ⟨l₁ + (r₁ - l₁) * l, l₁ + (r₁ - l₁) * r, s, ?_, ?_, ?_, fun p hp' => ?_⟩
        · rw [h01.2.2]; intro h; exact hlr (by linarith)
        · exact (bandPlace_mem h01.1 h01.2.1 (σ := false) (p := (l, 0))
            ⟨hl, by norm_num, zero_le_one⟩).1
        · exact (bandPlace_mem h01.1 h01.2.1 (σ := false) (p := (r, 0))
            ⟨hr, by norm_num, zero_le_one⟩).1
        · rw [comp_apply, hp p hp', hleft β _ (bandPlace_mem hl hr hp'),
            Joint.joinedBand_left (g₁ := glueSphere (g false)) (g₂ := glueSphere (g true)) hβ
              (bandPlace_mem hl hr hp'),
            bandPlace_bandPlace, Bool.false_xor]
          rfl
      · refine ⟨l, r, s, hlr, hl, hr, fun p hp' => ?_⟩
        rw [comp_apply, hp p hp', hleft β _ (bandPlace_mem hl hr hp'), hFj, Joint.figure_band]
        simp only [Joint.bandChart, Joint.joinedBand_of_not hβ, comp_apply]
  · -- every point of a band
    intro β p hp
    obtain ⟨ν, rfl⟩ := hfBb.2 β
    rw [show (Fj.relabel eN eB).band (fB ν) = Fj.band ν from
      congrArg Fj.band ((Equiv.ofBijective fB hfBb).symm_apply_apply ν), hFj, Joint.figure_band]
    have hleft : ∀ γ q, q ∈ bandDomain → ∀ u, glueSphere (g false) (F'.band γ q) = u →
        ∃ x : Σ k, Band k, x.1 ∈ insert i S ∧ label x = fB (.inl γ) ∧
          ∃ r ∈ bandDomain, piece x.1 ((G x.1).band x.2 r) = (u : TwoSphere) := by
      intro γ q hq u hu
      obtain ⟨x, hx, hl, r, hr, e⟩ := hA.band_surj γ q hq
      refine ⟨x, Finset.mem_insert_of_mem hx, ?_, r, hr, ?_⟩
      · rw [← hlab x hx, hl]; rfl
      · rw [hpS hx, comp_apply, e, ← hu,
          hg.coe_glueSphere (s := false) (F'.band_notMem_ball _ hq)]
    rcases ν with γ | ⟨f, hf⟩
    · simp only [Joint.bandChart]
      rcases Joint.joinedBand_cases hcg hmatch (e := γ) hp with
        ⟨q, hq, e, -⟩ | ⟨hγ, q, hq, e, -⟩
      · exact hleft γ q hq _ e.symm
      · refine ⟨⟨i, J.partner γ⟩, Finset.mem_insert_self i S, ?_, q, hq, ?_⟩
        · obtain ⟨he, hle⟩ := hseg γ hγ
          rw [show J.partner γ = J₀.partner (seg γ) from rfl,
            hlabel i (Finset.mem_insert_self i S) hi _ he, ← hlab _ hpar, hle]
          rfl
        · rw [hpi, e, hg.coe_glueSphere (s := true) ((G i).band_notMem_ball _ hq)]
    · refine ⟨⟨i, f⟩, Finset.mem_insert_self i S, rfl, p, hp, ?_⟩
      rw [hpi]
      exact (hg.coe_glueSphere (s := true) ((G i).band_notMem_ball _ hp)).symm
  · -- free parts
    intro j hj x hx
    rw [RibbonFigure.free_relabel, hFj, (Joint.free_figure hcg hmatch).1]
    have hoff₁ : ∀ u ∈ F'.free, u ∉ F'.node n₁ '' ball 0 1 :=
      fun u hu ⟨z, hz, e⟩ => (F'.mem_free_iff.1 hu).1 _ z hz e
    have hoff₂ : ∀ u ∈ (G i).free, u ∉ (G i).node J₀.node₂ '' ball 0 1 :=
      fun u hu ⟨z, hz, e⟩ => ((G i).mem_free_iff.1 hu).1 _ z hz e
    have hmid := (Joint.free_figure hcg hmatch).2
    rcases Finset.mem_insert.1 hj with rfl | hjS
    · rw [hpi, hg.mem_glue_iff hoff₁ hoff₂ hmid true hx]
      rfl
    · rw [hpS hjS, comp_apply, hg.mem_glue_iff hoff₁ hoff₂ hmid false (hA.piece_mem hjS hx),
        cond_false, hA.mem_free_iff j hjS x hx]

/-- **The figure of a tree of blocks.** -/
theorem exists_assembly [∀ i, Nonempty (Band i)] {S : Finset ι} (hS : T.IsRooted S) {N B : Type}
    {outer : N → Σ k, Node k} {label : (Σ k, Band k) → B}
    (hN : BijOn outer univ (T.outerNodes S)) (hB : BijOn label (T.topBands S) univ)
    (hlabel : T.IsPathLabel S label) : ∃ F piece, T.IsAssembly S outer label F piece := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S N B with
  | _ n ih =>
    subst hn
    by_cases hS₀ : S = {T.root}
    · subst hS₀
      exact exists_assembly_root hN hB
    obtain ⟨i, hiS, hi, hmax⟩ :
        ∃ i ∈ S, i ≠ T.root ∧ ∀ j ∈ S, j ≠ T.root → T.rank j ≤ T.rank i := by
      have hne : (S.erase T.root).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        exact fun h => hS₀ ((Finset.erase_eq_empty_iff _ _).1 h |>.resolve_left
          fun h' => by have := hS.1; simp [h'] at this)
      obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image _ T.rank hne
      rw [Finset.mem_erase] at hi
      exact ⟨i, hi.2, hi.1, fun j hj hj' => hmax j (Finset.mem_erase.2 ⟨hj', hj⟩)⟩
    have hins : insert i (S.erase i) = S := Finset.insert_erase hiS
    have hS' : T.IsRooted (S.erase i) := by
      refine ⟨Finset.mem_erase.2 ⟨hi.symm, hS.1⟩, fun j hj hjr => ?_⟩
      rw [Finset.mem_erase] at hj ⊢
      refine ⟨fun e => ?_, hS.2 j hj.2 hjr⟩
      have h1 := hmax j hj.2 hjr
      have h2 := T.rank_parent j hjr
      rw [e] at h2
      omega
    have hpar : T.parent i ∈ S.erase i := Finset.mem_erase.2
      ⟨fun e => (T.rank_parent i hi).ne (congrArg T.rank e), hS.2 i hiS hi⟩
    obtain ⟨e₀⟩ : Nonempty (Band T.root) := inferInstance
    have hroot : (⟨T.root, e₀⟩ : Σ k, Band k) ∈ T.topBands (S.erase i) :=
      ⟨hS'.1, fun h => absurd rfl h⟩
    let val : {β // β ∈ label '' T.topBands (S.erase i)} → B := Subtype.val
    let label' : (Σ k, Band k) → {β // β ∈ label '' T.topBands (S.erase i)} := fun x =>
      if h : label x ∈ label '' T.topBands (S.erase i) then ⟨label x, h⟩
      else ⟨_, mem_image_of_mem label hroot⟩
    have hpath : ∀ j e, j ∈ S.erase i → label ⟨j, e⟩ ∈ label '' T.topBands (S.erase i) := by
      intro j
      induction hr : T.rank j using Nat.strong_induction_on generalizing j with
      | _ r ih' =>
        intro e hj
        by_cases h : (⟨j, e⟩ : Σ k, Band k) ∈ T.topBands (S.erase i)
        · exact mem_image_of_mem _ h
        · obtain ⟨hjr, b, hb⟩ : ∃ hjr : j ≠ T.root, ∃ b,
              (G j).ends e b = (T.joint j hjr).node₂ := by
            by_contra h'
            push Not at h'
            exact h ⟨hj, h'⟩
          obtain ⟨e', he', rfl⟩ := (T.joint j hjr).bijOn_partner.surjOn ⟨b, hb⟩
          rw [hlabel j (Finset.mem_of_mem_erase hj) hjr e' he']
          exact ih' _ (hr ▸ T.rank_parent j hjr) _ rfl e' (hS'.2 j hj hjr)
    have hlab : ∀ x : Σ k, Band k, x.1 ∈ S.erase i → val (label' x) = label x := fun x hx => by
      simp only [val, label', dif_pos (hpath x.1 x.2 hx)]
    have hlabel' : T.IsPathLabel (S.erase i) label' := fun j hj h e he => by
      refine Subtype.ext ?_
      exact ((hlab ⟨_, _⟩ hj).trans (hlabel j (Finset.mem_of_mem_erase hj) h e he)).trans
        (hlab ⟨_, e⟩ (hS'.2 j hj h)).symm
    have hB' : BijOn label' (T.topBands (S.erase i)) univ := by
      refine ⟨fun _ _ => mem_univ _, fun x hx y hy e => ?_, fun β _ => ?_⟩
      · refine hB.injOn ⟨Finset.mem_of_mem_erase hx.1, hx.2⟩ ⟨Finset.mem_of_mem_erase hy.1, hy.2⟩ ?_
        rw [← hlab x hx.1, ← hlab y hy.1, e]
      · obtain ⟨x, hx, e⟩ := β.2
        exact ⟨x, hx, Subtype.ext ((hlab x hx.1).trans e)⟩
    obtain ⟨F', piece', hA⟩ := ih _ (Finset.card_lt_card (Finset.erase_ssubset hiS)) hS'
      (N := T.outerNodes (S.erase i)) (outer := Subtype.val)
      ⟨fun x _ => x.2, Subtype.val_injective.injOn, fun x hx => ⟨⟨x, hx⟩, mem_univ _, rfl⟩⟩
      hB' hlabel' rfl
    rw [← hins] at hN hB hlabel
    obtain ⟨F, piece, h⟩ := hA.exists_extend hS' (Finset.notMem_erase i S) hi hpar hN
      ⟨fun x _ => x.2, Subtype.val_injective.injOn, fun x hx => ⟨⟨x, hx⟩, mem_univ _, rfl⟩⟩
      hB Subtype.val_injective Subtype.range_val hlab hlabel
    exact ⟨F, piece, hins ▸ h⟩

variable {S : Finset ι} {N B : Type} {outer : N → Σ k, Node k} {label : (Σ k, Band k) → B}
  {F : RibbonFigure TwoSphere N B} {piece : ι → E3 → E3}
  {Y : Type*} [TopologicalSpace Y] {P : BallPair Y N B}
  {Q : ∀ i : S, BallPair Y (Node i) (Band i)}

/-- **The cut**: a pair with the figure of a tree is cut into the pairs of the blocks. -/
theorem IsAssembly.exists_cut [T2Space Y] (hA : T.IsAssembly S outer label F piece)
    (P : BallPair Y N B) (hP : P.figure = fun _ => F) :
    ∃ Q : ∀ i : S, BallPair Y (Node i) (Band i), (∀ i : S, (Q i).figure = fun _ => G i) ∧
      (∀ i : S, IsPieceOf P (piece i) (T.exchanged i) (Q i)) ∧
      ⋃ i, (Q i).support = P.support := by
  have := fun i : S => P.exists_isPieceOf (hA.continuousOn_piece i i.2) (hA.injOn_piece i i.2)
    (fun x => hA.piece_mem i.2) (isFigurePair_const (T.isClosed_free i)) (T.exchanged i)
    (fun x hx => by rw [hP]; exact hA.mem_free_iff i i.2 x hx)
  choose Q hQ hQs using this
  refine ⟨Q, hQ, hQs, Subset.antisymm (iUnion_subset fun i y hy => ?_) fun y hy => ?_⟩
  · obtain ⟨c, hc⟩ := BallPair.mem_support_iff.1 hy
    exact BallPair.mem_support_iff.2 ⟨_, (((hQs i).side_eq c).subset hc).1⟩
  · obtain ⟨b, hb⟩ := BallPair.mem_support_iff.1 hy
    obtain ⟨j, hj, x, hx, e⟩ := mem_iUnion₂.1 (hA.cover.superset ((P.bijOn_toBall b).mapsTo hb))
    refine mem_iUnion.2 ⟨⟨j, hj⟩, BallPair.mem_support_iff.2 ⟨xor b (T.exchanged j),
      (((hQs ⟨j, hj⟩).toBall_eq_iff (hA.injOn_piece j hj) hx).1 ?_).1⟩⟩
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    exact ⟨hb, e.symm⟩

/-- What the pair of a block and that of its parent have over their joint is the same. -/
theorem IsAssembly.toBall_join_iff (hA : T.IsAssembly S outer label F piece)
    (hQ : ∀ i : S, IsPieceOf P (piece i) (T.exchanged i) (Q i)) {i p : S} (h : (i : ι) ≠ T.root)
    (hp : (p : ι) = T.parent i) {c : Bool} {y : Y} {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) :
    (y ∈ (Q p).side c ∧ (Q p).toBall c y = nodeMap (G := G) (T.upNode h) w) ↔
      y ∈ (Q i).side (xor c (xor (T.exchanged p) (T.exchanged i))) ∧
        (Q i).toBall (xor c (xor (T.exchanged p) (T.exchanged i))) y =
          nodeMap (G := G) (T.ownNode h) w := by
  rw [← (hQ p).toBall_eq_iff (hA.injOn_piece p p.2) (nodeMap_mem _ w),
    ← (hQ i).toBall_eq_iff (hA.injOn_piece i i.2) (nodeMap_mem _ w)]
  have e := hA.join i i.2 h w hw
  rw [← hp] at e
  rw [e]
  cases c <;> cases T.exchanged p <;> cases T.exchanged i <;> rfl

/-- The pairs of two blocks meet only over their joint. -/
theorem IsAssembly.mem_joint_of_mem_inter (hA : T.IsAssembly S outer label F piece)
    (hQ : ∀ i : S, IsPieceOf P (piece i) (T.exchanged i) (Q i)) {i j : S} (hne : i ≠ j) {y : Y}
    (hi : y ∈ (Q i).support) (hj : y ∈ (Q j).support) :
    ∃ (k : S) (h : (k : ι) ≠ T.root), ((i : ι) = T.parent k ∧ j = k ∨
        (j : ι) = T.parent k ∧ i = k) ∧
      ∃ c, y ∈ (Q k).side c ∧ ∃ w ∈ closedBall (0 : ℂ) 1,
        (Q k).toBall c y = nodeMap (G := G) (T.ownNode h) w := by
  obtain ⟨c, hc⟩ := BallPair.mem_support_iff.1 hi
  obtain ⟨c', hc'⟩ := BallPair.mem_support_iff.1 hj
  have hcP := (((hQ i).side_eq c).subset hc).1
  have hcP' := (((hQ j).side_eq c').subset hc').1
  have heq : P.toBall (xor c (T.exchanged i)) y = P.toBall (xor c' (T.exchanged j)) y := by
    rcases Bool.eq_or_eq_not (xor c' (T.exchanged j)) (xor c (T.exchanged i)) with h | h
    · rw [h]
    · rw [h] at hcP' ⊢
      cases hh : xor c (T.exchanged i) <;> rw [hh] at hcP hcP'
      · exact (P.toBall_eq y ⟨hcP', hcP⟩).symm
      · exact P.toBall_eq y ⟨hcP, hcP'⟩
  rw [← (hQ i).apply_toBall c y hc, ← (hQ j).apply_toBall c' y hc'] at heq
  obtain ⟨k, hk, h, w, hw, ⟨hik, hjk, -, e⟩ | ⟨hjk, hik, -, e⟩⟩ :=
    hA.eq_imp i i.2 j j.2 (Subtype.coe_ne_coe.2 hne) _ (((Q i).bijOn_toBall c).mapsTo hc) _
      (((Q j).bijOn_toBall c').mapsTo hc') heq
  · obtain rfl := hjk
    exact ⟨j, h, .inl ⟨hik, rfl⟩, c', hc', w, hw, e⟩
  · obtain rfl := hik
    exact ⟨i, h, .inr ⟨hjk, rfl⟩, c, hc, w, hw, e⟩

end BlockTree

end Canon.ShadowRow

end
