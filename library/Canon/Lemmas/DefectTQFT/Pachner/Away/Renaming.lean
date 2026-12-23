/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Away.Starring

/-!
# Renaming a vertex by moves

A vertex that makes no edge with `o` can be given any unused name by moves avoiding `o`, each
cycle being renamed with it. This is
proved by induction on the chain that makes the link of the vertex a sphere: a move of the link
lifts to a move of the complex once the new simplex of the move is starred away, and both
commute with the renaming.

* `DefectTQFT.Away.carriesRename_swap`: renaming one vertex.
* `DefectTQFT.Away.carriesRename`: renamings fixing `o` and the vertices joined to it.
-/

open Finset Function

namespace DefectTQFT.Away

variable {V : Type*} [DecidableEq V] {o : V} {D d : ℕ} {K K' : Set (Finset V)}

/-- An unused vertex stays unused after an exchange at other vertices. -/
theorem forall_notMem_exchange {A Q : Finset V} {a : V} (ha : ∀ t ∈ K, a ∉ t) (haQ : a ∉ Q) :
    ∀ t ∈ Pachner.exchange K A Q, a ∉ t := fun t ht hat => ht.2.elim (ha t · hat) fun hm =>
  ha _ hm (mem_union_right _ (mem_sdiff.2 ⟨hat, haQ⟩))

/-- The apex stays a vertex. -/
theorem Moves.apex_mem (h : Moves o D K K') (ho : {o} ∈ K) : {o} ∈ K' :=
  (h.mem_iff_of_apex_mem (mem_singleton_self o)).2 ho

/-- A renaming that commutes with a chain of moves can be conjugated by it. -/
theorem Moves.conj_swap (h : Moves o (d + 1) K K') {v a : V} (hvo : v ≠ o) (hao : a ≠ o)
    (h' : CarriesRename o d (Equiv.swap v a) K') :
    CarriesRename o d (Equiv.swap v a) K := by
  have hfix := Equiv.swap_apply_of_ne_of_ne hvo.symm hao.symm
  refine ⟨?_, fun ω hω => ?_⟩
  · have := (h.rename (Equiv.swap v a)).symm
    rw [hfix] at this
    exact (h.trans h'.1).trans this
  · obtain ⟨ω₁, h₁, hω₁⟩ := h.exists_signedMoves hω
    have := (h₁.rename (Equiv.swap v a)).symm
    rw [hfix] at this
    exact (h₁.trans (h'.2 ω₁ hω₁)).trans this

/-- Two renamings carried one after the other are carried as their composite. -/
theorem CarriesRename.trans {v a : V} {π : Equiv.Perm V}
    (h : CarriesRename o d (Equiv.swap v a) K)
    (h' : CarriesRename o d ((Equiv.swap v a).trans π) (Pachner.rename (Equiv.swap v a) K)) :
    CarriesRename o d π K := by
  have e : Pachner.rename ((Equiv.swap v a).trans π) (Pachner.rename (Equiv.swap v a) K) =
      Pachner.rename π K := by
    rw [Pachner.rename_rename, Equiv.coe_trans, comp_assoc,
      show (⇑(Equiv.swap v a) ∘ ⇑(Equiv.swap v a)) = id from
        funext fun z => Equiv.swap_apply_self v a z, comp_id]
  refine ⟨e ▸ h.1.trans h'.1, fun ω hω => ?_⟩
  have := (h.2 ω hω).trans (h'.2 _ (hω.push _))
  rwa [e, show pushCycle ((Equiv.swap v a).trans π) (pushCycle (Equiv.swap v a) ω) =
    pushCycle π ω from funext fun g => congrArg ω (funext fun i => by simp)] at this

/-- A renaming fixing every vertex is carried by the empty chain. -/
theorem CarriesRename.of_forall_fixed {π : Equiv.Perm V} (hK : Pachner.IsFiniteComplex K)
    (h : ∀ x, {x} ∈ K → π x = x) : CarriesRename o d π K := by
  have e : Pachner.rename π K = K := by
    rw [Pachner.rename_congr hK (g := id) fun x hx => h x hx, Pachner.rename_id]
  refine ⟨e.symm ▸ Moves.refl, fun ω hω => ?_⟩
  have hfix : ∀ g, ω g ≠ 0 → π.symm ∘ g = g ∧ π ∘ g = g := fun g hg => by
    have hm := (hω.mem_of_ne_zero g hg).2
    have hx : ∀ i, π (g i) = g i := fun i => h _
      (hK.mem_of_subset hm (singleton_subset_iff.2 (mem_image_of_mem g (mem_univ i))))
    exact ⟨funext fun i => π.symm_apply_eq.2 (hx i).symm, funext hx⟩
  have e' : pushCycle π ω = ω := funext fun g => by
    show ω (π.symm ∘ g) = ω g
    by_cases hg : ω g = 0
    · by_contra hne
      rw [hg] at hne
      have := (hfix _ hne).2
      rw [← comp_assoc, π.self_comp_symm, id_comp] at this
      exact hne (this ▸ hg)
    · rw [(hfix g hg).1]
  rw [e, e']
  exact .refl

variable [Infinite V]

/-- A set of vertices not joined to `o` can be made no face by starring it, without a change at
a vertex with which it makes no face. -/
theorem exists_moves_notMem (hK : Pachner.IsFiniteComplex K) (hlinks : SphereLinks o D K)
    (hD : 0 < D) (ho : {o} ∈ K) {Q : Finset V} (hQ : 2 ≤ Q.card)
    (hQo : ∀ x ∈ Q, {o, x} ∉ K) {v a : V} (ha : ∀ t ∈ K, a ∉ t) (hv : {v} ∈ K)
    (hvQ : {v} ∪ Q ∉ K) :
    ∃ K', Moves o D K K' ∧ Q ∉ K' ∧ Pachner.link K' {v} = Pachner.link K {v} ∧
      {v} ∈ K' ∧ ∀ t ∈ K', a ∉ t := by
  by_cases hQK : Q ∈ K
  swap
  · exact ⟨K, .refl, hQK, rfl, hv, ha⟩
  have hQne : Q.Nonempty := card_pos.1 (by omega)
  have hoQ : insert o Q ∉ K := fun h => by
    obtain ⟨x, hx⟩ := hQne
    exact hQo x hx (hK.mem_of_subset h (insert_subset (mem_insert_self o Q)
      (singleton_subset_iff.2 (mem_insert_of_mem hx))))
  have hoQ' : o ∉ Q := fun h => hQo o h (by rwa [insert_eq_of_mem (mem_singleton_self o)])
  obtain ⟨hcard, hsph⟩ := hlinks.isSphere_link hK hD hQne hoQ' hQK
  obtain ⟨c, hcS, hc⟩ := hK.exists_fresh {a, v}
  simp only [mem_insert, mem_singleton, not_or] at hcS
  have hex := Pachner.isExchange_singleton hQne hQK hc
  refine ⟨_, (moves_exchange_singleton hK ho hQ hQK hoQ hcard hsph hc).moves,
    fun h => h.1 subset_rfl,
    Pachner.link_exchange_of_not_mem hex hK ?_ hvQ, ⟨fun h => ?_, Or.inl hv⟩,
    forall_notMem_exchange ha (notMem_singleton.2 (Ne.symm hcS.1))⟩
  · rw [singleton_subset_singleton]
    exact hcS.2
  · have := card_le_card h
    rw [card_singleton] at this
    omega

/-- A vertex none of whose neighbours is joined to `o` can be renamed by moves. -/
theorem carriesRename_swap_of_inner (hd : 1 ≤ d) {S : Set (Finset V)}
    (hS : Pachner.IsSphere d S) (π : Equiv.Perm V) (K : Set (Finset V))
    (hK : Pachner.IsFiniteComplex K) (hlinks : SphereLinks o (d + 1) K) (ho : {o} ∈ K) {v a : V}
    (hv : {v} ∈ K) (hvo : {o, v} ∉ K) (ha : ∀ t ∈ K, a ∉ t)
    (hlink : Pachner.link K {v} = Pachner.rename π S)
    (hinner : ∀ x, {x} ∈ Pachner.link K {v} → {o, x} ∉ K) :
    CarriesRename o d (Equiv.swap v a) K := by
  have hne : ∀ {K : Set (Finset V)}, {o} ∈ K → ∀ {x : V}, {o, x} ∉ K → x ≠ o := by
    rintro K ho x hx rfl
    exact hx (by rwa [insert_eq_of_mem (mem_singleton_self x)])
  obtain ⟨Δ, hΔ, hch⟩ := hS
  induction hch generalizing π K with
  | refl =>
    have hvne := hne ho hvo
    have hao : a ≠ o := fun e => ha _ ho (e ▸ mem_singleton_self a)
    have hav : a ≠ v := fun e => ha _ hv (e ▸ mem_singleton_self a)
    set R := Δ.image π
    have hren : Pachner.rename π (Pachner.boundary Δ) = Pachner.boundary R := by
      ext t
      obtain ⟨t, rfl⟩ : ∃ s : Finset V, s.image π = t :=
        ⟨t.image π.symm, by rw [image_image, Equiv.self_comp_symm, image_id]⟩
      rw [Pachner.rename, (image_injective π.injective).mem_set_image, Pachner.mem_boundary,
        Pachner.mem_boundary, image_subset_image_iff π.injective,
        image_subset_image_iff π.injective]
    rw [hren] at hlink
    have hR : R.card = d + 1 := by rw [card_image_of_injective _ π.injective, hΔ]
    have hRv : ∀ x ∈ R, {x} ∈ Pachner.link K {v} := fun x hx => hlink ▸
      ⟨singleton_subset_iff.2 hx, fun hs => by
        have := card_le_card hs
        rw [card_singleton] at this
        omega⟩
    have hRne : ∀ x ∈ R, x ≠ v := fun x hx e =>
      disjoint_singleton.1 (hRv x hx).1 e.symm
    have hvR : {v} ∪ R ∉ K := fun h => by
      have : R ∈ Pachner.link K {v} := ⟨disjoint_singleton_left.2 fun hm => hRne v hm rfl, h⟩
      rw [hlink] at this
      exact this.2 subset_rfl
    obtain ⟨K', hmov, hRK', hlink', hv', ha'⟩ :=
      exists_moves_notMem hK hlinks (by omega) ho (by omega : 2 ≤ R.card)
        (fun x hx => hinner x (hRv x hx)) ha hv hvR
    refine hmov.conj_swap hvne hao ?_
    have hK' := hmov.isFiniteComplex hK
    rw [hlink] at hlink'
    have hvd : Disjoint {v} R := disjoint_singleton_left.2 fun hm => hRne v hm rfl
    have hmem : ∀ w, Disjoint {v} w → ({v} ∪ w ∈ K' ↔ w ⊆ R ∧ ¬R ⊆ w) := fun w hw => by
      rw [← Pachner.mem_boundary, ← hlink']
      exact ⟨fun h => ⟨hw, h⟩, fun h => h.2⟩
    have hRne' : R.Nonempty := card_pos.1 (by omega)
    have hex : Pachner.IsExchange K' {v} R :=
      { nonempty_left := singleton_nonempty v
        nonempty_right := hRne'
        disjoint := hvd
        mem := hv'
        not_mem := hRK'
        union_mem := fun t ht hRt hm => by
          obtain ⟨hsub, -⟩ := (hmem _ (ht.mono_right sdiff_subset)).1 hm
          refine (hmem t ht).2 ⟨fun x hx => ?_, hRt⟩
          by_contra hxR
          exact hxR (hsub (mem_sdiff.2 ⟨hx, hxR⟩)) }
    have hoR : o ∉ R := fun h => hne ho (hinner o (hRv o h)) rfl
    have hadm₁ : Pachner.IsAdmissible (some (d + 1)) K' {v} R := fun n hn => by
      obtain rfl := Option.mem_some.1 hn
      refine ⟨by rw [card_singleton, hR, Nat.add_comm], fun w h₁ h₂ hm => ?_⟩
      exact disjoint_self.1 (h₂.mono_left ((hmem w h₁).1 hm).1)
    have h₁ : Move o (d + 1) K' (Pachner.exchange K' {v} R) :=
      ⟨hK', _, _, hex, hadm₁, notMem_singleton.2 hvne.symm, hoR, rfl⟩
    have hK₁ := h₁.isFiniteComplex
    have haR : a ∉ R := fun h => ha _ (hRv a h).2 (mem_union_right _ (mem_singleton_self a))
    have ha₁ : ∀ t ∈ Pachner.exchange K' {v} R, a ∉ t := forall_notMem_exchange ha' haR
    have hexR := Pachner.isExchange_singleton hRne' (hex.symm hK').mem ha₁
    have hadm₂ : Pachner.IsAdmissible (some (d + 1)) (Pachner.exchange K' {v} R) R {a} := by
      intro n hn
      obtain rfl := Option.mem_some.1 hn
      refine ⟨by rw [card_singleton, hR], fun w h₁ _ hm => ?_⟩
      obtain ⟨hvw, hm⟩ := (hex.union_mem_exchange_iff hK' h₁).1 hm
      rw [singleton_subset_iff] at hvw
      exact disjoint_self.1 (h₁.mono_left ((hmem w (disjoint_singleton_left.2 hvw)).1 hm).1)
    have heq : Pachner.exchange (Pachner.exchange K' {v} R) R {a} =
        Pachner.rename (Equiv.swap v a) K' := by
      rw [hex.exchange_singleton hK' (notMem_singleton.2 hav) haR,
        Pachner.exchange_singleton_singleton hK' ha' hav.symm]
    have h₂ : Move o (d + 1) (Pachner.exchange K' {v} R) (Pachner.rename (Equiv.swap v a) K') :=
      ⟨hK₁, _, _, hexR, hadm₂, hoR, notMem_singleton.2 hao.symm, heq.symm⟩
    refine ⟨(Moves.single h₁).trans (.single h₂), fun ω hω => ?_⟩
    obtain ⟨ω₁, hω₁, hag₁⟩ := hω.exists_agree hK' hex hadm₁
    obtain ⟨ω₂, hω₂, hag₂⟩ := hω₁.exists_agree hK₁ hexR hadm₂
    have hs₁ : SignedMove o d (K', ω) (Pachner.exchange K' {v} R, ω₁) :=
      ⟨hK', hω, hω₁, _, _, hex, hadm₁, notMem_singleton.2 hvne.symm, hoR, rfl, hag₁⟩
    rw [heq] at hω₂
    have hnov : ∀ t ∈ Pachner.rename (Equiv.swap v a) K', ¬{v} ⊆ t := fun t ht => by
      rw [← Pachner.exchange_singleton_singleton hK' ha' hav.symm] at ht
      exact ht.1
    have key : ω₂ = pushCycle (Equiv.swap v a) ω := by
      refine (hω.push _).eq_of_agree hω₂ hnov (singleton_nonempty a) fun g hvg hag => ?_
      rw [singleton_subset_iff] at hvg hag
      have hgfix : (Equiv.swap v a).symm ∘ g = g := funext fun i => by
        refine Equiv.swap_apply_of_ne_of_ne (fun e => hvg ?_) fun e => hag ?_ <;>
          exact e ▸ mem_image_of_mem g (mem_univ i)
      show ω₂ g = ω ((Equiv.swap v a).symm ∘ g)
      rw [hgfix]
      by_cases hRg : R ⊆ univ.image g
      · rw [show ω g = 0 from by_contra fun e =>
          hRK' (hK'.mem_of_subset (hω.mem_of_ne_zero g e).2 hRg)]
        by_contra hne
        have hm := (hω₂.mem_of_ne_zero g hne).2
        rw [← Pachner.exchange_singleton_singleton hK' ha' hav.symm] at hm
        refine hRK' (hK'.mem_of_subset (hm.2.elim id fun h => hK'.mem_of_subset h ?_) hRg)
        exact fun x hx => mem_union_right _ (mem_sdiff.2
          ⟨hx, fun hxa => hag (mem_singleton.1 hxa ▸ hx)⟩)
      · rw [hag₂ g hRg (by rwa [singleton_subset_iff]),
          hag₁ g (by rwa [singleton_subset_iff]) hRg]
    exact (SignedMoves.single hs₁).trans (SignedMoves.single
      ⟨hK₁, hω₁, key ▸ hω₂, _, _, hexR, hadm₂, hoR, notMem_singleton.2 hao.symm, heq.symm,
        key ▸ hag₂⟩)
  | @tail L₀ L₁ hL₀ hstep ih =>
    have hvne := hne ho hvo
    have hao : a ≠ o := fun e => ha _ ho (e ▸ mem_singleton_self a)
    by_cases hiso : ∃ τ : Equiv.Perm V, L₁ = Pachner.rename τ L₀
    · obtain ⟨τ, rfl⟩ := hiso
      rw [Pachner.rename_rename, ← Equiv.coe_trans] at hlink
      exact ih _ K hK hlinks ho hv hvo ha hlink hinner
    obtain ⟨hL₁, hback⟩ := hstep.symm
    obtain ⟨A, Q, hAQ, hadm, hL₀eq⟩ : ∃ A Q, Pachner.IsExchange L₁ A Q ∧
        Pachner.IsAdmissible (some d) L₁ A Q ∧ L₀ = Pachner.exchange L₁ A Q := by
      refine hback.resolve_right fun ⟨τ, hτ⟩ => hiso ⟨τ.symm, ?_⟩
      rw [hτ, Pachner.rename_rename, Equiv.symm_comp_self, Pachner.rename_id]
    obtain ⟨hcard, hempty⟩ := hadm _ rfl
    -- give the new vertex of the move, if there is one, a name unused in `K`
    obtain ⟨π', hlink₀, hQv, K', hmov, hQK', hlink', hv', ha', hQa⟩ : ∃ π' : Equiv.Perm V,
        Pachner.link K {v} = Pachner.rename π' L₁ ∧
        (∀ y ∈ Q.image π', y ≠ v ∧ {o, y} ∉ K) ∧
        ∃ K', Moves o (d + 1) K K' ∧ Q.image π' ∉ K' ∧ Pachner.link K' {v} = Pachner.link K {v} ∧
          {v} ∈ K' ∧ (∀ t ∈ K', a ∉ t) ∧ a ∉ Q.image π' := by
      by_cases hQ : 2 ≤ Q.card
      · have hQl : ∀ y ∈ Q.image π, {y} ∈ Pachner.link K {v} := by
          intro y hy
          obtain ⟨q, hq, rfl⟩ := mem_image.1 hy
          exact hlink ▸ ⟨{q}, hAQ.mem_vertexSet hL₁ hQ hq, image_singleton _ _⟩
        have hQv : ∀ y ∈ Q.image π, y ≠ v ∧ {o, y} ∉ K := fun y hy =>
          ⟨fun e => disjoint_singleton.1 (hQl y hy).1 e.symm, hinner y (hQl y hy)⟩
        have hvQ : {v} ∪ Q.image π ∉ K := fun h => by
          have hm : Q.image π ∈ Pachner.link K {v} :=
            ⟨disjoint_singleton_left.2 fun hm => (hQv v hm).1 rfl, h⟩
          rw [hlink, Pachner.rename, (image_injective π.injective).mem_set_image] at hm
          exact hAQ.not_mem hm
        obtain ⟨K', h₁, h₂, h₃, h₄, h₅⟩ := exists_moves_notMem hK hlinks (by omega) ho
          (by rwa [card_image_of_injective _ π.injective]) (fun y hy => (hQv y hy).2) ha hv hvQ
        exact ⟨π, hlink, hQv, K', h₁, h₂, h₃, h₄, h₅,
          fun h => ha _ (hQl a h).2 (mem_union_right _ (mem_singleton_self a))⟩
      · obtain ⟨q, rfl⟩ : ∃ q, Q = {q} := card_eq_one.1 (by
          have := hAQ.nonempty_right.card_pos
          omega)
        obtain ⟨f, hfS, hf⟩ := hK.exists_fresh {a, v}
        simp only [mem_insert, mem_singleton, not_or] at hfS
        refine ⟨π.trans (Equiv.swap (π q) f), ?_, ?_, K, .refl, fun h => ?_, rfl, hv, ha, ?_⟩
        · rw [hlink]
          refine Pachner.rename_congr hL₁ fun y hy => ?_
          rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne]
          · exact fun e => hAQ.not_mem (π.injective e ▸ hy)
          · intro e
            have hm : {f} ∈ Pachner.link K {v} :=
              hlink ▸ ⟨{y}, hy, (image_singleton π y).trans (by rw [e])⟩
            exact hf _ hm.2 (mem_union_right _ (mem_singleton_self f))
        · intro y hy
          rw [image_singleton, mem_singleton, Equiv.trans_apply, Equiv.swap_apply_left] at hy
          subst hy
          exact ⟨hfS.2, fun h => hf _ h (mem_insert_of_mem (mem_singleton_self _))⟩
        · rw [image_singleton, Equiv.trans_apply, Equiv.swap_apply_left] at h
          exact hf _ h (mem_singleton_self f)
        · rw [image_singleton, mem_singleton, Equiv.trans_apply, Equiv.swap_apply_left]
          exact Ne.symm hfS.1
    refine hmov.conj_swap hvne hao ?_
    have hK' := hmov.isFiniteComplex hK
    have hlinks' := hmov.sphereLinks hlinks
    rw [hlink₀] at hlink'
    have hinj : Set.InjOn π' (Set.univ : Set V) := π'.injective.injOn
    have hex := hAQ.rename (f := π') hinj (fun _ _ => Set.subset_univ _) (Set.subset_univ _)
    set A' := A.image π'
    set Q' := Q.image π'
    have hA'l : A' ∈ Pachner.link K' {v} := hlink' ▸ hex.mem
    have hvA : v ∉ A' := disjoint_singleton_left.1 hA'l.1
    have hinner' : ∀ x ∈ A', {o, x} ∉ K := fun x hx => hinner x <| by
      rw [hlink₀, ← hlink']
      exact (hK'.link hv').mem_of_subset hA'l (singleton_subset_iff.2 hx)
    have hvQ' : v ∉ Q' := fun h => (hQv v h).1 rfl
    have hiff : ∀ w, Disjoint (insert v A') w →
        (insert v A' ∪ w ∈ K' ↔ A' ∪ w ∈ Pachner.rename π' L₁) := fun w hw => by
      rw [← hlink', Pachner.mem_link, insert_eq, union_assoc, iff_and_self]
      exact fun _ => disjoint_union_right.2 ⟨hA'l.1, (disjoint_insert_left.1 hw).1 |>
        disjoint_singleton_left.2⟩
    have hKex : Pachner.IsExchange K' (insert v A') Q' :=
      { nonempty_left := insert_nonempty _ _
        nonempty_right := hex.nonempty_right
        disjoint := disjoint_insert_left.2 ⟨hvQ', hex.disjoint⟩
        mem := by
          have := hA'l.2
          rwa [← insert_eq] at this
        not_mem := hQK'
        union_mem := fun t ht hQt hm => by
          rw [hiff t ht]
          exact hex.union_mem t (disjoint_insert_left.1 ht).2 hQt
            ((hiff _ (ht.mono_right sdiff_subset)).1 hm) }
    have hstep' : Move o (d + 1) K' (Pachner.exchange K' (insert v A') Q') := by
      refine ⟨hK', _, _, hKex, fun n hn => ?_, ?_,
        fun h => hne ho (hQv o h).2 rfl, rfl⟩
      · obtain rfl := Option.mem_some.1 hn
        refine ⟨?_, fun w h₁ h₂ hm => ?_⟩
        · rw [card_insert_of_notMem hvA, card_image_of_injective _ π'.injective,
            card_image_of_injective _ π'.injective]
          omega
        · obtain ⟨w, rfl⟩ : ∃ s : Finset V, s.image π' = w :=
            ⟨w.image π'.symm, by rw [image_image, Equiv.self_comp_symm, image_id]⟩
          rw [hiff _ h₁, ← image_union, Pachner.rename,
            (image_injective π'.injective).mem_set_image] at hm
          have h₃ := (disjoint_insert_left.1 h₁).2
          rw [disjoint_image π'.injective] at h₃ h₂
          rw [hempty w h₃ h₂ hm, image_empty]
      · rw [mem_insert, not_or]
        exact ⟨hvne.symm, fun h => hne ho (hinner' o h) rfl⟩
    have hQv' : ¬Q' ⊆ {v} := fun h => by
      obtain ⟨y, hy⟩ := hex.nonempty_right
      exact hvQ' (mem_singleton.1 (h hy) ▸ hy)
    have hnew : Pachner.link (Pachner.exchange K' (insert v A') Q') {v} =
        Pachner.rename π' L₀ := by
      rw [Pachner.link_exchange hKex hK' hQv', hlink',
        sdiff_singleton_eq_erase, sdiff_singleton_eq_erase, erase_insert hvA,
        erase_eq_of_notMem hvQ', hL₀eq, Pachner.rename_exchange hinj
          (fun _ _ => Set.subset_univ _) (Set.subset_univ _) (Set.subset_univ _)]
    refine (Moves.single hstep').conj_swap hvne hao (ih π' _ hstep'.isFiniteComplex
      (hstep'.sphereLinks hlinks') ((Moves.single hstep').apex_mem (hmov.apex_mem ho))
      ⟨fun h => ?_, Or.inl hv'⟩ ?_ (forall_notMem_exchange ha' hQa) hnew fun x hx => ?_)
    · obtain ⟨y, hy⟩ := hex.nonempty_left
      exact hvA (mem_singleton.1 (h (mem_insert_of_mem hy)) ▸ hy)
    · rwa [hstep'.mem_iff_of_apex_mem (mem_insert_self o _),
        hmov.mem_iff_of_apex_mem (mem_insert_self o _)]
    · rw [hstep'.mem_iff_of_apex_mem (mem_insert_self o _),
        hmov.mem_iff_of_apex_mem (mem_insert_self o _)]
      rw [hnew, hL₀eq, Pachner.rename_exchange hinj
        (fun _ _ => Set.subset_univ _) (Set.subset_univ _) (Set.subset_univ _)] at hx
      by_cases hxQ : x ∈ Q'
      · exact (hQv x hxQ).2
      refine hinner x ?_
      rw [hlink₀]
      refine hx.2.elim id fun hm => (hL₁.rename π').mem_of_subset hm ?_
      exact singleton_subset_iff.2 (mem_union_right _ (mem_sdiff.2 ⟨mem_singleton_self x, hxQ⟩))

/-- A vertex not joined to `o` can be given any unused name by moves. -/
theorem carriesRename_swap (hK : Pachner.IsFiniteComplex K) (hlinks : SphereLinks o (d + 1) K)
    (hd : 1 ≤ d) (ho : {o} ∈ K) {v a : V} (hv : {v} ∈ K) (hvo : {o, v} ∉ K)
    (ha : ∀ t ∈ K, a ∉ t) : CarriesRename o d (Equiv.swap v a) K := by
  classical
  have hvne : v ≠ o := by
    rintro rfl
    exact hvo (by rwa [insert_eq_of_mem (mem_singleton_self v)])
  have hao : a ≠ o := fun e => ha _ ho (e ▸ mem_singleton_self a)
  obtain ⟨U, hU⟩ := hK.bounded
  suffices key : ∀ W : Finset V, ∀ K : Set (Finset V), Pachner.IsFiniteComplex K →
      SphereLinks o (d + 1) K → {o} ∈ K → {v} ∈ K → {o, v} ∉ K → (∀ t ∈ K, a ∉ t) →
      (∀ x, {v, x} ∈ K → {o, x} ∈ K → x ∈ W) →
      CarriesRename o d (Equiv.swap v a) K from
    key U K hK hlinks ho hv hvo ha fun x hx _ =>
      hU _ hx (mem_insert_of_mem (mem_singleton_self x))
  clear! K U
  intro W
  induction W using Finset.induction_on with
  | empty =>
    intro K hK hlinks ho hv hvo ha hW
    refine carriesRename_swap_of_inner hd (hlinks v hvne hv) (Equiv.refl V) K hK hlinks ho hv hvo
      ha (by rw [Equiv.coe_refl, Pachner.rename_id]) fun x hx hox => ?_
    have := hx.2
    rw [← insert_eq] at this
    exact notMem_empty x (hW x this hox)
  | insert x W hxW ih =>
    intro K hK hlinks ho hv hvo ha hW
    by_cases hx : {v, x} ∈ K ∧ {o, x} ∈ K
    swap
    · exact ih K hK hlinks ho hv hvo ha fun y hy hy' =>
        (mem_insert.1 (hW y hy hy')).resolve_left fun e => hx (e ▸ ⟨hy, hy'⟩)
    obtain ⟨hvx, hox⟩ := hx
    have hne : v ≠ x := fun e => hvo (e ▸ hox)
    have hoB : insert o {v, x} ∉ K := fun h =>
      hvo (hK.mem_of_subset h
        (insert_subset_insert o (singleton_subset_iff.2 (mem_insert_self v _))))
    have hxo : x ≠ o := fun e => hvo (by rwa [e, pair_comm] at hvx)
    obtain ⟨hcard, hsph⟩ := hlinks.isSphere_link hK (by omega) (insert_nonempty v {x})
      (by simp [hvne.symm, hxo.symm]) hvx
    obtain ⟨c, hcS, hc⟩ := hK.exists_fresh {a, v}
    simp only [mem_insert, mem_singleton, not_or] at hcS
    have hmov := (moves_exchange_singleton hK ho (card_pair hne).ge hvx hoB hcard hsph hc).moves
    refine hmov.conj_swap hvne hao (ih _ (hmov.isFiniteComplex hK) (hmov.sphereLinks hlinks)
      (hmov.apex_mem ho) ⟨fun h => ?_, Or.inl hv⟩
      (fun h => hvo ((hmov.mem_iff_of_apex_mem (mem_insert_self o _)).1 h))
      (forall_notMem_exchange ha (notMem_singleton.2 (Ne.symm hcS.1))) fun y hy hy' => ?_)
    · exact hne (mem_singleton.1 (h (mem_insert_of_mem (mem_singleton_self x)))).symm
    · rw [hmov.mem_iff_of_apex_mem (mem_insert_self o _)] at hy'
      have hyc : y ≠ c := fun e => hc _ hy' (e ▸ mem_insert_of_mem (mem_singleton_self y))
      have hyK : {v, y} ∈ K := hy.2.elim id fun hm => hK.mem_of_subset hm (insert_subset
        (mem_union_left _ (mem_insert_self v _)) (singleton_subset_iff.2 (mem_union_right _
          (mem_sdiff.2 ⟨mem_insert_of_mem (mem_singleton_self y), notMem_singleton.2 hyc⟩))))
      refine (mem_insert.1 (hW y hyK hy')).resolve_left fun e => hy.1 ?_
      rw [e]

/-- A renaming fixing `o` and the vertices joined to it is carried by moves. -/
theorem carriesRename (hK : Pachner.IsFiniteComplex K) (hlinks : SphereLinks o (d + 1) K)
    (hd : 1 ≤ d) (ho : {o} ∈ K) (π : Equiv.Perm V) (hπo : π o = o)
    (hπ : ∀ x, {o, x} ∈ K → π x = x) : CarriesRename o d π K := by
  classical
  obtain ⟨U, hU⟩ := hK.bounded
  suffices key : ∀ n, ∀ (K : Set (Finset V)) (π : Equiv.Perm V) (M : Finset V),
      Pachner.IsFiniteComplex K → SphereLinks o (d + 1) K → {o} ∈ K → π o = o →
      (∀ x, {o, x} ∈ K → π x = x) → (∀ x, x ∈ M ↔ {x} ∈ K ∧ π x ≠ x) → M.card = n →
      CarriesRename o d π K from
    key _ K π (U.filter fun x => {x} ∈ K ∧ π x ≠ x) hK hlinks ho hπo hπ (fun x => by
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun h => hU _ h.1 (mem_singleton_self x)) rfl
  clear! K U π
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  -- a vertex that goes to an unused name
  have step : ∀ (K : Set (Finset V)) (π : Equiv.Perm V) (M : Finset V),
      Pachner.IsFiniteComplex K → SphereLinks o (d + 1) K → {o} ∈ K → π o = o →
      (∀ x, {o, x} ∈ K → π x = x) → (∀ x, x ∈ M ↔ {x} ∈ K ∧ π x ≠ x) → M.card = n →
      (∃ x ∈ M, {π x} ∉ K) → CarriesRename o d π K := by
    rintro K π M hK hlinks ho hπo hπ hM hn ⟨x, hxM, hx'⟩
    obtain ⟨hx, hπx⟩ := (hM x).1 hxM
    have hfresh : ∀ t ∈ K, π x ∉ t := fun t ht hm =>
      hx' (hK.mem_of_subset ht (singleton_subset_iff.2 hm))
    have hox : {o, x} ∉ K := fun h => hπx (hπ x h)
    have hcar := carriesRename_swap hK hlinks hd ho hx hox hfresh
    have hmov := hcar.1
    set τ := Equiv.swap x (π x)
    have hxo : x ≠ o := fun e => hπx (by rw [e, hπo])
    have hπxo : π x ≠ o := fun e => hx' (e ▸ ho)
    have hτ : ∀ y, {y} ∈ Pachner.rename τ K → y = π x ∨ (y ≠ x ∧ {y} ∈ K) := by
      rintro y ⟨s, hs, e⟩
      obtain ⟨z, rfl⟩ : ∃ z, s = {z} := card_eq_one.1 <| by
        rw [← card_image_of_injective s τ.injective]
        exact (congrArg Finset.card e).trans (card_singleton y)
      obtain rfl : τ z = y := singleton_injective ((image_singleton τ z).symm.trans e)
      rcases eq_or_ne z x with rfl | hzx
      · exact Or.inl (Equiv.swap_apply_left _ _)
      · have hzπ : z ≠ π x := fun e => hx' (e ▸ hs)
        rw [Equiv.swap_apply_of_ne_of_ne hzx hzπ]
        exact Or.inr ⟨hzx, hs⟩
    have hfix : ∀ y, y ≠ x → y ≠ π x → (τ.trans π) y = π y := fun y h₁ h₂ => by
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    have hfixπ : (τ.trans π) (π x) = π x := by rw [Equiv.trans_apply, Equiv.swap_apply_right]
    have hcard : (M.erase x).card < n := by
      have := card_erase_lt_of_mem hxM
      omega
    refine hcar.trans (IH _ hcard _ (τ.trans π) (M.erase x) (hmov.isFiniteComplex hK)
      (hmov.sphereLinks hlinks) (hmov.apex_mem ho)
      (by rw [hfix o hxo.symm hπxo.symm, hπo]) (fun y hy => ?_) (fun y => ?_) rfl)
    · rw [hmov.mem_iff_of_apex_mem (mem_insert_self o _)] at hy
      have h₁ : y ≠ x := fun e => hox (e ▸ hy)
      have h₂ : y ≠ π x := fun e =>
        hfresh _ hy (e ▸ mem_insert_of_mem (mem_singleton_self y))
      rw [hfix y h₁ h₂, hπ y hy]
    · rw [mem_erase, hM]
      constructor
      · rintro ⟨hyx, hy, hπy⟩
        have hyπ : y ≠ π x := fun e => hx' (e ▸ hy)
        refine ⟨⟨{y}, hy, (image_singleton τ y).trans ?_⟩, by rwa [hfix y hyx hyπ]⟩
        rw [Equiv.swap_apply_of_ne_of_ne hyx hyπ]
      · rintro ⟨hy, hπy⟩
        rcases hτ y hy with rfl | ⟨hyx, hy⟩
        · exact absurd hfixπ hπy
        · refine ⟨hyx, hy, ?_⟩
          rwa [← hfix y hyx fun e => hx' (e ▸ hy)]
  intro K π M hK hlinks ho hπo hπ hM hn
  rcases M.eq_empty_or_nonempty with rfl | ⟨x, hxM⟩
  · exact CarriesRename.of_forall_fixed hK fun x hx => by
      by_contra h
      exact notMem_empty x ((hM x).2 ⟨hx, h⟩)
  by_cases hesc : ∃ x ∈ M, {π x} ∉ K
  · exact step K π M hK hlinks ho hπo hπ hM hn hesc
  -- otherwise the moved vertices are permuted: move one of them aside first
  simp only [not_exists, not_and, not_not] at hesc
  have hinto : ∀ y ∈ M, π y ∈ M := fun y hy => (hM _).2
    ⟨hesc y hy, fun e => ((hM y).1 hy).2 (π.injective e)⟩
  obtain ⟨z, hzM, hz⟩ : ∃ z ∈ M, π z = x := by
    have : M.image π = M := eq_of_subset_of_card_le (image_subset_iff.2 hinto)
      (card_image_of_injective M π.injective).ge
    rwa [← this, mem_image] at hxM
  obtain ⟨hx, hπx⟩ := (hM x).1 hxM
  have hox : {o, x} ∉ K := fun h => hπx (hπ x h)
  have hxo : x ≠ o := fun e => hπx (by rw [e, hπo])
  obtain ⟨U, hU⟩ := hK.bounded
  obtain ⟨c, hcS, hc⟩ := hK.exists_fresh (insert o (U.image π.symm ∪ U.image π ∪ U))
  simp only [mem_insert, mem_union, not_or] at hcS
  obtain ⟨hco, ⟨-, hcπ⟩, -⟩ := hcS
  have hcar := carriesRename_swap hK hlinks hd ho hx hox hc
  have hmov := hcar.1
  set τ := Equiv.swap x c
  have hcx : c ≠ x := fun e => hc _ hx (e ▸ mem_singleton_self c)
  have hτfix : ∀ y, {y} ∈ K → y ≠ x → τ y = y := fun y hy hyx =>
    Equiv.swap_apply_of_ne_of_ne hyx fun e => hc _ hy (e ▸ mem_singleton_self y)
  have hmem : ∀ y, {y} ∈ K → {τ y} ∈ Pachner.rename τ K := fun y hy =>
    ⟨{y}, hy, image_singleton _ _⟩
  refine hcar.trans (step _ (τ.trans π) (insert c (M.erase x)) (hmov.isFiniteComplex hK)
    (hmov.sphereLinks hlinks) (hmov.apex_mem ho) ?_ (fun y hy => ?_) (fun y => ?_) ?_ ?_)
  · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hxo.symm (Ne.symm hco), hπo]
  · rw [hmov.mem_iff_of_apex_mem (mem_insert_self o _)] at hy
    have hyK : {y} ∈ K := hK.mem_of_subset hy (subset_insert _ _)
    rw [Equiv.trans_apply, hτfix y hyK fun e => hox (e ▸ hy), hπ y hy]
  · have hcπx : π x ≠ c := fun e => hcπ (e ▸ mem_image_of_mem π (hU _ hx (mem_singleton_self x)))
    rw [mem_insert, mem_erase, hM]
    constructor
    · rintro (rfl | ⟨hyx, hy, hπy⟩)
      · refine ⟨?_, ?_⟩
        · have := hmem x hx
          rwa [Equiv.swap_apply_left] at this
        · rwa [Equiv.trans_apply, Equiv.swap_apply_right]
      · refine ⟨?_, by rwa [Equiv.trans_apply, hτfix y hy hyx]⟩
        have := hmem y hy
        rwa [hτfix y hy hyx] at this
    · rintro ⟨⟨s, hs, e⟩, hπy⟩
      obtain ⟨w, rfl⟩ : ∃ w, s = {w} := card_eq_one.1 <| by
        rw [← card_image_of_injective s τ.injective]
        exact (congrArg Finset.card e).trans (card_singleton y)
      obtain rfl : τ w = y := singleton_injective ((image_singleton τ w).symm.trans e)
      rcases eq_or_ne w x with rfl | hwx
      · exact Or.inl (Equiv.swap_apply_left _ _)
      · rw [Equiv.trans_apply, hτfix w hs hwx, hτfix w hs hwx] at hπy
        rw [hτfix w hs hwx]
        exact Or.inr ⟨hwx, hs, hπy⟩
  · have hcM : c ∉ M.erase x := fun h =>
      hc _ ((hM c).1 (mem_of_mem_erase h)).1 (mem_singleton_self c)
    rw [card_insert_of_notMem hcM, card_erase_add_one hxM, hn]
  · have hzx : z ≠ x := fun e => hπx (by rw [← e, hz, e])
    refine ⟨z, mem_insert_of_mem (mem_erase.2 ⟨hzx, hzM⟩), fun ⟨s, hs, e⟩ => ?_⟩
    rw [Equiv.trans_apply, hτfix z ((hM z).1 hzM).1 hzx, hz] at e
    obtain ⟨w, hw, hwx⟩ := mem_image.1 (e.symm ▸ mem_singleton_self x)
    rcases eq_or_ne w x with rfl | hne
    · exact hcx ((Equiv.swap_apply_left w c).symm.trans hwx)
    · refine hne ?_
      rwa [hτfix w (hK.mem_of_subset hs (singleton_subset_iff.2 hw)) hne] at hwx

end DefectTQFT.Away
