/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.Flat
import Canon.Lemmas.DefectTQFT.Pachner.Away.Exchange

/-!
# Chains of oriented complexes with flat degrees

An oriented complex with flat degrees changes by bistellar moves away from `o` that keep the
degrees of the common edges, by gauges and by renamings. An exchange away from `o` is such a
chain: the orientation and the degrees after it are fixed by their values off the exchange, the
latter up to a gauge, as both sides meet after starring the two faces of the exchange at one new
vertex.

## Main definitions

* `DefectTQFT.Away.LabelledStep`, `DefectTQFT.Away.LabelledChain`: the steps and their chains.

## Main results

* `DefectTQFT.Away.IsFlatOff.exists_exchange`: an exchange carries flat degrees.
* `DefectTQFT.Away.labelledChain_exchange`: it is a chain.
-/

open Finset Function
open StateSum (gaugeDeg IsFlatOn)

namespace DefectTQFT.Away

variable {V : Type*} [DecidableEq V] {G : Type*} [Group G] {o : V} {n : ℕ}
  {K L : Set (Finset V)}

/-- The degrees read through a map of the vertices. -/
def pullDeg {U : Type*} (f : U → V) (h : V → V → G) : U → U → G :=
  fun u v => h (f u) (f v)

variable (V G n) in
/-- An oriented complex with degrees. -/
abbrev LabelState : Type _ :=
  Set (Finset V) × ((Fin (n + 1) → V) → ℤ) × (V → V → G)

/-- A change of oriented complexes with flat degrees: a bistellar move away from `o` that keeps
the degrees of the common edges, a gauge, or a renaming that fixes `o` and its neighbours. -/
def LabelledStep (o : V) (s t : LabelState V G n) : Prop :=
  IsFlatOff o s.1 s.2.2 ∧ IsFlatOff o t.1 t.2.2 ∧
    ((SignedMove o n (s.1, s.2.1) (t.1, t.2.1) ∧ AgreeEdges o s.1 t.1 s.2.2 t.2.2) ∨
      (t.1 = s.1 ∧ t.2.1 = s.2.1 ∧ GaugeEquiv o s.1 s.2.2 t.2.2) ∨
      ∃ π : Equiv.Perm V, π o = o ∧ (∀ x, {o, x} ∈ s.1 → π x = x) ∧
        t.1 = Pachner.rename π s.1 ∧ t.2.1 = pushCycle π s.2.1 ∧ t.2.2 = pullDeg π.symm s.2.2)

/-- Chains of such changes. -/
def LabelledChain (o : V) (s t : LabelState V G n) : Prop :=
  Relation.ReflTransGen (LabelledStep o) s t

/-- A change can be undone. -/
theorem LabelledStep.symm {s t : LabelState V G n} (h : LabelledStep o s t) :
    LabelledStep o t s := by
  refine ⟨h.2.1, h.1, ?_⟩
  rcases h.2.2 with ⟨hm, hag⟩ | ⟨h₁, h₂, hg⟩ | ⟨π, hπo, hπ, h₁, h₂, h₃⟩
  · exact Or.inl ⟨hm.symm, hag.symm⟩
  · exact Or.inr (Or.inl ⟨h₁.symm, h₂.symm, h₁ ▸ hg.symm⟩)
  · refine Or.inr (Or.inr ⟨π.symm, π.symm_apply_eq.2 hπo.symm, fun x hx => ?_, ?_, ?_, ?_⟩)
    · rw [h₁] at hx
      obtain ⟨w, hw, he⟩ := hx
      have hox : {o, π.symm x} ∈ s.1 := by
        have e := congrArg (fun w : Finset V => w.image π.symm) he
        simp only [image_image, Equiv.symm_comp_self, image_id, image_insert, image_singleton,
          π.symm_apply_eq.2 hπo.symm] at e
        rwa [← e]
      exact (hπ _ hox).symm.trans (π.apply_symm_apply x)
    · rw [h₁, Pachner.rename_rename, Equiv.symm_comp_self, Pachner.rename_id]
    · funext g
      rw [h₂, pushCycle, pushCycle, Equiv.symm_symm, ← comp_assoc, Equiv.symm_comp_self, id_comp]
    · funext u v
      simp [h₃, pullDeg]

namespace LabelledChain

variable {s t u : LabelState V G n}

/-- The empty chain. -/
protected theorem refl : LabelledChain o s s :=
  Relation.ReflTransGen.refl

/-- One change is a chain. -/
theorem single (h : LabelledStep o s t) : LabelledChain o s t :=
  Relation.ReflTransGen.single h

/-- Chains compose. -/
theorem trans (h : LabelledChain o s t) (h' : LabelledChain o t u) : LabelledChain o s u :=
  Relation.ReflTransGen.trans h h'

/-- Chains can be reversed. -/
theorem symm (h : LabelledChain o s t) : LabelledChain o t s := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact (single hstep.symm).trans ih

end LabelledChain

/-- A chain of moves that keeps faces carries orientations and flat degrees, keeping both
there. -/
theorem KeepingMoves.exists_labelled {C : Set (Finset V)} (h : KeepingMoves o (n + 1) C K L)
    {ω : (Fin (n + 1) → V) → ℤ} (hω : IsTopCycle n K ω) {d : V → V → G}
    (hd : IsFlatOff o K d) :
    ∃ (ω' : (Fin (n + 1) → V) → ℤ) (d' : V → V → G),
      LabelledChain o (K, ω, d) (L, ω', d') ∧ IsTopCycle n L ω' ∧ IsFlatOff o L d' ∧
        (∀ g, univ.image g ∈ C → ω' g = ω g) ∧
        ∀ u v, u ≠ o → v ≠ o → {u, v} ∈ C → d' u v = d u v := by
  induction h with
  | refl => exact ⟨ω, d, .refl, hω, hd, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  | tail _ hstep ih =>
    obtain ⟨ω₁, d₁, hch, hω₁, hd₁, hC₁, hC₁'⟩ := ih
    obtain ⟨hK, A, Q, hAQ, hadm, hoA, hoQ, hC, rfl⟩ := hstep
    obtain ⟨ω₂, hω₂, hag⟩ := hω₁.exists_agree hK hAQ hadm
    obtain ⟨d₂, hd₂, hage⟩ := hd₁.exists_move hK hAQ hadm hoA
    refine ⟨ω₂, d₂, hch.trans (.single ⟨hd₁, hd₂, Or.inl ⟨⟨hK, hω₁, hω₂, A, Q, hAQ, hadm, hoA,
      hoQ, rfl, hag⟩, hage⟩⟩), hω₂, hd₂, fun g hg => ?_, fun u v hu hv huv => ?_⟩
    · rw [hag g (hC _ hg).2 (hAQ.not_subset hK (hC _ hg).1), hC₁ g hg]
    · rw [hage u v hu hv (hC _ huv).1 ⟨(hC _ huv).2, Or.inl (hC _ huv).1⟩, hC₁' u v hu hv huv]

/-- A chain of moves that keeps faces carries flat degrees. -/
theorem KeepingMoves.exists_flat {C : Set (Finset V)} (h : KeepingMoves o (n + 1) C K L)
    {d : V → V → G} (hd : IsFlatOff o K d) :
    ∃ d', IsFlatOff o L d' ∧ ∀ u v, u ≠ o → v ≠ o → {u, v} ∈ C → d' u v = d u v := by
  obtain ⟨-, d', -, -, hd', -, hC⟩ := h.exists_labelled (isTopCycle_zero K) hd
  exact ⟨d', hd', hC⟩

/-- A face off the new vertex of a starring is old. -/
theorem mem_of_mem_exchange_singleton (hK : Pachner.IsFiniteComplex K) {A t : Finset V} {a : V}
    (ht : t ∈ Pachner.exchange K A {a}) (hat : a ∉ t) : t ∈ K :=
  ht.2.elim id fun hm => hK.mem_of_subset hm fun _ hx =>
    mem_union_right _ (mem_sdiff.2 ⟨hx, fun hxa => hat (mem_singleton.1 hxa ▸ hx)⟩)

variable [Infinite V]

/-- A face that makes no face with `o` is starred at an unused vertex by a chain, which is that
of any orientation and flat degrees agreeing with the given ones off the face. -/
theorem labelledChain_star (hn : 2 ≤ n) (hK : Pachner.IsFiniteComplex K)
    (hlinks : SphereLinks o (n + 1) K) (ho : {o} ∈ K) {A : Finset V} (hAK : A ∈ K)
    (hoA : insert o A ∉ K) {a : V} (ha : ∀ t ∈ K, a ∉ t) :
    (∀ d : V → V → G, IsFlatOff o K d → ∃ dM, IsFlatOff o (Pachner.exchange K A {a}) dM ∧
      AgreeEdges o K (Pachner.exchange K A {a}) d dM) ∧
    (∀ dM : V → V → G, IsFlatOff o (Pachner.exchange K A {a}) dM → ∃ d, IsFlatOff o K d ∧
      AgreeEdges o K (Pachner.exchange K A {a}) d dM) ∧
    ∀ (ω ωM : (Fin (n + 1) → V) → ℤ) (d dM : V → V → G), IsTopCycle n K ω →
      IsTopCycle n (Pachner.exchange K A {a}) ωM → Agree A {a} ω ωM → IsFlatOff o K d →
      IsFlatOff o (Pachner.exchange K A {a}) dM →
      AgreeEdges o K (Pachner.exchange K A {a}) d dM →
      LabelledChain o (K, ω, d) (Pachner.exchange K A {a}, ωM, dM) := by
  classical
  have hA : A.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    exact hoA (by simpa using ho)
  have hoA' : o ∉ A := fun h => hoA ((insert_eq_of_mem h).symm ▸ hAK)
  have hao : a ≠ o := fun e => ha _ ho (e ▸ mem_singleton_self a)
  have hM := hK.exchange hA {a}
  set M := Pachner.exchange K A {a}
  have hoaM : {o, a} ∉ M := fun h => h.2.elim (fun h => ha _ h (by simp)) fun h =>
    hoA (hK.mem_of_subset h (insert_subset (mem_union_right _ (mem_sdiff.2
      ⟨mem_insert_self o _, notMem_singleton.2 hao.symm⟩)) subset_union_left))
  have hMlinks : SphereLinks o (n + 1) M :=
    (carries_exchange hK hlinks (by omega) ho (Pachner.isExchange_singleton hA hAK ha) hoA
      (notMem_singleton.2 hao.symm)).moves.sphereLinks hlinks
  -- one chain from every state, and the degrees carried back
  suffices key : (∀ (ω : (Fin (n + 1) → V) → ℤ) (d : V → V → G), IsTopCycle n K ω →
      IsFlatOff o K d → ∃ (ωM : (Fin (n + 1) → V) → ℤ) (dM : V → V → G),
        LabelledChain o (K, ω, d) (M, ωM, dM) ∧ IsTopCycle n M ωM ∧ Agree A {a} ω ωM ∧
          IsFlatOff o M dM ∧ AgreeEdges o K M d dM) ∧
      ∀ dM : V → V → G, IsFlatOff o M dM → ∃ d, IsFlatOff o K d ∧ AgreeEdges o K M d dM by
    obtain ⟨hfwd, hbwd⟩ := key
    refine ⟨fun d hd => ?_, hbwd, fun ω ωM d dM hω hωM hag hd hdM hage => ?_⟩
    · obtain ⟨-, dM, -, -, -, hdM, hage⟩ := hfwd 0 d (isTopCycle_zero K) hd
      exact ⟨dM, hdM, hage⟩
    obtain ⟨ω₁, d₁, hch, hω₁, hag₁, hd₁, hage₁⟩ := hfwd ω d hω hd
    obtain rfl : ωM = ω₁ := hω₁.eq_of_agree hωM (fun t ht => ht.1) (singleton_nonempty a)
      fun g h₁ h₂ => (hag g h₁ h₂).trans (hag₁ g h₁ h₂).symm
    refine hch.trans (.single ⟨hd₁, hdM, Or.inr (Or.inl ⟨rfl, rfl, ?_⟩)⟩)
    refine gaugeEquiv_of_agree_off hn hM hMlinks hao hoaM hd₁ hdM
      fun u v hu hv hua hva huv => ?_
    have hold := mem_of_mem_exchange_singleton hK huv (by simp [hua.symm, hva.symm])
    exact (hage u v hu hv hold huv).trans (hage₁ u v hu hv hold huv).symm
  by_cases hA2 : 2 ≤ A.card
  · obtain ⟨hcard, hsph⟩ := hlinks.isSphere_link hK (by omega) hA hoA' hAK
    have hmoves := moves_exchange_singleton hK ho hA2 hAK hoA hcard hsph ha
    refine ⟨fun ω d hω hd => ?_, fun dM hdM => ?_⟩
    · obtain ⟨ωM, dM, hch, hωM, hdM, hC, hC'⟩ := hmoves.exists_labelled hω hd
      refine ⟨ωM, dM, hch, hωM, fun g hAg hag => ?_, hdM, fun u v hu hv huv huv' =>
        hC' u v hu hv ⟨huv, huv'.1⟩⟩
      by_cases hg : univ.image g ∈ K
      · exact hC g ⟨hg, hAg⟩
      rw [show ω g = 0 from by_contra fun e => hg (hω.mem_of_ne_zero g e).2]
      by_contra hne
      exact hg (mem_of_mem_exchange_singleton hK (hωM.mem_of_ne_zero g hne).2
        (by simpa using hag))
    · obtain ⟨d, hd, hC⟩ := hmoves.symm.exists_flat hdM
      exact ⟨d, hd, fun u v hu hv huv huv' => (hC u v hu hv ⟨huv, huv'.1⟩).symm⟩
  obtain ⟨x, rfl⟩ : ∃ x, A = {x} := card_eq_one.1 (by have := hA.card_pos; omega)
  have hxa : x ≠ a := fun e => ha _ hAK (e ▸ mem_singleton_self x)
  have hxo : o ≠ x := fun e => hoA' (mem_singleton.2 e)
  set τ := Equiv.swap x a
  have hMeq : M = Pachner.rename τ K := Pachner.exchange_singleton_singleton hK ha hxa
  have hτo : τ o = o := Equiv.swap_apply_of_ne_of_ne hxo hao.symm
  have hτ : ∀ y, {o, y} ∈ K → τ y = y := fun y hy =>
    Equiv.swap_apply_of_ne_of_ne (fun e => hoA (e ▸ hy)) fun e => ha _ hy (by simp [e])
  have hττ : (⇑τ ∘ ⇑τ) = id := funext fun z => Equiv.swap_apply_self x a z
  have hflat : ∀ {X : Set (Finset V)} {d : V → V → G}, IsFlatOff o X d →
      IsFlatOff o (Pachner.rename τ X) (pullDeg τ d) := by
    rintro X d hd _ ⟨t, ht, rfl⟩ hot
    refine (hd t ht fun h => hot (hτo ▸ mem_image_of_mem τ h)).comp fun y hy => ?_
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
    simpa [τ] using hz
  refine ⟨fun ω d hω hd => ⟨pushCycle τ ω, pullDeg τ d, ?_, ?_, ?_, ?_, ?_⟩, fun dM hdM => ?_⟩
  · refine .single ⟨hd, hMeq ▸ hflat hd, Or.inr (Or.inr ⟨τ, hτo, hτ, hMeq, rfl, ?_⟩)⟩
    rw [Equiv.symm_swap]
  · exact hMeq ▸ hω.push τ
  · intro g hxg hag
    rw [singleton_subset_iff] at hxg hag
    refine congrArg ω (funext fun i => Equiv.swap_apply_of_ne_of_ne (fun e => hxg ?_)
      fun e => hag ?_) <;> exact e ▸ mem_image_of_mem g (mem_univ i)
  · exact hMeq ▸ hflat hd
  · intro u v _ _ huv huv'
    have hux : ∀ w ∈ ({u, v} : Finset V), τ w = w := fun w hw => Equiv.swap_apply_of_ne_of_ne
      (fun e => huv'.1 (singleton_subset_iff.2 (e ▸ hw))) fun e => ha _ huv (e ▸ hw)
    simp [pullDeg, hux u (by simp), hux v (by simp)]
  · refine ⟨pullDeg τ dM, ?_, fun u v _ _ huv huv' => ?_⟩
    · have := hflat (hMeq ▸ hdM)
      rwa [Pachner.rename_rename, hττ, Pachner.rename_id] at this
    · have hux : ∀ w ∈ ({u, v} : Finset V), τ w = w := fun w hw => Equiv.swap_apply_of_ne_of_ne
        (fun e => huv'.1 (singleton_subset_iff.2 (e ▸ hw))) fun e => ha _ huv (e ▸ hw)
      simp [pullDeg, hux u (by simp), hux v (by simp)]

/-- The meeting point of an exchange: both sides starred at one unused vertex. -/
theorem exists_meeting (hn : 2 ≤ n) (hK : Pachner.IsFiniteComplex K)
    (hlinks : SphereLinks o (n + 1) K) (ho : {o} ∈ K) {A Q : Finset V}
    (hAQ : Pachner.IsExchange K A Q) (hoA : insert o A ∉ K) (hoQ : o ∉ Q) :
    ∃ a, (∀ t ∈ K, a ∉ t) ∧ (∀ t ∈ Pachner.exchange K A Q, a ∉ t) ∧
      SphereLinks o (n + 1) (Pachner.exchange K A Q) ∧ {o} ∈ Pachner.exchange K A Q ∧
      insert o Q ∉ Pachner.exchange K A Q ∧
      Pachner.exchange (Pachner.exchange K A Q) Q {a} = Pachner.exchange K A {a} := by
  obtain ⟨a, haS, ha⟩ := hK.exists_fresh (insert o (A ∪ Q))
  simp only [mem_insert, mem_union, not_or] at haS
  obtain ⟨-, haA, haQ⟩ := haS
  have hm := (carries_exchange hK hlinks (by omega) ho hAQ hoA hoQ).moves
  exact ⟨a, ha, forall_notMem_exchange ha haQ, hm.sphereLinks hlinks, hm.apex_mem ho,
    fun h => hAQ.not_subset hK ((hm.mem_iff_of_apex_mem (mem_insert_self o Q)).1 h)
      (subset_insert o Q), hAQ.exchange_singleton hK haA haQ⟩

/-- **An exchange carries flat degrees.** -/
theorem IsFlatOff.exists_exchange (hn : 2 ≤ n) {d : V → V → G} (hd : IsFlatOff o K d)
    (hK : Pachner.IsFiniteComplex K) (hlinks : SphereLinks o (n + 1) K) (ho : {o} ∈ K)
    {A Q : Finset V} (hAQ : Pachner.IsExchange K A Q) (hoA : insert o A ∉ K) (hoQ : o ∉ Q) :
    ∃ d', IsFlatOff o (Pachner.exchange K A Q) d' ∧
      AgreeEdges o K (Pachner.exchange K A Q) d d' := by
  obtain ⟨a, ha, haL, hLlinks, hoL, hoQL, he⟩ := exists_meeting hn hK hlinks ho hAQ hoA hoQ
  obtain ⟨dM, hdM, hage⟩ := (labelledChain_star hn hK hlinks ho hAQ.mem hoA ha).1 d hd
  obtain ⟨d', hd', hage'⟩ := (labelledChain_star hn (hK.exchange hAQ.nonempty_left Q) hLlinks hoL
    (hAQ.symm hK).mem hoQL haL).2.1 dM (he ▸ hdM)
  rw [he] at hage'
  refine ⟨d', hd', fun u v hu hv huv huv' => ?_⟩
  have hM : {u, v} ∈ Pachner.exchange K A {a} := ⟨huv'.1, Or.inl huv⟩
  rw [← hage' u v hu hv huv' hM, hage u v hu hv huv hM]

/-- **An exchange is a chain.** Orientations that agree off the exchange and flat degrees that
agree on the common edges are joined. -/
theorem labelledChain_exchange (hn : 2 ≤ n) (hK : Pachner.IsFiniteComplex K)
    (hlinks : SphereLinks o (n + 1) K) (ho : {o} ∈ K) {A Q : Finset V}
    (hAQ : Pachner.IsExchange K A Q) (hoA : insert o A ∉ K) (hoQ : o ∉ Q)
    {ω ω' : (Fin (n + 1) → V) → ℤ} (hω : IsTopCycle n K ω)
    (hω' : IsTopCycle n (Pachner.exchange K A Q) ω') (hag : Agree A Q ω ω') {d d' : V → V → G}
    (hd : IsFlatOff o K d) (hd' : IsFlatOff o (Pachner.exchange K A Q) d')
    (hage : AgreeEdges o K (Pachner.exchange K A Q) d d') :
    LabelledChain o (K, ω, d) (Pachner.exchange K A Q, ω', d') := by
  obtain ⟨a, ha, haL, hLlinks, hoL, hoQL, he⟩ := exists_meeting hn hK hlinks ho hAQ hoA hoQ
  obtain ⟨ωM, hωM, hagM, -⟩ := (carries_exchange hK hlinks (by omega) ho
    (Pachner.isExchange_singleton hAQ.nonempty_left hAQ.mem ha) hoA
    (notMem_singleton.2 fun e => ha _ ho (e ▸ mem_singleton_self o))).1 ω hω
  obtain ⟨hex, -, hchain⟩ := labelledChain_star (G := G) hn hK hlinks ho hAQ.mem hoA ha
  obtain ⟨dM, hdM, hageM⟩ := hex d hd
  have hL := hK.exchange hAQ.nonempty_left Q
  refine (hchain ω ωM d dM hω hωM hagM hd hdM hageM).trans (LabelledChain.symm ?_)
  have hchain' := (labelledChain_star (G := G) hn hL hLlinks hoL (hAQ.symm hK).mem hoQL haL).2.2
  rw [he] at hchain'
  refine hchain' ω' ωM d' dM hω' hωM (fun g hQg hag' => ?_) hd' hdM fun u v hu hv huv huv' => ?_
  · by_cases hAg : A ⊆ univ.image g
    · rw [show ωM g = 0 from by_contra fun e => (hωM.mem_of_ne_zero g e).2.1 hAg,
        show ω' g = 0 from by_contra fun e => (hω'.mem_of_ne_zero g e).2.1 hAg]
    · rw [hagM g hAg hag', hag g hAg hQg]
  · have hold := mem_of_mem_exchange_singleton hK huv' fun h => haL _ huv h
    rw [hageM u v hu hv hold huv', hage u v hu hv hold huv]

end DefectTQFT.Away
