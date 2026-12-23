/-
The complex obtained by capping the boundary of a filling.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Filling

/-!
# Capping a filling

Coning the boundary of a filling from a new vertex gives a complex all whose other vertices have
spheres as links: at a boundary vertex the link is joined to the suspension of a sphere.

* `DefectTQFT.capped B K`: `K` with the cone at `none` on `B`.
* `DefectTQFT.IsFilling.sphereLinks_capped`: its links.
-/

open Finset Pachner

namespace DefectTQFT

variable {V : Type*} [DecidableEq V] {B K L : Set (Finset V)} {A Q : Finset V} {n : ℕ}

/-- The complex `K` on the vertices `some x` with the cone on `B` at `none`. -/
def capped (B K : Set (Finset V)) : Set (Finset (Option V)) :=
  {s | eraseNone s ∈ K ∧ (none ∈ s → eraseNone s ∈ B)}

omit [DecidableEq V] in
/-- Membership in the capped complex. -/
theorem mem_capped {s : Finset (Option V)} :
    s ∈ capped B K ↔ eraseNone s ∈ K ∧ (none ∈ s → eraseNone s ∈ B) :=
  Iff.rfl

/-- The faces off the apex are those of the complex. -/
theorem base_capped : Away.base (capped B K) = K := by
  ext t
  simp [Away.base, mem_capped, eraseNone_image_some]

/-- The faces at the apex are those of the boundary. -/
theorem insert_none_mem_capped (hBK : B ⊆ K) {t : Finset V} :
    insert none (t.image some) ∈ capped B K ↔ t ∈ B := by
  have e : eraseNone (insert none (t.image some)) = t := by
    ext x
    simp
  rw [mem_capped, e]
  exact ⟨fun h => h.2 (mem_insert_self _ _), fun h => ⟨hBK h, fun _ => h⟩⟩

omit [DecidableEq V] in
/-- The capped complex is finite. -/
theorem isFiniteComplex_capped (hK : IsFiniteComplex K)
    (hB : ∀ ⦃s t⦄, s ∈ B → t ⊆ s → t ∈ B) : IsFiniteComplex (capped B K) where
  empty_mem := ⟨by simpa using hK.empty_mem, by simp⟩
  mem_of_subset {s t} hs hts := by
    have hsub : eraseNone t ⊆ eraseNone s := fun x hx =>
      mem_eraseNone.2 (hts (mem_eraseNone.1 hx))
    exact ⟨hK.mem_of_subset hs.1 hsub, fun h => hB (hs.2 (hts h)) hsub⟩
  bounded := by
    obtain ⟨U, hU⟩ := hK.bounded
    exact ⟨insertNone U, fun s hs x hx => by
      cases x with
      | none => exact none_mem_insertNone
      | some y => exact some_mem_insertNone.2 (hU _ hs.1 (mem_eraseNone.2 hx))⟩

/-- An exchange that respects the boundary caps to an exchange. -/
theorem isExchange_capped (h : IsExchange K A Q) (hBK : B ⊆ K)
    (hB : ∀ t, ¬Q ⊆ t → A ∪ t \ Q ∈ B → A ∪ t ∈ B) :
    IsExchange (capped B K) (A.image some) (Q.image some) ∧
      capped (exchange B A Q) (exchange K A Q) =
        exchange (capped B K) (A.image some) (Q.image some) := by
  have hinj : Function.Injective (some : V → Option V) := Option.some_injective V
  have hsub : ∀ {C : Finset V} {s : Finset (Option V)}, C.image some ⊆ s ↔ C ⊆ eraseNone s :=
    fun {C s} => by
      refine ⟨fun hs x hx => mem_eraseNone.2 (hs (mem_image_of_mem _ hx)), fun hs x hx => ?_⟩
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      exact mem_eraseNone.1 (hs hy)
  have herase : ∀ {C : Finset V} {s : Finset (Option V)},
      eraseNone (C.image some ∪ s \ Q.image some) = C ∪ eraseNone s \ Q := fun {C s} => by
    ext x
    simp
  have hnone : ∀ {C : Finset V} {s : Finset (Option V)},
      none ∈ C.image some ∪ s \ Q.image some ↔ none ∈ s := fun {C s} => by simp
  refine ⟨?_, ?_⟩
  · exact
    { nonempty_left := h.nonempty_left.image _
      nonempty_right := h.nonempty_right.image _
      disjoint := (disjoint_image hinj).2 h.disjoint
      mem := ⟨by simpa [eraseNone_image_some] using h.mem, by simp⟩
      not_mem := fun hm => h.not_mem (by simpa [eraseNone_image_some] using hm.1)
      union_mem := fun s _ hQs hm => by
        obtain ⟨hm, hcone⟩ := hm
        rw [herase] at hm hcone
        rw [hnone] at hcone
        have hQs' : ¬Q ⊆ eraseNone s := fun hs => hQs (hsub.2 hs)
        refine ⟨?_, fun hn => ?_⟩
        · rw [eraseNone_union, eraseNone_image_some]
          exact h.union_mem' hQs' hm
        · rw [eraseNone_union, eraseNone_image_some]
          exact hB _ hQs' (hcone (by simpa using hn)) }
  · ext s
    rw [mem_exchange, mem_capped, mem_capped, mem_capped, mem_exchange, mem_exchange, hsub,
      herase, hnone]
    by_cases hs : none ∈ s
    · simp only [hs, true_imp_iff]
      exact ⟨fun ⟨_, hA, hm⟩ => ⟨hA, hm.imp (fun h => ⟨hBK h, h⟩) fun h => ⟨hBK h, h⟩⟩,
        fun ⟨hA, hm⟩ => ⟨⟨hA, hm.imp And.left And.left⟩, hA, hm.imp And.right And.right⟩⟩
    · simp only [hs, IsEmpty.forall_iff, and_true]

/-- An exchange along faces outside the boundary leaves it alone. -/
theorem exchange_eq_self (hB : ∀ ⦃s t⦄, s ∈ B → t ⊆ s → t ∈ B) (hA : A ∉ B) :
    exchange B A Q = B := by
  ext t
  exact ⟨fun h => h.2.resolve_right fun hm => hA (hB hm subset_union_left),
    fun h => ⟨fun hs => hA (hB h hs), Or.inl h⟩⟩

/-- Renaming and capping commute. -/
theorem capped_rename (π : Equiv.Perm V) :
    capped (rename π B) (rename π K) = rename (Equiv.optionCongr π) (capped B K) := by
  have hinj := image_injective π.injective
  ext s
  obtain ⟨s, rfl⟩ : ∃ u : Finset (Option V), u.image (Equiv.optionCongr π) = s :=
    ⟨s.image (Equiv.optionCongr π).symm, by rw [image_image, Equiv.self_comp_symm, image_id]⟩
  have e : eraseNone (s.image (Equiv.optionCongr π)) = (eraseNone s).image π := by
    ext x
    simp only [mem_eraseNone, mem_image]
    constructor
    · rintro ⟨(_ | z), hz, e⟩
      exacts [absurd e (by simp), ⟨z, hz, by simpa using e⟩]
    · rintro ⟨z, hz, rfl⟩
      exact ⟨some z, hz, by simp⟩
  have en : none ∈ s.image (Equiv.optionCongr π) ↔ none ∈ s := by simp [mem_image]
  simp only [mem_capped, Pachner.rename,
    (image_injective (Equiv.optionCongr π).injective).mem_set_image, e, en, hinj.mem_set_image]

/-- The link of a vertex in the capped complex caps the links. -/
theorem link_capped (v : V) :
    Pachner.link (capped B K) {some v} = capped (Pachner.link B {v}) (Pachner.link K {v}) := by
  ext s
  have e : eraseNone ({some v} ∪ s) = {v} ∪ eraseNone s := by
    ext x
    simp
  simp only [Pachner.mem_link, mem_capped, e, disjoint_singleton_left, mem_eraseNone, mem_union,
    mem_singleton, reduceCtorEq, false_or]
  constructor
  · rintro ⟨hv, hK, hB⟩
    exact ⟨⟨hv, hK⟩, fun hn => ⟨hv, hB hn⟩⟩
  · rintro ⟨⟨hv, hK⟩, hB⟩
    exact ⟨hv, hK, fun hn => (hB hn).2⟩

/-- A chain that keeps `B` caps to a chain. -/
theorem KeepChain.chain_capped (h : KeepChain B K L) (hB : IsFiniteComplex B) (hBK : B ⊆ K) :
    B ⊆ L ∧ Chain none (capped B K) (capped B L) := by
  induction h with
  | refl => exact ⟨hBK, .refl⟩
  | @tail X Y hKX hstep ih =>
    obtain ⟨hBX, hch⟩ := ih
    refine ⟨hstep.subset hB hBX, hch.trans ?_⟩
    have hfin := isFiniteComplex_capped hstep.1 fun _ _ => hB.mem_of_subset
    obtain ⟨-, ⟨A, Q, hAQ, hA, -, rfl⟩ | ⟨π, hπ, rfl⟩⟩ := hstep
    · obtain ⟨hex, e⟩ := isExchange_capped hAQ hBX fun t _ hm =>
        absurd (hB.mem_of_subset hm subset_union_left) hA
      rw [exchange_eq_self (fun _ _ => hB.mem_of_subset) hA] at e
      rw [e]
      exact Chain.of_exchange hfin hex fun d hd => absurd hd (by simp)
    · have e : rename π B = B := by
        ext t
        constructor
        · rintro ⟨s, hs, rfl⟩
          show s.image π ∈ B
          rwa [image_congr fun x hx => hπ s hs x hx, image_id']
        · intro ht
          exact ⟨t, ht, (image_congr fun x hx => hπ t ht x hx).trans image_id'⟩
      rw [← e, capped_rename, e]
      exact Chain.of_rename hfin _

variable [Infinite V]

/-- A sphere stays one on the vertices `some x`. -/
theorem isSphere_capped_empty {d : ℕ} (h : IsSphere d L) : IsSphere d (capped ∅ L) := by
  obtain ⟨Δ, hΔ, hch⟩ := h
  have hbase : capped ∅ (boundary Δ) = boundary (Δ.image some) := by
    ext s
    simp only [mem_capped, Set.mem_empty_iff_false, imp_false, mem_boundary]
    constructor
    · rintro ⟨⟨hs, hn⟩, hnone⟩
      refine ⟨fun x hx => ?_, fun h' => hn fun x hx => ?_⟩
      · cases x with
        | none => exact absurd hx hnone
        | some y => exact mem_image_of_mem _ (hs (mem_eraseNone.2 hx))
      · exact mem_eraseNone.2 (h' (mem_image_of_mem _ hx))
    · rintro ⟨hs, hn⟩
      refine ⟨⟨fun x hx => ?_, fun h' => hn fun x hx => ?_⟩, fun h' => ?_⟩
      · obtain ⟨y, hy, e⟩ := mem_image.1 (hs (mem_eraseNone.1 hx))
        exact Option.some.inj e ▸ hy
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
        exact mem_eraseNone.1 (h' hy)
      · simpa using hs h'
  have hcard : (Δ.image some).card = d + 1 := by
    rw [card_image_of_injective _ (Option.some_injective V), hΔ]
  refine ⟨_, hcard, hbase ▸ ?_⟩
  clear hΔ hcard hbase
  induction hch with
  | refl => exact .refl
  | @tail X Y hKX hstep ih =>
    refine ih.trans ?_
    have hfin := isFiniteComplex_capped (B := ∅) hstep.1 fun _ _ h _ => h.elim
    obtain ⟨-, ⟨A, Q, hAQ, hadm, rfl⟩ | ⟨π, rfl⟩⟩ := hstep
    · obtain ⟨hex, e⟩ := isExchange_capped hAQ (Set.empty_subset _) fun t _ hm => hm.elim
      rw [exchange_eq_self (fun _ _ h _ => h.elim) (Set.notMem_empty A)] at e
      rw [e]
      refine Chain.of_exchange hfin hex fun e he => ?_
      obtain ⟨hc, hempty⟩ := hadm e he
      rw [card_image_of_injective _ (Option.some_injective V),
        card_image_of_injective _ (Option.some_injective V)]
      refine ⟨hc, fun w hAw hQw ⟨hw, hn⟩ => ?_⟩
      have hnw : none ∉ w := fun h => hn (mem_union_right _ h)
      have h0 := hempty (eraseNone w)
        (disjoint_left.2 fun x hxA hxw => disjoint_left.1 hAw (mem_image_of_mem _ hxA)
          (mem_eraseNone.1 hxw))
        (disjoint_left.2 fun x hxQ hxw => disjoint_left.1 hQw (mem_image_of_mem _ hxQ)
          (mem_eraseNone.1 hxw))
        (by rwa [eraseNone_union, eraseNone_image_some] at hw)
      refine eq_empty_of_forall_notMem fun x hx => ?_
      cases x with
      | none => exact hnw hx
      | some y => exact notMem_empty y (h0 ▸ mem_eraseNone.2 hx)
    · rw [show (∅ : Set (Finset V)) = rename π ∅ from (Set.image_empty _).symm, capped_rename,
        show rename π (∅ : Set (Finset V)) = ∅ from Set.image_empty _]
      exact Chain.of_rename hfin _

/-- The suspension of a sphere is a sphere. -/
theorem isSphere_suspension {d : ℕ} (h : IsSphere d L) {a : V} (ha : ∀ t ∈ L, a ∉ t) :
    IsSphere (d + 1) (capped L (coneOn a L)) := by
  obtain ⟨Δ, hΔ, hch⟩ := h
  -- changing the second apex is a renaming
  have swap : ∀ {M : Set (Finset V)} {a b : V}, (∀ t ∈ M, a ∉ t) → (∀ t ∈ M, b ∉ t) →
      IsFiniteComplex M → IsSphere (d + 1) (capped M (coneOn a M)) →
      IsSphere (d + 1) (capped M (coneOn b M)) := by
    intro M a b ha hb hM hs
    have eM : rename (Equiv.swap a b) M = M := by
      refine (rename_congr hM fun x hx => ?_).trans (rename_id M)
      exact Equiv.swap_apply_of_ne_of_ne (fun e : x = a => ha {x} hx (by simp [e]))
        (fun e : x = b => hb {x} hx (by simp [e]))
    have ec : rename (Equiv.swap a b) (coneOn a M) = coneOn b M := by
      ext t
      obtain ⟨s, rfl⟩ : ∃ s : Finset V, s.image (Equiv.swap a b) = t :=
        ⟨t.image (Equiv.swap a b).symm, by rw [image_image, Equiv.self_comp_symm, image_id]⟩
      have hba : (s.image (Equiv.swap a b)).erase b = (s.erase a).image (Equiv.swap a b) := by
        rw [image_erase (Equiv.swap a b).injective, Equiv.swap_apply_left]
      rw [Pachner.rename, (image_injective (Equiv.swap a b).injective).mem_set_image, mem_coneOn,
        mem_coneOn, hba]
      conv_rhs => rw [← eM]
      exact ((image_injective (Equiv.swap a b).injective).mem_set_image).symm
    have := hs.rename (Equiv.optionCongr (Equiv.swap a b))
    rwa [← capped_rename, eM, ec] at this
  -- the boundary of a simplex
  have base : ∀ b, b ∉ Δ → IsSphere (d + 1) (capped (boundary Δ) (coneOn b (boundary Δ))) := by
    intro b hb
    set Δ' : Finset (Option V) := (insert b Δ).image some
    have hcard : Δ'.card = d + 1 + 1 := by
      rw [card_image_of_injective _ (Option.some_injective V), card_insert_of_notMem hb, hΔ]
    have hΔne : Δ.Nonempty := card_pos.1 (by omega)
    have hA : Δ.image some ∈ boundary Δ' := by
      refine mem_boundary.2 ⟨image_subset_image (subset_insert b Δ), fun hs => hb ?_⟩
      obtain ⟨y, hy, e⟩ := mem_image.1 (hs (mem_image_of_mem some (mem_insert_self b Δ)))
      exact Option.some.inj e ▸ hy
    have hfresh : ∀ t ∈ boundary Δ', (none : Option V) ∉ t := fun t ht hn => by
      simpa [Δ'] using (mem_boundary.1 ht).1 hn
    have e : exchange (boundary Δ') (Δ.image some) {none} =
        capped (boundary Δ) (coneOn b (boundary Δ)) := by
      ext s
      rw [mem_exchange, mem_capped, mem_coneOn]
      simp only [mem_boundary]
      have hsub : Δ.image some ⊆ s ↔ Δ ⊆ eraseNone s := by
        refine ⟨fun hs x hx => mem_eraseNone.2 (hs (mem_image_of_mem _ hx)), fun hs x hx => ?_⟩
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
        exact mem_eraseNone.1 (hs hy)
      have hb' : Δ ⊆ (eraseNone s).erase b ↔ Δ ⊆ eraseNone s :=
        ⟨fun h => h.trans (erase_subset _ _),
          fun h x hx => mem_erase.2 ⟨fun e => hb (e ▸ hx), h hx⟩⟩
      rw [hsub, hb']
      constructor
      · rintro ⟨hn, ⟨hs, hs'⟩ | ⟨hs, hs'⟩⟩
        · refine ⟨⟨fun x hx => ?_, hn⟩, fun h => absurd (hs h) (by simp [Δ'])⟩
          obtain ⟨y, hy, e⟩ := mem_image.1 (hs (mem_eraseNone.1 (mem_of_mem_erase hx)))
          obtain rfl := Option.some.inj e
          exact (mem_insert.1 hy).resolve_left (ne_of_mem_erase hx)
        · have hmem : ∀ x ∈ eraseNone s, x ∈ insert b Δ := fun x hx => by
            obtain ⟨y, hy, e⟩ := mem_image.1 (hs (mem_union_right _
              (mem_sdiff.2 ⟨mem_eraseNone.1 hx, by simp⟩)))
            exact Option.some.inj e ▸ hy
          have hbs : some b ∉ s := fun h => hs' fun x hx => by
            obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
            rcases mem_insert.1 hy with rfl | hy
            · exact mem_union_right _ (mem_sdiff.2 ⟨h, by simp⟩)
            · exact mem_union_left _ (mem_image_of_mem _ hy)
          exact ⟨⟨fun x hx => (mem_insert.1 (hmem x (mem_of_mem_erase hx))).resolve_left
            (ne_of_mem_erase hx), hn⟩, fun _ => ⟨fun x hx => (mem_insert.1 (hmem x hx)).resolve_left
              fun e => hbs (e ▸ mem_eraseNone.1 hx), hn⟩⟩
      · rintro ⟨⟨hs, hn⟩, hnone⟩
        refine ⟨hn, ?_⟩
        by_cases h : none ∈ s
        · obtain ⟨hsΔ, -⟩ := hnone h
          refine Or.inr ⟨fun x hx => ?_, fun h' => ?_⟩
          · rcases mem_union.1 hx with hx | hx
            · exact image_subset_image (subset_insert b Δ) hx
            · obtain ⟨hxs, hx0⟩ := mem_sdiff.1 hx
              cases x with
              | none => simp at hx0
              | some y =>
                exact mem_image_of_mem _ (mem_insert_of_mem (hsΔ (mem_eraseNone.2 hxs)))
          · rcases mem_union.1 (h' (mem_image_of_mem some (mem_insert_self b Δ))) with h'' | h''
            · obtain ⟨y, hy, e⟩ := mem_image.1 h''
              exact hb (Option.some.inj e ▸ hy)
            · exact hb (hsΔ (mem_eraseNone.2 (mem_sdiff.1 h'').1))
        · refine Or.inl ⟨fun x hx => ?_, fun h' => hn fun x hx => mem_eraseNone.2 (h'
            (mem_image_of_mem _ (mem_insert_of_mem hx)))⟩
          cases x with
          | none => exact absurd hx h
          | some y =>
            refine mem_image_of_mem _ ?_
            by_cases hyb : y = b
            · exact hyb ▸ mem_insert_self b Δ
            · exact mem_insert_of_mem (hs (mem_erase.2 ⟨hyb, mem_eraseNone.2 hx⟩))
    obtain ⟨Δ₀, hΔ₀, h₀⟩ := isSphere_boundary hcard
    refine ⟨Δ₀, hΔ₀, h₀.trans ?_⟩
    rw [← e]
    exact (isSphere_boundary hcard).hasSphereLinks.chain_exchange_singleton
      (isFiniteComplex_boundary (card_pos.1 (by omega))) d.succ_pos (hΔne.image _) hA hfresh
  suffices h : ∀ M, Chain (some d) (boundary Δ) M → ∀ b, (∀ t ∈ M, b ∉ t) →
      IsSphere (d + 1) (capped M (coneOn b M)) from h L hch a ha
  intro M hM
  induction hM with
  | refl =>
    intro b hb
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset Δ
    exact swap (fun t ht h => hc ((mem_boundary.1 ht).1 h)) hb
      (isFiniteComplex_boundary (card_pos.1 (by omega))) (base c hc)
  | @tail X Y hX hstep ih =>
    intro b hb
    have hXfin := hstep.1
    have hYfin := hstep.isFiniteComplex
    obtain ⟨-, ⟨A, Q, hAQ, -, rfl⟩ | ⟨π, rfl⟩⟩ := hstep
    · obtain ⟨c, hcS, hc⟩ := hXfin.exists_fresh (A ∪ Q)
      rw [mem_union, not_or] at hcS
      have hcY : ∀ t ∈ exchange X A Q, c ∉ t := fun t ht h => ht.2.elim (hc t · h) fun hm =>
        hc _ hm (mem_union_right _ (mem_sdiff.2 ⟨h, hcS.2⟩))
      refine swap hcY hb hYfin ?_
      have hcone : IsExchange (coneOn c X) A Q ∧
          coneOn c (exchange X A Q) = exchange (coneOn c X) A Q := by
        have hA : ∀ t : Finset V, A ⊆ t.erase c ↔ A ⊆ t := fun t =>
          ⟨fun h => h.trans (erase_subset _ _),
            fun h x hx => mem_erase.2 ⟨fun e => hcS.1 (e ▸ hx), h hx⟩⟩
        have hQ : ∀ t : Finset V, Q ⊆ t.erase c ↔ Q ⊆ t := fun t =>
          ⟨fun h => h.trans (erase_subset _ _),
            fun h x hx => mem_erase.2 ⟨fun e => hcS.2 (e ▸ hx), h hx⟩⟩
        have he : ∀ t : Finset V, (A ∪ t \ Q).erase c = A ∪ t.erase c \ Q := fun t => by grind
        refine ⟨⟨hAQ.nonempty_left, hAQ.nonempty_right, hAQ.disjoint, ?_, ?_,
          fun t _ hQt hm => ?_⟩, ?_⟩
        · rw [mem_coneOn, erase_eq_of_notMem hcS.1]
          exact hAQ.mem
        · rw [mem_coneOn, erase_eq_of_notMem hcS.2]
          exact hAQ.not_mem
        · rw [mem_coneOn, he] at hm
          rw [mem_coneOn, erase_union_distrib, erase_eq_of_notMem hcS.1]
          exact hAQ.union_mem' (fun h => hQt ((hQ t).1 h)) hm
        · ext t
          simp only [mem_coneOn, mem_exchange, he, hA]
      obtain ⟨hex, e⟩ := isExchange_capped hcone.1 (B := X)
        (fun t ht => by rw [mem_coneOn, erase_eq_of_notMem (hc t ht)]; exact ht)
        fun t hQt hm => hAQ.union_mem' hQt hm
      obtain ⟨Δ', hΔ', hch'⟩ := ih c hc
      refine ⟨Δ', hΔ', Chain.chain_of_hasSphereLinks ?_ d.succ_pos
        (isSphere_boundary hΔ').hasSphereLinks⟩
      have hno : Chain none (boundary Δ') (capped X (coneOn c X)) :=
        hch'.lift id fun Z W hZW => ⟨hZW.1, hZW.2.imp (fun ⟨A', Q', hAQ', _, hW⟩ =>
          ⟨A', Q', hAQ', fun e he => absurd he (by simp), hW⟩) id⟩
      refine hno.trans ?_
      rw [hcone.2, e]
      exact Chain.of_exchange (isFiniteComplex_capped (isFiniteComplex_coneOn hXfin c)
        fun _ _ => hXfin.mem_of_subset) hex fun e he => absurd he (by simp)
    · have hb' : ∀ t ∈ X, π.symm b ∉ t := fun t ht h => hb _ ⟨t, ht, rfl⟩
        (mem_image.2 ⟨_, h, π.apply_symm_apply b⟩)
      have := (ih _ hb').rename (Equiv.optionCongr π)
      have e : rename π (coneOn (π.symm b) X) = coneOn b (rename π X) := by
        ext t
        obtain ⟨s, rfl⟩ : ∃ s : Finset V, s.image π = t :=
          ⟨t.image π.symm, by rw [image_image, Equiv.self_comp_symm, image_id]⟩
        rw [Pachner.rename, (image_injective π.injective).mem_set_image, mem_coneOn, mem_coneOn,
          ← π.apply_symm_apply b, ← image_erase π.injective, Pachner.rename,
          (image_injective π.injective).mem_set_image, π.symm_apply_apply]
      rwa [← capped_rename, e] at this

/-- Off the apex the capped filling has spheres as vertex links. -/
theorem IsFilling.sphereLinks_capped (h : IsFilling n B K) :
    Away.SphereLinks none (n + 1) (capped B K) := by
  intro x hx hxK
  cases x with
  | none => exact absurd rfl hx
  | some v =>
    have hv : {v} ∈ K := by
      have := hxK.1
      rwa [show eraseNone {some v} = ({v} : Finset V) by ext; simp] at this
    rw [link_capped, Nat.add_sub_cancel]
    by_cases hvB : {v} ∈ B
    · obtain ⟨d, hd, hch⟩ := h.coneable_link {v} hvB (singleton_nonempty v)
      obtain ⟨hle, hs⟩ := h.isSphere_link_bound {v} hvB (singleton_nonempty v)
      rw [card_singleton] at hle hs
      have hL := h.isFiniteComplex_bound.link hvB
      have hLC : Pachner.link B {v} ⊆ coneOn d (Pachner.link B {v}) := fun t ht => by
        rw [mem_coneOn, erase_eq_of_notMem (hd t ht)]
        exact ht
      obtain ⟨Δ, hΔ, hch'⟩ := isSphere_suspension hs hd
      rw [show n - 1 + 1 = n by omega] at hΔ hch'
      refine ⟨Δ, hΔ, Chain.chain_of_hasSphereLinks (Chain.trans ?_ (hch.chain_capped hL hLC).2)
        hle (isSphere_boundary hΔ).hasSphereLinks⟩
      exact hch'.lift id fun Z W hZW => ⟨hZW.1, hZW.2.imp (fun ⟨A', Q', hAQ', _, hW⟩ =>
        ⟨A', Q', hAQ', fun e he => absurd he (by simp), hW⟩) id⟩
    · have e : Pachner.link B {v} = ∅ := Set.eq_empty_iff_forall_notMem.2 fun t ht =>
        hvB (h.isFiniteComplex_bound.mem_of_subset ht.2 subset_union_left)
      rw [e]
      have hs := h.isSphere_link {v} hv hvB
      rw [card_singleton, Nat.add_sub_cancel] at hs
      exact isSphere_capped_empty hs

end DefectTQFT
