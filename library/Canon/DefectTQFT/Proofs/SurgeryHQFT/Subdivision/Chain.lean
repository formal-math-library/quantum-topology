/-
Chains of exchanges on six vertices.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Stage

/-!
# Chains of exchanges on six vertices

Exchanges on five of six vertices, one after another, that lead from one side of a pattern to
the other make the exchange of the pattern.  A tetrahedron on the six vertices is named by the two
it misses, a triangle by three.

## Main definitions

* `DefectTQFT.TetraSystem.chainValid`, `DefectTQFT.TetraSystem.chainEnd`: chains of exchanges.
* `DefectTQFT.TetraSystem.IsLocalState`: a system in the middle of a chain.

## Main results

* `DefectTQFT.TetraSystem.HasMove.of_chain`: the exchange of a chain.
-/

open Function Set

noncomputable section

namespace DefectTQFT.TetraSystem

/-- The position of a vertex in the tetrahedron that misses two of six. -/
def rankOff (M : Finset (Fin 6)) (x : Fin 6) : Fin 4 :=
  ⟨((Finset.univ \ M).filter (· < x)).card % 4, Nat.mod_lt _ (by norm_num)⟩

/-- The facet that misses `a` of the five vertices other than `w`. -/
def sixFacet (w : Fin 6) (a : Fin 5) : Finset (Fin 6) :=
  {w, w.succAbove a}

theorem rankOff_sixFacet (w : Fin 6) {a b : Fin 5} (h : b ≠ a) :
    rankOff (sixFacet w a) (w.succAbove b) = place a b := by
  revert h
  revert w a b
  decide +kernel

theorem sixFacet_injective (w : Fin 6) : Injective (sixFacet w) := fun a b e => by
  simpa [sixFacet, Fin.succAbove_ne] using Finset.ext_iff.1 e (w.succAbove a)

theorem exists_succAbove_of_notMem (w : Fin 6) (a : Fin 5) {x : Fin 6} (hx : x ∉ sixFacet w a) :
    ∃ b, b ≠ a ∧ x = w.succAbove b := by
  simp only [sixFacet, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hx.1
  exact ⟨b, fun e => hx.2 (e ▸ rfl), rfl⟩

theorem insert_sixFacet_comm (w : Fin 6) (a b : Fin 5) :
    insert (w.succAbove a) (sixFacet w b) = insert (w.succAbove b) (sixFacet w a) := by
  ext x
  simp only [sixFacet, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- The outer triangle of a pattern at two places. -/
def outerTriangle (p q : Fin 5) : Finset (Fin 6) :=
  insert q.castSucc (sixFacet (Fin.last 5) p)

/-- The facets of one side of a pattern. -/
def sideFacets (P : Finset (Fin 5)) : Finset (Finset (Fin 6)) :=
  P.image (sixFacet (Fin.last 5))

/-- The facets after one exchange. -/
def stepFacets (w : Fin 6) (A : Finset (Fin 5)) (Y : Finset (Finset (Fin 6))) :
    Finset (Finset (Fin 6)) :=
  (Y \ A.image (sixFacet w)) ∪ Aᶜ.image (sixFacet w)

/-- **An exchange fits**: it finds its first side, its second is new, and a triangle of a new
facet that others have is on an old facet of the exchange. -/
def StepFits (P : Finset (Fin 5)) (w : Fin 6) (A : Finset (Fin 5))
    (Y : Finset (Finset (Fin 6))) : Prop :=
  (∀ a ∈ A, sixFacet w a ∈ Y) ∧ (∀ b ∈ Aᶜ, sixFacet w b ∉ Y) ∧
    (∀ M ∈ Y, M ∉ A.image (sixFacet w) → ∀ b ∈ Aᶜ, ∀ a ∈ Aᶜ, a ≠ b →
      ¬M ⊆ insert (w.succAbove a) (sixFacet w b)) ∧
    ∀ b ∈ Aᶜ, ∀ a ∈ Aᶜ, a ≠ b → Fin.last 5 ∈ insert (w.succAbove a) (sixFacet w b) →
      ∀ p ∈ P, p.castSucc ∈ insert (w.succAbove a) (sixFacet w b) →
        ∀ q ∈ Pᶜ, q.castSucc ∉ insert (w.succAbove a) (sixFacet w b)

set_option synthInstance.maxSize 4000 in
instance stepFitsDecidable (P : Finset (Fin 5)) (w : Fin 6) (A : Finset (Fin 5))
    (Y : Finset (Finset (Fin 6))) :
    Decidable (StepFits P w A Y) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The facets at the end of a chain. -/
def chainEnd : List (Fin 6 × Finset (Fin 5)) → Finset (Finset (Fin 6)) →
    Finset (Finset (Fin 6))
  | [], Y => Y
  | (w, A) :: l, Y => chainEnd l (stepFacets w A Y)

/-- All exchanges of a chain fit. -/
def chainValid (P : Finset (Fin 5)) :
    List (Fin 6 × Finset (Fin 5)) → Finset (Finset (Fin 6)) → Bool
  | [], _ => true
  | (w, A) :: l, Y => decide (StepFits P w A Y) && chainValid P l (stepFacets w A Y)

variable {W : Type} [TopologicalSpace W] {B : Set W}

/-- **A system in the middle of a chain**: the tetrahedra `cell M`, `M ∈ Y`, stand where those
of the pattern were. -/
structure IsLocalState (T T' : TetraSystem W B) (P : Finset (Fin 5)) (old : Fin 5 → Fin T.card)
    (Y : Finset (Finset (Fin 6))) (cell : Finset (Fin 6) → Fin T'.card)
    (keep : Fin T.card → Fin T'.card) : Prop where
  /-- They are distinct. -/
  injOn : InjOn cell Y
  /-- The others stay. -/
  bijOn : BijOn keep (old '' ↑P)ᶜ (cell '' ↑Y)ᶜ
  /-- Two of them are glued along their common triangle. -/
  mate_inner : ∀ M ∈ Y, ∀ M' ∈ Y, M ≠ M' → ∀ x ∉ M, ∀ x' ∉ M', insert x M = insert x' M' →
    T'.mate (cell M, rankOff M x) = some (cell M', rankOff M' x')
  /-- Faces outside keep their gluing. -/
  mate_keep : ∀ t j t' j', t ∉ old '' ↑P → t' ∉ old '' ↑P → T.mate (t, j) = some (t', j') →
    T'.mate (keep t, j) = some (keep t', j')
  /-- The outer triangles keep what they are glued to outside. -/
  mate_edge : ∀ p ∈ P, ∀ q ∉ P, ∀ M ∈ Y, ∀ x ∉ M, insert x M = outerTriangle p q →
    ∀ t j, t ∉ old '' ↑P → T.mate (old p, place p q) = some (t, j) →
      T'.mate (cell M, rankOff M x) = some (keep t, j)
  /-- Outer triangles glued to each other stay so. -/
  mate_edge_edge : ∀ p ∈ P, ∀ q ∉ P, ∀ p' ∈ P, ∀ q' ∉ P,
    T.mate (old p, place p q) = some (old p', place p' q') →
      ∀ M ∈ Y, ∀ x ∉ M, insert x M = outerTriangle p q →
        ∀ M' ∈ Y, ∀ x' ∉ M', insert x' M' = outerTriangle p' q' →
          T'.mate (cell M, rankOff M x) = some (cell M', rankOff M' x')

theorem castSucc_notMem_sixFacet {p q : Fin 5} (h : q ≠ p) :
    q.castSucc ∉ sixFacet (Fin.last 5) p := by
  simp only [sixFacet, Finset.mem_insert, Finset.mem_singleton, Fin.succAbove_last_apply,
    Fin.castSucc_inj, Fin.castSucc_ne_last, false_or]
  exact h

theorem outerTriangle_injective {p q p' q' : Fin 5} (h : q ≠ p) (h' : q' ≠ p')
    (e : outerTriangle p q = outerTriangle p' q') : p' = p ∧ q' = q ∨ p' = q ∧ q' = p := by
  have h₁ := Finset.ext_iff.1 e p'.castSucc
  have h₂ := Finset.ext_iff.1 e q'.castSucc
  simp only [outerTriangle, sixFacet, Finset.mem_insert, Finset.mem_singleton,
    Fin.succAbove_last_apply, Fin.castSucc_inj, Fin.castSucc_ne_last, false_or, true_or,
    or_true, iff_true] at h₁ h₂
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp_all

theorem succAbove_last_five (a : Fin 5) : (Fin.last 5).succAbove a = a.castSucc :=
  Fin.succAbove_last_apply a

/-- **The start of a chain.** -/
theorem IsPattern.exists_localState {T : TetraSystem W B} {P : Finset (Fin 5)}
    {old : Fin 5 → Fin T.card} (h : T.IsPattern P old) :
    ∃ cell keep, IsLocalState T T P old (sideFacets P) cell keep := by
  classical
  let cell : Finset (Fin 6) → Fin T.card := fun M =>
    if hM : ∃ p ∈ P, sixFacet (Fin.last 5) p = M then old hM.choose else old 0
  have hcell : ∀ p ∈ P, cell (sixFacet (Fin.last 5) p) = old p := fun p hp => by
    have hM : ∃ p' ∈ P, sixFacet (Fin.last 5) p' = sixFacet (Fin.last 5) p := ⟨p, hp, rfl⟩
    simp only [cell, dif_pos hM]
    rw [sixFacet_injective _ hM.choose_spec.2]
  have himg : cell '' ↑(sideFacets P) = old '' ↑P := by
    rw [sideFacets, Finset.coe_image, image_image]
    exact image_congr hcell
  have hside : ∀ {M}, M ∈ sideFacets P → ∃ p ∈ P, sixFacet (Fin.last 5) p = M :=
    fun hM => Finset.mem_image.1 hM
  -- a triangle of the side
  have hface : ∀ {p}, p ∈ P → ∀ {x}, x ∉ sixFacet (Fin.last 5) p → ∃ q, q ≠ p ∧
      rankOff (sixFacet (Fin.last 5) p) x = place p q ∧
        insert x (sixFacet (Fin.last 5) p) = outerTriangle p q := by
    intro p _ x hx
    obtain ⟨q, hq, rfl⟩ := exists_succAbove_of_notMem _ _ hx
    exact ⟨q, hq, rankOff_sixFacet _ hq, by rw [succAbove_last_five]; rfl⟩
  refine ⟨cell, id, ⟨?_, ?_, ?_, fun t j t' j' _ _ hm => hm, ?_, ?_⟩⟩
  · intro M hM M' hM' e
    obtain ⟨p, hp, rfl⟩ := hside hM
    obtain ⟨p', hp', rfl⟩ := hside hM'
    rw [hcell p hp, hcell p' hp'] at e
    rw [h.injOn hp hp' e]
  · rw [himg]
    exact (Equiv.refl (Fin T.card)).bijOn (fun _ => Iff.rfl)
  · intro M hM M' hM' hne x hx x' hx' e
    obtain ⟨p, hp, rfl⟩ := hside hM
    obtain ⟨p', hp', rfl⟩ := hside hM'
    obtain ⟨q, hq, hr, ht⟩ := hface hp hx
    obtain ⟨q', hq', hr', ht'⟩ := hface hp' hx'
    rw [hr, hr', hcell p hp, hcell p' hp']
    rcases outerTriangle_injective hq hq' (ht.symm.trans (e.trans ht')) with
      ⟨rfl, -⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hne
    · exact h.mate_old _ hp _ hp' hq.symm
  · intro p hp q hq M hM x hx e t j _ hm
    obtain ⟨p', hp', rfl⟩ := hside hM
    obtain ⟨q', hq', hr, ht⟩ := hface hp' hx
    rcases outerTriangle_injective hq' (fun e' : q = p => hq (e' ▸ hp)) (ht.symm.trans e) with
      ⟨rfl, rfl⟩ | ⟨-, rfl⟩
    · rw [hr, hcell _ hp']
      exact hm
    · exact absurd hp' hq
  · intro p₁ hp₁ q₁ hq₁ p₂ hp₂ q₂ hq₂ hm M hM x hx e M' hM' x' hx' e'
    have hkey : ∀ p ∈ P, ∀ q ∉ P, ∀ M ∈ sideFacets P, ∀ x ∉ M, insert x M = outerTriangle p q →
        cell M = old p ∧ rankOff M x = place p q := by
      intro p hp q hq M hM x hx e
      obtain ⟨p', hp', rfl⟩ := hside hM
      obtain ⟨q', hq', hr, ht⟩ := hface hp' hx
      rcases outerTriangle_injective hq' (fun e' : q = p => hq (e' ▸ hp)) (ht.symm.trans e) with
        ⟨rfl, rfl⟩ | ⟨-, rfl⟩
      · exact ⟨hcell _ hp', hr⟩
      · exact absurd hp' hq
    obtain ⟨h₁, h₂⟩ := hkey p₁ hp₁ q₁ hq₁ M hM x hx e
    obtain ⟨h₃, h₄⟩ := hkey p₂ hp₂ q₂ hq₂ M' hM' x' hx' e'
    rw [h₁, h₂, h₃, h₄]
    exact hm

namespace IsLocalState

variable {Φ : TetraSystem W B → Prop} {T T' : TetraSystem W B} {P : Finset (Fin 5)}
  {old : Fin 5 → Fin T.card} {Y : Finset (Finset (Fin 6))}
  {cell : Finset (Fin 6) → Fin T'.card} {keep : Fin T.card → Fin T'.card}

/-- **One exchange of a chain.** -/
theorem exists_next (h : IsLocalState T T' P old Y cell keep) {w : Fin 6} {A : Finset (Fin 5)}
    (hfit : StepFits P w A Y) (hmove : HasMove Φ A) (hΦ : Φ T') :
    ∃ T'' cell'' keep'', IsLocalState T T'' P old (stepFacets w A Y) cell'' keep'' ∧ Φ T'' := by
  classical
  obtain ⟨hA, hAc, hthird, hedge⟩ := hfit
  let oldA : Fin 5 → Fin T'.card := fun a => cell (sixFacet w a)
  have hpat : T'.IsPattern A oldA := by
    refine ⟨fun a ha b hb e => sixFacet_injective w (h.injOn (hA a ha) (hA b hb) e),
      fun a ha b hb hab => ?_⟩
    have := h.mate_inner _ (hA a ha) _ (hA b hb) (fun e => hab (sixFacet_injective w e))
      (w.succAbove b) ?_ (w.succAbove a) ?_ (insert_sixFacet_comm w b a)
    · rwa [rankOff_sixFacet w hab.symm, rankOff_sixFacet w hab] at this
    · simp [sixFacet, Fin.succAbove_ne, hab.symm]
    · simp [sixFacet, Fin.succAbove_ne, hab]
  obtain ⟨T'', new, outside, hex, hΦ'⟩ := hmove T' oldA hpat hΦ
  let cell'' : Finset (Fin 6) → Fin T''.card := fun M =>
    if hM : ∃ b ∈ Aᶜ, sixFacet w b = M then new hM.choose else outside (cell M)
  have hnew : ∀ b ∈ Aᶜ, cell'' (sixFacet w b) = new b := fun b hb => by
    have hM : ∃ b' ∈ Aᶜ, sixFacet w b' = sixFacet w b := ⟨b, hb, rfl⟩
    simp only [cell'', dif_pos hM]
    rw [sixFacet_injective _ hM.choose_spec.2]
  -- the facets after the exchange
  have hstay : ∀ {M}, M ∈ Y → M ∉ A.image (sixFacet w) →
      cell M ∉ oldA '' ↑A ∧ cell'' M = outside (cell M) := by
    intro M hM hMA
    refine ⟨fun ⟨a, ha, e⟩ => hMA (Finset.mem_image.2 ⟨a, ha, h.injOn (hA a ha) hM e⟩), ?_⟩
    exact dif_neg fun ⟨b, hb, e⟩ => hAc b hb (e ▸ hM)
  have hmem : ∀ {M}, M ∈ stepFacets w A Y →
      (M ∈ Y ∧ M ∉ A.image (sixFacet w)) ∨ ∃ b ∈ Aᶜ, sixFacet w b = M := fun hM => by
    simpa [stepFacets] using hM
  have himage : cell '' ↑(A.image (sixFacet w)) = oldA '' ↑A := by
    rw [Finset.coe_image, image_image]
  -- a triangle of a new facet
  have hface : ∀ {b}, b ∈ Aᶜ → ∀ {x}, x ∉ sixFacet w b → ∃ a, a ≠ b ∧ x = w.succAbove a ∧
      rankOff (sixFacet w b) x = place b a := by
    intro b _ x hx
    obtain ⟨a, ha, rfl⟩ := exists_succAbove_of_notMem _ _ hx
    exact ⟨a, ha, rfl, rankOff_sixFacet _ ha⟩
  -- what is glued to an old outer face passes to the new one
  have hturn : ∀ {b a}, b ∈ Aᶜ → a ∈ A → ∀ {t j}, t ∉ oldA '' ↑A →
      T'.mate (oldA a, place a b) = some (t, j) →
        T''.mate (new b, place b a) = some (outside t, j) := fun {b a} hb ha {t j} ht hm =>
    hex.mate_outer a ha b (Finset.mem_compl.1 hb) t j ht hm
  have hkeep : ∀ {t}, t ∉ old '' ↑P → keep t ∉ oldA '' ↑A := fun {t} ht ⟨a, ha, e⟩ =>
    h.bijOn.mapsTo ht ⟨_, hA a ha, e⟩
  have hpre : ∀ {M}, M ∈ stepFacets w A Y → ∀ {x}, x ∉ M → ∀ {p q}, p ∈ P → q ∉ P →
      insert x M = outerTriangle p q → ∃ M₀ x₀, M₀ ∈ Y ∧ x₀ ∉ M₀ ∧
        insert x₀ M₀ = outerTriangle p q ∧
        ((cell M₀ ∉ oldA '' ↑A ∧ cell'' M = outside (cell M₀) ∧ rankOff M x = rankOff M₀ x₀) ∨
          ∃ b ∈ Aᶜ, ∃ a ∈ A, cell M₀ = oldA a ∧ rankOff M₀ x₀ = place a b ∧
            cell'' M = new b ∧ rankOff M x = place b a) := by
    intro M hM x hx p q hp hq e
    rcases hmem hM with ⟨hMY, hMA⟩ | ⟨b, hb, rfl⟩
    · exact ⟨M, x, hMY, hx, e, Or.inl ⟨(hstay hMY hMA).1, (hstay hMY hMA).2, rfl⟩⟩
    obtain ⟨a, hab, rfl, hr⟩ := hface hb hx
    by_cases ha : a ∈ A
    · exact ⟨sixFacet w a, w.succAbove b, hA a ha, by simp [sixFacet, Fin.succAbove_ne, hab.symm],
        (insert_sixFacet_comm w b a).trans e,
        Or.inr ⟨b, hb, a, ha, rfl, rankOff_sixFacet w hab.symm, hnew b hb, hr⟩⟩
    · refine absurd ?_ (hedge b hb a (Finset.mem_compl.2 ha) hab ?_ p hp ?_ q
        (Finset.mem_compl.2 hq))
      all_goals rw [e]
      all_goals simp only [outerTriangle, sixFacet, Fin.succAbove_last_apply, Finset.mem_insert,
        Finset.mem_singleton, true_or, or_true]
  refine ⟨T'', cell'', fun t => outside (keep t), ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, hΦ'⟩
  · intro M hM M' hM' e
    rcases hmem hM with ⟨hMY, hMA⟩ | ⟨b, hb, rfl⟩ <;>
      rcases hmem hM' with ⟨hMY', hMA'⟩ | ⟨b', hb', rfl⟩
    · rw [(hstay hMY hMA).2, (hstay hMY' hMA').2] at e
      exact h.injOn hMY hMY'
        (hex.bijOn_outside.injOn (hstay hMY hMA).1 (hstay hMY' hMA').1 e)
    · rw [(hstay hMY hMA).2, hnew b' hb'] at e
      exact absurd ⟨b', hb', e.symm⟩ (hex.bijOn_outside.mapsTo (hstay hMY hMA).1)
    · rw [hnew b hb, (hstay hMY' hMA').2] at e
      exact absurd ⟨b, hb, e⟩ (hex.bijOn_outside.mapsTo (hstay hMY' hMA').1)
    · rw [hnew b hb, hnew b' hb'] at e
      rw [hex.injOn_new hb hb' e]
  · rintro t ht ⟨M, hM, e⟩
    rcases hmem hM with ⟨hMY, hMA⟩ | ⟨b, hb, rfl⟩
    · rw [(hstay hMY hMA).2] at e
      exact h.bijOn.mapsTo ht
        ⟨M, hMY, hex.bijOn_outside.injOn (hstay hMY hMA).1 (hkeep ht) e⟩
    · rw [hnew b hb] at e
      exact hex.bijOn_outside.mapsTo (hkeep ht) ⟨b, hb, e⟩
  · intro t ht t' ht' e
    exact h.bijOn.injOn ht ht' (hex.bijOn_outside.injOn (hkeep ht) (hkeep ht') e)
  · intro s hs
    have hs' : s ∉ new '' ↑Aᶜ := fun ⟨b, hb, e⟩ => hs ⟨sixFacet w b,
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb), (hnew b hb).trans e⟩
    obtain ⟨r, hr, rfl⟩ := hex.bijOn_outside.surjOn hs'
    obtain ⟨t, ht, rfl⟩ := h.bijOn.surjOn (show r ∈ (cell '' ↑Y)ᶜ by
      rintro ⟨M, hM, rfl⟩
      by_cases hMA : M ∈ A.image (sixFacet w)
      · exact hr (himage ▸ mem_image_of_mem cell (Finset.mem_coe.2 hMA))
      · exact hs ⟨M, Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hM, hMA⟩), (hstay hM hMA).2⟩)
    exact ⟨t, ht, rfl⟩
  · -- the inner triangles
    have mixed : ∀ {M} b, b ∈ Aᶜ → M ∈ Y → M ∉ A.image (sixFacet w) → ∀ x ∉ sixFacet w b,
        ∀ x' ∉ M, insert x (sixFacet w b) = insert x' M →
          T''.mate (new b, rankOff (sixFacet w b) x) = some (outside (cell M), rankOff M x') := by
      intro M b hb hMY hMA x hx x' hx' e
      obtain ⟨a, hab, rfl, hr⟩ := hface hb hx
      by_cases ha : a ∈ A
      · rw [hr]
        refine hturn hb ha (hstay hMY hMA).1 ?_
        have := h.mate_inner _ (hA a ha) M hMY
          (fun e' => hMA (Finset.mem_image.2 ⟨a, ha, e'⟩)) (w.succAbove b)
          (by simp [sixFacet, Fin.succAbove_ne, hab.symm]) x' hx'
          ((insert_sixFacet_comm w b a).trans e)
        rwa [rankOff_sixFacet w hab.symm] at this
      · exact absurd (e.symm ▸ Finset.subset_insert x' M)
          (hthird M hMY hMA b hb a (Finset.mem_compl.2 ha) hab)
    intro M hM M' hM' hne x hx x' hx' e
    rcases hmem hM with ⟨hMY, hMA⟩ | ⟨b, hb, rfl⟩ <;>
      rcases hmem hM' with ⟨hMY', hMA'⟩ | ⟨b', hb', rfl⟩
    · rw [(hstay hMY hMA).2, (hstay hMY' hMA').2]
      exact hex.mate_outside _ _ _ _ (hstay hMY hMA).1 (hstay hMY' hMA').1
        (h.mate_inner M hMY M' hMY' hne x hx x' hx' e)
    · rw [(hstay hMY hMA).2, hnew b' hb']
      exact T''.mate_symm _ _ (mixed b' hb' hMY hMA x' hx' x hx e.symm)
    · rw [(hstay hMY' hMA').2, hnew b hb]
      exact mixed b hb hMY' hMA' x hx x' hx' e
    · obtain ⟨a, hab, rfl, hr⟩ := hface hb hx
      obtain ⟨a', hab', rfl, hr'⟩ := hface hb' hx'
      have hbb : b ≠ b' := fun e' => hne (e' ▸ rfl)
      obtain ⟨rfl, rfl⟩ : a = b' ∧ a' = b := by
        have e₁ := Finset.ext_iff.1 e (w.succAbove b)
        have e₂ := Finset.ext_iff.1 e (w.succAbove b')
        simp [sixFacet, Fin.succAbove_ne, hbb, hbb.symm] at e₁ e₂
        exact ⟨e₂.symm, e₁.symm⟩
      rw [hnew _ hb, hnew _ hb', hr, hr']
      exact hex.mate_new _ (Finset.mem_compl.1 hb) _ (Finset.mem_compl.1 hb') hbb
  · intro t j t' j' ht ht' hm
    exact hex.mate_outside _ _ _ _ (hkeep ht) (hkeep ht') (h.mate_keep t j t' j' ht ht' hm)
  · intro p hp q hq M hM x hx e t j ht hm
    obtain ⟨M₀, x₀, hM₀, hx₀, e₀, hcase⟩ := hpre hM hx hp hq e
    have h₀ := h.mate_edge p hp q hq M₀ hM₀ x₀ hx₀ e₀ t j ht hm
    rcases hcase with ⟨hn, hc, hr⟩ | ⟨b, hb, a, ha, hc₀, hr₀, hc, hr⟩
    · rw [hc, hr]
      exact hex.mate_outside _ _ _ _ hn (hkeep ht) h₀
    · rw [hc₀, hr₀] at h₀
      rw [hc, hr]
      exact hturn hb ha (hkeep ht) h₀
  · intro p hp q hq p' hp' q' hq' hm M hM x hx e M' hM' x' hx' e'
    obtain ⟨M₀, x₀, hM₀, hx₀, e₀, hcase⟩ := hpre hM hx hp hq e
    obtain ⟨M₁, x₁, hM₁, hx₁, e₁, hcase'⟩ := hpre hM' hx' hp' hq' e'
    have h₀ := h.mate_edge_edge p hp q hq p' hp' q' hq' hm M₀ hM₀ x₀ hx₀ e₀ M₁ hM₁ x₁ hx₁ e₁
    rcases hcase with ⟨hn, hc, hr⟩ | ⟨b, hb, a, ha, hc₀, hr₀, hc, hr⟩ <;>
      rcases hcase' with ⟨hn', hc', hr'⟩ | ⟨b', hb', a', ha', hc₁, hr₁, hc', hr'⟩ <;>
        rw [hc, hr, hc', hr']
    · exact hex.mate_outside _ _ _ _ hn hn' h₀
    · rw [hc₁, hr₁] at h₀
      exact T''.mate_symm _ _ (hturn hb' ha' hn (T'.mate_symm _ _ h₀))
    · rw [hc₀, hr₀] at h₀
      exact hturn hb ha hn' h₀
    · rw [hc₀, hr₀, hc₁, hr₁] at h₀
      exact hex.mate_outer_outer a ha b (Finset.mem_compl.1 hb) a' ha' b'
        (Finset.mem_compl.1 hb') h₀

/-- **A state with the second side is an exchange.** -/
theorem exchange (h : IsLocalState T T' P old (sideFacets Pᶜ) cell keep) :
    T.Exchange T' P old (fun q => cell (sixFacet (Fin.last 5) q)) keep := by
  have hside : ∀ {q}, q ∉ P → sixFacet (Fin.last 5) q ∈ sideFacets Pᶜ := fun hq =>
    Finset.mem_image_of_mem _ (Finset.mem_compl.2 hq)
  have hrank : ∀ {p q : Fin 5}, q ≠ p →
      rankOff (sixFacet (Fin.last 5) p) q.castSucc = place p q := fun {p q} hne => by
    rw [← succAbove_last_five, rankOff_sixFacet _ hne]
  refine ⟨fun q hq q' hq' e => sixFacet_injective _
      (h.injOn (Finset.mem_image_of_mem _ hq) (Finset.mem_image_of_mem _ hq') e),
    ?_, fun p hp q hq hpq => ?_, h.mate_keep, fun p hp q hq t j ht hm => ?_,
    fun p hp q hq p' hp' q' hq' hm => ?_⟩
  · have himg : (fun q => cell (sixFacet (Fin.last 5) q)) '' ↑Pᶜ = cell '' ↑(sideFacets Pᶜ) := by
      rw [sideFacets, Finset.coe_image, image_image]
    rw [himg]
    exact h.bijOn
  · have := h.mate_inner _ (hside hp) _ (hside hq) (fun e => hpq (sixFacet_injective _ e))
      q.castSucc (castSucc_notMem_sixFacet hpq.symm) p.castSucc (castSucc_notMem_sixFacet hpq)
      (by
        have := insert_sixFacet_comm (Fin.last 5) q p
        rwa [succAbove_last_five, succAbove_last_five] at this)
    rwa [hrank hpq.symm, hrank hpq] at this
  · have hne : p ≠ q := fun e => hq (e ▸ hp)
    have := h.mate_edge p hp q hq _ (hside hq) p.castSucc (castSucc_notMem_sixFacet hne)
      (by
        have := insert_sixFacet_comm (Fin.last 5) p q
        rwa [succAbove_last_five, succAbove_last_five] at this) t j ht hm
    rwa [hrank hne] at this
  · have hne : p ≠ q := fun e => hq (e ▸ hp)
    have hne' : p' ≠ q' := fun e => hq' (e ▸ hp')
    have e : ∀ p q : Fin 5, insert p.castSucc (sixFacet (Fin.last 5) q) = outerTriangle p q :=
      fun p q => by
        have := insert_sixFacet_comm (Fin.last 5) p q
        rwa [succAbove_last_five, succAbove_last_five] at this
    have := h.mate_edge_edge p hp q hq p' hp' q' hq' hm _ (hside hq) p.castSucc
      (castSucc_notMem_sixFacet hne) (e p q) _ (hside hq') p'.castSucc
      (castSucc_notMem_sixFacet hne') (e p' q')
    rwa [hrank hne, hrank hne'] at this

/-- The rest of a chain. -/
theorem exists_end (h : IsLocalState T T' P old Y cell keep) (hΦ : Φ T')
    {l : List (Fin 6 × Finset (Fin 5))} (hvalid : chainValid P l Y = true)
    (hmoves : ∀ x ∈ l, HasMove Φ x.2) :
    ∃ T'' cell'' keep'', IsLocalState T T'' P old (chainEnd l Y) cell'' keep'' ∧ Φ T'' := by
  induction l generalizing T' Y cell keep with
  | nil => exact ⟨T', cell, keep, h, hΦ⟩
  | cons x l ih =>
    obtain ⟨w, A⟩ := x
    simp only [chainValid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    obtain ⟨T₁, cell₁, keep₁, h₁, hΦ₁⟩ :=
      h.exists_next hvalid.1 (hmoves _ List.mem_cons_self) hΦ
    exact ih h₁ hΦ₁ hvalid.2 fun y hy => hmoves y (List.mem_cons_of_mem _ hy)

end IsLocalState

/-- **The exchange of a chain.** -/
theorem HasMove.of_chain {Φ : TetraSystem W B → Prop} {P : Finset (Fin 5)}
    (l : List (Fin 6 × Finset (Fin 5))) (hvalid : chainValid P l (sideFacets P) = true)
    (hend : chainEnd l (sideFacets P) = sideFacets Pᶜ) (hmoves : ∀ x ∈ l, HasMove Φ x.2) :
    HasMove Φ P := by
  intro T old hpat hΦ
  obtain ⟨cell, keep, h⟩ := hpat.exists_localState
  obtain ⟨T', cell', keep', h', hΦ'⟩ := h.exists_end hΦ hvalid hmoves
  rw [hend] at h'
  exact ⟨T', _, keep', h'.exchange, hΦ'⟩

/-- Three chains give the pattern `{2, 4}` from those of three balls and the stars. -/
theorem HasMove.two_four {Φ : TetraSystem W B → Prop} (h₄ : HasMove Φ {4})
    (h₄' : HasMove Φ {0, 1, 2, 3}) (h₀₁ : HasMove Φ {0, 1}) (h₁₄ : HasMove Φ {1, 4})
    (h₃₄ : HasMove Φ {3, 4}) (h₀₁₂ : HasMove Φ {0, 1, 2}) (h₀₂₃ : HasMove Φ {0, 2, 3}) :
    HasMove Φ {2, 4} := by
  have h₀₂ : HasMove Φ {0, 2} :=
    of_chain [(2, {4}), (0, {1, 4}), (1, {0, 1}), (4, {0, 1, 2}), (3, {0, 1, 2, 3})]
      (by decide +kernel) (by decide +kernel) (by simp [*])
  have h₁₃ : HasMove Φ {1, 3} :=
    of_chain [(1, {4}), (3, {1, 4}), (0, {0, 2}), (2, {0, 1, 2}), (4, {0, 1, 2, 3})]
      (by decide +kernel) (by decide +kernel) (by simp [*])
  exact of_chain [(4, {4}), (2, {3, 4}), (0, {1, 3}), (3, {0, 2, 3}), (1, {0, 1, 2, 3})]
    (by decide +kernel) (by decide +kernel) (by simp [*])

end DefectTQFT.TetraSystem

end
