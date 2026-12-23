/-
Pushing one end vertex through a thin collar.
-/
import Canon.Lemmas.DefectTQFT.Bord.Contract

/-!
# One step of pushing an end through a collar

A complex `P` with a marked end on `M` meets a complex `Λ` along that end, and the link in `Λ` of
the end vertex over `v` is an end cone whose apex `u` is new to `P`.  Then the end vertex moves to
`u`: `P` is renamed and `Λ` loses the simplices at the old vertex.

* `DefectTQFT.StratifiedComplex.PushData`: these hypotheses.
* `DefectTQFT.StratifiedComplex.PushData.exists_iso`: the isomorphism, fixing the simplices away
  from the vertex, and the meeting of the two new parts.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

/-- Adding a vertex after removing it. -/
theorem insert_erase_insert_eq (a : ℕ) (s : Finset ℕ) : insert a (s.erase a) = insert a s := by
  ext p
  simp only [Finset.mem_insert, Finset.mem_erase]
  tauto

variable {n : ℕ} {L : Fin (n + 1) → Type u}

/-- The subcomplex of the simplices without the vertex `x`. -/
def avoid {c : ℕ} (P : StratifiedComplex L c) (x : ℕ) : StratifiedComplex L c :=
  P.restrict (fun s => x ∉ s) fun _ _ _ hs hts _ hv => hs (hts hv)

variable {M : StratifiedComplex L 1}
  {P Λ : StratifiedComplex L 0} {o : ℕ → ℕ} {v u : ℕ} {κ : ℤˣ}

/-- What is needed to push the end vertex of `P` over `v` to `u` through `Λ`. -/
structure PushData (M : StratifiedComplex L 1) (P Λ : StratifiedComplex L 0) (o : ℕ → ℕ)
    (v u : ℕ) (κ : ℤˣ) : Prop where
  mem : v ∈ M.vertices
  injOn : Set.InjOn o M.vertices
  label_end : ∀ t ∈ M.faces, P.label (t.image o) = M.label t
  cone : EquivalentRel (M.link v).faces (P.link (o v), o) (M.endCone v κ, (· + 1))
  notMem : u ∉ P.vertices
  meet : MeetAlong P Λ M.faces o
  link_eq : Λ.link (o v) = (M.endCone v (-κ)).map (apexMap u o)
  label_insert : ∀ s ∈ Λ.faces, u ∈ s → (∀ p ∈ s, p ≠ u → p ∈ P.vertices) →
    Λ.label (insert (o v) s) = Λ.label s

namespace PushData

variable (h : PushData M P Λ o v u κ)
include h

theorem outMap_mem : o v ∈ P.vertices := by
  have := h.label_end {v} h.mem
  show (P.label {o v}).isSome
  rw [← image_singleton, this]
  exact h.mem

theorem ne_apex : o v ≠ u := fun e => h.notMem (e ▸ h.outMap_mem)

/-- The move of the vertex. -/
theorem injOn_update : Set.InjOn (Function.update id (o v) u) P.vertices := by
  intro p hp q hq e
  by_cases hpv : p = o v <;> by_cases hqv : q = o v
  · exact hpv.trans hqv.symm
  · rw [hpv, Function.update_self, Function.update_of_ne hqv] at e
    exact absurd hq (show q ∉ P.vertices from (show q = u from e.symm) ▸ h.notMem)
  · rw [hqv, Function.update_self, Function.update_of_ne hpv] at e
    exact absurd hp (show p ∉ P.vertices from (show p = u from e) ▸ h.notMem)
  · rwa [Function.update_of_ne hpv, Function.update_of_ne hqv] at e

omit h in
theorem image_update_of_notMem {x : ℕ} {s : Finset ℕ} (hs : x ∉ s) :
    s.image (Function.update id x u) = s :=
  (image_congr fun p hp => Function.update_of_ne (fun e : p = x => hs (e ▸ mem_coe.1 hp)) _ _).trans
    image_id

omit h in
theorem image_update_of_mem {x : ℕ} {s : Finset ℕ} (hs : x ∈ s) :
    s.image (Function.update id x u) = insert u (s.erase x) := by
  conv_lhs => rw [← insert_erase hs]
  rw [image_insert, Function.update_self, image_update_of_notMem (notMem_erase x s)]

/-- The marked end after the move. -/
theorem image_marking {t : Finset ℕ} (ht : t ∈ M.faces) :
    t.image (Function.update o v u) = (t.image o).image (Function.update id (o v) u) := by
  rw [image_image]
  refine image_congr fun p hp => ?_
  by_cases hpv : p = v
  · simp [hpv]
  · have : o p ≠ o v := fun e => hpv (h.injOn (mem_vertices_of_mem ht (mem_coe.1 hp)) h.mem e)
    simp [hpv, this]

/-- The new complexes meet along the new end. -/
theorem meet_update : MeetAlong (P.map (Function.update id (o v) u))
    (Λ.avoid (o v)) M.faces
    (Function.update o v u) := by
  classical
  set x := o v
  set Λ' := Λ.avoid x
  have hux : x ≠ u := h.ne_apex
  have hΛ' : Sub Λ' Λ := sub_restrict _ _ _
  have hotop : ∀ {s}, s ∈ Λ'.faces → Λ'.label s = Λ.label s := fun hs =>
    (hΛ'.label_eq _ hs).symm
  -- a common simplex is a moved simplex of the end, with the same label
  have key : ∀ s ∈ (P.map (Function.update id x u)).faces, s ∈ Λ'.faces →
      ∃ t ∈ M.faces, t.image (Function.update o v u) = s ∧
        Set.InjOn (Function.update o v u) t ∧
        (P.map (Function.update id x u)).label s = M.label t ∧ Λ'.label s = M.label t := by
    intro s hsP hsΛ
    obtain ⟨hsΛ₀, hxs⟩ := mem_faces_restrict.1 hsΛ
    obtain ⟨r, hr, rfl⟩ := exists_of_mem_faces_map hsP
    rw [label_map_image h.injOn_update (subset_vertexFinset hr)]
    have hinj : ∀ {t}, t ∈ M.faces → Set.InjOn (Function.update o v u) t := by
      intro t ht p hp q hq e
      have hmem : ∀ p' ∈ t, o p' ∈ P.vertices := fun p' hp' => by
        refine mem_vertices_of_mem (s := t.image o) ?_ (mem_image_of_mem o hp')
        rw [mem_faces, h.label_end t ht]
        exact ht
      by_cases hpv : p = v <;> by_cases hqv : q = v
      · exact hpv.trans hqv.symm
      · rw [hpv, Function.update_self, Function.update_of_ne hqv] at e
        exact absurd (hmem q hq) (e ▸ h.notMem)
      · rw [hqv, Function.update_self, Function.update_of_ne hpv] at e
        exact absurd (hmem p hp) (e.symm ▸ h.notMem)
      · rw [Function.update_of_ne hpv, Function.update_of_ne hqv] at e
        exact h.injOn (mem_vertices_of_mem ht hp) (mem_vertices_of_mem ht hq) e
    by_cases hxr : x ∈ r
    · rw [image_update_of_mem hxr] at hsΛ₀ hxs hsΛ ⊢
      set s' := insert u (r.erase x)
      have hus : u ∈ s' := mem_insert_self _ _
      have hlab := h.label_insert s' hsΛ₀ hus fun p hp hpu => mem_vertices_of_mem hr
        (mem_of_mem_erase ((mem_insert.1 hp).resolve_left hpu))
      have hins : insert x s' ∈ Λ.faces := by
        rw [mem_faces, hlab]
        exact hsΛ₀
      have hlink : s' ∈ (Λ.link x).faces := mem_faces_link.2 ⟨hxs, ⟨u, hus⟩, hins⟩
      rw [h.link_eq] at hlink
      have ho' : Set.InjOn o (M.link v).vertices := h.injOn.mono vertices_link_subset
      have hu' : ∀ p ∈ (M.link v).vertices, o p ≠ u := fun p hp e => h.notMem (e ▸ by
        have hp' := vertices_link_subset hp
        show (P.label {o p}).isSome
        rw [← image_singleton, h.label_end {p} hp']
        exact hp')
      obtain ⟨-, t, ht, he⟩ := (mem_faces_apexCone ho' hu').1 hlink
      have hur : u ∉ r.erase x := fun h' =>
        h.notMem (mem_vertices_of_mem hr (mem_of_mem_erase h'))
      rw [erase_insert hur] at he
      refine ⟨insert v t, ht.2, ?_, hinj ht.2, ?_, ?_⟩
      · rw [h.image_marking ht.2, image_insert, image_insert, Function.update_self,
          image_update_of_notMem]
        · rw [← he]
        · rw [← he]
          exact notMem_erase x r
      · rw [← h.label_end _ ht.2, image_insert, ← he, insert_erase hxr]
      · rw [hotop hsΛ, ← hlab,
          ← label_link_of_mem (mem_faces_link.2 ⟨hxs, ⟨u, hus⟩, hins⟩), h.link_eq,
          label_apexCone ho' hu' hlink ht (by rw [erase_insert hur, he])]
    · rw [image_update_of_notMem hxr] at hsΛ₀ hsΛ ⊢
      obtain ⟨t, ht, hts, -⟩ := h.meet.exists_image r hr hsΛ₀
      refine ⟨t, ht, ?_, hinj ht, ?_, ?_⟩
      · rw [h.image_marking ht, hts, image_update_of_notMem hxr]
      · rw [← hts, h.label_end t ht]
      · rw [hotop hsΛ, ← h.meet.label_eq r hr hsΛ₀, ← hts, h.label_end t ht]
  refine ⟨fun s h1 h2 => ?_, fun s h1 h2 => ?_, fun s h1 h2 => ?_⟩
  · obtain ⟨t, ht, hts, hinj, -, -⟩ := key s h1 h2
    exact ⟨t, ht, hts, hinj⟩
  · obtain ⟨t, -, -, -, hl, hl'⟩ := key s h1 h2
    exact hl.trans hl'.symm
  · obtain ⟨t, ht, hts, hinj, -, hl⟩ := key s h1.mem_faces h2.mem_faces
    obtain ⟨σ, hσ, hc⟩ := h2
    have := M.card_le (hl.symm.trans hσ)
    rw [← hts, card_image_of_injOn hinj] at hc
    omega

/-- The vertex moves to the apex, the rest staying fixed. -/
theorem exists_iso : ∃ e : Iso (P.union Λ) ((P.map (Function.update id (o v) u)).union
      (Λ.avoid (o v))),
    e.Fixes {s | s ∈ (P.union Λ).faces ∧ o v ∉ s} id id := by
  classical
  set x := o v
  set ups := Function.update id x u
  set P' := P.map ups
  set Λ' := Λ.avoid x
  set S := P.union Λ
  set S' := P'.union Λ'
  have hux : x ≠ u := h.ne_apex
  have hinjU : Set.InjOn ups P.vertices := h.injOn_update
  have hPS : Sub P S := Sub.union_left _ _
  have hΛS : Sub Λ S := Sub.union_right h.meet.label_eq h.meet.orient_eq
  have hPS' : Sub P' S' := Sub.union_left _ _
  have hmeet' : MeetAlong P' Λ' M.faces (Function.update o v u) := h.meet_update
  have hΛS' : Sub Λ' S' := Sub.union_right hmeet'.label_eq hmeet'.orient_eq
  -- the simplices away from the vertex
  set R := S.avoid x
  have hR : Sub R S := sub_restrict _ _ _
  have hRS' : Sub R S' := by
    have hsame : ∀ s ∈ R.faces, S'.label s = S.label s ∧
        (S.IsTop s → S'.orient s = S.orient s) := fun s hs => by
      obtain ⟨hsS, hxs⟩ := mem_faces_restrict.1 hs
      by_cases hsP : s ∈ P.faces
      · have himg : s.image ups = s := image_update_of_notMem hxs
        have hl : P'.label s = P.label s := by
          conv_lhs => rw [← himg]
          exact label_map_image hinjU (subset_vertexFinset hsP)
        have hsP' : s ∈ P'.faces := by rw [mem_faces, hl]; exact hsP
        refine ⟨by rw [hPS'.label_eq s hsP', hPS.label_eq s hsP, hl], fun hT => ?_⟩
        have hTP := (hPS.isTop_iff hsP).1 hT
        obtain ⟨hTP', ho⟩ := orient_map_image hinjU hTP
        rw [himg] at hTP' ho
        rw [hPS'.orient_eq s hTP', hPS.orient_eq s hTP, ho,
          show relabelSign ups s = 1 by
            rw [relabelSign, filter_eq_empty_iff.2 fun q hq hlt => ?_]
            · simp
            · obtain ⟨h1, h2⟩ := mem_product.1 hq
              simp only [ups, Function.update_of_ne (fun e : q.1 = x => hxs (e ▸ h1)),
                Function.update_of_ne (fun e : q.2 = x => hxs (e ▸ h2)), id] at hlt
              omega, mul_one]
      · have hsΛ : s ∈ Λ.faces := ((faces_union P Λ).subset hsS).resolve_left hsP
        have hsΛ' : s ∈ Λ'.faces := mem_faces_restrict.2 ⟨hsΛ, hxs⟩
        have hl : Λ'.label s = Λ.label s := ((sub_restrict _ _ _).label_eq s hsΛ').symm
        refine ⟨by rw [hΛS'.label_eq s hsΛ', hΛS.label_eq s hsΛ, hl], fun hT => ?_⟩
        have hTΛ := (hΛS.isTop_iff hsΛ).1 hT
        have hTΛ' : Λ'.IsTop s := by
          obtain ⟨σ, hσ, hc⟩ := hTΛ
          exact ⟨σ, hl.trans hσ, hc⟩
        rw [hΛS'.orient_eq s hTΛ', hΛS.orient_eq s hTΛ,
          (show Sub Λ' Λ from sub_restrict _ _ _).orient_eq s hTΛ']
    exact ⟨fun s hs => (hsame s hs).1.trans (hR.label_eq s hs),
      fun s hs => ((hsame s hs.mem_faces).2 (hR.isTop hs)).trans (hR.orient_eq s hs)⟩
  -- the two closed stars
  set Dl := P.link x
  set K := S.link x
  have hK : K = Dl.union (Λ.link x) := link_union
  have hxD : x ∉ Dl.vertices := fun h' =>
    (mem_faces_link.1 h').1 (mem_singleton_self x)
  have huD : u ∉ Dl.vertices := fun h' => h.notMem (vertices_link_subset h')
  obtain ⟨ℓ, hℓ⟩ := Option.isSome_iff_exists.1 (show (M.label {v}).isSome from h.mem)
  have hu' : ∀ p ∈ (M.link v).vertices, o p ≠ u := fun p hp e => h.notMem (e ▸ by
    have hp' := vertices_link_subset hp
    show (P.label {o p}).isSome
    rw [← image_singleton, h.label_end {p} hp']
    exact hp')
  have hx' : ∀ p ∈ (M.link v).vertices, o p ≠ x := fun p hp e => (mem_faces_link.1 hp).1 (by
    rw [h.injOn (vertices_link_subset hp) h.mem e]; exact mem_singleton_self v)
  have hex := exists_iso_contract (M := M) (κ := κ) (D := Dl) h.mem
    (h.injOn.mono vertices_link_subset) hu' hx' (Ne.symm hux) huD hxD (Nat.zero_le _) hℓ h.cone
  rw [← h.link_eq, ← hK] at hex
  obtain ⟨-, e₀, he₀⟩ := hex
  set St := S.restrict (fun s => insert x s ∈ S.faces) fun s t _ hs hts _ =>
    S.isSome_of_subset hs (insert_subset_insert x hts) (insert_nonempty _ _)
  set St' := S'.restrict (fun s => insert u s ∈ P'.faces) fun s t _ hs hts _ =>
    P'.isSome_of_subset hs (insert_subset_insert u hts) (insert_nonempty _ _)
  have hxP : {x} ∈ P.faces := h.outMap_mem
  have hPlink : P'.link u = Dl := by
    have h1 := link_map (f := ups) hinjU (v := x) h.outMap_mem
    rw [show ups x = u from Function.update_self _ _ _] at h1
    refine h1.trans ?_
    conv_rhs => rw [← map_id (P := Dl)]
    exact map_congr (fun p hp => Function.update_of_ne
      (fun e : p = x => hxD (e ▸ hp)) _ _) (hinjU.mono vertices_link_subset)
  have huP' : {u} ∈ P'.faces := (mem_faces_map hinjU).2
    ⟨{x}, hxP, by rw [image_singleton, show ups x = u from Function.update_self _ _ _]⟩
  have hfacesSt : St.faces = (coneOver K x ℓ (Nat.zero_le _)).faces := by
    ext s
    rw [show s ∈ St.faces ↔ s ∈ S.faces ∧ insert x s ∈ S.faces from mem_faces_restrict,
      mem_faces_coneOver]
    constructor
    · rintro ⟨hs, hins⟩
      by_cases hsx : s = {x}
      · exact Or.inl hsx
      · refine Or.inr (mem_faces_link.2 ⟨notMem_erase _ _, ?_, ?_⟩)
        · by_contra h0
          exact hsx (eq_singleton_iff_nonempty_unique_mem.2 ⟨nonempty_of_mem_faces hs,
            fun p hp => by_contra fun hpx => h0 ⟨p, mem_erase.2 ⟨hpx, hp⟩⟩⟩)
        · rwa [insert_erase_insert_eq x s]
    · rintro (rfl | hs)
      · exact ⟨hPS.mem_faces hxP, by
          rw [insert_eq_of_mem (mem_singleton_self x)]; exact hPS.mem_faces hxP⟩
      · obtain ⟨-, hne, hins⟩ := mem_faces_link.1 hs
        rw [insert_erase_insert_eq x s] at hins
        exact ⟨S.isSome_of_subset hins (subset_insert _ _) (hne.mono (erase_subset _ _)), hins⟩
  have hfacesSt' : St'.faces = (coneOver Dl u ℓ (Nat.zero_le _)).faces := by
    ext s
    rw [show s ∈ St'.faces ↔ s ∈ S'.faces ∧ insert u s ∈ P'.faces from mem_faces_restrict,
      mem_faces_coneOver, ← hPlink]
    constructor
    · rintro ⟨hs, hins⟩
      by_cases hsu : s = {u}
      · exact Or.inl hsu
      · refine Or.inr (mem_faces_link.2 ⟨notMem_erase _ _, ?_, ?_⟩)
        · by_contra h0
          exact hsu (eq_singleton_iff_nonempty_unique_mem.2 ⟨nonempty_of_mem_faces hs,
            fun p hp => by_contra fun hpu => h0 ⟨p, mem_erase.2 ⟨hpu, hp⟩⟩⟩)
        · rwa [insert_erase_insert_eq u s]
    · rintro (rfl | hs)
      · exact ⟨hPS'.mem_faces huP', by
          rw [insert_eq_of_mem (mem_singleton_self u)]; exact huP'⟩
      · obtain ⟨-, hne, hins⟩ := mem_faces_link.1 hs
        rw [insert_erase_insert_eq u s] at hins
        exact ⟨hPS'.mem_faces (P'.isSome_of_subset hins (subset_insert _ _)
          (hne.mono (erase_subset _ _))), hins⟩
  have hA : ∀ s ∈ K.faces, s ∈ R.faces ∧ s ∈ St.faces ∧ s ∈ St'.faces := fun s hs => by
    obtain ⟨hxs, hne, hins⟩ := mem_faces_link.1 hs
    have hsS := S.isSome_of_subset hins (subset_insert _ _) hne
    refine ⟨mem_faces_restrict.2 ⟨hsS, hxs⟩, mem_faces_restrict.2 ⟨hsS, hins⟩, ?_⟩
    rw [hfacesSt']
    have := (he₀.symm.image_data hs hne (Function.injective_id.injOn)).1
    rwa [image_id] at this
  obtain ⟨σ₀, hσ₀, hl⟩ : ∃ σ, P.label {x} = some σ ∧ σ = ℓ :=
    ⟨ℓ, by rw [← image_singleton, h.label_end {v} h.mem, hℓ], rfl⟩
  subst hl
  have hidx : (σ₀.1 : ℕ) ≠ 0 := fun h0 => by
    have := M.card_le hℓ
    rw [card_singleton] at this
    omega
  obtain ⟨e₁, he₁⟩ := exists_iso_of_agree e₀ K.faces hfacesSt hfacesSt'
    (fun s hs => by
      by_cases hsf : s ∈ St.faces
      · rw [← (sub_restrict _ _ _).label_eq s hsf, label_coneOver]
        split_ifs with hsx
        · rw [hsx, hPS.label_eq _ hxP, hσ₀]
        · have hsK : s.erase x ∈ K.faces :=
            (mem_faces_coneOver.1 (hfacesSt ▸ hsf)).resolve_left hsx
          have hxs : x ∈ s := by
            by_contra hxs
            rw [erase_eq_of_notMem hxs] at hsK
            exact hs hsK
          rw [label_link_of_mem hsK, insert_erase hxs]
      · rw [Option.not_isSome_iff_eq_none.1 hsf,
          Option.not_isSome_iff_eq_none.1 (show ¬(_ : Option _).isSome from
            fun h' => hsf (hfacesSt.symm ▸ h'))])
    (fun s hs hT => by
      have hsf := hT.mem_faces
      obtain ⟨σ, hσ, hc⟩ := hT
      have hsx : s ≠ {x} := fun e => by
        subst e
        rw [← (sub_restrict _ _ _).label_eq {x} hsf, hPS.label_eq _ hxP, hσ₀] at hσ
        obtain rfl := Option.some_inj.1 hσ
        rw [card_singleton] at hc
        omega
      have hsK : s.erase x ∈ K.faces :=
        (mem_faces_coneOver.1 (hfacesSt ▸ hsf)).resolve_left hsx
      have hxs : x ∈ s := by
        by_contra hxs
        rw [erase_eq_of_notMem hxs] at hsK
        exact hs hsK
      have hST : S.IsTop s := ⟨σ, ((sub_restrict _ _ _).label_eq s hsf).trans hσ, hc⟩
      have hKT : K.IsTop (s.erase x) :=
        (isTop_link hsK).2 (by rwa [insert_erase hxs])
      have hC : (coneOver K x σ₀ (Nat.zero_le _)).IsTop s := by
        refine ⟨σ, ?_, hc⟩
        rw [label_coneOver, if_neg hsx, label_link_of_mem hsK, insert_erase hxs]
        exact ((sub_restrict _ _ _).label_eq s hsf).trans hσ
      rw [← (sub_restrict _ _ _).orient_eq s ⟨σ, hσ, hc⟩, orient_coneOver hC hsx, orient_link hKT,
        insert_erase hxs, mul_assoc, Int.units_mul_self, mul_one])
    (fun s hs => by
      by_cases hsf : s ∈ St'.faces
      · rw [← (sub_restrict _ _ _).label_eq s hsf, label_coneOver]
        have hins : insert u s ∈ P'.faces := (mem_faces_restrict.1 hsf).2
        by_cases hus : u ∈ s
        · rw [insert_eq_of_mem hus] at hins
          rw [hPS'.label_eq s hins]
          split_ifs with hsu
          · rw [hsu, show ({u} : Finset ℕ) = ({x} : Finset ℕ).image ups by
              rw [image_singleton, show ups x = u from Function.update_self _ _ _],
              label_map_image hinjU (subset_vertexFinset hxP), hσ₀]
          · have hsD : s.erase u ∈ (P'.link u).faces := by
              rw [hPlink]
              exact (mem_faces_coneOver.1 (hfacesSt' ▸ hsf)).resolve_left hsu
            rw [← hPlink, label_link_of_mem hsD, insert_erase hus]
        · refine absurd ?_ hs
          rw [hK, faces_union]
          left
          have hne := nonempty_of_mem_faces hsf
          rw [← hPlink]
          exact mem_faces_link.2 ⟨hus, hne, hins⟩
      · rw [Option.not_isSome_iff_eq_none.1 hsf,
          Option.not_isSome_iff_eq_none.1 (show ¬(_ : Option _).isSome from
            fun h' => hsf (hfacesSt'.symm ▸ h'))])
    (fun s hs hT => by
      have hsf := hT.mem_faces
      obtain ⟨σ, hσ, hc⟩ := hT
      have hins : insert u s ∈ P'.faces := (mem_faces_restrict.1 hsf).2
      have hus : u ∈ s := by
        by_contra hus
        refine hs ?_
        rw [hK, faces_union, ← hPlink]
        exact Or.inl (mem_faces_link.2 ⟨hus, nonempty_of_mem_faces hsf, hins⟩)
      rw [insert_eq_of_mem hus] at hins
      have hσ' : P'.label s = some σ := by
        rw [← hPS'.label_eq s hins, (sub_restrict _ _ _).label_eq s hsf]
        exact hσ
      have hsu : s ≠ {u} := fun e => by
        subst e
        rw [show ({u} : Finset ℕ) = ({x} : Finset ℕ).image ups by
          rw [image_singleton, show ups x = u from Function.update_self _ _ _],
          label_map_image hinjU (subset_vertexFinset hxP), hσ₀] at hσ'
        obtain rfl := Option.some_inj.1 hσ'
        rw [card_singleton] at hc
        omega
      have hsD : s.erase u ∈ (P'.link u).faces := by
        rw [hPlink]
        exact (mem_faces_coneOver.1 (hfacesSt' ▸ hsf)).resolve_left hsu
      have hDT : (P'.link u).IsTop (s.erase u) :=
        (isTop_link hsD).2 (by rw [insert_erase hus]; exact ⟨σ, hσ', hc⟩)
      have hC : (coneOver Dl u σ₀ (Nat.zero_le _)).IsTop s := by
        refine ⟨σ, ?_, hc⟩
        rw [label_coneOver, if_neg hsu, ← hPlink, label_link_of_mem hsD, insert_erase hus, hσ']
      rw [← (sub_restrict _ _ _).orient_eq s ⟨σ, hσ, hc⟩, hPS'.orient_eq s ⟨σ, hσ', hc⟩,
        orient_coneOver hC hsu, ← hPlink, orient_link hDT, insert_erase hus, mul_assoc,
        Int.units_mul_self, mul_one])
    (fun s hs => by
      obtain ⟨h1, h2, h3⟩ := hA s hs
      rw [← (sub_restrict _ _ _).label_eq s h2, ← (sub_restrict _ _ _).label_eq s h3,
        hR.label_eq s h1, hRS'.label_eq s h1])
    (fun s hs hT => by
      obtain ⟨h1, h2, h3⟩ := hA s hs
      obtain ⟨σ, hσ, hc⟩ := hT
      have hST : S.IsTop s := ⟨σ, ((sub_restrict _ _ _).label_eq s h2).trans hσ, hc⟩
      have hRT := (hR.isTop_iff h1).1 hST
      have hS'T := hRS'.isTop hRT
      rw [← (sub_restrict _ _ _).orient_eq s ⟨σ, hσ, hc⟩,
        ← (sub_restrict _ _ _).orient_eq s (((sub_restrict _ _ _).isTop_iff h3).1 hS'T),
        hR.orient_eq s hRT, hRS'.orient_eq s hRT])
    he₀
  have hfix : ∀ y : St.Space, St.support y.1 ∈ K.faces → (e₁.toHomeomorph y).1 = y.1 :=
    fun y hy => by
      have hd :=
        (he₁ _ _ _ he₀).image_data hy (nonempty_of_mem_faces hy) Function.injective_id.injOn
      rw [image_id] at hd
      rw [hd.2.2 y subset_rfl, markPoint_id]
      funext p
      split_ifs with hp
      · rfl
      · exact (eq_zero_of_support_subset y subset_rfl hp).symm
  have hfix' : ∀ y : St'.Space, St'.support y.1 ∈ K.faces →
      (e₁.toHomeomorph.symm y).1 = y.1 := fun y hy => by
      have hd := (he₁ _ _ _ he₀).symm.image_data hy (nonempty_of_mem_faces hy)
        Function.injective_id.injOn
      rw [image_id] at hd
      show (e₁.symm.toHomeomorph y).1 = y.1
      rw [hd.2.2 y subset_rfl, markPoint_id]
      funext p
      split_ifs with hp
      · rfl
      · exact (eq_zero_of_support_subset y subset_rfl hp).symm
  have hcovP : S.faces ⊆ St.faces ∪ R.faces := fun s hs => by
    by_cases hxs : x ∈ s
    · exact Or.inl (mem_faces_restrict.2 ⟨hs, by rwa [insert_eq_of_mem hxs]⟩)
    · exact Or.inr (mem_faces_restrict.2 ⟨hs, hxs⟩)
  have hcovQ : S'.faces ⊆ St'.faces ∪ R.faces := fun s hs => by
    rcases (faces_union P' Λ').subset hs with hs' | hs'
    · obtain ⟨r, hr, rfl⟩ := exists_of_mem_faces_map hs'
      by_cases hxr : x ∈ r
      · refine Or.inl (mem_faces_restrict.2 ⟨hs, ?_⟩)
        rw [insert_eq_of_mem (by rw [image_update_of_mem hxr]; exact mem_insert_self _ _)]
        exact hs'
      · rw [image_update_of_notMem hxr]
        exact Or.inr (mem_faces_restrict.2 ⟨hPS.mem_faces hr, hxr⟩)
    · obtain ⟨h1, h2⟩ := mem_faces_restrict.1 hs'
      exact Or.inr (mem_faces_restrict.2 ⟨hΛS.mem_faces h1, h2⟩)
  have hsupp : ∀ {A B : StratifiedComplex L 0} (y : A.Space) (z : B.Space), y.1 = z.1 →
      A.support y.1 = B.support z.1 := fun y z hyz => by
    ext p
    rw [← ne_zero_iff_mem_support y, ← ne_zero_iff_mem_support z, hyz]
  obtain ⟨e, -, he⟩ := exists_iso_of_cover (sub_restrict _ _ _) hR (sub_restrict _ _ _) hRS' e₁
    (Iso.refl R) hcovP hcovQ
    (fun y z hyz => by
      obtain ⟨hsS, hins⟩ := mem_faces_restrict.1 y.2.2.2.1
      have hxs : x ∉ St.support y.1 :=
        hsupp y z hyz ▸ (mem_faces_restrict.1 z.2.2.2.1).2
      exact (hfix y (mem_faces_link.2 ⟨hxs, nonempty_of_mem_faces y.2.2.2.1, hins⟩)).trans hyz)
    (fun y z hyz => by
      obtain ⟨-, hins⟩ := mem_faces_restrict.1 y.2.2.2.1
      have hσ := hsupp y z hyz
      obtain ⟨hsS, hxs⟩ := mem_faces_restrict.1 z.2.2.2.1
      rw [← hσ] at hsS hxs
      set σ := St'.support y.1
      have hne : σ.Nonempty := nonempty_of_mem_faces y.2.2.2.1
      refine (hfix' y (mem_faces_link.2 ⟨hxs, hne, ?_⟩)).trans hyz
      by_cases huσ : u ∈ σ
      · have hσΛ : σ ∈ Λ.faces := ((faces_union P Λ).subset hsS).resolve_left fun h' =>
          h.notMem (mem_vertices_of_mem h' huσ)
        refine hΛS.mem_faces ?_
        have hverts : ∀ p ∈ σ, p ≠ u → p ∈ P.vertices := fun p hp hpu => by
          obtain ⟨r, hr, hri⟩ := exists_of_mem_faces_map hins
          obtain ⟨q, hq, hqp⟩ := mem_image.1 (hri.symm ▸ mem_insert_of_mem hp)
          have hqx : q ≠ x := fun e => hpu (by rw [← hqp, e]; exact Function.update_self _ _ _)
          rw [← hqp, show ups q = q from Function.update_of_ne hqx _ _]
          exact mem_vertices_of_mem hr hq
        rw [mem_faces, h.label_insert σ hσΛ huσ hverts]
        exact hσΛ
      · obtain ⟨r, hr, hri⟩ := exists_of_mem_faces_map hins
        have hxr : x ∈ r := by
          by_contra hxr
          rw [image_update_of_notMem hxr] at hri
          exact h.notMem (mem_vertices_of_mem hr (hri ▸ mem_insert_self u σ))
        rw [image_update_of_mem hxr] at hri
        have hur : u ∉ r.erase x := fun h' =>
          h.notMem (mem_vertices_of_mem hr (mem_of_mem_erase h'))
        have hrσ : r.erase x = σ := by
          rw [← erase_insert hur, hri, erase_insert huσ]
        refine hPS.mem_faces ?_
        rw [show St'.support y.1 = r.erase x from hrσ.symm, insert_erase hxr]
        exact hr)
  refine ⟨e, fun s ⟨hs, hxs⟩ w hw0 hw1 => ?_⟩
  have hsR : s ∈ R.faces := mem_faces_restrict.2 ⟨hs, hxs⟩
  let y : R.Space := ⟨markPoint id s w, mem_points_of_mem_faces hsR
    (fun _ => sum_nonneg fun p _ => hw0 p)
    (fun p hp => sum_eq_zero fun q hq =>
      (hp ((mem_filter.1 hq).2 ▸ (mem_filter.1 hq).1)).elim)
    (by
      refine Eq.trans (sum_congr rfl fun p hp => ?_) hw1
      simp [markPoint, filter_eq', hp])⟩
  exact ⟨hR.point y, rfl, congrArg Subtype.val (he y)⟩

end PushData

end DefectTQFT.StratifiedComplex

end
