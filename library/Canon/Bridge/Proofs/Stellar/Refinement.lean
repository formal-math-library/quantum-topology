import Canon.Bridge.Proofs.Stellar.CellBall
import Canon.Bridge.Proofs.Stellar.StarFace

/-!
# The chains of cells of a refined family

The complexes of chains of the cells of a piecewise-linear family and of its refinement by a family
linear on each closed cell are linked: cell by cell from below, the ball of the chains inside a
cell is traded for the cone on the chains in its boundary.

## Main results

* `Canon.Stellar.linked_chains_refinement`: the two complexes of chains are linked.
-/

open Set

namespace Canon.Stellar

variable {U V κ κ' : Type*} [DecidableEq U] [DecidableEq V] {car : U → Finset V}
  {K : Set (Finset V)} {F : κ → (V → ℝ) → ℝ} {H : κ' → (V → ℝ) → ℝ}

omit [DecidableEq U] [DecidableEq V] in
/-- A finite family can be named injectively by vertices with prescribed carriers. -/
theorem exists_naming [Nonempty U] {α : Type*} {P : Set α} (hP : P.Finite) (τ : α → Finset V)
    (hτ : ∀ a ∈ P, (τ a).Nonempty)
    (hnew : ∀ τ : Finset V, τ.Nonempty → {x | car x = τ}.Infinite) :
    ∃ f : α → U, InjOn f P ∧ ∀ a ∈ P, car (f a) = τ a := by
  classical
  have := hP.fintype
  refine ⟨fun a => if ha : a ∈ P then
      ((hnew (τ a) (hτ a ha)).natEmbedding _ (Fintype.equivFin P ⟨a, ha⟩)).1
    else Classical.arbitrary U, fun a ha b hb h => ?_, fun a ha => ?_⟩
  · have hτab : τ a = τ b := by
      have := congrArg car h
      simp only [dif_pos ha, dif_pos hb] at this
      rwa [((hnew (τ a) (hτ a ha)).natEmbedding _ _).2,
        ((hnew (τ b) (hτ b hb)).natEmbedding _ _).2] at this
    simp only [dif_pos ha, dif_pos hb] at h
    have key : ∀ {s t : Finset V} (hs : {x | car x = s}.Infinite) (ht : {x | car x = t}.Infinite)
        (m n : ℕ), s = t → (hs.natEmbedding _ m).1 = (ht.natEmbedding _ n).1 → m = n := by
      rintro s t hs ht m n rfl h
      exact (hs.natEmbedding _).injective (Subtype.ext h)
    have := key _ _ _ _ hτab h
    exact congrArg Subtype.val ((Fintype.equivFin P).injective (Fin.ext this))
  · simp only [dif_pos ha]
    exact ((hnew (τ a) (hτ a ha)).natEmbedding _ _).2

omit [DecidableEq U] in
/-- The union of finitely many members of the base, pairwise comparable, is a member. -/
theorem biUnion_mem_of_comparable (hempty : ∅ ∈ K) {α : Type*} {S : α → Finset V} {C : Finset α}
    (hS : ∀ a ∈ C, S a ∈ K) (h : ∀ a ∈ C, ∀ b ∈ C, S a ⊆ S b ∨ S b ⊆ S a) : C.biUnion S ∈ K := by
  obtain rfl | hne := C.eq_empty_or_nonempty
  · simpa using hempty
  obtain ⟨m, hm, hmax⟩ := C.exists_max_image (fun a => (S a).card) hne
  rw [show C.biUnion S = S m from (Finset.biUnion_subset.2 fun a ha => ?_).antisymm
    (Finset.subset_biUnion_of_mem S hm)]
  · exact hS m hm
  · exact (h a ha m hm).elim id fun h' => (Finset.eq_of_subset_of_card_le h' (hmax a ha)).ge

/-- A complex of chains is carried when related members have comparable supports in the base. -/
theorem carried_chains (hempty : ∅ ∈ K) {α : Type*} {R : α → α → Prop} {f : α → U} {P : Set α}
    (hmem : ∀ a ∈ P, car (f a) ∈ K)
    (h : ∀ a ∈ P, ∀ b ∈ P, R a b → car (f a) ⊆ car (f b) ∨ car (f b) ⊆ car (f a)) :
    Carried car K (chains R f P) := by
  classical
  rintro _ ⟨C, hC, hR, rfl⟩
  rw [Finset.image_biUnion]
  refine biUnion_mem_of_comparable hempty (fun a ha => hmem a (hC ha)) fun a ha b hb => ?_
  rcases eq_or_ne a b with rfl | hne
  · exact Or.inl subset_rfl
  · exact h a (hC ha) b (hC hb) (hR ha hb hne)

omit [DecidableEq U] [DecidableEq V] in
/-- A face with no more zero signs than the sign vector of which it is a face is equal to it. -/
theorem IsFace.eq_of_card_zero_le {ι : Type*} [Fintype ι] {c d : ι → SignType} (h : IsFace c d)
    (hcard : (Finset.univ.filter fun i => c i = 0).card
      ≤ (Finset.univ.filter fun i => d i = 0).card) : c = d := by
  classical
  have hsub : (Finset.univ.filter fun i => d i = 0) ⊆ Finset.univ.filter fun i => c i = 0 :=
    fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact signLE_zero.1 (hi ▸ h i)
  have he := Finset.eq_of_subset_of_card_le hsub hcard
  refine funext fun i => ?_
  rcases h i with h' | h'
  · rw [h']
    exact ((Finset.mem_filter.1 (he.symm.subset
      (Finset.mem_filter.2 ⟨Finset.mem_univ i, h'⟩))).2).symm
  · exact h'

/-- The comparability of the cells of the two families in a mixed family. -/
def MixedComparable : (V ⊕ κ ⊕ κ' → SignType) ⊕ (V ⊕ κ → SignType) →
    (V ⊕ κ ⊕ κ' → SignType) ⊕ (V ⊕ κ → SignType) → Prop
  | .inl d, .inl d' => CellComparable d d'
  | .inr c, .inr c' => CellComparable c c'
  | .inl d, .inr c => IsFace (cellProj d) c
  | .inr c, .inl d => IsFace (cellProj d) c

/-- The mixed family with the coarse cells in `D` refined. -/
def mixedCells (K : Set (Finset V)) (F : κ → (V → ℝ) → ℝ) (H : κ' → (V → ℝ) → ℝ)
    (D : Set (V ⊕ κ → SignType)) : Set ((V ⊕ κ ⊕ κ' → SignType) ⊕ (V ⊕ κ → SignType)) :=
  Sum.inl '' {d ∈ cells K (Sum.elim F H) | cellProj d ∈ D} ∪ Sum.inr '' (cells K F \ D)

variable [Fintype V] [Fintype κ] [Fintype κ']

/-- The chains of the cells of a family and those of its refinement by a family which is linear on
each of its closed cells are linked. -/
theorem linked_chains_refinement [Infinite U] (hK : IsLowerSet K) (hempty : ∅ ∈ K)
    (hnew : ∀ τ : Finset V, τ.Nonempty → {x | car x = τ}.Infinite)
    (hF : IsPiecewiseLinearFamily K F)
    (hH : ∀ c ∈ cells K F, ∃ L : κ' → (V → ℝ) →ₗ[ℝ] ℝ,
      ∀ x ∈ coneOn K, IsFace (signs F x) c → ∀ j, L j x = H j x)
    {f₀ : (V ⊕ κ → SignType) → U} (hf₀ : InjOn f₀ (cells K F))
    (hc₀ : ∀ c ∈ cells K F, car (f₀ c) = cellSupport c)
    {f₁ : (V ⊕ κ ⊕ κ' → SignType) → U} (hf₁ : InjOn f₁ (cells K (Sum.elim F H)))
    (hc₁ : ∀ d ∈ cells K (Sum.elim F H), car (f₁ d) = cellSupport d) :
    Linked car K (chains CellComparable f₀ (cells K F))
      (chains CellComparable f₁ (cells K (Sum.elim F H))) := by
  classical
  -- names in the mixed family
  set coarse : (V ⊕ κ ⊕ κ' → SignType) ⊕ (V ⊕ κ → SignType) → (V ⊕ κ → SignType) :=
    Sum.elim cellProj id with hcoarse
  set P : Set ((V ⊕ κ ⊕ κ' → SignType) ⊕ (V ⊕ κ → SignType)) :=
    Sum.inl '' cells K (Sum.elim F H) ∪ Sum.inr '' cells K F with hP
  have hPmem : ∀ a ∈ P, coarse a ∈ cells K F := by
    rintro _ (⟨d, hd, rfl⟩ | ⟨c, hc, rfl⟩)
    exacts [cellProj_mem hd, hc]
  obtain ⟨f, hf, hcf⟩ := exists_naming (car := car) (Set.toFinite P)
    (fun a => cellSupport (coarse a)) (fun a ha => cellSupport_nonempty (hPmem a ha)) hnew
  have hMP : ∀ D, mixedCells K F H D ⊆ P := fun D => by
    rintro _ (⟨d, hd, rfl⟩ | ⟨c, hc, rfl⟩)
    exacts [Or.inl ⟨d, hd.1, rfl⟩, Or.inr ⟨c, hc.1, rfl⟩]
  have hrel : ∀ a b, MixedComparable a b →
      cellSupport (coarse a) ⊆ cellSupport (coarse b) ∨
        cellSupport (coarse b) ⊆ cellSupport (coarse a) := by
    rintro (d | c) (d' | c') h
    · exact h.imp (fun h => cellSupport_mono h.cellProj) fun h => cellSupport_mono h.cellProj
    · exact Or.inl (cellSupport_mono h)
    · exact Or.inr (cellSupport_mono h)
    · exact h.imp cellSupport_mono cellSupport_mono
  have hcarried : ∀ {Q}, Q ⊆ P → Carried car K (chains MixedComparable f Q) := fun hQ =>
    carried_chains hempty (fun a ha => hcf a (hQ ha) ▸ cellSupport_mem hK (hPmem a (hQ ha)))
      fun a ha b hb h => by rw [hcf a (hQ ha), hcf b (hQ hb)]; exact hrel a b h
  have main : ∀ D : Finset (V ⊕ κ → SignType), (∀ c ∈ D, c ∈ cells K F) →
      (∀ c ∈ D, ∀ c' ∈ cells K F, IsFace c' c → c' ∈ D) →
      Linked car K (chains MixedComparable f (mixedCells K F H ∅))
        (chains MixedComparable f (mixedCells K F H D)) := by
    intro D
    induction D using Finset.strongInduction with
    | _ D ih =>
      intro hD hdown
      obtain rfl | hne := D.eq_empty_or_nonempty
      · exact Linked.of_eq (by simp)
      obtain ⟨c, hc, hmin⟩ := D.exists_min_image
        (fun c => (Finset.univ.filter fun i => c i = 0).card) hne
      have hmax : ∀ c' ∈ D, IsFace c c' → c' = c := fun c' hc' h =>
        (h.eq_of_card_zero_le (hmin c' hc')).symm
      have hdown' : ∀ c' ∈ D.erase c, ∀ c'' ∈ cells K F, IsFace c'' c' → c'' ∈ D.erase c :=
        fun c' hc' c'' hc'' h => by
          obtain ⟨hne', hc'D⟩ := Finset.mem_erase.1 hc'
          refine Finset.mem_erase.2 ⟨fun e => hne' (hmax c' hc'D (e ▸ h)), hdown c' hc'D c'' hc'' h⟩
      refine (ih _ (Finset.erase_ssubset hc) (fun c' hc' => hD c' (Finset.mem_of_mem_erase hc'))
        hdown').trans ?_
      have hcK := hD c hc
      obtain ⟨L, hL⟩ := hH c hcK
      -- the parts
      set M := mixedCells K F H ↑(D.erase c) with hM
      set up : Set ((V ⊕ κ ⊕ κ' → SignType) ⊕ (V ⊕ κ → SignType)) :=
        Sum.inr '' {c' ∈ cells K F | IsFace c c' ∧ c' ≠ c} with hup
      set B : Set ((V ⊕ κ ⊕ κ' → SignType) ⊕ (V ⊕ κ → SignType)) :=
        Sum.inl '' refinedCells K F H c with hB
      set S : Set ((V ⊕ κ ⊕ κ' → SignType) ⊕ (V ⊕ κ → SignType)) :=
        Sum.inl '' {d ∈ refinedCells K F H c | cellProj d ≠ c} with hS
      set R := M \ {Sum.inr c} with hR
      have hcM : Sum.inr c ∈ M := Or.inr ⟨c, ⟨hcK, by simp⟩, rfl⟩
      have hupD : ∀ c' ∈ cells K F, IsFace c c' → c' ≠ c → c' ∉ (D.erase c : Set _) :=
        fun c' _ h hne h' => hne (hmax c' (Finset.mem_of_mem_erase h') h)
      have hupM : up ⊆ R := by
        rintro _ ⟨c', ⟨hc', h, hne'⟩, rfl⟩
        exact ⟨Or.inr ⟨c', ⟨hc', hupD c' hc' h hne'⟩, rfl⟩, by simpa using hne'⟩
      have hSM : S ⊆ R := by
        rintro _ ⟨d, ⟨hd, hne'⟩, rfl⟩
        refine ⟨Or.inl ⟨d, ⟨hd.1, ?_⟩, rfl⟩, by simp⟩
        exact Finset.mem_coe.2
          (Finset.mem_erase.2 ⟨hne', hdown c hc _ (cellProj_mem hd.1) hd.2⟩)
      have hold : M = R ∪ (insert (Sum.inr c) S ∪ up) := by
        refine Subset.antisymm (fun a ha => ?_)
          (union_subset sdiff_subset (union_subset (insert_subset hcM ?_) ?_))
        · by_cases h : a = Sum.inr c
          exacts [Or.inr (Or.inl (Or.inl h)), Or.inl ⟨ha, h⟩]
        exacts [hSM.trans sdiff_subset, hupM.trans sdiff_subset]
      have hnew' : mixedCells K F H ↑D = R ∪ (B ∪ up) := by
        ext a
        constructor
        · rintro (⟨d, ⟨hd, hdD⟩, rfl⟩ | ⟨c', ⟨hc', hc'D⟩, rfl⟩)
          · by_cases h : cellProj d = c
            · exact Or.inr (Or.inl ⟨d, ⟨hd, h ▸ IsFace.refl _⟩, rfl⟩)
            · exact Or.inl ⟨Or.inl ⟨d, ⟨hd, Finset.mem_coe.2
                (Finset.mem_erase.2 ⟨h, hdD⟩)⟩, rfl⟩, by simp⟩
          · exact Or.inl ⟨Or.inr ⟨c', ⟨hc', fun h => hc'D (Finset.mem_of_mem_erase h)⟩, rfl⟩,
              by simpa using fun e : c' = c => hc'D (e ▸ hc)⟩
        · rintro (⟨⟨d, ⟨hd, hdD⟩, rfl⟩ | ⟨c', ⟨hc', hc'D⟩, rfl⟩, ha⟩ | ⟨d, hd, rfl⟩ | h)
          · exact Or.inl ⟨d, ⟨hd, Finset.mem_of_mem_erase hdD⟩, rfl⟩
          · refine Or.inr ⟨c', ⟨hc', fun h => hc'D (Finset.mem_erase.2 ⟨?_, h⟩)⟩, rfl⟩
            simpa using ha
          · exact Or.inl ⟨d, ⟨hd.1, hdown c hc _ (cellProj_mem hd.1) hd.2⟩, rfl⟩
          · obtain ⟨c', ⟨hc', h, hne'⟩, rfl⟩ := h
            exact Or.inr ⟨c', ⟨hc', fun h' => hne' (hmax c' h' h)⟩, rfl⟩
      have hBP : B ⊆ P := by rintro _ ⟨d, hd, rfl⟩; exact Or.inl ⟨d, hd.1, rfl⟩
      have hsplit : ∀ a ∈ R, a ∉ insert (Sum.inr c) S ∪ up → a ∉ B ∪ up →
          ¬ MixedComparable a (Sum.inr c) ∧
            ∀ d ∈ refinedCells K F H c, cellProj d = c → ¬ MixedComparable a (Sum.inl d) := by
        rintro a ⟨ha, hac⟩ hau hau'
        rcases ha with ⟨d', ⟨hd', hd'D⟩, rfl⟩ | ⟨c', ⟨hc', hc'D⟩, rfl⟩
        · have hd'c : ¬ IsFace (cellProj d') c := fun h => hau' (Or.inl ⟨d', ⟨hd', h⟩, rfl⟩)
          refine ⟨hd'c, fun d _ hdc h => ?_⟩
          rcases h with h | h
          · exact hd'c (hdc ▸ h.cellProj)
          · exact (Finset.mem_erase.1 hd'D).1
              (hmax _ (Finset.mem_of_mem_erase hd'D) (hdc ▸ h.cellProj))
        · have hne' : c' ≠ c := fun e => hac (by simp [e])
          have h₁ : ¬ IsFace c c' := fun h => hau (Or.inr ⟨c', ⟨hc', h, hne'⟩, rfl⟩)
          have h₂ : ¬ IsFace c' c := fun h =>
            hc'D (Finset.mem_erase.2 ⟨hne', hdown c hc c' hc' h⟩)
          exact ⟨fun h => h.elim h₂ h₁, fun d _ hdc h => h₁ (hdc ▸ h)⟩
      rw [hold, hnew', chains_union (A := R) (B := insert (Sum.inr c) S ∪ up),
        chains_union (A := R) (B := B ∪ up)]
      rotate_left
      · intro a ha ha' b hb hb' h
        rcases hb with hb | hb
        · obtain ⟨d, hd, rfl⟩ := hb
          by_cases hdc : cellProj d = c
          · refine (hsplit a ha ?_ ha').2 d hd hdc h
            rintro ((rfl | ha₂) | ha₂)
            · exact ha.2 rfl
            · obtain ⟨d', hd', rfl⟩ := ha₂
              exact ha' (Or.inl ⟨d', hd'.1, rfl⟩)
            · exact ha' (Or.inr ha₂)
          · exact hb' (hSM ⟨d, ⟨hd, hdc⟩, rfl⟩)
        · exact hb' (hupM hb)
      · intro a ha ha' b hb hb' h
        rcases hb with (rfl | hb) | hb
        · refine (hsplit a ha ha' ?_).1 h
          rintro (⟨d, hd, rfl⟩ | ha₂)
          · by_cases hdc : cellProj d = c
            · rcases ha.1 with ⟨d', ⟨-, hd'D⟩, e⟩ | ⟨c', -, e⟩
              · obtain rfl := Sum.inl_injective e
                exact (Finset.mem_erase.1 hd'D).1 hdc
              · simp at e
            · exact ha' (Or.inl (Or.inr ⟨d, ⟨hd, hdc⟩, rfl⟩))
          · exact ha' (Or.inr ha₂)
        · exact hb' (hSM hb)
        · exact hb' (hupM hb)
      have hBup : ∀ a ∈ B, ∀ b ∈ up, MixedComparable a b ∧ MixedComparable b a := by
        rintro _ ⟨d, hd, rfl⟩ _ ⟨c', ⟨-, h, -⟩, rfl⟩
        exact ⟨hd.2.trans h, hd.2.trans h⟩
      rw [chains_join hBup, chains_join (A := insert (Sum.inr c) S) (B := up) fun a ha b hb => by
          rcases ha with rfl | ⟨d, hd, rfl⟩
          · obtain ⟨c', ⟨-, h, -⟩, rfl⟩ := hb
            exact ⟨Or.inl h, Or.inr h⟩
          · exact hBup _ ⟨d, hd.1, rfl⟩ b hb,
        chains_insert (a := Sum.inr c) fun a ha => by
          obtain ⟨d, hd, rfl⟩ := ha
          exact ⟨hd.1.2, hd.1.2⟩]
      have hupP : up ⊆ P := hupM.trans (sdiff_subset.trans (hMP _))
      have hinl : ∀ {Q : Set (V ⊕ κ ⊕ κ' → SignType)},
          chains MixedComparable f (Sum.inl '' Q) = chains CellComparable (f ∘ Sum.inl) Q :=
        fun {Q} => chains_image Sum.inl_injective.injOn fun _ _ _ _ => Iff.rfl
      have hball : Ball (chains MixedComparable f B) (chains MixedComparable f S) := by
        rw [hB, hS, hinl, hinl]
        exact ball_chains_refinedCells hF hcK hL fun d hd d' hd' e =>
          Sum.inl_injective (hf (Or.inl ⟨d, hd.1, rfl⟩) (Or.inl ⟨d', hd'.1, rfl⟩) e)
      have hcP : Sum.inr c ∈ P := Or.inr ⟨c, hcK, rfl⟩
      have hne_c : ∀ a ∈ P, a ≠ Sum.inr c → f a ≠ f (Sum.inr c) := fun a ha h e =>
        h (hf ha hcP e)
      refine (hball.linked_cone (σ := cellSupport c) (Y := chains MixedComparable f up)
        (a := f (Sum.inr c)) hK (hnew _ (cellSupport_nonempty hcK))
        (isComplex_chains (Set.toFinite _)) (isComplex_chains (Set.toFinite _))
        (hcarried (sdiff_subset.trans (hMP _))) ?_ ?_ ?_ ?_ ?_ (hcf _ hcP) ?_ ?_ ?_).symm
      · rw [verts_chains]
        rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩
        rw [hcf _ (Or.inl ⟨d, hd.1, rfl⟩)]
        exact cellSupport_mono hd.2
      · rw [verts_chains, verts_chains]
        rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩ hdS
        rw [hcf _ (Or.inl ⟨d, hd.1, rfl⟩)]
        exact congrArg cellSupport (not_not.1 fun hne =>
          hdS ⟨_, ⟨d, ⟨hd, hne⟩, rfl⟩, rfl⟩ : cellProj d = c)
      · rintro _ ⟨C, hC, hpair, rfl⟩
        have := hcarried (Q := insert (Sum.inr c) up) (insert_subset hcP hupP)
          ((insert (Sum.inr c) C).image f) ⟨insert (Sum.inr c) C, by
            rw [Finset.coe_insert]; exact insert_subset_insert hC, by
            rw [Finset.coe_insert]
            refine hpair.insert fun b hb _ => ?_
            obtain ⟨c', ⟨-, h, -⟩, rfl⟩ := hC hb
            exact ⟨Or.inl h, Or.inr h⟩, rfl⟩
        rwa [Finset.image_insert, Finset.biUnion_insert, hcf _ hcP] at this
      · rw [verts_chains, verts_chains]
        rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
        obtain rfl := hf (hupP hb) (hBP ha) e
        obtain ⟨d, -, rfl⟩ := ha
        obtain ⟨c', -, e'⟩ := hb
        simp at e'
      · rw [verts_chains, verts_chains, verts_chains]
        rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
        obtain rfl := hf (hMP _ hb.1) (hBP ha) e
        obtain ⟨d, hd, rfl⟩ := ha
        refine ⟨_, ⟨d, ⟨hd, fun hdc => ?_⟩, rfl⟩, rfl⟩
        rcases hb.1 with ⟨d', ⟨-, hd'D⟩, e'⟩ | ⟨c', -, e'⟩
        · exact (Finset.mem_erase.1 hd'D).1 (Sum.inl_injective e' ▸ hdc)
        · simp at e'
      · rw [verts_chains]
        rintro ⟨a, ha, e⟩
        exact hne_c a (hBP ha) (by obtain ⟨d, -, rfl⟩ := ha; simp) e
      · rw [verts_chains]
        rintro ⟨a, ha, e⟩
        exact hne_c a (hupP ha) (fun h => (hupM ha).2 h) e
      · rw [verts_chains]
        rintro ⟨a, ha, e⟩
        exact hne_c a (hMP _ ha.1) ha.2 e
  have h := main (Set.toFinite (cells K F)).toFinset (fun c hc => by simpa using hc)
    fun c _ c' hc' _ => by simpa using hc'
  have h0 : mixedCells K F H (∅ : Set (V ⊕ κ → SignType)) = Sum.inr '' cells K F := by
    simp [mixedCells]
  have h1 : mixedCells K F H ↑(Set.toFinite (cells K F)).toFinset
      = Sum.inl '' cells K (Sum.elim F H) := by
    rw [Set.Finite.coe_toFinset]
    refine Subset.antisymm ?_ ?_
    · rintro a (⟨d, hd, rfl⟩ | ⟨c, hc, rfl⟩)
      exacts [⟨d, hd.1, rfl⟩, absurd hc.1 hc.2]
    · rintro _ ⟨d, hd, rfl⟩
      exact Or.inl ⟨d, ⟨hd, cellProj_mem hd⟩, rfl⟩
  rw [h0, h1, chains_image Sum.inr_injective.injOn fun _ _ _ _ => Iff.rfl,
    chains_image Sum.inl_injective.injOn fun _ _ _ _ => Iff.rfl] at h
  have hP₀ : ∀ c ∈ cells K F, Sum.inr c ∈ P := fun c hc => Or.inr ⟨c, hc, rfl⟩
  have hP₁ : ∀ d ∈ cells K (Sum.elim F H), Sum.inl d ∈ P := fun d hd => Or.inl ⟨d, hd, rfl⟩
  refine Linked.trans (linked_chains_relabel (Set.toFinite _) hf₀
    (fun c hc c' hc' e => Sum.inr_injective (hf (hP₀ c hc) (hP₀ c' hc') e))
    (fun c hc => by rw [hc₀ c hc]; exact (hcf _ (hP₀ c hc)).symm) ?_) (h.trans ?_)
  · exact carried_chains hempty (fun c hc => hc₀ c hc ▸ cellSupport_mem hK hc) fun c hc
      c' hc' h => by
      rw [hc₀ c hc, hc₀ c' hc']
      exact h.imp cellSupport_mono cellSupport_mono
  · refine linked_chains_relabel (Set.toFinite _)
      (fun d hd d' hd' e => Sum.inl_injective (hf (hP₁ d hd) (hP₁ d' hd') e)) hf₁
      (fun d hd => by rw [hc₁ d hd]; exact hcf _ (hP₁ d hd)) ?_
    exact carried_chains hempty
      (fun d hd => (hcf _ (hP₁ d hd)).symm ▸ cellSupport_mem hK (cellProj_mem hd))
      fun d hd d' hd' h => by
        rw [show car ((f ∘ Sum.inl) d) = _ from hcf _ (hP₁ d hd),
          show car ((f ∘ Sum.inl) d') = _ from hcf _ (hP₁ d' hd')]
        exact hrel (Sum.inl d) (Sum.inl d') h

end Canon.Stellar
