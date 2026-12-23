import Canon.DefectTQFT.RTDefect.Clauses.Witnesses.DeletedWalls
import Canon.Lemmas.DefectTQFT.Bord.MapLaws

/-!
# Deleting walls one by one

Surface strata that can be deleted together are closed connected walls, and deleting them one after
another gives the same bordism.

* `FurtherNotions.RTDefect.exists_isFilling`: some of the strata can be deleted alone.
* `FurtherNotions.RTDefect.exists_isFilling_iff_transGen`: deleting strata is deleting closed walls in
  turn.
* `FurtherNotions.RTDefect.fillWalls`: a cobordism with strata filled in.
-/

noncomputable section

open Finset

universe u

namespace FurtherNotions.RTDefect

open DefectTQFT DefectTQFT.RTDefect StratifiedComplex

variable {D : DefectData.{u} 3} {M N : DefectObj D} {P P' : DefectBordism M N}
  {F F₁ : Finset (Finset ℕ)} {x : D.Label 2} {r : D.Label 3}

/-- The link of a vertex depends on the simplices at the vertex. -/
theorem link_eq_of_forall {n c : ℕ} {L : Fin (n + 1) → Type u} {K K' : StratifiedComplex L c}
    {v : ℕ} (hl : ∀ s, v ∈ s → K.label s = K'.label s)
    (ho : ∀ s, v ∈ s → K.IsTop s → K.orient s = K'.orient s) : K.link v = K'.link v := by
  have hlab : ∀ u, (K.link v).label u = (K'.link v).label u := fun u => by
    show (if v ∈ u ∨ u = ∅ then none else K.label (insert v u)) =
      if v ∈ u ∨ u = ∅ then none else K'.label (insert v u)
    rw [hl _ (mem_insert_self v u)]
  refine ext_of_isTop hlab fun u hu => ?_
  have hu' : (K'.link v).IsTop u := by
    obtain ⟨y, hy, hc⟩ := hu
    exact ⟨y, (hlab u).symm.trans hy, hc⟩
  have hf : u ∈ (K.link v).faces := by
    obtain ⟨y, hy, -⟩ := hu
    exact mem_faces.2 (by rw [hy]; rfl)
  rw [orient_link hu, orient_link hu', ho _ (mem_insert_self v u) ((isTop_link hf).1 hu)]

/-- Whether a complex is modelled on defect data at a vertex depends on the simplices at it. -/
theorem isModelledAt_of_link_eq {n c : ℕ} {L : Fin (n + 1) → Type u}
    {adj : ∀ i : Fin n, L i.castSucc → ℤˣ → Class L (i + 1)} {K K' : StratifiedComplex L c} {v : ℕ}
    (hl : K'.label {v} = K.label {v}) (ho : K'.orient {v} = K.orient {v})
    (hk : K'.link v = K.link v) (h : IsModelledAt adj K v) : IsModelledAt adj K' v := by
  obtain ⟨y, o, hy, hc, h⟩ := h
  exact ⟨y, o, hl.trans hy, hc, by rw [ho, hk]; exact h⟩

/-- The strata beside one another in a deletion can be deleted separately. -/
theorem exists_isFilling (h : IsFilling P P' F r) (hF : IsWallUnion P F x)
    (hF₁ : IsWallUnion P F₁ x) (hsub : F₁ ⊆ F) : ∃ P₁ : DefectBordism M N, IsFilling P P₁ F₁ r := by
  classical
  have hface : ∀ s ∈ F₁, ∀ t ⊆ s, t.Nonempty → t ∈ F₁ := fun s hs t hts ht =>
    hF₁.2.2 s hs t (hF.2.1 t (mem_of_subset_of_isFilling h hF (hsub hs) hts ht)) (Or.inr hts)
  have hvert : ∀ s ∈ F₁, ∀ v ∈ s, {v} ∈ F₁ := fun s hs v hv =>
    hface s hs {v} (singleton_subset_iff.2 hv) (singleton_nonempty v)
  have hcard : ∀ s ∈ F₁, s.card ≤ 3 := fun s hs => by
    have := P.complex.card_le (hF₁.2.1 s hs)
    exact this
  let K : StratifiedComplex D.Label 0 :=
    { label := fun s => if s ∈ F₁ then some ⟨3, r⟩ else P.complex.label s
      label_empty := by
        rw [if_neg fun h0 => ?_, P.complex.label_empty]
        have := hF₁.2.1 ∅ h0
        simp [P.complex.label_empty] at this
      finite_faces := (P.complex.finite_faces).subset fun s hs => by
        simp only [Set.mem_ofPred_eq] at hs ⊢
        split_ifs at hs with h1
        · rw [hF₁.2.1 s h1]; rfl
        · exact hs
      isSome_of_subset := fun s t hs hts ht => by
        split_ifs with h1
        · rfl
        · refine P.complex.isSome_of_subset (s := s) ?_ hts ht
          split_ifs at hs with h2
          · rw [hF₁.2.1 s h2]; rfl
          · exact hs
      card_le := fun s y hy => by
        split_ifs at hy with h1
        · obtain rfl := Option.some_inj.1 hy
          exact (hcard s h1).trans (by simp)
        · exact P.complex.card_le hy
      orient := fun s => if s ∈ F₁ then 1 else P.complex.orient s
      orient_eq_one := fun s hs => by
        split_ifs with h1
        · rfl
        · exact P.complex.orient_eq_one s fun y hy => hs y (by rw [if_neg h1, hy]) }
  have hKl : ∀ s, K.label s = if s ∈ F₁ then some ⟨3, r⟩ else P.complex.label s := fun _ => rfl
  have hKo : ∀ s, K.orient s = if s ∈ F₁ then 1 else P.complex.orient s := fun _ => rfl
  have hoff : ∀ v, {v} ∉ F₁ → K.link v = P.complex.link v := fun v hv =>
    link_eq_of_forall (fun s hs => if_neg fun h1 => hv (hvert s h1 v hs))
      fun s hs _ => if_neg fun h1 => hv (hvert s h1 v hs)
  have hon : ∀ v, {v} ∈ F₁ → K.link v = P'.complex.link v := fun v hv => by
    have hiff : ∀ s, v ∈ s → (s ∈ F₁ ↔ s ∈ F) := fun s hs => ⟨fun h1 => hsub h1, fun h1 =>
      hF₁.2.2 {v} hv s (hF.2.1 s h1) (Or.inl (singleton_subset_iff.2 hs))⟩
    refine link_eq_of_forall (fun s hs => ?_) fun s hs hs' => ?_
    · rw [hKl, h.2.2.1]
      exact if_congr (hiff s hs) rfl rfl
    · have h1 : s ∉ F₁ := fun h1 => by
        obtain ⟨y, hy, hc⟩ := hs'
        rw [hKl, if_pos h1] at hy
        obtain rfl := Option.some_inj.1 hy
        have := hcard s h1
        simp only [add_zero] at hc
        have h4 : s.card = 4 := hc
        omega
      rw [hKo, if_neg h1, h.2.2.2 s (Or.inl fun h2 => h1 ((hiff s hs).2 h2))]
  have hin : ∀ s ∈ M.complex.faces, s.image P.inMap ∉ F₁ := fun s hs h1 => by
    obtain ⟨a, ha⟩ := nonempty_of_mem_faces hs
    exact (notMem_ends_of_isFilling h hF (hsub (hvert _ h1 _ (mem_image_of_mem _ ha)))).1
      ⟨a, mem_vertices_of_mem hs ha, rfl⟩
  have hout : ∀ s ∈ N.complex.faces, s.image P.outMap ∉ F₁ := fun s hs h1 => by
    obtain ⟨a, ha⟩ := nonempty_of_mem_faces hs
    exact (notMem_ends_of_isFilling h hF (hsub (hvert _ h1 _ (mem_image_of_mem _ ha)))).2
      ⟨a, mem_vertices_of_mem hs ha, rfl⟩
  refine ⟨{ complex := K
            inMap := P.inMap
            outMap := P.outMap
            injOn_in := P.injOn_in
            injOn_out := P.injOn_out
            label_in := fun s hs => (if_neg (hin s hs)).trans (P.label_in s hs)
            label_out := fun s hs => (if_neg (hout s hs)).trans (P.label_out s hs)
            disjoint_ends := P.disjoint_ends
            isModelled := fun v hv h1 h2 => ?_
            cone_in := fun v hv => ?_
            cone_out := fun v hv => ?_ }, rfl, rfl, fun s => ?_, fun s hs => ?_⟩
  · by_cases hvF : {v} ∈ F₁
    · have hl : P'.complex.label {v} = some ⟨3, r⟩ := (h.2.2.1 _).trans (if_pos (hsub hvF))
      refine isModelledAt_of_link_eq ((if_pos hvF).trans hl.symm) ((if_pos hvF).trans
        (P'.complex.orient_eq_one {v} fun y hy => ?_).symm) (hon v hvF)
        (P'.isModelled v (mem_faces.2 (by rw [hl]; rfl)) (by rwa [h.1]) (by rwa [h.2.1]))
      obtain rfl := Option.some_inj.1 (hy.symm.trans hl)
      simp
    · exact isModelledAt_of_link_eq (if_neg hvF) (if_neg hvF) (hoff v hvF)
        (P.isModelled v (by
          have : (K.label {v}).isSome := hv
          rw [hKl, if_neg hvF] at this
          exact this) h1 h2)
  · rw [hoff _ fun h1 => (notMem_ends_of_isFilling h hF (hsub h1)).1 ⟨v, hv, rfl⟩]
    exact P.cone_in v hv
  · rw [hoff _ fun h1 => (notMem_ends_of_isFilling h hF (hsub h1)).2 ⟨v, hv, rfl⟩]
    exact P.cone_out v hv
  · rw [hKl]
  · have h1 : s ∉ F₁ := hs.elim id fun h4 h1 => by
      have := hcard s h1
      omega
    exact if_neg h1

/-- A closed connected wall consists of whole surface strata. -/
theorem isWallUnion_of_isClosedWall (h : IsClosedWall P F x) : IsWallUnion P F x := by
  have hne : ∀ t : Finset ℕ, P.complex.label t = some ⟨2, x⟩ → t.Nonempty := fun t ht =>
    nonempty_of_mem_faces (mem_faces.2 (by rw [ht]; rfl))
  refine ⟨h.1, h.2.1, fun s hs t ht hst => h.2.2.2.1 s hs t ht ?_⟩
  rcases hst with hst | hst
  · rw [inter_eq_left.2 hst]
    exact hne s (h.2.1 s hs)
  · rw [inter_eq_right.2 hst]
    exact hne t ht

/-- The strata that can be deleted contain a closed connected wall. -/
theorem exists_isClosedWall (h : IsFilling P P' F r) (hF : IsWallUnion P F x) :
    ∃ F₁ ⊆ F, IsClosedWall P F₁ x := by
  classical
  have hvert : ∀ s ∈ F, ∀ v ∈ s, {v} ∈ F := fun s hs v hv => singleton_mem_of_isFilling h hF hs hv
  have hne : ∀ s ∈ F, s.Nonempty := fun s hs =>
    nonempty_of_mem_faces (P := P.complex) (mem_faces.2 (by rw [hF.2.1 s hs]; rfl))
  have hedge : ∀ s ∈ F, ∀ v ∈ s, ∀ w ∈ s, {v, w} ∈ F := fun s hs v hv w hw =>
    mem_of_subset_of_isFilling h hF hs (insert_subset hv (singleton_subset_iff.2 hw))
      (insert_nonempty _ _)
  obtain ⟨s₀, hs₀⟩ := hF.1
  obtain ⟨v₀, hv₀⟩ := hne s₀ hs₀
  let R := Relation.ReflTransGen fun p q => ({p, q} : Finset ℕ) ∈ F
  have hR : ∀ v w, R v w → R w v := fun v w hvw => by
    induction hvw with
    | refl => exact .refl
    | @tail b c _ hbc ih => exact .head (show {c, b} ∈ F from pair_comm c b ▸ hbc) ih
  have hmem : ∀ s, s ∈ F.filter (fun s => ∃ v ∈ s, R v₀ v) ↔ s ∈ F ∧ ∀ v ∈ s, R v₀ v := fun s => by
    rw [mem_filter]
    refine and_congr_right fun hs => ⟨fun ⟨v, hv, hv'⟩ w hw => hv'.tail (hedge s hs v hv w hw),
      fun h' => let ⟨v, hv⟩ := hne s hs; ⟨v, hv, h' v hv⟩⟩
  refine ⟨F.filter fun s => ∃ v ∈ s, R v₀ v, filter_subset _ _,
    ⟨s₀, mem_filter.2 ⟨hs₀, v₀, hv₀, .refl⟩⟩, fun s hs => hF.2.1 s (mem_filter.1 hs).1,
    fun s hs t hts ht => ?_, fun s hs t ht hst => ?_,
    fun v hv => notMem_ends_of_isFilling h hF (mem_filter.1 hv).1, fun v w hv hw => ?_⟩
  · obtain ⟨h1, h2⟩ := (hmem s).1 hs
    exact (hmem t).2 ⟨mem_of_subset_of_isFilling h hF h1 hts ht, fun v hv => h2 v (hts hv)⟩
  · obtain ⟨v, hv⟩ := hst
    obtain ⟨h1, h2⟩ := (hmem s).1 hs
    have h3 := hvert s h1 v (mem_inter.1 hv).1
    exact mem_filter.2 ⟨hF.2.2 _ h3 t ht (Or.inl (singleton_subset_iff.2 (mem_inter.1 hv).2)),
      v, (mem_inter.1 hv).2, h2 v (mem_inter.1 hv).1⟩
  · have h1 := ((hmem _).1 hv).2 v (mem_singleton_self v)
    have h2 := ((hmem _).1 hw).2 w (mem_singleton_self w)
    have key : ∀ a b, R v₀ a → R a b →
        Relation.ReflTransGen
          (fun p q => ({p, q} : Finset ℕ) ∈ F.filter fun s => ∃ v ∈ s, R v₀ v) a b :=
      fun a b ha hab => by
        induction hab with
        | refl => exact .refl
        | tail hab hbc ih =>
          exact ih.tail (mem_filter.2 ⟨hbc, _, mem_insert_self _ _, ha.trans hab⟩)
    exact key v w h1 ((hR _ _ h1).trans h2)

/-- **Walls are deleted one by one**: filling in surface strata with the label `x`, where this
leaves a bordism between the same surfaces, is filling in closed connected walls in turn. -/
theorem exists_isFilling_iff_transGen :
    (∃ F, IsWallUnion P F x ∧ IsFilling P P' F r) ↔
      Relation.TransGen (fun Q Q' : DefectBordism M N =>
        ∃ F, IsClosedWall Q F x ∧ IsFilling Q Q' F r) P P' := by
  classical
  constructor
  · rintro ⟨F, hF, h⟩
    induction hn : F.card using Nat.strong_induction_on generalizing P F with
    | _ n ih =>
      subst hn
      obtain ⟨F₁, hsub, hF₁⟩ := exists_isClosedWall h hF
      by_cases he : F₁ = F
      · exact .single ⟨F, he ▸ hF₁, h⟩
      obtain ⟨P₁, h₁⟩ := exists_isFilling h hF (isWallUnion_of_isClosedWall hF₁) hsub
      have hne : (F \ F₁).Nonempty := sdiff_nonempty.2 fun hs => he (subset_antisymm hsub hs)
      refine .head ⟨F₁, hF₁, h₁⟩ (ih _ (card_lt_card (sdiff_ssubset hsub hF₁.1)) (F \ F₁) ?_ ?_ rfl)
      · refine ⟨hne, fun s hs => ?_, fun s hs t ht hst => ?_⟩
        · rw [h₁.2.2.1, if_neg (mem_sdiff.1 hs).2]
          exact hF.2.1 s (mem_sdiff.1 hs).1
        · rw [h₁.2.2.1] at ht
          split_ifs at ht with h2
          · simp at ht
          · exact mem_sdiff.2 ⟨hF.2.2 s (mem_sdiff.1 hs).1 t ht hst, h2⟩
      · refine ⟨h.1.trans h₁.1.symm, h.2.1.trans h₁.2.1.symm, fun s => ?_, fun s hs => ?_⟩
        · rw [h.2.2.1, h₁.2.2.1]
          by_cases h2 : s ∈ F₁
          · simp [h2, hsub h2]
          · simp [h2]
        · by_cases h2 : s ∈ F₁
          · have h3 : s.card ≤ 3 := P.complex.card_le (hF₁.2.1 s h2)
            have h4 : ∀ Q : DefectBordism M N, Q.complex.label s = some ⟨3, r⟩ →
                Q.complex.orient s = 1 := fun Q hQ => Q.complex.orient_eq_one s fun y hy => by
              obtain rfl := Option.some_inj.1 (hy.symm.trans hQ)
              show s.card ≠ 4
              omega
            rw [h4 P' ((h.2.2.1 s).trans (if_pos (hsub h2))),
              h4 P₁ ((h₁.2.2.1 s).trans (if_pos h2))]
          · rw [h₁.2.2.2 s (Or.inl h2)]
            exact h.2.2.2 s (hs.imp_left fun h3 h4 => h3 (mem_sdiff.2 ⟨h4, h2⟩))
  · intro h
    induction h with
    | single h =>
      obtain ⟨F, hF, h⟩ := h
      exact ⟨F, (isWallUnion_of_isClosedWall hF), h⟩
    | @tail Q R _ h ih =>
      obtain ⟨F, hF, h'⟩ := ih
      obtain ⟨G, hG, hQ⟩ := h
      have hGP : ∀ s ∈ G, s ∉ F ∧ P.complex.label s = some ⟨2, x⟩ := fun s hs => by
        have := hG.2.1 s hs
        rw [h'.2.2.1] at this
        split_ifs at this with h2
        · simp at this
        · exact ⟨h2, this⟩
      refine ⟨F ∪ G, ⟨hF.1.mono subset_union_left, fun s hs => (mem_union.1 hs).elim (hF.2.1 s)
        fun h2 => (hGP s h2).2, fun s hs t ht hst => ?_⟩, hQ.1.trans h'.1, hQ.2.1.trans h'.2.1,
        fun s => ?_, fun s hs => ?_⟩
      · by_cases htF : t ∈ F
        · exact mem_union_left _ htF
        rcases mem_union.1 hs with h2 | h2
        · exact mem_union_left _ (hF.2.2 s h2 t ht hst)
        · exact mem_union_right _ ((isWallUnion_of_isClosedWall hG).2.2 s h2 t
            ((h'.2.2.1 t).trans ((if_neg htF).trans ht)) hst)
      · rw [hQ.2.2.1, h'.2.2.1]
        by_cases h2 : s ∈ G <;> by_cases h3 : s ∈ F <;> simp [h2, h3]
      · rw [hQ.2.2.2 s (hs.imp_left fun h2 h3 => h2 (mem_union_right _ h3)),
          h'.2.2.2 s (hs.imp_left fun h2 h3 => h2 (mem_union_left _ h3))]

/-- The cobordism `M` with the simplices `F` filled in. -/
def fillWalls {S T : DefectSurface D} (M : DefectCobordism S T)
    {Q : DefectBordism S.shape T.shape} (h : IsFilling M.shape Q F r)
    (hF : IsWallUnion M.shape F x) : DefectCobordism S T :=
  have hface : Q.complex.faces = M.shape.complex.faces := Set.ext fun s => by
    rw [mem_faces, mem_faces, h.2.2.1]
    split_ifs with hs
    · exact iff_of_true rfl (by rw [hF.2.1 s hs]; rfl)
    · rfl
  { M with
    shape := Q
    isRealisation := by
      obtain ⟨h1, h2, h3, h4, h5⟩ := M.isRealisation
      refine ⟨h1, h2, fun s => hface ▸ h3 s, hface ▸ h4, fun a ha hs => ?_⟩
      rw [h.2.2.2 _ (Or.inr ?_)]
      · exact h5 a ha hs
      · rw [card_image_of_injective _ ha.injective, card_univ, Fintype.card_fin]
    in_compat := h.1 ▸ M.in_compat
    out_compat := h.2.1 ▸ M.out_compat }

end FurtherNotions.RTDefect

end
