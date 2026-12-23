/-
Replacing one system of a model ball by another inside a larger system.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PlacementCells

/-!
# Replacing a copy of a model system

When a system contains the tetrahedra of one system of a model ball, carried by a map that is
injective over the interior of the ball, then putting the tetrahedra of another system of the ball
in their place gives a system again.

## Main results

* `DefectTQFT.ModelBall.exists_replace`: the new system.
-/

open Set Function CategoryTheory MonoidalCategory

noncomputable section

universe v u

namespace DefectTQFT.ModelBall

open TetraSystem

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {ι : Type}
  {n : ℕ} (M : ModelBall C ι n) {W : Type} [TopologicalSpace W] {B : Set W}

/-- **The replacement.**  The tetrahedra outside keep their places before those of the new system
of the ball. -/
theorem exists_replace (T : TetraSystem W B) (embed : C(M.space, W)) (i₀ i : ι) {m : ℕ}
    (inner₀ : Fin (M.system i₀).card ↪ Fin T.card) (outside₀ : Fin m ↪ Fin T.card)
    (range_outside : range outside₀ = (range inner₀)ᶜ)
    (cell_inner : ∀ t y, T.cell (inner₀ t) y = embed ((M.system i₀).cell t y))
    (positive_inner : ∀ t, T.positive (inner₀ t) = (M.system i₀).positive t)
    (hint : ∀ x y : M.space, (x : ℝ × ℝ × ℝ) ∈ interior M.space → embed x = embed y → x = y)
    (hoff : ∀ x : M.space, (x : ℝ × ℝ × ℝ) ∈ interior M.space →
      ∀ o y, T.cell (outside₀ o) y ≠ embed x)
    (hB : ∀ x : M.space, (x : ℝ × ℝ × ℝ) ∈ interior M.space → embed x ∉ B) :
    ∃ (T' : TetraSystem W B) (inner : Fin (M.system i).card ↪ Fin T'.card)
      (outside : Fin m ↪ Fin T'.card), range outside = (range inner)ᶜ ∧
      (∀ t y, T'.cell (inner t) y = embed ((M.system i).cell t y)) ∧
      (∀ t, T'.positive (inner t) = (M.system i).positive t) ∧
      (∀ o, T'.cell (outside o) = T.cell (outside₀ o)) ∧
      ∀ o, T'.positive (outside o) = T.positive (outside₀ o) := by
  classical
  let inner : Fin (M.system i).card ↪ Fin (m + (M.system i).card) :=
    ⟨Fin.natAdd m, Fin.natAdd_injective _ _⟩
  let outside : Fin m ↪ Fin (m + (M.system i).card) :=
    ⟨Fin.castAdd _, Fin.castAdd_injective _ _⟩
  let cell : Fin (m + (M.system i).card) → C(stdSimplex ℝ (Fin 4), W) :=
    Fin.addCases (fun o => T.cell (outside₀ o)) fun t => embed.comp ((M.system i).cell t)
  let positive : Fin (m + (M.system i).card) → Bool :=
    Fin.addCases (fun o => T.positive (outside₀ o)) fun t => (M.system i).positive t
  have hci : ∀ t y, cell (inner t) y = embed ((M.system i).cell t y) := fun t y => by
    simp [cell, inner]
  have hco : ∀ o, cell (outside o) = T.cell (outside₀ o) := fun o => by simp [cell, outside]
  have hpi : ∀ t, positive (inner t) = (M.system i).positive t := fun t => by
    simp [positive, inner]
  have hpo : ∀ o, positive (outside o) = T.positive (outside₀ o) := fun o => by
    simp [positive, outside]
  have hne : ∀ t o, inner t ≠ outside o := fun t o h => by
    simp only [inner, outside, Embedding.coeFn_mk, Fin.ext_iff, Fin.val_natAdd,
      Fin.val_castAdd] at h
    omega
  have hne₀ : ∀ t o, inner₀ t ≠ outside₀ o := fun t o h =>
    range_outside.subset ⟨o, rfl⟩ ⟨t, h⟩
  -- placed faces
  let place₀ := M.placeFace i₀ inner₀ outside₀
  let place := M.placeFace i inner outside
  have hplace₀ : Function.Injective place₀ := by
    rintro (k | x) (k' | x') h <;>
      simp only [place₀, placeFace, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
    · exact congrArg Sum.inl (M.outer_injective i₀ (Prod.ext (inner₀.injective h.1) h.2))
    · exact absurd h.1 (hne₀ _ _)
    · exact absurd h.1.symm (hne₀ _ _)
    · exact congrArg Sum.inr (Prod.ext (outside₀.injective h.1) h.2)
  have hplace : Function.Injective place := by
    rintro (k | x) (k' | x') h <;>
      simp only [place, placeFace, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
    · exact congrArg Sum.inl (M.outer_injective i (Prod.ext (inner.injective h.1) h.2))
    · exact absurd h.1 (hne _ _)
    · exact absurd h.1.symm (hne _ _)
    · exact congrArg Sum.inr (Prod.ext (outside.injective h.1) h.2)
  have hfull : ∀ a, (∃ x, place x = a) ∨
      ∃ b c, (M.system i).mate b = some c ∧ a = (inner b.1, b.2) := by
    rintro ⟨t, j⟩
    induction t using Fin.addCases with
    | left o => exact Or.inl ⟨Sum.inr (o, j), rfl⟩
    | right s =>
      cases h : (M.system i).mate (s, j) with
      | none =>
        obtain ⟨k, hk⟩ := (M.mate_eq_none_iff i (s, j)).1 h
        exact Or.inl ⟨Sum.inl k, by simp [place, placeFace, hk, inner]⟩
      | some b => exact Or.inr ⟨(s, j), b, h, rfl⟩
  have hfull₀ : ∀ a, (∃ x, place₀ x = a) ∨
      ∃ b c, (M.system i₀).mate b = some c ∧ a = (inner₀ b.1, b.2) := by
    rintro ⟨t, j⟩
    by_cases h : t ∈ range inner₀
    · obtain ⟨s, rfl⟩ := h
      cases h : (M.system i₀).mate (s, j) with
      | none =>
        obtain ⟨k, hk⟩ := (M.mate_eq_none_iff i₀ (s, j)).1 h
        exact Or.inl ⟨Sum.inl k, by simp [place₀, placeFace, hk]⟩
      | some b => exact Or.inr ⟨(s, j), b, h, rfl⟩
    · rw [← mem_compl_iff, ← range_outside] at h
      obtain ⟨o, rfl⟩ := h
      exact Or.inl ⟨Sum.inr (o, j), rfl⟩
  have hnot₀ : ∀ x b c, (M.system i₀).mate b = some c → place₀ x ≠ (inner₀ b.1, b.2) := by
    rintro (k | x) b c hb h <;>
      simp only [place₀, placeFace, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
    · rw [← show M.outer i₀ k = b from Prod.ext (inner₀.injective h.1) h.2,
        (M.mate_eq_none_iff i₀ _).2 ⟨k, rfl⟩] at hb
      simp at hb
    · exact hne₀ _ _ h.1.symm
  have hinner₀ : ∀ a b, (M.system i₀).mate a = some b →
      T.mate (inner₀ a.1, a.2) = some (inner₀ b.1, b.2) := fun a b h => by
    obtain ⟨q, hq, -⟩ := exists_card_zero_le_one a.2
    refine T.mate_eq_some_of_cell_eq hq (fun e => (M.system i₀).mate_ne a ?_) ?_
    · rwa [show a = b from Prod.ext (inner₀.injective (congrArg Prod.fst e))
        (congrArg Prod.snd e :)] at h ⊢
    · rw [cell_inner, cell_inner, (M.system i₀).cell_face a b h q]
  have hglue : ∀ x b, T.mate (place₀ x) = some b → ∃ y, place₀ y = b := fun x b hb => by
    rcases hfull₀ b with h | ⟨b', c, hb', rfl⟩
    · exact h
    have h₁ := T.mate_symm _ _ hb
    rw [hinner₀ b' c hb'] at h₁
    exact absurd (Option.some.inj h₁).symm
      (hnot₀ x c b' ((M.system i₀).mate_symm _ _ hb'))
  -- the gluing
  let mate : Fin (m + (M.system i).card) × Fin 4 →
      Option (Fin (m + (M.system i).card) × Fin 4) := fun a =>
    if h : ∃ x, place x = a then
      if h' : ∃ y, T.mate (place₀ h.choose) = some (place₀ y) then some (place h'.choose) else none
    else if h : ∃ b c, (M.system i).mate b = some c ∧ a = (inner b.1, b.2) then
      some (inner h.choose_spec.choose.1, h.choose_spec.choose.2) else none
  have hmp : ∀ x y, T.mate (place₀ x) = some (place₀ y) → mate (place x) = some (place y) :=
    fun x y hxy => by
    have h : ∃ x', place x' = place x := ⟨x, rfl⟩
    have hx : h.choose = x := hplace h.choose_spec
    simp only [mate, dif_pos h]
    have h' : ∃ y', T.mate (place₀ h.choose) = some (place₀ y') := ⟨y, hx.symm ▸ hxy⟩
    rw [dif_pos h']
    have := h'.choose_spec.symm.trans (hx.symm ▸ hxy)
    rw [hplace₀ (Option.some.inj this)]
  have hmn : ∀ x, T.mate (place₀ x) = none → mate (place x) = none := fun x hx => by
    have h : ∃ x', place x' = place x := ⟨x, rfl⟩
    simp only [mate, dif_pos h]
    refine dif_neg fun ⟨y, hy⟩ => ?_
    rw [hplace h.choose_spec, hx] at hy
    exact Option.some_ne_none _ hy.symm
  have hnot : ∀ x b c, (M.system i).mate b = some c → place x ≠ (inner b.1, b.2) := by
    rintro (k | x) b c hb h <;>
      simp only [place, placeFace, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
    · rw [← show M.outer i k = b from Prod.ext (inner.injective h.1) h.2,
        (M.mate_eq_none_iff i _).2 ⟨k, rfl⟩] at hb
      simp at hb
    · exact hne _ _ h.1.symm
  have hmi : ∀ b c, (M.system i).mate b = some c →
      mate (inner b.1, b.2) = some (inner c.1, c.2) := fun b c hb => by
    have h : ∃ b' c', (M.system i).mate b' = some c' ∧ (inner b.1, b.2) = (inner b'.1, b'.2) :=
      ⟨b, c, hb, rfl⟩
    simp only [mate]
    rw [dif_neg fun ⟨x, hx⟩ => hnot x b c hb hx, dif_pos h]
    obtain ⟨hb', he⟩ := h.choose_spec.choose_spec
    have e : h.choose = b := Prod.ext (inner.injective (congrArg Prod.fst he)).symm
      (congrArg Prod.snd he :).symm
    have hcc : h.choose_spec.choose = c :=
      Option.some.inj (hb'.symm.trans ((congrArg (M.system i).mate e).trans hb))
    rw [hcc]
  have hcases : ∀ a b, mate a = some b →
      (∃ x y, T.mate (place₀ x) = some (place₀ y) ∧ a = place x ∧ b = place y) ∨
      ∃ a' b', (M.system i).mate a' = some b' ∧ a = (inner a'.1, a'.2) ∧
        b = (inner b'.1, b'.2) := by
    intro a b hab
    rcases hfull a with ⟨x, rfl⟩ | ⟨a', b', h, rfl⟩
    · cases hx : T.mate (place₀ x) with
      | none => rw [hmn x hx] at hab; simp at hab
      | some c =>
        obtain ⟨y, rfl⟩ := hglue x c hx
        rw [hmp x y hx] at hab
        exact Or.inl ⟨x, y, hx, rfl, (Option.some.inj hab).symm⟩
    · rw [hmi a' b' h] at hab
      exact Or.inr ⟨a', b', h, rfl, (Option.some.inj hab).symm⟩
  have hout : ∀ x, (positive (place x).1 == DualModel.isUpper (place x).2) =
      (T.positive (place₀ x).1 == DualModel.isUpper (place₀ x).2) := by
    rintro (k | x)
    · simp only [place, place₀, placeFace, Sum.elim_inl, hpi, positive_inner]
      exact M.outgoing_outer i i₀ k
    · simp only [place, place₀, placeFace, Sum.elim_inr, hpo]
  have hface : ∀ x q, cell (place x).1 (stdSimplex.map (place x).2.succAbove q) =
      T.cell (place₀ x).1 (stdSimplex.map (place₀ x).2.succAbove q) := by
    rintro (k | x) q
    · simp only [place, place₀, placeFace, Sum.elim_inl, hci, cell_inner]
      exact congrArg embed (M.cell_outer i i₀ k q)
    · simp only [place, place₀, placeFace, Sum.elim_inr, hco]
  have hfree : ∀ s y, (Finset.univ.filter fun l => y l = 0).card ≤ 1 →
      ((M.system i).cell s y : ℝ × ℝ × ℝ) ∉ interior M.space → ∃ k q,
        M.outer i k = (s, (M.outer i k).2) ∧
          y = stdSimplex.map (M.outer i k).2.succAbove q := by
    intro s y hy hs
    have hs' : (M.system i).cell s y ∈ Subtype.val ⁻¹' frontier M.space := by
      exact M.isCompact_space.isClosed.frontier_eq.symm.subset ⟨Subtype.prop _, hs⟩
    obtain ⟨j, hj, hn⟩ := ((M.system i).mem_boundary s y hy).1 hs'
    obtain ⟨k, hk⟩ := (M.mate_eq_none_iff i _).1 hn
    obtain ⟨q, hq⟩ := TetraSystem.exists_eq_map_succAbove hj
    exact ⟨k, q, by rw [hk], by rw [hk]; exact hq.symm⟩
  -- a point of a free face of the model has no other preimage
  have huniq : ∀ k q s' y', (Finset.univ.filter fun l =>
      stdSimplex.map (M.outer i k).2.succAbove q l = 0).card ≤ 1 →
      (M.system i).cell (M.outer i k).1 (stdSimplex.map (M.outer i k).2.succAbove q) =
        (M.system i).cell s' y' →
      (M.outer i k).1 = s' ∧ stdSimplex.map (M.outer i k).2.succAbove q = y' := by
    intro k q s' y' hq e
    rcases (M.system i).cell_injective _ _ _ _ hq e with h | ⟨j, j', hm, hj, -, -⟩
    · exact h
    rw [eq_of_open_face_eq_zero hq hj, Prod.mk.eta, (M.mate_eq_none_iff i _).2 ⟨k, rfl⟩] at hm
    simp at hm
  let T' : TetraSystem W B :=
    { card := m + (M.system i).card
      cell := cell
      positive := positive
      mate := mate
      mate_symm := fun a b hab => by
        rcases hcases a b hab with ⟨x, y, hxy, rfl, rfl⟩ | ⟨a', b', h, rfl, rfl⟩
        · exact hmp y x (T.mate_symm _ _ hxy)
        · exact hmi b' a' ((M.system i).mate_symm _ _ h)
      mate_ne := fun a hab => by
        rcases hcases a a hab with ⟨x, y, hxy, rfl, h⟩ | ⟨a', b', h, rfl, h'⟩
        · obtain rfl := hplace h
          exact T.mate_ne _ hxy
        · rw [← show a' = b' from Prod.ext (inner.injective (congrArg Prod.fst h'))
            (congrArg Prod.snd h' :)] at h
          exact (M.system i).mate_ne _ h
      cell_face := fun a b hab q => by
        rcases hcases a b hab with ⟨x, y, hxy, rfl, rfl⟩ | ⟨a', b', h, rfl, rfl⟩
        · rw [hface, hface]
          exact T.cell_face _ _ hxy q
        · rw [hci, hci, (M.system i).cell_face _ _ h q]
      direction := fun a b hab => by
        rcases hcases a b hab with ⟨x, y, hxy, rfl, rfl⟩ | ⟨a', b', h, rfl, rfl⟩
        · rw [hout, hout]
          exact T.direction _ _ hxy
        · simp only [hpi]
          exact (M.system i).direction _ _ h
      cell_surjective := fun x => by
        obtain ⟨t, y, rfl⟩ := T.cell_surjective x
        by_cases h : t ∈ range inner₀
        · obtain ⟨s, rfl⟩ := h
          obtain ⟨s', y', h'⟩ := (M.system i).cell_surjective ((M.system i₀).cell s y)
          exact ⟨inner s', y', by rw [hci, h', cell_inner]⟩
        · rw [← mem_compl_iff, ← range_outside] at h
          obtain ⟨o, rfl⟩ := h
          exact ⟨outside o, y, by rw [hco]⟩
      mem_boundary := fun t y hy => by
        induction t using Fin.addCases with
        | left o =>
          change cell (outside o) y ∈ B ↔ _
          rw [hco, T.mem_boundary _ _ hy]
          refine exists_congr fun j => and_congr_right fun _ => ?_
          refine ⟨fun h => hmn (Sum.inr (o, j)) h, fun h => ?_⟩
          cases hx : T.mate (outside₀ o, j) with
          | none => rfl
          | some c =>
            obtain ⟨z, rfl⟩ := hglue (Sum.inr (o, j)) c hx
            exact absurd ((hmp (Sum.inr (o, j)) z hx).symm.trans h) (by simp)
        | right s =>
          change cell (inner s) y ∈ B ↔ _
          by_cases hs : ((M.system i).cell s y : ℝ × ℝ × ℝ) ∈ interior M.space
          · refine iff_of_false (hci s y ▸ hB _ hs) ?_
            rintro ⟨j, hj, hn⟩
            cases hm : (M.system i).mate (s, j) with
            | none =>
              have := ((M.system i).mem_boundary s y hy).2 ⟨j, hj, hm⟩
              exact this.2 hs
            | some c => exact absurd ((hmi (s, j) c hm).symm.trans hn) (by simp)
          · obtain ⟨k, q, hk, rfl⟩ := hfree s y hy hs
            obtain ⟨hks, -⟩ := Prod.ext_iff.1 hk
            obtain rfl : (M.outer i k).1 = s := hks
            show cell (place (Sum.inl k)).1 (stdSimplex.map (place (Sum.inl k)).2.succAbove q) ∈ B ↔
              _
            rw [hface, T.mem_boundary _ _ (card_zero_le_one_face hy)]
            constructor
            · rintro ⟨j, hj, hn⟩
              rw [eq_of_open_face_eq_zero (card_zero_le_one_face hy) hj, Prod.mk.eta] at hn
              exact ⟨_, stdSimplex.map_succAbove_apply_self _ _, hmn (Sum.inl k) hn⟩
            · rintro ⟨j, hj, hn⟩
              rw [eq_of_open_face_eq_zero hy hj] at hn
              refine ⟨_, stdSimplex.map_succAbove_apply_self _ _, ?_⟩
              rw [Prod.mk.eta]
              cases hx : T.mate (place₀ (Sum.inl k)) with
              | none => rfl
              | some c =>
                obtain ⟨z, rfl⟩ := hglue (Sum.inl k) c hx
                exact absurd ((hmp (Sum.inl k) z hx).symm.trans hn) (by simp)
      cell_injective := fun t t' y y' hy he => by
        induction t using Fin.addCases with
        | left o =>
          change cell (outside o) y = _ at he
          rw [hco] at he
          induction t' using Fin.addCases with
          | left o' =>
            change _ = cell (outside o') y' at he
            rw [hco] at he
            rcases T.cell_injective _ _ _ _ hy he with ⟨h, rfl⟩ | ⟨j, j', hm, hj, hj', hc⟩
            · exact Or.inl ⟨congrArg outside (outside₀.injective h), rfl⟩
            · exact Or.inr ⟨j, j', hmp (Sum.inr (o, j)) (Sum.inr (o', j')) hm, hj, hj', hc⟩
          | right s' =>
            change _ = cell (inner s') y' at he
            rw [hci] at he
            obtain ⟨s'', y'', h''⟩ := (M.system i₀).cell_surjective ((M.system i).cell s' y')
            rw [← h'', ← cell_inner] at he
            rcases T.cell_injective _ _ _ _ hy he with ⟨h, -⟩ | ⟨j, j', hm, hj, hj', hc⟩
            · exact absurd h.symm (hne₀ _ _)
            obtain ⟨z, hz⟩ := hglue (Sum.inr (o, j)) _ hm
            rcases z with k | z
            swap
            · exact absurd (congrArg Prod.fst hz).symm (hne₀ _ _)
            simp only [place₀, placeFace, Sum.elim_inl, Prod.mk.injEq,
              inner₀.injective.eq_iff] at hz
            obtain ⟨q, rfl⟩ := TetraSystem.exists_eq_map_succAbove hj
            obtain rfl : y'' = stdSimplex.map j'.succAbove q := Subtype.ext <| funext fun l => by
              rcases Fin.eq_self_or_eq_succAbove j' l with rfl | ⟨l, rfl⟩
              · exact hj'.trans (stdSimplex.map_succAbove_apply_self _ _).symm
              · exact (hc l).symm.trans ((stdSimplex.map_succAbove_apply _ q l).trans
                  (stdSimplex.map_succAbove_apply _ q l).symm)
            have hq := card_zero_le_one_face (j' := (M.outer i k).2) hy
            rw [← hz.1, ← hz.2, ← M.cell_outer i i₀ k q] at h''
            obtain ⟨rfl, rfl⟩ := huniq k q s' y' hq h''
            refine Or.inr ⟨j, (M.outer i k).2, hmp (Sum.inr (o, j)) (Sum.inl k) ?_,
              stdSimplex.map_succAbove_apply_self _ _, stdSimplex.map_succAbove_apply_self _ _,
              fun l => (stdSimplex.map_succAbove_apply _ q l).trans
                (stdSimplex.map_succAbove_apply _ q l).symm⟩
            simpa only [place₀, placeFace, Sum.elim_inl, Sum.elim_inr, hz.1, hz.2] using hm
        | right s =>
          change cell (inner s) y = _ at he
          rw [hci] at he
          by_cases hs : ((M.system i).cell s y : ℝ × ℝ × ℝ) ∈ interior M.space
          · induction t' using Fin.addCases with
            | left o' =>
              change _ = cell (outside o') y' at he
              rw [hco] at he
              exact absurd he.symm (hoff _ hs o' y')
            | right s' =>
              change _ = cell (inner s') y' at he
              rw [hci] at he
              rcases (M.system i).cell_injective _ _ _ _ hy (hint _ _ hs he) with
                ⟨rfl, h⟩ | ⟨j, j', hm, hj, hj', hc⟩
              · exact Or.inl ⟨rfl, h⟩
              · exact Or.inr ⟨j, j', hmi _ _ hm, hj, hj', hc⟩
          · obtain ⟨k, q, hk, rfl⟩ := hfree s y hy hs
            obtain rfl : (M.outer i k).1 = s := (Prod.ext_iff.1 hk).1
            have hq₀ := card_zero_le_one_face (j' := (M.outer i₀ k).2) hy
            rw [M.cell_outer i i₀ k q, ← cell_inner] at he
            induction t' using Fin.addCases with
            | left o' =>
              change _ = cell (outside o') y' at he
              rw [hco] at he
              rcases T.cell_injective _ _ _ _ hq₀ he with ⟨h, -⟩ | ⟨j, j', hm, hj, hj', hc⟩
              · exact absurd h (hne₀ _ _)
              obtain rfl := eq_of_open_face_eq_zero hq₀ hj
              refine Or.inr ⟨(M.outer i k).2, j', hmp (Sum.inl k) (Sum.inr (o', j')) hm,
                stdSimplex.map_succAbove_apply_self _ _, hj', fun l => ?_⟩
              exact ((stdSimplex.map_succAbove_apply _ q l).trans
                (stdSimplex.map_succAbove_apply _ q l).symm).trans (hc l)
            | right s' =>
              change _ = cell (inner s') y' at he
              rw [hci] at he
              obtain ⟨s'', y'', h''⟩ := (M.system i₀).cell_surjective ((M.system i).cell s' y')
              rw [← h'', ← cell_inner] at he
              rcases T.cell_injective _ _ _ _ hq₀ he with ⟨h, rfl⟩ | ⟨j, j', hm, hj, hj', hc⟩
              · obtain rfl := inner₀.injective h
                rw [← M.cell_outer i i₀ k q] at h''
                obtain ⟨rfl, rfl⟩ := huniq k q s' y' hy h''
                exact Or.inl ⟨rfl, rfl⟩
              obtain rfl := eq_of_open_face_eq_zero hq₀ hj
              obtain ⟨z, hz⟩ := hglue (Sum.inl k) _ hm
              rcases z with k' | z
              swap
              · exact absurd (congrArg Prod.fst hz).symm (hne₀ _ _)
              simp only [place₀, placeFace, Sum.elim_inl, Prod.mk.injEq,
                inner₀.injective.eq_iff] at hz
              obtain rfl : y'' = stdSimplex.map j'.succAbove q := Subtype.ext <| funext fun l => by
                rcases Fin.eq_self_or_eq_succAbove j' l with rfl | ⟨l, rfl⟩
                · exact hj'.trans (stdSimplex.map_succAbove_apply_self _ _).symm
                · exact (hc l).symm.trans ((stdSimplex.map_succAbove_apply _ q l).trans
                    (stdSimplex.map_succAbove_apply _ q l).symm)
              rw [← hz.1, ← hz.2, ← M.cell_outer i i₀ k' q] at h''
              obtain ⟨rfl, rfl⟩ := huniq k' q s' y' (card_zero_le_one_face hy) h''
              refine Or.inr ⟨(M.outer i k).2, (M.outer i k').2, hmp (Sum.inl k) (Sum.inl k') ?_,
                stdSimplex.map_succAbove_apply_self _ _, stdSimplex.map_succAbove_apply_self _ _,
                fun l => (stdSimplex.map_succAbove_apply _ q l).trans
                (stdSimplex.map_succAbove_apply _ q l).symm⟩
              simpa only [place₀, placeFace, Sum.elim_inl, hz.1, hz.2] using hm }
  refine ⟨T', inner, outside, ?_, hci, hpi, hco, hpo⟩
  ext t
  induction t using Fin.addCases with
  | left o => exact iff_of_true ⟨o, rfl⟩ fun ⟨s, hs⟩ => hne s o hs
  | right s => exact iff_of_false (fun ⟨o, ho⟩ => hne s o ho.symm) fun h => h ⟨s, rfl⟩

end DefectTQFT.ModelBall

end
