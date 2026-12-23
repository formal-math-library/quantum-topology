/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.PatternExchange

/-!
# The exchange of a pattern beside free faces

When the open part of the side of a pattern is off the set of free faces, the free outer faces of
the pattern stay free on the other side, and the other faces are glued as they were.  So the
pattern can be exchanged in a system with free faces.

## Main results

* `FieldTheoryResults.RimSystem.exists_rematch_option`: the gluing after the exchange.
* `FieldTheoryResults.RimSystem.exists_patternExchange_of_notMem`: the exchange.
-/

open Function Set Topology

noncomputable section

namespace FieldTheoryResults.RimSystem

open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT
open ModelBall (point)

variable {W : Type} [TopologicalSpace W] {B : Set W} {T : TetraSystem W B} {P : Finset (Fin 5)}
  {old : Fin 5 → Fin T.card}

/-- **The gluing after an exchange, a face that stays free being paired with itself.** -/
theorem exists_rematch_option (hpat : T.IsPattern P old) :
    ∃ mu : ExchangeIndex P old × Fin 4 → ExchangeIndex P old × Fin 4,
      (∀ a, mu (mu a) = a) ∧
      (∀ a, IsOuterFace a → IsOuterFace (mu a) ∧ (mu a = a → T.mate (patternFace a) = none) ∧
        (mu a ≠ a → T.mate (patternFace a) = some (patternFace (mu a)))) ∧
      ∀ q s : {q // q ∉ P}, s.1 ≠ q.1 →
        mu (Sum.inr q, place q.1 s.1) = (Sum.inr s, place s.1 q.1) := by
  classical
  have hrange : ∀ a : ExchangeIndex P old × Fin 4, IsOuterFace a → ∀ x,
      T.mate (patternFace a) = some x → ∃ b : ExchangeIndex P old × Fin 4,
        IsOuterFace b ∧ patternFace b = x := by
    rintro a ha ⟨t, j⟩ hm
    by_cases ht : t ∈ old '' ↑P
    · obtain ⟨p, hp, rfl⟩ := ht
      obtain ⟨s, hsp, rfl⟩ : ∃ s, s ≠ p ∧ place p s = j :=
        ⟨_, Fin.succAbove_ne p j, place_succAbove p j⟩
      by_cases hs : s ∈ P
      · exfalso
        have h' := T.mate_symm _ _ hm
        rw [hpat.mate_old p hp s hs hsp.symm] at h'
        have e := (Option.some_injective _ h').symm
        rcases ha.eq_inl_or_inr with ⟨t, i, rfl⟩ | ⟨q, p', hp', hpq, rfl⟩
        · exact t.2 ⟨s, hs, (Prod.ext_iff.1 e).1.symm⟩
        · rw [patternFace_inr _ hp'] at e
          obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
          obtain rfl := hpat.injOn hp' hs e₁
          have : q.1 = p := by
            rw [← succAbove_place hpq.symm, ← succAbove_place hsp.symm]
            exact congrArg p'.succAbove e₂
          exact q.2 (this ▸ hp)
      · exact ⟨(Sum.inr ⟨s, hs⟩, place s p), isOuterFace_inr ⟨s, hs⟩ hp,
          patternFace_inr ⟨s, hs⟩ hp⟩
    · exact ⟨(Sum.inl ⟨t, ht⟩, j), isOuterFace_inl _ _, rfl⟩
  choose! next hnext using hrange
  let swap : ExchangeIndex P old × Fin 4 → ExchangeIndex P old × Fin 4 := fun a =>
    Sum.elim (fun _ => a) (fun q => if h : q.1.succAbove a.2 ∉ P then
      (Sum.inr ⟨_, h⟩, place (q.1.succAbove a.2) q.1) else a) a.1
  let mu : ExchangeIndex P old × Fin 4 → ExchangeIndex P old × Fin 4 := fun a =>
    if IsOuterFace a then (T.mate (patternFace a)).elim a (next a) else swap a
  have hmu : ∀ a : ExchangeIndex P old × Fin 4, IsOuterFace a →
      IsOuterFace (mu a) ∧ (mu a = a → T.mate (patternFace a) = none) ∧
        (mu a ≠ a → T.mate (patternFace a) = some (patternFace (mu a))) := fun a ha => by
    simp only [mu, if_pos ha]
    cases hm : T.mate (patternFace a) with
    | none => exact ⟨ha, fun _ => rfl, fun h => absurd rfl h⟩
    | some x =>
      obtain ⟨h₁, h₂⟩ := hnext a ha x hm
      refine ⟨h₁, fun h => ?_, fun _ => congrArg some h₂.symm⟩
      exact absurd (hm.trans (congrArg some (h₂.symm.trans (congrArg patternFace h))))
        (T.mate_ne _)
  have hmu_in : ∀ q s : {q // q ∉ P}, s.1 ≠ q.1 →
      mu (Sum.inr q, place q.1 s.1) = (Sum.inr s, place s.1 q.1) := by
    intro q s hsq
    have he : q.1.succAbove (place q.1 s.1) = s.1 := succAbove_place hsq
    have hno : ¬IsOuterFace (old := old) (Sum.inr q, place q.1 s.1) := fun h => s.2 (he ▸ h q rfl)
    have hn : q.1.succAbove (place q.1 s.1) ∉ P := he.symm ▸ s.2
    simp only [mu, if_neg hno, swap, Sum.elim_inr, dif_pos hn]
    exact Prod.ext (congrArg Sum.inr (Subtype.ext he)) (congrArg (fun x => place x q.1) he)
  refine ⟨mu, fun a => ?_, hmu, hmu_in⟩
  rcases isOuterFace_or a with ha | ⟨q, s, hs, rfl⟩
  · obtain ⟨hb, -, hm⟩ := hmu a ha
    by_cases hfix : mu a = a
    · rw [hfix, hfix]
    obtain ⟨hc, hnone, hsome⟩ := hmu _ hb
    have hm' := T.mate_symm _ _ (hm hfix)
    have hne : mu (mu a) ≠ mu a := fun h => Option.some_ne_none _ (hm'.symm.trans (hnone h))
    exact hpat.patternFace_injOn hc ha (Option.some_injective _ ((hsome hne).symm.trans hm'))
  · rw [hmu_in q s hs, hmu_in s q hs.symm]

/-- **The exchange of a pattern beside free faces**, when the open part of its side is off `B`. -/
theorem exists_patternExchange_of_notMem (hpat : T.IsPattern P old)
    (hoff : ∀ p ∈ P, ∀ y, (∀ q ∉ P, 0 < point p y q) → T.cell (old p) y ∉ B)
    (hglue : T.IsGlued) (hP : P.Nonempty) (hP' : Pᶜ.Nonempty) :
    ∃ (Z : Type) (c : Fin 5 → stdSimplex ℝ (Fin 4) → Z) (F : Z → W) (inner : Set Z)
      (T' : TetraSystem W B) (new : Fin 5 → Fin T'.card) (outside : Fin T.card → Fin T'.card),
      IsPatternExchange c F inner T T' P old new outside := by
  classical
  obtain ⟨flat, hflatP, hflatId, hflatInj, hflatSurj, hflatPos⟩ := ModelBall.exists_flatten hP hP'
  obtain ⟨σ, hσ⟩ := hpat.exists_sign hP
  obtain ⟨q₀, hq₀'⟩ := id hP'
  have hq₀ : q₀ ∉ P := Finset.mem_compl.1 hq₀'
  let U : Type := {x : stdSimplex ℝ (Fin 5) // ∃ p ∈ P, x p = 0}
  let hz : C(stdSimplex ℝ (Fin 5), U) :=
    ⟨fun x => ⟨flat x, hflatP x⟩, flat.continuous.subtype_mk _⟩
  have hkeep : ∀ p ∈ P, ∀ y, flat (point p y) = point p y := fun p hp y =>
    hflatId _ ⟨p, hp, ModelBall.point_apply_self p y⟩
  have hside : ∀ q ∉ P, ∀ y, ∃ q' ∉ P, point q y q' = 0 := fun q hq y =>
    ⟨q, hq, ModelBall.point_apply_self q y⟩
  have hread : ∀ z : U, ∃ p ∈ P, ∃ u, point p u = z.1 := fun z => ModelBall.exists_point_eq z.2
  obtain ⟨G, hG', hown'⟩ := hpat.exists_sideMap hglue
  have hG : ∀ p ∈ P, ∀ y, G (hz (point p y)) = T.cell (old p) y := fun p hp y =>
    hG' p hp y _ (hkeep p hp y)
  let inner : Set U := {x | ∀ q ∉ P, 0 < x.1 q}
  have hown : ∀ x ∈ inner, ∀ t y, T.cell t y = G x →
      ∃ p ∈ P, t = old p ∧ point p y = x.1 := hown'
  -- the tetrahedra of the new system, named by those that stay and the other facets
  let I := ExchangeIndex P old
  let cellI : I → C(stdSimplex ℝ (Fin 4), W) := Sum.elim (fun t => T.cell t.1)
    fun q => G.comp (hz.comp ⟨point q.1, ModelBall.continuous_point q.1⟩)
  let posI : I → Bool := Sum.elim (fun t => T.positive t.1)
    fun q => xor (!σ) (decide (Even ((q.1 : Fin 5) : ℕ)))
  obtain ⟨mu, hmu_mu, hmu, hmu_in⟩ := exists_rematch_option hpat
  have hface : ∀ a : I × Fin 4, IsOuterFace a → ∀ w, cellI a.1 (stdSimplex.map a.2.succAbove w) =
      T.cell (patternFace a).1 (stdSimplex.map (patternFace a).2.succAbove w) := by
    intro a ha w
    rcases ha.eq_inl_or_inr with ⟨t, j, rfl⟩ | ⟨q, p, hp, hpq, rfl⟩
    · rfl
    · rw [patternFace_inr q hp]
      show G (hz (point q.1 _)) = _
      rw [ModelBall.point_face_comm hpq w, hG p hp]
  have hdir : ∀ a : I × Fin 4, mu a ≠ a → (posI (mu a).1 == DualModel.isUpper (mu a).2) =
      !(posI a.1 == DualModel.isUpper a.2) := by
    intro a hne
    have keyOut : ∀ (σ : Bool) (p q : Fin 5), p ≠ q →
        (xor (!σ) (decide (Even (q : ℕ))) == DualModel.isUpper (place q p)) =
          (xor σ (decide (Even (p : ℕ))) == DualModel.isUpper (place p q)) := by decide
    have keyIn : ∀ (τ : Bool) (s q : Fin 5), s ≠ q →
        (xor τ (decide (Even (s : ℕ))) == DualModel.isUpper (place s q)) =
          !(xor τ (decide (Even (q : ℕ))) == DualModel.isUpper (place q s)) := by decide
    have outgoing : ∀ a : I × Fin 4, IsOuterFace a → (posI a.1 == DualModel.isUpper a.2) =
        (T.positive (patternFace a).1 == DualModel.isUpper (patternFace a).2) := by
      intro a ha
      rcases ha.eq_inl_or_inr with ⟨t, j, rfl⟩ | ⟨q, p, hp, hpq, rfl⟩
      · rfl
      · rw [patternFace_inr q hp, hσ p hp]
        exact keyOut σ p q.1 hpq
    rcases isOuterFace_or a with ha | ⟨q, s, hs, rfl⟩
    · rw [outgoing a ha, outgoing _ (hmu a ha).1, T.direction _ _ ((hmu a ha).2.2 hne),
        Bool.not_not]
    · rw [hmu_in q s hs]
      exact keyIn (!σ) s.1 q.1 hs
  -- points that stand for a point
  let R : I × stdSimplex ℝ (Fin 4) → Fin T.card × stdSimplex ℝ (Fin 4) → Prop := fun a x =>
    (∃ t, a.1 = Sum.inl t ∧ x = (t.1, a.2)) ∨ ∃ (q : {q // q ∉ P}) (p : Fin 5),
      p ∈ P ∧ a.1 = Sum.inr q ∧ x.1 = old p ∧ point p x.2 = flat (point q.1 a.2)
  have hR : ∀ a, ∃ x, R a x ∧ T.cell x.1 x.2 = cellI a.1 a.2 := by
    rintro ⟨t | q, y⟩
    · exact ⟨_, Or.inl ⟨t, rfl, rfl⟩, rfl⟩
    · obtain ⟨p, hp, u, hu⟩ := hread (hz (point q.1 y))
      exact ⟨(old p, u), Or.inr ⟨q, p, hp, rfl, rfl, hu⟩,
        (hG p hp u).symm.trans (congrArg G (Subtype.ext ((hkeep p hp u).trans hu)))⟩
  have hback : ∀ (a : I × stdSimplex ℝ (Fin 4)) x (b : I × Fin 4) w,
      R a x → IsOuterFace b → (∀ l, w l ≠ 0) → x.1 = (patternFace b).1 →
      x.2 = stdSimplex.map (patternFace b).2.succAbove w →
      a = (b.1, stdSimplex.map b.2.succAbove w) := by
    rintro ⟨c, y⟩ ⟨x, u⟩ b w hx hb hw ex eu
    rcases hb.eq_inl_or_inr with ⟨t, j, rfl⟩ | ⟨q, p, hp, hpq, rfl⟩
    · rcases hx with ⟨t', ec, e⟩ | ⟨q', p', hp', -, e, -⟩
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
        exact Prod.ext (ec.trans (congrArg Sum.inl (Subtype.ext (e₁.symm.trans ex))))
          (e₂.symm.trans eu)
      · exact absurd ⟨p', hp', e.symm.trans ex⟩ t.2
    · rw [patternFace_inr q hp] at ex eu
      rcases hx with ⟨t', -, e⟩ | ⟨q', p', hp', ec, e, hpu⟩
      · exact absurd ⟨p, hp, ex.symm.trans (Prod.ext_iff.1 e).1⟩ t'.2
      · dsimp only at ec e hpu ex eu ⊢
        obtain rfl := hpat.injOn hp' hp (e.symm.trans ex)
        rw [eu, ← ModelBall.point_face_comm hpq w] at hpu
        have h0 : ∃ p ∈ P, point q.1 (stdSimplex.map (place q.1 p').succAbove w) p = 0 :=
          ⟨p', hp', by
            rw [ModelBall.point_face_comm hpq w]
            exact ModelBall.point_apply_self _ _⟩
        rw [← hflatId _ h0] at hpu
        have hpt := (hflatInj _ _ (hside _ q.2 _) (hside _ q'.2 _) hpu).symm
        have hqq : q'.1 = q.1 := by
          by_contra hne
          obtain ⟨v, -, hv⟩ := ModelBall.exists_face_of_point_eq (Ne.symm hne) hpt
          have hzero : stdSimplex.map (place q.1 p').succAbove w (place q.1 q'.1) = 0 := by
            rw [hv]
            exact stdSimplex.map_succAbove_apply_self _ _
          have hpl : place q.1 q'.1 = place q.1 p' := by
            by_contra hne'
            obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hne'
            rw [← hl] at hzero
            exact hw l ((stdSimplex.map_succAbove_apply _ _ l).symm.trans hzero)
          refine q'.2 (?_ : q'.1 ∈ P)
          rwa [← succAbove_place hne, hpl, succAbove_place hpq]
        rw [hqq] at hpt
        exact Prod.ext (ec.trans (congrArg Sum.inr (Subtype.ext hqq)))
          (ModelBall.point_injective _ hpt)
  have hinj : ∀ (t t' : I) (y y' : stdSimplex ℝ (Fin 4)),
      (Finset.univ.filter fun i => y i = 0).card ≤ 1 → cellI t y = cellI t' y' →
        (t = t' ∧ y = y') ∨
          ∃ j j', mu (t, j) = (t', j') ∧ mu (t, j) ≠ (t, j) ∧ y j = 0 ∧ y' j' = 0 ∧
            ∀ i, y (j.succAbove i) = y' (j'.succAbove i) := by
    intro t t' y y' hy e
    obtain ⟨x', hx', hx'cell⟩ := hR (t', y')
    by_cases hface_zero : ∃ j, y j = 0 ∧ IsOuterFace (t, j)
    · obtain ⟨j, hj, hout⟩ := hface_zero
      obtain ⟨w, hw⟩ := stdSimplex.exists_map_succAbove_eq j y hj
      subst hw
      have hw : ∀ l, w l ≠ 0 := fun l hl => Fin.succAbove_ne j l (Finset.card_le_one.1 hy _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (stdSimplex.map_succAbove_apply _ _ l).trans hl⟩) _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩))
      have hcard : (Finset.univ.filter fun i =>
          stdSimplex.map (patternFace (t, j)).2.succAbove w i = 0).card ≤ 1 :=
        card_zero_le_one_face hy
      rcases T.cell_injective (patternFace (t, j)).1 x'.1 _ x'.2 hcard
          ((hface (t, j) hout w).symm.trans (e.trans hx'cell.symm)) with
        ⟨e₁, e₂⟩ | ⟨j₁, j₂, hm, hj₁, hj₂, hc⟩
      · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hback _ _ _ w hx' hout hw e₁.symm e₂.symm)
        exact Or.inl ⟨h₁.symm, h₂.symm⟩
      · obtain rfl := eq_of_open_face_eq_zero hcard hj₁
        obtain ⟨hout', hnone, hsome⟩ := hmu (t, j) hout
        have hne : mu (t, j) ≠ (t, j) := fun h => Option.some_ne_none _ (hm.symm.trans (hnone h))
        obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (Option.some_injective _ (hm.symm.trans (hsome hne)))
        obtain ⟨w', hw'⟩ := stdSimplex.exists_map_succAbove_eq j₂ x'.2 hj₂
        obtain rfl : w = w' := stdSimplex.ext (funext fun l => by
          have := hc l
          rw [← hw'] at this
          exact (stdSimplex.map_succAbove_apply _ _ l).symm.trans
            (this.trans (stdSimplex.map_succAbove_apply _ _ l)))
        dsimp only at e₁ e₂
        rw [e₂] at hw'
        obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hback _ _ _ w hx' hout' hw e₁ hw'.symm)
        dsimp only at h₁ h₂
        refine Or.inr ⟨j, (mu (t, j)).2, Prod.ext h₁.symm rfl, hne,
          stdSimplex.map_succAbove_apply_self _ _, ?_, fun l => ?_⟩
        · rw [h₂]
          exact stdSimplex.map_succAbove_apply_self _ _
        · rw [h₂]
          exact (stdSimplex.map_succAbove_apply _ _ l).trans
            (stdSimplex.map_succAbove_apply _ _ l).symm
    push Not at hface_zero
    rcases t with t | q
    · rcases T.cell_injective t.1 x'.1 y x'.2 hy (e.trans hx'cell.symm) with
        ⟨e₁, e₂⟩ | ⟨j, -, -, hj, -⟩
      · rcases hx' with ⟨t'', ht, hx⟩ | ⟨q, p, hp, -, hp', -⟩
        · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hx
          exact Or.inl ⟨(congrArg Sum.inl (Subtype.ext (e₁.trans h₁))).trans ht.symm,
            e₂.trans h₂⟩
        · exact absurd ⟨p, hp, (e₁.trans hp').symm⟩ t.2
      · exact absurd (isOuterFace_inl t j) (hface_zero j hj)
    · have hpos : ∀ p ∈ P, 0 < point q.1 y p := fun p hp => by
        refine lt_of_le_of_ne ((point q.1 y).2.1 p) fun h0 => ?_
        have hpq : p ≠ q.1 := fun e => q.2 (e ▸ hp)
        refine hface_zero (place q.1 p) ?_ (isOuterFace_inr q hp)
        rw [← ModelBall.point_apply q.1 y, succAbove_place hpq]
        exact h0.symm
      obtain ⟨p, hp, hxp, hpu⟩ := hown (hz (point q.1 y)) (hflatPos _ hpos) x'.1 x'.2
        (hx'cell.trans e.symm)
      rcases hx' with ⟨t'', -, hx⟩ | ⟨q', p', hp', ht', hxp', hpu'⟩
      · exact absurd ⟨p, hp, hxp.symm.trans (Prod.ext_iff.1 hx).1⟩ t''.2
      dsimp only at ht' hpu'
      obtain rfl := hpat.injOn hp' hp (hxp'.symm.trans hxp)
      have hpt := (hflatInj _ _ (hside _ q'.2 _) (hside _ q.2 _) (hpu'.symm.trans hpu)).symm
      by_cases hqq : q'.1 = q.1
      · rw [hqq] at hpt
        exact Or.inl ⟨((congrArg Sum.inr (Subtype.ext hqq.symm)).trans ht'.symm),
          ModelBall.point_injective _ hpt⟩
      · obtain ⟨w, rfl, hw⟩ := ModelBall.exists_face_of_point_eq hqq hpt
        refine Or.inr ⟨place q.1 q'.1, place q'.1 q.1, ?_, ?_,
          stdSimplex.map_succAbove_apply_self _ _, ?_, fun l => ?_⟩
        · rw [hmu_in q q' hqq, ht']
        · rw [hmu_in q q' hqq]
          exact fun h => hqq (congrArg Subtype.val (Sum.inr_injective (Prod.ext_iff.1 h).1))
        · rw [hw]
          exact stdSimplex.map_succAbove_apply_self _ _
        · rw [hw]
          exact (stdSimplex.map_succAbove_apply _ _ l).trans
            (stdSimplex.map_succAbove_apply _ _ l).symm
  -- the system
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let mate : Fin (Fintype.card I) × Fin 4 → Fin (Fintype.card I) × Fin 4 := fun a =>
    (e (mu (e.symm a.1, a.2)).1, (mu (e.symm a.1, a.2)).2)
  have hmate : ∀ a, (e.symm (mate a).1, (mate a).2) = mu (e.symm a.1, a.2) := fun a =>
    Prod.ext (e.symm_apply_apply _) rfl
  have hmem : ∀ t (y : stdSimplex ℝ (Fin 4)), (Finset.univ.filter fun i => y i = 0).card ≤ 1 →
      (cellI t y ∈ B ↔ ∃ j, y j = 0 ∧ mu (t, j) = (t, j)) := by
    intro t y hy
    by_cases hz₀ : ∃ j, y j = 0 ∧ IsOuterFace (t, j)
    · obtain ⟨j, hj, hout⟩ := hz₀
      obtain ⟨w, rfl⟩ := stdSimplex.exists_map_succAbove_eq j y hj
      rw [hface (t, j) hout w, ← T.mate_eq_none_iff_cell_mem _ (card_zero_le_one_face hy)]
      refine ⟨fun hn => ⟨j, hj, by_contra fun hne => ?_⟩, fun ⟨l, hl, hfix⟩ => ?_⟩
      · exact Option.some_ne_none _ (((hmu _ hout).2.2 hne).symm.trans hn)
      · obtain rfl := eq_of_open_face_eq_zero hy hl
        exact (hmu _ hout).2.1 hfix
    · push Not at hz₀
      refine iff_of_false (fun hB => ?_) ?_
      · rcases t with t | q
        · obtain ⟨j, hj, -⟩ := (T.mem_boundary _ _ hy).1 hB
          exact hz₀ j hj (isOuterFace_inl t j)
        · have hpos : ∀ p ∈ P, 0 < point q.1 y p := fun p hp => by
            refine lt_of_le_of_ne ((point q.1 y).2.1 p) fun h0 => ?_
            have hpq : p ≠ q.1 := fun e => q.2 (e ▸ hp)
            refine hz₀ (place q.1 p) ?_ (isOuterFace_inr q hp)
            rw [← ModelBall.point_apply q.1 y, succAbove_place hpq]
            exact h0.symm
          obtain ⟨p, hp, u, hu⟩ := hread (hz (point q.1 y))
          refine hoff p hp u (fun q' hq' => ?_) ?_
          · rw [hu]
            exact hflatPos _ hpos q' hq'
          · have hzu : hz (point p u) = hz (point q.1 y) := Subtype.ext ((hkeep p hp u).trans hu)
            rw [← hG p hp u, hzu]
            exact hB
      · rintro ⟨j, hj, hfix⟩
        rcases isOuterFace_or (t, j) with h | ⟨q, s, hs, hqs⟩
        · exact hz₀ j hj h
        · rw [hqs, hmu_in q s hs] at hfix
          exact hs (congrArg Subtype.val (Sum.inr_injective (Prod.ext_iff.1 hfix).1))
  let mate' : Fin (Fintype.card I) × Fin 4 → Option (Fin (Fintype.card I) × Fin 4) := fun a =>
    if mate a = a then none else some (mate a)
  have hfix : ∀ a, mate a = a ↔ mu (e.symm a.1, a.2) = (e.symm a.1, a.2) := fun a => by
    constructor
    · intro h
      rw [← hmate a, h]
    · intro h
      refine Prod.ext ?_ ?_
      · show e (mu (e.symm a.1, a.2)).1 = a.1
        rw [h, e.apply_symm_apply]
      · show (mu (e.symm a.1, a.2)).2 = a.2
        rw [h]
  have hsome : ∀ {a b}, mate' a = some b → b = mate a ∧ mate a ≠ a := fun {a b} h => by
    by_cases ha : mate a = a
    · simp [mate', ha] at h
    · exact ⟨Option.some_injective _ (h.symm.trans (if_neg ha)), ha⟩
  let T' : TetraSystem W B :=
    { card := Fintype.card I
      cell := fun t => cellI (e.symm t)
      positive := fun t => posI (e.symm t)
      mate := mate'
      mate_symm := fun a b h => by
        obtain ⟨rfl, ha⟩ := hsome h
        have hback' : mate (mate a) = a := by
          have := hmu_mu (e.symm a.1, a.2)
          rw [← hmate] at this
          refine Prod.ext ?_ ((congrArg Prod.snd this).trans rfl)
          show e (mu (e.symm (mate a).1, (mate a).2)).1 = a.1
          rw [this, Equiv.apply_symm_apply]
        show (if mate (mate a) = mate a then none else some (mate (mate a))) = some a
        rw [hback', if_neg fun h => ha h.symm]
      mate_ne := fun a h => (hsome h).2 (hsome h).1.symm
      cell_face := fun a b h w => by
        obtain ⟨rfl, hne⟩ := hsome h
        have hh := hmate a
        show cellI (e.symm a.1) _ = cellI (e.symm (mate a).1) _
        have h₁ : e.symm (mate a).1 = (mu (e.symm a.1, a.2)).1 := (Prod.ext_iff.1 hh).1
        have h₂ : (mate a).2 = (mu (e.symm a.1, a.2)).2 := (Prod.ext_iff.1 hh).2
        rw [h₁, h₂]
        rcases isOuterFace_or (e.symm a.1, a.2) with ha | ⟨q, s, hs, hqs⟩
        · rw [hface _ ha, hface _ (hmu _ ha).1]
          exact T.cell_face _ _ ((hmu _ ha).2.2 (mt (hfix a).2 hne)) w
        · have he₁ : e.symm a.1 = Sum.inr q := (Prod.ext_iff.1 hqs).1
          have he₂ : a.2 = place q.1 s.1 := (Prod.ext_iff.1 hqs).2
          rw [hqs, hmu_in q s hs, he₁, he₂]
          exact congrArg G (congrArg hz (ModelBall.point_face_comm hs w))
      direction := fun a b h => by
        obtain ⟨rfl, hne⟩ := hsome h
        show (posI (e.symm a.1) == _) = !(posI (e.symm (mate a).1) == _)
        have h₁ : e.symm (mate a).1 = (mu (e.symm a.1, a.2)).1 := (Prod.ext_iff.1 (hmate a)).1
        have h₂ : (mate a).2 = (mu (e.symm a.1, a.2)).2 := (Prod.ext_iff.1 (hmate a)).2
        rw [h₁, h₂, hdir _ (mt (hfix a).2 hne), Bool.not_not]
      cell_injective := fun t t' y y' hy h => by
        rcases hinj _ _ y y' hy h with ⟨h₁, h₂⟩ | ⟨j, j', hm, hne, h⟩
        · exact Or.inl ⟨e.symm.injective h₁, h₂⟩
        · refine Or.inr ⟨j, j', (if_neg (mt (hfix (t, j)).1 hne)).trans (congrArg some ?_), h⟩
          refine Prod.ext ?_ ?_
          · show e (mu (e.symm t, j)).1 = t'
            rw [hm]
            exact e.apply_symm_apply t'
          · show (mu (e.symm t, j)).2 = j'
            rw [hm]
      cell_surjective := fun x => by
        obtain ⟨t, y, rfl⟩ := T.cell_surjective x
        by_cases ht : t ∈ old '' ↑P
        · obtain ⟨p, hp, rfl⟩ := ht
          obtain ⟨x, ⟨q, hq, hxq⟩, hx⟩ :=
            hflatSurj (point p y) ⟨p, hp, ModelBall.point_apply_self p y⟩
          obtain ⟨v, hv⟩ := stdSimplex.exists_map_succAbove_eq q x hxq
          refine ⟨e (Sum.inr ⟨q, hq⟩), v, ?_⟩
          show cellI (e.symm (e _)) v = _
          rw [e.symm_apply_apply, ← hG p hp]
          show G (hz (point q v)) = _
          exact congrArg G (Subtype.ext (by
            show flat (point q v) = flat (point p y)
            rw [point, hv, hx, hkeep p hp]))
        · exact ⟨e (Sum.inl ⟨t, ht⟩), y, by simp [cellI]⟩
      mem_boundary := fun t y hy => (hmem (e.symm t) y hy).trans <| exists_congr fun j =>
        and_congr_right fun _ => (hfix (t, j)).symm.trans
          ⟨fun h => if_pos h, fun h => by_contra fun h' =>
            Option.some_ne_none _ ((if_neg h').symm.trans h)⟩ }
  let new : Fin 5 → Fin T'.card := fun q =>
    e (Sum.inr (if h : q ∉ P then ⟨q, h⟩ else ⟨q₀, hq₀⟩))
  let outside : Fin T.card → Fin T'.card := fun t =>
    e (if h : t ∉ old '' ↑P then Sum.inl ⟨t, h⟩ else Sum.inr ⟨q₀, hq₀⟩)
  have hnew : ∀ q (hq : q ∉ P), new q = e (Sum.inr ⟨q, hq⟩) := fun q hq => by
    simp only [new, dif_pos hq]
  have houtside : ∀ t (ht : t ∉ old '' ↑P), outside t = e (Sum.inl ⟨t, ht⟩) := fun t ht => by
    simp only [outside, dif_pos ht]
  let c : Fin 5 → stdSimplex ℝ (Fin 4) → U := fun p y => hz (point p y)
  have hc : ∀ p ∈ P, ∀ y, (c p y).1 = point p y := hkeep
  have hbij : BijOn outside (old '' ↑P)ᶜ (new '' ↑Pᶜ)ᶜ := by
    refine ⟨fun t ht => ?_, fun t ht t' ht' h => ?_, fun t ht => ?_⟩
    · rintro ⟨q, hq, h⟩
      rw [hnew q (Finset.mem_compl.1 hq), houtside t ht] at h
      exact Sum.inr_ne_inl (e.injective h)
    · rw [houtside t ht, houtside t' ht'] at h
      exact congrArg Subtype.val (Sum.inl_injective (e.injective h))
    · obtain ⟨t | q, rfl⟩ := e.surjective t
      · exact ⟨t.1, t.2, houtside t.1 t.2⟩
      · exact absurd ⟨q.1, Finset.mem_compl.2 q.2, hnew q.1 q.2⟩ ht
  have hrep : IsReplacement c G T T' P old new outside := by
    refine ⟨fun p hp y => (hG p hp y).symm, fun q hq y => ?_, fun p q y y' h => congrArg hz h,
      fun q hq q' hq' y y' h => hflatInj _ _ (hside q hq y) (hside q' hq' y')
        (congrArg Subtype.val h), fun p hp y => ?_, fun q hq y => ?_, fun t ht => ?_,
      fun q hq q' hq' h => ?_, hbij⟩
    · show cellI (e.symm (new q)) y = _
      rw [hnew q hq, e.symm_apply_apply]
      rfl
    · obtain ⟨x, ⟨q, hq, hxq⟩, hx⟩ := hflatSurj (point p y) ⟨p, hp, ModelBall.point_apply_self p y⟩
      obtain ⟨v, hv⟩ := stdSimplex.exists_map_succAbove_eq q x hxq
      exact ⟨q, hq, v, Subtype.ext (by
        rw [hc p hp, ← hx]
        exact congrArg flat hv)⟩
    · obtain ⟨p, hp, u, hu⟩ := hread (c q y)
      exact ⟨p, hp, u, Subtype.ext ((hc p hp u).trans hu)⟩
    · show cellI (e.symm (outside t)) = _
      rw [houtside t ht, e.symm_apply_apply]
      rfl
    · rw [hnew q (Finset.mem_compl.1 hq), hnew q' (Finset.mem_compl.1 hq')] at h
      exact congrArg Subtype.val (Sum.inr_injective (e.injective h))
  refine ⟨U, c, G, inner, T', new, outside, ⟨hrep, hrep.isGlued hpat hglue, fun t ht => ?_,
    ⟨σ, hσ, fun q hq => ?_⟩, ⟨G.comp hz, fun p y => rfl⟩,
    fun {p q} hp hq {y y'} h =>
      (hc p hp y).symm.trans ((congrArg Subtype.val h).trans (hc q hq y')),
    fun p hp y => forall₂_congr fun q hq => by rw [hc p hp],
    fun q hq y => ⟨fun h p hp => ?_, hflatPos _⟩,
    fun x z hx h => ?_, fun x hx t ht y h => ?_, fun x hx t ht y h => ?_⟩⟩
  · show posI (e.symm (outside t)) = _
    rw [houtside t ht, e.symm_apply_apply]
    rfl
  · show posI (e.symm (new q)) = _
    rw [hnew q hq, e.symm_apply_apply]
    rfl
  · refine lt_of_le_of_ne ((point q y).2.1 p) fun h0 => ?_
    have := h q hq
    rw [show (c q y).1 = point q y from hflatId _ ⟨p, hp, h0.symm⟩,
      ModelBall.point_apply_self] at this
    exact lt_irrefl _ this
  · obtain ⟨p, hp, u, hu⟩ := hread z
    have hzu : hz (point p u) = z := Subtype.ext ((hkeep p hp u).trans hu)
    obtain ⟨p', hp', e', hpu⟩ := hown x hx (old p) u (by rw [← hG p hp, hzu, h])
    obtain rfl := hpat.injOn hp hp' e'
    exact Subtype.ext (hpu.symm.trans hu)
  · obtain ⟨p, hp, e', -⟩ := hown x hx t y h
    exact ht ⟨p, hp, e'.symm⟩
  · obtain ⟨t₀, ht₀, rfl⟩ := hbij.surjOn ht
    rw [hrep.cell_outside t₀ ht₀] at h
    obtain ⟨p, hp, e', -⟩ := hown x hx t₀ y h
    exact ht₀ ⟨p, hp, e'.symm⟩

end FieldTheoryResults.RimSystem

end
