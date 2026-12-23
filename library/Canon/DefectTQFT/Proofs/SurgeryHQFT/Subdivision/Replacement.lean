/-
The system after the exchange of a pattern by a model ball.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PlacementCells
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Pattern

/-!
# Exchanges by model balls

The ball of a move on five vertices is carried into a glued system without free faces along a
pattern of its first side.  The system with the second side in its place is the exchange of the
first along the pattern, and it is glued.

## Main definitions

* `DefectTQFT.TetraSystem.IsReplacement`: the two systems share a space over five facets and
  the rest.

## Main results

* `DefectTQFT.ModelBall.exists_copy`: the copy of a ball along a pattern.
* `DefectTQFT.ModelBall.exists_isReplacement_of_cells`: the replacement from its tetrahedra.
* `DefectTQFT.TetraSystem.IsReplacement.exchange`: it is an exchange.
* `DefectTQFT.TetraSystem.IsReplacement.isGlued`: it is glued.
-/

open Function Set CategoryTheory MonoidalCategory Topology

universe v u

noncomputable section

namespace DefectTQFT

open TetraSystem
open ModelBall (point)

variable {W : Type} [TopologicalSpace W] {B : Set W}

/-- Without a place for free faces every face is glued. -/
theorem TetraSystem.exists_mate (T : TetraSystem W B) (hB₀ : B = ∅) (a : Fin T.card × Fin 4) :
    ∃ b, T.mate a = some b := by
  obtain ⟨w, hw, -⟩ := exists_card_zero_le_one a.2
  refine Option.ne_none_iff_exists'.1 fun h => ?_
  exact notMem_empty _ (hB₀.subset ((T.mate_eq_none_iff_cell_mem a hw).1 h))

theorem TetraSystem.glue_symm {T : TetraSystem W B} {x x' : Fin T.card × stdSimplex ℝ (Fin 4)}
    (h : T.Glue x x') : T.Glue x' x := by
  obtain ⟨j, j', w, hm, hx, hx'⟩ := h
  exact ⟨j', j, w, T.mate_symm _ _ hm, hx', hx⟩

theorem TetraSystem.eq_of_eqvGen_cell {T : TetraSystem W B}
    {x x' : Fin T.card × stdSimplex ℝ (Fin 4)} (h : Relation.EqvGen T.Glue x x') :
    T.cell x.1 x.2 = T.cell x'.1 x'.2 := by
  induction h with
  | rel x x' h => exact T.cell_eq_of_glue h
  | refl x => rfl
  | symm x x' _ ih => exact ih.symm
  | trans x x' x'' _ _ ih ih' => exact ih.trans ih'

namespace TetraSystem

/-- The systems `T` and `T'` share a space `Z` over the five facets, read by the coordinates `c`
and carried by `F` to the tetrahedra `old p`, `p ∈ P`, of the first and `new q`, `q ∉ P`, of the
second, and all other tetrahedra. -/
structure IsReplacement {Z : Type} (c : Fin 5 → stdSimplex ℝ (Fin 4) → Z) (F : Z → W)
    (T T' : TetraSystem W B) (P : Finset (Fin 5)) (old : Fin 5 → Fin T.card)
    (new : Fin 5 → Fin T'.card) (outside : Fin T.card → Fin T'.card) : Prop where
  /-- The first side. -/
  cell_old : ∀ p ∈ P, ∀ y, T.cell (old p) y = F (c p y)
  /-- The second side. -/
  cell_new : ∀ q ∉ P, ∀ y, T'.cell (new q) y = F (c q y)
  /-- Equal coordinates give one point. -/
  coord_eq : ∀ p q y y', point p y = point q y' → c p y = c q y'
  /-- On the second side only they do. -/
  point_eq : ∀ p ∉ P, ∀ q ∉ P, ∀ y y', c p y = c q y' → point p y = point q y'
  /-- The second side covers the first. -/
  exists_new : ∀ p ∈ P, ∀ y, ∃ q ∉ P, ∃ y', c q y' = c p y
  /-- The first side covers the second. -/
  exists_old : ∀ q ∉ P, ∀ y, ∃ p ∈ P, ∃ y', c p y' = c q y
  /-- The other tetrahedra stay. -/
  cell_outside : ∀ t, t ∉ old '' ↑P → T'.cell (outside t) = T.cell t
  /-- The second side is embedded in the tetrahedra. -/
  injOn_new : InjOn new ↑Pᶜ
  /-- The others correspond. -/
  bijOn_outside : BijOn outside (old '' ↑P)ᶜ (new '' ↑Pᶜ)ᶜ

namespace IsReplacement

variable {Z : Type} {c : Fin 5 → stdSimplex ℝ (Fin 4) → Z} {F : Z → W} {T T' : TetraSystem W B}
  {P : Finset (Fin 5)} {old : Fin 5 → Fin T.card} {new : Fin 5 → Fin T'.card}
  {outside : Fin T.card → Fin T'.card} (h : IsReplacement c F T T' P old new outside)

include h in
/-- The two sides agree at equal coordinates. -/
theorem cell_new_eq_old {p q : Fin 5} (hp : p ∈ P) (hq : q ∉ P) {y y' : stdSimplex ℝ (Fin 4)}
    (e : point q y = point p y') : T'.cell (new q) y = T.cell (old p) y' := by
  rw [h.cell_new q hq, h.cell_old p hp, h.coord_eq _ _ _ _ e]

include h in
theorem outside_ne_new {t : Fin T.card} (ht : t ∉ old '' ↑P) {q : Fin 5} (hq : q ∉ P) :
    outside t ≠ new q := fun e =>
  h.bijOn_outside.mapsTo ht ⟨q, by simpa using hq, e.symm⟩

include h in
/-- **The replacement is an exchange.** -/
theorem exchange : T.Exchange T' P old new outside where
  injOn_new := h.injOn_new
  bijOn_outside := h.bijOn_outside
  mate_new p hp q hq hpq := by
    obtain ⟨w, hw, -⟩ := exists_card_zero_le_one (place p q)
    refine T'.mate_eq_some_of_cell_eq hw (fun e => hpq ?_) ?_
    · exact h.injOn_new (by simpa using hp) (by simpa using hq) (congrArg Prod.fst e)
    · rw [h.cell_new p hp, h.cell_new q hq,
        h.coord_eq _ _ _ _ (ModelBall.point_face_comm hpq.symm w)]
  mate_outside t j t' j' ht ht' hm := by
    obtain ⟨w, hw, -⟩ := exists_card_zero_le_one j
    refine T'.mate_eq_some_of_cell_eq hw (fun e => ?_) ?_
    · obtain rfl : t = t' := h.bijOn_outside.injOn ht ht' (congrArg Prod.fst e)
      obtain rfl : j = j' := (congrArg Prod.snd e :)
      exact T.mate_ne _ hm
    · rw [h.cell_outside t ht, h.cell_outside t' ht']
      exact T.cell_face _ _ hm w
  mate_outer p hp q hq t j ht hm := by
    have hne : q ≠ p := fun e => hq (e ▸ hp)
    obtain ⟨w, hw, -⟩ := exists_card_zero_le_one (place q p)
    refine T'.mate_eq_some_of_cell_eq hw (fun e => h.outside_ne_new ht hq
      (congrArg Prod.fst e).symm) ?_
    rw [h.cell_outside t ht, h.cell_new_eq_old hp hq (ModelBall.point_face_comm hne.symm w)]
    exact T.cell_face _ _ hm w
  mate_outer_outer p hp q hq p' hp' q' hq' hm := by
    have hne : q ≠ p := fun e => hq (e ▸ hp)
    have hne' : q' ≠ p' := fun e => hq' (e ▸ hp')
    obtain ⟨w, hw, -⟩ := exists_card_zero_le_one (place q p)
    refine T'.mate_eq_some_of_cell_eq hw (fun e => ?_) ?_
    · obtain rfl : q = q' := h.injOn_new (by simpa using hq) (by simpa using hq')
        (congrArg Prod.fst e)
      obtain rfl : p = p' := by
        rw [← succAbove_place hne.symm, ← succAbove_place hne'.symm]
        exact congrArg q.succAbove (congrArg Prod.snd e :)
      exact T.mate_ne _ hm
    · rw [h.cell_new_eq_old hp hq (ModelBall.point_face_comm hne.symm w),
        h.cell_new_eq_old hp' hq' (ModelBall.point_face_comm hne'.symm w)]
      exact T.cell_face _ _ hm w

include h in
/-- **The replacement is glued.** -/
theorem isGlued (hpat : T.IsPattern P old) (hglue : T.IsGlued) : T'.IsGlued := by
  have hex : T.Exchange T' P old new outside := h.exchange
  let R : Fin T.card × stdSimplex ℝ (Fin 4) → Fin T'.card × stdSimplex ℝ (Fin 4) → Prop :=
    fun x x' => (x.1 ∉ old '' ↑P ∧ x' = (outside x.1, x.2)) ∨
      ∃ p ∈ P, ∃ q ∉ P, x.1 = old p ∧ x'.1 = new q ∧ c q x'.2 = c p x.2
  have hcell : ∀ x x', R x x' → T'.cell x'.1 x'.2 = T.cell x.1 x.2 := by
    rintro x x' (⟨ht, rfl⟩ | ⟨p, hp, q, hq, e, e', hc⟩)
    · show T'.cell (outside x.1) x.2 = _
      rw [h.cell_outside _ ht]
    · rw [e, e', h.cell_new q hq, h.cell_old p hp, hc]
  have hsome : ∀ x, ∃ x', R x x' := fun x => by
    by_cases hx : x.1 ∈ old '' ↑P
    · obtain ⟨p, hp, hpx⟩ := hx
      obtain ⟨q, hq, y', e⟩ := h.exists_new p hp x.2
      exact ⟨(new q, y'), Or.inr ⟨p, hp, q, hq, hpx.symm, rfl, e⟩⟩
    · exact ⟨_, Or.inl ⟨hx, rfl⟩⟩
  -- the points that stand for one point are linked
  have hunique : ∀ x x' x'', R x x' → R x x'' → Relation.EqvGen T'.Glue x' x'' := by
    rintro x x' x'' (⟨hx, rfl⟩ | ⟨p, hp, q, hq, e, e', hc⟩)
      (⟨hx', rfl⟩ | ⟨p', hp', q', hq', f, f', hd⟩)
    · exact .refl _
    · exact absurd ⟨_, hp', f.symm⟩ hx
    · exact absurd ⟨_, hp, e.symm⟩ hx'
    obtain rfl : p = p' := hpat.injOn hp hp' (e.symm.trans f)
    have hpt := h.point_eq q hq q' hq' _ _ (hc.trans hd.symm)
    by_cases ht : q = q'
    · subst ht
      rw [show x' = x'' from Prod.ext (e'.trans f'.symm) (ModelBall.point_injective _ hpt)]
      exact .refl _
    · obtain ⟨w, hw, hw'⟩ := ModelBall.exists_face_of_point_eq (Ne.symm ht) hpt
      exact .rel _ _ ⟨place q q', place q' q, w,
        by rw [e', f']; exact hex.mate_new q hq q' hq' ht, hw, hw'⟩
  -- a face outside the pattern has a face that stands for it
  have hface : ∀ t j, (¬∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ (t, j) = (old p, place p q)) →
      (t ∉ old '' ↑P) ∨ ∃ p ∈ P, ∃ q ∉ P, (t, j) = (old p, place p q) := fun t j hn => by
    by_cases ht : t ∈ old '' ↑P
    · obtain ⟨p, hp, rfl⟩ := ht
      refine Or.inr ⟨p, hp, p.succAbove j, fun hq => hn ⟨p, hp, _, hq,
        (Fin.succAbove_ne p j).symm, by rw [place_succAbove]⟩, by rw [place_succAbove]⟩
    · exact Or.inl ht
  have houter : ∀ p ∈ P, ∀ q ∉ P, ∀ w,
      R (old p, stdSimplex.map (place p q).succAbove w)
        (new q, stdSimplex.map (place q p).succAbove w) := fun p hp q hq w =>
    Or.inr ⟨p, hp, q, hq, rfl, rfl,
      h.coord_eq _ _ _ _ (ModelBall.point_face_comm (fun e : p = q => hq (e ▸ hp)) w)⟩
  have hstep : ∀ a b, T.Glue a b → ∀ a' b', R a a' → R b b' →
      Relation.EqvGen T'.Glue a' b' := by
    rintro ⟨t, y⟩ ⟨t₂, y₂⟩ ⟨j, j₂, w, hm, hy, hy₂⟩ a' b' ha hb
    simp only at hm hy hy₂
    subst hy hy₂
    by_cases hin : ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ (t, j) = (old p, place p q)
    · obtain ⟨p, hp, q, hq, hpq, e⟩ := hin
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      rw [hpat.mate_old p hp q hq hpq] at hm
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Option.some.inj hm)
      rcases ha with ⟨hout, -⟩ | ⟨p', hp', q', hq', ep, eq', hc⟩
      · exact absurd ⟨p, hp, rfl⟩ hout
      refine hunique (old q, _) a' b' (Or.inr ⟨q, hq, q', hq', rfl, eq', hc.trans ?_⟩) hb
      rw [← show p = p' from hpat.injOn hp hp' ep]
      exact h.coord_eq _ _ _ _ (ModelBall.point_face_comm hpq.symm w)
    have hin₂ : ¬∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ (t₂, j₂) = (old p, place p q) := by
      rintro ⟨p, hp, q, hq, hpq, e⟩
      have h' := T.mate_symm _ _ hm
      rw [e, hpat.mate_old p hp q hq hpq] at h'
      exact hin ⟨q, hq, p, hp, hpq.symm, (Option.some.inj h').symm⟩
    have hjoin : ∀ {a₀ b₀}, R (t, stdSimplex.map j.succAbove w) a₀ →
        R (t₂, stdSimplex.map j₂.succAbove w) b₀ → T'.Glue a₀ b₀ →
        Relation.EqvGen T'.Glue a' b' := fun ha₀ hb₀ hg =>
      .trans _ _ _ (hunique _ _ _ ha ha₀) (.trans _ _ _ (.rel _ _ hg) (hunique _ _ _ hb₀ hb))
    rcases hface t j hin with ht | ⟨p, hp, q, hq, e⟩ <;>
      rcases hface t₂ j₂ hin₂ with ht₂ | ⟨p₂, hp₂, q₂, hq₂, e₂⟩
    · exact hjoin (Or.inl ⟨ht, rfl⟩) (Or.inl ⟨ht₂, rfl⟩)
        ⟨j, j₂, w, hex.mate_outside t j t₂ j₂ ht ht₂ hm, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e₂
      exact hjoin (Or.inl ⟨ht, rfl⟩) (houter p₂ hp₂ q₂ hq₂ w) (glue_symm
        ⟨place q₂ p₂, j, w, hex.mate_outer p₂ hp₂ q₂ hq₂ t j ht (T.mate_symm _ _ hm), rfl, rfl⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      exact hjoin (houter p hp q hq w) (Or.inl ⟨ht₂, rfl⟩)
        ⟨place q p, j₂, w, hex.mate_outer p hp q hq t₂ j₂ ht₂ hm, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e₂
      exact hjoin (houter p hp q hq w) (houter p₂ hp₂ q₂ hq₂ w)
        ⟨place q p, place q₂ p₂, w, hex.mate_outer_outer p hp q hq p₂ hp₂ q₂ hq₂ hm, rfl, rfl⟩
  have hchain : ∀ a b, Relation.EqvGen T.Glue a b → ∀ a' b', R a a' → R b b' →
      Relation.EqvGen T'.Glue a' b' := fun a b hab => by
    induction hab with
    | rel a b hab => exact hstep a b hab
    | refl a => exact fun a' b' => hunique a a' b'
    | symm a b _ ih => exact fun a' b' ha hb => .symm _ _ (ih b' a' hb ha)
    | trans a b d _ _ ih ih' =>
      intro a' d' ha hd
      obtain ⟨b', hb'⟩ := hsome b
      exact .trans _ _ _ (ih a' b' ha hb') (ih' b' d' hb' hd)
  have hrep : ∀ x', ∃ x, R x x' := fun ⟨t', y'⟩ => by
    by_cases ht : t' ∈ new '' ↑Pᶜ
    · obtain ⟨q, hq, rfl⟩ := ht
      have hq' : q ∉ P := Finset.mem_compl.1 hq
      obtain ⟨p, hp, y, e⟩ := h.exists_old q hq' y'
      exact ⟨(old p, y), Or.inr ⟨p, hp, q, hq', rfl, rfl, e.symm⟩⟩
    · obtain ⟨t, htP, rfl⟩ := h.bijOn_outside.surjOn ht
      exact ⟨(t, y'), Or.inl ⟨htP, rfl⟩⟩
  intro x' x'' e
  obtain ⟨x, hx⟩ := hrep x'
  obtain ⟨x₁, hx₁⟩ := hrep x''
  exact hchain x x₁ (hglue x x₁ ((hcell _ _ hx).symm.trans (e.trans (hcell _ _ hx₁)))) x' x'' hx hx₁

end IsReplacement

end TetraSystem

namespace ModelBall

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {n : ℕ}
  {M : ModelBall C Bool n} {miss : ∀ i, Fin (M.system i).card ↪ Fin 5} {P : Finset (Fin 5)}

variable (hF : M.FiveCoordinates miss) (h₀ : range (miss false) = (P : Set (Fin 5)))
  (h₁ : range (miss true) = (P : Set (Fin 5))ᶜ)
  {T : TetraSystem W B} {old : Fin 5 → Fin T.card} (hpat : T.IsPattern P old)

include hF h₀ in
/-- The frontier of the ball read on the first side. -/
theorem mem_frontier_of_coord_eq_zero {t : Fin (M.system false).card} {y : stdSimplex ℝ (Fin 4)}
    {q : Fin 5} (hq : q ∉ P) (h : point (miss false t) y q = 0) :
    ((M.system false).cell t y : ℝ × ℝ × ℝ) ∈ frontier M.space :=
  (hF.mem_frontier_iff false t y).2 ⟨q, by rw [h₀]; exact hq, h⟩

include hF h₀ hpat in
/-- **A point of the tetrahedra over the interior of the ball is in the pattern.** -/
theorem eq_old_of_cell_eq (hglue : T.IsGlued) {E : C(M.space, W)}
    (hcell : ∀ t y, T.cell (old (miss false t)) y = E ((M.system false).cell t y)) {z : M.space}
    (hz : (z : ℝ × ℝ × ℝ) ∈ interior M.space) {x : Fin T.card × stdSimplex ℝ (Fin 4)}
    (hx : T.cell x.1 x.2 = E z) :
    ∃ t, x.1 = old (miss false t) ∧ (M.system false).cell t x.2 = z := by
  obtain ⟨t₀, y₀, rfl⟩ := (M.system false).cell_surjective z
  have step : ∀ {a b : Fin T.card × stdSimplex ℝ (Fin 4)}, T.Glue a b →
      (∃ t, a.1 = old (miss false t) ∧
        (M.system false).cell t a.2 = (M.system false).cell t₀ y₀) →
      ∃ t, b.1 = old (miss false t) ∧
        (M.system false).cell t b.2 = (M.system false).cell t₀ y₀ := by
    rintro ⟨a, y⟩ ⟨b, y'⟩ ⟨j, j', w, hm, hy, hy'⟩ ⟨t, rfl, ht⟩
    simp only at hm hy hy' ht ⊢
    subst hy hy'
    set p := miss false t
    have hp : p ∈ P := h₀.subset (mem_range_self t)
    set q := p.succAbove j with hq
    have hqp : q ≠ p := Fin.succAbove_ne p j
    have hj : place p q = j := place_succAbove p j
    by_cases hqP : q ∈ P
    · rw [← hj, hpat.mate_old p hp q hqP hqp.symm] at hm
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Option.some.inj hm)
      obtain ⟨s, hs⟩ := h₀.symm.subset hqP
      refine ⟨s, by rw [hs], ?_⟩
      rw [← ht, hF.cell_eq_iff, hs, ← hj]
      exact (point_face_comm hqp w).symm
    · exfalso
      refine (show ((M.system false).cell t₀ y₀ : ℝ × ℝ × ℝ) ∉ frontier M.space from
        fun h => h.2 hz) (ht ▸ mem_frontier_of_coord_eq_zero hF h₀ hqP ?_)
      rw [hq, point_apply]
      exact stdSimplex.map_succAbove_apply_self _ _
  have key : ∀ {a b : Fin T.card × stdSimplex ℝ (Fin 4)}, Relation.EqvGen T.Glue a b →
      ((∃ t, a.1 = old (miss false t) ∧
        (M.system false).cell t a.2 = (M.system false).cell t₀ y₀) ↔
      ∃ t, b.1 = old (miss false t) ∧
        (M.system false).cell t b.2 = (M.system false).cell t₀ y₀) := fun h => by
    induction h with
    | rel a b h => exact ⟨step h, step (glue_symm h)⟩
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  exact (key (hglue (old (miss false t₀), y₀) x ((hcell t₀ y₀).trans hx.symm))).1
    ⟨t₀, rfl, rfl⟩

include hF h₀ hpat in
/-- **The copy of the ball along a pattern**: it is injective on the interior, which no other
tetrahedron meets. -/
theorem exists_copy (hglue : T.IsGlued) :
    ∃ E : C(M.space, W), (∀ t y, T.cell (old (miss false t)) y = E ((M.system false).cell t y)) ∧
      (∀ x y : M.space, (x : ℝ × ℝ × ℝ) ∈ interior M.space → E x = E y → x = y) ∧
      ∀ x : M.space, (x : ℝ × ℝ × ℝ) ∈ interior M.space →
        ∀ t, t ∉ old '' ↑P → ∀ y, T.cell t y ≠ E x := by
  have hmem : ∀ t, miss false t ∈ P := fun t => h₀.subset (mem_range_self t)
  obtain ⟨E, hE⟩ := hF.exists_lift false (fun t => T.cell (old (miss false t)))
    fun t t' y y' e => hpat.cell_eq_of_point_eq (hmem t) (hmem t') e
  refine ⟨E, fun t y => (hE t y).symm, fun x x' hx e => ?_, fun x hx t ht y e => ?_⟩
  · obtain ⟨t', y', rfl⟩ := (M.system false).cell_surjective x'
    obtain ⟨t, ht, hty⟩ := eq_old_of_cell_eq hF h₀ hpat hglue
      (fun t y => (hE t y).symm) hx (x := (old (miss false t'), y'))
      ((hE t' y').symm.trans e.symm)
    obtain rfl : t' = t := (miss false).injective (hpat.injOn (hmem t') (hmem t) ht)
    exact hty.symm
  · obtain ⟨t', ht', -⟩ := eq_old_of_cell_eq hF h₀ hpat hglue
      (fun t y => (hE t y).symm) hx (x := (t, y)) e
    exact ht ⟨_, hmem t', ht'.symm⟩

include hF h₀ h₁ in
/-- **The replacement by the second side**, from its tetrahedra. -/
theorem exists_isReplacement_of_cells {E : C(M.space, W)} {T' : TetraSystem W B} {m : ℕ}
    (hold : ∀ t y, T.cell (old (miss false t)) y = E ((M.system false).cell t y))
    {outside₀ : Fin m ↪ Fin T.card} (hout : range outside₀ = (old '' ↑P)ᶜ)
    {inner : Fin (M.system true).card ↪ Fin T'.card} {outside' : Fin m ↪ Fin T'.card}
    (hr : range outside' = (range inner)ᶜ)
    (hci : ∀ t y, T'.cell (inner t) y = E ((M.system true).cell t y))
    (hco : ∀ o, T'.cell (outside' o) = T.cell (outside₀ o)) (hP : P.Nonempty) :
    ∃ (c : Fin 5 → stdSimplex ℝ (Fin 4) → M.space) (new : Fin 5 → Fin T'.card)
      (outside : Fin T.card → Fin T'.card), T.IsReplacement c E T' P old new outside ∧
        (∀ t, new (miss true t) = inner t) ∧ (∀ o, outside (outside₀ o) = outside' o) ∧
        ∀ i t y, c (miss i t) y = (M.system i).cell t y := by
  classical
  have hT' : Nonempty (Fin T'.card) := by
    obtain ⟨p, hp⟩ := hP
    obtain ⟨t', -, -⟩ := T'.cell_surjective (T.cell (old p) (stdSimplex.vertex 0))
    exact ⟨t'⟩
  let new : Fin 5 → Fin T'.card := fun q => Function.extend (miss true) inner
    (fun _ => Classical.arbitrary _) q
  have hnew : ∀ t, new (miss true t) = inner t := fun t =>
    (miss true).injective.extend_apply _ _ t
  let outside : Fin T.card → Fin T'.card := Function.extend outside₀ outside'
    fun _ => Classical.arbitrary _
  have houtside : ∀ o, outside (outside₀ o) = outside' o := fun o =>
    outside₀.injective.extend_apply _ _ o
  have hcompl : ∀ t, t ∉ old '' ↑P → ∃ o, outside₀ o = t := fun t ht => hout.symm.subset ht
  have himage : new '' ↑Pᶜ = range inner := by
    rw [Finset.coe_compl, ← h₁, ← range_comp]
    exact congrArg range (funext hnew)
  -- the coordinates of all five facets
  have hall : ∀ p, ∃ (i : Bool) (t : Fin (M.system i).card), miss i t = p := fun p => by
    by_cases hp : p ∈ P
    · exact ⟨false, h₀.symm.subset hp⟩
    · exact ⟨true, h₁.symm.subset hp⟩
  have hd : ∀ {i i' : Bool}, i ≠ i' → Disjoint (range (miss i)) (range (miss i')) :=
    fun {i i'} hi => by
      cases i <;> cases i' <;> simp only [ne_eq, not_true_eq_false] at hi <;> rw [h₀, h₁]
      · exact disjoint_compl_right
      · exact disjoint_compl_left
  choose side tet htet using hall
  let c : Fin 5 → stdSimplex ℝ (Fin 4) → M.space := fun p y => (M.system (side p)).cell (tet p) y
  have hc : ∀ i t y, c (miss i t) y = (M.system i).cell t y := by
    intro i t y
    have hi : side (miss i t) = i := by
      by_contra hne
      exact disjoint_left.1 (hd hne) ⟨_, htet (miss i t)⟩ ⟨t, rfl⟩
    have key : ∀ (j : Bool) (s : Fin (M.system j).card), j = i → miss j s = miss i t →
        (M.system j).cell s y = (M.system i).cell t y := by
      rintro j s rfl e
      rw [(miss j).injective e]
    exact key _ _ hi (htet _)
  refine ⟨c, new, outside, ⟨fun p hp y => ?_, fun q hq y => ?_, fun p q y y' e => ?_,
    fun p hp q hq y y' e => ?_, fun p hp y => ?_, fun q hq y => ?_, fun t ht => ?_, ?_, ?_⟩,
    hnew, houtside, hc⟩
  · obtain ⟨t, rfl⟩ := h₀.symm.subset hp
    rw [hold, hc]
  · obtain ⟨t, rfl⟩ := h₁.symm.subset hq
    rw [hnew, hci, hc]
  · obtain ⟨i, t, rfl⟩ : ∃ i t, miss i t = p := ⟨_, _, htet p⟩
    obtain ⟨i', t', rfl⟩ : ∃ i t, miss i t = q := ⟨_, _, htet q⟩
    rw [hc, hc]
    rcases eq_or_ne i i' with rfl | hne
    · exact (hF.cell_eq_iff i t t' y y').2 e
    · exact hF.cell_eq_cell_of_point_eq (hd hne) e
  · obtain ⟨t, rfl⟩ := h₁.symm.subset hp
    obtain ⟨t', rfl⟩ := h₁.symm.subset hq
    rw [hc, hc] at e
    exact (hF.cell_eq_iff true t t' y y').1 e
  · obtain ⟨t, rfl⟩ := h₀.symm.subset hp
    obtain ⟨t', y', e⟩ := (M.system true).cell_surjective ((M.system false).cell t y)
    exact ⟨miss true t', h₁.subset (mem_range_self t'), y', by rw [hc, hc, e]⟩
  · obtain ⟨t, rfl⟩ := h₁.symm.subset hq
    obtain ⟨t', y', e⟩ := (M.system false).cell_surjective ((M.system true).cell t y)
    exact ⟨miss false t', h₀.subset (mem_range_self t'), y', by rw [hc, hc, e]⟩
  · obtain ⟨o, rfl⟩ := hcompl t ht
    rw [houtside, hco]
  · rw [Finset.coe_compl, ← h₁]
    rintro _ ⟨t, rfl⟩ _ ⟨t', rfl⟩ e
    rw [hnew, hnew] at e
    rw [inner.injective e]
  · rw [himage, ← hr, ← hout]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨o, rfl⟩
      exact ⟨o, (houtside o).symm⟩
    · rintro _ ⟨o, rfl⟩ _ ⟨o', rfl⟩ e
      rw [houtside, houtside] at e
      rw [outside'.injective e]
    · rintro _ ⟨o, rfl⟩
      exact ⟨outside₀ o, mem_range_self o, houtside o⟩

end ModelBall

end DefectTQFT

end
