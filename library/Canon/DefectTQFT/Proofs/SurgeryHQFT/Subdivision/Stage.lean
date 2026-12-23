/-
A stage of the subdivision of a glued system by exchanges on five vertices.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Replacement

/-!
# Stages of subdivision by exchanges

In a system whose faces at the positions after `d` are glued to faces at the same position, the
tetrahedra are subdivided one after another: a tetrahedron gives way to the cones on its faces
together with the cones of the neighbours, already subdivided, at the positions after `d`, by one
exchange on the five vertices.  The neighbours of the subdivided tetrahedra come first, so that at
most two cones wait for their neighbours at a time.  At the end each tetrahedron has the cones on
its faces at the positions up to `d`, and one position more keeps itself along the gluing.

## Main definitions

* `DefectTQFT.TetraSystem.HasMove`: a pattern can be exchanged keeping a property.
* `DefectTQFT.TetraSystem.IsPartialStage`: a system subdivided at some of the tetrahedra, where at
  most two cones wait for their neighbours.

## Main results

* `DefectTQFT.TetraSystem.exists_stage`: the stage.
-/

open Function Set

noncomputable section

namespace DefectTQFT.TetraSystem

variable {W : Type} [TopologicalSpace W] {B : Set W}

/-- The pattern can be exchanged in the systems with the property `Φ`, keeping it. -/
def HasMove (Φ : TetraSystem W B → Prop) (P : Finset (Fin 5)) : Prop :=
  ∀ (T : TetraSystem W B) (old : Fin 5 → Fin T.card), T.IsPattern P old → Φ T →
    ∃ T' new outside, T.Exchange T' P old new outside ∧ Φ T'

theorem place_last (a : Fin 4) : place (Fin.last 4) a.castSucc = a := by
  revert a
  decide

theorem place_castSucc_last (a : Fin 4) : place a.castSucc (Fin.last 4) = 3 := by
  revert a
  decide

/-- Two of the positions after the second come third in the cone on each other. -/
theorem place_eq_two {i j : Fin 4} (hi : 1 < i) (hj : 1 < j) (h : i ≠ j) :
    place i.castSucc j.castSucc = 2 := by
  revert hi hj h
  revert i j
  decide

/-- The tetrahedra of a partly subdivided system: one for each tetrahedron still whole, and the
cones of the others on faces that are up to `d` or not glued to a subdivided one. -/
def facets {n : ℕ} (d : Fin 4) (nb : Fin 4 → Fin n → Fin n) (S : Finset (Fin n)) :
    Set (Fin n × Fin 5) :=
  {x | Fin.lastCases (x.1 ∉ S) (fun q => x.1 ∈ S ∧ (q ≤ d ∨ nb q x.1 ∉ S)) x.2}

theorem last_mem_facets {n : ℕ} {d : Fin 4} {nb : Fin 4 → Fin n → Fin n} {S : Finset (Fin n)}
    {c : Fin n} : (c, Fin.last 4) ∈ facets d nb S ↔ c ∉ S := by
  simp [-Fin.reduceLast, facets]

theorem castSucc_mem_facets {n : ℕ} {d : Fin 4} {nb : Fin 4 → Fin n → Fin n}
    {S : Finset (Fin n)} {c : Fin n} {q : Fin 4} :
    (c, q.castSucc) ∈ facets d nb S ↔ c ∈ S ∧ (q ≤ d ∨ nb q c ∉ S) := by
  simp [-Fin.reduceLast, facets]

/-- The face of a partly subdivided system on a face of the system before. -/
def outerFace {n m : ℕ} (S : Finset (Fin n)) (ι : Fin n → Fin 5 → Fin m) (x : Fin n × Fin 4) :
    Fin m × Fin 4 :=
  if x.1 ∈ S then (ι x.1 x.2.castSucc, 3) else (ι x.1 (Fin.last 4), x.2)

/-- **A system subdivided at the tetrahedra in `S`, where at most two cones wait for their
neighbours**: its tetrahedra are the facets, glued as the faces before were, around the centres, and
across the positions after `d`, and the waiting cones, if there are two, are glued to each other.
No system is like this for a set `S` that leaves three cones waiting. -/
structure IsPartialStage (T T' : TetraSystem W B) (d : Fin 4)
    (nb : Fin 4 → Fin T.card → Fin T.card) (S : Finset (Fin T.card))
    (ι : Fin T.card → Fin 5 → Fin T'.card) : Prop where
  /-- The tetrahedra. -/
  bijOn : BijOn (fun x => ι x.1 x.2) (facets d nb S) univ
  /-- The faces before keep their gluing. -/
  mate_outer : ∀ x y, T.mate x = some y → ¬(x.1 ∈ S ∧ y.1 ∈ S ∧ d < x.2) →
    T'.mate (outerFace S ι x) = some (outerFace S ι y)
  /-- Cones in one tetrahedron are glued along their common triangle. -/
  mate_inner : ∀ c (p q : Fin 4), p ≠ q → (c, p.castSucc) ∈ facets d nb S →
    (c, q.castSucc) ∈ facets d nb S →
      T'.mate (ι c p.castSucc, place p.castSucc q.castSucc) =
        some (ι c q.castSucc, place q.castSucc p.castSucc)
  /-- Cones across a position after `d` are glued at one position. -/
  mate_across : ∀ c ∈ S, ∀ j, d < j → nb j c ∈ S → ∀ k, k ≤ d →
    T'.mate (ι c k.castSucc, place k.castSucc j.castSucc) =
      some (ι (nb j c) k.castSucc, place k.castSucc j.castSucc)
  /-- Two cones waiting for their neighbours are glued to each other.  There is no third one, by
  `IsPartialStage.eq_of_waiting`. -/
  mate_open : ∀ x x' : Fin T.card × Fin 4, x.1 ∈ S → d < x.2 → nb x.2 x.1 ∉ S →
    x'.1 ∈ S → d < x'.2 → nb x'.2 x'.1 ∉ S → x ≠ x' →
      T'.mate (ι x.1 x.2.castSucc, 2) = some (ι x'.1 x'.2.castSucc, 2)

theorem isPartialStage_empty (T : TetraSystem W B) (d : Fin 4)
    (nb : Fin 4 → Fin T.card → Fin T.card) :
    IsPartialStage T T d nb ∅ fun c _ => c where
  bijOn := by
    refine ⟨fun _ _ => mem_univ _, ?_, fun c _ => ⟨(c, Fin.last 4),
      last_mem_facets.2 (Finset.notMem_empty c), rfl⟩⟩
    rintro ⟨c, p⟩ hp ⟨c', p'⟩ hp' e
    obtain rfl : c = c' := e
    induction p using Fin.lastCases with
    | last =>
      induction p' using Fin.lastCases with
      | last => rfl
      | cast q => exact absurd (castSucc_mem_facets.1 hp').1 (Finset.notMem_empty _)
    | cast q => exact absurd (castSucc_mem_facets.1 hp).1 (Finset.notMem_empty _)
  mate_outer x y h _ := by simpa [-Fin.reduceLast, outerFace] using h
  mate_inner c p q _ hp _ := absurd (castSucc_mem_facets.1 hp).1 (Finset.notMem_empty _)
  mate_across c hc := absurd hc (Finset.notMem_empty _)
  mate_open x x' hx := absurd hx (Finset.notMem_empty _)

namespace IsPartialStage

variable {Φ : TetraSystem W B → Prop} {T T' : TetraSystem W B} {d : Fin 4}
  {nb : Fin 4 → Fin T.card → Fin T.card} {S : Finset (Fin T.card)}
  {ι : Fin T.card → Fin 5 → Fin T'.card}

/-- At most two cones wait for their neighbours: a cone that waits with `x` is the only one. -/
theorem eq_of_waiting (h : IsPartialStage T T' d nb S ι) {x y z : Fin T.card × Fin 4}
    (hx : x.1 ∈ S ∧ d < x.2 ∧ nb x.2 x.1 ∉ S) (hy : y.1 ∈ S ∧ d < y.2 ∧ nb y.2 y.1 ∉ S)
    (hz : z.1 ∈ S ∧ d < z.2 ∧ nb z.2 z.1 ∉ S) (hxy : x ≠ y) (hxz : x ≠ z) : y = z := by
  have e := (h.mate_open x y hx.1 hx.2.1 hx.2.2 hy.1 hy.2.1 hy.2.2 hxy).symm.trans
    (h.mate_open x z hx.1 hx.2.1 hx.2.2 hz.1 hz.2.1 hz.2.2 hxz)
  have hf := h.bijOn.injOn (castSucc_mem_facets.2 ⟨hy.1, Or.inr hy.2.2⟩)
    (castSucc_mem_facets.2 ⟨hz.1, Or.inr hz.2.2⟩) (congrArg Prod.fst (Option.some_injective _ e))
  exact Prod.ext (Prod.ext_iff.1 hf).1 (Fin.castSucc_injective _ (Prod.ext_iff.1 hf).2)

/-- **One tetrahedron more is subdivided.** -/
theorem exists_step (h : IsPartialStage T T' d nb S ι)
    (hnb : ∀ j, d < j → ∀ c, T.mate (c, j) = some (nb j c, j)) (hd : 1 ≤ d)
    (hmove : ∀ P, Fin.last 4 ∈ P → P ⊆ ({2, 3, 4} : Finset (Fin 5)) → HasMove Φ P) (hΦ : Φ T')
    (hS : S ≠ Finset.univ) :
    ∃ c ∉ S, ∃ T'' ι'', IsPartialStage T T'' d nb (insert c S) ι'' ∧ Φ T'' := by
  classical
  have hinv : ∀ j, d < j → ∀ c, nb j (nb j c) = c := fun j hj c => by
    have := T.mate_symm _ _ (hnb j hj c)
    rw [hnb j hj (nb j c)] at this
    exact (Prod.ext_iff.1 (Option.some_injective _ this)).1
  have hfix : ∀ j, d < j → ∀ c, nb j c ≠ c := fun j hj c e =>
    T.mate_ne _ ((hnb j hj c).trans (by rw [e]))
  have hone : ∀ {j : Fin 4}, d < j → 1 < j := fun hj => lt_of_le_of_lt hd hj
  obtain ⟨c, hc, hchoice⟩ : ∃ c ∉ S, ∀ r : Fin T.card × Fin 4, r.1 ∈ S → d < r.2 →
      nb r.2 r.1 ∉ S → ∃ j, d < j ∧ nb j c ∈ S := by
    by_cases hex : ∃ r : Fin T.card × Fin 4, r.1 ∈ S ∧ d < r.2 ∧ nb r.2 r.1 ∉ S
    · obtain ⟨r, hr, hdr, hr'⟩ := hex
      exact ⟨nb r.2 r.1, hr', fun _ _ _ _ => ⟨r.2, hdr, by rwa [hinv _ hdr]⟩⟩
    · obtain ⟨c, hc⟩ : ∃ c, c ∉ S := by
        by_contra hn
        push Not at hn
        exact hS (Finset.eq_univ_iff_forall.2 hn)
      exact ⟨c, hc, fun r hr hdr hr' => absurd ⟨r, hr, hdr, hr'⟩ hex⟩
  set J : Finset (Fin 4) := Finset.univ.filter fun j => d < j ∧ nb j c ∈ S with hJ
  have memJ : ∀ {j}, j ∈ J ↔ d < j ∧ nb j c ∈ S := fun {j} => by simp [-Fin.reduceLast, hJ]
  set P : Finset (Fin 5) := insert (Fin.last 4) (J.map Fin.castSuccEmb) with hP
  have lastP : Fin.last 4 ∈ P := Finset.mem_insert_self _ _
  have castP : ∀ {j : Fin 4}, j.castSucc ∈ P ↔ j ∈ J := fun {j} => by
    simp [-Fin.reduceLast, hP, Fin.castSucc_ne_last]
  have hsub : P ⊆ ({2, 3, 4} : Finset (Fin 5)) := fun p hp => by
    induction p using Fin.lastCases with
    | last => decide
    | cast j =>
      have key : ∀ j : Fin 4, 1 < j → j.castSucc ∈ ({2, 3, 4} : Finset (Fin 5)) := by decide
      exact key j (hone (memJ.1 (castP.1 hp)).1)
  let old : Fin 5 → Fin T'.card :=
    Fin.lastCases (ι c (Fin.last 4)) fun j => ι (nb j c) j.castSucc
  have hold : ∀ j : Fin 4, old j.castSucc = ι (nb j c) j.castSucc := fun j => by simp [old]
  have hold' : old (Fin.last 4) = ι c (Fin.last 4) := by simp [-Fin.reduceLast, old]
  have hfc : (c, Fin.last 4) ∈ facets d nb S := last_mem_facets.2 hc
  have hfJ : ∀ {j}, j ∈ J → (nb j c, j.castSucc) ∈ facets d nb S := fun {j} hj =>
    castSucc_mem_facets.2 ⟨(memJ.1 hj).2, Or.inr (by rwa [hinv _ (memJ.1 hj).1])⟩
  -- the tetrahedra of the pattern among the facets
  have hrem : ∀ {x : Fin T.card × Fin 5}, x ∈ facets d nb S →
      (ι x.1 x.2 ∈ old '' ↑P ↔
        x = (c, Fin.last 4) ∨ ∃ j ∈ J, x = (nb j c, j.castSucc)) := by
    intro x hx
    constructor
    · rintro ⟨p, hp, e⟩
      induction p using Fin.lastCases with
      | last => exact Or.inl (h.bijOn.injOn hx hfc (hold' ▸ e).symm)
      | cast j => exact Or.inr ⟨j, castP.1 hp, h.bijOn.injOn hx (hfJ (castP.1 hp))
          (hold j ▸ e).symm⟩
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨_, lastP, hold'⟩
      · exact ⟨_, castP.2 hj, hold j⟩
  have hpat : T'.IsPattern P old := by
    refine ⟨fun p hp q hq e => ?_, fun p hp q hq hpq => ?_⟩
    · induction p using Fin.lastCases with
      | last =>
        induction q using Fin.lastCases with
        | last => rfl
        | cast j =>
          rw [hold', hold] at e
          exact (Prod.ext_iff.1 (h.bijOn.injOn hfc (hfJ (castP.1 hq)) e)).2
      | cast i =>
        induction q using Fin.lastCases with
        | last =>
          rw [hold', hold] at e
          exact (Prod.ext_iff.1 (h.bijOn.injOn (hfJ (castP.1 hp)) hfc e)).2
        | cast j =>
          rw [hold, hold] at e
          exact (Prod.ext_iff.1 (h.bijOn.injOn (hfJ (castP.1 hp)) (hfJ (castP.1 hq)) e)).2
    have outerJ : ∀ {j}, j ∈ J → T'.mate (old (Fin.last 4), place (Fin.last 4) j.castSucc) =
        some (old j.castSucc, place j.castSucc (Fin.last 4)) := fun {j} hj => by
      obtain ⟨hdj, hjS⟩ := memJ.1 hj
      have := h.mate_outer (c, j) (nb j c, j) (hnb j hdj c) fun H => hc H.1
      simpa [-Fin.reduceLast, outerFace, hc, hjS, hold, hold', place_last, place_castSucc_last]
        using this
    induction p using Fin.lastCases with
    | last =>
      induction q using Fin.lastCases with
      | last => exact absurd rfl hpq
      | cast j => exact outerJ (castP.1 hq)
    | cast i =>
      induction q using Fin.lastCases with
      | last => exact T'.mate_symm _ _ (outerJ (castP.1 hp))
      | cast j =>
        obtain ⟨hi, hiS⟩ := memJ.1 (castP.1 hp)
        obtain ⟨hj, hjS⟩ := memJ.1 (castP.1 hq)
        have hij : i ≠ j := fun e => hpq (congrArg _ e)
        rw [hold, hold, place_eq_two (hone hi) (hone hj) hij,
          place_eq_two (hone hj) (hone hi) hij.symm]
        exact h.mate_open (nb i c, i) (nb j c, j) hiS hi (by rwa [hinv _ hi]) hjS hj
          (by rwa [hinv _ hj]) fun e => hij (Prod.ext_iff.1 e).2
  obtain ⟨T'', new, outside, hex, hΦ'⟩ := hmove P lastP hsub T' old hpat hΦ
  let ι'' : Fin T.card → Fin 5 → Fin T''.card :=
    fun x q => if x = c then new q else outside (ι x q)
  have hι : ∀ {x} q, x ≠ c → ι'' x q = outside (ι x q) := fun {x} q hx => by simp [ι'', hx]
  have hι' : ∀ q, ι'' c q = new q := fun q => by simp [-Fin.reduceLast, ι'']
  refine ⟨c, hc, T'', ι'', ?_, hΦ'⟩
  -- facets after the step
  have hnew : ∀ {q : Fin 4}, (c, q.castSucc) ∈ facets d nb (insert c S) ↔ q.castSucc ∉ P :=
    fun {q} => by
    rw [castSucc_mem_facets, castP, memJ]
    rcases le_or_gt q d with hq | hq
    · simp [-Fin.reduceLast, hq, not_lt.2 hq]
    · simp [-Fin.reduceLast, hq, not_le.2 hq, hfix q hq c]
  have hsame : ∀ {x : Fin T.card × Fin 5}, x.1 ≠ c → x ∈ facets d nb (insert c S) →
      x ∈ facets d nb S ∧ ι x.1 x.2 ∉ old '' ↑P := by
    rintro ⟨x, p⟩ hx hp
    induction p using Fin.lastCases with
    | last =>
      rw [last_mem_facets, Finset.mem_insert, not_or] at hp
      have hf : (x, Fin.last 4) ∈ facets d nb S := last_mem_facets.2 hp.2
      refine ⟨hf, fun hin => ?_⟩
      rcases (hrem hf).1 hin with e | ⟨j, -, e⟩
      · exact hx (Prod.ext_iff.1 e).1
      · exact Fin.castSucc_ne_last j (Prod.ext_iff.1 e).2.symm
    | cast q =>
      rw [castSucc_mem_facets, Finset.mem_insert, Finset.mem_insert, not_or] at hp
      have hxS := hp.1.resolve_left hx
      have hf : (x, q.castSucc) ∈ facets d nb S :=
        castSucc_mem_facets.2 ⟨hxS, hp.2.imp_right And.right⟩
      refine ⟨hf, fun hin => ?_⟩
      rcases (hrem hf).1 hin with e | ⟨j, hj, e⟩
      · exact Fin.castSucc_ne_last q (Prod.ext_iff.1 e).2
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
        obtain rfl : q = j := Fin.castSucc_injective _ e₂
        rcases hp.2 with hq | hq
        · exact (memJ.1 hj).1.not_ge hq
        · refine hq.1 ?_
          obtain rfl : x = nb q c := e₁
          exact hinv q (memJ.1 hj).1 c
  have hback : ∀ {x : Fin T.card × Fin 5}, x ∈ facets d nb S → ι x.1 x.2 ∉ old '' ↑P →
      x.1 ≠ c ∧ x ∈ facets d nb (insert c S) := by
    rintro ⟨x, p⟩ hf hnot
    induction p using Fin.lastCases with
    | last =>
      have hx : x ≠ c := by
        rintro rfl
        exact hnot ((hrem hf).2 (Or.inl rfl))
      exact ⟨hx, last_mem_facets.2 (by simp [-Fin.reduceLast, hx, last_mem_facets.1 hf])⟩
    | cast q =>
      obtain ⟨hxS, hq⟩ := castSucc_mem_facets.1 hf
      have hx : x ≠ c := fun e => hc (e ▸ hxS)
      refine ⟨hx, castSucc_mem_facets.2 ⟨Finset.mem_insert_of_mem hxS, ?_⟩⟩
      by_cases hqd : q ≤ d
      · exact Or.inl hqd
      refine Or.inr (by
        simp only [Finset.mem_insert, not_or]
        refine ⟨fun e => hnot ((hrem hf).2 (Or.inr ⟨q, ?_, ?_⟩)), hq.resolve_left hqd⟩
        · exact memJ.2 ⟨not_le.1 hqd, by rwa [← e, hinv q (not_le.1 hqd)]⟩
        · rw [← e, hinv q (not_le.1 hqd)])
  have hnew' : ∀ {p : Fin 5}, (c, p) ∈ facets d nb (insert c S) → p ∉ P := fun {p} hp => by
    induction p using Fin.lastCases with
    | last => exact absurd (Finset.mem_insert_self c S) (last_mem_facets.1 hp)
    | cast q => exact hnew.1 hp
  refine ⟨⟨fun _ _ => mem_univ _, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · -- distinct
    rintro ⟨x, p⟩ hp ⟨y, q⟩ hq e
    dsimp only at e
    by_cases hx : x = c <;> by_cases hy : y = c
    · subst hx hy
      rw [hι', hι'] at e
      exact Prod.ext rfl (hex.injOn_new (by simpa using hnew' hp) (by simpa using hnew' hq) e)
    · subst hx
      rw [hι', hι q hy] at e
      exact absurd ⟨p, by simpa using hnew' hp, e⟩
        (hex.bijOn_outside.mapsTo (hsame (x := (y, q)) hy hq).2)
    · subst hy
      rw [hι', hι p hx] at e
      exact absurd ⟨q, by simpa using hnew' hq, e.symm⟩
        (hex.bijOn_outside.mapsTo (hsame (x := (x, p)) hx hp).2)
    · rw [hι p hx, hι q hy] at e
      exact h.bijOn.injOn (hsame hx hp).1 (hsame hy hq).1
        (hex.bijOn_outside.injOn (hsame (x := (x, p)) hx hp).2 (hsame (x := (y, q)) hy hq).2 e)
  · -- all
    rintro t -
    by_cases ht : t ∈ new '' ↑Pᶜ
    · obtain ⟨p, hp, rfl⟩ := ht
      rw [Finset.mem_coe, Finset.mem_compl] at hp
      refine ⟨(c, p), ?_, hι' p⟩
      induction p using Fin.lastCases with
      | last => exact absurd lastP hp
      | cast q => exact hnew.2 hp
    · obtain ⟨s, hs, rfl⟩ := hex.bijOn_outside.surjOn ht
      obtain ⟨x, hx, rfl⟩ := h.bijOn.surjOn (mem_univ s)
      exact ⟨x, (hback hx hs).2, hι x.2 (hback hx hs).1⟩
  · -- faces before
    intro x y hxy hn
    have hT := h.mate_outer x y hxy fun H =>
      hn ⟨Finset.mem_insert_of_mem H.1, Finset.mem_insert_of_mem H.2.1, H.2.2⟩
    -- a face off the pattern stays
    have hstay : ∀ x y : Fin T.card × Fin 4, T.mate x = some y → x.1 ≠ c →
        ¬(x.1 ∈ insert c S ∧ y.1 ∈ insert c S ∧ d < x.2) →
        (outerFace S ι x).1 ∉ old '' ↑P ∧ outerFace (insert c S) ι'' x =
          (outside (outerFace S ι x).1, (outerFace S ι x).2) := by
      intro x y hxy hx hn
      by_cases hxS : x.1 ∈ S
      · have hf : (x.1, x.2.castSucc) ∈ facets d nb (insert c S) := by
          refine castSucc_mem_facets.2 ⟨Finset.mem_insert_of_mem hxS, ?_⟩
          rcases le_or_gt x.2 d with hq | hq
          · exact Or.inl hq
          · refine Or.inr fun hy => hn ⟨Finset.mem_insert_of_mem hxS, ?_, hq⟩
            obtain rfl : y = (nb x.2 x.1, x.2) :=
              Option.some_injective _ (hxy.symm.trans (hnb x.2 hq x.1))
            exact hy
        simpa [-Fin.reduceLast, outerFace, hxS, hι _ hx] using (hsame hx hf).2
      · have hf : (x.1, Fin.last 4) ∈ facets d nb (insert c S) :=
          last_mem_facets.2 (by simp [-Fin.reduceLast, hx, hxS])
        simpa [-Fin.reduceLast, outerFace, hxS, hx, hι _ hx] using (hsame hx hf).2
    -- a face of the tetrahedron passes to its cone
    have hturn : ∀ x y : Fin T.card × Fin 4, T.mate x = some y → x.1 = c →
        ¬(x.1 ∈ insert c S ∧ y.1 ∈ insert c S ∧ d < x.2) → x.2.castSucc ∉ P ∧
        outerFace S ι x = (old (Fin.last 4), place (Fin.last 4) x.2.castSucc) ∧
        outerFace (insert c S) ι'' x =
          (new x.2.castSucc, place x.2.castSucc (Fin.last 4)) := by
      intro x y hxy hx hn
      refine ⟨fun hin => ?_, ?_, ?_⟩
      · obtain ⟨hdj, hjS⟩ := memJ.1 (castP.1 hin)
        obtain rfl : y = (nb x.2 x.1, x.2) :=
          Option.some_injective _ (hxy.symm.trans (hnb x.2 hdj x.1))
        exact hn ⟨hx ▸ Finset.mem_insert_self c S, Finset.mem_insert_of_mem (hx ▸ hjS), hdj⟩
      · simp [-Fin.reduceLast, outerFace, hx, hc, hold', place_last]
      · simp [-Fin.reduceLast, outerFace, hx, hι', place_castSucc_last]
    have hn' : ¬(y.1 ∈ insert c S ∧ x.1 ∈ insert c S ∧ d < y.2) := fun H => by
      refine hn ⟨H.2.1, H.1, ?_⟩
      have := hnb y.2 H.2.2 y.1
      rw [T.mate_symm _ _ hxy] at this
      exact (Prod.ext_iff.1 (Option.some_injective _ this)).2 ▸ H.2.2
    by_cases hx : x.1 = c <;> by_cases hy : y.1 = c
    · obtain ⟨hxP, hx₁, hx₂⟩ := hturn x y hxy hx hn
      obtain ⟨hyP, hy₁, hy₂⟩ := hturn y x (T.mate_symm _ _ hxy) hy hn'
      rw [hx₁, hy₁] at hT
      rw [hx₂, hy₂]
      exact hex.mate_outer_outer _ lastP _ hxP _ lastP _ hyP hT
    · obtain ⟨hxP, hx₁, hx₂⟩ := hturn x y hxy hx hn
      obtain ⟨hys, hy₂⟩ := hstay y x (T.mate_symm _ _ hxy) hy hn'
      rw [hx₁] at hT
      rw [hx₂, hy₂]
      exact hex.mate_outer _ lastP _ hxP _ _ hys hT
    · obtain ⟨hxs, hx₂⟩ := hstay x y hxy hx hn
      obtain ⟨hyP, hy₁, hy₂⟩ := hturn y x (T.mate_symm _ _ hxy) hy hn'
      rw [hy₁] at hT
      rw [hx₂, hy₂]
      exact T''.mate_symm _ _ (hex.mate_outer _ lastP _ hyP _ _ hxs (T'.mate_symm _ _ hT))
    · obtain ⟨hxs, hx₂⟩ := hstay x y hxy hx hn
      obtain ⟨hys, hy₂⟩ := hstay y x (T.mate_symm _ _ hxy) hy hn'
      rw [hx₂, hy₂]
      exact hex.mate_outside _ _ _ _ hxs hys hT
  · -- around a centre
    intro x p q hpq hp hq
    by_cases hx : x = c
    · subst hx
      rw [hι', hι']
      exact hex.mate_new _ (hnew' hp) _ (hnew' hq) fun e => hpq (Fin.castSucc_injective _ e)
    · rw [hι _ hx, hι _ hx]
      exact hex.mate_outside _ _ _ _ (hsame hx hp).2 (hsame hx hq).2
        (h.mate_inner x p q hpq (hsame hx hp).1 (hsame hx hq).1)
  · -- across a position after `d`
    intro x hx j hj hy k hk
    have hlow : ∀ z, z ∈ insert c S → z ≠ c → ι z k.castSucc ∉ old '' ↑P := fun z hz hzc =>
      (hsame (x := (z, k.castSucc)) hzc (castSucc_mem_facets.2 ⟨hz, Or.inl hk⟩)).2
    have hkP : k.castSucc ∉ P := fun hin => (memJ.1 (castP.1 hin)).1.not_ge hk
    have across : nb j c ∈ S → T''.mate (new k.castSucc, place k.castSucc j.castSucc) =
        some (outside (ι (nb j c) k.castSucc), place k.castSucc j.castSucc) := fun hjS => by
      have hjk : j ≠ k := fun e => (e ▸ hj).not_ge hk
      have hjJ : j ∈ J := memJ.2 ⟨hj, hjS⟩
      refine hex.mate_outer _ (castP.2 hjJ) _ hkP _ _
        (hlow _ (Finset.mem_insert_of_mem hjS) (hfix j hj c)) ?_
      rw [hold]
      exact h.mate_inner _ j k hjk (hfJ hjJ) (castSucc_mem_facets.2 ⟨hjS, Or.inl hk⟩)
    by_cases hxc : x = c
    · subst hxc
      rw [hι', hι _ (hfix j hj x)]
      exact across (Finset.mem_of_mem_insert_of_ne hy (hfix j hj x))
    · have hxS : x ∈ S := Finset.mem_of_mem_insert_of_ne hx hxc
      by_cases hyc : nb j x = c
      · have hxe : nb j c = x := hyc ▸ hinv j hj x
        rw [hyc, hι', hι _ hxc]
        have := T''.mate_symm _ _ (across (hxe.symm ▸ hxS))
        rwa [hxe] at this
      · rw [hι _ hxc, hι _ hyc]
        exact hex.mate_outside _ _ _ _ (hlow x hx hxc) (hlow _ hy hyc)
          (h.mate_across x hxS j hj (Finset.mem_of_mem_insert_of_ne hy hyc) k hk)
  · -- waiting cones
    intro x x' hx hdx hx₁ hx' hdx' hx₁' hne
    rw [Finset.mem_insert, not_or] at hx₁ hx₁'
    have wait : ∀ {x : Fin T.card × Fin 4}, x.1 ∈ insert c S → d < x.2 →
        nb x.2 x.1 ≠ c → nb x.2 x.1 ∉ S → x.1 ≠ c → x.1 ∈ S ∧
        ι x.1 x.2.castSucc ∉ old '' ↑P := fun {x} hx hdx h₁ h₂ hxc =>
      ⟨Finset.mem_of_mem_insert_of_ne hx hxc, (hsame (x := (x.1, x.2.castSucc)) hxc
        (castSucc_mem_facets.2 ⟨hx, Or.inr (by simp [-Fin.reduceLast, h₁, h₂])⟩)).2⟩
    have mixed : ∀ {x x' : Fin T.card × Fin 4}, x.1 = c → d < x.2 → nb x.2 x.1 ∉ S →
        x'.1 ≠ c → x'.1 ∈ S → d < x'.2 → nb x'.2 x'.1 ∉ S → nb x'.2 x'.1 ≠ c →
        ι x'.1 x'.2.castSucc ∉ old '' ↑P →
        T''.mate (new x.2.castSucc, 2) = some (outside (ι x'.1 x'.2.castSucc), 2) := by
      intro x x' hxc hdx hxS hxc' hxS' hdx' hnS hnc hnot
      obtain ⟨j, hj, hjS⟩ := hchoice x' hxS' hdx' hnS
      have hjJ : j ∈ J := memJ.2 ⟨hj, hjS⟩
      have hxP : x.2.castSucc ∉ P := fun hin => hxS (hxc ▸ (memJ.1 (castP.1 hin)).2)
      have hjx : j ≠ x.2 := fun e => hxS (hxc ▸ e ▸ hjS)
      have hold₂ : T'.mate (old j.castSucc, place j.castSucc x.2.castSucc) =
          some (ι x'.1 x'.2.castSucc, 2) := by
        rw [hold, place_eq_two (hone hj) (hone hdx) hjx]
        refine h.mate_open (nb j c, j) x' hjS hj (by rwa [hinv _ hj]) hxS' hdx' hnS ?_
        intro e
        rw [← e] at hnc
        exact hnc (hinv _ hj c)
      have := hex.mate_outer _ (castP.2 hjJ) _ hxP _ _ hnot hold₂
      rwa [place_eq_two (hone hdx) (hone hj) hjx.symm] at this
    by_cases hxc : x.1 = c <;> by_cases hxc' : x'.1 = c
    · have hpq : x.2 ≠ x'.2 := fun e => hne (Prod.ext (hxc.trans hxc'.symm) e)
      have hp : (c, x.2.castSucc) ∈ facets d nb (insert c S) :=
        castSucc_mem_facets.2 ⟨Finset.mem_insert_self c S, Or.inr (by
          rw [Finset.mem_insert, not_or]; rwa [hxc] at hx₁)⟩
      have hp' : (c, x'.2.castSucc) ∈ facets d nb (insert c S) :=
        castSucc_mem_facets.2 ⟨Finset.mem_insert_self c S, Or.inr (by
          rw [Finset.mem_insert, not_or]; rwa [hxc'] at hx₁')⟩
      rw [hxc, hxc', hι', hι']
      have := hex.mate_new _ (hnew' hp) _ (hnew' hp') fun e => hpq (Fin.castSucc_injective _ e)
      rwa [place_eq_two (hone hdx) (hone hdx') hpq,
        place_eq_two (hone hdx') (hone hdx) hpq.symm] at this
    · obtain ⟨hS', hn'⟩ := wait hx' hdx' hx₁'.1 hx₁'.2 hxc'
      rw [hι _ hxc', hxc, hι']
      exact mixed hxc hdx hx₁.2 hxc' hS' hdx' hx₁'.2 hx₁'.1 hn'
    · obtain ⟨hS₀, hn₀⟩ := wait hx hdx hx₁.1 hx₁.2 hxc
      rw [hι _ hxc, hxc', hι']
      exact T''.mate_symm _ _ (mixed hxc' hdx' hx₁'.2 hxc hS₀ hdx hx₁.2 hx₁.1 hn₀)
    · obtain ⟨hS₀, hn₀⟩ := wait hx hdx hx₁.1 hx₁.2 hxc
      obtain ⟨hS', hn'⟩ := wait hx' hdx' hx₁'.1 hx₁'.2 hxc'
      rw [hι _ hxc, hι _ hxc']
      exact hex.mate_outside _ _ _ _ hn₀ hn'
        (h.mate_open x x' hS₀ hdx hx₁.2 hS' hdx' hx₁'.2 hne)

end IsPartialStage

/-- **A stage of the subdivision.**  From a system whose faces at the positions after `d` keep
their position along the gluing come the cones on the faces at the positions up to `d`. -/
theorem exists_stage {Φ : TetraSystem W B → Prop} {T : TetraSystem W B} {d : Fin 4}
    {nb : Fin 4 → Fin T.card → Fin T.card}
    (hnb : ∀ j, d < j → ∀ c, T.mate (c, j) = some (nb j c, j)) (hd : 1 ≤ d)
    (hmove : ∀ P, Fin.last 4 ∈ P → P ⊆ ({2, 3, 4} : Finset (Fin 5)) → HasMove Φ P) (hΦ : Φ T) :
    ∃ (T' : TetraSystem W B) (e : Fin T.card → Fin 4 → Fin T'.card), Φ T' ∧
      BijOn (fun x : Fin T.card × Fin 4 => e x.1 x.2) {x | x.2 ≤ d} univ ∧
      (∀ x y, T.mate x = some y → x.2 ≤ d →
        T'.mate (e x.1 x.2, 3) = some (e y.1 y.2, 3)) ∧
      (∀ c k i, k ≤ d → i ≤ d → k ≠ i → T'.mate (e c k, place k.castSucc i.castSucc) =
        some (e c i, place i.castSucc k.castSucc)) ∧
      ∀ c k j, k ≤ d → d < j → T'.mate (e c k, place k.castSucc j.castSucc) =
        some (e (nb j c) k, place k.castSucc j.castSucc) := by
  have grow : ∀ r : ℕ, ∀ (S : Finset (Fin T.card)) (T' : TetraSystem W B)
      (ι : Fin T.card → Fin 5 → Fin T'.card), Sᶜ.card = r → IsPartialStage T T' d nb S ι →
        Φ T' → ∃ T'' ι'', IsPartialStage T T'' d nb Finset.univ ι'' ∧ Φ T'' := by
    intro r
    induction r with
    | zero =>
      intro S T' ι hr h hΦ'
      obtain rfl : S = Finset.univ := by simpa using hr
      exact ⟨T', ι, h, hΦ'⟩
    | succ r ih =>
      intro S T' ι hr h hΦ'
      obtain ⟨c, hc, T'', ι'', h'', hΦ''⟩ := h.exists_step hnb hd hmove hΦ' fun e => by
        simp [-Fin.reduceLast, e] at hr
      refine ih (insert c S) T'' ι'' ?_ h'' hΦ''
      rw [Finset.compl_insert, Finset.card_erase_of_mem (Finset.mem_compl.2 hc), hr]
      rfl
  obtain ⟨T', ι, h, hΦ'⟩ := grow _ ∅ T _ rfl (isPartialStage_empty T d nb) hΦ
  have hfacet : ∀ {x : Fin T.card × Fin 4},
      (x.1, x.2.castSucc) ∈ facets d nb Finset.univ ↔ x.2 ≤ d := fun {x} => by
    simp [-Fin.reduceLast, castSucc_mem_facets]
  refine ⟨T', fun c k => ι c k.castSucc, hΦ', ⟨fun _ _ => mem_univ _, fun x hx y hy e => ?_,
    fun t _ => ?_⟩, fun x y hxy hx => ?_, fun c k i hk hi hki => ?_, fun c k j hk hj => ?_⟩
  · have he := h.bijOn.injOn (hfacet.2 hx) (hfacet.2 hy) e
    exact Prod.ext (Prod.ext_iff.1 he).1 (Fin.castSucc_injective _ (Prod.ext_iff.1 he).2)
  · obtain ⟨⟨c, p⟩, hx, rfl⟩ := h.bijOn.surjOn (mem_univ t)
    induction p using Fin.lastCases with
    | last => exact absurd (Finset.mem_univ c) (last_mem_facets.1 hx)
    | cast q => exact ⟨(c, q), hfacet.1 hx, rfl⟩
  · have := h.mate_outer x y hxy fun H => H.2.2.not_ge hx
    simpa [-Fin.reduceLast, outerFace] using this
  · exact h.mate_inner c k i hki ((hfacet (x := (c, k))).2 hk) ((hfacet (x := (c, i))).2 hi)
  · exact h.mate_across c (Finset.mem_univ c) j hj (Finset.mem_univ _) k hk

end DefectTQFT.TetraSystem

end
