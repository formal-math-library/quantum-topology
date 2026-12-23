/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.MoveInvariance
import Canon.Lemmas.DefectTQFT.Pachner.StarExchanges

/-!
# A vertex of degree four may be taken to be the last

Two numberings of one triangulation that differ only at the edges of an inner vertex of degree
four have one value under an invariance under moves: three exchanges at faces of more than one
vertex replace a neighbour whose edge has different orders by a new vertex, which is after the
vertex on both sides. So a vertex that leaves in a move may be renumbered to be the last, and the
invariance holds for every move inside.

## Main results

* `DefectTQFT.IsMoveInvariant.eq_of_sameOrderOff`: the numberings of one vertex of degree four.
* `DefectTQFT.IsMoveInvariant.move_inside`: every move inside.
-/

open Finset Function
open DefectTQFT.Away (Agree InFaces)
open Canon.Stellar (push)
open StateSum (IsFlatOn)

noncomputable section

namespace DefectTQFT

open NamedTriangulation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace H W]
  [IsManifold I 1 W] {G : Type*} [Group G] {α : Sort*} {o : Manifold.Orientation I W}
  {v : ∀ T : TriangulationB W, (T.Simplex (2 + 1) → ℤˣ) →
    (Fin T.numVertices → Fin T.numVertices → G) → α}

namespace IsMoveInvariant

variable (hv : IsMoveInvariant (d := 2) o v)
include hv

/-- An exchange of twins at a face of more than one vertex keeps the quantity on both. -/
theorem exists_eq_exchange {B : Set (Finset ℕ)} {p q : NamedTriangulation W ℕ}
    {ε : p.T.Simplex (2 + 1) → ℤˣ} {η : q.T.Simplex (2 + 1) → ℤˣ} {A Q : Finset ℕ}
    {D : ℕ → ℕ → G} (h : IsTwin o B p q ε η) (hex : Pachner.IsExchange p.faces A Q)
    (hadm : Pachner.IsAdmissible (some (2 + 2)) p.faces A Q) (hA : A ∉ B) (h1 : A.card ≠ 1)
    (hD : ∀ s ∈ p.faces, IsFlatOn D (s : Set ℕ)) :
    ∃ (p' q' : NamedTriangulation W ℕ) (ε' : p'.T.Simplex (2 + 1) → ℤˣ)
      (η' : q'.T.Simplex (2 + 1) → ℤˣ) (D' : ℕ → ℕ → G), p.IsExchangeOf p' A Q ∧
      q.IsExchangeOf q' A Q ∧ IsTwin o B p' q' ε' η' ∧
      (∀ s ∈ p'.faces, IsFlatOn D' (s : Set ℕ)) ∧
      v p'.T ε' (p'.degrees D') = v p.T ε (p.degrees D) ∧
      v q'.T η' (q'.degrees D') = v q.T η (q.degrees D) := by
  obtain ⟨p', q', ε', η', D', hp, hq, h', hD', hage, hag, hag'⟩ :=
    h.exists_exchange_degrees hex hadm hA hD
  exact ⟨p', q', ε', η', D', hp, hq, h', hD',
    hv.move p p' A Q ε ε' D D' hp hadm (fun e => absurd e h1) (h.notMem_boundary hA).1 h.cycle
      h'.cycle hag hD hD' hage,
    hv.move q q' A Q η η' D D' hq (h.faces_eq.symm ▸ hadm) (fun e => absurd e h1)
      (h.notMem_boundary hA).2 h.cycle' h'.cycle' hag' (h.faces_eq.symm ▸ hD)
      (h'.faces_eq.symm ▸ hD') (by rwa [h.faces_eq, h'.faces_eq])⟩

omit [T2Space W] in
/-- One order on the edges at a vertex of degree four and outside is one on all edges. -/
theorem eq_of_before_iff {B : Set (Finset ℕ)} {a : ℕ} {p q : NamedTriangulation W ℕ}
    {ε : p.T.Simplex (2 + 1) → ℤˣ} {η : q.T.Simplex (2 + 1) → ℤˣ} {Q : Finset ℕ}
    {D : ℕ → ℕ → G} (h : IsTwin o B p q ε η) (hex : Pachner.IsExchange p.faces {a} Q)
    (hadm : Pachner.IsAdmissible (some (2 + 2)) p.faces {a} Q)
    (hord : SameOrderOff p q {e | a ∈ e}) (hall : ∀ x ∈ Q, p.Before a x ↔ q.Before a x)
    (hD : ∀ s ∈ p.faces, IsFlatOn D (s : Set ℕ)) :
    v q.T η (q.degrees D) = v p.T ε (p.degrees D) := by
  refine hv.congr p q ε η D D h.faces_eq h.coincide (fun x y hxy hlt => ?_) h.cycle h.cycle'
    h.push_eq hD fun _ _ _ => rfl
  by_cases ha : a ∈ ({x, y} : Finset ℕ)
  swap
  · exact hord x y ha hlt
  have hne : x ≠ y := fun e => hlt.not_before (e ▸ hlt)
  obtain ⟨hxQ, hyQ⟩ : x ∈ insert a Q ∧ y ∈ insert a Q := by
    have := ((hex.mem_iff_of_singleton p.isFiniteComplex_faces hadm ha).1 hxy).1
    exact ⟨this (mem_insert_self x _), this (mem_insert_of_mem (mem_singleton_self y))⟩
  rcases mem_insert.1 ha with rfl | ha
  · exact (hall y ((mem_insert.1 hyQ).resolve_left hne.symm)).1 hlt
  obtain rfl := mem_singleton.1 ha
  have hq : ∀ {z}, z ∈ ({x, a} : Finset ℕ) → ∃ i, q.name i = z := fun hz =>
    singleton_mem_faces_iff.1 (h.faces_eq.symm ▸
      p.isFiniteComplex_faces.mem_of_subset hxy (singleton_subset_iff.2 hz))
  refine (before_or_before (hq (mem_insert_self x _))
    (hq (mem_insert_of_mem (mem_singleton_self a))) hne).resolve_right fun hq' => ?_
  exact hlt.not_before ((hall x ((mem_insert.1 hxQ).resolve_left hne)).2 hq')

/-- **Numberings that differ at one vertex of degree four.** -/
theorem eq_of_sameOrderOff {B : Set (Finset ℕ)} {a : ℕ} (hB : {a} ∉ B)
    {p q : NamedTriangulation W ℕ} {ε : p.T.Simplex (2 + 1) → ℤˣ} {η : q.T.Simplex (2 + 1) → ℤˣ}
    {Q : Finset ℕ} {D : ℕ → ℕ → G} (h : IsTwin o B p q ε η)
    (hex : Pachner.IsExchange p.faces {a} Q)
    (hadm : Pachner.IsAdmissible (some (2 + 2)) p.faces {a} Q)
    (hord : SameOrderOff p q {e | a ∈ e}) (hD : ∀ s ∈ p.faces, IsFlatOn D (s : Set ℕ)) :
    v q.T η (q.degrees D) = v p.T ε (p.degrees D) := by
  classical
  suffices key : ∀ (n : ℕ) {p q : NamedTriangulation W ℕ} {ε : p.T.Simplex (2 + 1) → ℤˣ}
      {η : q.T.Simplex (2 + 1) → ℤˣ} {Q : Finset ℕ} {D : ℕ → ℕ → G}, IsTwin o B p q ε η →
      Pachner.IsExchange p.faces {a} Q → Pachner.IsAdmissible (some (2 + 2)) p.faces {a} Q →
      SameOrderOff p q {e | a ∈ e} → (∀ s ∈ p.faces, IsFlatOn D (s : Set ℕ)) →
      (Q.filter fun x => ¬(p.Before a x ↔ q.Before a x)).card ≤ n →
      v q.T η (q.degrees D) = v p.T ε (p.degrees D) from key _ h hex hadm hord hD le_rfl
  clear! p q Q D
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p q ε η Q D h hex hadm hord hD hn
    have hK := p.isFiniteComplex_faces
    have hcard := (hadm _ rfl).1
    rw [card_singleton] at hcard
    have haQ : a ∉ Q := disjoint_singleton_left.1 hex.disjoint
    have hlink : ∀ t, a ∈ t → (t ∈ p.faces ↔ t ⊆ insert a Q ∧ ¬Q ⊆ t) :=
      fun t ht => hex.mem_iff_of_singleton hK hadm ht
    by_cases hall : ∀ x ∈ Q, p.Before a x ↔ q.Before a x
    · exact hv.eq_of_before_iff h hex hadm hord hall hD
    simp only [not_forall] at hall
    obtain ⟨x, hx, hxord⟩ := hall
    obtain ⟨b, c, d, hbc, hbd, hcd, hbcd⟩ :=
      card_eq_three.1 (show (Q.erase x).card = 3 by rw [card_erase_of_mem hx]; omega)
    have hQ : Q = {x, b, c, d} := by rw [← insert_erase hx, hbcd]
    obtain ⟨hbx, hbQ⟩ := mem_erase.1 (hbcd.symm ▸ mem_insert_self b {c, d})
    obtain ⟨hcx, hcQ⟩ := mem_erase.1 (hbcd.symm ▸ mem_insert_of_mem (mem_insert_self c {d}))
    obtain ⟨hdx, hdQ⟩ := mem_erase.1
      (hbcd.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self d)))
    obtain ⟨w, hwS, hw⟩ := hK.exists_fresh (insert a Q)
    have hne : ∀ {y}, y ∈ Q → a ≠ y ∧ y ≠ w := fun {y} hy =>
      ⟨fun e => haQ (e ▸ hy), fun e => hwS (e ▸ mem_insert_of_mem hy)⟩
    have hd : [a, x, b, c, d, w].Nodup := by
      have haw : a ≠ w := fun e => hwS (e ▸ mem_insert_self a Q)
      simp [hbx.symm, hcx.symm, hdx.symm, hbc, hbd, hcd, haw, (hne hx).1, (hne hbQ).1,
        (hne hcQ).1, (hne hdQ).1, (hne hx).2, (hne hbQ).2, (hne hcQ).2, (hne hdQ).2]
    obtain ⟨hax, hab, hac, had, haw, hxb, hxc, hxd, hxw, -, -, hbw, -, hcw, hdw⟩ :=
      Pachner.ne_of_nodup hd
    -- three exchanges on both sides
    obtain ⟨hex₁, hlink₁, hn₁⟩ :=
      Pachner.exchange_star_four (K := p.faces) hd (fun t ht => by rw [hlink t ht, hQ]) hw
    obtain ⟨p₁, q₁, ε₁, η₁, D₁, hp₁, hq₁, h₁, hD₁, hv₁, hv₁'⟩ :=
      hv.exists_eq_exchange h hex₁.1 hex₁.2
        (fun hm => hB (h.bound_finite.mem_of_subset hm (by simp)))
        (by simp [hax, hab, hac, hxb, hxc, hbc]) hD
    rw [← hp₁.faces_eq] at hlink₁ hn₁
    obtain ⟨hex₂, hlink₂, hn₂⟩ := Pachner.exchange_star_five hd hlink₁ hn₁.1 hn₁.2.1 hn₁.2.2
    obtain ⟨p₂, q₂, ε₂, η₂, D₂, hp₂, hq₂, h₂, hD₂, hv₂, hv₂'⟩ :=
      hv.exists_eq_exchange h₁ hex₂.1 hex₂.2
        (fun hm => hB (h.bound_finite.mem_of_subset hm (by simp))) (by simp [hax, hac, hxc]) hD₁
    rw [← hp₂.faces_eq] at hlink₂ hn₂
    obtain ⟨hex₃, hlink₃, hn₃⟩ := Pachner.exchange_star_edge hd hlink₂ hn₂.1 hn₂.2
    obtain ⟨p₃, q₃, ε₃, η₃, D₃, hp₃, hq₃, h₃, hD₃, hv₃, hv₃'⟩ :=
      hv.exists_eq_exchange h₂ hex₃.1 hex₃.2
        (fun hm => hB (h.bound_finite.mem_of_subset hm (by simp))) (by simp [hax]) hD₂
    rw [← hp₃.faces_eq] at hlink₃ hn₃
    obtain ⟨hex₄, hadm₄⟩ := Pachner.isExchange_of_link (K := p₃.faces) (A := {a})
      (Q := {w, b, c, d}) (D := 2 + 2) (singleton_nonempty a) (insert_nonempty _ _)
      (by simp [haw, hab, hac, had])
      (by simp [hbw.symm, hcw.symm, hdw.symm, hbc, hbd, hcd]) hn₃ fun t ht => by
        rw [hlink₃ t (singleton_subset_iff.1 ht), singleton_union]
    rw [← hv₁, ← hv₁', ← hv₂, ← hv₂', ← hv₃, ← hv₃']
    have hord₃ : SameOrderOff p₃ q₃ {e | a ∈ e} :=
      ((hord.exchange h.faces_eq hp₁ hq₁).exchange h₁.faces_eq hp₂ hq₂).exchange h₂.faces_eq
        hp₃ hq₃
    refine ih _ ?_ h₃ hex₄ hadm₄ hord₃ hD₃ le_rfl
    -- the vertices in the star are names throughout
    have hpair : ∀ {S : Finset ℕ} (y : ℕ), a ∉ S → 2 ≤ S.card → ¬S ⊆ {a, y} := by
      intro S y haS hS hs
      have := card_le_card (show S ⊆ {y} from fun z hz =>
        (mem_insert.1 (hs hz)).resolve_left fun e => haS (e ▸ hz))
      rw [card_singleton] at this
      omega
    have hin : ∀ y ∈ ({a, w, b, c, d} : Finset ℕ), {y} ∈ p₁.faces ∧ {y} ∈ p₂.faces ∧
        {y} ∈ p₃.faces := fun y hy => by
      have hS : ({a, y} : Finset ℕ) ⊆ {a, x, b, c, d, w} ∧
          ({a, y} : Finset ℕ) ⊆ {a, w, b, c, d} := by
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp [insert_subset_iff]
      have hsub : ({y} : Finset ℕ) ⊆ {a, y} := subset_insert _ _
      refine ⟨p₁.isFiniteComplex_faces.mem_of_subset ((hlink₁ _ (mem_insert_self a _)).2
          ⟨hS.1, hpair y ?_ ?_, hpair y ?_ ?_⟩) hsub,
        p₂.isFiniteComplex_faces.mem_of_subset ((hlink₂ _ (mem_insert_self a _)).2
          ⟨hS.1, hpair y ?_ ?_, hpair y ?_ ?_⟩) hsub,
        p₃.isFiniteComplex_faces.mem_of_subset ((hlink₃ _ (mem_insert_self a _)).2
          ⟨hS.2, hpair y ?_ ?_⟩) hsub⟩ <;>
        simp [hax, hab, hac, had, haw, hxb, hxc, hbw.symm, hcw.symm, hdw.symm, hbc, hbd, hcd]
    have hin' : ∀ y, (∃ i, p₃.name i = y) → ∃ i, q₃.name i = y := fun y hy => by
      rw [← singleton_mem_faces_iff, h₃.faces_eq]
      exact singleton_mem_faces_iff.2 hy
    refine (lt_of_le_of_lt (card_le_card (t := (Q.filter fun y => ¬(p.Before a y ↔ q.Before a y)
      ).erase x) fun y hy => ?_) (card_erase_lt_of_mem (mem_filter.2 ⟨hx, hxord⟩))).trans_le hn
    obtain ⟨hy, hyord⟩ := mem_filter.1 hy
    obtain ⟨ha₁, ha₂, ha₃⟩ := hin a (mem_insert_self a _)
    obtain ⟨hy₁, hy₂, hy₃⟩ := hin y (mem_insert_of_mem hy)
    have hpy : p₃.Before a y ↔ p₁.Before a y :=
      (hp₃.before_iff_of_mem ha₃ hy₃ hy₂).trans (hp₂.before_iff_of_mem ha₂ hy₂ hy₁)
    have hqy : q₃.Before a y ↔ q₁.Before a y := by
      rw [← h₁.faces_eq] at hy₁
      rw [← h₂.faces_eq] at ha₂ hy₂
      rw [← h₃.faces_eq] at ha₃ hy₃
      exact (hq₃.before_iff_of_mem ha₃ hy₃ hy₂).trans (hq₂.before_iff_of_mem ha₂ hy₂ hy₁)
    rw [hpy, hqy] at hyord
    have haK : {a} ∈ p.faces := hex.mem
    rcases mem_insert.1 hy with rfl | hy
    · refine absurd (iff_of_true (hp₁.before_of_new ha₁ hy₁ haK fun hm => ?_)
        (hq₁.before_of_new (h₁.faces_eq.symm ▸ ha₁) (h₁.faces_eq.symm ▸ hy₁)
          (h.faces_eq.symm ▸ haK) (h.faces_eq.symm ▸ fun hm => ?_))) hyord <;>
        exact hw _ hm (mem_singleton_self y)
    obtain ⟨hyx, hyQ⟩ := mem_erase.1 (hbcd.symm ▸ hy)
    have hyK : {y} ∈ p.faces := hK.mem_of_subset
      ((hlink {a, y} (mem_insert_self a _)).2 ⟨by simp [insert_subset_iff, hyQ], hpair y haQ
        (by omega)⟩) (subset_insert _ _)
    refine mem_erase.2 ⟨hyx, mem_filter.2 ⟨hyQ, ?_⟩⟩
    rwa [hp₁.before_iff_of_mem ha₁ hy₁ hyK, hq₁.before_iff_of_mem (h₁.faces_eq.symm ▸ ha₁)
      (h₁.faces_eq.symm ▸ hy₁) (h.faces_eq.symm ▸ hyK)] at hyord

/-- **Every move inside keeps the quantity.** -/
theorem move_inside {p q : NamedTriangulation W ℕ} {A Q : Finset ℕ}
    {ε : p.T.Simplex (2 + 1) → ℤˣ} {ε' : q.T.Simplex (2 + 1) → ℤˣ} {D D' : ℕ → ℕ → G}
    (hex : p.IsExchangeOf q A Q) (hadm : Pachner.IsAdmissible (some (2 + 2)) p.faces A Q)
    (hbd : ∀ z, (∀ a ∈ A, p.coord z a ≠ 0) → p.T.toHomeomorph z ∉ I.boundary W)
    (hε : Manifold.IsFundamentalCycle o (p.T.signedChain ε))
    (hε' : Manifold.IsFundamentalCycle o (q.T.signedChain ε'))
    (hag : Agree A Q (push p.name (signedTuples p.T ε)) (push q.name (signedTuples q.T ε')))
    (hD : ∀ s ∈ p.faces, IsFlatOn D (s : Set ℕ)) (hD' : ∀ s ∈ q.faces, IsFlatOn D' (s : Set ℕ))
    (hage : ∀ a b, {a, b} ∈ p.faces → {a, b} ∈ q.faces → D' a b = D a b) :
    v q.T ε' (q.degrees D') = v p.T ε (p.degrees D) := by
  classical
  by_cases h1 : A.card = 1
  swap
  · exact hv.move p q A Q ε ε' D D' hex hadm (fun e => absurd e h1) hbd hε hε' hag hD hD' hage
  obtain ⟨a, rfl⟩ := card_eq_one.1 h1
  have hK := p.isFiniteComplex_faces
  -- the faces without the vertex carry the boundary
  set B : Set (Finset ℕ) := {t | t ∈ p.faces ∧ a ∉ t}
  have hBfin : Pachner.IsFiniteComplex B :=
    ⟨⟨hK.empty_mem, notMem_empty a⟩, fun hs hts =>
        ⟨hK.mem_of_subset hs.1 hts, fun h => hs.2 (hts h)⟩,
      hK.bounded.imp fun U hU t ht => hU t ht.1⟩
  have hB : {a} ∉ B := fun h => h.2 (mem_singleton_self a)
  have h₀ : IsTwin o B p p ε ε := IsTwin.refl hBfin (fun t ht => ht.1) (fun z hz => by
    obtain ⟨t, ht, hiff, h0, hsum⟩ := (p.inFaces_coord z).exists_support hK
    exact ⟨t, ⟨ht, fun hat => hbd z (fun x hx => mem_singleton.1 hx ▸ (hiff a).1 hat) hz⟩, h0,
      fun x hx => not_not.1 (mt (hiff x).2 hx), hsum⟩) hε
  -- the numbering with the vertex last
  obtain ⟨p', hp'⟩ := q.exists_exchange (hex.faces_eq.symm ▸ hex.exchange.symm hK)
  have hf : p'.faces = p.faces := by
    rw [hp'.faces_eq, hex.faces_eq, hex.exchange.exchange_exchange hK]
  have hco : Coincide p p' := fun z z' e => by
    obtain ⟨u, hu, huz⟩ := hex.apply_transfer z
    obtain ⟨u', hu', huz'⟩ := hp'.apply_transfer u
    rw [hu, Away.transfer_transfer hex.exchange hK (p.inFaces_coord z), e] at hu'
    rw [← p'.coord_injective hu', huz', huz]
  have hqK : ∀ {x}, x ≠ a → {x} ∈ p.faces → {x} ∈ q.faces := fun hx hm => hex.faces_eq.symm ▸
    ⟨fun hs => hx (mem_singleton.1 (hs (mem_singleton_self a))).symm, Or.inl hm⟩
  have hord : SameOrderOff p p' {e | a ∈ e} := by
    intro x y he hlt
    have hxa : x ≠ a := fun e => he (show a ∈ ({x, y} : Finset ℕ) from e ▸ mem_insert_self x _)
    have hya : y ≠ a := fun e => he
      (show a ∈ ({x, y} : Finset ℕ) from e ▸ mem_insert_of_mem (mem_singleton_self y))
    obtain ⟨hx, hy⟩ : {x} ∈ p.faces ∧ {y} ∈ p.faces := by
      obtain ⟨i, j, rfl, rfl, -⟩ := hlt
      exact ⟨singleton_mem_faces_iff.2 ⟨i, rfl⟩, singleton_mem_faces_iff.2 ⟨j, rfl⟩⟩
    refine hp'.before_of_before (singleton_mem_faces_iff.1 (hf.symm ▸ hx))
      (singleton_mem_faces_iff.1 (hf.symm ▸ hy)) ?_
    exact hex.before_of_before (singleton_mem_faces_iff.1 (hqK hxa hx))
      (singleton_mem_faces_iff.1 (hqK hya hy)) hlt
  have hor := h₀.isOrientation
  obtain ⟨η, hη, hpush⟩ := (hord.agreeOff (A := {a}) hf hco fun e he =>
    singleton_subset_iff.2 he).exists_signs (singleton_nonempty a) hε (hf.symm ▸ hor.mem_of_ne_zero)
    (hf.symm ▸ hor.natAbs_eq) hor.alternating (fun _ _ _ => rfl) (fun _ => rfl)
    (fun f hfa => hor.boundary f fun h => h.2 (hfa (mem_singleton_self a)))
    fun f hfa => hor.boundary f fun h => h.2 (hfa (mem_singleton_self a))
  have h : IsTwin o B p p' ε η :=
    ⟨hf, hco, hBfin, fun t ht => ht.1, h₀.boundary, hε, hη, DFunLike.coe_injective hpush⟩
  rw [← hv.eq_of_sameOrderOff hB h hex.exchange hadm hord hD]
  -- the move from it
  have hex' : p'.IsExchangeOf q {a} Q := by
    refine ⟨hf.symm ▸ hex.exchange, by rw [hf, hex.faces_eq], fun u => ?_,
      fun i j i' j' hi hj hlt => ?_, fun i i' j' hi hj => ?_⟩
    · obtain ⟨z, hz⟩ := p.exists_coord_eq (hf ▸ p'.inFaces_coord u)
      obtain ⟨z', hz', hzT⟩ := hex.apply_transfer z
      exact ⟨z', by rw [hz', hz], hzT.trans (hco z u hz)⟩
    · refine (q.before_iff i' j').1 ?_
      rw [← hi, ← hj]
      exact (hp'.before_iff_of_mem (singleton_mem_faces_iff.2 ⟨i, rfl⟩)
        (singleton_mem_faces_iff.2 ⟨j, rfl⟩) (singleton_mem_faces_iff.2 ⟨j', hj.symm⟩)).1
        ((p'.before_iff i j).2 hlt)
    · obtain ⟨k, hk⟩ := singleton_mem_faces_iff.1 (hf ▸ singleton_mem_faces_iff.2 ⟨i, rfl⟩)
      refine hex.lt_of_new k i' j' (hk.trans hi) fun l hl => ?_
      obtain ⟨l', hl'⟩ := singleton_mem_faces_iff.1 (hf.symm ▸ singleton_mem_faces_iff.2 ⟨l, rfl⟩)
      exact hj l' (hl'.trans hl)
  refine hv.move p' q {a} Q η ε' D D' hex' (hf.symm ▸ hadm) (fun _ x hx y hlt => ?_)
    (h.notMem_boundary hB).2 hη hε' (by rwa [← h.push_eq]) (hf.symm ▸ hD) hD'
    (hf.symm ▸ hage)
  obtain rfl := mem_singleton.1 hx
  obtain ⟨i, j, hi, hj, hij⟩ := id hlt
  have hne : y ≠ x := fun e => hij.ne (p'.name.injective (hi.trans (e.symm.trans hj.symm)))
  have hy : {y} ∈ p.faces := hf ▸ singleton_mem_faces_iff.2 ⟨j, hj⟩
  refine hlt.not_before (hp'.before_of_new (singleton_mem_faces_iff.2 ⟨j, hj⟩)
    (singleton_mem_faces_iff.2 ⟨i, hi⟩) (hqK hne hy) ?_)
  rw [hex.faces_eq]
  exact fun h => h.1 subset_rfl

end IsMoveInvariant

end DefectTQFT

end
