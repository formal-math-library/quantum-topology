/-
Punctures of a wall are joined by the pieces of the wall between them.
-/
import Canon.DefectTQFT.RTDefect.Data.Invariance
import Canon.Lemmas.Supplements.RTDefect.Punctured
import Canon.Lemmas.FurtherNotions.RTDefect.WallIntervals

/-!
# Joined punctures

The pieces of a wall join its punctures: if these are divided into two sets, neither of them empty,
then a piece leads from one set to the other.

## Main results

* `ComplementaryLemmas.RTDefect.exists_isJoined`: a piece between two sets of punctures.
-/

open CategoryTheory MonoidalCategory Finset DefectTQFT DefectTQFT.StratifiedComplex TensorCat
open DefectTQFT.RTDefect FurtherTheory FurtherTheory.RTDefect FurtherNotions.RTDefect

noncomputable section

universe v

namespace ComplementaryLemmas.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {d : SphereDrawing P E}

/-- The punctures at the ends of a piece of wall are joined. -/
theorem exists_isJoined_of_isPiece {q q' : Puncture d.marks} {l : List ℕ}
    (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l) (hn : 2 ≤ l.length)
    (h : l.head? = some (d.marks q.1)[q.2]) (h' : l.getLast? = some (d.marks q'.1)[q'.2]) :
    ∃ m m', IsJoined d.around d.sphere q q' m m' := by
  have key {q : Puncture d.marks} {l : List ℕ}
      (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l) (hn : 2 ≤ l.length)
      (h : l.head? = some (d.marks q.1)[q.2]) :
      ∃ (m : ℤ) (u : ℕ), (d.around q.1 q.2)[(m % (d.around q.1 q.2).length).toNat]? = some u ∧
        [(d.marks q.1)[q.2], u] <+: l := by
    match l, hn, hl, h with
    | v :: u :: l, _, hl, h =>
      have e : v = (d.marks q.1)[q.2] := Option.some.inj h
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1
        ((mem_ends_iff (d.isPuncture q.1 q.2) u).2 (e ▸ (List.isChain_cons_cons.1 hl.1).1))
      refine ⟨i, _, ?_, l, by rw [e]; rfl⟩
      rw [← Int.natCast_mod, Int.toNat_natCast, Nat.mod_eq_of_lt hi, List.getElem?_eq_getElem hi]
  obtain ⟨m, u, hu, hp⟩ := key hl hn h
  obtain ⟨m', u', hu', hp'⟩ := key (isPiece_reverse hl) (by simpa using hn) (by simpa using h')
  exact ⟨m, m', l, u, u', hu, hu', hl, hp, hp'⟩

/-- Of two sets of punctures of a wall, neither empty, two punctures are joined by a piece of the
wall. -/
theorem exists_isJoined (d : SphereDrawing P E) {t : Finset ℕ} {w : WallLabel P}
    (ht : d.sphere.label t = some ⟨2, w⟩) {A : Set (Puncture d.marks)} {q₀ q₁ : Puncture d.marks}
    (h₀ : IsOn d.sphere q₀ t) (h₀' : (d.strand q₀.1 q₀.2).isRight) (hq₀ : q₀ ∈ A)
    (h₁ : IsOn d.sphere q₁ t) (h₁' : (d.strand q₁.1 q₁.2).isRight) (hq₁ : q₁ ∉ A) :
    ∃ q ∈ A, ∃ q' ∉ A, (IsOn d.sphere q t ∧ (d.strand q.1 q.2).isRight) ∧
      (IsOn d.sphere q' t ∧ (d.strand q'.1 q'.2).isRight) ∧
      ∃ m m', IsJoined d.around d.sphere q q' m m' := by
  by_contra! H
  obtain ⟨T, hT, hT'⟩ := d.mem_defectSpheres
  have hS := isModelledAt_of_isDefectSphere hT hT'
  have hF := frontier_of_isModelledAt (higherData P E).exists_isDefectSphere d.sphere hS
  let M : Set ℕ := {v | ∃ b, v ∈ d.marks b}
  let p (q : Puncture d.marks) : ℕ := (d.marks q.1)[q.2]
  have hp (q : Puncture d.marks) : p q ∈ M := ⟨q.1, List.getElem_mem _⟩
  let R (u v : ℕ) : Prop := d.sphere.label {v} = d.sphere.label t ∧
    d.sphere.label {u, v} = d.sphere.label t
  let B (v : ℕ) : Prop := ∃ q ∈ A, (IsOn d.sphere q t ∧ (d.strand q.1 q.2).isRight) ∧
    ∃ l, IsPiece d.sphere M l ∧ l.head? = some (p q) ∧ v ∈ l
  have hB {q : Puncture d.marks} (hq : IsOn d.sphere q t ∧ (d.strand q.1 q.2).isRight)
      (h : B (p q)) : q ∈ A := by
    obtain ⟨q', hA, hq', l, hl, hl', hm⟩ := h
    by_contra hqA
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 hm
    have hi₀ : i ≠ 0 := by
      rintro rfl
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi, e] at hl'
      exact hqA (Supplements.injective_getElem d.nodup_marks (Option.some.inj hl') ▸ hA)
    have hi' := ((hl.2.2 i hi).1 (e ▸ hp q)).resolve_left hi₀
    obtain ⟨m, m', h⟩ := exists_isJoined_of_isPiece hl (by omega) hl' (q' := q) (by
      rw [List.getLast?_eq_getElem?, ← hi', Nat.add_sub_cancel, List.getElem?_eq_getElem hi, e])
    exact H q' hA q hqA hq' hq m m' h
  have step {u v : ℕ} (hu : d.sphere.label {u} = some ⟨2, w⟩)
      (huv : d.sphere.label {u, v} = some ⟨2, w⟩) (h : ∃ v ∈ t, Relation.ReflTransGen R u v)
      (hBu : B u) : B v := by
    rcases eq_or_ne u v with rfl | hne
    · exact hBu
    by_cases hM : u ∈ M
    · obtain ⟨b, hb⟩ := id hM
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
      have hq : IsOn d.sphere ⟨b, i, hi⟩ t ∧ (d.strand b ⟨i, hi⟩).isRight := by
        refine ⟨h, ?_⟩
        have h' := (d.isPuncture b ⟨i, hi⟩).label_point
        cases hx : d.strand b ⟨i, hi⟩ with
        | inl x =>
          rw [hx] at h'
          exact absurd (congrArg (fun z : Σ i, rtLabels P E PEmpty.{v + 2} i => (z.1 : ℕ))
            (Option.some.inj (h'.1.symm.trans hu))) (by norm_num)
        | inr _ => rfl
      obtain ⟨_, hl, l, rfl⟩ := exists_isPiece d hM ⟨hne, w, huv⟩
      exact ⟨⟨b, i, hi⟩, hB hq hBu, hq, _, hl, rfl, by simp⟩
    · obtain ⟨q, hA, hq, l, hl, hl', hm⟩ := hBu
      refine ⟨q, hA, hq, l, hl, hl', ?_⟩
      rcases infix_or_infix_of_isWallEdge hl hm hM ⟨hne, w, huv⟩ with h | h <;>
        exact h.subset (by simp)
  have path {a b : ℕ} (hb : b ∈ t) (ha : d.sphere.label {a} = some ⟨2, w⟩)
      (h : Relation.ReflTransGen R a b) : d.sphere.label {b} = some ⟨2, w⟩ ∧ (B a ↔ B b) := by
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨ha, .rfl⟩
    | @head a c h h' ih =>
      have hc := h.1.trans ht
      have hac := h.2.trans ht
      exact ⟨(ih hc).1, fun hB => (ih hc).2.1 (step ha hac ⟨b, hb, h'.head h⟩ hB),
        fun hB => step hc (pair_comm a c ▸ hac) ⟨b, hb, h'⟩ ((ih hc).2.2 hB)⟩
  have hw {s : Finset ℕ} (hs : d.sphere.label s = some ⟨2, w⟩) {a : ℕ} (ha : a ∈ s)
      {w' : WallLabel P} (h : d.sphere.label {a} = some ⟨2, w'⟩) :
      d.sphere.label {a} = some ⟨2, w⟩ :=
    (hF hs (singleton_subset_iff.2 ha) h).elim (fun e => h.trans (congrArg some e))
      fun h => (lt_irrefl _ h).elim
  have hl {q : Puncture d.marks} (hq : IsOn d.sphere q t) (hq' : (d.strand q.1 q.2).isRight) :
      d.sphere.label {p q} = some ⟨2, w⟩ := by
    obtain ⟨y, hy⟩ := Sum.isRight_iff.1 hq'
    have h := (d.isPuncture q.1 q.2).label_point
    rw [hy] at h
    obtain ⟨v, hv, hv'⟩ := hq
    rcases hv'.cases_head with rfl | ⟨c, hc, -⟩
    · exact hw ht hv h.1
    · exact hw (hc.2.trans ht) (by simp [p]) h.1
  obtain ⟨v₀, hv₀, h₀₀⟩ := id h₀
  obtain ⟨v₁, hv₁, h₁₁⟩ := id h₁
  obtain ⟨l₀, hb₀⟩ := path hv₀ (hl h₀ h₀') h₀₀
  obtain ⟨l₁, hb₁⟩ := path hv₁ (hl h₁ h₁') h₁₁
  refine hq₁ (hB ⟨h₁, h₁'⟩ (hb₁.2 (step l₀ ?_ ⟨v₀, hv₀, .refl⟩ (hb₀.1 ?_))))
  · have hs : {v₀, v₁} ⊆ t := insert_subset hv₀ (singleton_subset_iff.2 hv₁)
    obtain ⟨⟨i, x⟩, hx⟩ := Option.isSome_iff_exists.1 (d.sphere.isSome_of_subset
      (by rw [ht]; rfl) hs (by simp))
    refine (hF ht hs hx).elim (fun e => hx.trans (congrArg some e)) fun h => ?_
    rcases hF hx (by simp) l₀ with e | h'
    · exact absurd (congrArg Sigma.fst e ▸ h) (lt_irrefl _)
    · exact absurd (h.trans h') (lt_irrefl _)
  · obtain ⟨a, b, -, ha, -⟩ := exists_wallEdges hS (hl h₀ h₀')
    obtain ⟨_, hl, l, rfl⟩ := exists_isPiece d (hp q₀) ((ha a).2 (.inl rfl))
    exact ⟨q₀, hq₀, ⟨h₀, h₀'⟩, _, hl, rfl, List.mem_cons_self⟩

end ComplementaryLemmas.RTDefect

end
