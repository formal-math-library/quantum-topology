/-
The tail of a cyclic triangle that can be moved.
-/
import Canon.FoamCategories.Ball.Proofs.Insertions.SwitchedArcs
import Canon.FoamCategories.Ball.Proofs.Insertions.Tuckable

/-!
# The tail of a cyclic triangle

One arc of a cyclic triangle runs under the next and over the third, at two different places.  Its
tail towards the first of these meets nothing else, and the next arc meets nothing between that
crossing and one of its ends.

## Main definitions

* `Canon.Link.IsTriangleTail`: the tail and the piece of the next arc.

## Main results

* `Canon.Link.CyclicArcs.exists_isTriangleTail`.
-/

noncomputable section

open Set

namespace Canon.Link

variable {L : Link} {c : ℝ × ℝ} {r : ℝ} {m : ℕ}

/-- The arc `j₀` runs at `t₀` under the arc `j₁` at `t₁`; this is the only double point of the
tail of `j₀` beyond `t` towards `e` and of the piece of `j₁` from `t₁` on towards `e₁`; no arc
crosses itself, and the points off the tail are ranked. -/
structure IsTriangleTail (L : Link) (comp : Fin m → Fin L.numComponents) (lo hi : Fin m → ℝ)
    (j₀ j₁ : Fin m) (t₀ t₁ t : ℝ) (e e₁ : Bool) : Prop where
  ne : j₀ ≠ j₁
  mem₀ : t₀ ∈ Ioo (lo j₀) (hi j₀)
  mem₁ : t₁ ∈ Ioo (lo j₁) (hi j₁)
  mem : t ∈ Ioo (lo j₀) (hi j₀)
  beyond : tailSign e * t < tailSign e * t₀
  meet : L.shadow (comp j₀) t₀ = L.shadow (comp j₁) t₁
  lower : L.curve (comp j₀) t₀ 2 < L.curve (comp j₁) t₁ 2
  simple : ∀ j, InjOn (L.shadow (comp j)) (Icc (lo j) (hi j))
  tail_cross : ∀ s ∈ tailParams (lo j₀) (hi j₀) t e, ∀ j, ∀ u ∈ Icc (lo j) (hi j),
    L.shadow (comp j₀) s = L.shadow (comp j) u → ¬ (j₀ = j ∧ s = u) →
      s = t₀ ∧ j = j₁ ∧ u = t₁
  piece_cross : ∀ s ∈ Icc (lo j₁) (hi j₁), tailSign e₁ * t₁ ≤ tailSign e₁ * s →
    ∀ j, ∀ u ∈ Icc (lo j) (hi j),
      L.shadow (comp j₁) s = L.shadow (comp j) u → ¬ (j₁ = j ∧ s = u) →
        s = t₁ ∧ j = j₀ ∧ u = t₀
  exists_rank : ∃ rk : Fin m → ℕ, ∀ j j', ∀ s ∈ Icc (lo j) (hi j), ∀ u ∈ Icc (lo j') (hi j'),
    ¬ (j = j₀ ∧ s ∈ tailParams (lo j₀) (hi j₀) t e) →
    ¬ (j' = j₀ ∧ u ∈ tailParams (lo j₀) (hi j₀) t e) →
      L.shadow (comp j) s = L.shadow (comp j') u →
        L.curve (comp j) s 2 < L.curve (comp j') u 2 → rk j < rk j'

/-- Three points over one place have not three different heights. -/
private theorem IsGeneric.false_of_chain (hL : L.IsGeneric) {i j l : Fin L.numComponents}
    {s u w : ℝ} (h₁ : L.shadow i s = L.shadow j u) (h₂ : L.shadow i s = L.shadow l w)
    (z₁ : L.curve i s 2 < L.curve j u 2) (z₂ : L.curve j u 2 < L.curve l w 2) : False := by
  rcases hL.sameParam_or (p := (i, s)) (q := (j, u)) (r := (l, w)) h₁ h₂ with h | h | h
  · have e : L.curve i s 2 = L.curve j u 2 := (congrArg (· 2) (L.curve_eq_of_sameParam h)).symm
    linarith
  · have e : L.curve i s 2 = L.curve l w 2 := (congrArg (· 2) (L.curve_eq_of_sameParam h)).symm
    linarith
  · have e : L.curve j u 2 = L.curve l w 2 := (congrArg (· 2) (L.curve_eq_of_sameParam h)).symm
    linarith

/-- **A cyclic triangle has a tail.** -/
theorem CyclicArcs.exists_isTriangleTail (hL : L.IsGeneric) (A : L.CyclicArcs c r m) :
    ∃ j₀ j₁ t₀ t₁ t e e₁, L.IsTriangleTail A.comp A.lo A.hi j₀ j₁ t₀ t₁ t e e₁ := by
  choose P hP huniq using A.existsUnique_crossing
  have hne : ∀ v : Fin 3, A.side v ≠ A.side (v + 1) := fun v h =>
    (by decide : ∀ v : Fin 3, v ≠ v + 1) v (A.side_injective h)
  -- distinct points over one place are one of the three crossings
  have key : ∀ j j', ∀ s ∈ Icc (A.lo j) (A.hi j), ∀ u ∈ Icc (A.lo j') (A.hi j'),
      L.shadow (A.comp j) s = L.shadow (A.comp j') u → ¬ (j = j' ∧ s = u) → ∃ v,
        (j = A.side v ∧ s = (P v).1 ∧ j' = A.side (v + 1) ∧ u = (P v).2 ∧
          L.curve (A.comp j) s 2 < L.curve (A.comp j') u 2) ∨
        (j' = A.side v ∧ u = (P v).1 ∧ j = A.side (v + 1) ∧ s = (P v).2 ∧
          L.curve (A.comp j') u 2 < L.curve (A.comp j) s 2) := by
    intro j j' s hs u hu he hd
    obtain ⟨v, ⟨rfl, rfl, hz⟩ | ⟨rfl, rfl, hz⟩⟩ := (A.eq_or_crossing hs hu he).resolve_left hd
    · have := huniq v (s, u) ⟨hs, hu, he, hz⟩
      exact ⟨v, .inl ⟨rfl, congrArg Prod.fst this, rfl, congrArg Prod.snd this, hz⟩⟩
    · have := huniq v (u, s) ⟨hu, hs, he.symm, hz⟩
      exact ⟨v, .inr ⟨rfl, congrArg Prod.fst this, rfl, congrArg Prod.snd this, hz⟩⟩
  have inner : ∀ {j : Fin m} {s : ℝ}, s ∈ Icc (A.lo j) (A.hi j) →
      (∃ i u, L.shadow (A.comp j) s = L.shadow i u ∧ L.curve (A.comp j) s 2 ≠ L.curve i u 2) →
        s ∈ Ioo (A.lo j) (A.hi j) := by
    rintro j s hs ⟨i, u, he, hz⟩
    have hend : ∀ x ∈ ({A.lo j, A.hi j} : Set ℝ), s ≠ x := fun x hx h =>
      hz (congrArg (· 2) ((A.rim (A.comp j) s (h ▸ A.isRimArcs.rim j x hx)).2 i u he))
    exact ⟨hs.1.lt_of_ne (hend _ (mem_insert _ _)).symm,
      hs.2.lt_of_ne (hend _ (mem_insert_of_mem _ rfl))⟩
  obtain ⟨hA, hB, heAB, hzAB⟩ := hP 0
  obtain ⟨hC, hA', heCA, hzCA⟩ := hP 2
  obtain ⟨hB', hC', heBC, hzBC⟩ := hP 1
  change (P 0).2 ∈ Icc (A.lo (A.side 1)) (A.hi (A.side 1)) at hB
  change L.shadow _ _ = L.shadow (A.comp (A.side 1)) (P 0).2 at heAB
  change L.curve _ _ 2 < L.curve (A.comp (A.side 1)) (P 0).2 2 at hzAB
  change (P 2).2 ∈ Icc (A.lo (A.side 0)) (A.hi (A.side 0)) at hA'
  change L.shadow _ _ = L.shadow (A.comp (A.side 0)) (P 2).2 at heCA
  change L.curve _ _ 2 < L.curve (A.comp (A.side 0)) (P 2).2 2 at hzCA
  set tA := (P 0).1 with htA
  set tB := (P 0).2 with htB
  set qB := (P 1).1 with hqB
  set tC := (P 2).2 with htC
  have hAC : tA ≠ tC := fun h => by
    rw [← h] at heCA hzCA
    exact hL.false_of_chain heCA (heCA.trans heAB) hzCA hzAB
  have hBq : tB ≠ qB := fun h => by
    rw [← h] at heBC hzBC
    exact hL.false_of_chain heAB (heAB.trans heBC) hzAB hzBC
  have hA0 : tA ∈ Ioo (A.lo (A.side 0)) (A.hi (A.side 0)) :=
    inner hA ⟨_, _, heAB, hzAB.ne⟩
  have hA1 : tC ∈ Ioo (A.lo (A.side 0)) (A.hi (A.side 0)) :=
    inner hA' ⟨_, _, heCA.symm, hzCA.ne'⟩
  set e := decide (tC < tA) with he
  set e₁ := decide (qB < tB) with he₁
  set t := (tA + tC) / 2 with ht
  have hbey : tailSign e * t < tailSign e * tA ∧ ¬ tailSign e * t < tailSign e * tC := by
    rcases lt_or_gt_of_ne hAC with h | h
    · simp only [he, tailSign, ht, h.not_gt, decide_false, Bool.false_eq_true, if_false]
      constructor <;> linarith
    · simp only [he, tailSign, ht, h, decide_true, if_true]
      constructor <;> linarith
  have hpiece : ¬ tailSign e₁ * tB ≤ tailSign e₁ * qB := by
    rcases lt_or_gt_of_ne hBq with h | h
    · simp only [he₁, tailSign, h.not_gt, decide_false, Bool.false_eq_true, if_false]
      linarith
    · simp only [he₁, tailSign, h, decide_true, if_true]
      linarith
  have htI : t ∈ Ioo (A.lo (A.side 0)) (A.hi (A.side 0)) := by
    rw [ht]
    constructor <;> linarith [hA0.1, hA0.2, hA1.1, hA1.2]
  refine ⟨A.side 0, A.side 1, tA, tB, t, e, e₁, hne 0, hA0,
    inner hB ⟨_, _, heAB.symm, hzAB.ne'⟩, htI, hbey.1, heAB, hzAB, fun j s hs u hu h => ?_,
    fun s hs j u hu h hd => ?_, fun s hs hge j u hu h hd => ?_,
    fun j => if j = A.side 0 then 2 else if j = A.side 2 then 1 else 0,
    fun j j' s hs u hu hnt hnt' h hz => ?_⟩
  · by_contra hsu
    obtain ⟨v, ⟨e₂, -, e₃, -⟩ | ⟨e₂, -, e₃, -⟩⟩ := key j j s hs u hu h fun h' => hsu h'.2 <;>
      exact hne v (e₂.symm.trans e₃)
  · obtain ⟨v, ⟨e₂, rfl, e₃, rfl, -⟩ | ⟨e₂, rfl, e₃, rfl, -⟩⟩ := key _ j s hs.1 u hu h hd
    · obtain rfl := A.side_injective e₂
      exact ⟨rfl, e₃, rfl⟩
    · obtain rfl : v = 2 := (by decide : ∀ v : Fin 3, 0 = v + 1 → v = 2) v (A.side_injective e₃)
      exact absurd hs.2 hbey.2
  · obtain ⟨v, ⟨e₂, rfl, e₃, rfl, -⟩ | ⟨e₂, rfl, e₃, rfl, -⟩⟩ := key _ j s hs u hu h hd
    · obtain rfl := A.side_injective e₂
      exact absurd hge hpiece
    · obtain rfl : v = 0 := (by decide : ∀ v : Fin 3, 1 = v + 1 → v = 0) v (A.side_injective e₃)
      exact ⟨rfl, e₂, rfl⟩
  · obtain ⟨v, ⟨rfl, rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, rfl, hz'⟩⟩ :=
      key j j' s hs u hu h fun h' => by obtain ⟨rfl, rfl⟩ := h'; exact lt_irrefl _ hz
    · fin_cases v
      · exact absurd ⟨rfl, Ioo_subset_Icc_self hA0, hbey.1⟩ hnt
      · simp [A.side_injective.eq_iff]
      · simp [A.side_injective.eq_iff]
    · exact absurd hz hz'.not_gt

end Canon.Link

end
