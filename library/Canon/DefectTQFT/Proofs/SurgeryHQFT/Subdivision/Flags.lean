/-
Two rounds of stages give a system with numbered vertices.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Stage

/-!
# Flags of a glued system

The stages at the third, second and first position give a system whose faces keep their position
along the gluing.  A second round gives one tetrahedron for each old one and each flag of its
faces, and its vertices can then be numbered so that a tetrahedron is known by its vertices.

## Main definitions

* `DefectTQFT.TetraSystem.flagRemoved`, `DefectTQFT.TetraSystem.flagFlip`: the flags of a
  tetrahedron.
* `DefectTQFT.TetraSystem.IsVertexNumbering`: numbers of the vertices that tell the points apart.

## Main results

* `DefectTQFT.TetraSystem.exists_colouring`: a system with faces that keep their position.
* `DefectTQFT.TetraSystem.exists_vertexNumbering`: a system with numbered vertices.
-/

open Function Set
open Relation (EqvGen)

noncomputable section

namespace DefectTQFT.TetraSystem

variable {W : Type} [TopologicalSpace W] {B : Set W} {Φ : TetraSystem W B → Prop}

theorem place_succAbove_snd (k : Fin 4) (l : Fin 3) :
    place k.castSucc (k.succAbove l).castSucc = l.castSucc := by
  revert k l
  decide

theorem place_succAbove_fst (k : Fin 4) (l : Fin 3) :
    place (k.succAbove l).castSucc k.castSucc = (l.predAbove k).castSucc := by
  revert k l
  decide

/-- One stage lets one position more keep itself. -/
theorem exists_samePosition (hB₀ : B = ∅) {T : TetraSystem W B} {d : Fin 4} (hd : 1 ≤ d)
    (hmove : ∀ P, Fin.last 4 ∈ P → P ⊆ ({2, 3, 4} : Finset (Fin 5)) → HasMove Φ P) (hΦ : Φ T)
    (h : ∀ j, d < j → ∀ c, ∃ c', T.mate (c, j) = some (c', j)) :
    ∃ T' : TetraSystem W B, Φ T' ∧ ∀ j, d ≤ j → ∀ c, ∃ c', T'.mate (c, j) = some (c', j) := by
  choose nb₀ hnb₀ using fun j c => T.exists_mate hB₀ (c, j)
  have hnb : ∀ j, d < j → ∀ c, T.mate (c, j) = some ((nb₀ j c).1, j) := fun j hj c => by
    obtain ⟨c', hc'⟩ := h j hj c
    have := (hnb₀ j c).symm.trans hc'
    rw [hc', Option.some_injective _ this]
  obtain ⟨T', e, hΦ', hbij, h₁, -, h₃⟩ :=
    exists_stage (nb := fun j c => (nb₀ j c).1) hnb hd hmove hΦ
  refine ⟨T', hΦ', fun j hj t => ?_⟩
  obtain ⟨⟨c, k⟩, hk, rfl⟩ := hbij.surjOn (mem_univ t)
  induction j using Fin.lastCases with
  | last => exact ⟨_, h₁ (c, k) (nb₀ k c) (hnb₀ k c) hk⟩
  | cast l =>
    have key : ∀ d k : Fin 4, ∀ l : Fin 3, k ≤ d → d ≤ l.castSucc → d < k.succAbove l := by decide
    refine ⟨e (nb₀ (k.succAbove l) c).1 k, ?_⟩
    have := h₃ c k (k.succAbove l) hk (key d k l hk hj)
    rwa [place_succAbove_snd] at this

/-- **A system whose faces keep their position along the gluing.** -/
theorem exists_colouring (hB₀ : B = ∅) {T : TetraSystem W B}
    (hmove : ∀ P, Fin.last 4 ∈ P → P ⊆ ({2, 3, 4} : Finset (Fin 5)) → HasMove Φ P) (hΦ : Φ T) :
    ∃ (T' : TetraSystem W B) (σ : Fin 4 → Fin T'.card → Fin T'.card), Φ T' ∧
      ∀ j c, T'.mate (c, j) = some (σ j c, j) := by
  obtain ⟨T₁, hΦ₁, h₁⟩ := exists_samePosition hB₀ (d := 3) (by decide) hmove hΦ
    fun j hj => absurd (Fin.le_last j) hj.not_ge
  obtain ⟨T₂, hΦ₂, h₂⟩ := exists_samePosition hB₀ (d := 2) (by decide) hmove hΦ₁
    fun j hj => h₁ j (by revert hj; revert j; decide)
  obtain ⟨T₃, hΦ₃, h₃⟩ := exists_samePosition hB₀ (d := 1) (by decide) hmove hΦ₂
    fun j hj => h₂ j (by revert hj; revert j; decide)
  have hall : ∀ j c, ∃ c', T₃.mate (c, j) = some (c', j) := by
    intro j c
    obtain ⟨⟨c', b⟩, hb⟩ := T₃.exists_mate hB₀ (c, j)
    suffices b = j from ⟨c', this ▸ hb⟩
    by_contra hne
    rcases (by omega : 1 ≤ (j : ℕ) ∨ 1 ≤ (b : ℕ) ∨ (j : ℕ) = b) with hj | hj | hj
    · obtain ⟨c'', hc''⟩ := h₃ j (Fin.le_def.2 hj) c
      exact hne (Prod.ext_iff.1 (Option.some_injective _ (hb.symm.trans hc''))).2
    · obtain ⟨c'', hc''⟩ := h₃ b (Fin.le_def.2 hj) c'
      rw [T₃.mate_symm _ _ hb] at hc''
      exact hne (Prod.ext_iff.1 (Option.some_injective _ hc'')).2.symm
    · exact hne (Fin.ext hj.symm)
  choose σ hσ using hall
  exact ⟨T₃, σ, hΦ₃, hσ⟩

/-- A flag of a tetrahedron: a face, an edge of it and an end of that, each named by its place. -/
abbrev Flag : Type :=
  Fin 4 × Fin 3 × Fin 2

/-- The places left out by the member of a flag at a position: the end, the tetrahedron, the face
and the edge. -/
def flagRemoved (x : Flag) : Fin 4 → Finset (Fin 4) :=
  ![{x.1, x.1.succAbove x.2.1, x.1.succAbove (x.2.1.succAbove x.2.2)}, ∅, {x.1},
    {x.1, x.1.succAbove x.2.1}]

/-- The flag that differs only at a position. -/
def flagFlip (x : Flag) : Fin 4 → Flag :=
  ![(x.1, x.2.1, x.2.2.rev), x, (x.1.succAbove x.2.1, x.2.1.predAbove x.1, x.2.2),
    (x.1, x.2.1.succAbove x.2.2, x.2.2.predAbove x.2.1)]

theorem flagRemoved_flip (x : Flag) {p q : Fin 4} (h : q ≠ p) :
    flagRemoved (flagFlip x p) q = flagRemoved x q := by
  obtain ⟨i, l, m⟩ := x
  have h₁ : ∀ (i : Fin 4) (l : Fin 3) (m : Fin 2),
      (i.succAbove l).succAbove (l.predAbove i) = i ∧
        (i.succAbove l).succAbove ((l.predAbove i).succAbove m) =
          i.succAbove (l.succAbove m) ∧
        (l.succAbove m).succAbove (m.predAbove l) = l := by decide
  obtain ⟨e₁, e₂, e₃⟩ := h₁ i l m
  clear h₁
  fin_cases p <;> fin_cases q <;>
    simp_all [flagRemoved, flagFlip, Finset.ext_iff, or_comm, or_left_comm]

theorem fst_mem_flagRemoved (x : Flag) {p : Fin 4} (h : p ≠ 1) : x.1 ∈ flagRemoved x p := by
  revert h
  revert x p
  decide +kernel

/-- The inversions of a flag. -/
def flagHeight (x : Flag) : ℕ :=
  x.1 + x.2.1 + x.2.2

set_option synthInstance.maxSize 4000 in
/-- Flags that agree on some positions and cannot fall elsewhere are equal. -/
theorem eq_of_flagHeight_le (L : Finset (Fin 4)) (x x' : Flag)
    (hx : ∀ p, p ≠ 1 → p ∉ L → flagHeight x ≤ flagHeight (flagFlip x p))
    (hx' : ∀ p, p ≠ 1 → p ∉ L → flagHeight x' ≤ flagHeight (flagFlip x' p))
    (h : ∀ p ∈ L, flagRemoved x p = flagRemoved x' p) : x = x' := by
  -- one test for each of the three positions that leave something out
  have key : ∀ (a b c : Bool) (x : Flag),
      (a = false → flagHeight x ≤ flagHeight (flagFlip x 2)) →
      (b = false → flagHeight x ≤ flagHeight (flagFlip x 3)) →
      (c = false → flagHeight x ≤ flagHeight (flagFlip x 0)) →
      ∀ x' : Flag, (a = true → x.1 = x'.1) →
      (b = true → ∀ j, (j = x.1 ∨ j = x.1.succAbove x.2.1) ↔
        (j = x'.1 ∨ j = x'.1.succAbove x'.2.1)) →
      (c = true → ∀ j, (j = x.1 ∨ j = x.1.succAbove x.2.1 ∨
          j = x.1.succAbove (x.2.1.succAbove x.2.2)) ↔
        (j = x'.1 ∨ j = x'.1.succAbove x'.2.1 ∨
          j = x'.1.succAbove (x'.2.1.succAbove x'.2.2))) →
      (a = false → flagHeight x' ≤ flagHeight (flagFlip x' 2)) →
      (b = false → flagHeight x' ≤ flagHeight (flagFlip x' 3)) →
      (c = false → flagHeight x' ≤ flagHeight (flagFlip x' 0)) → x = x' := by
    decide +kernel
  refine key (decide (2 ∈ L)) (decide (3 ∈ L)) (decide (0 ∈ L)) x
    (fun e => hx 2 (by decide) (by simpa using e)) (fun e => hx 3 (by decide) (by simpa using e))
    (fun e => hx 0 (by decide) (by simpa using e)) x' (fun e => ?_) (fun e j => ?_) (fun e j => ?_)
    (fun e => hx' 2 (by decide) (by simpa using e))
    (fun e => hx' 3 (by decide) (by simpa using e))
    (fun e => hx' 0 (by decide) (by simpa using e))
  · simpa [flagRemoved] using h 2 (by simpa using e)
  · simpa [flagRemoved] using Finset.ext_iff.1 (h 3 (by simpa using e)) j
  · simpa [flagRemoved] using Finset.ext_iff.1 (h 0 (by simpa using e)) j

/-- A place left out throughout may come first. -/
theorem exists_flag_fst (L : Finset (Fin 4)) (x : Flag) (j : Fin 4)
    (h : ∀ p ∈ L, j ∈ flagRemoved x p) :
    ∃ x' : Flag, x'.1 = j ∧ ∀ p ∈ L, flagRemoved x' p = flagRemoved x p := by
  rcases eq_or_ne j x.1 with rfl | h₁
  · exact ⟨x, rfl, fun p _ => rfl⟩
  have h2 : (2 : Fin 4) ∉ L := fun hp => h₁ (by simpa [flagRemoved] using h 2 hp)
  have out : ∀ {y p q}, q ∈ L → p ∉ L → flagRemoved (flagFlip y p) q = flagRemoved y q :=
    fun {y p q} hq hp => flagRemoved_flip y fun e : q = p => hp (e ▸ hq)
  rcases eq_or_ne j (x.1.succAbove x.2.1) with rfl | h₃
  · exact ⟨flagFlip x 2, rfl, fun p hp => out hp h2⟩
  have h3 : (3 : Fin 4) ∉ L := fun hp => by
    simpa [flagRemoved, h₁, h₃] using h 3 hp
  rcases eq_or_ne j (x.1.succAbove (x.2.1.succAbove x.2.2)) with rfl | h₀
  · exact ⟨flagFlip (flagFlip x 3) 2, rfl, fun p hp => (out hp h2).trans (out hp h3)⟩
  refine ⟨(j, 0, 0), rfl, fun p hp => absurd (h p hp) ?_⟩
  fin_cases p <;> simp [flagRemoved, h₁, h₃, h₀]

/-- The members of a flag form a chain. -/
theorem exists_flag_least (L : Finset (Fin 4)) (x : Flag) (hL : L.Nonempty) :
    ∃ p ∈ L, ∀ q ∈ L, flagRemoved x p ⊆ flagRemoved x q := by
  have mono : ∀ p q : Fin 4, p + 3 ≤ q + 3 → flagRemoved x p ⊆ flagRemoved x q := by
    intro p q hpq
    fin_cases p <;> fin_cases q <;> first
      | exact absurd hpq (by decide)
      | simp [flagRemoved, Finset.insert_subset_iff]
  obtain ⟨p, hp, hmin⟩ := L.exists_min_image (· + 3) hL
  exact ⟨p, hp, fun q hq => mono p q (hmin q hq)⟩

/-- **The second round**: one tetrahedron for each old one and each flag. -/
theorem exists_flags {T : TetraSystem W B} {σ : Fin 4 → Fin T.card → Fin T.card}
    (hσ : ∀ j c, T.mate (c, j) = some (σ j c, j))
    (hmove : ∀ P, Fin.last 4 ∈ P → P ⊆ ({2, 3, 4} : Finset (Fin 5)) → HasMove Φ P) (hΦ : Φ T) :
    ∃ (T' : TetraSystem W B) (e : Fin T.card × Flag ≃ Fin T'.card), Φ T' ∧ ∀ c x p,
      T'.mate (e (c, x), p) =
        some (e (if p = 1 then σ x.1 c else c, flagFlip x p), p) := by
  have equiv : ∀ {n m q : ℕ} {d : Fin 4} (hq : q ≤ 4) (f : Fin n → Fin 4 → Fin m),
      BijOn (fun x : Fin n × Fin 4 => f x.1 x.2) {x : Fin n × Fin 4 | x.2 ≤ d} univ →
        (d : ℕ) + 1 = q →
        Bijective fun x : Fin n × Fin q => f x.1 (x.2.castLE hq) := by
    intro n m q d hq f hf hdq
    have hm : ∀ z : Fin q, z.castLE hq ≤ d := fun z => Fin.le_iff_val_le_val.2
      (Nat.lt_succ_iff.1 (z.isLt.trans_eq hdq.symm))
    refine ⟨fun x y e => ?_, fun t => ?_⟩
    · have := hf.injOn (x₁ := (x.1, x.2.castLE hq)) (x₂ := (y.1, y.2.castLE hq))
        (hm x.2) (hm y.2) e
      exact Prod.ext (Prod.ext_iff.1 this).1 (Fin.castLE_injective hq (Prod.ext_iff.1 this).2)
    · obtain ⟨⟨c, k⟩, hk, rfl⟩ := hf.surjOn (mem_univ t)
      have hk' : (k : ℕ) ≤ d := hk
      exact ⟨(c, ⟨k, by omega⟩), rfl⟩
  -- cones on the faces
  obtain ⟨T₁, e₁, hΦ₁, hbij₁, F₁, G₁, -⟩ :=
    exists_stage (fun j (_ : (3 : Fin 4) < j) c => hσ j c) (by decide) hmove hΦ
  let E₁ : Fin T.card × Fin 4 ≃ Fin T₁.card :=
    Equiv.ofBijective _ (equiv le_rfl e₁ hbij₁ rfl)
  have top₁ : ∀ c k, T₁.mate (E₁ (c, k), 3) = some (E₁ (σ k c, k), 3) := fun c k =>
    F₁ (c, k) (σ k c, k) (hσ k c) (Fin.le_last k)
  have low₁ : ∀ c k (l : Fin 3), T₁.mate (E₁ (c, k), l.castSucc) =
      some (E₁ (c, k.succAbove l), (l.predAbove k).castSucc) := fun c k l => by
    have := G₁ c k (k.succAbove l) (Fin.le_last _) (Fin.le_last _) (Fin.succAbove_ne k l).symm
    rwa [place_succAbove_snd, place_succAbove_fst] at this
  -- cones on their edges
  let nb₁ : Fin 4 → Fin T₁.card → Fin T₁.card := fun _ t =>
    E₁ (σ (E₁.symm t).2 (E₁.symm t).1, (E₁.symm t).2)
  obtain ⟨T₂, e₂, hΦ₂, hbij₂, F₂, G₂, H₂⟩ :=
    exists_stage (nb := nb₁) (d := 2) (fun j hj t => by
      obtain ⟨⟨c, k⟩, rfl⟩ := E₁.surjective t
      obtain rfl : j = 3 := by revert hj; revert j; decide
      simpa [nb₁] using top₁ c k) (by decide) hmove hΦ₁
  let E₂ : Fin T₁.card × Fin 3 ≃ Fin T₂.card :=
    Equiv.ofBijective _ (equiv (by decide) e₂ hbij₂ rfl)
  have top₂ : ∀ c k (l : Fin 3), T₂.mate (E₂ (E₁ (c, k), l), 3) =
      some (E₂ (E₁ (c, k.succAbove l), l.predAbove k), 3) := fun c k l =>
    F₂ (_, l.castSucc) (_, (l.predAbove k).castSucc) (low₁ c k l)
      (Fin.le_def.2 (Nat.lt_succ_iff.1 l.isLt))
  have mid₂ : ∀ c k (l : Fin 3), T₂.mate (E₂ (E₁ (c, k), l), 2) =
      some (E₂ (E₁ (σ k c, k), l), 2) := fun c k l => by
    have := H₂ (E₁ (c, k)) l.castSucc 3 (Fin.le_def.2 (Nat.lt_succ_iff.1 l.isLt)) (by decide)
    have key : ∀ l : Fin 3, place l.castSucc.castSucc (3 : Fin 4).castSucc = 2 := by decide
    rw [key] at this
    simp only [nb₁, Equiv.symm_apply_apply] at this
    exact this
  have low₂ : ∀ t (l : Fin 3) (m : Fin 2), T₂.mate (E₂ (t, l), m.castSucc.castSucc) =
      some (E₂ (t, l.succAbove m), (m.predAbove l).castSucc.castSucc) := fun t l m => by
    have := G₂ t l.castSucc (l.succAbove m).castSucc (Fin.le_def.2 (Nat.lt_succ_iff.1 l.isLt))
      (Fin.le_def.2 (Nat.lt_succ_iff.1 (l.succAbove m).isLt))
      fun e => Fin.succAbove_ne l m (Fin.castSucc_injective _ e).symm
    have key : ∀ (l : Fin 3) (m : Fin 2),
        place l.castSucc.castSucc (l.succAbove m).castSucc.castSucc = m.castSucc.castSucc ∧
          place (l.succAbove m).castSucc.castSucc l.castSucc.castSucc =
            (m.predAbove l).castSucc.castSucc := by decide
    rw [(key l m).1, (key l m).2] at this
    exact this
  -- cones on their ends
  let nb₂ : Fin 4 → Fin T₂.card → Fin T₂.card := fun j t =>
    let l := (E₂.symm t).2
    let c := (E₁.symm (E₂.symm t).1).1
    let k := (E₁.symm (E₂.symm t).1).2
    if j = 3 then E₂ (E₁ (c, k.succAbove l), l.predAbove k) else E₂ (E₁ (σ k c, k), l)
  have hnb₂ : ∀ j c k l, nb₂ j (E₂ (E₁ (c, k), l)) =
      if j = 3 then E₂ (E₁ (c, k.succAbove l), l.predAbove k) else E₂ (E₁ (σ k c, k), l) :=
    fun j c k l => by simp only [nb₂, Equiv.symm_apply_apply]
  obtain ⟨T₃, e₃, hΦ₃, hbij₃, F₃, G₃, H₃⟩ :=
    exists_stage (nb := nb₂) (d := 1) (fun j hj t => by
      obtain ⟨⟨t, l⟩, rfl⟩ := E₂.surjective t
      obtain ⟨⟨c, k⟩, rfl⟩ := E₁.surjective t
      obtain rfl | rfl : j = 2 ∨ j = 3 := by revert hj; revert j; decide
      · simpa [hnb₂] using mid₂ c k l
      · simpa [hnb₂] using top₂ c k l) (by decide) hmove hΦ₂
  let E₃ : Fin T₂.card × Fin 2 ≃ Fin T₃.card :=
    Equiv.ofBijective _ (equiv (by decide) e₃ hbij₃ rfl)
  have hle : ∀ m : Fin 2, m.castSucc.castSucc ≤ (1 : Fin 4) := by decide
  refine ⟨T₃, (Equiv.prodAssoc _ _ _).symm.trans ((E₁.prodCongr (Equiv.refl _)).trans
    ((Equiv.prodAssoc _ _ _).symm.trans ((E₂.prodCongr (Equiv.refl _)).trans E₃))), hΦ₃, ?_⟩
  rintro c ⟨k, l, m⟩ p
  show T₃.mate (E₃ (E₂ (E₁ (c, k), l), m), p) = some (E₃ (E₂ (E₁
    (if p = 1 then σ k c else c, (flagFlip (k, l, m) p).1), (flagFlip (k, l, m) p).2.1),
      (flagFlip (k, l, m) p).2.2), p)
  fin_cases p
  · have := G₃ (E₂ (E₁ (c, k), l)) m.castSucc.castSucc m.rev.castSucc.castSucc (hle m)
      (hle m.rev) (by revert m; decide)
    have key : ∀ m : Fin 2, place m.castSucc.castSucc.castSucc
        m.rev.castSucc.castSucc.castSucc = 0 ∧ place m.rev.castSucc.castSucc.castSucc
          m.castSucc.castSucc.castSucc = 0 := by decide
    rw [(key m).1, (key m).2] at this
    exact this
  · have := H₃ (E₂ (E₁ (c, k), l)) m.castSucc.castSucc 2 (hle m) (by decide)
    have key : ∀ m : Fin 2, place m.castSucc.castSucc.castSucc (2 : Fin 4).castSucc = 1 := by
      decide
    rw [key, hnb₂, if_neg (by decide)] at this
    exact this
  · have := H₃ (E₂ (E₁ (c, k), l)) m.castSucc.castSucc 3 (hle m) (by decide)
    have key : ∀ m : Fin 2, place m.castSucc.castSucc.castSucc (3 : Fin 4).castSucc = 2 := by
      decide
    rw [key, hnb₂, if_pos rfl] at this
    exact this
  · exact F₃ (_, m.castSucc.castSucc) (_, (m.predAbove l).castSucc.castSucc)
      (low₂ _ l m) (hle m)

/-- Numbers of the vertices of a system: they increase with the position, are the same on glued
faces, and points with their weight on equal numbers are glued. -/
structure IsVertexNumbering (T : TetraSystem W B) {N : ℕ} (v : Fin T.card → Fin 4 → Fin N) :
    Prop where
  /-- The numbers increase along a tetrahedron. -/
  strictMono : ∀ t, StrictMono (v t)
  /-- Every number occurs. -/
  surjective : ∀ i, ∃ t p, v t p = i
  /-- A number has one position. -/
  position : ∀ t t' p p', v t p = v t' p' → p = p'
  /-- Glued faces have equal numbers. -/
  agree : ∀ a b, T.mate a = some b → ∀ i, v a.1 (a.2.succAbove i) = v b.1 (b.2.succAbove i)
  /-- Points on equal numbers are glued. -/
  connected : ∀ t t' (y : stdSimplex ℝ (Fin 4)), (∀ p, y p ≠ 0 → v t p = v t' p) →
    EqvGen T.Glue (t, y) (t', y)

section Numbering

variable {n : ℕ} (σ : Fin 4 → Fin n → Fin n)

open scoped Classical in
/-- The tetrahedra joined to one across the places in a set. -/
def orbit (R : Finset (Fin 4)) (c : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (EqvGen (fun a b => ∃ j ∈ R, σ j a = b) c)

theorem mem_orbit {R : Finset (Fin 4)} {c c' : Fin n} :
    c' ∈ orbit σ R c ↔ EqvGen (fun a b => ∃ j ∈ R, σ j a = b) c c' := by
  simp [orbit]

theorem orbit_apply {R : Finset (Fin 4)} (c : Fin n) {j : Fin 4} (hj : j ∈ R) :
    orbit σ R (σ j c) = orbit σ R c := by
  ext c'
  rw [mem_orbit, mem_orbit]
  exact ⟨fun h => .trans _ _ _ (.rel _ _ ⟨j, hj, rfl⟩) h,
    fun h => .trans _ _ _ (.symm _ _ (.rel _ _ ⟨j, hj, rfl⟩)) h⟩

end Numbering

/-- **The vertices of the second round are numbered.** -/
theorem exists_numbering {T : TetraSystem W B} {n : ℕ} {σ : Fin 4 → Fin n → Fin n}
    (e : Fin n × Flag ≃ Fin T.card)
    (he : ∀ c x p, T.mate (e (c, x), p) =
      some (e (if p = 1 then σ x.1 c else c, flagFlip x p), p)) :
    ∃ (N : ℕ) (v : Fin T.card → Fin 4 → Fin N), T.IsVertexNumbering v := by
  classical
  let key : Fin T.card × Fin 4 → Fin 4 × Finset (Fin 4) × Finset (Fin n) := fun x =>
    (x.2, flagRemoved (e.symm x.1).2 x.2,
      orbit σ (flagRemoved (e.symm x.1).2 x.2) (e.symm x.1).1)
  -- numbers that increase with the position
  let M := Fintype.card (Finset (Fin 4) × Finset (Fin n))
  let code : Fin 4 × Finset (Fin 4) × Finset (Fin n) → ℕ := fun z =>
    z.1 * M + Fintype.equivFin (Finset (Fin 4) × Finset (Fin n)) z.2
  have hlt : ∀ z z', z.1 < z'.1 → code z < code z' := fun z z' h => by
    have h' : (z.1 : ℕ) + 1 ≤ z'.1 := h
    have := Nat.mul_le_mul_right M h'
    have := (Fintype.equivFin (Finset (Fin 4) × Finset (Fin n)) z.2).isLt
    simp only [code, Nat.succ_mul, M] at *
    omega
  have hinj : Injective code := fun z z' h => by
    rcases lt_trichotomy z.1 z'.1 with hl | hl | hl
    · exact absurd h (hlt z z' hl).ne
    · refine Prod.ext hl ((Fintype.equivFin _).injective (Fin.ext ?_))
      simpa [code, hl] using h
    · exact absurd h (hlt z' z hl).ne'
  let V : Finset ℕ := Finset.univ.image fun x => code (key x)
  let num := (V.orderIsoOfFin rfl).symm
  let v : Fin T.card → Fin 4 → Fin V.card := fun t p =>
    num ⟨code (key (t, p)), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hv : ∀ {t t' p p'}, v t p = v t' p' ↔ key (t, p) = key (t', p') := fun {t t' p p'} =>
    ⟨fun h => hinj (congrArg Subtype.val (num.injective h)),
      fun h => congrArg num (Subtype.ext (congrArg code h))⟩
  refine ⟨V.card, v, fun t p q hpq => num.strictMono (hlt (key (t, p)) (key (t, q)) hpq),
    fun i => ?_, fun t t' p p' h => (Prod.ext_iff.1 (hv.1 h)).1, ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := num.surjective i
    obtain ⟨⟨t, p⟩, -, hz⟩ := Finset.mem_image.1 z.2
    exact ⟨t, p, congrArg num (Subtype.ext hz)⟩
  · rintro ⟨t, p⟩ b hb i
    obtain ⟨⟨c, x⟩, rfl⟩ := e.surjective t
    obtain rfl := Option.some_injective _ ((he c x p).symm.trans hb)
    have hq : p.succAbove i ≠ p := Fin.succAbove_ne p i
    rw [hv]
    simp only [key, Equiv.symm_apply_apply, flagRemoved_flip x hq]
    refine congrArg (fun o => (p.succAbove i, flagRemoved x (p.succAbove i), o)) ?_
    split_ifs with hp
    · subst hp
      exact (orbit_apply σ c (fst_mem_flagRemoved x hq)).symm
    · rfl
  intro t t' y hy
  obtain ⟨⟨c, x⟩, rfl⟩ := e.surjective t
  obtain ⟨⟨c', x'⟩, rfl⟩ := e.surjective t'
  set L : Finset (Fin 4) := Finset.univ.filter fun p => y p ≠ 0 with hLdef
  have memL : ∀ {p}, p ∈ L ↔ y p ≠ 0 := fun {p} => by simp [hLdef]
  have hL : L.Nonempty := by
    by_contra hn
    have h1 : ∑ p, y p = 1 := y.2.2
    rw [Finset.sum_eq_zero fun p _ => by_contra fun h => hn ⟨p, memL.2 h⟩] at h1
    exact zero_ne_one h1
  have hxx : ∀ p ∈ L, flagRemoved x p = flagRemoved x' p ∧
      orbit σ (flagRemoved x p) c = orbit σ (flagRemoved x' p) c' := fun p hp => by
    have := hv.1 (hy p (memL.1 hp))
    simpa [key] using this
  -- one flip is a gluing
  have glue : ∀ c x p, p ∉ L → EqvGen T.Glue (e (c, x), y)
      (e (if p = 1 then σ x.1 c else c, flagFlip x p), y) := fun c x p hp => by
    obtain ⟨q, hq⟩ := stdSimplex.exists_map_succAbove_eq p y (not_not.1 fun h => hp (memL.2 h))
    exact .rel _ _ ⟨p, p, q, he c x p, hq.symm, hq.symm⟩
  -- flags agreeing on the support are glued in one old tetrahedron
  have flags : ∀ c x x', (∀ p ∈ L, flagRemoved x p = flagRemoved x' p) →
      EqvGen T.Glue (e (c, x), y) (e (c, x'), y) := by
    intro c
    have fall : ∀ h x, flagHeight x ≤ h → ∃ x₀,
        (∀ p, p ≠ 1 → p ∉ L → flagHeight x₀ ≤ flagHeight (flagFlip x₀ p)) ∧
          (∀ p ∈ L, flagRemoved x₀ p = flagRemoved x p) ∧
            EqvGen T.Glue (e (c, x), y) (e (c, x₀), y) := by
      intro h
      induction h with
      | zero => exact fun x hx => ⟨x, fun p _ _ => by omega, fun p _ => rfl, .refl _⟩
      | succ h ih =>
        intro x hx
        by_cases hall : ∀ p, p ≠ 1 → p ∉ L → flagHeight x ≤ flagHeight (flagFlip x p)
        · exact ⟨x, hall, fun p _ => rfl, .refl _⟩
        push Not at hall
        obtain ⟨p, hp1, hpL, hlow⟩ := hall
        obtain ⟨x₀, hmin, hsame, hglue⟩ := ih (flagFlip x p) (by omega)
        have hg := glue c x p hpL
        rw [if_neg hp1] at hg
        exact ⟨x₀, hmin, fun q hq => (hsame q hq).trans
          (flagRemoved_flip x fun e => hpL (e ▸ hq)), .trans _ _ _ hg hglue⟩
    intro x x' h
    obtain ⟨x₀, hmin, hsame, hglue⟩ := fall _ x le_rfl
    obtain ⟨x₀', hmin', hsame', hglue'⟩ := fall _ x' le_rfl
    obtain rfl := eq_of_flagHeight_le L x₀ x₀' hmin hmin' fun p hp =>
      (hsame p hp).trans ((h p hp).trans (hsame' p hp).symm)
    exact .trans _ _ _ hglue (.symm _ _ hglue')
  obtain ⟨p₀, hp₀, hleast⟩ := exists_flag_least L x hL
  -- old tetrahedra joined across the places left out throughout
  have step : ∀ j ∈ flagRemoved x p₀, ∀ a,
      EqvGen T.Glue (e (a, x), y) (e (σ j a, x), y) := by
    intro j hj a
    obtain ⟨x₁, rfl, hx₁⟩ := exists_flag_fst L x j fun p hp => hleast p hp hj
    have h1 : (1 : Fin 4) ∉ L := fun h => by
      simpa [flagRemoved] using hleast 1 h hj
    have hg := glue a x₁ 1 h1
    rw [if_pos rfl] at hg
    exact .trans _ _ _ (flags a x x₁ fun p hp => (hx₁ p hp).symm)
      (.trans _ _ _ hg (flags _ x₁ x hx₁))
  have hc : EqvGen (fun a b => ∃ j ∈ flagRemoved x p₀, σ j a = b) c c' := by
    rw [← mem_orbit, (hxx p₀ hp₀).2, mem_orbit]
    exact .refl _
  refine .trans _ _ _ ?_ (flags c' x x' fun p hp => (hxx p hp).1)
  clear hxx hy
  induction hc with
  | rel a b h =>
    obtain ⟨j, hj, rfl⟩ := h
    exact step j hj a
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b d _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- **Two rounds of stages give numbered vertices.** -/
theorem exists_vertexNumbering (hB₀ : B = ∅) {T : TetraSystem W B}
    (hmove : ∀ P, Fin.last 4 ∈ P → P ⊆ ({2, 3, 4} : Finset (Fin 5)) → HasMove Φ P) (hΦ : Φ T) :
    ∃ (T' : TetraSystem W B) (N : ℕ) (v : Fin T'.card → Fin 4 → Fin N),
      Φ T' ∧ T'.IsVertexNumbering v := by
  obtain ⟨T₁, σ, hΦ₁, hσ⟩ := exists_colouring hB₀ hmove hΦ
  obtain ⟨T₂, e, hΦ₂, he⟩ := exists_flags hσ hmove hΦ₁
  obtain ⟨N, v, hv⟩ := exists_numbering e he
  exact ⟨T₂, N, v, hΦ₂, hv⟩

end DefectTQFT.TetraSystem

end
