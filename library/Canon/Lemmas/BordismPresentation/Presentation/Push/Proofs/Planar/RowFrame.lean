/-
The relations of the intervals at a pair, from those of a torus.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.LoopBraid
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Torus
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.RowAlgebra
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.RowPairs
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.IntervalMoves
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.PairMoves

/-!
# The torus relations at a pair

A torus in front of letters is read on its pair and the letters: the tubes as intervals, the necks
as the letter behind and the whole, the twist of its circle as the loop of the pair.  Merging the
letters and forgetting the letter with a cup carry the relations of the torus to those of the
intervals at a pair in front of any letters.

## Main definitions

* `Push.frontInterval`: the intervals at a pair at the head of a row.
* `Push.IsTorusFrame`: a torus read in front of letters.

## Main results

* `Push.isHandle_front`: the relations at the pair.
-/

universe w v u₁ u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.Push

open MappingClass Planar

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) (q : ℕ)

/-- The intervals at a pair at the head of a row, the pair put in. -/
abbrev frontInterval (L : List PUnit.{u + 1}) (s t : ℕ) :
    Aut (row D.mul D.unit (0 : Fin (q + 1)) L ≫ newestPair (D := D) q) :=
  (pairFront D q L).pull (newestInterval D (PUnit.unit :: PUnit.unit :: L) s t)

/-- The loop of a pair behind a row. -/
abbrev loopBehind (b : Aut (torus D)) (L : List PUnit.{u + 1}) :
    Aut (row D.mul D.unit (0 : Fin (q + 1)) L ≫ newestPair (D := D) q) :=
  beforeHom (row D.mul D.unit (0 : Fin (q + 1)) L) _ (torusLoopHom D q b)

/-- A torus read on its pair in front of letters. -/
structure IsTorusFrame (b : Aut (torus D)) (L : List PUnit.{u + 1})
    (φ : Aut (torus D) →*
      Aut (row D.mul D.unit (0 : Fin (q + 1)) (PUnit.unit :: L) ≫ newestPair (D := D) q)) :
    Prop where
  /-- The right tube is the second end. -/
  right : φ (rightTube D) = frontInterval D q (PUnit.unit :: L) 1 2
  /-- The left tube is the first end with the letter, skipping the second end. -/
  left : φ (leftTube D) = (pairFront D q (PUnit.unit :: L)).pull
    (skipTwist D q (PUnit.unit :: PUnit.unit :: PUnit.unit :: L) 0 3)
  /-- One neck is the letter. -/
  source : φ (sourceHom (torus D) D.twist) = frontInterval D q (PUnit.unit :: L) 2 3
  /-- The other neck is the whole. -/
  target : φ (targetHom (torus D) D.twist) = frontInterval D q (PUnit.unit :: L) 0 3
  /-- The twist of the circle is the loop of the pair. -/
  loop : φ b = loopBehind D q b (PUnit.unit :: L)

variable {D q}

/-- The skipping twist read at the pair. -/
theorem pull_pairFront_skipTwist (L : List PUnit.{u + 1}) (n : ℕ) :
    (pairFront D q L).pull (skipTwist D q (PUnit.unit :: PUnit.unit :: L) 0 n) =
      skipElement (frontInterval D q L) 0 n := by
  simp only [skipTwist, skipElement, frontInterval, map_mul, map_inv]

/-- An interval over no letter is trivial. -/
theorem frontInterval_two_two (L : List PUnit.{u + 1}) : frontInterval D q L 2 2 = 1 := by
  have e := rowBehind_intervalTwist (D := D) (q := q) 1 L 0 0
  rw [show newestInterval D (q := q) L 0 0 = 1 from intervalTwist_zero _ _, map_one] at e
  exact (congrArg (pairFront D q L).pull e.symm).trans (map_one _)

variable {b : Aut (torus D)} (hl : HasPlanarColourLaws D (q + 1))
include hl

/-- A move of the letters keeps the intervals of the pair. -/
theorem pull_after_frontInterval_ends {L L' : List PUnit.{u + 1}}
    (ν : Move (row D.mul D.unit (0 : Fin (q + 1)) L') (row D.mul D.unit (0 : Fin (q + 1)) L))
    {s t : ℕ} (hs : s ≤ t) (ht : t ≤ 2) :
    (ν.after (newestPair (D := D) q)).pull (frontInterval D q L' s t) = frontInterval D q L s t :=
  (pull_after_pairFront ν _).trans (congrArg _ (rowLift_intervalTwist_ends hl 1 ν hs (by omega)))

/-- A move of the letters moves the intervals which end at them. -/
theorem pull_after_frontInterval {L L' : List PUnit.{u + 1}}
    {ν : Move (row D.mul D.unit (0 : Fin (q + 1)) L') (row D.mul D.unit (0 : Fin (q + 1)) L)}
    {t t' : ℕ} (hν : CarriesNewest D ν t t') {s : ℕ} (hs : s ≤ 2) :
    (ν.after (newestPair (D := D) q)).pull (frontInterval D q L' s (2 + t)) =
      frontInterval D q L s (2 + t') :=
  (pull_after_pairFront ν _).trans (congrArg _ (rowLift_intervalTwist hl 1 hν (s := s) hs))

/-- A move of the letters moves the skipping element. -/
theorem pull_after_skipElement {L L' : List PUnit.{u + 1}}
    {ν : Move (row D.mul D.unit (0 : Fin (q + 1)) L') (row D.mul D.unit (0 : Fin (q + 1)) L)}
    {t t' : ℕ} (hν : CarriesNewest D ν t t') :
    (ν.after (newestPair (D := D) q)).pull (skipElement (frontInterval D q L') 0 (2 + t)) =
      skipElement (frontInterval D q L) 0 (2 + t') := by
  simp only [skipElement, map_mul, map_inv]
  rw [pull_after_frontInterval hl hν (show (2 * 0 : ℕ) ≤ 2 by omega),
    pull_after_frontInterval hl hν (show (2 * 0 + 2 : ℕ) ≤ 2 by omega),
    pull_after_frontInterval hl hν (show (2 * 0 + 1 : ℕ) ≤ 2 by omega),
    pull_after_frontInterval_ends hl ν (show (2 * 0 : ℕ) ≤ 2 * 0 + 2 by omega) (by omega),
    pull_after_frontInterval_ends hl ν (show (2 * 0 + 1 : ℕ) ≤ 2 * 0 + 2 by omega) (by omega),
    pull_after_frontInterval_ends hl ν (show (2 * 0 : ℕ) ≤ 2 * 0 + 1 by omega) (by omega)]

variable (hD : D.IsAnomalyFree)
  (hH : BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid)
  (hb : b.hom = D.dehnTwistA)
  (hframe : ∀ L : List PUnit.{u + 1}, ∃ φ, IsTorusFrame D q b L φ)
include hD hH hb hframe

omit hl in
/-- The relations with one letter. -/
theorem front_three (L : List PUnit.{u + 1}) :
    let I := frontInterval D q (PUnit.unit :: L)
    let β := loopBehind D q b (PUnit.unit :: L)
    I 1 2 * β * I 1 2 = β * I 1 2 * β ∧
      skipElement I 0 3 * β * skipElement I 0 3 = β * skipElement I 0 3 * β ∧
      halfSquare β (I 1 2) (skipElement I 0 3) = I 0 3 * I 2 3 ∧ Commute β (I 0 3) := by
  obtain ⟨φ, hφ⟩ := hframe L
  have hd := rightTube_braid_loop hD hH hb
  have he := leftTube_braid_loop hD hH hb
  dsimp only
  rw [← pull_pairFront_skipTwist, ← hφ.left, ← hφ.right, ← hφ.loop, ← hφ.target, ← hφ.source]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← map_mul, ← map_mul, hd, map_mul, map_mul]
  · rw [← map_mul, ← map_mul, he, map_mul, map_mul]
  · rw [← map_halfSquare, ← map_mul]
    refine congrArg φ ?_
    have h := torus_half_sq hD hH hb hd
    rw [(commute_leftTube_rightTube D).eq] at h
    rw [(commute_targetHom D.twist (sourceHom (torus D) D.twist)).eq, ← h, halfSquare]
  · exact ((commute_targetHom D.twist b).symm.eq ▸ map_mul φ b _ :
      φ (targetHom (torus D) D.twist * b) = _).symm.trans (map_mul φ _ b)

/-- The relations with several letters. -/
theorem front_many : ∀ (m : ℕ) (L : List PUnit.{u + 1}), m < L.length →
    let I := frontInterval D q L
    let β := loopBehind D q b L
    skipElement I 0 (2 + (m + 1)) * β * skipElement I 0 (2 + (m + 1)) =
        β * skipElement I 0 (2 + (m + 1)) * β ∧
      halfSquare β (I 1 2) (skipElement I 0 (2 + (m + 1))) =
        I 0 (2 + (m + 1)) * I 2 (2 + (m + 1)) ∧
      Commute β (I 0 (2 + (m + 1)))
  | _, [], h => absurd h (Nat.not_lt_zero _)
  | 0, ⟨⟩ :: L, _ => (front_three hD hH hb hframe L).2
  | m + 1, [_], h => by simp at h
  | m + 1, ⟨⟩ :: ⟨⟩ :: L, h => by
    obtain ⟨h₁, h₂, h₃⟩ := front_many m (PUnit.unit :: L) (by simpa using h)
    let ν := mergeMove D (q := q) L
    have hν : CarriesNewest D ν (m + 1) (m + 2) := carriesFirst_merge (hl.self 0) L m
    let T := (ν.after (newestPair (D := D) q)).pull
    have eβ : T (loopBehind D q b (PUnit.unit :: L)) =
        loopBehind D q b (PUnit.unit :: PUnit.unit :: L) := Move.pull_after_beforeHom ν _
    have es := pull_after_skipElement hl hν
    dsimp only at h₁ h₂ h₃ ⊢
    refine ⟨?_, ?_, ?_⟩
    · have e := congrArg T h₁
      simp only [map_mul] at e
      rwa [es, eβ] at e
    · have e := congrArg T h₂
      rw [map_mul, map_halfSquare, es, eβ, pull_after_frontInterval_ends hl ν (by omega) le_rfl,
        pull_after_frontInterval hl hν (by omega), pull_after_frontInterval hl hν le_rfl] at e
      exact e
    · have e := congrArg T h₃.eq
      simp only [map_mul] at e
      rwa [eβ, pull_after_frontInterval hl hν (Nat.zero_le 2)] at e

variable (hu : HasUnitLaws D.mul D.unit (Forest.merge D.mul D.assoc (q + 1))
  (Forest.pass D.mul D.assoc D.braid (q + 1)) (Forest.absorb D.mul D.leftUnit (q + 1)) D.twist)
  (hR : D.IsRibbon)
include hu hR

/-- **The relations of the intervals at a pair in front of any letters.** -/
theorem isHandle_front (L : List PUnit.{u + 1}) :
    IsHandle (frontInterval D q L) (loopBehind D q b L) 0 (2 + L.length) := by
  let υ : Move (row D.mul D.unit (0 : Fin (q + 1)) (PUnit.unit :: L))
      (row D.mul D.unit (0 : Fin (q + 1)) L) := Move.unit (Forest.absorb D.mul D.leftUnit (q + 1) 0)
    (row D.mul D.unit (0 : Fin (q + 1)) L)
  let T := (υ.after (newestPair (D := D) q)).pull
  have hυ : CarriesNewest D υ 1 0 := carriesFirst_unit hu L
  obtain ⟨hd, -, hW, -⟩ := front_three hD hH hb hframe L
  have eβ : T (loopBehind D q b (PUnit.unit :: L)) = loopBehind D q b L :=
    Move.pull_after_beforeHom υ _
  have e₁ : T (frontInterval D q (PUnit.unit :: L) 1 2) = frontInterval D q L 1 2 :=
    pull_after_frontInterval_ends hl υ (by omega) le_rfl
  have hends : frontInterval D q L 0 1 = frontInterval D q L 1 2 := pull_pairFront_ends hR L
  have es : T (skipElement (frontInterval D q (PUnit.unit :: L)) 0 (2 + 1)) =
      frontInterval D q L 1 2 := by
    rw [pull_after_skipElement hl hυ, skipElement]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]
    rw [frontInterval_two_two, hends]
    group
  have hbraid : frontInterval D q L 1 2 * loopBehind D q b L * frontInterval D q L 1 2 =
      loopBehind D q b L * frontInterval D q L 1 2 * loopBehind D q b L := by
    have e := congrArg T hd
    simp only [map_mul] at e
    rwa [eβ, e₁] at e
  refine ⟨hends, hbraid, ?_, ?_, ?_⟩
  · have e := congrArg T hW
    rw [map_mul, map_halfSquare, es, eβ, e₁, pull_after_frontInterval hl hυ (Nat.zero_le 2),
      pull_after_frontInterval hl hυ le_rfl, frontInterval_two_two, mul_one] at e
    refine e.symm.trans ?_
    rw [chain_cube hbraid, halfSquare]
  all_goals
    intro t h₁ h₂
    obtain ⟨m, rfl⟩ : ∃ m, t = 2 + (m + 1) := ⟨t - 3, by omega⟩
    obtain ⟨k₁, k₂, -⟩ := front_many hl hD hH hb hframe m L (by omega)
  · exact k₁
  · exact k₂

end BordismPresentation.Push
