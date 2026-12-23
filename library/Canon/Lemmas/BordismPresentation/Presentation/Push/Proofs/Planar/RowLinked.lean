/-
The relations of the loop of a pair with the ends of the pair in front of it.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.RowFrame
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.PairImages
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.PairTwo
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.PairSlot
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.EffectsNatural

/-!
# Two neighbouring pairs

Read with the pair behind put in first, a letter stands in front of that pair, so the relations of
a torus with a letter behind it become relations of the first pair's ends with the loop of the
pair behind.  The square of the two pairs keeps the loop.

## Main definitions

* `Push.twoInterval`: the intervals at two pairs at the head of a row.

## Main results

* `Push.isLinked_two`: the relations of two neighbours.
-/

universe w v u₁ u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.Push

open MappingClass Planar

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) (q : ℕ)

/-- The intervals at two pairs at the head of a row, both put in. -/
abbrev twoInterval (L : List PUnit.{u + 1}) (s t : ℕ) :
    Aut (row D.mul D.unit (0 : Fin (q + 1)) L ≫
      newestPair (D := D) q ≫ newestPair (D := D) q) :=
  ((pairFront D q L).andAfter (newestPair (D := D) q)).pull
    ((pairFront D q (PUnit.unit :: PUnit.unit :: L)).pull
      (newestInterval D (PUnit.unit :: PUnit.unit :: PUnit.unit :: PUnit.unit :: L) s t))

/-- The loop of the second of two pairs behind a row. -/
abbrev loopTwo (b : Aut (torus D)) (L : List PUnit.{u + 1}) :
    Aut (row D.mul D.unit (0 : Fin (q + 1)) L ≫
      newestPair (D := D) q ≫ newestPair (D := D) q) :=
  beforeHom _ _ (afterHom (newestPair (D := D) q) _ (torusLoopHom D q b))

/-- An automorphism at the second pair with the first one put in last. -/
def swapPairs (L : List PUnit.{u + 1}) :
    Aut (row D.mul D.unit (0 : Fin (q + 1)) (PUnit.unit :: PUnit.unit :: L) ≫
        newestPair (D := D) q) →*
      Aut (row D.mul D.unit (0 : Fin (q + 1)) L ≫
        newestPair (D := D) q ≫ newestPair (D := D) q) :=
  (carryHom (whiskerLeftIso (row D.mul D.unit (0 : Fin (q + 1)) L)
    (Forest.pairSquare (D.unit ≫ D.comul)
      (Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) 0 0 0)
      (Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) 0 0 0)).symm)).comp
    ((pairFront D q L).andAfter (newestPair (D := D) q)).pull

/-- The intervals at a pair behind a further letter. -/
abbrev pastInterval (L : List PUnit.{u + 1}) (s t : ℕ) :
    Aut (row D.mul D.unit (0 : Fin (q + 1)) (PUnit.unit :: L) ≫ newestPair (D := D) q) :=
  (pairPast D q (pairFront D q L)).pull
    (newestInterval D (PUnit.unit :: PUnit.unit :: PUnit.unit :: L) s t)

variable {D q}

/-- The loop commutes with intervals behind its pair. -/
theorem commute_loopBehind_behind (b : Aut (torus D)) (L : List PUnit.{u + 1}) (t : ℕ) :
    Commute (loopBehind D q b L) (frontInterval D q L 2 (2 + t)) := by
  rw [show frontInterval D q L 2 (2 + t) = afterHom _ (newestPair (D := D) q)
      (newestInterval D L 0 t) from
    (congrArg (pairFront D q L).pull (rowBehind_intervalTwist 1 L 0 t).symm).trans
      (pull_pairFront_behind L _)]
  exact (commute_afterHom_beforeHom _ _ _ _).symm

variable {b : Aut (torus D)} (hl : HasPlanarColourLaws D (q + 1)) (hD : D.IsAnomalyFree)
  (hH : BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid)
  (hb : b.hom = D.dehnTwistA)
  (hframe : ∀ L : List PUnit.{u + 1}, ∃ φ, IsTorusFrame D q b L φ)
  (hM : Forest.Respects (Forest.merge D.mul D.assoc (q + 1) 0)
    ((Forest.pass D.mul D.assoc D.braid (q + 1) 0 0).shift.comp
      (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0))
    ((Forest.pantsCarries D.mul (Forest.act D.mul (q + 1) 0)).comp
      (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)))
  (hY : IsPassSlide D) (hR : D.IsRibbon)
  (hassoc : ∀ L : List PUnit.{u + 1}, IsMergeAssociative D (Forest.merge D.mul D.assoc (q + 1) 0)
    (row D.mul D.unit (0 : Fin (q + 1)) L))
  (habs : ∀ L : List PUnit.{u + 1}, IsExchangeAbsorbed D (Forest.merge D.mul D.assoc (q + 1) 0)
    (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)
    (row D.mul D.unit (0 : Fin (q + 1)) (PUnit.unit :: L)))
  (hx : ∀ (L : List PUnit.{u + 1}) x,
    (Move.exchange (row D.mul D.unit (0 : Fin (q + 1)) (PUnit.unit :: L))
          (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)).pull
        (((Move.exchange (row D.mul D.unit (0 : Fin (q + 1)) L)
            (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)).lift
              (p := Forest.act D.mul (q + 1) 0)).pull
          ((mergeMove D (PUnit.unit :: L)).pull x)) =
      ((mergeMove D (q := q) L).lift (p := Forest.act D.mul (q + 1) 0)).pull
        ((Move.exchange (row D.mul D.unit (0 : Fin (q + 1)) L)
          (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)).pull x))

include hM

/-- The loop stays at the second pair. -/
theorem swapPairs_loop (L : List PUnit.{u + 1}) :
    swapPairs D q L (loopBehind D q b (PUnit.unit :: PUnit.unit :: L)) = loopTwo D q b L := by
  have h := Forest.isNatural_pairSquare_slotLoop D.assoc D.braid (D.unit ≫ D.comul) hM
    (carryHom (α_ D.unit D.comul D.mul).symm (beforeHom D.unit (torus D) b))
  refine (congrArg (carryHom _) (Move.pull_andAfter_beforeHom _ _)).trans ?_
  refine (carryHom_whiskerLeft_beforeHom _ _ _).trans (congrArg _ ?_)
  refine Iso.ext ?_
  rw [carryHom_hom, afterHom_hom, beforeHom_hom, Iso.symm_inv, Iso.symm_hom, ← Category.assoc,
    Iso.comp_inv_eq]
  exact h.symm

/-- The loop stays behind a further letter. -/
theorem letterPast_loop (L : List PUnit.{u + 1}) :
    letterPast D q L (loopBehind D q b L) = loopBehind D q b (PUnit.unit :: L) :=
  letterPast_beforeHom L (Forest.respects_slotLoop D.assoc D.braid (D.unit ≫ D.comul) hM _)

omit hM in
/-- An interval behind the first end, read with the pair behind put in first. -/
theorem twoInterval_succ (L : List PUnit.{u + 1}) (s t : ℕ) :
    twoInterval D q L (s + 1) (t + 1) =
      swapPairs D q L (letterPast D q (PUnit.unit :: L) (pastInterval D q L s t)) :=
  (pull_pairs_swap L _).trans (congrArg (swapPairs D q L) (pull_pairPast _ _))

include hl hD hH hb hframe hY hR hassoc habs hx

/-- **The relations of two neighbours.** -/
theorem isLinked_two (L : List PUnit.{u + 1}) :
    IsLinked (twoInterval D q L) (loopTwo D q b L) 0 (4 + L.length) := by
  let Ψ := (swapPairs D q L).comp (letterPast D q (PUnit.unit :: L))
  let σ : Move (row D.mul D.unit (0 : Fin (q + 1)) (PUnit.unit :: PUnit.unit :: L))
      (row D.mul D.unit (0 : Fin (q + 1)) (PUnit.unit :: PUnit.unit :: L)) :=
    Move.exchange (row D.mul D.unit (0 : Fin (q + 1)) L)
      (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)
  let X := (swapPairs D q L).comp
    ((σ.after (newestPair (D := D) q)).pull.comp (letterPast D q (PUnit.unit :: L)))
  have eΨ : Ψ (loopBehind D q b (PUnit.unit :: L)) = loopTwo D q b L :=
    (congrArg _ (letterPast_loop hM _)).trans (swapPairs_loop hM L)
  have eX : X (loopBehind D q b (PUnit.unit :: L)) = loopTwo D q b L := by
    simp only [X, MonoidHom.comp_apply]
    rw [letterPast_loop hM]
    refine (congrArg (swapPairs D q L) ?_).trans (swapPairs_loop hM L)
    exact Move.pull_after_beforeHom σ _
  have J : ∀ s t, Ψ (pastInterval D q L s t) = twoInterval D q L (s + 1) (t + 1) :=
    fun s t => (twoInterval_succ L s t).symm
  have K : ∀ y, X ((pairPast D q (pairFront D q L)).pull y) =
      ((pairFront D q L).andAfter (newestPair (D := D) q)).pull
        ((pairFront D q (PUnit.unit :: PUnit.unit :: L)).pull
          ((Move.exchange (row D.mul D.unit (0 : Fin (q + 1)) (PUnit.unit :: PUnit.unit :: L))
            (Forest.pass D.mul D.assoc D.braid (q + 1) 0 0)).pull
              (behindLetter (Forest.act D.mul (q + 1) 0) _ y))) := fun y => by
    refine Eq.trans ?_ (pull_pairs_swap L _).symm
    refine congrArg (swapPairs D q L).toFun ?_
    exact (congrArg _ (pull_pairPast _ _).symm).trans (pairPast_exchange hY _ _).symm
  obtain ⟨hd, he, hW, hc⟩ := front_three hD hH hb hframe L
  rw [← pull_pairFront_skipTwist, pairFront_first hR hH hl hassoc habs hx L] at he hW
  have e₃ : frontInterval D q (PUnit.unit :: L) 1 2 = pastInterval D q L 2 3 := pairFront_second L
  have e₁ : frontInterval D q (PUnit.unit :: L) 2 3 = pastInterval D q L 0 1 :=
    pairFront_third L
  have e₀ : ∀ {t}, 3 ≤ t → frontInterval D q (PUnit.unit :: L) 0 t = pastInterval D q L 0 t :=
    fun h => pairFront_intervalTwist hl L h
  rw [e₃, e₁, e₀ le_rfl] at hW
  rw [e₀ le_rfl] at hc
  have S : ∀ {t}, 3 ≤ t → t ≤ L.length + 4 → X (pastInterval D q L 0 (t - 1)) =
      skipElement (twoInterval D q L) 0 t := fun {t} h₁ h₂ => by
    obtain ⟨t, rfl⟩ : ∃ v, t = v + 1 := ⟨t - 1, by omega⟩
    refine (K _).trans ?_
    refine (congrArg (fun z => ((pairFront D q L).andAfter _).pull
      ((pairFront D q (PUnit.unit :: PUnit.unit :: L)).pull z))
        (exchange_intervalTwist hR hH hl hassoc habs (PUnit.unit :: L) h₁
          (by simp; omega))).trans ?_
    simp only [skipTwist, skipElement, map_mul, map_inv]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e := congrArg Ψ he
    simp only [map_mul] at e
    rwa [eΨ, J] at e
  · have e := congrArg Ψ hW
    rw [map_mul, map_halfSquare, eΨ, J, J, J, J] at e
    exact e
  · have e := congrArg X he
    simp only [map_mul] at e
    rwa [eX, S (t := 3) le_rfl (by omega)] at e
  · have e := congrArg X hW
    rw [map_mul, map_halfSquare, eX, S (t := 3) le_rfl (by omega),
      S (t := 4) (by omega) (by omega), K, K] at e
    refine Eq.trans ?_ (e.trans ?_)
    · exact congrArg (halfSquare _ · _) (congrArg (fun z => ((pairFront D q L).andAfter _).pull
        ((pairFront D q (PUnit.unit :: PUnit.unit :: L)).pull z))
          (Move.pull_exchange_behind _ _).symm)
    · exact congrArg (_ * ·) (congrArg (fun z => ((pairFront D q L).andAfter _).pull
        ((pairFront D q (PUnit.unit :: PUnit.unit :: L)).pull z))
          (Move.pull_exchange_second _ _))
  all_goals
    intro t h₁ h₂
    obtain ⟨m, rfl⟩ : ∃ m, t = 2 + (m + 1) + 1 := ⟨t - 4, by omega⟩
    obtain ⟨hk, -, hk'⟩ := front_many hl hD hH hb hframe m (PUnit.unit :: L) (by simp; omega)
  · refine ⟨?_, ?_, ?_⟩
    · have e := congrArg Ψ hc.eq
      simp only [map_mul] at e
      rwa [eΨ, J] at e
    · rw [e₀ (show 3 ≤ 2 + (m + 1) by omega)] at hk'
      have e := congrArg Ψ hk'.eq
      simp only [map_mul] at e
      rwa [eΨ, J] at e
    · have e := congrArg (Ψ.comp (letterPast D q L))
        (commute_loopBehind_behind (q := q) b L m).eq
      simp only [map_mul, MonoidHom.comp_apply] at e
      rw [letterPast_loop hM, eΨ, ← pull_pairPast] at e
      rw [show Ψ ((pairPast D q (pairFront D q L)).pull (behindLetter _ _
        (newestInterval D (PUnit.unit :: PUnit.unit :: L) 2 (2 + m)))) =
          twoInterval D q L 4 (2 + m + 2) from J 3 (2 + m + 1)] at e
      exact e
  · rw [← pull_pairFront_skipTwist, pairFront_skipTwist hR hH hl hassoc habs hx L
      (show 4 ≤ 2 + (m + 1) by omega)
      (by omega)] at hk
    have e := congrArg Ψ hk
    simp only [map_mul, map_inv] at e
    rw [eΨ] at e
    rw [crossElement, ← J, ← J, ← J, ← J, ← J, ← J]
    exact e

end BordismPresentation.Push
