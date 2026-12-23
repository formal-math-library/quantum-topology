import Canon.FoamCategories.Webster.Proofs.RedKLR.ClassSlides
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.RedCorner

/-!
# Every diagram between the two orders comes from a bare crossing

In the KLR algebra of the extended datum the last strand is moved along a cycle. Between the order
of the labels and that with two neighbours exchanged a cycle keeps one of the two orders, or is
the lower red colour passing exactly the upper one: then it is the crossing of the two colours
between diagrams of the two algebras.

## Main definitions

* `FloerLinks.Webster.RedKLR.crossingImage`: the values of the map on `B̃_w`.

## Main statements

* `FloerLinks.Webster.RedKLR.crossingMap_surjective`: the map is onto.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.RedKLR

universe u v

open Canon.Stendhal (Triple RedAlgebra redIdeal redQuotientMap redUnit redEmbedding redContent
  redCount colours colourOf extParams embeddedImage mem_embeddedImage)
open Canon.KLR (cycleWord cycleLetters wordSeq strandAlgebra)
open KLR KLR.StendhalTriple
open KLRAlgebra (lo hi)
open FoamCat.Webster (crossingPerm)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

section Colours

variable {I : Type u}

/-- A list of strands is read off from its colours. -/
theorem map_getLeft?_colours : ∀ (m : ℕ) (L : List (Option I)),
    (colours m L).map Sum.getLeft? = L
  | _, [] => rfl
  | m, none :: L => by simp [colours, map_getLeft?_colours (m + 1) L]
  | m, some j :: L => by simp [colours, map_getLeft?_colours m L]

/-- Every label in the range of a list is one of its colours. -/
theorem inr_mem_colours : ∀ (L : List (Option I)) {m c : ℕ}, m ≤ c → c < m + redCount L →
    (Sum.inr c : I ⊕ ℕ) ∈ colours m L
  | [], m, c, h, h' => by simp [redCount] at h'; omega
  | none :: L, m, c, h, h' => by
    rcases h.eq_or_lt with rfl | h
    · simp [colours]
    · simp only [redCount] at h'
      simp only [colours, List.mem_cons]
      exact .inr (inr_mem_colours L h (by omega))
  | some j :: L, m, c, h, h' => by
    simp only [colours, List.mem_cons]
    exact .inr (inr_mem_colours L h h')

/-- A list with a red strand counts it. -/
theorem redCount_pos : ∀ {L : List (Option I)}, none ∈ L → 0 < redCount L
  | none :: L, _ => by simp [redCount]
  | some _ :: L, h => by
    simp only [redCount]
    exact redCount_pos ((List.mem_cons.1 h).resolve_left (by simp))

/-- A list of black strands has no red ones. -/
theorem redCount_eq_zero : ∀ {L : List (Option I)}, none ∉ L → redCount L = 0
  | [], _ => rfl
  | none :: L, h => absurd List.mem_cons_self h
  | some _ :: L, h => by
    simp only [redCount]
    exact redCount_eq_zero fun h' => h (List.mem_cons_of_mem _ h')

/-- The colours of black strands do not depend on the labels. -/
theorem colours_eq_of_not_mem : ∀ {L : List (Option I)}, none ∉ L → ∀ m m' : ℕ,
    colours m L = colours m' L
  | [], _, _, _ => rfl
  | none :: L, h, _, _ => absurd List.mem_cons_self h
  | some _ :: L, h, m, m' => by
    simp only [colours]
    rw [colours_eq_of_not_mem (fun h' => h (List.mem_cons_of_mem _ h')) m m']

variable {J : Type*} {ν : I →₀ ℕ} {ν' : J →₀ ℕ} (f : I ↪ J) (h : ν.mapDomain f = ν')

/-- Changing the colours commutes with a word of exchanges. -/
theorem seqMap_wordSeq : ∀ (c : List ℕ) (s : Canon.KLR.Seq ν),
    Canon.KLR.seqMap f h (wordSeq c s) = wordSeq c (Canon.KLR.seqMap f h s)
  | [], _ => rfl
  | a :: c, s => by
    rw [wordSeq, wordSeq, ← seqMap_wordSeq c s]
    exact Canon.KLR.Seq.ext (Canon.KLR.swapAt_map _ _ _).symm

end Colours

section Cycles

variable {I : Type u} {k : Type v} [Field k] {D : Canon.CartanDatum I}
  {P : Canon.KLRParameters D k} {l : ℕ} {lam : Fin l → I → ℕ} {μ : I →₀ ℕ}
  (w : Equiv.Perm (Fin l))

/-- A cycle is a cycle of a part after one of the rest. -/
theorem cycleWord_add {J : Type*} {E : Canon.CartanDatum J} (R : Canon.KLRParameters E k)
    (N : J →₀ ℕ) (n a : ℕ) : ∀ b : ℕ,
    cycleWord R N n (a + b) = cycleWord R N n a * cycleWord R N (n - a) b
  | 0 => by simp [cycleWord]
  | b + 1 => by
    rw [← add_assoc, cycleWord, cycleWord, cycleWord_add R N n a b, mul_assoc,
      show n - a - 1 - b = n - 1 - (a + b) by omega]

/-- The change of the order keeps the cycles. -/
theorem orderIso_cycleWord (n : ℕ) : ∀ d : ℕ,
    orderIso P lam μ w (cycleWord (extParams P (lam ∘ ⇑w⁻¹)) _ n d) =
      cycleWord (extParams P lam) _ n d
  | 0 => map_one _
  | d + 1 => by rw [cycleWord, cycleWord, map_mul, orderIso_cycleWord n d, orderIso_tau]

/-- A cycle that exchanges no red strands is a diagram of the permuted labels. -/
theorem exists_orderCycle {A B C : List (Option I)} {p : Option I} (z : Triple μ l)
    (hz : z.1 = A ++ p :: B ++ C) (h : p = none → none ∉ B) :
    (∃ t, orderEmbedding P lam μ w t = redQuotientMap P lam μ
        (cycleWord (extParams P lam) _ (A.length + B.length) B.length *
          Canon.KLR.e (extParams P lam) (orderSeq μ w z))) ∧
      ∃ z', wordSeq (cycleLetters (A.length + B.length) B.length) (orderSeq μ w z) =
        orderSeq μ w z' := by
  obtain ⟨hm, z', hz'⟩ := Canon.Stendhal.exists_cycleWord_mul_e_mem (P := P)
    (lam := lam ∘ ⇑w⁻¹) B A C p z hz h
  obtain ⟨t, ht⟩ := mem_embeddedImage.1 hm
  refine ⟨⟨t, ?_⟩, z', ?_⟩
  · rw [orderEmbedding_apply, ht, orderQuotientIso_mk, map_mul, orderIso_cycleWord, orderIso_e]
    rfl
  · rw [orderSeq, orderSeq, ← hz', seqMap_wordSeq]

end Cycles

variable {I : Type u} {k : Type v} [Field k] {C : QuantumGroup.CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} (hQ : IsParameterPolynomials C Q) {l : ℕ}
  (lam : Fin l → I → ℕ) (i : Fin (l - 1)) {ν : Multiset I} {μ : I →₀ ℕ}
  (hν : Finsupp.toMultiset μ = ν)

/-- The values of `crossingMap`, in the quotient by the red dots. -/
def crossingImage : Submodule k (RedAlgebra hQ.toOther lam μ ⧸ redIdeal hQ.toOther lam μ) :=
  (LinearMap.range (crossingMap hQ lam i hν)).map (crossingSpace hQ lam i μ).subtype

variable {hQ lam i}

/-- An element is a value. -/
theorem mem_crossingImage {y : RedAlgebra hQ.toOther lam μ ⧸ redIdeal hQ.toOther lam μ} :
    y ∈ crossingImage hQ lam i hν ↔ ∃ x, (crossingMap hQ lam i hν x).1 = y := by
  simp [crossingImage]

/-- Diagrams of the labels act on the values from the left. -/
theorem embedded_mul_mem_crossingImage
    {y x : RedAlgebra hQ.toOther lam μ ⧸ redIdeal hQ.toOther lam μ}
    (hy : y ∈ embeddedImage hQ.toOther lam μ) (hx : x ∈ crossingImage hQ lam i hν) :
    y * x ∈ crossingImage hQ lam i hν := by
  obtain ⟨t, rfl⟩ := mem_embeddedImage.1 hy
  obtain ⟨x, rfl⟩ := (mem_crossingImage hν).1 hx
  refine (mem_crossingImage hν).2 ⟨LocalWQuotient.topAction Q lam (crossingPerm i) ν
    (StendhalAlgebra.ofOther hQ lam hν t) x, ?_⟩
  rw [crossingMap_top, topEmbedding_apply,
    show StendhalAlgebra.toOther hQ lam hν (StendhalAlgebra.ofOther hQ lam hν t) = t from
      AlgHom.congr_fun (StendhalAlgebra.toOther_comp_ofOther hQ hν) t]

/-- Diagrams of the exchanged labels act on the values from the right. -/
theorem mul_orderEmbedding_mem_crossingImage
    {x : RedAlgebra hQ.toOther lam μ ⧸ redIdeal hQ.toOther lam μ}
    (t : Canon.StendhalAlgebra hQ.toOther (lam ∘ ⇑(crossingPerm i)⁻¹) μ)
    (hx : x ∈ crossingImage hQ lam i hν) :
    x * orderEmbedding hQ.toOther lam μ (crossingPerm i) t ∈ crossingImage hQ lam i hν := by
  obtain ⟨x, rfl⟩ := (mem_crossingImage hν).1 hx
  refine (mem_crossingImage hν).2 ⟨(LocalWQuotient.bottomAction Q lam (crossingPerm i) ν
    (StendhalAlgebra.ofOther hQ (lam ∘ ⇑(crossingPerm i)⁻¹) hν t)).unop x, ?_⟩
  rw [crossingMap_bottom, bottomEmbedding, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    show StendhalAlgebra.toOther hQ _ hν (StendhalAlgebra.ofOther hQ _ hν t) = t from
      AlgHom.congr_fun (StendhalAlgebra.toOther_comp_ofOther hQ hν) t]

/-- The exchanged labels in their own order. -/
theorem labelPerm_crossingPerm (c : Fin l) :
    labelPerm (crossingPerm i) (c : ℕ) =
      if (c : ℕ) = i then (i : ℕ) + 1 else if (c : ℕ) = (i : ℕ) + 1 then (i : ℕ) else c := by
  rw [labelPerm_val, crossingPerm, Equiv.swap_inv, Equiv.swap_apply_def]
  simp only [Fin.ext_iff, KLRAlgebra.lo_val, KLRAlgebra.hi_val]
  split_ifs <;> simp [KLRAlgebra.lo_val, KLRAlgebra.hi_val]

/-- The two orders have no colour sequence in common. -/
theorem toSeq_ne_orderSeq (w z : Triple μ l) : w.toSeq ≠ orderSeq μ (crossingPerm i) z := by
  intro h
  obtain rfl : w = z := by
    refine Triple.ext ?_
    have e := congrArg (List.map Sum.getLeft?) (congrArg Canon.KLR.Seq.val h)
    rw [orderSeq_val, List.map_map,
      show Sum.getLeft? ∘ ⇑(orderColour I (crossingPerm i)) = (Sum.getLeft? : I ⊕ ℕ → Option I) from
        funext fun c => by rcases c with c | c <;> rfl] at e
    exact (map_getLeft?_colours 0 w.1).symm.trans (e.trans (map_getLeft?_colours 0 z.1))
  let s := (tripleEquiv (lam := fun (_ : Fin l) (_ : I) => 0)
    (rfl : Finsupp.toMultiset μ = _)).symm w
  have hs : s.toTriple rfl = w :=
    (tripleEquiv (lam := fun (_ : Fin l) (_ : I) => 0) rfl).apply_symm_apply w
  have h1 := getElem?_toSeq_redPos rfl s (lo i)
  have h2 := getElem?_orderSeq_redPos rfl (crossingPerm i) s (lo i)
  rw [hs] at h1 h2
  rw [h, h2, ← labelPerm_val, labelPerm_crossingPerm] at h1
  simp [KLRAlgebra.lo_val] at h1

/-- Without crossings nothing leads from one colour sequence to another. -/
theorem e_mul_mul_e_eq_zero_of_ne {b : RedAlgebra hQ.toOther lam μ}
    (hb : b ∈ strandAlgebra (extParams hQ.toOther lam) _ 0) {s t : Canon.KLR.Seq (redContent μ l)}
    (h : s ≠ t) :
    Canon.KLR.e (extParams hQ.toOther lam) s * b * Canon.KLR.e (extParams hQ.toOther lam) t =
      0 := by
  obtain ⟨q, hq⟩ : ∃ q, s.1[q]? ≠ t.1[q]? :=
    not_forall.1 fun h' => h (Canon.KLR.Seq.ext (List.ext_getElem? h'))
  exact Canon.KLR.e_mul_mul_e_eq_zero _ q.zero_le hb _ _ hq

/-- The crossing of the two colours over a triple with joined red strands is a value. -/
theorem tau_mem_crossingImage {z : Triple μ l} {L L' : List (Option I)}
    (hz : z.1 = L ++ none :: none :: L') (hL : redCount L = (i : ℕ)) :
    redQuotientMap hQ.toOther lam μ (Canon.KLR.tau (extParams hQ.toOther lam) _ L.length *
        Canon.KLR.e (extParams hQ.toOther lam) (orderSeq μ (crossingPerm i) z)) ∈
      crossingImage hQ lam i hν ∧
    (orderSeq μ (crossingPerm i) z).swap L.length = z.toSeq := by
  have hj := (isJoined_iff_exists_split (lam := lam) hν z).2 ⟨L, L', hz, hL⟩
  have hq := redPos_eq_of_redCount ((tripleEquiv (lam := lam) hν).symm z) (p := L.length)
    (m := lo i) (getElem?_of_split_zero hν hz) (by simp [hz, hL])
  have ht : ((tripleEquiv (lam := lam) hν).symm z).toTriple hν = z :=
    (tripleEquiv (lam := lam) hν).apply_symm_apply z
  have h2 := orderSeq_crossing_swap hν hj
  rw [ht, hq] at h2
  refine ⟨(mem_crossingImage hν).2 ⟨_, (crossingMap_crossingClass hν hj).trans ?_⟩, h2⟩
  rw [bottomSeq, ht, hq, tauE]

/-- A cycle with the lower colour passing the upper one goes through their crossing. -/
theorem mul_cycleWord_mem_of_passing {A B B' D : List (Option I)} {z : Triple μ l}
    (hz : z.1 = A ++ none :: (B ++ none :: B') ++ D) (hA : redCount A = (i : ℕ))
    (hB : none ∉ B) (hB' : none ∉ B') (c : RedAlgebra hQ.toOther lam μ) (w : Triple μ l) :
    redQuotientMap hQ.toOther lam μ (Canon.KLR.e (extParams hQ.toOther lam) w.toSeq * c *
        (cycleWord (extParams hQ.toOther lam) _ (A.length + (B ++ none :: B').length)
          (B ++ none :: B').length *
        Canon.KLR.e (extParams hQ.toOther lam) (orderSeq μ (crossingPerm i) z))) ∈
      crossingImage hQ lam i hν := by
  set σ := crossingPerm i
  set P := extParams hQ.toOther lam
  obtain ⟨⟨t, ht⟩, -⟩ := exists_orderCycle (P := hQ.toOther) (lam := lam) σ
    (A := A) (B := B) (C := none :: B' ++ D) (p := none) z (by simp [hz]) fun _ => hB
  have hzc : z.toSeq.1 = colours 0 A ++ Sum.inr (i : ℕ) :: colours ((i : ℕ) + 1) B ++
      colours ((i : ℕ) + 1) (none :: B' ++ D) := by
    show colours 0 z.1 = _
    rw [hz]
    simp [Canon.Stendhal.colours_append, colours, hA,
      redCount_eq_zero hB, List.append_assoc]
  have hn := Canon.KLR.wordSeq_cycleLetters_val _ _ _ _ hzc
  simp only [Canon.Stendhal.length_colours] at hn
  obtain ⟨z₁, hz₁⟩ : ∃ z₁ : Triple μ l,
      z₁.1 = (A ++ B) ++ none :: none :: (B' ++ D) := by
    refine ⟨⟨(A ++ B) ++ none :: none :: (B' ++ D), ?_⟩, rfl⟩
    rw [← z.2, Multiset.coe_eq_coe, hz]
    simp only [List.append_assoc, List.cons_append]
    exact (List.perm_middle (l₁ := B) (l₂ := none :: (B' ++ D)) (a := none)).append_left A
  have hs₁ : wordSeq (cycleLetters (A.length + B.length) B.length) (orderSeq μ σ z) =
      orderSeq μ σ z₁ := by
    rw [orderSeq, orderSeq, ← seqMap_wordSeq]
    refine congrArg _ (Canon.KLR.Seq.ext (hn.trans ?_))
    show _ = colours 0 z₁.1
    rw [hz₁]
    simp [Canon.Stendhal.colours_append, colours, hA,
      redCount_eq_zero hB, List.append_assoc, colours_eq_of_not_mem hB (i : ℕ) ((i : ℕ) + 1)]
  obtain ⟨hτ, hsw⟩ := tau_mem_crossingImage (hQ := hQ) (lam := lam) (i := i) hν hz₁
    (by simp [Canon.Stendhal.redCount_append, hA, redCount_eq_zero hB])
  obtain ⟨hc₂, z₂, hz₂⟩ := Canon.Stendhal.exists_cycleWord_mul_e_mem (P := hQ.toOther) (lam := lam)
    B' (A ++ B ++ [none]) D none z₁ (by simp [hz₁]) fun _ => hB'
  have hlen : A.length + (B ++ none :: B').length = (A ++ B ++ [none]).length + B'.length := by
    simp; omega
  have e3 : cycleWord P (redContent μ l) ((A ++ B ++ [none]).length + B'.length) B'.length *
      Canon.KLR.e P z₁.toSeq = Canon.KLR.e P z₂.toSeq * (cycleWord P (redContent μ l)
        ((A ++ B ++ [none]).length + B'.length) B'.length * Canon.KLR.e P z₁.toSeq) := by
    rw [Canon.KLR.cycleWord_mul_e, hz₂, ← mul_assoc, Canon.KLR.e_mul_self]
  have hsplit : cycleWord P (redContent μ l) (A.length + (B ++ none :: B').length)
        (B ++ none :: B').length * Canon.KLR.e P (orderSeq μ σ z) =
      (cycleWord P _ ((A ++ B ++ [none]).length + B'.length) B'.length *
          Canon.KLR.e P z₁.toSeq) *
      (Canon.KLR.tau P _ (A ++ B).length * Canon.KLR.e P (orderSeq μ σ z₁)) *
      (cycleWord P _ (A.length + B.length) B.length * Canon.KLR.e P (orderSeq μ σ z)) := by
    have e1 : Canon.KLR.e P z₁.toSeq * (Canon.KLR.tau P _ (A ++ B).length *
        Canon.KLR.e P (orderSeq μ σ z₁)) =
        Canon.KLR.tau P _ (A ++ B).length * Canon.KLR.e P (orderSeq μ σ z₁) := by
      rw [← hsw, ← mul_assoc, ← Canon.KLR.tau_mul_e, mul_assoc, Canon.KLR.e_mul_self]
    have e2 : Canon.KLR.e P (orderSeq μ σ z₁) *
        (cycleWord P _ (A.length + B.length) B.length * Canon.KLR.e P (orderSeq μ σ z)) =
        cycleWord P _ (A.length + B.length) B.length * Canon.KLR.e P (orderSeq μ σ z) := by
      rw [← hs₁, Canon.KLR.cycleWord_mul_e, ← mul_assoc, Canon.KLR.e_mul_self]
    rw [show (B ++ none :: B').length = B'.length + 1 + B.length by simp; omega,
      cycleWord_add, cycleWord,
      show A.length + (B'.length + 1 + B.length) - (B'.length + 1) = A.length + B.length by omega,
      show A.length + (B'.length + 1 + B.length) - 1 - B'.length = (A ++ B).length by simp; omega,
      show A.length + (B'.length + 1 + B.length) = (A ++ B ++ [none]).length + B'.length by
        simp; omega,
      mul_assoc _ (Canon.KLR.e P z₁.toSeq) _, e1]
    simp only [mul_assoc, e2]
  rw [hsplit, e3, show ∀ x a b c d : RedAlgebra hQ.toOther lam μ,
      x * (a * b * c * d) = x * a * b * c * d from fun _ _ _ _ _ => by simp only [mul_assoc],
    map_mul _ _ (cycleWord P _ (A.length + B.length) B.length * _), ← ht]
  refine mul_orderEmbedding_mem_crossingImage hν t ?_
  rw [map_mul _ _ (Canon.KLR.tau P _ _ * _), map_mul _ _ (cycleWord P _ _ _ * _)]
  exact embedded_mul_mem_crossingImage hν
    (Canon.Stendhal.mul_mem_embeddedImage (Canon.Stendhal.toSeq_mul_toSeq_mem c w z₂) hc₂) hτ

/-- Between the two orders there are only values of the map. -/
theorem toSeq_mul_mul_orderSeq_mem {m : ℕ} (hm : m ≤ Canon.KLR.size μ + l)
    {b : RedAlgebra hQ.toOther lam μ}
    (hb : b ∈ strandAlgebra (extParams hQ.toOther lam) _ m) (w z : Triple μ l) :
    redQuotientMap hQ.toOther lam μ (Canon.KLR.e (extParams hQ.toOther lam) w.toSeq * b *
        Canon.KLR.e (extParams hQ.toOther lam) (orderSeq μ (crossingPerm i) z)) ∈
      crossingImage hQ lam i hν := by
  set σ := crossingPerm i with hσ
  set P := extParams hQ.toOther lam
  induction m generalizing b w z with
  | zero =>
    rw [e_mul_mul_e_eq_zero_of_ne hb (toSeq_ne_orderSeq w z), map_zero]
    exact zero_mem _
  | succ m ih =>
    refine Canon.KLR.cycleSpan_induction P
      (C := fun r => redQuotientMap hQ.toOther lam μ (Canon.KLR.e P w.toSeq * r *
        Canon.KLR.e P (orderSeq μ σ z)) ∈ crossingImage hQ lam i hν)
      (Canon.KLR.strandAlgebra_succ_le P m hb) (fun c hc d hd => ?_)
      fun y y' hy hy' => by rw [mul_add, add_mul, map_add]; exact add_mem hy hy'
    have hlen := z.length_eq
    obtain ⟨A, p, B, D, hz, hA, hB⟩ : ∃ A p B D,
        z.1 = A ++ p :: B ++ D ∧ A.length = m - d ∧ B.length = d := by
      have h1 : m - d < z.1.length := by omega
      refine ⟨z.1.take (m - d), z.1[m - d], (z.1.drop (m - d + 1)).take d,
        (z.1.drop (m - d + 1)).drop d, ?_, by simp; omega, by simp; omega⟩
      rw [List.append_assoc, List.cons_append, List.take_append_drop,
        ← List.drop_eq_getElem_cons h1, List.take_append_drop]
    subst hB
    obtain rfl : m = A.length + B.length := by omega
    rw [← mul_assoc, mul_assoc _ (cycleWord _ _ _ _)]
    by_cases h : p = none → none ∉ B
    · obtain ⟨⟨t, ht⟩, z', hz'⟩ := exists_orderCycle (P := hQ.toOther) (lam := lam) σ z hz h
      rw [← Canon.KLR.e_mul_self P (orderSeq μ σ z), ← mul_assoc (cycleWord _ _ _ _),
        Canon.KLR.cycleWord_mul_e, hz', mul_assoc (Canon.KLR.e P (orderSeq μ σ z')), ← mul_assoc,
        map_mul, ← ht]
      exact mul_orderEmbedding_mem_crossingImage hν t (ih (by omega) hc w z')
    obtain ⟨rfl, hB⟩ : p = none ∧ none ∈ B := by simpa using h
    set r := redCount A with hr
    by_cases hpass : r = (i : ℕ) ∧ redCount B = 1
    · obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem hB
      have h2 := hpass.2
      rw [Canon.Stendhal.redCount_append, redCount] at h2
      have hB₁ : none ∉ B₁ := fun h' => by
        have := redCount_pos h'
        omega
      have hB₂ : none ∉ B₂ := fun h' => by
        have := redCount_pos h'
        omega
      exact mul_cycleWord_mem_of_passing hν hz hpass.1 hB₁ hB₂ c w
    have hzc : (orderSeq μ σ z).1 = (colours 0 A).map (orderColour I σ) ++
        orderColour I σ (Sum.inr r) :: (colours (r + 1) B).map (orderColour I σ) ++
          (colours (r + 1 + redCount B) D).map (orderColour I σ) := by
      rw [orderSeq_val]
      show (colours 0 z.1).map _ = _
      rw [hz, List.append_assoc, Canon.Stendhal.colours_append, zero_add, List.cons_append,
        colours, Canon.Stendhal.colours_append]
      simp [hr]
    have ht := Canon.KLR.wordSeq_cycleLetters_val _ _ _ _ hzc
    simp only [List.length_map, Canon.Stendhal.length_colours] at ht
    set t := wordSeq (cycleLetters (A.length + B.length) B.length) (orderSeq μ σ z)
    suffices h0 : Canon.KLR.e P w.toSeq * c * Canon.KLR.e P t = 0 by
      rw [Canon.KLR.cycleWord_mul_e, ← mul_assoc, h0, zero_mul, map_zero]
      exact zero_mem _
    by_contra h0
    have hdrop : w.toSeq.1.drop (A.length + B.length) = t.1.drop (A.length + B.length) := by
      refine List.ext_getElem? fun n => ?_
      rw [List.getElem?_drop, List.getElem?_drop]
      by_contra hne
      exact h0 (Canon.KLR.e_mul_mul_e_eq_zero P (Nat.le_add_right _ n) hc _ _ hne)
    have hperm : (w.toSeq.1.take (A.length + B.length)).Perm
        (t.1.take (A.length + B.length)) := by
      have e : w.toSeq.1.Perm t.1 := Multiset.coe_eq_coe.1 (w.toSeq.2.trans t.2.symm)
      rw [← List.take_append_drop (A.length + B.length) w.toSeq.1,
        ← List.take_append_drop (A.length + B.length) t.1, hdrop] at e
      exact (List.perm_append_right_iff _).1 e
    have hlw : (w.1.take (A.length + B.length)).length = A.length + B.length := by
      simp [w.length_eq]; omega
    have hw : w.toSeq.1 = colours 0 (w.1.take (A.length + B.length)) ++
        colours (redCount (w.1.take (A.length + B.length)))
          (w.1.drop (A.length + B.length)) := by
      show colours 0 w.1 = _
      conv_lhs => rw [← List.take_append_drop (A.length + B.length) w.1,
        Canon.Stendhal.colours_append, zero_add]
    rw [hw, ht, List.drop_left' (by simp [hlw]), List.drop_left' (by simp)] at hdrop
    rw [hw, ht, List.take_left' (by simp [hlw]), List.take_left' (by simp)] at hperm
    have hcount : redCount (w.1.take (A.length + B.length)) = labelPerm σ r := by
      revert hdrop
      rcases w.1.drop (A.length + B.length) with _ | ⟨_ | j, l'⟩ <;>
        simp +contextual [colours, orderColour]
    have hlt : ∀ c' < redCount B, r + 1 + c' < l ∧ labelPerm σ (r + 1 + c') < labelPerm σ r := by
      intro c' hc'
      have hB' := inr_mem_colours B (m := r + 1) (c := r + 1 + c') (by omega) (by omega)
      refine ⟨?_, ?_⟩
      · have hmem : (Sum.inr (r + 1 + c') : I ⊕ ℕ) ∈ z.toSeq.1 := by
          show _ ∈ colours 0 z.1
          rw [hz]
          simp [Canon.Stendhal.colours_append, colours, ← hr, hB']
        have := (Canon.Stendhal.lt_of_inr_mem_colours _ _ _ hmem).2
        rw [z.redCount_eq] at this
        omega
      · have hmem : (Sum.inr (labelPerm σ (r + 1 + c')) : I ⊕ ℕ) ∈
            colours 0 (w.1.take (A.length + B.length)) :=
          hperm.mem_iff.2 (List.mem_append_right _ (List.mem_map.2 ⟨_, hB', rfl⟩))
        have := (Canon.Stendhal.lt_of_inr_mem_colours _ _ _ hmem).2
        omega
    have hpos := redCount_pos hB
    obtain ⟨h1, h1'⟩ := hlt 0 hpos
    have er : labelPerm σ r =
        if r = i then (i : ℕ) + 1 else if r = (i : ℕ) + 1 then (i : ℕ) else r :=
      labelPerm_crossingPerm ⟨r, by omega⟩
    have e1 : labelPerm σ (r + 1) = if r + 1 = i then (i : ℕ) + 1 else
        if r + 1 = (i : ℕ) + 1 then (i : ℕ) else r + 1 :=
      labelPerm_crossingPerm ⟨r + 1, by omega⟩
    simp only [add_zero] at h1'
    rw [er, e1] at h1'
    have hri : r = (i : ℕ) := by
      split_ifs at h1' <;> omega
    refine hpass ⟨hri, ?_⟩
    by_contra hne
    obtain ⟨h2, h2'⟩ := hlt 1 (by omega)
    have e2 : labelPerm σ (r + 1 + 1) = if r + 1 + 1 = i then (i : ℕ) + 1 else
        if r + 1 + 1 = (i : ℕ) + 1 then (i : ℕ) else r + 1 + 1 :=
      labelPerm_crossingPerm ⟨r + 1 + 1, by omega⟩
    rw [er, e2] at h2'
    split_ifs at h2' <;> omega

/-- **Every diagram between the two orders is a value.** -/
theorem crossingMap_surjective : Function.Surjective (crossingMap hQ lam i hν) := by
  intro y
  obtain ⟨b, hb⟩ := Ideal.Quotient.mkₐ_surjective k (redIdeal hQ.toOther lam μ) y.1
  obtain ⟨x, hx⟩ : ∃ x, (crossingMap hQ lam i hν x).1 = y.1 := by
    refine (mem_crossingImage hν).1 ?_
    have e := y.2.1
    rw [← y.2.2, ← mul_assoc] at e
    rw [← y.2.2, ← y.2.1, ← hb, orderUnit]
    show redQuotientMap _ _ _ _ * redQuotientMap _ _ _ b * redQuotientMap _ _ _ _ ∈ _
    rw [← map_mul, ← map_mul, redUnit, Finset.sum_mul, Finset.sum_mul, map_sum]
    refine sum_mem fun w _ => ?_
    rw [Finset.mul_sum, map_sum]
    refine sum_mem fun z _ => ?_
    refine toSeq_mul_mul_orderSeq_mem hν (m := Canon.KLR.size (redContent μ l))
      (Canon.Stendhal.size_redContent μ l).le ?_ w z
    rw [Canon.KLR.strandAlgebra_eq_top]
    trivial
  exact ⟨x, Subtype.ext hx⟩

end FloerLinks.Webster.RedKLR

end
