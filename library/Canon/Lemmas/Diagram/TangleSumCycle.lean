import Canon.Diagram.TangleSum
import Canon.Lemmas.Diagram.CutPairs
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.TangleSumLeftUnit

/-!
# Sums of tangle diagrams under the numerator closure

The sum of tangle diagrams with four ends is associative, and the numerator closures of `S + T`
and `T + S` are the same diagram with the crossings renumbered.

## Main results

* `Diagram.tangleSum_assoc`
* `Diagram.numerator_tangleSum_comm`
-/

namespace Diagram

set_option synthInstance.maxSize 1024

variable (S T U : TangleB.PD 2 2)

/-- The pairs of ends that a sum of two diagrams joins. -/
abbrev joinPairs (m n : ℕ) :
    List ((((Fin m × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) ⊕ ((Fin n × ZMod 4) ⊕ Fin 2 ⊕ Fin 2)) ×
      (((Fin m × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) ⊕ ((Fin n × ZMod 4) ⊕ Fin 2 ⊕ Fin 2))) :=
  [(Sum.inl (Sum.inr endNE), Sum.inr (Sum.inr endNW)),
    (Sum.inl (Sum.inr endSE), Sum.inr (Sum.inr endSW))]

/-- The pairs of ends that the numerator closure joins. -/
abbrev closePairs (m : ℕ) :
    List (((Fin m × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) × ((Fin m × ZMod 4) ⊕ Fin 2 ⊕ Fin 2)) :=
  [(Sum.inr endNW, Sum.inr endNE), (Sum.inr endSW, Sum.inr endSE)]

/-- Different points of a sum are different points of the summands. -/
theorem sumIncl_injective (m n : ℕ) : Function.Injective (sumIncl m n) := fun x y h =>
  Option.some_injective _ ((sumProj_sumIncl m n x).symm.trans
    ((congrArg (sumProj m n) h).trans (sumProj_sumIncl m n y)))

/-- The arcs and circles of a sum, by cutting out the joined pairs. -/
theorem tangleSum_eq_cutPairs :
    (∀ b, cutPairs (Sum.map S.edge T.edge) (joinPairs _ _) (sumIncl _ _ b) =
      sumIncl _ _ ((tangleSum S T).edge b)) ∧
    (tangleSum S T).loops =
      S.loops + T.loops + cutCount (Sum.map S.edge T.edge) (joinPairs _ _) := by
  refine ⟨fun b => ?_, ?_⟩
  · obtain ⟨b', hb'⟩ := exists_detach_detach_sumIncl S T b
    exact hb'.trans (congrArg _ (pull_eq (sumProj_sumIncl _ _) hb').symm)
  · have h2 : ∀ x, Sum.map S.edge T.edge (Sum.map S.edge T.edge x) = x := by
      rintro (x | x) <;> simp [S.edge_edge, T.edge_edge]
    have h : ∀ x, Sum.map S.edge T.edge x ≠ x := by
      rintro (x | x) <;> simp [S.edge_ne, T.edge_ne]
    show S.loops + T.loops + (if S.edge (Sum.inr endNE) = Sum.inr endSE ∧
      T.edge (Sum.inr endNW) = Sum.inr endSW then 1 else 0) = _
    simp only [cutCount, detach_eq_ite h2 h Sum.inl_ne_inr, Sum.map_inl, Sum.map_inr]
    have hS := S.edge_edge (Sum.inr endNE)
    grind

/-- The arcs and circles of a numerator closure, by cutting out the joined pairs. -/
theorem numerator_eq_cutPairs :
    (∀ b, cutPairs T.edge (closePairs _) (Sum.inl b) = Sum.inl ((numerator T).edge b)) ∧
    (numerator T).loops = T.loops + cutCount T.edge (closePairs _) :=
  ⟨detach_detach_inl T (e₁ := endNW) (e₁' := endNE) (e₂ := endSW) (e₂' := endSE) (by decide),
    by simp only [numerator, closeUp, cutCount, Nat.add_assoc, Nat.add_zero]⟩

/-- The pairs joined by the numerator closure of a sum. -/
abbrev cyclePairs (m n : ℕ) :
    List ((((Fin m × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) ⊕ ((Fin n × ZMod 4) ⊕ Fin 2 ⊕ Fin 2)) ×
      (((Fin m × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) ⊕ ((Fin n × ZMod 4) ⊕ Fin 2 ⊕ Fin 2))) :=
  joinPairs m n ++ [(Sum.inl (Sum.inr endNW), Sum.inr (Sum.inr endNE)),
    (Sum.inl (Sum.inr endSW), Sum.inr (Sum.inr endSE))]

/-- The arcs and circles of the numerator closure of a sum. -/
theorem numerator_tangleSum_eq_cutPairs :
    (∀ b, cutPairs (Sum.map S.edge T.edge) (cyclePairs _ _) (sumIncl _ _ (Sum.inl b)) =
      sumIncl _ _ (Sum.inl ((numerator (tangleSum S T)).edge b))) ∧
    (numerator (tangleSum S T)).loops =
      S.loops + T.loops + cutCount (Sum.map S.edge T.edge) (cyclePairs _ _) := by
  obtain ⟨he, hl⟩ := tangleSum_eq_cutPairs S T
  obtain ⟨hne, hnl⟩ := numerator_eq_cutPairs (tangleSum S T)
  obtain ⟨he', hl'⟩ := cutPairs_semiconj (sumIncl_injective S.numCrossings T.numCrossings)
    (closePairs _) he
  have hmap : (closePairs (S.numCrossings + T.numCrossings)).map
      (Prod.map (sumIncl S.numCrossings T.numCrossings) (sumIncl S.numCrossings T.numCrossings)) =
      [(Sum.inl (Sum.inr endNW), Sum.inr (Sum.inr endNE)),
        (Sum.inl (Sum.inr endSW), Sum.inr (Sum.inr endSE))] := by
    simp [closePairs, sumIncl]
  obtain ⟨hc, hk⟩ := cutPairs_append (Sum.map S.edge T.edge) (joinPairs _ _)
    ((closePairs (S.numCrossings + T.numCrossings)).map (Prod.map (sumIncl _ _) (sumIncl _ _)))
  rw [hmap] at hc hk
  refine ⟨fun b => ?_, ?_⟩
  · rw [cyclePairs, hc, ← hmap, he']
    exact congrArg _ (hne b)
  · rw [cyclePairs, hk, ← hmap, hl', hnl, hl, Nat.add_assoc]
    rfl

/-- The numerator closures of `S + T` and `T + S` differ by the numbering of the crossings. -/
theorem numerator_tangleSum_comm :
    (numerator (tangleSum S T)).Iso (numerator (tangleSum T S)) := by
  obtain ⟨he, hl⟩ := numerator_tangleSum_eq_cutPairs S T
  obtain ⟨he', hl'⟩ := numerator_tangleSum_eq_cutPairs T S
  have h2 : ∀ x, Sum.map T.edge S.edge (Sum.map T.edge S.edge x) = x := by
    rintro (x | x) <;> simp [S.edge_edge, T.edge_edge]
  have h : ∀ x, Sum.map T.edge S.edge x ≠ x := by
    rintro (x | x) <;> simp [S.edge_ne, T.edge_ne]
  obtain ⟨hs, hsl⟩ := cutPairs_semiconj (φ := Sum.swap)
    (Function.LeftInverse.injective Sum.swap_leftInverse) (cyclePairs S.numCrossings T.numCrossings)
    (e := Sum.map S.edge T.edge) (e' := Sum.map T.edge S.edge) (by rintro (x | x) <;> rfl)
  obtain ⟨hf, hfl⟩ := cutPairs_map_swap (cyclePairs T.numCrossings S.numCrossings) h2 h
    (by simp)
  obtain ⟨hp, hpl⟩ := cutPairs_perm_and
    (l := (cyclePairs T.numCrossings S.numCrossings).map Prod.swap)
    (l' := (cyclePairs S.numCrossings T.numCrossings).map (Prod.map Sum.swap Sum.swap))
    (by simpa [joinPairs] using List.perm_append_comm (l₁ := [_, _]) (l₂ := [_, _]))
    h2 h (by simp [pairPoints])
  refine (PD.iso_iff _ _).2 ⟨finAddFlip, fun _ => 0, ?_, fun c i => ?_, fun c i => ?_⟩
  · rw [hl, hl', ← hsl, ← hpl, hfl, Nat.add_comm S.loops]
  · have hincl : ∀ x : Fin (S.numCrossings + T.numCrossings) × ZMod 4,
        sumIncl T.numCrossings S.numCrossings (Sum.inl (finAddFlip x.1, x.2)) =
          Sum.swap (sumIncl S.numCrossings T.numCrossings (Sum.inl x)) := by
      rintro ⟨x, j⟩
      induction x using Fin.addCases <;> simp [sumIncl]
    refine Sum.inl_injective (sumIncl_injective T.numCrossings S.numCrossings ?_)
    simp only [add_zero]
    refine (he' (finAddFlip c, i)).symm.trans ?_
    refine Eq.trans ?_ (hincl ((numerator (tangleSum S T)).edge (c, i))).symm
    refine (congrArg _ (hincl (c, i))).trans ?_
    refine (congrFun (hf.symm.trans hp) _).trans ?_
    exact (hs _).trans (congrArg Sum.swap (he (c, i)))
  · simp only [add_zero]
    show PD.overOfOdd _ (finAddFlip c, i) = PD.overOfOdd _ (c, i)
    simp only [PD.overOfOdd]
    congr 1
    show (tangleSum T S).oddOver (finAddFlip c) = (tangleSum S T).oddOver c
    induction c using Fin.addCases <;> simp [tangleSum]

/-- A pairing cut at pairs in the left summand keeps the right summand. -/
theorem cutPairs_map_inl {α β : Type*} [DecidableEq α] [DecidableEq β] (f : β → β) :
    ∀ (l : List (α × α)) (e : α → α),
      cutPairs (Sum.map e f) (l.map (Prod.map Sum.inl Sum.inl)) = Sum.map (cutPairs e l) f ∧
        cutCount (Sum.map e f) (l.map (Prod.map Sum.inl Sum.inl)) = cutCount e l
  | [], _ => ⟨rfl, rfl⟩
  | (a, b) :: l, e => by
    have hd : detach (Sum.map e f) (Sum.inl a) (Sum.inl b) = Sum.map (detach e a b) f := by
      funext x
      rcases x with x | x
      · exact detach_semiconj Sum.inl_injective (fun _ => rfl) a b x
      · simp [detach, Equiv.swap_apply_of_ne_of_ne]
    obtain ⟨h₁, h₂⟩ := cutPairs_map_inl f l (detach e a b)
    simp only [List.map_cons, Prod.map_apply, cutPairs, cutCount, hd, h₁, h₂, Sum.map_inl,
      Sum.inl.injEq, and_self]

/-- A pairing cut at pairs in the right summand keeps the left summand. -/
theorem cutPairs_map_inr {α β : Type*} [DecidableEq α] [DecidableEq β] (f : β → β) :
    ∀ (l : List (α × α)) (e : α → α),
      cutPairs (Sum.map f e) (l.map (Prod.map Sum.inr Sum.inr)) = Sum.map f (cutPairs e l) ∧
        cutCount (Sum.map f e) (l.map (Prod.map Sum.inr Sum.inr)) = cutCount e l
  | [], _ => ⟨rfl, rfl⟩
  | (a, b) :: l, e => by
    have hd : detach (Sum.map f e) (Sum.inr a) (Sum.inr b) = Sum.map f (detach e a b) := by
      funext x
      rcases x with x | x
      · simp [detach, Equiv.swap_apply_of_ne_of_ne]
      · exact detach_semiconj Sum.inr_injective (fun _ => rfl) a b x
    obtain ⟨h₁, h₂⟩ := cutPairs_map_inr f l (detach e a b)
    simp only [List.map_cons, Prod.map_apply, cutPairs, cutCount, hd, h₁, h₂, Sum.map_inr,
      Sum.inr.injEq, and_self]

/-- The points of a sum of two diagrams and a third among those of the three. -/
abbrev leftIncl (m n k : ℕ) (x : (Fin (m + n + k) × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) :
    ((Fin m × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) ⊕
      (((Fin n × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) ⊕ ((Fin k × ZMod 4) ⊕ Fin 2 ⊕ Fin 2)) :=
  Equiv.sumAssoc _ _ _ (Sum.map (sumIncl m n) id (sumIncl (m + n) k x))

/-- The points of a diagram and a sum of two others among those of the three. -/
abbrev rightIncl (m n k : ℕ) (x : (Fin (m + (n + k)) × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) :
    ((Fin m × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) ⊕
      (((Fin n × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) ⊕ ((Fin k × ZMod 4) ⊕ Fin 2 ⊕ Fin 2)) :=
  Sum.map id (sumIncl n k) (sumIncl m (n + k) x)

/-- The pairs joined by the first of two sums. -/
abbrev firstJoins (m n k : ℕ) :
    List ((((Fin m × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) ⊕
      (((Fin n × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) ⊕ ((Fin k × ZMod 4) ⊕ Fin 2 ⊕ Fin 2))) ×
      (((Fin m × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) ⊕
      (((Fin n × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) ⊕ ((Fin k × ZMod 4) ⊕ Fin 2 ⊕ Fin 2)))) :=
  [(Sum.inl (Sum.inr endNE), Sum.inr (Sum.inl (Sum.inr endNW))),
    (Sum.inl (Sum.inr endSE), Sum.inr (Sum.inl (Sum.inr endSW)))]

/-- The pairs joined by the second of two sums. -/
abbrev secondJoins (m n k : ℕ) :
    List ((((Fin m × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) ⊕
      (((Fin n × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) ⊕ ((Fin k × ZMod 4) ⊕ Fin 2 ⊕ Fin 2))) ×
      (((Fin m × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) ⊕
      (((Fin n × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) ⊕ ((Fin k × ZMod 4) ⊕ Fin 2 ⊕ Fin 2)))) :=
  [(Sum.inr (Sum.inl (Sum.inr endNE)), Sum.inr (Sum.inr (Sum.inr endNW))),
    (Sum.inr (Sum.inl (Sum.inr endSE)), Sum.inr (Sum.inr (Sum.inr endSW)))]

/-- The arcs and circles of a sum bracketed to the left, by cutting out the joined pairs. -/
theorem leftSum_eq_cutPairs :
    (∀ b, cutPairs (Sum.map S.edge (Sum.map T.edge U.edge)) (firstJoins _ _ _ ++ secondJoins _ _ _)
      (leftIncl _ _ _ b) = leftIncl _ _ _ ((tangleSum (tangleSum S T) U).edge b)) ∧
    (tangleSum (tangleSum S T) U).loops = S.loops + T.loops + U.loops +
      cutCount (Sum.map S.edge (Sum.map T.edge U.edge))
        (firstJoins _ _ _ ++ secondJoins _ _ _) := by
  obtain ⟨he, hl⟩ := tangleSum_eq_cutPairs S T
  obtain ⟨he', hl'⟩ := tangleSum_eq_cutPairs (tangleSum S T) U
  obtain ⟨hi, hil⟩ := cutPairs_map_inl U.edge (joinPairs S.numCrossings T.numCrossings)
    (Sum.map S.edge T.edge)
  obtain ⟨hc, hcl⟩ := cutPairs_semiconj
    (φ := Sum.map (sumIncl S.numCrossings T.numCrossings) id)
    (Sum.map_injective.2 ⟨sumIncl_injective _ _, Function.injective_id⟩)
    (joinPairs (S.numCrossings + T.numCrossings) U.numCrossings)
    (e := Sum.map (tangleSum S T).edge U.edge)
    (e' := Sum.map (cutPairs (Sum.map S.edge T.edge) (joinPairs _ _)) U.edge)
    (by rintro (x | x)
        · exact congrArg Sum.inl (he x)
        · rfl)
  obtain ⟨hass, hassl⟩ := cutPairs_semiconj (φ := Equiv.sumAssoc _ _ _) (Equiv.injective _)
    ((joinPairs S.numCrossings T.numCrossings).map (Prod.map Sum.inl Sum.inl) ++
      (joinPairs (S.numCrossings + T.numCrossings) U.numCrossings).map
        (Prod.map (Sum.map (sumIncl _ _) id) (Sum.map (sumIncl _ _) id)))
    (e := Sum.map (Sum.map S.edge T.edge) U.edge)
    (e' := Sum.map S.edge (Sum.map T.edge U.edge)) (by rintro ((x | x) | x) <;> rfl)
  have hL : ((joinPairs S.numCrossings T.numCrossings).map (Prod.map Sum.inl Sum.inl) ++
      (joinPairs (S.numCrossings + T.numCrossings) U.numCrossings).map
        (Prod.map (Sum.map (sumIncl _ _) id) (Sum.map (sumIncl _ _) id))).map
          (Prod.map (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _)) =
      firstJoins S.numCrossings T.numCrossings U.numCrossings ++ secondJoins _ _ _ := by
    simp [joinPairs, sumIncl]
  obtain ⟨ha, hal⟩ := cutPairs_append (Sum.map (Sum.map S.edge T.edge) U.edge)
    ((joinPairs S.numCrossings T.numCrossings).map (Prod.map Sum.inl Sum.inl))
    ((joinPairs (S.numCrossings + T.numCrossings) U.numCrossings).map
      (Prod.map (Sum.map (sumIncl _ _) id) (Sum.map (sumIncl _ _) id)))
  rw [hL] at hass hassl
  refine ⟨fun b => ?_, ?_⟩
  · rw [hass, ha, hi]
    exact congrArg _ ((hc _).trans (congrArg _ (he' b)))
  · rw [hl', hl, hassl, hal, hil, hi]
    have e2 : cutCount (Sum.map (tangleSum S T).edge U.edge)
        (joinPairs (tangleSum S T).numCrossings U.numCrossings) = _ := hcl.symm
    omega

/-- The arcs and circles of a sum bracketed to the right, by cutting out the joined pairs. -/
theorem rightSum_eq_cutPairs :
    (∀ b, cutPairs (Sum.map S.edge (Sum.map T.edge U.edge)) (secondJoins _ _ _ ++ firstJoins _ _ _)
      (rightIncl _ _ _ b) = rightIncl _ _ _ ((tangleSum S (tangleSum T U)).edge b)) ∧
    (tangleSum S (tangleSum T U)).loops = S.loops + T.loops + U.loops +
      cutCount (Sum.map S.edge (Sum.map T.edge U.edge))
        (secondJoins _ _ _ ++ firstJoins _ _ _) := by
  obtain ⟨he, hl⟩ := tangleSum_eq_cutPairs T U
  obtain ⟨he', hl'⟩ := tangleSum_eq_cutPairs S (tangleSum T U)
  obtain ⟨hi, hil⟩ := cutPairs_map_inr S.edge (joinPairs T.numCrossings U.numCrossings)
    (Sum.map T.edge U.edge)
  obtain ⟨hc, hcl⟩ := cutPairs_semiconj
    (φ := Sum.map id (sumIncl T.numCrossings U.numCrossings))
    (Sum.map_injective.2 ⟨Function.injective_id, sumIncl_injective _ _⟩)
    (joinPairs S.numCrossings (T.numCrossings + U.numCrossings))
    (e := Sum.map S.edge (tangleSum T U).edge)
    (e' := Sum.map S.edge (cutPairs (Sum.map T.edge U.edge) (joinPairs _ _)))
    (by rintro (x | x)
        · rfl
        · exact congrArg Sum.inr (he x))
  have hL : (joinPairs T.numCrossings U.numCrossings).map (Prod.map Sum.inr Sum.inr) ++
      (joinPairs S.numCrossings (T.numCrossings + U.numCrossings)).map
        (Prod.map (Sum.map id (sumIncl _ _)) (Sum.map id (sumIncl _ _))) =
      secondJoins S.numCrossings T.numCrossings U.numCrossings ++ firstJoins _ _ _ := by
    simp [joinPairs, sumIncl]
  obtain ⟨ha, hal⟩ := cutPairs_append (Sum.map S.edge (Sum.map T.edge U.edge))
    ((joinPairs T.numCrossings U.numCrossings).map (Prod.map Sum.inr Sum.inr))
    ((joinPairs S.numCrossings (T.numCrossings + U.numCrossings)).map
      (Prod.map (Sum.map id (sumIncl _ _)) (Sum.map id (sumIncl _ _))))
  rw [hL] at ha hal
  refine ⟨fun b => ?_, ?_⟩
  · rw [ha, hi]
    exact (hc _).trans (congrArg _ (he' b))
  · rw [hl', hl, hal, hil, hi]
    have e2 : cutCount (Sum.map S.edge (tangleSum T U).edge)
        (joinPairs S.numCrossings (tangleSum T U).numCrossings) = _ := hcl.symm
    omega

/-- The two bracketings name the points of the three summands alike. -/
theorem rightIncl_cast (m n k : ℕ) (x : (Fin (m + n + k) × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) :
    rightIncl m n k (Sum.map (Prod.map (Fin.cast (Nat.add_assoc m n k)) id) id x) =
      leftIncl m n k x := by
  rcases x with ⟨x, j⟩ | e | e
  · induction x using Fin.addCases with
    | left x =>
      induction x using Fin.addCases with
      | left x =>
        have hx : (x : ℕ) < m + n := by omega
        simp [rightIncl, leftIncl, sumIncl, hx]
      | right x => simp [rightIncl, leftIncl, sumIncl]
    | right x =>
      have hx : ¬ m + n + (x : ℕ) < m := by omega
      have hx' : m + n + (x : ℕ) - m = n + x := by omega
      simp [rightIncl, leftIncl, sumIncl, hx, hx']
  · fin_cases e <;> simp [rightIncl, leftIncl, sumIncl]
  · fin_cases e <;> simp [rightIncl, leftIncl, sumIncl]

/-- The sum of tangle diagrams is associative, as codes. -/
theorem tangleSum_assoc : tangleSum (tangleSum S T) U = tangleSum S (tangleSum T U) := by
  have h2 : ∀ x, Sum.map S.edge (Sum.map T.edge U.edge)
      (Sum.map S.edge (Sum.map T.edge U.edge) x) = x := by
    rintro (x | x | x) <;> simp [S.edge_edge, T.edge_edge, U.edge_edge]
  have h : ∀ x, Sum.map S.edge (Sum.map T.edge U.edge) x ≠ x := by
    rintro (x | x | x) <;> simp [S.edge_ne, T.edge_ne, U.edge_ne]
  obtain ⟨he, hl⟩ := leftSum_eq_cutPairs S T U
  obtain ⟨he', hl'⟩ := rightSum_eq_cutPairs S T U
  obtain ⟨hp, hpl⟩ := cutPairs_perm_and (List.perm_append_comm
    (l₁ := firstJoins S.numCrossings T.numCrossings U.numCrossings)
    (l₂ := secondJoins _ _ _)) h2 h (by simp [pairPoints])
  have hincl := rightIncl_cast S.numCrossings T.numCrossings U.numCrossings
  refine TangleB.PD.eq_of_cast (Nat.add_assoc _ _ _) (fun x => ?_) (fun c => ?_)
    (by rw [hl, hl', hpl])
  · have hinj : Function.Injective
        (rightIncl S.numCrossings T.numCrossings U.numCrossings) :=
      (Sum.map_injective.2 ⟨Function.injective_id, sumIncl_injective _ _⟩).comp
        (sumIncl_injective _ _)
    refine hinj ((hincl _).trans ?_)
    refine (he x).symm.trans ((congrFun hp _).trans ?_)
    exact (congrArg _ (hincl x).symm).trans (he' _)
  · show (tangleSum (tangleSum S T) U).oddOver c =
      (tangleSum S (tangleSum T U)).oddOver (Fin.cast _ c)
    induction c using Fin.addCases with
    | left x =>
      induction x using Fin.addCases <;> simp [tangleSum]
      all_goals omega
    | right x =>
      simp [tangleSum]
      grind

end Diagram
