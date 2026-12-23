/-
The arcs of a row of tangles and of its numerator closure.
-/
import Canon.Lemmas.Diagram.Montesinos.Closure
import Canon.Lemmas.Diagram.TangleSumCycle
import Canon.Lemmas.Diagram.TangleSumTwist

/-!
# The arcs of a row of tangles

An arc of a row of linked tangles, or of its numerator closure, lies in one of the tangles or
runs from one of them to the next through the ends that are joined.

## Main definitions

* `Diagram.Montesinos.IsOpenRow`, `Diagram.Montesinos.IsClosedRow`: the crossings and arcs of a
  row and of its closure.

## Main results

* `Diagram.Montesinos.exists_isClosedRow`: the numerator closure of a row of linked tangles.
-/

namespace Diagram.Montesinos

open Sum (inl inr)

variable {S T : TangleB.PD 2 2}

/-- The arcs at a crossing of the first summand. -/
theorem tangleSum_edge_castAdd (c : Fin S.numCrossings)
    (i : ZMod 4) :
    (∀ c' i', S.edge (inl (c, i)) = inl (c', i') →
      (tangleSum S T).edge (inl (Fin.castAdd _ c, i)) = inl (Fin.castAdd _ c', i')) ∧
    (∀ z, (z = endNW ∨ z = endSW) → S.edge (inl (c, i)) = inr z →
      (tangleSum S T).edge (inl (Fin.castAdd _ c, i)) = inr z) ∧
    ∀ z z', (z = endNE ∧ z' = endNW ∨ z = endSE ∧ z' = endSW) → S.edge (inl (c, i)) = inr z →
      ∀ c' i', T.edge (inr z') = inl (c', i') →
        (tangleSum S T).edge (inl (Fin.castAdd _ c, i)) = inl (Fin.natAdd _ c', i') := by
  have hx : sumIncl S.numCrossings T.numCrossings (inl (Fin.castAdd _ c, i)) =
      inl (inl (c, i)) := by simp [sumIncl]
  have h2 := edge_map_edge_map S T
  have hne := edge_map_ne S T
  have h21 := detach_detach h2 (inl (inr endNE) : S.Dart ⊕ T.Dart) (inr (inr endNW))
  have hne1 := detach_ne hne (inl (inr endNE) : S.Dart ⊕ T.Dart) (inr (inr endNW))
  have conclude : ∀ x', detach (detach (Sum.map S.edge T.edge) (inl (inr endNE)) (inr (inr endNW)))
      (inl (inr endSE)) (inr (inr endSW)) (inl (inl (c, i))) = sumIncl _ _ x' →
      (tangleSum S T).edge (inl (Fin.castAdd _ c, i)) = x' := fun x' h => by
    refine sumIncl_injective _ _ ?_
    exact (sumIncl_edge S T _).trans ((congrArg _ hx).trans h)
  refine ⟨fun c' i' h => ?_, fun z hz h => ?_, fun z z' hz h c' i' h' => ?_⟩
  · refine conclude _ ?_
    refine Eq.trans ?_ (show inl (inl (c', i')) = sumIncl S.numCrossings T.numCrossings (inl (Fin.castAdd _ c', i')) by
      simp [sumIncl])
    exact detach_of_pair h21 (detach_of_pair h2 (by simp [h]) (by simp) (by simp) (by simp)
      (by simp)) (by simp) (by simp) (by simp) (by simp)
  · refine conclude _ ?_
    rcases hz with rfl | rfl
    · refine Eq.trans ?_ (show inl (inr endNW) = sumIncl S.numCrossings T.numCrossings (inr endNW) by   simp [sumIncl])
      exact detach_of_pair h21 (detach_of_pair h2 (by simp [h]) (by simp) (by simp) (by simp)
        (by simp)) (by simp) (by simp) (by simp) (by simp)
    · refine Eq.trans ?_ (show inl (inr endSW) = sumIncl S.numCrossings T.numCrossings (inr endSW) by   simp [sumIncl])
      exact detach_of_pair h21 (detach_of_pair h2 (by simp [h]) (by simp) (by simp) (by simp)
        (by simp)) (by simp) (by simp) (by simp) (by simp)
  · refine conclude _ ?_
    refine Eq.trans ?_ (show inr (inl (c', i')) = sumIncl S.numCrossings T.numCrossings (inl (Fin.natAdd _ c', i')) by
      simp [sumIncl])
    have hSz : S.edge (inr z) = inl (c, i) := by rw [← h, S.edge_edge]
    rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h1 := detach_partner h2 hne (a := inl (inr endNE)) (b := inr (inr endNW)) (by simp)
      simp only [Sum.map_inl, Sum.map_inr, hSz, h'] at h1
      exact detach_of_pair h21 h1 (by simp) (by simp) (by simp) (by simp)
    · have ha : detach (Sum.map S.edge T.edge) (inl (inr endNE)) (inr (inr endNW))
          (inl (inr endSE)) = inl (inl (c, i)) :=
        detach_of_pair h2 (by simp [hSz]) (by simp) (by simp) (by simp) (by simp)
      have hb : detach (Sum.map S.edge T.edge) (inl (inr endNE)) (inr (inr endNW))
          (inr (inr endSW)) = inr (inl (c', i')) :=
        detach_of_pair h2 (by simp [h']) (by simp) (by simp) (by simp) (by simp)
      have h1 := detach_partner h21 hne1 (a := inl (inr endSE)) (b := inr (inr endSW)) (by simp)
      rwa [ha, hb] at h1

/-- The arcs at a crossing of the second summand, away from the joined ends. -/
theorem tangleSum_edge_natAdd (c : Fin T.numCrossings) (i : ZMod 4) :
    (∀ c' i', T.edge (inl (c, i)) = inl (c', i') →
      (tangleSum S T).edge (inl (Fin.natAdd _ c, i)) = inl (Fin.natAdd _ c', i')) ∧
    ∀ z, (z = endNE ∨ z = endSE) → T.edge (inl (c, i)) = inr z →
      (tangleSum S T).edge (inl (Fin.natAdd _ c, i)) = inr z := by
  have hx : sumIncl S.numCrossings T.numCrossings (inl (Fin.natAdd _ c, i)) =
      inr (inl (c, i)) := by simp [sumIncl]
  have h2 := edge_map_edge_map S T
  have h21 := detach_detach h2 (inl (inr endNE) : S.Dart ⊕ T.Dart) (inr (inr endNW))
  have conclude : ∀ x', detach (detach (Sum.map S.edge T.edge) (inl (inr endNE)) (inr (inr endNW)))
      (inl (inr endSE)) (inr (inr endSW)) (inr (inl (c, i))) = sumIncl _ _ x' →
      (tangleSum S T).edge (inl (Fin.natAdd _ c, i)) = x' := fun x' h => by
    refine sumIncl_injective _ _ ?_
    exact (sumIncl_edge S T _).trans ((congrArg _ hx).trans h)
  refine ⟨fun c' i' h => ?_, fun z hz h => ?_⟩
  · refine conclude _ ?_
    refine Eq.trans ?_ (show inr (inl (c', i')) = sumIncl S.numCrossings T.numCrossings (inl (Fin.natAdd _ c', i')) by
      simp [sumIncl])
    exact detach_of_pair h21 (detach_of_pair h2 (by simp [h]) (by simp) (by simp) (by simp)
      (by simp)) (by simp) (by simp) (by simp) (by simp)
  · refine conclude _ ?_
    rcases hz with rfl | rfl
    · refine Eq.trans ?_ (show inr (inr endNE) = sumIncl S.numCrossings T.numCrossings (inr endNE) by   simp [sumIncl])
      exact detach_of_pair h21 (detach_of_pair h2 (by simp [h]) (by simp) (by simp) (by simp)
        (by simp)) (by simp) (by simp) (by simp) (by simp)
    · refine Eq.trans ?_ (show inr (inr endSE) = sumIncl S.numCrossings T.numCrossings (inr endSE) by   simp [sumIncl])
      exact detach_of_pair h21 (detach_of_pair h2 (by simp [h]) (by simp) (by simp) (by simp)
        (by simp)) (by simp) (by simp) (by simp) (by simp)

/-- The row `R` of the tangles `X`, whose crossings are placed in it by `ρ`. -/
structure IsOpenRow {n : ℕ} (R : TangleB.PD 2 2) (X : Fin (n + 1) → TangleB.PD 2 2)
    (ρ : ∀ k, Fin (X k).numCrossings → Fin R.numCrossings) : Prop where
  bijective : Function.Bijective fun p : Σ k, Fin (X k).numCrossings => ρ p.1 p.2
  oddOver : ∀ k c, R.oddOver (ρ k c) = (X k).oddOver c
  inner : ∀ k c i c' i', (X k).edge (inl (c, i)) = inl (c', i') →
    R.edge (inl (ρ k c, i)) = inl (ρ k c', i')
  first : ∀ c i z, (z = endNW ∨ z = endSW) → (X 0).edge (inl (c, i)) = inr z →
    R.edge (inl (ρ 0 c, i)) = inr z
  last : ∀ c i z, (z = endNE ∨ z = endSE) → (X (Fin.last n)).edge (inl (c, i)) = inr z →
    R.edge (inl (ρ _ c, i)) = inr z
  join : ∀ (k : Fin n) c i z z', (z = endNE ∧ z' = endNW ∨ z = endSE ∧ z' = endSW) →
    (X k.castSucc).edge (inl (c, i)) = inr z → ∀ c' i', (X k.succ).edge (inr z') = inl (c', i') →
      R.edge (inl (ρ _ c, i)) = inl (ρ _ c', i')

/-- The crossingless tangle after a row changes nothing. -/
theorem exists_isOpenRow : ∀ {n : ℕ} (X : Fin (n + 1) → TangleB.PD 2 2),
    (∀ k, IsLinked (X k)) →
      ∃ ρ, IsOpenRow ((List.ofFn X).foldr tangleSum zeroTangle) X ρ ∧
        IsLinked ((List.ofFn X).foldr tangleSum zeroTangle)
  | 0, X, hX => by
    have hR : (List.ofFn X).foldr tangleSum zeroTangle = X 0 := by simp [tangleSum_rightUnit]
    rw [hR]
    have h0 : ∀ k : Fin 1, k = 0 := fun k => Subsingleton.elim _ _
    refine ⟨fun k c => Fin.cast (congrArg (fun j => (X j).numCrossings) (h0 k)) c,
      ⟨⟨fun p q h => ?_, fun c => ⟨⟨0, c⟩, rfl⟩⟩, fun k c => ?_, fun k c i c' i' h => ?_,
        fun c i z _ h => h, fun c i z _ h => h, fun k => k.elim0⟩, hX 0⟩
    · obtain ⟨k, c⟩ := p
      obtain ⟨k', c'⟩ := q
      obtain rfl := h0 k
      obtain rfl := h0 k'
      simpa using h
    · obtain rfl := h0 k
      rfl
    · obtain rfl := h0 k
      exact h
  | n + 1, X, hX => by
    obtain ⟨ρ, hρ, hT⟩ := exists_isOpenRow (fun k => X k.succ) fun k => hX _
    rw [List.ofFn_succ, List.foldr_cons]
    generalize (List.ofFn fun k => X k.succ).foldr tangleSum zeroTangle = R at ρ hρ hT ⊢
    refine ⟨fun k => Fin.cases (motive := fun k => Fin (X k).numCrossings →
      Fin (tangleSum (X 0) R).numCrossings) (fun c => Fin.castAdd _ c)
      (fun j c => Fin.natAdd _ (ρ j c)) k, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, (hX 0).tangleSum hT⟩
    · refine ⟨fun p q h => ?_, fun c => ?_⟩
      · obtain ⟨k, c⟩ := p
        obtain ⟨k', c'⟩ := q
        induction k using Fin.cases with
        | zero =>
          induction k' using Fin.cases with
          | zero =>
            change Fin.castAdd _ c = Fin.castAdd _ c' at h
            rw [Fin.castAdd_inj.1 h]
          | succ j' =>
            change Fin.castAdd _ c = Fin.natAdd _ (ρ j' c') at h
            simp [Fin.ext_iff] at h
            omega
        | succ j =>
          induction k' using Fin.cases with
          | zero =>
            change Fin.natAdd _ (ρ j c) = Fin.castAdd _ c' at h
            simp [Fin.ext_iff] at h
            omega
          | succ j' =>
            change Fin.natAdd _ (ρ j c) = Fin.natAdd _ (ρ j' c') at h
            have := hρ.bijective.1 (a₁ := ⟨j, c⟩) (a₂ := ⟨j', c'⟩) (Fin.natAdd_injective _ _ h)
            cases this
            rfl
      · refine Fin.addCases (fun d => ?_) (fun d => ?_) c
        · exact ⟨⟨0, d⟩, rfl⟩
        · obtain ⟨⟨j, e⟩, he⟩ := hρ.bijective.2 d
          exact ⟨⟨j.succ, e⟩, congrArg (Fin.natAdd _) he⟩
    · intro k
      induction k using Fin.cases with
      | zero => exact fun c => oddOver_tangleSum_castAdd _ _ c
      | succ j => exact fun c => (oddOver_tangleSum_natAdd _ _ _).trans (hρ.oddOver j c)
    · intro k
      induction k using Fin.cases with
      | zero => exact fun c i c' i' h => (tangleSum_edge_castAdd c i).1 c' i' h
      | succ j =>
        exact fun c i c' i' h => (tangleSum_edge_natAdd _ i).1 _ i' (hρ.inner j c i c' i' h)
    · exact fun c i z hz h => (tangleSum_edge_castAdd c i).2.1 z hz h
    · intro c i z hz h
      exact (tangleSum_edge_natAdd _ i).2 z hz (hρ.last c i z hz h)
    · intro k
      induction k using Fin.cases with
      | zero =>
        intro c i z z' hz h c' i' h'
        refine (tangleSum_edge_castAdd c i).2.2 z z' hz h _ i' ?_
        have h1 : (X (Fin.succ 0)).edge (inl (c', i')) = inr z' := by
          rw [← h']; exact (X _).edge_edge _
        have h2 := hρ.first c' i' z' (by rcases hz with ⟨-, e⟩ | ⟨-, e⟩ <;> simp [e]) h1
        rw [← h2]
        exact R.edge_edge _
      | succ j =>
        exact fun c i z z' hz h c' i' h' =>
          (tangleSum_edge_natAdd _ i).1 _ i' (hρ.join j c i z z' hz h c' i' h')

/-- The closed row `P` of the tangles `X`, whose crossings are placed in it by `ρ`. -/
structure IsClosedRow {n : ℕ} (P : PD) (X : Fin (n + 1) → TangleB.PD 2 2)
    (ρ : ∀ k, Fin (X k).numCrossings → P.Crossing) : Prop where
  bijective : Function.Bijective fun p : Σ k, Fin (X k).numCrossings => ρ p.1 p.2
  oddOver : ∀ k c, P.oddOver (ρ k c) = (X k).oddOver c
  inner : ∀ k c i c' i', (X k).edge (inl (c, i)) = inl (c', i') →
    P.edge (ρ k c, i) = (ρ k c', i')
  join : ∀ k c i z z', (z = endNE ∧ z' = endNW ∨ z = endSE ∧ z' = endSW) →
    (X k).edge (inl (c, i)) = inr z → ∀ c' i', (X (k + 1)).edge (inr z') = inl (c', i') →
      P.edge (ρ k c, i) = (ρ _ c', i')

/-- **The closure of a row of linked tangles.** -/
theorem exists_isClosedRow {n : ℕ} (X : Fin (n + 1) → TangleB.PD 2 2)
    (hX : ∀ k, IsLinked (X k)) :
    ∃ ρ, IsClosedRow (numerator ((List.ofFn X).foldr tangleSum zeroTangle)) X ρ := by
  obtain ⟨ρ, hρ, hR⟩ := exists_isOpenRow X hX
  generalize (List.ofFn X).foldr tangleSum zeroTangle = R at ρ hρ hR ⊢
  have h21 := detach_detach R.edge_edge (inr endNW : R.Dart) (inr endNE)
  have hne1 := detach_ne R.edge_ne (inr endNW : R.Dart) (inr endNE)
  have keep : ∀ (d d' : (numerator R).Dart), R.edge (inl d) = inl d' →
      (numerator R).edge d = d' := fun d d' h => by
    refine Sum.inl_injective (β := Fin 2 ⊕ Fin 2) ((inl_edge_numerator R d).trans ?_)
    exact detach_of_pair h21 (detach_of_pair R.edge_edge h Sum.inl_ne_inr Sum.inl_ne_inr
      Sum.inl_ne_inr Sum.inl_ne_inr) Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr
  refine ⟨ρ, hρ.bijective, fun k c => (oddOver_numerator R _).trans (hρ.oddOver k c),
    fun k c i c' i' h => keep _ _ (hρ.inner k c i c' i' h), fun k => ?_⟩
  induction k using Fin.lastCases with
  | cast k =>
    rw [show k.castSucc + 1 = k.succ from Fin.coeSucc_eq_succ]
    exact fun c i z z' hz h c' i' h' => keep _ _ (hρ.join k c i z z' hz h c' i' h')
  | last =>
    rw [Fin.last_add_one]
    intro c i z z' hz h c' i' h'
    have hl : R.edge (inr z) = inl (ρ _ c, i) := by
      rw [← hρ.last c i z (by rcases hz with ⟨e, -⟩ | ⟨e, -⟩ <;> simp [e]) h, R.edge_edge]
    have h1 : (X 0).edge (inl (c', i')) = inr z' := by rw [← h']; exact (X 0).edge_edge _
    have hf : R.edge (inr z') = inl (ρ 0 c', i') := by
      rw [← hρ.first c' i' z' (by rcases hz with ⟨-, e⟩ | ⟨-, e⟩ <;> simp [e]) h1, R.edge_edge]
    refine Sum.inl_injective (β := Fin 2 ⊕ Fin 2) ((inl_edge_numerator R _).trans ?_)
    rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h := detach_partner R.edge_edge R.edge_ne (a := inr endNW) (b := inr endNE) (by simp)
      rw [hf, hl] at h
      exact detach_of_pair h21 ((congrArg _ h.symm).trans (detach_detach R.edge_edge _ _ _))
        Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr
    · have ha : detach R.edge (inr endNW) (inr endNE) (inr endSE) = inl (ρ _ c, i) :=
        detach_of_pair R.edge_edge hl (by simp) (by simp) (by simp) (by simp)
      have hb : detach R.edge (inr endNW) (inr endNE) (inr endSW) = inl (ρ 0 c', i') :=
        detach_of_pair R.edge_edge hf (by simp) (by simp) (by simp) (by simp)
      have h := detach_partner h21 hne1 (a := inr endSW) (b := inr endSE) (by simp)
      rw [ha, hb] at h
      exact (congrArg _ h.symm).trans (detach_detach h21 _ _ _)

end Diagram.Montesinos
