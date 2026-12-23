/-
Exchange, antisymmetry, linearity and IHX for the values at leaf data.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LeafData

/-!
# Relations among brackets by the linking of leaves

The four relations among brackets of small cobordisms, substituted, say that the value at leaf
data is unchanged by permuting the pairs, changes sign when two leaves of a pair are exchanged,
is additive in the linking of one leaf, so ignores framings of leaves, and satisfies IHX when
two leaves link each other only.

## Main results

* `FiniteTypeFoundations.LeafCalculus.leafValue_perm`, `leafValue_swap`.
* `FiniteTypeFoundations.LeafCalculus.leafValue_add`, `leafValue_congr`.
* `FiniteTypeFoundations.PairCalculus.leafValue_ihx`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Matrix

variable {g f k : ℕ}

/-- Renaming the pairs. -/
abbrev renamePairs (e : Fin k → Fin k) : LeafIndex g f k → LeafIndex g f k :=
  Sum.map id (Prod.map e id)

/-- A substitution fixing the arcs keeps leaf data. -/
theorem IsLeafData.submatrix {D : Matrix (LeafIndex g f k) (LeafIndex g f k) ℤ} (hD : IsLeafData D)
    {σ : LeafIndex g f k → LeafIndex g f k} (hσ : ∀ x, σ (Sum.inl x) = Sum.inl x) :
    IsLeafData (D.submatrix σ σ) where
  symm := hD.symm.submatrix σ
  top x y := by simp [hσ, hD.top]

section place

variable {n a j : ℕ}

/-- The position of a leaf in one of the `j` pairs from `a` on. -/
theorem placeSlot_inside {w : Fin k} (i : Fin 3) {o : ℕ} (ho : o < j) (hw : (w : ℕ) = a + o) :
    placeSlot (g := g) (f := f) a (0 + 3 * j) (Sum.inr (w, i)) =
      some ⟨i + 3 * o, by omega⟩ := by
  simp only [placeSlot]
  rw [dif_pos (by omega)]
  exact congrArg some (Fin.ext (by simp only; omega))

/-- The leaves of the other pairs have no position. -/
theorem placeSlot_outside {w : Fin k} (i : Fin 3) (hw : (w : ℕ) < a ∨ a + j ≤ w) :
    placeSlot (g := g) (f := f) a (0 + 3 * j) (Sum.inr (w, i)) = none :=
  dif_neg (by omega)

/-- The terms of a leaf in one of the pairs. -/
theorem placeTerms_inside {w : Fin k} (i : Fin 3) {o : ℕ} (ho : o < j) (hw : (w : ℕ) = a + o)
    {l : List (ℕ × ℕ)} {S : Finset (Fin n)}
    (hS : Finset.univ.filter (fun z : Fin n => ((z : ℕ), (i : ℕ) + 3 * o) ∈ l) = S) :
    placeTerms (g := g) (f := f) (m := 0 + 3 * j) a l (Sum.inr (w, i)) =
      S.map ⟨Sum.inr, Sum.inr_injective⟩ := by
  rw [placeTerms, placeSlot_inside i ho hw, ← hS]
  rfl

/-- The terms of a leaf in another pair. -/
theorem placeTerms_outside {w : Fin k} (i : Fin 3) (hw : (w : ℕ) < a ∨ a + j ≤ w)
    (l : List (ℕ × ℕ)) :
    placeTerms (g := g) (f := f) (n := n) (m := 0 + 3 * j) a l (Sum.inr (w, i)) =
      {Sum.inl (Sum.inr (w, i))} := by
  rw [placeTerms, placeSlot_outside i hw]
  rfl

/-- An arc stands for itself. -/
theorem placeTerms_arc (c : ArcIndex g f) (m : ℕ) (l : List (ℕ × ℕ)) :
    placeTerms (k := k) (n := n) (m := m) a l (Sum.inl c) = {Sum.inl (Sum.inl c)} :=
  rfl

end place

section leaf

variable {E Y : LagrangianClass 3 0} (hP : LeafCalculus E Y)
  {D : Matrix (LeafIndex g f k) (LeafIndex g f k) ℤ}

include hP

/-- Two neighbouring pairs may be exchanged. -/
theorem LeafCalculus.leafValue_swap_adjacent (hD : IsLeafData D) (v v' : Fin k)
    (hv : (v' : ℕ) = v + 1) :
    leafValue E Y (D.submatrix (renamePairs (Equiv.swap v v')) (renamePairs (Equiv.swap v v'))) =
      leafValue E Y D := by
  have hvv : v ≠ v' := fun h => by rw [h] at hv; omega
  let θ : LeafIndex g f k ⊕ Fin 6 → LeafIndex g f k := Sum.elim id fun z =>
    Sum.inr (if (z : ℕ) < 3 then v else v', ⟨(z : ℕ) % 3, Nat.mod_lt _ (by norm_num)⟩)
  have key : ∀ (l : List (ℕ × ℕ)) (e : Equiv.Perm (Fin 2)),
      (∀ (o : Fin 2) (i : Fin 3) (z : Fin 6), ((z : ℕ), (i : ℕ) + 3 * (o : ℕ)) ∈ l ↔
        (z : ℕ) = i + 3 * (e o : ℕ)) →
      ∀ (σ : Fin k → Fin k), (∀ w, w ≠ v → w ≠ v' → σ w = w) →
        σ v = ![v, v'] (e 0) → σ v' = ![v, v'] (e 1) →
      placedData (v : ℕ) (0 + 3 * 2) l [] D θ = D.submatrix (renamePairs σ) (renamePairs σ) := by
    intro l e hl σ hσ h0 h1
    refine placedData_eq_submatrix _ _ fun c => ?_
    rcases c with c | ⟨w, i⟩
    · exact ⟨_, placeTerms_arc c _ l, rfl⟩
    have hval : ∀ (o : Fin 2) (i : Fin 3),
        θ (Sum.inr ⟨(i : ℕ) + 3 * (o : ℕ), by omega⟩) = Sum.inr (![v, v'] o, i) := fun o i => by
      fin_cases o <;> simp [θ, Nat.mod_eq_of_lt i.isLt]
    by_cases h : w = v ∨ w = v'
    · obtain ⟨o, ho, hσo⟩ : ∃ o : Fin 2, (w : ℕ) = v + o ∧ σ w = ![v, v'] (e o) := by
        rcases h with rfl | rfl
        exacts [⟨0, rfl, h0⟩, ⟨1, hv, h1⟩]
      refine ⟨Sum.inr ⟨i + 3 * (e o : ℕ), by omega⟩, ?_, ?_⟩
      · rw [placeTerms_inside i o.isLt ho (S := {⟨i + 3 * (e o : ℕ), by omega⟩})
          (by ext z; simp [hl o i z, Fin.ext_iff]), Finset.map_singleton]
        rfl
      · rw [hval]
        simp [hσo]
    · push Not at h
      refine ⟨_, placeTerms_outside i ?_ l, ?_⟩
      · have := Fin.val_ne_of_ne h.1
        have := Fin.val_ne_of_ne h.2
        omega
      · simp [θ, hσ w h.1 h.2]
  have h := hP.sum_leafValue_eq_zero (n := 6) (j := 2) v (k - v - 2) (by omega) ![(1 : ℚ), -1]
    ![[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5)],
      [(0, 3), (1, 4), (2, 5), (3, 0), (4, 1), (5, 2)]]
    ![[], []] (fun i => by fin_cases i <;> simp)
    (fun μ hμ M₀ hM => by
      simpa [Fin.sum_univ_two, sub_eq_add_neg] using
        hP.swapGraphs M₀ (μ 0) (μ 1) (hμ 0) (hμ 1) (hM 0 ∅))
    D θ hD.symm fun x y => hD.top x y
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [key _ 1 (by decide) id (fun _ _ _ => rfl) rfl rfl,
    key _ (Equiv.swap 0 1) (by decide) (Equiv.swap v v')
      (fun w h h' => Equiv.swap_apply_of_ne_of_ne h h') (by simp) (by simp)] at h
  rw [one_smul, neg_one_smul, add_neg_eq_zero] at h
  simpa [renamePairs] using h.symm

/-- **The pairs may be permuted.** -/
theorem LeafCalculus.leafValue_perm (hD : IsLeafData D) (e : Equiv.Perm (Fin k)) :
    leafValue E Y (D.submatrix (renamePairs e) (renamePairs e)) = leafValue E Y D := by
  rcases k with _ | k
  · rw [Subsingleton.elim e 1]
    simp [renamePairs]
  induction (Equiv.Perm.mclosure_swap_castSucc_succ k ▸ Submonoid.mem_top e :
    e ∈ Submonoid.closure (Set.range fun i : Fin k => Equiv.swap i.castSucc i.succ))
    using Submonoid.closure_induction generalizing D with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hP.leafValue_swap_adjacent hD _ _ (by simp)
  | one => simp [renamePairs]
  | mul x y _ _ hx hy =>
    have h := hy (hD.submatrix (σ := renamePairs x) fun _ => rfl)
    rw [hx hD, Matrix.submatrix_submatrix] at h
    simpa [renamePairs, Sum.map_comp_map, Prod.map_comp_map] using h

/-- Exchanging two neighbouring leaves of a pair changes the sign. -/
theorem LeafCalculus.leafValue_swap_neighbours (hD : IsLeafData D) (v : Fin k) (i i' : Fin 3)
    (hi : (i = 0 ∧ i' = 1) ∨ (i = 1 ∧ i' = 2)) :
    leafValue E Y (D.submatrix (Equiv.swap (Sum.inr (v, i)) (Sum.inr (v, i')))
      (Equiv.swap (Sum.inr (v, i)) (Sum.inr (v, i')))) = -leafValue E Y D := by
  let θ : LeafIndex g f k ⊕ Fin 3 → LeafIndex g f k := Sum.elim id fun z => Sum.inr (v, z)
  have key : ∀ (l : List (ℕ × ℕ)) (π : Fin 3 → Fin 3),
      (∀ i : Fin 3, Finset.univ.filter (fun z : Fin 3 => ((z : ℕ), (i : ℕ) + 3 * 0) ∈ l) =
        {π i}) →
      ∀ σ : LeafIndex g f k → LeafIndex g f k, (∀ c, σ (Sum.inl c) = Sum.inl c) →
        (∀ w i, w ≠ v → σ (Sum.inr (w, i)) = Sum.inr (w, i)) →
        (∀ i, σ (Sum.inr (v, i)) = Sum.inr (v, π i)) →
      placedData (v : ℕ) (0 + 3 * 1) l [] D θ = D.submatrix σ σ := by
    intro l π hl σ hσa hσw hσv
    refine placedData_eq_submatrix _ _ fun c => ?_
    rcases c with c | ⟨w, s⟩
    · exact ⟨_, placeTerms_arc c _ l, (hσa c).symm⟩
    rcases eq_or_ne w v with rfl | hw
    · refine ⟨Sum.inr (π s), ?_, (hσv s).symm⟩
      rw [placeTerms_inside s one_pos rfl (hl s), Finset.map_singleton]
      rfl
    · refine ⟨_, placeTerms_outside s ?_ l, (hσw w s hw).symm⟩
      have := Fin.val_ne_of_ne hw
      omega
  have hrel : ∀ μ : Fin 3 → LagrangianClass 3 (0 + 3 * 1),
      (∀ t, (μ t).HasIncidences (![[(0, 0), (1, 1), (2, 2)], [(0, 1), (1, 0), (2, 2)],
        [(0, 0), (1, 2), (2, 1)]] t) []) → ∀ M₀ : LagrangianClass 3 0,
      (∀ t p, LagrangianClass.comp (μ t) (idTensorPair E Y 0 1 p) ∈ yGraphClass M₀) →
      ∑ t, (![(1 : ℚ), if i = 0 then 1 else 0, if i = 0 then 0 else 1] t) •
        pairBracket E Y M₀ (μ t) ∈ yFiltration M₀ 2 := fun μ hμ M₀ hM => by
    obtain ⟨h1, h2⟩ := hP.swapLeaves M₀ (μ 0) (μ 1) (μ 2) (hμ 0) (hμ 1) (hμ 2) (hM 0 ∅)
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [Fin.sum_univ_three, add_comm] using h1
    · simpa [Fin.sum_univ_three, add_comm] using h2
  have h := hP.sum_leafValue_eq_zero (n := 3) (j := 1) v (k - v - 1) (by omega) _ _
    (fun _ => ([] : List (ℕ × ℕ))) (fun _ => by simp) hrel D θ hD.symm fun x y => hD.top x y
  have hs : ∀ π : Equiv.Perm (Fin 3), π = Equiv.swap i i' → ∀ t,
      Equiv.swap (Sum.inr (v, i)) (Sum.inr (v, i')) (Sum.inr (v, t) : LeafIndex g f k) =
        Sum.inr (v, π t) := by
    rintro π rfl t
    simp only [Equiv.swap_apply_def, Sum.inr.injEq, Prod.mk.injEq, true_and]
    split_ifs <;> rfl
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_smul] at h
  rw [key _ id (by decide) id (fun _ => rfl) (fun _ _ _ => rfl) fun _ => rfl,
    Matrix.submatrix_id_id] at h
  rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [key _ (Equiv.swap 0 1) (by decide) _ (fun c => by simp [Equiv.swap_apply_def])
      (fun w t hw => by simp [Equiv.swap_apply_def, hw]) (hs _ rfl)] at h
    simpa [add_eq_zero_iff_eq_neg'] using h
  · rw [key [(0, 0), (1, 2), (2, 1)] (Equiv.swap 1 2) (by decide) _
      (fun c => by simp [Equiv.swap_apply_def])
      (fun w t hw => by simp [Equiv.swap_apply_def, hw]) (hs _ rfl)] at h
    simpa [add_eq_zero_iff_eq_neg'] using h

/-- **Exchanging two leaves of a pair changes the sign.** -/
theorem LeafCalculus.leafValue_swap (hD : IsLeafData D) (v : Fin k) {i i' : Fin 3} (hi : i ≠ i') :
    leafValue E Y (D.submatrix (Equiv.swap (Sum.inr (v, i)) (Sum.inr (v, i')))
      (Equiv.swap (Sum.inr (v, i)) (Sum.inr (v, i')))) = -leafValue E Y D := by
  wlog h : i < i' generalizing i i'
  · rw [Equiv.swap_comm]
    exact this hi.symm (lt_of_le_of_ne (not_lt.mp h) hi.symm)
  have h3 : (i = 0 ∧ i' = 1) ∨ (i = 1 ∧ i' = 2) ∨ (i = 0 ∧ i' = 2) := by
    revert h; revert i i'; decide
  rcases h3 with h3 | h3 | ⟨rfl, rfl⟩
  · exact hP.leafValue_swap_neighbours hD v i i' (Or.inl h3)
  · exact hP.leafValue_swap_neighbours hD v i i' (Or.inr h3)
  let s := Equiv.swap (Sum.inr (v, 0)) (Sum.inr (v, 1) : LeafIndex g f k)
  let t := Equiv.swap (Sum.inr (v, 1)) (Sum.inr (v, 2) : LeafIndex g f k)
  have hs : ∀ x, s (Sum.inl x) = Sum.inl x := fun x => by simp [s, Equiv.swap_apply_def]
  have ht : ∀ x, t (Sum.inl x) = Sum.inl x := fun x => by simp [t, Equiv.swap_apply_def]
  have e : Equiv.swap (Sum.inr (v, 0)) (Sum.inr (v, 2) : LeafIndex g f k) = s * t * s := by
    rw [show s * t * s = s * t * s⁻¹ by rw [Equiv.swap_inv], ← Equiv.swap_apply_apply]
    simp [s, Equiv.swap_apply_def]
  rw [e]
  have h1 := hP.leafValue_swap_neighbours ((hD.submatrix hs).submatrix ht) v 0 1
    (Or.inl ⟨rfl, rfl⟩)
  rw [hP.leafValue_swap_neighbours (hD.submatrix hs) v 1 2 (Or.inr ⟨rfl, rfl⟩),
    hP.leafValue_swap_neighbours hD v 0 1 (Or.inl ⟨rfl, rfl⟩), neg_neg,
    Matrix.submatrix_submatrix, Matrix.submatrix_submatrix] at h1
  exact h1

/-- Additivity in a first leaf, the framing of the sum being `d₁ + 2 x + d₂`. -/
theorem LeafCalculus.leafValue_add_first {D₁ D₂ : Matrix (LeafIndex g f k) (LeafIndex g f k) ℤ}
    (hD : IsLeafData D) (hD₁ : IsLeafData D₁) (hD₂ : IsLeafData D₂) (v : Fin k) (x : ℤ)
    (e₁ : ∀ c d, c ≠ Sum.inr (v, 0) → d ≠ Sum.inr (v, 0) → D₁ c d = D c d)
    (e₂ : ∀ c d, c ≠ Sum.inr (v, 0) → d ≠ Sum.inr (v, 0) → D₂ c d = D c d)
    (e : ∀ c, c ≠ Sum.inr (v, 0) →
      D (Sum.inr (v, 0)) c = D₁ (Sum.inr (v, 0)) c + D₂ (Sum.inr (v, 0)) c)
    (ex : D (Sum.inr (v, 0)) (Sum.inr (v, 0)) =
      D₁ (Sum.inr (v, 0)) (Sum.inr (v, 0)) + 2 * x + D₂ (Sum.inr (v, 0)) (Sum.inr (v, 0))) :
    leafValue E Y D = leafValue E Y D₁ + leafValue E Y D₂ := by
  classical
  let s : LeafIndex g f k := Sum.inr (v, 0)
  let θ : LeafIndex g f k ⊕ Fin 4 → LeafIndex g f k ⊕ Unit := Sum.elim Sum.inl fun z =>
    ![Sum.inl s, Sum.inr (), Sum.inl (Sum.inr (v, 1)), Sum.inl (Sum.inr (v, 2))] z
  let C : Matrix (LeafIndex g f k) Unit ℤ := Matrix.of fun c _ => if c = s then x else D₂ s c
  let W := fromBlocks D₁ C Cᵀ (Matrix.of fun _ _ => D₂ s s)
  have hW : W.IsSymm := hD₁.symm.fromBlocks rfl (Matrix.IsSymm.ext fun _ _ => rfl)
  have hterms : ∀ l : List (ℕ × ℕ), ∀ w i, w ≠ v →
      placeTerms (n := 4) (m := 0 + 3 * 1) (v : ℕ) l (Sum.inr (w, i) : LeafIndex g f k) =
        {Sum.inl (Sum.inr (w, i))} := fun l w i hw => by
    refine placeTerms_outside i ?_ l
    have := Fin.val_ne_of_ne hw
    omega
  have hnode : ∀ (l : List (ℕ × ℕ)) i (S : Finset (Fin 4)),
      Finset.univ.filter (fun z : Fin 4 => ((z : ℕ), ((i : Fin 3) : ℕ) + 3 * 0) ∈ l) = S →
      placeTerms (m := 0 + 3 * 1) (v : ℕ) l (Sum.inr (v, i) : LeafIndex g f k) =
        S.map ⟨Sum.inr, Sum.inr_injective⟩ := fun l i S hS =>
    placeTerms_inside i one_pos rfl hS
  have key : ∀ (l : List (ℕ × ℕ)) (p : Fin 4),
      Finset.univ.filter (fun z : Fin 4 => ((z : ℕ), 0) ∈ l) = {p} →
      Finset.univ.filter (fun z : Fin 4 => ((z : ℕ), 1) ∈ l) = {2} →
      Finset.univ.filter (fun z : Fin 4 => ((z : ℕ), 2) ∈ l) = {3} →
      placedData (v : ℕ) (0 + 3 * 1) l [] W θ = W.submatrix
        (fun c => if c = s then θ (Sum.inr p) else Sum.inl c)
        (fun c => if c = s then θ (Sum.inr p) else Sum.inl c) := by
    intro l p h0 h1 h2
    refine placedData_eq_submatrix _ _ fun c => ?_
    rcases c with c | ⟨w, i⟩
    · exact ⟨_, placeTerms_arc c _ l, by simp [θ, s]⟩
    rcases eq_or_ne w v with rfl | hw
    · rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl | rfl | rfl
      · exact ⟨Sum.inr p, by rw [hnode l 0 _ h0]; rfl, by simp [s]⟩
      · exact ⟨Sum.inr 2, by rw [hnode l 1 _ h1]; rfl, by simp [θ, s]⟩
      · exact ⟨Sum.inr 3, by rw [hnode l 2 _ h2]; rfl, by simp [θ, s]⟩
    · exact ⟨_, hterms l w i hw, by simp [θ, s, hw]⟩
  have h := hP.sum_leafValue_eq_zero (n := 4) (j := 1) v (k - v - 1) (by omega)
    ![(1 : ℚ), -1, -1]
    ![[(0, 0), (1, 0), (2, 1), (3, 2)], [(0, 0), (2, 1), (3, 2)], [(1, 0), (2, 1), (3, 2)]]
    (fun _ => ([] : List (ℕ × ℕ))) (fun _ => by simp)
    (fun μ hμ M₀ hM => by
      simpa [Fin.sum_univ_three, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
        hP.addLeaf M₀ (μ 0) (μ 1) (μ 2) (hμ 0) (hμ 1) (hμ 2) (hM 0 ∅))
    W θ hW fun a b => hD₁.top a b
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
  rw [key [(0, 0), (2, 1), (3, 2)] 0 (by decide) (by decide) (by decide),
    key [(1, 0), (2, 1), (3, 2)] 1 (by decide) (by decide) (by decide)] at h
  -- the three substitutions are the three data
  have hid : (fun c => if c = s then θ (Sum.inr 0) else Sum.inl c) = Sum.inl := funext fun c => by
    split_ifs with hc
    · rw [hc]; rfl
    · rfl
  have h₁ : W.submatrix Sum.inl Sum.inl = D₁ := rfl
  have h₂ : W.submatrix (fun c => if c = s then θ (Sum.inr 1) else Sum.inl c)
      (fun c => if c = s then θ (Sum.inr 1) else Sum.inl c) = D₂ := by
    ext c d
    rcases eq_or_ne c s with rfl | hc <;> rcases eq_or_ne d s with rfl | hd
    · simp [W, θ]
    · simp [W, θ, C, hd]
    · simp [W, θ, C, hc, hD₂.symm.apply]
    · simp [W, hc, hd, e₁ c d hc hd, e₂ c d hc hd]
  have hc₀ : ∀ c : LeafIndex g f k, c ≠ s →
      ∃ z, placeTerms (n := 4) (m := 0 + 3 * 1) (v : ℕ) [(0, 0), (1, 0), (2, 1), (3, 2)] c = {z} ∧
        θ z = Sum.inl c := by
    rintro (c | ⟨w, i⟩) hc
    · exact ⟨_, placeTerms_arc c _ _, rfl⟩
    rcases eq_or_ne w v with rfl | hw
    · rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl | rfl | rfl
      · exact absurd rfl hc
      · exact ⟨Sum.inr 2, by rw [hnode _ 1 {2} (by decide)]; rfl, rfl⟩
      · exact ⟨Sum.inr 3, by rw [hnode _ 2 {3} (by decide)]; rfl, rfl⟩
    · exact ⟨_, hterms _ w i hw, rfl⟩
  have h₀ : placedData (v : ℕ) (0 + 3 * 1) [(0, 0), (1, 0), (2, 1), (3, 2)] [] W θ = D := by
    ext c d
    have hq : ∀ c d : LeafIndex g f k, ((placeSlot (v : ℕ) (0 + 3 * 1) c).elim 0 fun y =>
        (placeSlot (v : ℕ) (0 + 3 * 1) d).elim 0 fun y' =>
          incidenceMatrix (0 + 3 * 1) (0 + 3 * 1) [] y y') = 0 := fun c d => by
      cases placeSlot (v : ℕ) (0 + 3 * 1) c <;> cases placeSlot (v : ℕ) (0 + 3 * 1) d <;>
        simp [incidenceMatrix]
    simp only [placedData, Matrix.of_apply, hq, add_zero]
    have hs : placeTerms (m := 0 + 3 * 1) (v : ℕ) [(0, 0), (1, 0), (2, 1), (3, 2)] s =
        ({0, 1} : Finset (Fin 4)).map ⟨Sum.inr, Sum.inr_injective⟩ :=
      hnode _ 0 {0, 1} (by decide)
    rcases eq_or_ne c s with rfl | hc <;> rcases eq_or_ne d s with rfl | hd
    · simp [hs, θ, W, C, ex, s]
      ring
    · obtain ⟨z, hz, hzθ⟩ := hc₀ d hd
      simp [hs, hz, hzθ, θ, W, C, e d hd, hd, s]
    · obtain ⟨z, hz, hzθ⟩ := hc₀ c hc
      simp [hs, hz, hzθ, θ, W, C, hc, s, hD₁.symm.apply,
        (hD.symm.apply s c).trans (e c hc)]
    · obtain ⟨z, hz, hzθ⟩ := hc₀ c hc
      obtain ⟨w, hw, hwθ⟩ := hc₀ d hd
      simp [hz, hw, hzθ, hwθ, W, e₁ c d hc hd]
  rw [h₀, h₂, hid, h₁, one_smul, neg_one_smul, neg_one_smul, ← sub_eq_add_neg,
    ← sub_eq_add_neg, sub_sub, sub_eq_zero] at h
  exact h

/-- **The value ignores the framing of a leaf.** -/
theorem LeafCalculus.leafValue_congr_first (v : Fin k)
    {D' : Matrix (LeafIndex g f k) (LeafIndex g f k) ℤ} (hD : IsLeafData D) (hD' : IsLeafData D')
    (h : ∀ c d, c ≠ Sum.inr (v, 0) ∨ d ≠ Sum.inr (v, 0) → D' c d = D c d) :
    leafValue E Y D' = leafValue E Y D := by
  classical
  let Z : ℤ → Matrix (LeafIndex g f k) (LeafIndex g f k) ℤ := fun p => Matrix.of fun c d =>
    if c = Sum.inr (v, 0) ∧ d = Sum.inr (v, 0) then p
    else if c = Sum.inr (v, 0) ∨ d = Sum.inr (v, 0) then 0 else D c d
  have hZ : ∀ p, IsLeafData (Z p) := fun p =>
    ⟨Matrix.IsSymm.ext fun c d => by simp [Z, and_comm, or_comm, hD.symm.apply],
      fun x y => by simp [Z, hD.top]⟩
  have hZoff : ∀ p c d, c ≠ Sum.inr (v, 0) → d ≠ Sum.inr (v, 0) → Z p c d = D c d :=
    fun p c d hc hd => by simp [Z, hc, hd]
  have hadd : ∀ p p₁ p₂ x, p = p₁ + 2 * x + p₂ →
      leafValue E Y (Z p) = leafValue E Y (Z p₁) + leafValue E Y (Z p₂) := fun p p₁ p₂ x hp =>
    hP.leafValue_add_first (hZ p) (hZ p₁) (hZ p₂) v x
      (fun c d hc hd => by rw [hZoff _ c d hc hd, hZoff _ c d hc hd])
      (fun c d hc hd => by rw [hZoff _ c d hc hd, hZoff _ c d hc hd])
      (fun c hc => by simp [Z, hc]) (by simpa [Z] using hp)
  have h0 : leafValue E Y (Z 0) = 0 := left_eq_add.mp (hadd 0 0 0 0 (by ring))
  have h2 : leafValue E Y (Z 2) = 0 := by rw [hadd 2 0 0 1 (by ring), h0, add_zero]
  have h1 : leafValue E Y (Z 1) = 0 := by
    have := hadd 2 1 1 0 (by ring)
    rw [h2, ← two_smul ℚ] at this
    exact (smul_eq_zero.mp this.symm).resolve_left two_ne_zero
  have hz : ∀ p, leafValue E Y (Z p) = 0 := fun p => by
    rcases Int.even_or_odd' p with ⟨y, rfl | rfl⟩
    · rw [hadd _ 0 0 y (by ring), h0, add_zero]
    · rw [hadd _ 1 0 y (by ring), h1, h0, add_zero]
  rw [hP.leafValue_add_first hD' hD
    (hZ (D' (Sum.inr (v, 0)) (Sum.inr (v, 0)) - D (Sum.inr (v, 0)) (Sum.inr (v, 0)))) v 0
    (fun c d hc hd => (h c d (Or.inl hc)).symm)
    (fun c d hc hd => by rw [hZoff _ c d hc hd, h c d (Or.inl hc)])
    (fun c hc => by simp [Z, hc, h _ c (Or.inr hc)]) (by simp [Z]), hz, add_zero]

/-- **Additivity in the linking of a leaf.** -/
theorem LeafCalculus.leafValue_add {D₁ D₂ : Matrix (LeafIndex g f k) (LeafIndex g f k) ℤ}
    (hD : IsLeafData D) (hD₁ : IsLeafData D₁) (hD₂ : IsLeafData D₂) (s : Fin k × Fin 3)
    (e₁ : ∀ c d, c ≠ Sum.inr s → d ≠ Sum.inr s → D₁ c d = D c d)
    (e₂ : ∀ c d, c ≠ Sum.inr s → d ≠ Sum.inr s → D₂ c d = D c d)
    (e : ∀ c, c ≠ Sum.inr s → D (Sum.inr s) c = D₁ (Sum.inr s) c + D₂ (Sum.inr s) c) :
    leafValue E Y D = leafValue E Y D₁ + leafValue E Y D₂ := by
  classical
  obtain ⟨v, i⟩ := s
  let σ := Equiv.swap (Sum.inr (v, 0)) (Sum.inr (v, i) : LeafIndex g f k)
  have hσ : ∀ x, σ (Sum.inl x) = Sum.inl x := fun x => by simp [σ, Equiv.swap_apply_def]
  have hs : σ (Sum.inr (v, 0)) = Sum.inr (v, i) := Equiv.swap_apply_left _ _
  have hne : ∀ {c}, c ≠ Sum.inr (v, 0) → σ c ≠ Sum.inr (v, i) :=
    fun hc h => hc (σ.injective (h.trans hs.symm))
  let d := D₁.submatrix σ σ (Sum.inr (v, 0)) (Sum.inr (v, 0)) +
    D₂.submatrix σ σ (Sum.inr (v, 0)) (Sum.inr (v, 0))
  let D' : Matrix (LeafIndex g f k) (LeafIndex g f k) ℤ := Matrix.of fun c c' =>
    if c = Sum.inr (v, 0) ∧ c' = Sum.inr (v, 0) then d else D.submatrix σ σ c c'
  have hD' : IsLeafData D' :=
    ⟨Matrix.IsSymm.ext fun c c' => by simp [D', and_comm, hD.symm.apply],
      fun x y => by simp [D', hσ, hD.top]⟩
  have h : leafValue E Y (D.submatrix σ σ) =
      leafValue E Y (D₁.submatrix σ σ) + leafValue E Y (D₂.submatrix σ σ) := by
    rw [hP.leafValue_congr_first v hD' (hD.submatrix hσ) fun c c' h => by
      simp only [D', Matrix.of_apply]
      rw [if_neg (fun h' => h.elim (· h'.1) (· h'.2))]]
    refine hP.leafValue_add_first hD' (hD₁.submatrix hσ) (hD₂.submatrix hσ) v 0
      (fun c c' hc hc' => ?_) (fun c c' hc hc' => ?_) (fun c hc => ?_) (by simp [D', d])
    · simp [D', hc, e₁ _ _ (hne hc) (hne hc')]
    · simp [D', hc, e₂ _ _ (hne hc) (hne hc')]
    · simp [D', hc, hs, e _ (hne hc)]
  rcases eq_or_ne 0 i with rfl | hi
  · simpa [σ] using h
  · rw [hP.leafValue_swap hD v hi, hP.leafValue_swap hD₁ v hi, hP.leafValue_swap hD₂ v hi,
      ← neg_add, neg_inj] at h
    exact h

/-- A leaf which links nothing else gives zero. -/
theorem LeafCalculus.leafValue_eq_zero (hD : IsLeafData D) (s : Fin k × Fin 3)
    (h : ∀ c, c ≠ Sum.inr s → D (Sum.inr s) c = 0) : leafValue E Y D = 0 :=
  left_eq_add.mp (hP.leafValue_add hD hD hD s (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    fun c hc => by rw [h c hc, add_zero])

/-- **The value ignores framings of leaves.** -/
theorem LeafCalculus.leafValue_congr {D' : Matrix (LeafIndex g f k) (LeafIndex g f k) ℤ}
    (hD' : IsLeafData D')
    (h : ∀ c d, (c = d → ∃ x, c = Sum.inl x) → D' c d = D c d) :
    leafValue E Y D' = leafValue E Y D := by
  classical
  suffices H : ∀ S : Finset (Fin k × Fin 3), ∀ D' : Matrix (LeafIndex g f k) (LeafIndex g f k) ℤ,
      IsLeafData D' →
      (∀ c d, (∀ s ∈ S, c ≠ Sum.inr s ∨ d ≠ Sum.inr s) → D' c d = D c d) →
      leafValue E Y D' = leafValue E Y D from
    H Finset.univ D' hD' fun c d hcd => h c d fun e => by
      rcases c with x | s
      · exact ⟨x, rfl⟩
      · exact ((hcd s (Finset.mem_univ _)).elim (absurd rfl) (absurd e.symm))
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun D' _ h => congrArg _ (Matrix.ext fun c d => h c d (by simp))
  | insert s S hs ih =>
    intro D' hD' h
    let D'' : Matrix (LeafIndex g f k) (LeafIndex g f k) ℤ := Matrix.of fun c d =>
      if c = Sum.inr s ∧ d = Sum.inr s then D (Sum.inr s) (Sum.inr s) else D' c d
    have hD'' : IsLeafData D'' :=
      ⟨Matrix.IsSymm.ext fun c d => by simp [D'', and_comm, hD'.symm.apply],
        fun x y => by simp [D'', hD'.top]⟩
    rw [← ih D'' hD'' fun c d hcd => ?_]
    · let Z : Matrix (LeafIndex g f k) (LeafIndex g f k) ℤ := Matrix.of fun c d =>
        if c = Sum.inr s ∧ d = Sum.inr s then
          D' (Sum.inr s) (Sum.inr s) - D (Sum.inr s) (Sum.inr s)
        else if c = Sum.inr s ∨ d = Sum.inr s then 0 else D' c d
      have hZ : IsLeafData Z :=
        ⟨Matrix.IsSymm.ext fun c d => by simp [Z, and_comm, or_comm, hD'.symm.apply],
          fun x y => by simp [Z, hD'.top]⟩
      rw [hP.leafValue_add hD' hD'' hZ s (fun c d hc hd => by simp [D'', hc])
        (fun c d hc hd => by simp [Z, hc, hd]) (fun c hc => by simp [D'', Z, hc]),
        hP.leafValue_eq_zero hZ s fun c hc => by simp [Z, hc], add_zero]
    · simp only [D'', Matrix.of_apply]
      split_ifs with hcs
      · rw [hcs.1, hcs.2]
      · refine h c d fun t ht => ?_
        rcases Finset.mem_insert.mp ht with rfl | ht
        exacts [(not_and_or.mp hcs), hcd t ht]

end leaf

variable {E Y : LagrangianClass 3 0} (hP : PairCalculus E Y)
  {D : Matrix (LeafIndex g f k) (LeafIndex g f k) ℤ}

include hP

/-- IHX for two leaves linking each other only, in the first two pairs. -/
theorem PairCalculus.leafValue_ihx_adjacent (hD : IsLeafData D) (v w : Fin k)
    (hw : (w : ℕ) = v + 1)
    (hv0 : ∀ c, D (Sum.inr (v, 0)) c = if c = Sum.inr (w, 0) then 1 else 0)
    (hw0 : ∀ c, D (Sum.inr (w, 0)) c = if c = Sum.inr (v, 0) then 1 else 0) :
    leafValue E Y D =
      leafValue E Y (D.submatrix (Equiv.swap (Sum.inr (v, 2)) (Sum.inr (w, 1)))
        (Equiv.swap (Sum.inr (v, 2)) (Sum.inr (w, 1)))) +
      leafValue E Y (D.submatrix (Equiv.swap (Sum.inr (v, 2)) (Sum.inr (w, 2)))
        (Equiv.swap (Sum.inr (v, 2)) (Sum.inr (w, 2)))) := by
  classical
  have hvw : v ≠ w := fun h => by rw [h] at hw; omega
  let θ : LeafIndex g f k ⊕ Fin 4 → LeafIndex g f k := Sum.elim id fun z =>
    Sum.inr (![(v, 1), (v, 2), (w, 1), (w, 2)] z)
  have key : ∀ (l : List (ℕ × ℕ)) (π : Fin 4 → Fin 4) (σ : LeafIndex g f k → LeafIndex g f k),
      (∀ z : Fin 4, ((z : ℕ), 0) ∉ l ∧ ((z : ℕ), 3) ∉ l) →
      Finset.univ.filter (fun z : Fin 4 => ((z : ℕ), 1) ∈ l) = {π 0} →
      Finset.univ.filter (fun z : Fin 4 => ((z : ℕ), 2) ∈ l) = {π 1} →
      Finset.univ.filter (fun z : Fin 4 => ((z : ℕ), 4) ∈ l) = {π 2} →
      Finset.univ.filter (fun z : Fin 4 => ((z : ℕ), 5) ∈ l) = {π 3} →
      Function.Injective σ → σ (Sum.inr (v, 0)) = Sum.inr (v, 0) →
      σ (Sum.inr (w, 0)) = Sum.inr (w, 0) → (∀ c, σ (Sum.inl c) = Sum.inl c) →
      (∀ u i, u ≠ v → u ≠ w → σ (Sum.inr (u, i)) = Sum.inr (u, i)) →
      (∀ z, σ (θ (Sum.inr z)) = θ (Sum.inr (π z))) →
      placedData (v : ℕ) (0 + 3 * 2) l [(0, 3), (3, 0)] D θ = D.submatrix σ σ := by
    intro l π σ h03 h1 h2 h4 h5 hinj hσv hσw hσa hσo hσz
    have hterm : ∀ c : LeafIndex g f k, c ≠ Sum.inr (v, 0) → c ≠ Sum.inr (w, 0) →
        ∃ z, placeTerms (m := 0 + 3 * 2) (v : ℕ) l c = {z} ∧ θ z = σ c := by
      rintro (c | ⟨u, i⟩) hcv hcw
      · exact ⟨_, placeTerms_arc c _ l, (hσa c).symm⟩
      rcases eq_or_ne u v with rfl | huv
      · rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl | rfl | rfl
        · exact absurd rfl hcv
        · exact ⟨Sum.inr (π 0), by rw [placeTerms_inside 1 two_pos rfl h1]; rfl, (hσz 0).symm⟩
        · exact ⟨Sum.inr (π 1), by rw [placeTerms_inside 2 two_pos rfl h2]; rfl, (hσz 1).symm⟩
      rcases eq_or_ne u w with rfl | huw
      · rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl | rfl | rfl
        · exact absurd rfl hcw
        · exact ⟨Sum.inr (π 2), by rw [placeTerms_inside 1 one_lt_two hw h4]; rfl, (hσz 2).symm⟩
        · exact ⟨Sum.inr (π 3), by rw [placeTerms_inside 2 one_lt_two hw h5]; rfl, (hσz 3).symm⟩
      refine ⟨_, placeTerms_outside i ?_ l, (hσo u i huv huw).symm⟩
      have := Fin.val_ne_of_ne huv
      have := Fin.val_ne_of_ne huw
      omega
    have hev : placeTerms (n := 4) (m := 0 + 3 * 2) (v : ℕ) l
        (Sum.inr (v, 0) : LeafIndex g f k) = ∅ := by
      rw [placeTerms_inside 0 two_pos rfl (S := ∅) (by ext z; simp [(h03 z).1])]
      rfl
    have hew : placeTerms (n := 4) (m := 0 + 3 * 2) (v : ℕ) l
        (Sum.inr (w, 0) : LeafIndex g f k) = ∅ := by
      rw [placeTerms_inside 0 one_lt_two hw (S := ∅) (by ext z; simp [(h03 z).2])]
      rfl
    have hslot : ∀ (c : LeafIndex g f k) (y : Fin (0 + 3 * 2)),
        placeSlot (v : ℕ) (0 + 3 * 2) c = some y → ((y : ℕ) = 0 → c = Sum.inr (v, 0)) ∧
          ((y : ℕ) = 3 → c = Sum.inr (w, 0)) := by
      rintro (c | ⟨u, i⟩) y hy
      · simp [placeSlot] at hy
      simp only [placeSlot] at hy
      split_ifs at hy with hr
      obtain rfl := Option.some.inj hy
      simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero]
      omega
    ext c d
    simp only [placedData, Matrix.of_apply, Matrix.submatrix_apply]
    by_cases hc : c = Sum.inr (v, 0) ∨ c = Sum.inr (w, 0)
    · rcases hc with rfl | rfl
      · rw [hev, Finset.sum_empty, zero_add, placeSlot_inside 0 two_pos rfl, hσv, hv0]
        rcases hd : placeSlot (v : ℕ) (0 + 3 * 2) d with _ | y
        · rw [if_neg]
          · rfl
          · intro h
            rw [← hσw] at h
            rw [hinj h, placeSlot_inside 0 one_lt_two hw] at hd
            simp at hd
        · simp only [Option.elim_some, incidenceMatrix, Matrix.of_apply]
          refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
          · rw [(hslot d y hd).2 (by simpa using h), hσw]
          · rw [← hσw] at h
            rw [hinj h, placeSlot_inside 0 one_lt_two hw, Option.some.injEq] at hd
            simp [← hd]
      · rw [hew, Finset.sum_empty, zero_add, placeSlot_inside 0 one_lt_two hw, hσw, hw0]
        rcases hd : placeSlot (v : ℕ) (0 + 3 * 2) d with _ | y
        · rw [if_neg]
          · rfl
          · intro h
            rw [← hσv] at h
            rw [hinj h, placeSlot_inside 0 two_pos rfl] at hd
            simp at hd
        · simp only [Option.elim_some, incidenceMatrix, Matrix.of_apply]
          refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
          · rw [(hslot d y hd).1 (by simpa using h), hσv]
          · rw [← hσv] at h
            rw [hinj h, placeSlot_inside 0 two_pos rfl, Option.some.injEq] at hd
            simp [← hd]
    push Not at hc
    obtain ⟨z, hz, hzσ⟩ := hterm c hc.1 hc.2
    have hinc : (placeSlot (v : ℕ) (0 + 3 * 2) c).elim (0 : ℤ) (fun y =>
        (placeSlot (v : ℕ) (0 + 3 * 2) d).elim 0 fun y' =>
          incidenceMatrix (0 + 3 * 2) (0 + 3 * 2) [(0, 3), (3, 0)] y y') = 0 := by
      rcases hy : placeSlot (v : ℕ) (0 + 3 * 2) c with _ | y
      · rfl
      have h0 : (y : ℕ) ≠ 0 := fun h => hc.1 ((hslot c y hy).1 h)
      have h3 : (y : ℕ) ≠ 3 := fun h => hc.2 ((hslot c y hy).2 h)
      rcases placeSlot (v : ℕ) (0 + 3 * 2) d with _ | y'
      · rfl
      · simp only [Option.elim_some, incidenceMatrix, Matrix.of_apply]
        rw [if_neg]
        simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false]
        omega
    rw [hinc, add_zero, hz, Finset.sum_singleton]
    by_cases hd : d = Sum.inr (v, 0) ∨ d = Sum.inr (w, 0)
    · rcases hd with rfl | rfl
      · rw [hev, Finset.sum_empty, hσv, ← hD.symm.apply, hv0, if_neg]
        rw [← hσw]
        exact fun h => hc.2 (hinj h)
      · rw [hew, Finset.sum_empty, hσw, ← hD.symm.apply, hw0, if_neg]
        rw [← hσv]
        exact fun h => hc.1 (hinj h)
    push Not at hd
    obtain ⟨z', hz', hz'σ⟩ := hterm d hd.1 hd.2
    rw [hz', Finset.sum_singleton, hzσ, hz'σ]
  have h := hP.sum_leafValue_eq_zero (n := 4) (j := 2) v (k - v - 2) (by omega)
    ![(1 : ℚ), -1, -1]
    ![[(0, 1), (1, 2), (2, 4), (3, 5)], [(0, 1), (2, 2), (1, 4), (3, 5)],
      [(0, 1), (3, 2), (2, 4), (1, 5)]]
    (fun _ => [(0, 3), (3, 0)]) (fun _ => by simp)
    (fun μ hμ M₀ hM => by
      simpa [Fin.sum_univ_three, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
        hP.ihx M₀ (μ 0) (μ 1) (μ 2) (hμ 0) (hμ 1) (hμ 2) (hM 0 ∅))
    D θ hD.symm fun x y => hD.top x y
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
  rw [key _ id id (by decide) (by decide) (by decide) (by decide) (by decide)
      Function.injective_id rfl rfl (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl),
    key _ (Equiv.swap 1 2) (Equiv.swap (Sum.inr (v, 2)) (Sum.inr (w, 1))) (by decide)
      (by decide) (by decide) (by decide) (by decide) (Equiv.injective _)
      (by simp [Equiv.swap_apply_def, hvw]) (by simp [Equiv.swap_apply_def, hvw.symm])
      (fun c => by simp [Equiv.swap_apply_def])
      (fun u i hu hu' => by simp [Equiv.swap_apply_def, hu, hu'])
      (fun z => by fin_cases z <;> simp [θ, Equiv.swap_apply_def, hvw, hvw.symm]),
    key _ (Equiv.swap 1 3) (Equiv.swap (Sum.inr (v, 2)) (Sum.inr (w, 2))) (by decide)
      (by decide) (by decide) (by decide) (by decide) (Equiv.injective _)
      (by simp [Equiv.swap_apply_def, hvw]) (by simp [Equiv.swap_apply_def, hvw.symm])
      (fun c => by simp [Equiv.swap_apply_def])
      (fun u i hu hu' => by simp [Equiv.swap_apply_def, hu, hu'])
      (fun z => by fin_cases z <;> simp [θ, Equiv.swap_apply_def, hvw, hvw.symm]),
    Matrix.submatrix_id_id] at h
  rw [one_smul, neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg, sub_sub,
    sub_eq_zero] at h
  exact h

/-- **IHX for two leaves linking each other only.** -/
theorem PairCalculus.leafValue_ihx (hD : IsLeafData D) {v w : Fin k} (hvw : v ≠ w)
    (hv0 : ∀ c, D (Sum.inr (v, 0)) c = if c = Sum.inr (w, 0) then 1 else 0)
    (hw0 : ∀ c, D (Sum.inr (w, 0)) c = if c = Sum.inr (v, 0) then 1 else 0) :
    leafValue E Y D =
      leafValue E Y (D.submatrix (Equiv.swap (Sum.inr (v, 2)) (Sum.inr (w, 1)))
        (Equiv.swap (Sum.inr (v, 2)) (Sum.inr (w, 1)))) +
      leafValue E Y (D.submatrix (Equiv.swap (Sum.inr (v, 2)) (Sum.inr (w, 2)))
        (Equiv.swap (Sum.inr (v, 2)) (Sum.inr (w, 2)))) := by
  classical
  have hk : 2 ≤ k := by
    have := Fin.val_ne_of_ne hvw
    omega
  let p₀ : Fin k := ⟨0, by omega⟩
  let p₁ : Fin k := ⟨1, by omega⟩
  have hp : p₁ ≠ p₀ := by simp [p₀, p₁, Fin.ext_iff]
  let e : Equiv.Perm (Fin k) := Equiv.swap p₀ v * Equiv.swap p₁ (Equiv.swap p₀ v w)
  have he₁ : e p₁ = w := by simp [e]
  have he₀ : e p₀ = v := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hp.symm, Equiv.swap_apply_left]
    intro h
    exact hvw (((Equiv.swap p₀ v).injective ((Equiv.swap_apply_right p₀ v).trans h)))
  let R : LeafIndex g f k → LeafIndex g f k := renamePairs e
  have hR : Function.Injective R :=
    Sum.map_injective.mpr ⟨Function.injective_id, e.injective.prodMap Function.injective_id⟩
  have hRp : ∀ p i, R (Sum.inr (p, i)) = Sum.inr (e p, i) := fun _ _ => rfl
  have h := hP.leafValue_ihx_adjacent (hD.submatrix (σ := R) fun _ => rfl) p₀ p₁ rfl
    (fun c => by
      rw [Matrix.submatrix_apply, hRp, he₀, hv0]
      exact if_congr (by rw [← he₁, ← hRp, hR.eq_iff]) rfl rfl)
    (fun c => by
      rw [Matrix.submatrix_apply, hRp, he₁, hw0]
      exact if_congr (by rw [← he₀, ← hRp, hR.eq_iff]) rfl rfl)
  have hcomm : ∀ p q i j, R ∘ Equiv.swap (Sum.inr (p, i)) (Sum.inr (q, j)) =
      Equiv.swap (Sum.inr (e p, i)) (Sum.inr (e q, j)) ∘ R := fun p q i j =>
    funext fun c => hR.map_swap _ _ c
  simp only [Matrix.submatrix_submatrix, hcomm, he₀, he₁] at h
  have hperm : ∀ {D' : Matrix (LeafIndex g f k) (LeafIndex g f k) ℤ}, IsLeafData D' →
      leafValue E Y (D'.submatrix R R) = leafValue E Y D' := fun hD' => hP.leafValue_perm hD' e
  rw [hperm hD, ← Matrix.submatrix_submatrix, ← Matrix.submatrix_submatrix,
    hperm (hD.submatrix fun x => by simp [Equiv.swap_apply_def]),
    hperm (hD.submatrix fun x => by simp [Equiv.swap_apply_def])] at h
  exact h

end FiniteTypeFoundations

end
