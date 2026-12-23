/-
Discs acting in the middle of a sequence of intervals.
-/
import Canon.Lemmas.ChainFactorization.CalabiYau.IntervalOperator

/-!
# Discs in the middle of a sequence

A composite of the standard permutations of intervals is determined by what it does to positions,
so identities of discs acting in the middle of a sequence follow from those at the end by
arithmetic of positions.
-/

universe w u v

namespace ChainFactorization

variable {Λ : Type u}

namespace IntervalPerm

variable {α β γ δ : List (Λ × Λ)}

theorem length_eq (σ : IntervalPerm α β) : β.length = α.length := by
  simpa using (Fintype.card_congr σ.equiv).symm

/-- The new position, for positions of the sequence and unchanged beyond it. -/
def dest (σ : IntervalPerm α β) (i : ℕ) : ℕ := if h : i < α.length then σ.equiv ⟨i, h⟩ else i

theorem dest_lt (σ : IntervalPerm α β) {i : ℕ} (h : i < α.length) : σ.dest i < β.length := by
  rw [dest, dif_pos h]
  exact (σ.equiv ⟨i, h⟩).isLt

/-- A permutation is determined by the new positions. -/
theorem ext_dest {σ τ : IntervalPerm α β} (h : ∀ i, i < α.length → σ.dest i = τ.dest i) : σ = τ :=
  IntervalPerm.ext (Equiv.ext fun i => Fin.ext (by simpa [dest] using h i i.isLt))

@[simp]
theorem dest_refl (i : ℕ) : (IntervalPerm.refl α).dest i = i := by
  rw [dest]; split <;> rfl

@[simp]
theorem dest_ofEq (h : α = β) (i : ℕ) : (ofEq h).dest i = i := by
  rw [dest]; split <;> rfl

@[simp]
theorem dest_trans (σ : IntervalPerm α β) (τ : IntervalPerm β γ) (i : ℕ) :
    (σ.trans τ).dest i = τ.dest (σ.dest i) := by
  by_cases h : i < α.length
  · have h' := σ.dest_lt h
    rw [dest, dif_pos h] at h'
    simp only [dest, dif_pos h, dif_pos h']
    rfl
  · have h' : ¬i < β.length := by rw [σ.length_eq]; exact h
    simp [dest, h, h']

@[simp]
theorem dest_append (σ : IntervalPerm α β) (τ : IntervalPerm γ δ) (i : ℕ) :
    (σ.append τ).dest i = if i < α.length then σ.dest i else β.length + τ.dest (i - α.length) := by
  by_cases h : i < (α ++ γ).length
  · rw [dest, dif_pos h]
    generalize hj : (⟨i, h⟩ : Fin (α ++ γ).length) = j
    obtain rfl : i = j := by rw [← hj]
    obtain ⟨s, rfl⟩ := (appendEquiv α γ).symm.surjective j
    rcases s with a | b <;>
      simp [IntervalPerm.append, appendEquiv, finSumFinEquiv, dest]
  · have hσ := σ.length_eq
    rw [dest, dif_neg h]
    simp only [List.length_append] at h
    rw [if_neg (by omega), dest, dif_neg (by omega)]
    omega

@[simp]
theorem dest_swap (i : ℕ) : (swap α β).dest i =
    if i < α.length then i + β.length else if i < α.length + β.length then i - α.length else i := by
  by_cases h : i < (α ++ β).length
  · rw [dest, dif_pos h]
    generalize hj : (⟨i, h⟩ : Fin (α ++ β).length) = j
    obtain rfl : i = j := by rw [← hj]
    obtain ⟨s, rfl⟩ := (appendEquiv α β).symm.surjective j
    rcases s with a | b <;> simp [swap, appendEquiv, finSumFinEquiv, Nat.add_comm]
    intros; omega
  · rw [dest, dif_neg h]
    simp only [List.length_append] at h
    rw [if_neg (by omega), if_neg (by omega)]

@[simp]
theorem dest_swapLast (i : ℕ) : (swapLast α β γ).dest i =
    if i < α.length then i else if i < α.length + β.length then i + γ.length
      else if i < α.length + β.length + γ.length then i - β.length else i := by
  simp only [swapLast, dest_trans, dest_ofEq, dest_append, dest_refl, dest_swap]
  split_ifs <;> omega

end IntervalPerm

namespace Disc

theorem source_mult (L : List Λ) (h : 3 ≤ L.length) : (mult L h).source = arcs L := rfl

theorem target_mult (L : List Λ) (h : 3 ≤ L.length) :
    (mult L h).target = [span L (List.ne_nil_of_length_pos (by omega))] := rfl

theorem source_unit (a : Λ) : (unit a).source = [] := rfl

theorem target_unit (a : Λ) : (unit a).target = [(a, a)] := rfl

end Disc

theorem arcs_singleton (a : Λ) : arcs [a] = [] := rfl

theorem span_three (a b c : Λ) (h : [a, b, c] ≠ []) : span [a, b, c] h = (a, c) := rfl

/-- Positions of a concatenation, one piece after the other. -/
theorem forall_lt_length_append {P Q : List (Λ × Λ)} {p : ℕ → Prop} :
    (∀ i, i < (P ++ Q).length → p i) ↔
      (∀ i, i < P.length → p i) ∧ ∀ i, i < Q.length → p (P.length + i) := by
  refine ⟨fun h => ⟨fun i hi => h i (by rw [List.length_append]; omega),
    fun i hi => h _ (by rw [List.length_append]; omega)⟩, fun h i hi => ?_⟩
  rw [List.length_append] at hi
  by_cases h' : i < P.length
  · exact h.1 i h'
  · simpa [show P.length + (i - P.length) = i by omega] using h.2 (i - P.length) (by omega)

namespace UnitalExtendedCalabiYau

variable {K : Type w} [CommRing K] {dim : ℤ} (Φ : UnitalExtendedCalabiYau.{w, u, v} K Λ dim)

/-- A disc acting between the intervals `A` and `C`. -/
abbrev place (g : Disc Λ) (A C : List (Λ × Λ)) :
    Φ.obj ((A ++ g.source) ++ C) →ₗ[K] Φ.obj ((A ++ g.target) ++ C) :=
  Φ.toIntervalFunctor.actBetween Φ.act g A C

theorem place_apply (g : Disc Λ) (A C : List (Λ × Λ)) (x : Φ.obj ((A ++ g.source) ++ C)) :
    Φ.place g A C x = Φ.perm (IntervalPerm.swapLast A C g.target)
      (Φ.act g (A ++ C) (Φ.perm (IntervalPerm.swapLast A g.source C) x)) := rfl

theorem perm_eq_perm {α β : List (Λ × Λ)} {σ τ : IntervalPerm α β}
    (h : ∀ i, i < α.length → σ.dest i = τ.dest i) (x : Φ.obj α) : Φ.perm σ x = Φ.perm τ x := by
  rw [IntervalPerm.ext_dest h]

/-- Two composites of two reorderings agree if they move positions in the same way. -/
theorem perm_perm_eq {α β β' γ : List (Λ × Λ)} {σ : IntervalPerm α β} {τ : IntervalPerm β γ}
    {σ' : IntervalPerm α β'} {τ' : IntervalPerm β' γ}
    (h : ∀ i, i < α.length → τ.dest (σ.dest i) = τ'.dest (σ'.dest i)) (x : Φ.obj α) :
    Φ.perm τ (Φ.perm σ x) = Φ.perm τ' (Φ.perm σ' x) := by
  rw [← Φ.perm_trans, ← Φ.perm_trans]
  exact Φ.perm_eq_perm (fun i hi => by simpa using h i hi) x

/-- A disc may be applied after any reordering of the intervals beside it. -/
theorem act_reindex {g : Disc Λ} {α β X Y : List (Λ × Λ)} (σ : IntervalPerm α β)
    {τ : IntervalPerm X (β ++ g.source)} {τ' : IntervalPerm X (α ++ g.source)}
    {ρ : IntervalPerm (β ++ g.target) Y} {ρ' : IntervalPerm (α ++ g.target) Y}
    (h : ∀ i, i < X.length →
      (τ'.trans (σ.append (IntervalPerm.refl g.source))).dest i = τ.dest i)
    (h' : ∀ i, i < (α ++ g.target).length →
      ((σ.append (IntervalPerm.refl g.target)).trans ρ).dest i = ρ'.dest i)
    (x : Φ.obj X) :
    Φ.perm ρ (Φ.act g β (Φ.perm τ x)) = Φ.perm ρ' (Φ.act g α (Φ.perm τ' x)) := by
  rw [← Φ.perm_eq_perm h x, ← Φ.perm_eq_perm h', Φ.perm_trans, Φ.perm_trans, ← Φ.act_perm]

/-- A disc in the middle is unchanged by reorderings beside it. -/
theorem place_reindex {g : Disc Λ} {A C A' C' X Y : List (Λ × Λ)}
    (σ : IntervalPerm (A' ++ C') (A ++ C)) {τ : IntervalPerm X ((A ++ g.source) ++ C)}
    {τ' : IntervalPerm X ((A' ++ g.source) ++ C')} {ρ : IntervalPerm ((A ++ g.target) ++ C) Y}
    {ρ' : IntervalPerm ((A' ++ g.target) ++ C') Y}
    (h : ∀ i, i < X.length → ((τ'.trans (IntervalPerm.swapLast A' g.source C')).trans
      (σ.append (IntervalPerm.refl g.source))).dest i =
        (τ.trans (IntervalPerm.swapLast A g.source C)).dest i)
    (h' : ∀ i, i < ((A' ++ C') ++ g.target).length →
      ((σ.append (IntervalPerm.refl g.target)).trans
        ((IntervalPerm.swapLast A C g.target).trans ρ)).dest i =
        ((IntervalPerm.swapLast A' C' g.target).trans ρ').dest i)
    (x : Φ.obj X) :
    Φ.perm ρ (Φ.place g A C (Φ.perm τ x)) = Φ.perm ρ' (Φ.place g A' C' (Φ.perm τ' x)) := by
  simp only [place_apply, ← Φ.perm_trans]
  exact Φ.act_reindex σ h h' x

/-- Two discs in different places commute up to the Koszul sign. -/
theorem place_place (g h : Disc Λ) (A B C : List (Λ × Λ))
    (x : Φ.obj ((((A ++ g.source) ++ B) ++ h.source) ++ C)) :
    Φ.place h ((A ++ g.target) ++ B) C
        (Φ.perm (IntervalPerm.ofEq (by simp only [List.append_assoc]))
          (Φ.place g A ((B ++ h.source) ++ C)
            (Φ.perm (IntervalPerm.ofEq (by simp only [List.append_assoc])) x))) =
      (g.deg dim * h.deg dim).negOnePow •
        Φ.perm (IntervalPerm.ofEq (by simp only [List.append_assoc]))
          (Φ.place g A ((B ++ h.target) ++ C)
            (Φ.perm (IntervalPerm.ofEq (by simp only [List.append_assoc]))
              (Φ.place h ((A ++ g.source) ++ B) C x))) := by
  let π : IntervalPerm ((((A ++ g.source) ++ B) ++ h.source) ++ C)
      ((((A ++ B) ++ C) ++ g.source) ++ h.source) :=
    (IntervalPerm.swapLast ((A ++ g.source) ++ B) h.source C).trans
      ((((IntervalPerm.ofEq (List.append_assoc (A ++ g.source) B C)).trans
          (IntervalPerm.swapLast A g.source (B ++ C))).trans
        (IntervalPerm.ofEq (by simp only [List.append_assoc]))).append (IntervalPerm.refl h.source))
  let σg : ∀ Z, IntervalPerm (((A ++ B) ++ C) ++ Z) (A ++ ((B ++ Z) ++ C)) := fun Z =>
    (IntervalPerm.swapLast (A ++ B) C Z).trans
      (IntervalPerm.ofEq (by simp only [List.append_assoc]))
  let σh : ∀ Z, IntervalPerm (((A ++ B) ++ C) ++ Z) (((A ++ Z) ++ B) ++ C) := fun Z =>
    ((IntervalPerm.ofEq (show ((A ++ B) ++ C) ++ Z = (A ++ (B ++ C)) ++ Z by
      simp only [List.append_assoc])).trans (IntervalPerm.swapLast A (B ++ C) Z)).trans
      (IntervalPerm.ofEq (by simp only [List.append_assoc]))
  let σh' : ∀ Z, IntervalPerm (((A ++ Z) ++ B) ++ C) (((A ++ B) ++ C) ++ Z) := fun Z =>
    ((IntervalPerm.ofEq (show ((A ++ Z) ++ B) ++ C = (A ++ Z) ++ (B ++ C) by
      simp only [List.append_assoc])).trans (IntervalPerm.swapLast A Z (B ++ C))).trans
      (IntervalPerm.ofEq (by simp only [List.append_assoc]))
  let σg' : ∀ Z, IntervalPerm (A ++ ((B ++ Z) ++ C)) (((A ++ B) ++ C) ++ Z) := fun Z =>
    (IntervalPerm.ofEq (by simp only [List.append_assoc])).trans
      (IntervalPerm.swapLast (A ++ B) Z C)
  have key := Φ.act_act g h ((A ++ B) ++ C) (Φ.perm π x)
  simp only [IntervalFunctor.actBetween, LinearMap.comp_apply] at key
  simp only [place_apply, ← Φ.perm_trans]
  refine (Φ.act_reindex (σh g.target)
    (τ' := ((IntervalPerm.swapLast A ((B ++ h.source) ++ C) g.target).trans
        ((IntervalPerm.ofEq (by simp only [List.append_assoc])).trans
          (IntervalPerm.swapLast ((A ++ g.target) ++ B) h.source C))).trans
      ((σh' g.target).append (IntervalPerm.refl h.source)))
    (ρ' := ((σh g.target).append (IntervalPerm.refl h.target)).trans
      (IntervalPerm.swapLast ((A ++ g.target) ++ B) C h.target)) ?_ ?_ _).trans ?_
  rotate_left 2
  · rw [Φ.act_reindex (σg h.source) (τ' := π.trans (IntervalPerm.swapLast _ g.source h.source))
      (ρ' := IntervalPerm.swapLast _ h.source g.target) ?_ ?_ x]
    · rw [Φ.perm_trans π, key, LinearMap.map_smul_of_tower, ← Φ.perm_trans]
      refine congrArg _ (Eq.symm ?_)
      refine (Φ.act_reindex (σg h.target)
        (τ' := ((IntervalPerm.swapLast ((A ++ g.source) ++ B) C h.target).trans
            ((IntervalPerm.ofEq (by simp only [List.append_assoc])).trans
              (IntervalPerm.swapLast A g.source ((B ++ h.target) ++ C)))).trans
          ((σg' h.target).append (IntervalPerm.refl g.source)))
        (ρ' := (IntervalPerm.swapLast ((A ++ B) ++ C) h.target g.target).trans
          (((σh g.target).append (IntervalPerm.refl h.target)).trans
            (IntervalPerm.swapLast ((A ++ g.target) ++ B) C h.target))) ?_ ?_ _).trans ?_
      rotate_left 2
      · refine congrArg (fun y => Φ.perm _ (Φ.act g _ y)) ?_
        refine Φ.act_reindex (σh g.source) (τ' := π) ?_ ?_ x
        all_goals
          try dsimp only [π, σg, σg', σh, σh', Disc.source_mult, Disc.target_mult, Disc.source_unit,
            Disc.target_unit, arcs_cons_cons, arcs_singleton, span_three]
          simp only [forall_lt_length_append]
          repeat' constructor
          all_goals
            intro i hi
            simp (disch := omega) only [IntervalPerm.dest_trans, IntervalPerm.dest_ofEq,
              IntervalPerm.dest_refl, IntervalPerm.dest_append,
              IntervalPerm.dest_swapLast, List.length_append,
              if_pos, if_neg] at hi ⊢ <;> omega
      all_goals
        try dsimp only [π, σg, σg', σh, σh', Disc.source_mult, Disc.target_mult, Disc.source_unit,
          Disc.target_unit, arcs_cons_cons, arcs_singleton, span_three]
        simp only [forall_lt_length_append]
        repeat' constructor
        all_goals
          intro i hi
          simp (disch := omega) only [IntervalPerm.dest_trans, IntervalPerm.dest_ofEq,
            IntervalPerm.dest_refl, IntervalPerm.dest_append,
            IntervalPerm.dest_swapLast, List.length_append,
            if_pos, if_neg] at hi ⊢ <;> omega
    all_goals
      try dsimp only [π, σg, σg', σh, σh', Disc.source_mult, Disc.target_mult, Disc.source_unit,
        Disc.target_unit, arcs_cons_cons, arcs_singleton, span_three]
      simp only [forall_lt_length_append]
      repeat' constructor
      all_goals
        intro i hi
        simp (disch := omega) only [IntervalPerm.dest_trans, IntervalPerm.dest_ofEq,
          IntervalPerm.dest_refl, IntervalPerm.dest_append,
          IntervalPerm.dest_swapLast, List.length_append,
          if_pos, if_neg] at hi ⊢ <;> omega
  all_goals
    try dsimp only [π, σg, σg', σh, σh', Disc.source_mult, Disc.target_mult, Disc.source_unit,
      Disc.target_unit, arcs_cons_cons, arcs_singleton, span_three]
    simp only [forall_lt_length_append]
    repeat' constructor
    all_goals
      intro i hi
      simp (disch := omega) only [IntervalPerm.dest_trans, IntervalPerm.dest_ofEq,
        IntervalPerm.dest_refl, IntervalPerm.dest_append,
        IntervalPerm.dest_swapLast, List.length_append,
        if_pos, if_neg] at hi ⊢ <;> omega

/-- `act_reindex` for composites of reorderings. -/
theorem act_reindex₃ {g : Disc Λ} {α β X T T' Y₁ Y₂ Y : List (Λ × Λ)} (σ : IntervalPerm α β)
    {τ₂ : IntervalPerm X T} {τ₁ : IntervalPerm T (β ++ g.source)} {τ₂' : IntervalPerm X T'}
    {τ₁' : IntervalPerm T' (α ++ g.source)} {ρ₃ : IntervalPerm (β ++ g.target) Y₁}
    {ρ₂ : IntervalPerm Y₁ Y₂} {ρ₁ : IntervalPerm Y₂ Y} {ρ' : IntervalPerm (α ++ g.target) Y}
    (h : ∀ i, i < X.length → (σ.append (IntervalPerm.refl g.source)).dest (τ₁'.dest (τ₂'.dest i)) =
      τ₁.dest (τ₂.dest i))
    (h' : ∀ i, i < (α ++ g.target).length →
      ρ₁.dest (ρ₂.dest (ρ₃.dest ((σ.append (IntervalPerm.refl g.target)).dest i))) = ρ'.dest i)
    (x : Φ.obj X) :
    Φ.perm ρ₁ (Φ.perm ρ₂ (Φ.perm ρ₃ (Φ.act g β (Φ.perm τ₁ (Φ.perm τ₂ x))))) =
      Φ.perm ρ' (Φ.act g α (Φ.perm τ₁' (Φ.perm τ₂' x))) := by
  simp only [← Φ.perm_trans]
  exact Φ.act_reindex σ (fun i hi => by simpa using h i hi) (fun i hi => by simpa using h' i hi) x

/-- `act_reindex` for longer composites of reorderings. -/
theorem act_reindex₃' {g : Disc Λ} {α β X T T' T'' Y₁ Y₂ Y₁' Y : List (Λ × Λ)}
    (σ : IntervalPerm α β) {τ₂ : IntervalPerm X T} {τ₁ : IntervalPerm T (β ++ g.source)}
    {τ₃' : IntervalPerm X T''} {τ₂' : IntervalPerm T'' T'}
    {τ₁' : IntervalPerm T' (α ++ g.source)} {ρ₃ : IntervalPerm (β ++ g.target) Y₁}
    {ρ₂ : IntervalPerm Y₁ Y₂} {ρ₁ : IntervalPerm Y₂ Y} {ρ₂' : IntervalPerm (α ++ g.target) Y₁'}
    {ρ₁' : IntervalPerm Y₁' Y}
    (h : ∀ i, i < X.length →
      (σ.append (IntervalPerm.refl g.source)).dest (τ₁'.dest (τ₂'.dest (τ₃'.dest i))) =
        τ₁.dest (τ₂.dest i))
    (h' : ∀ i, i < (α ++ g.target).length →
      ρ₁.dest (ρ₂.dest (ρ₃.dest ((σ.append (IntervalPerm.refl g.target)).dest i))) =
        ρ₁'.dest (ρ₂'.dest i)) (x : Φ.obj X) :
    Φ.perm ρ₁ (Φ.perm ρ₂ (Φ.perm ρ₃ (Φ.act g β (Φ.perm τ₁ (Φ.perm τ₂ x))))) =
      Φ.perm ρ₁' (Φ.perm ρ₂' (Φ.act g α (Φ.perm τ₁' (Φ.perm τ₂' (Φ.perm τ₃' x))))) := by
  simp only [← Φ.perm_trans]
  exact Φ.act_reindex σ (fun i hi => by simpa using h i hi) (fun i hi => by simpa using h' i hi) x

/-- A disc in the middle and the differential. -/
theorem d_place (g : Disc Λ) (A C : List (Λ × Λ)) (x : Φ.obj ((A ++ g.source) ++ C)) :
    Φ.d _ (Φ.place g A C x) = (g.deg dim).negOnePow • Φ.place g A C (Φ.d _ x) +
      Φ.perm (IntervalPerm.swapLast A C g.target)
        (Φ.toIntervalFunctor.discBoundary Φ.act g (A ++ C)
          (Φ.perm (IntervalPerm.swapLast A g.source C) x)) := by
  simp only [place_apply, Φ.d_perm, Φ.d_act, map_add, LinearMap.map_smul_of_tower]

/-- A summand of the relation, in the middle, is a disc in the middle after another one. -/
theorem relationTerm_place (L : List Λ) (hL : 3 ≤ L.length) (r s : ℕ) (h : r + s < L.length)
    (hs : 2 ≤ s) (hs' : s + 2 ≤ L.length) (A C : List (Λ × Λ))
    (x : Φ.obj ((A ++ arcs L) ++ C)) :
    Φ.perm (IntervalPerm.swapLast A C [span L (List.ne_nil_of_length_pos (by omega))])
        (Φ.toIntervalFunctor.relationTerm Φ.act L (by omega) r s h hs hs' (A ++ C)
          (Φ.perm (IntervalPerm.swapLast A (arcs L) C) x)) =
      Φ.perm (IntervalPerm.ofEq (congrArg (fun T => (A ++ T) ++ C)
          (span_outer L r s h
            (List.ne_nil_of_length_pos (by have := length_outer L r s h hs'; omega))
            (List.ne_nil_of_length_pos (by omega)))))
        (Φ.place (.mult (outer L r s) (length_outer L r s h hs')) A C
          (Φ.perm (IntervalPerm.ofEq (show
              ((A ++ arcs (L.take (r + 1))) ++ [span (block L r s) (block_ne_nil L r s h)]) ++
                (arcs (L.drop (r + s)) ++ C) = (A ++ arcs (outer L r s)) ++ C by
              rw [← arcs_outer L r s h]; simp only [List.append_assoc]))
            (Φ.place (.mult (block L r s) (length_block L r s h hs)) (A ++ arcs (L.take (r + 1)))
              (arcs (L.drop (r + s)) ++ C)
              (Φ.perm (IntervalPerm.ofEq (show (A ++ arcs L) ++ C =
                ((A ++ arcs (L.take (r + 1))) ++ arcs (block L r s)) ++
                  (arcs (L.drop (r + s)) ++ C) by
                rw [arcs_eq_block L r s h]; simp only [List.append_assoc])) x)))) := by
  have len₁ : (arcs L).length =
      (arcs (L.take (r + 1))).length + (arcs (block L r s)).length +
        (arcs (L.drop (r + s))).length := by
    rw [arcs_eq_block L r s h, List.length_append, List.length_append]
  have len₂ : (arcs (outer L r s)).length =
      (arcs (L.take (r + 1))).length + 1 + (arcs (L.drop (r + s))).length := by
    rw [← arcs_outer L r s h, List.length_append, List.length_append, List.length_singleton]
  refine Eq.trans ?e (congrArg (fun y => Φ.perm _ (Φ.perm _ (Φ.act (.mult (outer L r s)
    (length_outer L r s h hs')) (A ++ C) y))) (Φ.act_reindex₃'
    (g := .mult (block L r s) (length_block L r s h hs)) (((IntervalPerm.ofEq (show
      ((A ++ C) ++ arcs (L.take (r + 1))) ++ arcs (L.drop (r + s)) =
        (A ++ C) ++ (arcs (L.take (r + 1)) ++ arcs (L.drop (r + s))) by
      simp only [List.append_assoc])).trans
      (IntervalPerm.swapLast A C (arcs (L.take (r + 1)) ++ arcs (L.drop (r + s))))).trans
      (IntervalPerm.ofEq (show _ =
        (A ++ arcs (L.take (r + 1))) ++ (arcs (L.drop (r + s)) ++ C) by
      simp only [List.append_assoc]))) (τ₃' := IntervalPerm.swapLast A (arcs L) C)
    (τ₂' := IntervalPerm.ofEq (show (A ++ C) ++ arcs L = (((A ++ C) ++ arcs (L.take (r + 1))) ++
        arcs (block L r s)) ++ arcs (L.drop (r + s)) by
      rw [arcs_eq_block L r s h]; simp only [List.append_assoc]))
    (τ₁' := IntervalPerm.swapLast ((A ++ C) ++ arcs (L.take (r + 1))) (arcs (block L r s))
      (arcs (L.drop (r + s))))
    (ρ₂' := IntervalPerm.swapLast ((A ++ C) ++ arcs (L.take (r + 1))) (arcs (L.drop (r + s)))
      [span (block L r s) (block_ne_nil L r s h)])
    (ρ₁' := IntervalPerm.ofEq (show (((A ++ C) ++ arcs (L.take (r + 1))) ++
        [span (block L r s) (block_ne_nil L r s h)]) ++ arcs (L.drop (r + s)) =
          (A ++ C) ++ arcs (outer L r s) by
      rw [← arcs_outer L r s h]; simp only [List.append_assoc])) ?h ?h' x)).symm
  case e =>
    refine Φ.perm_perm_eq ?_ _
    try dsimp only [Disc.source_mult, Disc.target_mult, Disc.source_unit,
      Disc.target_unit, arcs_cons_cons, arcs_singleton, span_three]
    simp only [forall_lt_length_append]
    repeat' constructor
    all_goals
      intro i hi
      simp (disch := omega) only [IntervalPerm.dest_ofEq,

        IntervalPerm.dest_swapLast, List.length_append, List.length_cons, List.length_nil,
        if_pos, if_neg] at hi ⊢
  all_goals
    try dsimp only [Disc.source_mult, Disc.target_mult, Disc.source_unit,
      Disc.target_unit, arcs_cons_cons, arcs_singleton, span_three]
    simp only [forall_lt_length_append]
    repeat' constructor
    all_goals
      intro i hi
      simp (disch := omega) only [IntervalPerm.dest_trans, IntervalPerm.dest_ofEq,
        IntervalPerm.dest_refl, IntervalPerm.dest_append,
        IntervalPerm.dest_swapLast, List.length_append, List.length_cons, List.length_nil,
        if_pos, if_neg] at hi ⊢ <;> (first | omega | (split_ifs <;> omega))

/-- A unit is neutral on the right, in the middle of a sequence. -/
theorem place_unit_right (a b : Λ) (A C : List (Λ × Λ)) (x : Φ.obj ((A ++ [(a, b)]) ++ C)) :
    Φ.place (.mult [a, b, b] (Nat.le_refl 3)) A C
        (Φ.perm (IntervalPerm.ofEq (show ((A ++ [(a, b)]) ++ [(b, b)]) ++ C =
            (A ++ [(a, b), (b, b)]) ++ C by simp))
          (Φ.place (.unit b) (A ++ [(a, b)]) C
            (Φ.perm (IntervalPerm.ofEq (show (A ++ [(a, b)]) ++ C =
              ((A ++ [(a, b)]) ++ []) ++ C by simp)) x))) = x := by
  have e := Φ.mult_unit_right a b (A ++ C) (Φ.perm (IntervalPerm.swapLast A [(a, b)] C) x)
  have e' := congrArg (Φ.perm (IntervalPerm.swapLast A C [(a, b)])) e
  rw [← Φ.perm_trans (IntervalPerm.swapLast A [(a, b)] C),
    IntervalPerm.swapLast_trans_self, Φ.perm_refl] at e'
  refine Eq.trans ?_ e'
  refine congrArg (fun y => Φ.perm _ (Φ.act _ _ y)) ?_
  refine Φ.act_reindex₃ (IntervalPerm.swapLast A C [(a, b)]) ?_ ?_ x
  all_goals
    try dsimp only [Disc.source_mult, Disc.target_mult, Disc.source_unit,
      Disc.target_unit, arcs_cons_cons, arcs_singleton, span_three]
    simp only [forall_lt_length_append]
    repeat' constructor
    all_goals
      intro i hi
      simp (disch := omega) only [IntervalPerm.dest_ofEq,
        IntervalPerm.dest_refl, IntervalPerm.dest_append,
        IntervalPerm.dest_swapLast, List.length_append, List.length_cons, List.length_nil,
        if_pos, if_neg] at hi ⊢ <;> omega

/-- A unit is neutral on the left, in the middle of a sequence. -/
theorem place_unit_left (a b : Λ) (A C : List (Λ × Λ)) (x : Φ.obj ((A ++ [(a, b)]) ++ C)) :
    Φ.place (.mult [a, a, b] (Nat.le_refl 3)) A C
        (Φ.perm (IntervalPerm.ofEq (show (A ++ [(a, a)]) ++ ([(a, b)] ++ C) =
            (A ++ [(a, a), (a, b)]) ++ C by simp))
          (Φ.place (.unit a) A ([(a, b)] ++ C)
            (Φ.perm (IntervalPerm.ofEq (show (A ++ [(a, b)]) ++ C =
              (A ++ []) ++ ([(a, b)] ++ C) by simp)) x))) = x := by
  have e := Φ.mult_unit_left a b (A ++ C) (Φ.perm (IntervalPerm.swapLast A [(a, b)] C) x)
  have e' := congrArg (Φ.perm (IntervalPerm.swapLast A C [(a, b)])) e
  rw [← Φ.perm_trans (IntervalPerm.swapLast A [(a, b)] C),
    IntervalPerm.swapLast_trans_self, Φ.perm_refl] at e'
  refine Eq.trans ?_ e'
  refine congrArg (fun y => Φ.perm _ (Φ.act _ _ y)) ?_
  refine (Φ.act_reindex₃ ((IntervalPerm.swapLast A C [(a, b)]).trans
    (IntervalPerm.ofEq (show (A ++ [(a, b)]) ++ C = A ++ ([(a, b)] ++ C) by simp)))
    (g := .unit a) (ρ' := (IntervalPerm.swapLast (A ++ C) [(a, b)] [(a, a)]).trans
      (IntervalPerm.ofEq (List.append_assoc (A ++ C) [(a, a)] [(a, b)]))) ?_ ?_ x).trans
      (Φ.perm_trans _ _ _)
  all_goals
    try dsimp only [Disc.source_mult, Disc.target_mult, Disc.source_unit,
      Disc.target_unit, arcs_cons_cons, arcs_singleton, span_three]
    simp only [forall_lt_length_append]
    repeat' constructor
    all_goals
      intro i hi
      simp (disch := omega) only [IntervalPerm.dest_trans, IntervalPerm.dest_ofEq,
        IntervalPerm.dest_refl, IntervalPerm.dest_append,
        IntervalPerm.dest_swapLast, List.length_append, List.length_cons, List.length_nil,
        if_pos, if_neg] at hi ⊢ <;> omega

/-- The higher operations kill units, in the middle of a sequence. -/
theorem place_unit_higher (L : List Λ) (h : 3 ≤ L.length) (h' : 4 ≤ L.length) (i : ℕ)
    (hi : i + 1 < L.length) (e : L[i] = L[i + 1]) (A C : List (Λ × Λ))
    (x : Φ.obj ((A ++ arcs (L.take (i + 1))) ++ (arcs (L.drop (i + 1)) ++ C))) :
    Φ.place (.mult L h) A C
        (Φ.perm (IntervalPerm.ofEq (show
            ((A ++ arcs (L.take (i + 1))) ++ [(L[i], L[i])]) ++ (arcs (L.drop (i + 1)) ++ C) =
              (A ++ arcs L) ++ C by
            rw [← nil_append_arcs_unit L i hi e]; simp only [List.append_assoc]))
          (Φ.place (.unit L[i]) (A ++ arcs (L.take (i + 1))) (arcs (L.drop (i + 1)) ++ C)
            (Φ.perm (IntervalPerm.ofEq (show
              (A ++ arcs (L.take (i + 1))) ++ (arcs (L.drop (i + 1)) ++ C) =
                ((A ++ arcs (L.take (i + 1))) ++ []) ++ (arcs (L.drop (i + 1)) ++ C) by
              simp)) x))) = 0 := by
  let π : IntervalPerm ((A ++ arcs (L.take (i + 1))) ++ (arcs (L.drop (i + 1)) ++ C))
      (((A ++ C) ++ arcs (L.take (i + 1))) ++ arcs (L.drop (i + 1))) :=
    ((IntervalPerm.ofEq (show _ = (A ++ (arcs (L.take (i + 1)) ++ arcs (L.drop (i + 1)))) ++ C by
      simp only [List.append_assoc])).trans
      (IntervalPerm.swapLast A (arcs (L.take (i + 1)) ++ arcs (L.drop (i + 1))) C)).trans
      (IntervalPerm.ofEq (by simp only [List.append_assoc]))
  let σ : IntervalPerm (((A ++ C) ++ arcs (L.take (i + 1))) ++ arcs (L.drop (i + 1)))
      ((A ++ arcs (L.take (i + 1))) ++ (arcs (L.drop (i + 1)) ++ C)) :=
    ((IntervalPerm.ofEq (show _ = (A ++ C) ++ (arcs (L.take (i + 1)) ++ arcs (L.drop (i + 1))) by
      simp only [List.append_assoc])).trans
      (IntervalPerm.swapLast A C (arcs (L.take (i + 1)) ++ arcs (L.drop (i + 1))))).trans
      (IntervalPerm.ofEq (by simp only [List.append_assoc]))
  have len : (arcs L).length =
      (arcs (L.take (i + 1))).length + 1 + (arcs (L.drop (i + 1))).length := by
    rw [← nil_append_arcs_unit L i hi e, List.length_append, List.length_append,
      List.length_singleton]
  have e' := congrArg (Φ.perm (IntervalPerm.swapLast A C (Disc.mult L h).target))
    (Φ.mult_unit_higher L h' i hi e (A ++ C) (Φ.perm π x))
  rw [map_zero] at e'
  refine Eq.trans ?_ e'
  refine congrArg (fun y => Φ.perm (IntervalPerm.swapLast A C (Disc.mult L h).target)
    (Φ.act (.mult L h) (A ++ C) y)) ((Φ.act_reindex₃ σ (g := .unit L[i])
    (ρ' := (IntervalPerm.swapLast ((A ++ C) ++ arcs (L.take (i + 1))) (arcs (L.drop (i + 1)))
      [(L[i], L[i])]).trans (IntervalPerm.ofEq (show _ = (A ++ C) ++ arcs L by
        rw [← nil_append_arcs_unit L i hi e]; simp only [List.append_assoc]))) ?_ ?_ x).trans
      (Φ.perm_trans _ _ _))
  all_goals
    try dsimp only [π, σ, Disc.source_mult, Disc.target_mult, Disc.source_unit,
      Disc.target_unit, arcs_cons_cons, arcs_singleton, span_three]
    simp only [forall_lt_length_append]
    repeat' constructor
    all_goals
      intro i hi
      simp (disch := omega) only [IntervalPerm.dest_trans, IntervalPerm.dest_ofEq,
        IntervalPerm.dest_refl, IntervalPerm.dest_append,
        IntervalPerm.dest_swapLast, List.length_append, List.length_cons, List.length_nil,
        if_pos, if_neg] at hi ⊢ <;> omega

end UnitalExtendedCalabiYau

end ChainFactorization
