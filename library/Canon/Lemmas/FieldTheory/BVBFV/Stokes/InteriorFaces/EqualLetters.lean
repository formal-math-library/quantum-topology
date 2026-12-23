/-
Hidden faces with two equal odd external fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.ClusterOrder

/-!
# Hidden faces with two equal odd external fields

The two ways to match the external insertions of a collapsing subgraph with two equal odd letters
have opposite signs.

## Main results

* `BVBFV.hiddenFaceTotal_eq_zero_of_odd`: the contributions of these subgraphs cancel.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BVBFV

section Sign

variable {α : Type*} [LinearOrder α]

/-- Two factors of the same degree exchange their keys, which no factor before them has. -/
theorem sortingSign_exchange (A B C : List (ℤ × α)) (d : ℤ) {a b : α} (hab : a ≠ b)
    (h : ∀ y ∈ A ++ B, y.2 ≠ a ∧ y.2 ≠ b) :
    sortingSign (A ++ (d, a) :: (B ++ (d, b) :: C)) =
      (d * d).negOnePow * sortingSign (A ++ (d, b) :: (B ++ (d, a) :: C)) := by
  have key {a b : α} (hab : a ≠ b) (h : ∀ y ∈ A ++ B, y.2 ≠ a ∧ y.2 ≠ b) :
      sortingSign (A ++ (d, a) :: (B ++ (d, b) :: C)) = (d * degreeTotal A).negOnePow *
        ((d * (d + degreeTotal (A ++ B))).negOnePow *
          sortingSign ((d, b) :: (d, a) :: (A ++ B ++ C))) := by
    rw [sortingSign_move_front A _ (d, a) fun y hy => (h y (List.mem_append_left B hy)).1,
      ← List.append_assoc, sortingSign_move_front ((d, a) :: A ++ B) C (d, b) fun y hy => ?_]
    · simp [degreeTotal]
    · rcases List.mem_cons.1 hy with rfl | hy
      exacts [hab, (h y hy).2]
  have e := sortingSign_swap_adjacent [] (A ++ B ++ C) (x := (d, b)) (y := (d, a)) hab.symm
  rw [List.nil_append, List.nil_append] at e
  dsimp only at e
  rw [key hab h, key hab.symm fun y hy => (h y hy).symm, e]
  ac_rfl

/-- Two factors of the same degree exchange their keys. -/
theorem sortingSign_keyed_exchange {J : Type*} (deg : J → ℤ) {f g : J → α} {L : List J}
    (hL : L.Nodup) {x y : J} (hx : x ∈ L) (hy : y ∈ L) (hd : deg x = deg y) (hf : f x ≠ f y)
    (ex : g x = f y) (ey : g y = f x)
    (h : ∀ z, z ≠ x → z ≠ y → g z = f z ∧ f z ≠ f x ∧ f z ≠ f y) :
    sortingSign (keyed deg g L) = (deg x * deg x).negOnePow * sortingSign (keyed deg f L) := by
  have key {A B C : List J} {x y : J} (hL : (A ++ x :: (B ++ y :: C)).Nodup) (hd : deg x = deg y)
      (hf : f x ≠ f y) (ex : g x = f y) (ey : g y = f x)
      (h : ∀ z, z ≠ x → z ≠ y → g z = f z ∧ f z ≠ f x ∧ f z ≠ f y) :
      sortingSign (keyed deg g (A ++ x :: (B ++ y :: C))) =
        (deg x * deg x).negOnePow * sortingSign (keyed deg f (A ++ x :: (B ++ y :: C))) := by
    have hz (z) (hz : z ∈ A ++ B ∨ z ∈ C) : z ≠ x ∧ z ≠ y := by
      simp only [List.nodup_append, List.nodup_cons, List.mem_cons, List.mem_append] at hL hz
      grind
    have e (D : List J) (hD : ∀ z ∈ D, z ≠ x ∧ z ≠ y) : keyed deg g D = keyed deg f D :=
      List.map_congr_left fun z hz => by rw [(h z (hD z hz).1 (hD z hz).2).1]
    have hw : ∀ w ∈ keyed deg f A ++ keyed deg f B, w.2 ≠ f y ∧ w.2 ≠ f x := fun w hw => by
      rw [← List.map_append] at hw
      obtain ⟨z, hz', rfl⟩ := List.mem_map.1 hw
      have hz' := hz z (.inl hz')
      exact (h z hz'.1 hz'.2).2.symm
    have e' := sortingSign_exchange (keyed deg f A) (keyed deg f B) (keyed deg f C) (deg x)
      hf.symm hw
    simp only [keyed, List.map_append, List.map_cons] at e e' ⊢
    rw [e A fun z hz' => hz z (.inl (List.mem_append_left B hz')),
      e B fun z hz' => hz z (.inl (List.mem_append_right A hz')),
      e C fun z hz' => hz z (.inr hz'), ex, ey, ← hd, e']
  obtain ⟨A, R, rfl⟩ := List.append_of_mem hx
  rcases List.mem_append.1 hy with hy | hy
  · obtain ⟨B, C, rfl⟩ := List.append_of_mem hy
    rw [List.append_assoc, List.cons_append] at hL ⊢
    rw [hd, key hL hd.symm hf.symm ey ex fun z h₁ h₂ => (h z h₂ h₁).imp_right And.symm]
  · obtain ⟨B, C, rfl⟩ :=
      List.append_of_mem ((List.mem_cons.1 hy).resolve_left fun e => hf (by rw [e]))
    exact key hL hd hf ex ey h

end Sign

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}

section Key

variable {k : ℕ} {τ : Fin k → V.Monomial} {S : List (G.variables ι).Point}
  {Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The two ways to number two external insertions of the same degree. -/
theorem sortingSign_rev {σ : {h // Q h = none} → Fin 2} (hσ : Function.Bijective σ) {d : ℤ}
    (hd : ∀ h, Q h = none → fieldDegree n h.field = d) [DecidablePred fun h => Q h = none] :
    sortingSign (actionOrder V G τ S (collapsedRank V G τ S Q fun h =>
      if hh : Q h = none then (σ ⟨h, hh⟩).rev.1 else 0)) =
        (d * d).negOnePow * sortingSign (actionOrder V G τ S (collapsedRank V G τ S Q fun h =>
          if hh : Q h = none then (σ ⟨h, hh⟩).1 else 0)) := by
  obtain ⟨h₀, e₀⟩ := hσ.2 0
  obtain ⟨h₁, e₁⟩ := hσ.2 1
  have hne : h₀.1 ≠ h₁.1 := fun e => by
    rw [Subtype.ext e, e₁] at e₀
    exact one_ne_zero e₀
  rw [actionOrder_eq_keyed, actionOrder_eq_keyed, sortingSign_keyed_exchange slotItemDegree
    nodup_actionSlots (mem_actionSlots (Sum.inr h₀.1)) (mem_actionSlots (Sum.inr h₁.1))
    ((hd _ h₀.2).trans (hd _ h₁.2).symm) (f := slotKey (collapsedRank V G τ S Q fun h =>
      if hh : Q h = none then (σ ⟨h, hh⟩).1 else 0))]
  · exact congrArg (fun d : ℤ => (d * d).negOnePow * _) (hd _ h₀.2)
  · simp [slotKey, collapsedRank, h₀.2, h₁.2, e₀, e₁]
  · simp [slotKey, collapsedRank, h₀.2, h₁.2, e₀, e₁]
  · simp [slotKey, collapsedRank, h₀.2, h₁.2, e₀, e₁]
  · rintro ((v | b) | h) hz hz'
    · have := v.2
      simp [slotKey, collapsedRank, h₀.2, h₁.2, e₀, e₁]
      omega
    · have := b.2
      simp [slotKey, collapsedRank, h₀.2, h₁.2, e₀, e₁]
      omega
    · have hh : Q h ≠ none := fun hh => match e : σ ⟨h, hh⟩ with
        | 0 => hz (congrArg Sum.inr (congrArg Subtype.val (hσ.1 (e.trans e₀.symm))))
        | 1 => hz' (congrArg Sum.inr (congrArg Subtype.val (hσ.1 (e.trans e₁.symm))))
      obtain ⟨h', hh'⟩ := Option.ne_none_iff_exists'.1 hh
      have key (T p : ℕ) (hp : p < T) : p ≠ T ∧ 2 * p ≠ 2 * T + 1 ∧ 2 * p + 1 ≠ 2 * T := by omega
      have h₂ := key _ _ (position_lt_insertionCount h)
      have h₃ := key _ _ (position_lt_insertionCount h')
      cases hf : h.field <;> simp [slotKey, collapsedRank, h₀.2, h₁.2, e₀, e₁, hh', hf]
      exacts [⟨h₂.1, h₂.2.1⟩, ⟨h₃.2.2, h₃.1⟩]

end Key

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Collapsing subgraphs that leave the same odd field twice contribute zero. -/
theorem hiddenFaceTotal_eq_zero_of_odd [Fintype ι] [DecidableEq ι] {a : ι ⊕ ι}
    (ha : Odd (fieldDegree n a)) (j : ℕ) (x : M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) : hiddenFaceTotal V G j [a, a] x v = 0 := by
  classical
  refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun Q _ => ?_
  have hw (i : Fin ([a, a] : List (ι ⊕ ι)).length) : ([a, a] : List (ι ⊕ ι)).get i = a :=
    (List.mem_pair.1 (List.get_mem _ i)).elim id id
  simp only [hw]
  refine Finset.sum_involution (fun σ _ h => Fin.rev (σ h)) (fun σ _ => ?_) (fun σ _ hσ e => ?_)
    (fun _ _ => Finset.mem_univ _) fun σ _ => funext fun h => Fin.rev_rev _
  · by_cases h : Function.Bijective σ ∧ ∀ h : {h // Q h = none}, a = h.1.field
    · have h' : Function.Bijective (fun h => Fin.rev (σ h)) := Fin.rev_bijective.comp h.1
      have hs := sortingSign_rev (Q := Q) (σ := σ) h.1 (d := fieldDegree n a) fun g hg => by
        rw [h.2 ⟨g, hg⟩]
      rw [if_pos h, if_pos ⟨h', h.2⟩, hs, Int.negOnePow_odd _ (ha.mul ha), hbarMonomial,
        hbarMonomial, ← add_mul, ← map_add, neg_one_mul, Units.val_neg, Int.cast_neg, mul_neg,
        neg_mul, add_neg_cancel, map_zero, zero_mul]
    · rw [if_neg h, if_neg fun h' => h ⟨?_, h'.2⟩, add_zero]
      simpa [Function.comp_def] using Fin.rev_bijective.comp h'.1
  · refine hσ (if_neg fun h => ?_)
    obtain ⟨g, hg⟩ := h.1.2 ⟨0, Nat.zero_lt_succ 1⟩
    have := congrFun e g
    rw [hg] at this
    exact one_ne_zero (congrArg Fin.val this)

end BVBFV
