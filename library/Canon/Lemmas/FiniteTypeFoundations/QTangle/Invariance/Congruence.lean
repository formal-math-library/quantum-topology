import Canon.Lemmas.FiniteTypeFoundations.Join.SideBySide
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Linked

/-!
# The value of a stack depends only on the values of its parts

The integral of a stack is the integrals of its two parts placed side by side, with the pieces
joined. Hence parts with the same values give linked stacks with the same values.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.IsStack.numMinima_eq`: minima add up along the pieces.
* `FiniteTypeFoundations.QTangleDecomposition.IsStack.integral_eq`: the integral of a stack.
* `FiniteTypeFoundations.QTangleDecomposition.IsLinkedStack.exists_isMatching`: matchings of stacks.
* `FiniteTypeFoundations.QTangleDecomposition.SameValue.stack`: stacks of equal values.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord Jacobi

/-- The left upper points of the minima among levels. -/
def cupPoints : List Kontsevich.Level → List (ℕ × ℕ)
  | [] => []
  | l :: ls =>
    (match l.shape with | .cup _ i => [(0, i)] | _ => []) ++
      (cupPoints ls).map fun s => (s.1 + 1, s.2)

theorem cupPoints_append (as bs : List Kontsevich.Level) :
    cupPoints (as ++ bs) =
      cupPoints as ++ (cupPoints bs).map fun s => (as.length + s.1, s.2) := by
  induction as with
  | nil => simp [cupPoints]
  | cons a as ih =>
    simp only [List.cons_append, cupPoints, ih, List.map_append, List.map_map, List.append_assoc,
      List.length_cons]
    congr 3
    funext s
    exact Prod.ext (Nat.add_right_comm _ _ _) rfl

theorem fst_lt_of_mem_cupPoints {ls : List Kontsevich.Level} {s : ℕ × ℕ}
    (h : s ∈ cupPoints ls) : s.1 < ls.length := by
  induction ls generalizing s with
  | nil => simp [cupPoints] at h
  | cons l ls ih =>
    rcases List.mem_append.mp h with h | h
    · rcases hl : l.shape with m | m | m | m <;> simp [hl] at h ⊢
      simp [h]
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
      simpa using ih hu

theorem countP_finRange_cupPoints (ls : List Kontsevich.Level) (P : ℕ × ℕ → Bool) :
    ((List.finRange ls.length).countP fun j =>
      match ls[j].shape with | .cup _ i => P ((j : ℕ), i) | _ => false) =
      (cupPoints ls).countP P := by
  induction ls generalizing P with
  | nil => simp [cupPoints]
  | cons l ls ih =>
    rw [cupPoints, List.countP_append, List.countP_map]
    change List.countP _ (List.finRange (ls.length + 1)) = _
    rw [List.finRange_succ, List.countP_cons, List.countP_map, Nat.add_comm]
    congr 1
    · rcases hl : l.shape with m | m | m | m <;> simp [hl, List.countP_singleton]
    · rw [← ih (P ∘ fun s => (s.1 + 1, s.2))]
      refine List.countP_congr fun j _ => ?_
      simp only [Function.comp_apply]
      rfl

/-- Counting the members of disjoint lists. -/
theorem countP_exists_mem {α β : Type*} [BEq β] [LawfulBEq β] (l : List β) (f : α → List β)
    {L : List α} (hL : L.Nodup) (hd : ∀ a ∈ L, ∀ a' ∈ L, a ≠ a' → (f a).Disjoint (f a')) :
    (l.countP fun b => decide (b ∈ L.flatMap f)) =
      (L.map fun a => l.countP fun b => decide (b ∈ f a)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.nodup_cons] at hL
    rw [List.map_cons, List.sum_cons,
      ← ih hL.2 fun a₁ h₁ a₂ h₂ => hd a₁ (List.mem_cons_of_mem _ h₁) a₂ (List.mem_cons_of_mem _ h₂)]
    clear ih
    have h : ∀ b, b ∈ f a → b ∉ L.flatMap f := fun b hb hb' => by
      obtain ⟨a', ha', hb'⟩ := List.mem_flatMap.mp hb'
      exact hd a (List.mem_cons_self ..) a' (List.mem_cons_of_mem _ ha')
        (fun e => hL.1 (e ▸ ha')) hb hb'
    induction l with
    | nil => simp
    | cons b l ihl =>
      simp only [List.countP_cons, List.flatMap_cons, List.mem_append, Bool.decide_or]
      simp only [List.flatMap_cons, List.mem_append, Bool.decide_or] at ihl
      rw [ihl]
      by_cases h1 : b ∈ f a
      · simp [h1, h b h1]; omega
      · simp [h1]; omega

namespace QTangleDecomposition

variable {X Y Z : Type} {D : QTangleDecomposition X} {A : QTangleDecomposition Y} {B : QTangleDecomposition Z}
  {c : X → List (Y ⊕ Z)}

theorem numMinima_eq_countP (D : QTangleDecomposition X) (x : X) :
    D.numMinima x = (cupPoints D.levels).countP fun s => decide (s ∈ D.walk x) :=
  countP_finRange_cupPoints D.levels fun s => decide (s ∈ D.walk x)

/-- The pieces of a stack have no point in common. -/
theorem disjoint_stackPoints (A : QTangleDecomposition Y) (B : QTangleDecomposition Z) {t t' : Y ⊕ Z}
    (h : t ≠ t') : (stackPoints A B t).Disjoint (stackPoints A B t') := by
  intro s hs hs'
  rcases t with y | z <;> rcases t' with y' | z' <;>
    simp only [stackPoints, Sum.elim_inl, Sum.elim_inr, List.mem_filter, List.mem_map,
      decide_eq_true_eq] at hs hs'
  · exact h (congrArg Sum.inl
      ((A.covers _ ((A.walk_nodup y).2 _ hs.1)).unique hs.1 hs'.1))
  · obtain ⟨u, -, rfl⟩ := hs'
    have := hs.2
    omega
  · obtain ⟨u, -, rfl⟩ := hs
    have := hs'.2
    omega
  · obtain ⟨u, hu, rfl⟩ := hs
    obtain ⟨v, hv, e⟩ := hs'
    simp only [Prod.mk.injEq, Nat.add_left_cancel_iff] at e
    obtain rfl : v = u := Prod.ext e.1 e.2
    exact h (congrArg Sum.inr ((B.covers _ ((B.walk_nodup z).2 _ hu)).unique hu hv))

/-- **Minima add up along the pieces of a stack.** -/
theorem IsStack.numMinima_eq (h : D.IsStack A B c) (x : X) :
    D.numMinima x = ((c x).map (Sum.elim A.numMinima B.numMinima)).sum := by
  have e : D.numMinima x =
      (cupPoints D.levels).countP fun s => decide (s ∈ (c x).flatMap (stackPoints A B)) := by
    rw [numMinima_eq_countP]
    exact List.countP_congr fun s _ => by simp [(h.walk x).perm.mem_iff]
  rw [e, countP_exists_mem _ (stackPoints A B) (h.joining.toIsCutting.nodup x)
    fun a _ a' _ ha => disjoint_stackPoints A B ha]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  rw [h.levels, cupPoints_append, List.countP_append, List.countP_map]
  rcases t with y | z
  · have h0 : ((cupPoints B.levels).countP ((fun s => decide (s ∈ stackPoints A B (Sum.inl y))) ∘
        fun s : ℕ × ℕ => (A.levels.length + s.1, s.2))) = 0 :=
      List.countP_eq_zero.mpr fun s _ => by simp [stackPoints]
    rw [h0, Nat.add_zero, Sum.elim_inl, numMinima_eq_countP]
    exact List.countP_congr fun s hs => by simp [stackPoints, fst_lt_of_mem_cupPoints hs]
  · have h0 : ((cupPoints A.levels).countP fun s => decide (s ∈ stackPoints A B (Sum.inr z))) = 0 :=
      List.countP_eq_zero.mpr fun s hs => by
        have := fst_lt_of_mem_cupPoints hs
        simp only [stackPoints, Sum.elim_inr, decide_eq_true_eq, List.mem_map, not_exists, not_and]
        rintro u _ rfl
        simp at this
    rw [h0, Nat.zero_add, Sum.elim_inr, numMinima_eq_countP]
    exact List.countP_congr fun s _ => by simp [stackPoints, List.mem_map, Prod.ext_iff]

variable {R : Type*} [CommRing R]

/-- Joining pieces that are read as intervals is closing them and joining. -/
theorem joinSpace_closeStrands {T S : Type} {closed : T → Bool} {closed' : S → Bool}
    {c : S → List T}
    (hc : IsJoining (skeletonKinds fun _ : T => false) (skeletonKinds closed') c)
    (hc' : IsJoining (skeletonKinds closed) (skeletonKinds closed') c)
    (u : TangleSpace R (skeletonKinds fun _ : T => false)) :
    joinSpace R hc u = joinSpace R hc' (TangleSpace.closeStrands R _ (skeletonKinds closed)
      (fun t => by cases h : closed t <;> simp [skeletonKinds, h]) u) := by
  induction u using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]
  | hof E => simp

/-- Joining commutes with placing side by side. -/
theorem besideClosed_joinSpace {Y' Z' : Type} [Fintype Y] [DecidableEq Y] [Fintype Z]
    [DecidableEq Z] [Fintype Y'] [DecidableEq Y'] [Fintype Z'] [DecidableEq Z']
    {clY : Y → Bool} {clZ : Z → Bool} {clY' : Y' → Bool} {clZ' : Z' → Bool}
    {cA : Y' → List Y} {cB : Z' → List Z}
    (hA : IsJoining (skeletonKinds clY) (skeletonKinds clY') cA)
    (hB : IsJoining (skeletonKinds clZ) (skeletonKinds clZ') cB)
    (hAB : IsJoining (skeletonKinds (Sum.elim clY clZ)) (skeletonKinds (Sum.elim clY' clZ'))
      (sumPieces cA cB))
    (u : TangleSpace R (skeletonKinds clY)) (v : TangleSpace R (skeletonKinds clZ)) :
    besideClosed clY' clZ' (TangleSpace.join R _ _ cA hA u) (TangleSpace.join R _ _ cB hB v) =
      TangleSpace.join R _ _ _ hAB (besideClosed clY clZ u v) := by
  rw [besideClosed, LinearMap.compr₂_apply, besideClosed, LinearMap.compr₂_apply,
    TangleSpace.beside_join_join R hA hB _ _
      (fun s => by cases h : clY s <;> simp [skeletonKinds, h])
      (fun s => by cases h : clZ s <;> simp [skeletonKinds, h])]
  exact closeStrands_joinSpace _ _ (isJoining_sumPieces hA hB) hAB _

/-- Cuttings that list the same pieces join alike. -/
theorem joinSpace_congr {T S : Type} {closed : T → Bool} {closed' : S → Bool} {c c' : S → List T}
    (hc : IsJoining (skeletonKinds closed) (skeletonKinds closed') c)
    (hc' : IsJoining (skeletonKinds closed) (skeletonKinds closed') c')
    (h : ∀ s, (skeletonKinds closed' s).SameLegs (c' s) (c s))
    (u : TangleSpace R (skeletonKinds closed)) : joinSpace R hc u = joinSpace R hc' u := by
  induction u using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]
  | hof E =>
    simp only [joinSpace_of]
    exact TangleSpace.of_iso (TangleDiagram.iso_join_of_sameLegs E hc.toIsCutting hc'.toIsCutting
      (skeletonKinds_interval_or_circle closed') h) |>.symm

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

omit [Fintype X] [DecidableEq X] [Algebra ℚ R] in
/-- The two integrals side by side, joined, from one product of series. -/
theorem IsStack.joinSpace_besideClosed (h : D.IsStack A B c) (u : CompletedChordAlgebra R Y)
    (v : CompletedChordAlgebra R Z) (d : ℕ) :
    joinSpace R h.isJoining ((completedChordsToJacobi R (fun _ => false)
        (CompletedChordAlgebra.pull R (Sum.elim some fun _ => none) u *
          CompletedChordAlgebra.pull R (Sum.elim (fun _ => none) some) v)).1 d) =
      joinSpace R h.joining (∑ q ∈ Finset.antidiagonal d, besideClosed A.closed B.closed
        ((completedChordsToJacobi R A.closed u).1 q.1)
        ((completedChordsToJacobi R B.closed v).1 q.2)) := by
  rw [completedChordsToJacobi_apply, GradedCompletion.component_mul, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [CompletedChordAlgebra.component_pull, CompletedChordAlgebra.component_pull,
    chordsToJacobi_mul R (interval_or_asterisk fun _ => rfl),
    chordsToJacobi_pull_embed (Sum.inl_injective) (fun x y => by rcases x <;> simp [eq_comm]),
    chordsToJacobi_pull_embed (Sum.inr_injective) (fun x y => by rcases x <;> simp [eq_comm]),
    stack_joinSpace_comm, joinSpace_closeStrands h.isJoining h.joining,
    closeStrands_stack_embed, closeStrands_chordsToJacobi, closeStrands_chordsToJacobi,
    completedChordsToJacobi_apply, completedChordsToJacobi_apply]

/-- **The integral of a stack is the integrals of its parts side by side, with the pieces
joined.** -/
theorem IsStack.integral_eq (h : D.IsStack A B c) (d : ℕ) :
    (D.integral Φ).1 d = joinSpace R h.joining (∑ q ∈ Finset.antidiagonal d,
      besideClosed A.closed B.closed ((A.integral Φ).1 q.1) ((B.integral Φ).1 q.2)) := by
  rw [integral, h.completedChordsToJacobi_withNu Φ A.numMinima B.numMinima D.numMinima
    h.numMinima_eq d, h.joinSpace_besideClosed]
  rfl

omit [Fintype X] [DecidableEq X] [Algebra ℚ R] in
/-- **Matchings of the parts give one of linked stacks**, and joining commutes with it. -/
theorem IsLinkedStack.exists_isMatching {X' Y' Z' : Type} [Fintype X'] [DecidableEq X'] [Fintype Y']
    [DecidableEq Y'] [Fintype Z'] [DecidableEq Z'] {D' : QTangleDecomposition X'}
    {A' : QTangleDecomposition Y'} {B' : QTangleDecomposition Z'} {c' : X' → List (Y' ⊕ Z')}
    (h : D.IsLinkedStack A B c) (h' : D'.IsLinkedStack A' B' c') {πA : Y' ≃ Y} {πB : Z' ≃ Z}
    (mA : A.IsMatching A' πA) (mB : B.IsMatching B' πB) :
    ∃ (π : X' ≃ X) (hm : D.IsMatching D' π), ∀ u v,
      TangleSpace.join R _ _ _ hm.isJoining
          (joinSpace R h.joining (besideClosed A.closed B.closed u v)) =
        joinSpace R h'.joining (besideClosed A'.closed B'.closed
          (TangleSpace.join R _ _ _ mA.isJoining u) (TangleSpace.join R _ _ _ mB.isJoining v)) := by
  let π₀ : Y' ⊕ Z' ≃ Y ⊕ Z := Equiv.sumCongr πA πB
  have hcl : ∀ t, Sum.elim A.closed B.closed (π₀ t) = Sum.elim A'.closed B'.closed t := by
    rintro (y | z)
    · exact mA.closed y
    · exact mB.closed z
  have hentry : ∀ t, Sum.elim A'.closed B'.closed t = false →
      Sum.elim A.entryPlace B.entryPlace (π₀ t) = Sum.elim A'.entryPlace B'.entryPlace t := by
    rintro (y | z) e
    · exact mA.entry y e
    · exact mB.entry z e
  have hexit : ∀ t, Sum.elim A'.closed B'.closed t = false →
      Sum.elim A.exitPlace B.exitPlace (π₀ t) = Sum.elim A'.exitPlace B'.exitPlace t := by
    rintro (y | z) e
    · exact mA.exit y e
    · exact mB.exit z e
  have hlink : ∀ t t', Link A' B' t t' → Link A B (π₀ t) (π₀ t') := by
    rintro (y | z) (y' | z') hl
    · exact hl.elim
    · obtain ⟨hy, hz, i, hi, hi'⟩ := hl
      exact ⟨(mA.closed y).trans hy, (mB.closed z').trans hz, i, (mA.exit y hy).trans hi,
        (mB.entry z' hz).trans hi'⟩
    · obtain ⟨hy, hz, i, hi, hi'⟩ := hl
      exact ⟨(mA.closed y').trans hy, (mB.closed z).trans hz, i, (mB.exit z hz).trans hi,
        (mA.entry y' hy).trans hi'⟩
    · exact hl.elim
  have hstart : ∀ t, StartsOutside A' B' t → StartsOutside A B (π₀ t) := by
    rintro (y | z) ⟨e, e'⟩
    · exact ⟨(mA.closed y).trans e, by rw [mA.entry y e]; exact e'⟩
    · exact ⟨(mB.closed z).trans e, by rw [mB.entry z e]; exact e'⟩
  have hend : ∀ t, EndsOutside A' B' t → EndsOutside A B (π₀ t) := by
    rintro (y | z) ⟨e, e'⟩
    · exact ⟨(mA.closed y).trans e, by rw [mA.exit y e]; exact e'⟩
    · exact ⟨(mB.closed z).trans e, by rw [mB.exit z e]; exact e'⟩
  have hL : Linkage A B D'.closed fun x' => (c' x').map π₀ := by
    have hne : ∀ x', (c' x').map π₀ ≠ [] := fun x' => by simp [h'.linkage.ne_nil x']
    refine ⟨⟨⟨fun x' => (h'.joining.toIsCutting.nodup x').map π₀.injective, ?_, ?_⟩, ?_⟩,
      hne, fun x' => ?_, fun x' hx => ?_, fun x' hx => ?_⟩
    · intro x₁ x₂ hx t ht ht'
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      exact h'.joining.toIsCutting.disjoint x₁ x₂ hx hu
        ((List.mem_map_of_injective π₀.injective).mp ht')
    · intro t
      obtain ⟨x', hx'⟩ := h'.joining.toIsCutting.cover (π₀.symm t)
      exact ⟨x', List.mem_map.mpr ⟨_, hx', π₀.apply_symm_apply t⟩⟩
    · intro x'
      rcases h'.joining.kind x' with ⟨t, ht, e, e'⟩ | ⟨he, e'⟩
      · exact Or.inl ⟨π₀ t, by simp [ht], by simpa [skeletonKinds, hcl] using e, e'⟩
      · refine Or.inr ⟨fun u hu => ?_, e'⟩
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
        simpa [skeletonKinds, hcl] using he t ht
    · exact List.isChain_map _ |>.mpr ((h'.linkage.chain x').imp fun _ _ => hlink _ _)
    · rw [List.head_map, List.getLast_map]
      exact ⟨hstart _ (h'.linkage.arc x' hx).1, hend _ (h'.linkage.arc x' hx).2⟩
    · rcases h'.linkage.circle x' hx with ⟨t, ht, e⟩ | hl
      · exact Or.inl ⟨π₀ t, by simp [ht], (hcl t).trans e⟩
      · refine Or.inr ?_
        rw [List.head_map, List.getLast_map]
        exact hlink _ _ hl
  obtain ⟨π, hπ⟩ := h.linkage.exists_equiv hL
  have harc : ∀ x', D'.closed x' = false → c (π x') = (c' x').map π₀ := fun x' hx => by
    simpa [skeletonKinds, hx, SiteKind.SameLegs] using (hπ x').2
  have hm : D.IsMatching D' π := by
    refine ⟨fun x' => (hπ x').1, fun x' hx => ?_, fun x' hx => ?_⟩
    · rw [h.entry _ ((hπ x').1.trans hx), h'.entry x' hx]
      simp only [harc x' hx, List.head_map]
      exact hentry _ (by
        have := (h'.linkage.arc x' hx).1
        generalize (c' x').head _ = w at this
        rcases w with y | z <;> exact this.1)
    · rw [h.exit _ ((hπ x').1.trans hx), h'.exit x' hx]
      simp only [harc x' hx, List.getLast_map]
      exact hexit _ (by
        have := (h'.linkage.arc x' hx).2
        generalize (c' x').getLast _ = w at this
        rcases w with y | z <;> exact this.1)
  have hsum : IsJoining (skeletonKinds (Sum.elim A.closed B.closed))
      (skeletonKinds (Sum.elim A'.closed B'.closed))
      (sumPieces (fun y => [πA y]) fun z => [πB z]) := by
    have e : ∀ t, sumPieces (fun y => [πA y]) (fun z => [πB z]) t = [π₀ t] := by
      rintro (y | z) <;> rfl
    rw [show sumPieces (fun y => [πA y]) (fun z => [πB z]) = fun t => [π₀ t] from funext e]
    exact isJoining_equiv π₀ (fun t => by simp only [skeletonKinds, hcl])
      (skeletonKinds_interval_or_circle _)
  have hc2 : IsJoining (skeletonKinds (Sum.elim A.closed B.closed)) (skeletonKinds D'.closed)
      fun x' => c (π x') := by
    refine ⟨⟨fun x' => h.joining.toIsCutting.nodup _, fun x₁ x₂ hne => ?_, fun t => ?_⟩,
      fun x' => ?_⟩
    · exact h.joining.toIsCutting.disjoint _ _ (π.injective.ne hne)
    · obtain ⟨x, hx⟩ := h.joining.toIsCutting.cover t
      exact ⟨π.symm x, by simpa using hx⟩
    · have e : skeletonKinds D.closed (π x') = skeletonKinds D'.closed x' := by
        simp only [skeletonKinds, (hπ x').1]
      have := h.joining.kind (π x')
      rwa [e] at this
  refine ⟨π, hm, fun u v => ?_⟩
  refine (TangleSpace.join_join R h.joining hm.isJoining hc2 (fun x' => by simp) _).trans ?_
  rw [besideClosed_joinSpace mA.isJoining mB.isJoining hsum]
  refine ((TangleSpace.join_join R hsum h'.joining hL.joining (fun x' => ?_) _).trans ?_).symm
  rotate_left
  · exact joinSpace_congr hL.joining hc2 (fun x' => (hπ x').2) _
  · induction c' x' with
    | nil => rfl
    | cons t l ih => rcases t with y | z <;> simp [sumPieces, π₀] at ih ⊢ <;> exact ih

/-- **Linked stacks of parts with the same values have the same value.** -/
theorem SameValue.stack {X' Y' Z' : Type} [Fintype X'] [DecidableEq X'] [Fintype Y']
    [DecidableEq Y'] [Fintype Z'] [DecidableEq Z'] {D' : QTangleDecomposition X'}
    {A' : QTangleDecomposition Y'} {B' : QTangleDecomposition Z'} {c' : X' → List (Y' ⊕ Z')}
    (h : D.IsLinkedStack A B c) (h' : D'.IsLinkedStack A' B' c') (hA : SameValue Φ A A')
    (hB : SameValue Φ B B') : SameValue Φ D D' := by
  obtain ⟨πA, mA, eA⟩ := hA.exists_matching
  obtain ⟨πB, mB, eB⟩ := hB.exists_matching
  obtain ⟨π, hm, key⟩ := h.exists_isMatching (R := R) h' mA mB
  refine ⟨h.top.trans (hA.top.trans h'.top.symm), h.bottom.trans (hB.bottom.trans h'.bottom.symm),
    π, hm, fun d => ?_⟩
  rw [h.toIsStack.integral_eq, h'.toIsStack.integral_eq, map_sum, map_sum, map_sum]
  simp only [eA, eB, key]

end QTangleDecomposition

end FiniteTypeFoundations
