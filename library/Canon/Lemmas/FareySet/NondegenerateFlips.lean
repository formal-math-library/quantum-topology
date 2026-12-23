import Canon.Lemmas.FareySet.SelfFoldedFlips
import Canon.Lemmas.FareySet.Holonomy

/-!
# Diagonal exchanges among triangulations without self-folded triangle

An ideal triangulation has no self-folded triangle when `T.cornerCount i i = 0` for every edge
`i`. On a surface with finitely many edges, all inner, any two such triangulations are joined by
diagonal exchanges through triangulations of this kind, up to re-indexing.

The proof starts from a chain through all triangulations and replaces each of its members by the
end of a descent, a chain of exchanges of outer edges of self-folded triangles. Two descents from
neighbouring triangulations end at triangulations joined through triangulations without
self-folded triangle, by induction on the number of self-folded triangles: the first exchanges
close up to a square or a pentagon (`IsFlip.exists_isFlip_adjacent`).

## Main results

* `FareySet.IdealTriangulation.isInnerEdge_of_forall`: if all edges of one triangulation are
  inner, so are those of every other one.
* `FareySet.IdealTriangulation.exists_reflTransGen_isFlip_nondegenerate`: the connectivity.
-/

open Relation

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} [IsFareyAction G C] {ι : Type*}

omit [IsFareyAction G C] in
/-- If every edge of one triangulation is inner, every edge of any other triangulation on the
same Farey set is inner. -/
theorem isInnerEdge_of_forall (T U : IdealTriangulation G p cusp ι) (h : ∀ i, T.IsInnerEdge i)
    (i : ι) : U.IsInnerEdge i := by
  intro a b hab
  by_contra hno
  push Not at hno
  have hne : a ≠ b := by
    intro e
    have := U.label_eq_none_of_isDiag s(a, b) (by simpa using e)
    rw [hab] at this
    exact Option.some_ne_none i this
  cases hl : T.label s(a, b) with
  | none =>
    obtain ⟨t, -, x, y, c, d, hxy, -, h1, h2⟩ := T.exists_crosses s(a, b) (by simpa using hne) hl
    rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hno _ h1
    · exact hno _ h2
  | some j =>
    obtain ⟨c, hc⟩ := h j a b hl
    exact hno c hc

variable [Fintype ι]

omit [IsFareyAction G C] in
/-- The number of self-folded triangles does not depend on the indices. -/
theorem sum_cornerCount_self_reindex (T : IdealTriangulation G p cusp ι) (σ : Equiv.Perm ι) :
    ∑ i, (T.reindex σ).cornerCount i i = ∑ i, T.cornerCount i i := by
  simp only [cornerCount_reindex]
  exact Equiv.sum_comp σ fun i => T.cornerCount i i

/-- `IsDescent T U`: `U` has no self-folded triangle and is reached from `T` by diagonal
exchanges that lower the number of self-folded triangles. -/
private def IsDescent (T U : IdealTriangulation G p cusp ι) : Prop :=
  ReflTransGen (fun A B : IdealTriangulation G p cusp ι => (∃ α, A.IsFlip B α) ∧
    (∑ i, B.cornerCount i i) < ∑ i, A.cornerCount i i) T U ∧ ∑ i, U.cornerCount i i = 0

/-- `IsJoined U V`: a chain of diagonal exchanges through triangulations without self-folded
triangle leads from `U` to a re-indexing of `V`. -/
private def IsJoined (U V : IdealTriangulation G p cusp ι) : Prop :=
  ∃ σ : Equiv.Perm ι, ReflTransGen (fun A B : IdealTriangulation G p cusp ι =>
    (∃ i, A.IsFlip B i) ∧ (∀ i, A.cornerCount i i = 0) ∧ ∀ i, B.cornerCount i i = 0)
    U (V.reindex σ)

variable {T T' U V W : IdealTriangulation G p cusp ι}

omit [IsFareyAction G C] [Fintype ι] in
private theorem IsJoined.trans (h : IsJoined U V) (h' : IsJoined V W) : IsJoined U W := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨τ, hτ⟩ := h'
  refine ⟨τ * σ, hσ.trans ?_⟩
  rw [← reindex_reindex]
  refine ReflTransGen.lift (fun A : IdealTriangulation G p cusp ι => A.reindex σ) ?_ _ _ hτ
  rintro A B ⟨⟨i, hi⟩, hA, hB⟩
  exact ⟨⟨_, hi.reindex σ⟩, fun j => by rw [cornerCount_reindex]; exact hA _,
    fun j => by rw [cornerCount_reindex]; exact hB _⟩

omit [IsFareyAction G C] in
private theorem IsDescent.reindex (h : IsDescent T U) (σ : Equiv.Perm ι) :
    IsDescent (T.reindex σ) (U.reindex σ) := by
  refine ⟨ReflTransGen.lift (fun A : IdealTriangulation G p cusp ι => A.reindex σ) ?_ _ _ h.1, ?_⟩
  · rintro A B ⟨⟨α, hα⟩, hlt⟩
    exact ⟨⟨_, hα.reindex σ⟩, by simpa only [sum_cornerCount_self_reindex] using hlt⟩
  · rw [sum_cornerCount_self_reindex]
    exact h.2

private theorem exists_isDescent (hin : ∀ (A : IdealTriangulation G p cusp ι) i, A.IsInnerEdge i)
    (T : IdealTriangulation G p cusp ι) : ∃ U, IsDescent T U := by
  induction hk : ∑ i, T.cornerCount i i using Nat.strong_induction_on generalizing T with
  | _ k ih =>
    by_cases h0 : k = 0
    · exact ⟨T, ReflTransGen.refl, hk.trans h0⟩
    obtain ⟨α, T', hf, hlt⟩ := exists_isFlip_sum_lt (hin T) (by omega)
    obtain ⟨U, hU, hU0⟩ := ih _ (hk ▸ hlt) T' rfl
    exact ⟨U, hU.head ⟨⟨α, hf⟩, hlt⟩, hU0⟩

omit [IsFareyAction G C] in
/-- The first step of a descent from a triangulation with a self-folded triangle. -/
private theorem IsDescent.exists_step (h : IsDescent T U) (h0 : ∑ i, T.cornerCount i i ≠ 0) :
    ∃ (α : ι) (T₁ : IdealTriangulation G p cusp ι), T.IsFlip T₁ α ∧
      (∑ i, T₁.cornerCount i i) < ∑ i, T.cornerCount i i ∧ IsDescent T₁ U := by
  rcases h.1.cases_head with rfl | ⟨T₁, ⟨⟨α, hf⟩, hlt⟩, hr⟩
  · exact absurd h.2 h0
  · exact ⟨α, T₁, hf, hlt, hr, h.2⟩

variable {X Y : IdealTriangulation G p cusp ι} {α β : ι}

omit [IsFareyAction G C] in
/-- The descents from two triangulations `T₁`, `T₂` are joined when they are joined from the
members of a square or pentagon between them. -/
private theorem isJoined_of_adjacent {k : ℕ}
    (ih : ∀ A B : IdealTriangulation G p cusp ι, (∑ i, A.cornerCount i i) ≤ k →
      (∑ i, B.cornerCount i i) ≤ k → (A = B ∨ ∃ β, A.IsFlip B β) →
      ∀ A' B', IsDescent A A' → IsDescent B B' → IsJoined A' B')
    {σ : Equiv.Perm ι} (hXY : Y = X.reindex σ ∨ ∃ l, Y.IsFlip (X.reindex σ) l)
    (hX : (∑ i, X.cornerCount i i) ≤ k) (hY : (∑ i, Y.cornerCount i i) ≤ k)
    {X' Y' : IdealTriangulation G p cusp ι} (hX' : IsDescent X X') (hY' : IsDescent Y Y') :
    IsJoined Y' X' := by
  have h := ih Y (X.reindex σ) hY (by rw [sum_cornerCount_self_reindex]; exact hX) hXY Y' _ hY'
    (hX'.reindex σ)
  exact h.trans ⟨σ, ReflTransGen.refl⟩

private theorem isJoined_descents (hin : ∀ (A : IdealTriangulation G p cusp ι) i, A.IsInnerEdge i)
    (k : ℕ) : ∀ T T' : IdealTriangulation G p cusp ι, (∑ i, T.cornerCount i i) ≤ k →
      (∑ i, T'.cornerCount i i) ≤ k → (T = T' ∨ ∃ β, T.IsFlip T' β) →
      ∀ U U', IsDescent T U → IsDescent T' U' → IsJoined U U' := by
  induction k with
  | zero =>
    intro T T' hT hT' hadj U U' hU hU'
    have eq : ∀ {A A' : IdealTriangulation G p cusp ι}, (∑ i, A.cornerCount i i) ≤ 0 →
        IsDescent A A' → A' = A := by
      intro A A' hA h
      rcases h.1.cases_head with rfl | ⟨B, ⟨-, hlt⟩, -⟩
      · rfl
      · omega
    obtain rfl := eq hT hU
    obtain rfl := eq hT' hU'
    refine ⟨1, ?_⟩
    rw [reindex_one]
    rcases hadj with rfl | ⟨β, hβ⟩
    · exact ReflTransGen.refl
    · refine ReflTransGen.single ⟨⟨β, hβ⟩, fun i => ?_, fun i => ?_⟩
      · exact (Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp hT)) i (Finset.mem_univ i)
      · exact (Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp hT')) i (Finset.mem_univ i)
  | succ k ih =>
    have same : ∀ T : IdealTriangulation G p cusp ι, (∑ i, T.cornerCount i i) ≤ k + 1 →
        ∀ U U', IsDescent T U → IsDescent T U' → IsJoined U U' := by
      intro T hT U U' hU hU'
      by_cases hT' : (∑ i, T.cornerCount i i) ≤ k
      · exact ih T T hT' hT' (Or.inl rfl) U U' hU hU'
      obtain ⟨α, T₁, hα, hlt, hU₁⟩ := hU.exists_step (by omega)
      obtain ⟨β, T₂, hβ, hlt', hU₂⟩ := hU'.exists_step (by omega)
      by_cases hne : β = α
      · subst hne
        obtain rfl := hα.unique hβ
        exact ih T₁ T₁ (by omega) (by omega) (Or.inl rfl) U U' hU₁ hU₂
      obtain ⟨X, Y, σ, hX, hY, hXY⟩ := hα.exists_isFlip_adjacent hlt hβ hne
      have h₁ := hα.sum_cornerCount_self_lt_of_lt hlt hβ hne hX
      have h₂ := hβ.sum_cornerCount_self_lt_of_lt hlt' hα (Ne.symm hne) hY
      obtain ⟨X', hX'⟩ := exists_isDescent hin X
      obtain ⟨Y', hY'⟩ := exists_isDescent hin Y
      exact (ih T₁ Y (by omega) (by omega) (Or.inr ⟨β, hY⟩) U Y' hU₁ hY').trans
        ((isJoined_of_adjacent ih hXY (by omega) (by omega) hX' hY').trans
          (ih X T₂ (by omega) (by omega) (Or.inr ⟨α, hX.symm⟩) X' U' hX' hU₂))
    intro T T' hT hT' hadj U U' hU hU'
    rcases hadj with rfl | ⟨β, hβ⟩
    · exact same T hT U U' hU hU'
    rcases lt_trichotomy (∑ i, T'.cornerCount i i) (∑ i, T.cornerCount i i) with h | h | h
    · exact same T hT U U' hU ⟨hU'.1.head ⟨⟨β, hβ⟩, h⟩, hU'.2⟩
    swap
    · exact same T' hT' U U' ⟨hU.1.head ⟨⟨β, hβ.symm⟩, h⟩, hU.2⟩ hU'
    by_cases hk : (∑ i, T.cornerCount i i) ≤ k
    · exact ih T T' hk (by omega) (Or.inr ⟨β, hβ⟩) U U' hU hU'
    obtain ⟨α, T₁, hα, hlt, hU₁⟩ := hU.exists_step (by omega)
    have hne : β ≠ α := by
      rintro rfl
      obtain rfl := hα.unique hβ
      omega
    obtain ⟨X, Y, σ, hX, hY, hXY⟩ := hα.exists_isFlip_adjacent hlt hβ hne
    have h₁ := hα.sum_cornerCount_self_lt_of_lt hlt hβ hne hX
    have h₂ := hα.sum_cornerCount_self_le_of_eq hlt hβ hne h hY
    obtain ⟨X', hX'⟩ := exists_isDescent hin X
    obtain ⟨Y', hY'⟩ := exists_isDescent hin Y
    exact (ih T₁ Y (by omega) (by omega) (Or.inr ⟨β, hY⟩) U Y' hU₁ hY').trans
      ((isJoined_of_adjacent ih hXY (by omega) (by omega) hX' hY').trans
        (same T' hT' X' U' ⟨hX'.1.head ⟨⟨α, hX⟩, h₁⟩, hX'.2⟩ hU'))

/-- **Connectivity without self-folded triangles.** On a surface with finitely many edges, all
inner, any two ideal triangulations without self-folded triangle are joined, up to re-indexing,
by a chain of diagonal exchanges all whose members have no self-folded triangle. -/
theorem exists_reflTransGen_isFlip_nondegenerate (T U : IdealTriangulation G p cusp ι)
    (hin : ∀ i, T.IsInnerEdge i) (hT : ∀ i, T.cornerCount i i = 0)
    (hU : ∀ i, U.cornerCount i i = 0) :
    ∃ σ : Equiv.Perm ι, ReflTransGen (fun A B : IdealTriangulation G p cusp ι =>
      (∃ i, A.IsFlip B i) ∧ (∀ i, A.cornerCount i i = 0) ∧ ∀ i, B.cornerCount i i = 0)
      T (U.reindex σ) := by
  have hin' : ∀ (A : IdealTriangulation G p cusp ι) i, A.IsInnerEdge i :=
    fun A => T.isInnerEdge_of_forall A hin
  obtain ⟨τ, hτ⟩ := exists_reflTransGen_isFlip T U
  have key : ∀ W, ReflTransGen (fun A B : IdealTriangulation G p cusp ι => ∃ i, A.IsFlip B i) T W →
      ∀ W', IsDescent W W' → IsJoined T W' := by
    intro W hW
    induction hW with
    | refl =>
      intro W' hW'
      exact isJoined_descents hin' _ T T le_rfl le_rfl (Or.inl rfl) T W'
        ⟨ReflTransGen.refl, Finset.sum_eq_zero fun i _ => hT i⟩ hW'
    | @tail A B _ hAB ih =>
      intro W' hW'
      obtain ⟨A', hA'⟩ := exists_isDescent hin' A
      exact (ih A' hA').trans (isJoined_descents hin' _ A B (Nat.le_max_left _ _)
        (Nat.le_max_right (∑ i, A.cornerCount i i) _) (Or.inr hAB) A' W' hA' hW')
  obtain ⟨σ, hσ⟩ := key _ hτ (U.reindex τ) ⟨ReflTransGen.refl, by
    rw [sum_cornerCount_self_reindex]; exact Finset.sum_eq_zero fun i _ => hU i⟩
  exact ⟨τ * σ, by rw [← reindex_reindex]; exact hσ⟩

end IdealTriangulation

end FareySet
