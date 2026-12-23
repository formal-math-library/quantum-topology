import Canon.Lemmas.Cluster.ExchangeType
import Canon.Lemmas.Cluster.FiniteType.FramePolygon
import Mathlib.Logic.Relation

/-!
# A seed is determined by the columns of its frame

Seeds are taken abstractly: a type with exchange matrices, mutations that are involutive,
relabellings, and the periodicity of mutations in two directions of finite type. Mutations at
positive columns of frames terminate, and two of them are completed by a polygon, so all maximal
sequences of them end at one seed up to relabelling. It follows that a seed reached from a seed
with a frame is determined by its columns, so that only finitely many seeds are reached.

## Main declarations

* `Cluster.MutationSystem`: seeds taken abstractly.
* `Cluster.MutationSystem.finite_reachable`: finitely many seeds are reached from a seed with a
  frame.
-/

namespace Cluster

/-- Seeds with exchange matrices, involutive mutations and relabellings, whose mutations in two
directions of finite type are periodic. -/
structure MutationSystem (ι : Type*) [DecidableEq ι] (S : Type*) where
  /-- The exchange matrix of a seed. -/
  matrix : S → Matrix ι ι ℤ
  /-- The mutation of a seed. -/
  mutate : S → ι → S
  /-- The relabelling of a seed by a permutation. -/
  relabel : Equiv.Perm ι → S → S
  /-- The exchange matrix of a mutation. -/
  matrix_mutate : ∀ s k, matrix (mutate s k) = matrixMutation id (matrix s) k
  /-- Mutations are involutive. -/
  mutate_mutate : ∀ s k, mutate (mutate s k) k = s
  /-- The exchange matrix of a relabelling. -/
  matrix_relabel : ∀ σ s, matrix (relabel σ s) = (matrix s).submatrix σ σ
  /-- The identity relabelling. -/
  relabel_one : ∀ s, relabel 1 s = s
  /-- Relabelling twice is relabelling by the product. -/
  relabel_relabel : ∀ σ τ s, relabel σ (relabel τ s) = relabel (τ * σ) s
  /-- Mutations commute with relabellings. -/
  mutate_relabel : ∀ σ s k, mutate (relabel σ s) k = relabel σ (mutate s (σ k))
  /-- Mutations in two directions with no entry between them commute. -/
  commute : ∀ s k l, k ≠ l → matrix s k l = 0 → matrix s l k = 0 →
    mutate (mutate s k) l = mutate (mutate s l) k
  /-- The polygon of two directions of finite type. -/
  polygon : ∀ s k l, k ≠ l → 0 < matrix s k l → matrix s l k < 0 →
    -(matrix s k l * matrix s l k) ≤ 3 →
    relabel (polygonPerm (matrix s) k l)
      ((polygonWord k l (polygonLength (matrix s) k l)).foldl mutate s) =
        mutate (mutate s l) k

namespace MutationSystem

variable {ι S : Type*} [DecidableEq ι] (Y : MutationSystem ι S)

/-- The mutation of a seed together with columns. -/
noncomputable def step (x : S × (ι → ι → ℤ)) (k : ι) : S × (ι → ι → ℤ) :=
  (Y.mutate x.1 k, columnMutation (Y.matrix x.1) k x.2)

/-- The exchange matrix and the columns of a word of steps are the word of frame steps. -/
theorem frameStep_foldl (w : List ι) (x : S × (ι → ι → ℤ)) :
    w.foldl frameStep (Y.matrix x.1, x.2) =
      (Y.matrix (w.foldl Y.step x).1, (w.foldl Y.step x).2) := by
  induction w generalizing x with
  | nil => rfl
  | cons k w ih =>
    rw [List.foldl_cons, List.foldl_cons, ← ih (Y.step x k)]
    simp [frameStep, step, Y.matrix_mutate]

/-- The seed of a word of steps is the seed of the word of mutations. -/
theorem foldl_step_fst (w : List ι) (x : S × (ι → ι → ℤ)) :
    (w.foldl Y.step x).1 = w.foldl Y.mutate x.1 := by
  induction w generalizing x with
  | nil => rfl
  | cons k w ih => exact ih (Y.step x k)

/-- Two seeds that a word sends to one seed are equal. -/
theorem foldl_mutate_injective (w : List ι) {s s' : S}
    (h : w.foldl Y.mutate s = w.foldl Y.mutate s') : s = s' := by
  induction w generalizing s s' with
  | nil => exact h
  | cons k w ih => rw [← Y.mutate_mutate s k, ih h, Y.mutate_mutate]

/-- The relabelling of a seed together with columns. -/
def relabelState (σ : Equiv.Perm ι) (x : S × (ι → ι → ℤ)) : S × (ι → ι → ℤ) :=
  (Y.relabel σ x.1, x.2 ∘ σ)

/-- Steps commute with relabellings. -/
theorem step_relabelState (σ : Equiv.Perm ι) (x : S × (ι → ι → ℤ)) (k : ι) :
    Y.step (Y.relabelState σ x) k = Y.relabelState σ (Y.step x (σ k)) := by
  refine Prod.ext (Y.mutate_relabel σ x.1 k) (funext fun j => ?_)
  by_cases hj : j = k
  · subst hj; simp [step, relabelState, columnMutation]
  · simp [step, relabelState, columnMutation, hj, σ.injective.ne hj, Y.matrix_relabel]

/-- Some sequence of mutations at positive columns leads from `x` to `t`, where no column is
positive. -/
inductive Ends : S × (ι → ι → ℤ) → S × (ι → ι → ℤ) → Prop
  | top (x : S × (ι → ι → ℤ)) : (∀ j, ¬ IsPosVec (x.2 j)) → Ends x x
  | up (x : S × (ι → ι → ℤ)) (k : ι) {t : S × (ι → ι → ℤ)} :
      IsPosVec (x.2 k) → Ends (Y.step x k) t → Ends x t

variable {Y} {x t t' : S × (ι → ι → ℤ)}

/-- Relabellings carry such sequences along. -/
theorem Ends.relabelState (h : Y.Ends x t) (σ : Equiv.Perm ι) :
    Y.Ends (Y.relabelState σ x) (Y.relabelState σ t) := by
  induction h with
  | top x hx => exact .top _ fun j => hx (σ j)
  | up x k hk _ ih =>
    refine .up _ (σ.symm k) (by simpa [MutationSystem.relabelState] using hk) ?_
    rw [step_relabelState, σ.apply_symm_apply]
    exact ih

/-- An upward word may be put before an upward sequence. -/
theorem Ends.of_upWord {w : List ι} (hw : UpWord w (Y.matrix x.1, x.2))
    (h : Y.Ends (w.foldl Y.step x) t) : Y.Ends x t := by
  induction w generalizing x with
  | nil => exact h
  | cons k w ih =>
    refine .up x k hw.1 (ih ?_ h)
    have hw2 := hw.2
    simpa [frameStep, step, Y.matrix_mutate] using hw2

/-- An upward sequence is given by an upward word. -/
theorem Ends.exists_word (h : Y.Ends x t) :
    ∃ w : List ι, UpWord w (Y.matrix x.1, x.2) ∧ w.foldl Y.step x = t := by
  induction h with
  | top x _ => exact ⟨[], trivial, rfl⟩
  | up x k hk _ ih =>
    obtain ⟨w, hw, e⟩ := ih
    refine ⟨k :: w, ⟨hk, ?_⟩, e⟩
    simpa [frameStep, step, Y.matrix_mutate] using hw

/-- At its end a sequence has no positive column. -/
theorem Ends.not_isPosVec (h : Y.Ends x t) (j : ι) : ¬ IsPosVec (t.2 j) := by
  induction h with
  | top x hx => exact hx j
  | up x k _ _ ih => exact ih

section Frame

variable [Fintype ι] {M : PosCartan ι} {r : ι → ℕ}

/-- Steps keep frames. -/
theorem frame_step (h : M.Frame r (Y.matrix x.1) x.2) (hr : r.Injective) (k : ι) :
    M.Frame r (Y.matrix (Y.step x k).1) (Y.step x k).2 := by
  simpa [step, Y.matrix_mutate] using h.mutation hr k

/-- Words of steps keep frames. -/
theorem frame_foldl (hr : r.Injective) (w : List ι) (x : S × (ι → ι → ℤ))
    (h : M.Frame r (Y.matrix x.1) x.2) :
    M.Frame r (Y.matrix (w.foldl Y.step x).1) (w.foldl Y.step x).2 := by
  induction w generalizing x with
  | nil => exact h
  | cons k w ih => exact ih _ (frame_step h hr k)

/-- Stepping twice in one direction gives the state back. -/
theorem step_step (h : M.Frame r (Y.matrix x.1) x.2) (k : ι) : Y.step (Y.step x k) k = x := by
  refine Prod.ext (Y.mutate_mutate x.1 k) (funext fun j => ?_)
  show columnMutation (Y.matrix (Y.mutate x.1 k)) k (columnMutation (Y.matrix x.1) k x.2) j = _
  rw [Y.matrix_mutate]
  by_cases hj : j = k
  · subst hj; simp [columnMutation]
  · have hs : columnSign (-x.2 k) = -columnSign (x.2 k) := by
      unfold columnSign
      by_cases hk : IsPosVec (x.2 k)
      · rw [if_neg (fun h' : IsPosVec (-x.2 k) => hk.not_isNegVec h'), if_pos hk]
      · rw [if_pos (show IsPosVec (-x.2 k) from h.neg_of_not_pos hk), if_neg hk, neg_neg]
    simp only [columnMutation, if_neg hj, if_true, hs, smul_neg]
    simp [matrixMutation]

/-- Every state with a frame has an upward sequence to the top. -/
theorem exists_ends (hr : r.Injective) (x : S × (ι → ι → ℤ))
    (h : M.Frame r (Y.matrix x.1) x.2) : ∃ t, Y.Ends x t := by
  obtain ⟨μ, N, hN, hμ⟩ := M.exists_weight r hr
  induction hn : N - μ x.2 using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases hx : ∀ j, ¬ IsPosVec (x.2 j)
    · exact ⟨x, .top x hx⟩
    push Not at hx
    obtain ⟨k, hk⟩ := hx
    have h' := frame_step h hr k
    obtain ⟨t, ht⟩ := ih _ (by
      have : μ x.2 < μ (Y.step x k).2 := hμ _ x.2 k h hk
      have := hN _ _ h'
      omega) _ h' rfl
    exact ⟨t, .up x k hk ht⟩

/-- Two positive columns are completed by a polygon to upward words whose ends are relabellings
of one another. -/
theorem local_confluence (h : M.Frame r (Y.matrix x.1) x.2) (hr : r.Injective) {k l : ι}
    (hkl : k ≠ l) (hk : IsPosVec (x.2 k)) (hl : IsPosVec (x.2 l)) :
    ∃ (u v : List ι) (σ : Equiv.Perm ι), UpWord (k :: u) (Y.matrix x.1, x.2) ∧
      UpWord (l :: v) (Y.matrix x.1, x.2) ∧
      (l :: v).foldl Y.step x = Y.relabelState σ ((k :: u).foldl Y.step x) := by
  suffices key : ∀ k l : ι, k ≠ l → IsPosVec (x.2 k) → IsPosVec (x.2 l) →
      0 ≤ Y.matrix x.1 k l → ∃ (u v : List ι) (σ : Equiv.Perm ι),
        UpWord (k :: u) (Y.matrix x.1, x.2) ∧ UpWord (l :: v) (Y.matrix x.1, x.2) ∧
        (l :: v).foldl Y.step x = Y.relabelState σ ((k :: u).foldl Y.step x) by
    rcases le_total 0 (Y.matrix x.1 k l) with hb | hb
    · exact key k l hkl hk hl hb
    · have hskew := h.exchange_skew k l
      have hFk := (h.root k).1
      have hFl := (h.root l).1
      obtain ⟨u, v, σ, hu, hv, he⟩ := key l k hkl.symm hl hk (by nlinarith)
      refine ⟨v, u, σ.symm, hv, hu, ?_⟩
      rw [he]
      refine Prod.ext ?_ (funext fun j => ?_)
      · simp [relabelState, Y.relabel_relabel, ← Equiv.Perm.inv_def, Y.relabel_one]
      · simp [relabelState]
  intro k l hkl hk hl hb
  rcases hb.lt_or_eq with hb | hb
  · obtain ⟨hc, hprod⟩ := h.entries_bound hr hkl hk hl hb
    obtain ⟨hu, hv⟩ := h.polygon_upWord hr hkl hk hl hb
    have hseed := Y.polygon x.1 k l hkl hb (by omega) hprod
    obtain ⟨m, hm⟩ : ∃ m, polygonLength (Y.matrix x.1) k l = m + 1 := by
      unfold polygonLength; split_ifs <;> exact ⟨_, rfl⟩
    have hB : ((polygonWord k l (polygonLength (Y.matrix x.1) k l)).foldl frameStep
          (Y.matrix x.1, x.2)).1.submatrix (polygonPerm (Y.matrix x.1) k l)
          (polygonPerm (Y.matrix x.1) k l) =
        ([l, k].foldl frameStep (Y.matrix x.1, x.2)).1 := by
      rw [Y.frameStep_foldl, Y.frameStep_foldl]
      show (Y.matrix _).submatrix _ _ = Y.matrix _
      rw [foldl_step_fst, foldl_step_fst, ← Y.matrix_relabel, hseed]
      rfl
    have hcol := h.polygon_columns hr hkl hk hl hb hB
    rw [Y.frameStep_foldl, Y.frameStep_foldl] at hcol
    rw [hm] at hu
    refine ⟨polygonWord l k m, [k], polygonPerm (Y.matrix x.1) k l, hu, hv,
      Prod.ext ?_ ?_⟩
    · show ([l, k].foldl Y.step x).1 = Y.relabel _ _
      rw [foldl_step_fst, foldl_step_fst, ← show polygonWord k l (m + 1) = k :: polygonWord l k m
        from rfl, ← hm, hseed]
      rfl
    · rw [hm] at hcol
      exact hcol.symm
  · obtain ⟨hu, hv, he⟩ := h.polygon_commute hkl hk hl hb.symm
    rw [Y.frameStep_foldl, Y.frameStep_foldl, Prod.mk.injEq] at he
    refine ⟨[l], [k], 1, hu, hv, Prod.ext ?_ ?_⟩
    · show _ = Y.relabel 1 _
      rw [Y.relabel_one, foldl_step_fst, foldl_step_fst]
      have hc : Y.matrix x.1 l k = 0 := by
        have := h.exchange_skew k l
        rw [← hb, mul_zero, eq_comm, neg_eq_zero, mul_eq_zero] at this
        exact this.resolve_left (h.root l).1.ne'
      exact (Y.commute x.1 k l hkl hb.symm hc).symm
    · exact he.2.symm

/-- The top of a state with a frame is unique up to relabelling. -/
theorem ends_unique (hr : r.Injective) (x : S × (ι → ι → ℤ))
    (h : M.Frame r (Y.matrix x.1) x.2) {t t' : S × (ι → ι → ℤ)} (ht : Y.Ends x t)
    (ht' : Y.Ends x t') : ∃ σ, t' = Y.relabelState σ t := by
  obtain ⟨μ, N, hN, hμ⟩ := M.exists_weight r hr
  induction hn : N - μ x.2 using Nat.strong_induction_on generalizing x t t' with
  | _ n ih =>
    have hrefl : ∀ z : S × (ι → ι → ℤ), z = Y.relabelState 1 z := fun z =>
      Prod.ext (Y.relabel_one z.1).symm rfl
    have hlt : ∀ k, IsPosVec (x.2 k) → N - μ (Y.step x k).2 < n := fun k hk => by
      have : μ x.2 < μ (Y.step x k).2 := hμ _ x.2 k h hk
      have := hN _ _ (frame_step h hr k)
      omega
    cases ht with
    | top _ hx =>
      cases ht' with
      | top _ _ => exact ⟨1, hrefl x⟩
      | up _ l hl _ => exact absurd hl (hx l)
    | up _ k hk ht₁ =>
      cases ht' with
      | top _ hx => exact absurd hk (hx k)
      | up _ l hl ht₂ =>
        rcases eq_or_ne k l with rfl | hkl
        · exact ih _ (hlt k hk) _ (frame_step h hr k) ht₁ ht₂ rfl
        obtain ⟨u, v, τ, hu, hv, he⟩ := local_confluence h hr hkl hk hl
        obtain ⟨s, hs⟩ := exists_ends hr _ (frame_foldl hr (k :: u) x h)
        have hs₁ : Y.Ends (Y.step x k) s := Ends.of_upWord
          (by simpa [frameStep, step, Y.matrix_mutate] using hu.2) hs
        have hs₂ : Y.Ends (Y.step x l) (Y.relabelState τ s) := by
          refine Ends.of_upWord (by simpa [frameStep, step, Y.matrix_mutate] using hv.2) ?_
          rw [← List.foldl_cons, he]
          exact hs.relabelState τ
        obtain ⟨σ₁, e₁⟩ := ih _ (hlt k hk) _ (frame_step h hr k) ht₁ hs₁ rfl
        obtain ⟨σ₂, e₂⟩ := ih _ (hlt l hl) _ (frame_step h hr l) hs₂ ht₂ rfl
        refine ⟨σ₁ * (τ * σ₂), ?_⟩
        rw [e₂, e₁]
        refine Prod.ext ?_ rfl
        simp [relabelState, Y.relabel_relabel, mul_assoc]

/-- Only finitely many seeds are reached by mutations from a seed with a frame. -/
theorem finite_reachable (hr : r.Injective) (s₀ : S) (C₀ : ι → ι → ℤ)
    (h₀ : M.Frame r (Y.matrix s₀) C₀) :
    {s | Relation.ReflTransGen (fun a b => ∃ k, b = Y.mutate a k) s₀ s}.Finite := by
  obtain ⟨T, hT⟩ := exists_ends hr (s₀, C₀) h₀
  have key : ∀ s, Relation.ReflTransGen (fun a b => ∃ k, b = Y.mutate a k) s₀ s →
      ∃ C, M.Frame r (Y.matrix s) C ∧ ∃ σ, Y.Ends (s, C) (Y.relabelState σ T) := by
    intro s hs
    induction hs with
    | refl => exact ⟨C₀, h₀, 1, by
        have : Y.relabelState 1 T = T := Prod.ext (Y.relabel_one T.1) rfl
        rwa [this]⟩
    | @tail a b _ hstep ih =>
      obtain ⟨k, rfl⟩ := hstep
      obtain ⟨C, hC, σ, hσ⟩ := ih
      have hstep := frame_step (Y := Y) (x := (a, C)) (M := M) (r := r) hC hr k
      refine ⟨(Y.step (a, C) k).2, hstep, ?_⟩
      by_cases hk : IsPosVec (C k)
      · obtain ⟨t, ht⟩ := exists_ends hr _ hstep
        obtain ⟨τ, e⟩ := ends_unique hr (a, C) hC hσ (.up (a, C) k hk ht)
        refine ⟨σ * τ, ?_⟩
        have e' : t = Y.relabelState (σ * τ) T := by
          rw [e]
          exact Prod.ext (Y.relabel_relabel τ σ T.1) rfl
        rw [← e']
        exact ht
      · refine ⟨σ, .up (Y.step (a, C) k) k ?_ ?_⟩
        · show IsPosVec (columnMutation (Y.matrix a) k C k)
          rw [columnMutation_self]
          exact hC.neg_of_not_pos hk
        · rw [step_step (Y := Y) (x := (a, C)) (M := M) (r := r) hC k]
          exact hσ
  choose C hC σ hσ using key
  have : Finite {p : Matrix ι ι ℤ × (ι → ι → ℤ) | M.Frame r p.1 p.2} :=
    (M.finite_setOf_frame r).to_subtype
  rw [← Set.finite_coe_iff]
  refine Finite.of_injective (fun s : {s | Relation.ReflTransGen _ s₀ s} =>
    (⟨(Y.matrix s.1, C s.1 s.2), hC s.1 s.2⟩ :
      {p : Matrix ι ι ℤ × (ι → ι → ℤ) | M.Frame r p.1 p.2})) ?_
  rintro ⟨s, hs⟩ ⟨s', hs'⟩ e
  simp only [Subtype.mk.injEq, Prod.mk.injEq] at e
  obtain ⟨w, hw, ew⟩ := (hσ s hs).exists_word
  have hw' : UpWord w (Y.matrix s', C s' hs') := by rw [← e.1, ← e.2]; exact hw
  have h2 : (w.foldl Y.step (s', C s' hs')).2 = (Y.relabelState (σ s hs) T).2 := by
    rw [← ew]
    have f := congrArg (w.foldl frameStep) (Prod.ext e.1 e.2 :
      (Y.matrix s, C s hs) = (Y.matrix s', C s' hs'))
    rw [Y.frameStep_foldl w (s, C s hs), Y.frameStep_foldl w (s', C s' hs')] at f
    exact (congrArg Prod.snd f).symm
  have htop : Y.Ends (s', C s' hs') (w.foldl Y.step (s', C s' hs')) := by
    refine Ends.of_upWord hw' (.top _ fun j => ?_)
    rw [h2]
    exact (hσ s hs).not_isPosVec j
  obtain ⟨τ, et⟩ := ends_unique hr _ (hC s' hs') (hσ s' hs') htop
  have hTframe : Function.Injective T.2 := by
    obtain ⟨wT, -, eT⟩ := hT.exists_word
    intro a b hab
    by_contra hne
    have hf := frame_foldl hr wT (s₀, C₀) h₀
    rw [eT] at hf
    exact (hf.ne_and_ne_neg hne 0).1 (by simp [hab])
  have hperm : σ s' hs' * τ = σ s hs := by
    have e2 := h2
    rw [et] at e2
    exact Equiv.ext fun j => hTframe (congrFun e2 j)
  have h1 : (w.foldl Y.step (s', C s' hs')).1 = (w.foldl Y.step (s, C s hs)).1 := by
    rw [et, ew]
    show Y.relabel τ (Y.relabel (σ s' hs') T.1) = Y.relabel (σ s hs) T.1
    rw [Y.relabel_relabel, hperm]
  rw [foldl_step_fst, foldl_step_fst] at h1
  exact Subtype.ext (Y.foldl_mutate_injective w h1).symm

end Frame

end MutationSystem

end Cluster
