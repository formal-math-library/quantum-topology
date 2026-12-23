/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Away.Cone

/-!
# Orientations of complexes with boundary

An orientation of a complex with boundary is a relative cycle: its values cancel at the ridges
not inside the boundary vertices `P`. It extends in one way to a cycle of the completion by the
cone on the boundary, so the moves that keep the boundary carry it along.

* `DefectTQFT.Away.IsRelativeCycle`, `DefectTQFT.Away.coneCycle`.
* `DefectTQFT.Away.SignedBoundedMove`: a move keeping the boundary, with relative cycles.
* `DefectTQFT.Away.reflTransGen_signedBoundedMove`: relative exchanges carrying orientations give
  moves carrying orientations.
* `DefectTQFT.Away.exists_signedBoundedMove`: moves carry an orientation along relative exchanges.
-/

open Finset Function Equiv

namespace DefectTQFT.Away

variable {V : Type*} [DecidableEq V] {P : Set V} {d : ℕ} {K L : Set (Finset V)}
  {ω : (Fin (d + 1) → V) → ℤ}

/-- An alternating function on the orderings of the top simplices of `K` whose values cancel at
each ridge that is not inside `P`. -/
structure IsRelativeCycle (P : Set V) (d : ℕ) (K : Set (Finset V))
    (ω : (Fin (d + 1) → V) → ℤ) : Prop where
  /-- Only orderings of simplices of `K` carry a value. -/
  mem_of_ne_zero : ∀ g, ω g ≠ 0 → Injective g ∧ univ.image g ∈ K
  /-- Finitely many orderings carry a value. -/
  finite : (Function.support ω).Finite
  /-- Reordering multiplies by the sign. -/
  alternating : ∀ g (σ : Perm (Fin (d + 1))), ω (g ∘ σ) = (Perm.sign σ : ℤ) * ω g
  /-- The boundary lies inside `P`. -/
  boundary : ∀ h : Fin d → V, ¬Set.range h ⊆ P → ∑ᶠ x, ω (Fin.cons x h) = 0

/-- The extension to orderings with the apex: off it the values of `ω`, at it minus the sum
over the vertices that can stand in its place. -/
noncomputable def coneCycle (ω : (Fin (d + 1) → V) → ℤ) (g : Fin (d + 1) → Option V) : ℤ :=
  if h : ∀ j, (g j).isSome then ω fun j => (g j).get (h j)
  else -∑ᶠ x, ω fun j => (g j).getD x

/-- The values of a function on the completion at the orderings off the apex. -/
def baseCycle (Ω : (Fin (d + 1) → Option V) → ℤ) (g : Fin (d + 1) → V) : ℤ :=
  Ω (some ∘ g)

omit [DecidableEq V] in
/-- Off the apex the extension has the given values. -/
theorem coneCycle_some (g : Fin (d + 1) → V) : coneCycle ω (some ∘ g) = ω g := by
  rw [coneCycle, dif_pos (show ∀ j, ((some ∘ g) j).isSome from fun _ => rfl)]
  rfl

omit [DecidableEq V] in
/-- The extension restricts to the given function. -/
theorem baseCycle_coneCycle : baseCycle (coneCycle ω) = ω :=
  funext coneCycle_some

namespace IsRelativeCycle

/-- The value at two places of the apex is zero. -/
theorem getD_eq_zero (h : IsRelativeCycle P d K ω) {g : Fin (d + 1) → Option V}
    {i i' : Fin (d + 1)} (hi : g i = none) (hi' : g i' = none) (hne : i ≠ i') (x : V) :
    (ω fun j => (g j).getD x) = 0 :=
  by_contra fun e => hne ((h.mem_of_ne_zero _ e).1 (by simp [hi, hi']))

/-- The extension alternates. -/
theorem coneCycle_alternating (h : IsRelativeCycle P d K ω) (g : Fin (d + 1) → Option V)
    (σ : Perm (Fin (d + 1))) :
    coneCycle ω (g ∘ σ) = (Perm.sign σ : ℤ) * coneCycle ω g := by
  by_cases hg : ∀ j, (g j).isSome
  · rw [coneCycle, dif_pos (show ∀ j, ((g ∘ σ) j).isSome from fun j => hg (σ j)), coneCycle,
      dif_pos hg]
    exact h.alternating (fun j => (g j).get (hg j)) σ
  · rw [coneCycle, dif_neg (fun hs => hg fun j => by simpa using hs (σ.symm j)), coneCycle,
      dif_neg hg, mul_neg, mul_finsum, neg_inj]
    exact finsum_congr fun x => h.alternating (fun j => (g j).getD x) σ

/-- The sum over the vertices in place of the apex and one further vertex in front vanishes. -/
theorem finsum_finsum_getD (h : IsRelativeCycle P d K ω) {f : Fin d → Option V} {i : Fin d}
    (hi : f i = none) :
    ∑ᶠ x, ∑ᶠ y, ω (Fin.cons x fun j => (f j).getD y) = 0 := by
  classical
  set U := h.finite.toFinset.biUnion fun g => univ.image g
  have hU : ∀ g, ω g ≠ 0 → ∀ j, g j ∈ U := fun g hg j =>
    mem_biUnion.2 ⟨g, h.finite.mem_toFinset.2 hg, mem_image_of_mem g (mem_univ j)⟩
  have hy : ∀ x, ∑ᶠ y, ω (Fin.cons x fun j => (f j).getD y) =
      ∑ y ∈ U, ω (Fin.cons x fun j => (f j).getD y) := fun x =>
    finsum_eq_sum_of_support_subset _ fun y hy => by
      have := hU _ hy i.succ
      simpa [hi] using this
  simp only [hy]
  rw [finsum_eq_sum_of_support_subset (s := U)]
  swap
  · intro x hx
    obtain ⟨y, -, hne⟩ := exists_ne_zero_of_sum_ne_zero hx
    simpa using hU _ hne 0
  have hflip : ∀ x y, ω (Fin.cons x fun j => (f j).getD y) =
      -ω (Fin.cons y fun j => (f j).getD x) := by
    intro x y
    by_cases hne : ∃ i', f i' = none ∧ i' ≠ i
    · obtain ⟨i', hi', hne⟩ := hne
      have hz : ∀ a b, ω (Fin.cons a fun j => (f j).getD b) = 0 := fun a b =>
        by_contra fun e => hne (Fin.succ_injective _
          ((h.mem_of_ne_zero _ e).1 (by simp [hi, hi'])))
      rw [hz, hz, neg_zero]
    · simp only [not_exists, not_and, not_not] at hne
      have e : (Fin.cons y fun j => (f j).getD x) ∘ swap (0 : Fin (d + 1)) i.succ =
          Fin.cons x fun j => (f j).getD y := by
        funext j
        induction j using Fin.cases with
        | zero => simp [hi]
        | succ j =>
          rcases eq_or_ne j i with rfl | hj
          · simp [hi]
          · rw [comp_apply, swap_apply_of_ne_of_ne (Fin.succ_ne_zero j)
              fun e => hj (Fin.succ_injective _ e), Fin.cons_succ, Fin.cons_succ]
            cases hf : f j with
            | none => exact absurd (hne j hf) hj
            | some v => rfl
      rw [← e, h.alternating, Perm.sign_swap (Fin.succ_ne_zero i).symm]
      simp
  have hS : ∑ x ∈ U, ∑ y ∈ U, ω (Fin.cons x fun j => (f j).getD y) =
      -∑ x ∈ U, ∑ y ∈ U, ω (Fin.cons x fun j => (f j).getD y) := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun x _ => by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun y _ => hflip y x
  omega

/-- The extension has vanishing boundary. -/
theorem coneCycle_boundary (h : IsRelativeCycle P d K ω) (f : Fin d → Option V) :
    ∑ᶠ x, coneCycle ω (Fin.cons x f) = 0 := by
  classical
  set U := h.finite.toFinset.biUnion fun g => univ.image g
  have hU : ∀ g, ω g ≠ 0 → ∀ j, g j ∈ U := fun g hg j =>
    mem_biUnion.2 ⟨g, h.finite.mem_toFinset.2 hg, mem_image_of_mem g (mem_univ j)⟩
  have hsupp : Function.support (fun x => coneCycle ω (Fin.cons x f)) ⊆
      ↑(insertNone U) := by
    intro x hx
    cases x with
    | none => simp
    | some v =>
      rw [mem_coe, some_mem_insertNone]
      rw [Function.mem_support, coneCycle] at hx
      split_ifs at hx with hs
      · simpa using hU _ hx 0
      · obtain ⟨y, hy⟩ := not_forall.1 fun e =>
          hx (by rw [finsum_eq_zero_of_forall_eq_zero e, neg_zero])
        simpa using hU _ hy 0
  rw [finsum_eq_sum_of_support_subset _ hsupp, sum_insertNone]
  by_cases hf : ∀ j, (f j).isSome
  · rw [coneCycle, dif_neg fun hs => by simpa using hs 0, neg_add_eq_zero,
      finsum_eq_sum_of_support_subset (s := U)]
    · refine sum_congr rfl fun x _ => ?_
      rw [coneCycle, dif_pos (Fin.cases rfl hf)]
      congr 1
      funext j
      induction j using Fin.cases with
      | zero => rfl
      | succ j =>
        simp only [Fin.cons_succ]
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hf j)
        simp [hv]
    · intro x hx
      simpa using hU _ hx 0
  · simp only [not_forall, Option.not_isSome_iff_eq_none] at hf
    obtain ⟨i, hi⟩ := hf
    have h0 : coneCycle ω (Fin.cons none f) = 0 := by
      rw [coneCycle, dif_neg fun hs => by simpa using hs 0, neg_eq_zero]
      exact finsum_eq_zero_of_forall_eq_zero fun x => h.getD_eq_zero (i := 0) (i' := i.succ)
        (by simp) (by simpa using hi) (Fin.succ_ne_zero i).symm x
    have hterm : ∀ v, coneCycle ω (Fin.cons (some v) f) =
        -∑ᶠ y, ω (Fin.cons v fun j => (f j).getD y) := fun v => by
      rw [coneCycle, dif_neg fun hs => by simpa [hi] using hs i.succ]
      congr 1
      refine finsum_congr fun y => congrArg ω (funext (Fin.cases ?_ fun j => ?_)) <;> simp
    rw [h0, zero_add]
    simp only [hterm]
    rw [sum_neg_distrib, neg_eq_zero, ← finsum_eq_sum_of_support_subset]
    · exact h.finsum_finsum_getD hi
    · intro x hx
      obtain ⟨y, hy⟩ := not_forall.1 fun e => hx (finsum_eq_zero_of_forall_eq_zero e)
      simpa using hU _ hy 0

/-- The extension is a cycle of the completion. -/
theorem isTopCycle_coneCycle (h : IsRelativeCycle P d K ω) (hK : Pachner.IsFiniteComplex K) :
    IsTopCycle d (coned P K) (coneCycle ω) := by
  have hmem : ∀ g, coneCycle ω g ≠ 0 → Injective g ∧ univ.image g ∈ coned P K := by
    intro g hg
    by_cases hs : ∀ j, (g j).isSome
    · rw [coneCycle, dif_pos hs] at hg
      obtain ⟨hinj, hm⟩ := h.mem_of_ne_zero _ hg
      refine ⟨fun a b e => hinj (by simp only [e]), ?_, fun hn => ?_⟩
      · convert hm using 1
        ext x
        simp only [mem_eraseNone, mem_image, mem_univ, true_and]
        exact exists_congr fun j =>
          ⟨fun e => by simp [e], fun e => (Option.some_get (hs j)).symm.trans (congrArg some e)⟩
      · obtain ⟨j, -, hj⟩ := mem_image.1 hn
        simpa [hj] using hs j
    rw [coneCycle, dif_neg hs, neg_ne_zero] at hg
    simp only [not_forall, Option.not_isSome_iff_eq_none] at hs
    obtain ⟨i, hi⟩ := hs
    obtain ⟨x, hx⟩ := not_forall.1 fun e => hg (finsum_eq_zero_of_forall_eq_zero e)
    obtain ⟨hinj, hm⟩ := h.mem_of_ne_zero _ hx
    have hinj' : Injective g := fun a b e => hinj (by simp only [e])
    refine ⟨hinj', hK.mem_of_subset hm fun y hy => ?_, fun _ y hy => ?_⟩
    · obtain ⟨j, -, hj⟩ := mem_image.1 (mem_eraseNone.1 hy)
      exact mem_image.2 ⟨j, mem_univ j, by simp [hj]⟩
    -- the ridge opposite the apex does not cancel, so it is inside `P`
    by_contra hyP
    obtain ⟨j, -, hj⟩ := mem_image.1 (mem_eraseNone.1 hy)
    refine hg ?_
    set τ := swap (0 : Fin (d + 1)) i
    have hτ : ∀ z, (fun k => (g k).getD z) ∘ τ =
        Fin.cons z (Fin.tail fun k => ((g ∘ τ) k).getD x) := by
      intro z
      funext k
      induction k using Fin.cases with
      | zero => simp [τ, hi]
      | succ k =>
        have hne : τ k.succ ≠ i := fun e => Fin.succ_ne_zero k
          (τ.injective (e.trans (swap_apply_left 0 i).symm))
        cases hk : g (τ k.succ) with
        | none => exact absurd (hinj' (hk.trans hi.symm)) hne
        | some v => simp [Fin.tail, hk]
    have hrange : ¬Set.range (Fin.tail fun k => ((g ∘ τ) k).getD x) ⊆ P := by
      have hji : τ j ≠ 0 := fun e => by
        have : j = i := τ.injective (e.trans (swap_apply_right 0 i).symm)
        simp [this, hi] at hj
      obtain ⟨k, hk⟩ := Fin.exists_succ_eq.2 hji
      refine fun hsub => hyP (hsub ⟨k, ?_⟩)
      simp [Fin.tail, hk, τ, swap_apply_self, hj]
    have hsum := h.boundary _ hrange
    simp only [← hτ, h.alternating] at hsum
    rw [← mul_finsum, mul_eq_zero] at hsum
    exact hsum.resolve_left (by simp)
  refine ⟨hmem, ?_, h.coneCycle_alternating, h.coneCycle_boundary⟩
  classical
  set U := h.finite.toFinset.biUnion fun g => univ.image g
  refine (Fintype.piFinset fun _ : Fin (d + 1) => insertNone U).finite_toSet.subset fun g hg => ?_
  rw [mem_coe, Fintype.mem_piFinset]
  intro j
  cases hj : g j with
  | none => simp
  | some v =>
    rw [some_mem_insertNone]
    rw [Function.mem_support, coneCycle] at hg
    split_ifs at hg with hs
    · exact mem_biUnion.2 ⟨_, h.finite.mem_toFinset.2 hg,
        mem_image.2 ⟨j, mem_univ j, by simp [hj]⟩⟩
    · obtain ⟨x, hx⟩ := not_forall.1 fun e =>
        hg (by rw [finsum_eq_zero_of_forall_eq_zero e, neg_zero])
      exact mem_biUnion.2 ⟨_, h.finite.mem_toFinset.2 hx,
        mem_image.2 ⟨j, mem_univ j, by simp [hj]⟩⟩

end IsRelativeCycle

omit [DecidableEq V] in
/-- At the apex in front the extension is minus the boundary. -/
theorem coneCycle_cons_none (f : Fin d → V) :
    coneCycle ω (Fin.cons none (some ∘ f)) = -∑ᶠ x, ω (Fin.cons x f) := by
  rw [coneCycle, dif_neg fun hs => by simpa using hs 0]
  congr 1
  exact finsum_congr fun x => congrArg ω (funext (Fin.cases (by simp) fun j => by simp))

/-- Agreement off two faces passes to the extensions when the boundaries are the same. -/
theorem IsRelativeCycle.coneCycle_agree {ω' : (Fin (d + 1) → V) → ℤ}
    (h : IsRelativeCycle P d K ω) (h' : IsRelativeCycle P d L ω') {A Q : Finset V}
    (hag : Agree A Q ω ω')
    (hbd : ∀ f : Fin d → V, ∑ᶠ x, ω' (Fin.cons x f) = ∑ᶠ x, ω (Fin.cons x f)) :
    Agree (A.image some) (Q.image some) (coneCycle ω) (coneCycle ω') := by
  intro g hAg hQg
  by_cases hs : ∀ j, (g j).isSome
  · rw [coneCycle, coneCycle, dif_pos hs, dif_pos hs]
    have key : ∀ C : Finset V, C ⊆ univ.image (fun j => (g j).get (hs j)) →
        C.image some ⊆ univ.image g := fun C hC => by
      have := image_subset_image (f := (some : V → Option V)) hC
      rwa [image_image, show some ∘ (fun j => (g j).get (hs j)) = g from
        funext fun j => Option.some_get (hs j)] at this
    exact hag _ (fun hC => hAg (key A hC)) fun hC => hQg (key Q hC)
  · simp only [not_forall, Option.not_isSome_iff_eq_none] at hs
    obtain ⟨i, hi⟩ := hs
    set τ := swap (0 : Fin (d + 1)) i
    have e : g = Fin.cons none (Fin.tail (g ∘ τ)) ∘ τ := by
      conv_lhs => rw [show g = (g ∘ τ) ∘ τ by funext j; simp [τ]]
      conv_lhs => rw [← Fin.cons_self_tail (g ∘ τ)]
      simp [τ, hi]
    rw [e, h.coneCycle_alternating, h'.coneCycle_alternating]
    congr 1
    generalize Fin.tail (g ∘ τ) = f
    by_cases hf : ∀ j, (f j).isSome
    · rw [show f = some ∘ fun j => (f j).get (hf j) from
        funext fun j => (Option.some_get (hf j)).symm, coneCycle_cons_none, coneCycle_cons_none,
        hbd]
    · simp only [not_forall, Option.not_isSome_iff_eq_none] at hf
      obtain ⟨k, hk⟩ := hf
      have hz : ∀ {M : Set (Finset V)} {θ : (Fin (d + 1) → V) → ℤ}, IsRelativeCycle P d M θ →
          coneCycle θ (Fin.cons none f) = 0 := fun hθ => by
        rw [coneCycle, dif_neg fun hs => by simpa using hs 0, neg_eq_zero]
        exact finsum_eq_zero_of_forall_eq_zero fun x => hθ.getD_eq_zero (i := 0) (i' := k.succ)
          (by simp) (by simpa using hk) (Fin.succ_ne_zero k).symm x
      rw [hz h, hz h']

omit [DecidableEq V] in
/-- Renaming commutes with the extension. -/
theorem coneCycle_push (π : Perm V) (ω : (Fin (d + 1) → V) → ℤ) :
    coneCycle (pushCycle π ω) = pushCycle (Equiv.optionCongr π) (coneCycle ω) := by
  funext g
  have hsome : ∀ j, ((Equiv.optionCongr π).symm (g j)).isSome ↔ (g j).isSome := fun j => by
    cases g j <;> simp [← Equiv.optionCongr_symm]
  rw [pushCycle, coneCycle, coneCycle]
  by_cases hs : ∀ j, (g j).isSome
  · rw [dif_pos hs, dif_pos (show ∀ j, (((Equiv.optionCongr π).symm ∘ g) j).isSome from
      fun j => (hsome j).2 (hs j))]
    refine congrArg ω (funext fun j => Option.some_injective V ?_)
    simp [← Equiv.optionCongr_symm]
  · rw [dif_neg hs, dif_neg fun h => hs fun j => (hsome j).1 (h j)]
    congr 1
    refine Eq.trans ?_ (finsum_comp_equiv π.symm (f := fun x => ω fun j =>
      (((Equiv.optionCongr π).symm ∘ g) j).getD x))
    refine finsum_congr fun x => congrArg ω (funext fun j => ?_)
    rw [comp_apply, comp_apply]
    cases g j <;> simp [← Equiv.optionCongr_symm]

/-- The boundary of a relative cycle is read off a cycle of the completion at the apex. -/
theorem finsum_baseCycle_cons {X : Set (Finset (Option V))}
    {Ω : (Fin (d + 1) → Option V) → ℤ} (h : IsTopCycle d X Ω) (f : Fin d → V) :
    ∑ᶠ x, baseCycle Ω (Fin.cons x f) = -Ω (Fin.cons none (some ∘ f)) := by
  classical
  set U : Finset V := h.finite.toFinset.biUnion fun g => eraseNone (univ.image g)
  have hcons : ∀ x, (some ∘ Fin.cons x f : Fin (d + 1) → Option V) =
      Fin.cons (some x) (some ∘ f) := fun x => funext (Fin.cases rfl fun _ => rfl)
  have hU : ∀ x, Ω (Fin.cons (some x) (some ∘ f)) ≠ 0 → x ∈ U := fun x hx =>
    mem_biUnion.2 ⟨_, h.finite.mem_toFinset.2 hx,
      mem_eraseNone.2 (mem_image.2 ⟨0, mem_univ 0, rfl⟩)⟩
  have := h.boundary (some ∘ f)
  rw [finsum_eq_sum_of_support_subset (s := insertNone U) _ fun x hx => by
    cases x with
    | none => simp
    | some v => exact mem_coe.2 (some_mem_insertNone.2 (hU v hx)),
    sum_insertNone] at this
  simp only [baseCycle, hcons]
  rw [finsum_eq_sum_of_support_subset (s := U) _ fun x hx => mem_coe.2 (hU x hx)]
  omega

/-- A cycle of the completion gives a relative cycle of the complex. -/
theorem IsTopCycle.isRelativeCycle_baseCycle {X : Set (Finset (Option V))}
    {Ω : (Fin (d + 1) → Option V) → ℤ} (h : IsTopCycle d X Ω)
    (hX : ∀ s ∈ X, none ∈ s → (eraseNone s : Set V) ⊆ P) :
    IsRelativeCycle P d (base X) (baseCycle Ω) where
  mem_of_ne_zero g hg := by
    obtain ⟨hinj, hm⟩ := h.mem_of_ne_zero _ hg
    exact ⟨hinj.of_comp, show (univ.image g).image some ∈ X by rwa [image_image]⟩
  finite := h.finite.preimage fun g _ g' _ e =>
    funext fun i => Option.some_injective V (congrFun e i)
  alternating g σ := h.alternating (some ∘ g) σ
  boundary f hf := by
    rw [finsum_baseCycle_cons h, neg_eq_zero]
    by_contra e
    refine hf ?_
    rintro _ ⟨k, rfl⟩
    refine hX _ (h.mem_of_ne_zero _ e).2 (mem_image.2 ⟨0, mem_univ 0, rfl⟩) ?_
    exact mem_eraseNone.2 (mem_image.2 ⟨k.succ, mem_univ _, rfl⟩)

/-- A bistellar move keeping the boundary, together with relative cycles that agree off it. -/
def SignedBoundedMove (B : Set (Finset V)) (P : Set V) (d : ℕ)
    (s t : Set (Finset V) × ((Fin (d + 1) → V) → ℤ)) : Prop :=
  Pachner.IsFiniteComplex s.1 ∧ B ⊆ s.1 ∧ B ⊆ t.1 ∧ IsRelativeCycle P d s.1 s.2 ∧
    IsRelativeCycle P d t.1 t.2 ∧ ∃ A Q, Pachner.IsExchange s.1 A Q ∧
      Pachner.IsAdmissible (some (d + 1)) s.1 A Q ∧ A ∉ B ∧ Q ∉ B ∧
      t.1 = Pachner.exchange s.1 A Q ∧ Agree A Q s.2 t.2

/-- A signed move away from the apex is a move keeping the boundary, with relative cycles. -/
theorem SignedMove.signedBoundedMove_base
    {X Y : Set (Finset (Option V)) × ((Fin (d + 1) → Option V) → ℤ)}
    (h : SignedMove none d X Y) {B : Set (Finset V)}
    (hB : ∀ t : Finset V, t ∈ B ↔ insert none (t.image some) ∈ X.1)
    (hP : ∀ t ∈ B, (t : Set V) ⊆ P) :
    SignedBoundedMove B P d (base X.1, baseCycle X.2) (base Y.1, baseCycle Y.2) := by
  obtain ⟨hX, hs, ht, A, Q, hAQ, hadm, hoA, hoQ, he, hag⟩ := h
  have hmove : Move none (d + 1) X.1 Y.1 := ⟨hX, A, Q, hAQ, hadm, hoA, hoQ, he⟩
  have hface : ∀ {Z : Set (Finset (Option V))}, (∀ t : Finset V, t ∈ B ↔
      insert none (t.image some) ∈ Z) → ∀ s ∈ Z, none ∈ s → (eraseNone s : Set V) ⊆ P :=
    fun hBZ s hs hn => hP _ ((hBZ _).2 (by rwa [image_some_eraseNone, insert_erase hn]))
  have hBY : ∀ t : Finset V, t ∈ B ↔ insert none (t.image some) ∈ Y.1 := fun t => by
    rw [hB, hmove.mem_iff_of_apex_mem (mem_insert_self _ _)]
  obtain ⟨hfin, hBX, hBY', -⟩ := hmove.boundedMove_base hB
  obtain ⟨A₀, Q₀, eA, eQ, hex, hadm₀, hA₀, hQ₀, he₀⟩ :=
    exists_base_exchange hX hAQ hadm hoA hoQ hB
  refine ⟨hfin, hBX, hBY', hs.isRelativeCycle_baseCycle (hface hB),
    ht.isRelativeCycle_baseCycle (hface hBY), A₀, Q₀, hex, hadm₀, hA₀, hQ₀, he ▸ he₀,
    fun g h₁ h₂ => hag _ ?_ ?_⟩ <;>
  · first | rw [← eA] | rw [← eQ]
    rw [← image_image (g := some) (f := g),
      image_subset_image_iff (Option.some_injective V)]
    assumption

/-- Chains of signed moves away from the apex give moves keeping the boundary, with relative
cycles. -/
theorem SignedMoves.signedBoundedMove_base
    {X Y : Set (Finset (Option V)) × ((Fin (d + 1) → Option V) → ℤ)}
    (h : SignedMoves none d X Y) {B : Set (Finset V)}
    (hB : ∀ t : Finset V, t ∈ B ↔ insert none (t.image some) ∈ X.1)
    (hP : ∀ t ∈ B, (t : Set V) ⊆ P) :
    Relation.ReflTransGen (SignedBoundedMove B P d) (base X.1, baseCycle X.2)
      (base Y.1, baseCycle Y.2) := by
  induction h with
  | refl => exact .refl
  | tail hXY hstep ih =>
    refine ih.tail (hstep.signedBoundedMove_base (fun t => ?_) hP)
    rw [hB, Moves.mem_iff_of_apex_mem (SignedMoves.moves hXY) (mem_insert_self _ _)]

/-- Signed moves away from the apex keep the values at the orderings through the apex. -/
theorem SignedMoves.eq_of_apex_mem
    {X Y : Set (Finset (Option V)) × ((Fin (d + 1) → Option V) → ℤ)}
    (h : SignedMoves none d X Y) {g : Fin (d + 1) → Option V} (hg : none ∈ univ.image g) :
    Y.2 g = X.2 g := by
  induction h with
  | refl => rfl
  | @tail Z W _ hstep ih =>
    obtain ⟨hZ, hs, ht, A, Q, hAQ, hadm, hoA, hoQ, he, hag⟩ := hstep
    have hmem : univ.image g ∈ W.1 ↔ univ.image g ∈ Z.1 :=
      he ▸ Move.mem_iff_of_apex_mem ⟨hZ, A, Q, hAQ, hadm, hoA, hoQ, rfl⟩ hg
    rw [← ih]
    by_cases hA : A ⊆ univ.image g
    · have hW : univ.image g ∉ W.1 := fun hm => (he ▸ hm : _ ∈ Pachner.exchange Z.1 A Q).1 hA
      rw [show W.2 g = 0 from by_contra fun e => hW (ht.mem_of_ne_zero g e).2,
        show Z.2 g = 0 from by_contra fun e => hW (hmem.2 (hs.mem_of_ne_zero g e).2)]
    by_cases hQ : Q ⊆ univ.image g
    · have hW : univ.image g ∉ Z.1 := fun hm => hAQ.not_subset hZ hm hQ
      rw [show W.2 g = 0 from by_contra fun e => hW (hmem.1 (ht.mem_of_ne_zero g e).2),
        show Z.2 g = 0 from by_contra fun e => hW (hs.mem_of_ne_zero g e).2]
    exact hag g hA hQ

variable [Infinite V]

/-- Relative Pachner theorem with orientations, combinatorial half: relative exchanges and
renamings carrying orientations can be replaced by bistellar moves keeping the boundary and
carrying orientations. -/
theorem reflTransGen_signedBoundedMove (hK : Pachner.IsFiniteComplex K) (hd : 1 ≤ d)
    (hlinks : SphereLinks none (d + 1) (coned P K)) {ω' : (Fin (d + 1) → V) → ℤ}
    (hω : IsRelativeCycle P d K ω)
    (h : Relation.ReflTransGen (fun X Y : Set (Finset V) × ((Fin (d + 1) → V) → ℤ) =>
      Pachner.IsFiniteComplex X.1 ∧ Pachner.IsFiniteComplex Y.1 ∧
      IsRelativeCycle P d X.1 X.2 ∧ IsRelativeCycle P d Y.1 Y.2 ∧
      ((∃ A Q : Finset V, Pachner.IsExchange X.1 A Q ∧ ¬(A : Set V) ⊆ P ∧ ¬(Q : Set V) ⊆ P ∧
          Y.1 = Pachner.exchange X.1 A Q ∧ Agree A Q X.2 Y.2 ∧
          ∀ f : Fin d → V, ∑ᶠ x, Y.2 (Fin.cons x f) = ∑ᶠ x, X.2 (Fin.cons x f)) ∨
        ∃ π : Perm V, (∀ x ∈ P, π x = x) ∧ Y.1 = Pachner.rename π X.1 ∧
          Y.2 = pushCycle π X.2)) (K, ω) (L, ω')) :
    Relation.ReflTransGen (SignedBoundedMove {t | t ∈ K ∧ (t : Set V) ⊆ P} P d)
      (K, ω) (L, ω') := by
  have hsteps : Relation.ReflTransGen (SignedInnerStep none d)
      (coned P K, coneCycle ω) (coned P L, coneCycle ω') := by
    refine h.lift (fun X => (coned P X.1, coneCycle X.2)) ?_
    rintro ⟨X, α⟩ ⟨Y, β⟩ ⟨hX, hY, hα, hβ, ⟨A, Q, hAQ, hA, hQ, e, hag, hbd⟩ | ⟨π, hπ, e, e'⟩⟩
    · obtain ⟨hex, hnA, hnQ, hco⟩ := exchange_coned hX hAQ hA hQ
      refine Or.inl ⟨hβ.isTopCycle_coneCycle hY, _, _, hex, hnA, hnQ,
        (congrArg (coned P) e).trans hco, ?_⟩
      exact hα.coneCycle_agree hβ hag hbd
    · obtain ⟨hπo, hfix, hco⟩ := rename_coned (P := P) (K := X) π hπ
      exact Or.inr ⟨Equiv.optionCongr π, hπo, hfix, (congrArg (coned P) e).trans hco,
        (congrArg coneCycle e').trans (coneCycle_push π α)⟩
  have ho : {none} ∈ coned P K := by simpa [mem_coned] using hK.empty_mem
  have := (signedMoves_of_signedInnerStep (isFiniteComplex_coned hK) hlinks hd ho
    (hω.isTopCycle_coneCycle hK) hsteps).signedBoundedMove_base
    (B := {t | t ∈ K ∧ (t : Set V) ⊆ P}) (fun t => insert_none_mem_coned.symm) fun t ht => ht.2
  rwa [base_coned, base_coned, baseCycle_coneCycle, baseCycle_coneCycle] at this

/-- Relative Pachner theorem, carrying a given orientation: a chain of relative exchanges and
renamings gives moves keeping the boundary that carry each relative cycle to one with the same
boundary. -/
theorem exists_signedBoundedMove (hK : Pachner.IsFiniteComplex K) (hd : 1 ≤ d)
    (hlinks : SphereLinks none (d + 1) (coned P K)) (hω : IsRelativeCycle P d K ω)
    (h : Relation.ReflTransGen (fun X Y => Pachner.IsFiniteComplex X ∧
      ((∃ A Q : Finset V, Pachner.IsExchange X A Q ∧ ¬(A : Set V) ⊆ P ∧ ¬(Q : Set V) ⊆ P ∧
          Y = Pachner.exchange X A Q) ∨
        ∃ π : Perm V, (∀ x ∈ P, π x = x) ∧ Y = Pachner.rename π X)) K L) :
    ∃ ω', IsRelativeCycle P d L ω' ∧
      Relation.ReflTransGen (SignedBoundedMove {t | t ∈ K ∧ (t : Set V) ⊆ P} P d)
        (K, ω) (L, ω') ∧
      ∀ f : Fin d → V, ∑ᶠ x, ω' (Fin.cons x f) = ∑ᶠ x, ω (Fin.cons x f) := by
  have ho : {none} ∈ coned P K := by simpa [mem_coned] using hK.empty_mem
  obtain ⟨Ω, hs, hΩ⟩ := (moves_of_innerStep (isFiniteComplex_coned hK) hlinks hd ho
    (reflTransGen_innerStep_coned h)).exists_signedMoves (hω.isTopCycle_coneCycle hK)
  have hbase := hs.signedBoundedMove_base (P := P) (B := {t | t ∈ K ∧ (t : Set V) ⊆ P})
    (fun t => insert_none_mem_coned.symm) fun t ht => ht.2
  rw [base_coned, base_coned, baseCycle_coneCycle] at hbase
  refine ⟨baseCycle Ω, ?_, hbase, fun f => ?_⟩
  · have := hΩ.isRelativeCycle_baseCycle (P := P) fun s hs hn => hs.2 hn
    rwa [base_coned] at this
  · have he : Ω (Fin.cons none (some ∘ f)) = coneCycle ω (Fin.cons none (some ∘ f)) :=
      hs.eq_of_apex_mem (mem_image.2 ⟨0, mem_univ 0, Fin.cons_zero _ _⟩)
    rw [finsum_baseCycle_cons hΩ, he, coneCycle_cons_none, neg_neg]

end DefectTQFT.Away
