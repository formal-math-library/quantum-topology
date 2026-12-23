import Canon.AlgebraicTopology.Operad.Monad
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

section

universe u v

open scoped BigOperators

namespace Operad.Data

/-- `M(2)` has exactly two elements, the words `x₀x₁` and `x₁x₀`.
Catalogue: ht-def-associative-operad. -/
theorem associative_card_two : Nat.card (associative.ops 2) = 2 := by
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_perm (α := Fin 2)).trans (by rw [Fintype.card_fin]; rfl)

/-- Composition in `M` is lexicographic: `γ(x₁x₂x₀; x₁x₀, x₀x₁, x₀x₁)` is the word
`x₂x₃x₄x₅x₁x₀` (blocks in the order of `c`, each block in its own order).
Catalogue: ht-def-associative-operad. -/
theorem associative_comp_example :
    List.ofFn (fun r => ((associative.comp (fun _ : Fin 3 => 2) (finRotate 3) fun i =>
        if i = 0 then (Equiv.swap 0 1 : associative.ops 2) else 1) r : ℕ)) =
      [2, 3, 4, 5, 1, 0] := by
  decide

/-- The word of `relabel e o ∈ M(n)` is the word of `o` with its letters renamed by `e` (helper
for `jamesLetters`). -/
theorem associative_ofFn_relabel {m n : ℕ} (e : Fin m ≃ Fin n) (o : associative.ops m) :
    List.ofFn (associative.relabel e o) = (List.ofFn o).map e :=
  Equiv.Perm.ofFn_ofWord _ ((List.isWord_ofFn o).map e)

/-- The word of `γ(o; p) ∈ M(∑ jsᵢ)` is `List.wordComp` of the words (helper for
`jamesLetters`). -/
theorem associative_ofFn_comp {k : ℕ} (js : Fin k → ℕ) (o : associative.ops k)
    (p : ∀ i, associative.ops (js i)) :
    List.ofFn (associative.comp js o p) =
      List.wordComp js (List.ofFn o) fun i => List.ofFn (p i) :=
  Equiv.Perm.ofFn_ofWord _ ((List.isWord_ofFn o).wordComp js fun i => List.isWord_ofFn (p i))

/-- In `σᵢ`, the block of input `i.succAbove l'` starts at position `l'` (helper for
`jamesLetters`). -/
theorem sum_cond_succAbove {j : ℕ} (i : Fin (j + 1)) (l' : Fin j) :
    (∑ m : Fin (i.succAbove l'), (fun l : Fin (j + 1) => cond (decide (l = i)) 0 1)
      (Fin.castLE (i.succAbove l').2.le m) : ℕ) = l' := by
  have h : ∀ m : Fin (i.succAbove l'),
      (fun l : Fin (j + 1) => cond (decide (l = i)) (0 : ℕ) 1)
        (Fin.castLE (i.succAbove l').2.le m) = if (m : ℕ) = i then 0 else 1 := by
    intro m
    by_cases hm : (m : ℕ) = i
    · simp only [Fin.ext_iff, Fin.val_castLE, hm, decide_true, cond_true, ↓reduceIte]
    · simp only [Fin.ext_iff, Fin.val_castLE, hm, decide_false, cond_false, ↓reduceIte]
  rw [Finset.sum_congr rfl fun m _ => h m,
    Fin.sum_univ_eq_sum_range (fun k => if k = (i : ℕ) then 0 else 1)]
  have count : ∀ a L : ℕ, ∑ k ∈ Finset.range L, (if k = a then 0 else 1) =
      L - if a < L then 1 else 0 := by
    intro a L
    induction L with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, not_lt_zero, ↓reduceIte, tsub_self]
    | succ L ih =>
      rw [Finset.sum_range_succ, ih]
      split_ifs <;> omega
  rw [count]
  by_cases hl : l'.castSucc < i
  · rw [Fin.succAbove_of_castSucc_lt _ _ hl, Fin.val_castSucc]
    rw [Fin.lt_def, Fin.val_castSucc] at hl
    split_ifs <;> omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.1 hl), Fin.val_succ]
    rw [not_lt, Fin.le_def, Fin.val_castSucc] at hl
    split_ifs <;> omega

/-- `δ : C → π₀C` is compatible with composition: `δ(γ(c; d)) = γ(δc; δd)`.
Catalogue: ht-con-path-components-of-an-operad. -/
theorem toPathComponents_comp (C : Operad.Data.{v}) {k : ℕ} (js : Fin k → ℕ) (c : C.ops k)
    (d : ∀ i, C.ops (js i)) :
    C.toPathComponents (C.comp js c d) =
      C.pathComponents.comp js (C.toPathComponents c) fun i => C.toPathComponents (d i) :=
  (Quotient.sound (s := pathSetoid _)
    ((Joined.prod (Quotient.mk_out (s := pathSetoid _) c)
      (Joined.pi fun i => Quotient.mk_out (s := pathSetoid _) (d i))).map
        (C.continuous_comp js))).symm

/-- `δ : C → π₀C` is compatible with relabelling: `δ(relabel e c) = relabel e (δc)`.
Catalogue: ht-con-path-components-of-an-operad. -/
theorem toPathComponents_relabel (C : Operad.Data.{v}) {m n : ℕ} (e : Fin m ≃ Fin n)
    (c : C.ops m) :
    C.toPathComponents (C.relabel e c) = C.pathComponents.relabel e (C.toPathComponents c) :=
  (Quotient.sound (s := pathSetoid _)
    ((Quotient.mk_out (s := pathSetoid _) c).map (C.continuous_relabel e))).symm

/-- For the discrete operad `M`, `δ : M → π₀M` is injective (`π₀M = M`).
Catalogue: ht-con-path-components-of-an-operad. -/
theorem associative_toPathComponents_injective (n : ℕ) :
    Function.Injective (associative.toPathComponents (j := n)) := by
  intro a b h
  have : DiscreteTopology (associative.ops n) := ⟨rfl⟩
  have hb : b ∈ connectedComponent a :=
    pathComponent_subset_component a (Quotient.exact (s := pathSetoid _) h)
  rw [connectedComponent_eq_singleton] at hb
  exact hb.symm

end Operad.Data

namespace OperadMonadModels
namespace General

open Operad Operad.Data

variable {C : Operad.{v}} {X : Type u} [TopologicalSpace X] (x₀ : X)

omit [TopologicalSpace X] in
/-- A family of tuples evaluated at equal indices. -/
theorem sig_congr {k : ℕ} {js : Fin k → ℕ} (y : ∀ i, Fin (js i) → X) {s t : Σ i, Fin (js i)}
    (h : s = t) : y s.1 s.2 = y t.1 t.2 := by
  subst h
  rfl

/-- Relabelling step between representatives. -/
def RelStep (a b : Σ j, C.ops j × (Fin j → X)) : Prop :=
  ∃ τ : Fin a.1 ≃ Fin b.1, b.2.1 = C.relabel τ a.2.1 ∧ a.2.2 = b.2.2 ∘ τ

omit [TopologicalSpace X] in
/-- `RelStep` is reflexive. -/
theorem RelStep.refl (a : Σ j, C.ops j × (Fin j → X)) : RelStep a a :=
  ⟨Equiv.refl _, (C.relabel_refl _).symm, rfl⟩

omit [TopologicalSpace X] in
/-- Equal representatives are related. -/
theorem RelStep.of_eq {a b : Σ j, C.ops j × (Fin j → X)} (h : a = b) : RelStep a b := by
  subst h
  exact RelStep.refl _

omit [TopologicalSpace X] in
/-- `RelStep` is transitive. -/
theorem RelStep.trans {a b c : Σ j, C.ops j × (Fin j → X)} (h : RelStep a b)
    (h' : RelStep b c) : RelStep a c := by
  obtain ⟨τ, h1, h2⟩ := h
  obtain ⟨τ', h1', h2'⟩ := h'
  refine ⟨τ.trans τ', ?_, ?_⟩
  · rw [h1', h1, C.relabel_trans]
  · rw [h2, h2']
    rfl

/-- A function of a family that is invariant under a relation in each slot only depends on the
classes. -/
theorem congr_slots {α T : Type*} (r : α → α → Prop) {k : ℕ} (F : (Fin k → α) → T)
    (hF : ∀ (p : Fin k → α) (i : Fin k) (a b : α), r a b →
      F (Function.update p i a) = F (Function.update p i b))
    (p p' : Fin k → α) (h : ∀ i, Relation.EqvGen r (p i) (p' i)) : F p = F p' := by
  have hF' : ∀ (p : Fin k → α) (i : Fin k) (a b : α), Relation.EqvGen r a b →
      F (Function.update p i a) = F (Function.update p i b) := by
    intro p i a b hab
    induction hab with
    | rel _ _ h => exact hF p i _ _ h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  let q : ℕ → Fin k → α := fun s i => if (i : ℕ) < s then p' i else p i
  have hq : ∀ s, F p = F (q s) := by
    intro s
    induction s with
    | zero =>
      exact congrArg F (funext fun i => by simp [q])
    | succ s ih =>
      rw [ih]
      by_cases hs : s < k
      · have e1 : q s = Function.update (q s) ⟨s, hs⟩ (p ⟨s, hs⟩) := by
          funext i
          by_cases hi : i = ⟨s, hs⟩
          · subst hi; simp [q]
          · rw [Function.update_of_ne hi]
        have e2 : q (s + 1) = Function.update (q s) ⟨s, hs⟩ (p' ⟨s, hs⟩) := by
          funext i
          by_cases hi : i = ⟨s, hs⟩
          · subst hi; simp [q]
          · rw [Function.update_of_ne hi]
            have : (i : ℕ) ≠ s := fun h => hi (Fin.ext h)
            simp only [q]
            split_ifs <;> first | rfl | omega
        rw [e1, e2]
        exact hF' _ _ _ _ (h _)
      · congr 1
        funext i
        simp only [q]
        split_ifs <;> first | rfl | omega
  rw [hq k]
  congr 1
  funext i
  simp [q]

omit [TopologicalSpace X] in
/-- `RelStep` is symmetric. -/
theorem RelStep.symm {a b : Σ j, C.ops j × (Fin j → X)} (h : RelStep a b) : RelStep b a := by
  obtain ⟨τ, h1, h2⟩ := h
  refine ⟨τ.symm, ?_, ?_⟩
  · rw [h1, ← C.relabel_trans, Equiv.self_trans_symm, C.relabel_refl]
  · rw [h2]
    funext m
    simp

/-- `γ(c; 1, …, ∗, …, 1)` with `∗` at the slots where `b` is true. -/
def degen {n : ℕ} (b : Fin n → Bool) (c : C.ops n) : C.ops (∑ l, cond (b l) 0 1) :=
  C.comp (fun l => cond (b l) 0 1) c fun l => C.pointOrUnit (b l)

/-- The arity of `σ_q`. -/
theorem degen_card {j : ℕ} (q : Fin (j + 1)) :
    (∑ l : Fin (j + 1), cond (decide (l = q)) 0 1) = j := by
  simp only [Fin.sum_univ_succAbove _ q, decide_true, cond_true, Fin.succAbove_ne,
    decide_false, cond_false, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, zero_add]

/-- The block of a position of `σ_q c`. -/
theorem degen_fst {j : ℕ} (q : Fin (j + 1))
    (m : Fin (∑ l : Fin (j + 1), cond (decide (l = q)) 0 1)) :
    (finSigmaFinEquiv.symm m).1 = q.succAbove (finCongr (degen_card q) m) := by
  obtain ⟨⟨l, r⟩, rfl⟩ := finSigmaFinEquiv.surjective m
  rw [Equiv.symm_apply_apply]
  by_cases hl : l = q
  · subst hl
    exact (Fin.elim0 (by simpa using r) : False).elim
  · obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hl
    have hr : (r : ℕ) = 0 := by
      have := r.2
      simp only [Fin.succAbove_ne, decide_false, cond_false] at this
      omega
    refine congrArg q.succAbove (Fin.ext ?_)
    simp only [finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply, hr, add_zero]
    exact (sum_cond_succAbove q l').symm

omit [TopologicalSpace X] in
/-- Equal Boolean families give related `degen`s. -/
theorem degen_relStep {n : ℕ} (b b' : Fin n → Bool) (hb : b = b') (d : C.ops n) (g : Fin n → X) :
    RelStep (C := C) ⟨_, degen b d, fun m => g (finSigmaFinEquiv.symm m).1⟩
      ⟨_, degen b' d, fun m => g (finSigmaFinEquiv.symm m).1⟩ := by
  subst hb
  exact RelStep.refl _

omit [TopologicalSpace X] in
/-- `γ(d; 1, …, 1)` is related to `d`. -/
theorem degen_false_relStep {n : ℕ} (d : C.ops n) (g : Fin n → X) :
    RelStep (C := C) ⟨_, degen (fun _ => false) d, fun m => g (finSigmaFinEquiv.symm m).1⟩
      ⟨n, d, g⟩ := by
  refine RelStep.symm ⟨(Equiv.sigmaUnique (Fin n) fun _ ↦ Fin 1).symm.trans finSigmaFinEquiv,
    C.comp_one d, ?_⟩
  funext l
  simp

omit [TopologicalSpace X] in
/-- Slotwise relatedness of two updates. -/
theorem relStep_update {k : ℕ} (P : Fin k → Σ j, C.ops j × (Fin j → X)) (i₀ : Fin k)
    (a b : Σ j, C.ops j × (Fin j → X)) (h : RelStep a b) (i : Fin k) :
    RelStep (Function.update P i₀ a i) (Function.update P i₀ b i) := by
  by_cases hi : i = i₀
  · subst hi
    simpa only [Function.update_self] using h
  · rw [Function.update_of_ne hi, Function.update_of_ne hi]
    exact RelStep.refl _

omit [TopologicalSpace X] in
/-- The tuple produced by `freeMk_comp_comp` after a deletion. -/
theorem delete_tuple {k : ℕ} (P : Fin k → Σ j, C.ops j × (Fin j → X)) (ls : Fin (∑ i, (P i).1) → ℕ)
    (i : Fin k) (r : Fin (∑ l, ls (finSigmaFinEquiv ⟨i, l⟩))) :
    (fun m : Fin (∑ m, ls m) => (fun m => (P (finSigmaFinEquiv.symm m).1).2.2
        (finSigmaFinEquiv.symm m).2) (finSigmaFinEquiv.symm m).1)
      (finSigmaFinEquiv ⟨finSigmaFinEquiv ⟨i, (finSigmaFinEquiv.symm r).1⟩,
        (finSigmaFinEquiv.symm r).2⟩) = (P i).2.2 (finSigmaFinEquiv.symm r).1 := by
  have h1 : (finSigmaFinEquiv.symm (finSigmaFinEquiv (n := ls)
      ⟨finSigmaFinEquiv ⟨i, (finSigmaFinEquiv.symm r).1⟩, (finSigmaFinEquiv.symm r).2⟩)).1 =
      finSigmaFinEquiv ⟨i, (finSigmaFinEquiv.symm r).1⟩ := by
    rw [Equiv.symm_apply_apply]
  dsimp only
  rw [h1]
  exact sig_congr (fun i => (P i).2.2) (Equiv.symm_apply_apply _ _)

omit [TopologicalSpace X] in
/-- `γ(∗; ∅)` is related to the empty representative. -/
theorem point_relStep (b : Bool) (hb : b = true) (f : Fin (cond b 0 1) → ℕ)
    (F : ∀ t, C.ops (f t)) (g : Fin (∑ t, f t) → X) :
    RelStep (C := C) ⟨_, C.comp f (C.pointOrUnit b) F, g⟩ ⟨0, default, Fin.elim0⟩ := by
  subst hb
  exact ⟨finCongr (by simp), Subsingleton.elim _ _,
    funext fun m => Fin.elim0 (finCongr (by simp) m)⟩

omit [TopologicalSpace X] in
/-- `γ(1; d)` is related to `d`. -/
theorem unit_relStep (b : Bool) (hb : b = false) (f : Fin (cond b 0 1) → ℕ)
    (F : ∀ t, C.ops (f t)) (y : ∀ t, Fin (f t) → X) (t₀ : Fin (cond b 0 1)) :
    RelStep (C := C) ⟨_, C.comp f (C.pointOrUnit b) F,
      fun r => y (finSigmaFinEquiv.symm r).1 (finSigmaFinEquiv.symm r).2⟩ ⟨f t₀, F t₀, y t₀⟩ := by
  subst hb
  have ht : ∀ t : Fin (cond false 0 1), t = t₀ := fun t => Fin.ext (by
    have := t.2
    have := t₀.2
    simp only [cond_false] at *
    omega)
  obtain ⟨n, rfl⟩ : ∃ n, f = fun _ => n := ⟨f t₀, funext fun t => by rw [ht t]⟩
  obtain ⟨d, rfl⟩ : ∃ d, F = fun _ => d := ⟨F t₀, funext fun t => by rw [ht t]⟩
  obtain ⟨z, rfl⟩ : ∃ z, y = fun _ => z := ⟨y t₀, funext fun t => by rw [ht t]⟩
  refine RelStep.symm ⟨(Equiv.uniqueSigma fun _ : Fin 1 ↦ Fin n).symm.trans finSigmaFinEquiv,
    C.one_comp d, ?_⟩
  funext s
  simp

end General

end OperadMonadModels

open scoped BigOperators Classical

namespace HT.Witnesses.AlgebraicTopology.Operad.Monad

open _root_.Operad _root_.Operad.Data

variable {X : Type u}

/-- A permutation of lists is realised by a bijection of positions. -/
theorem exists_equiv_of_perm {L L' : List X} (h : L.Perm L') :
    ∃ σ : Fin L'.length ≃ Fin L.length, ∀ i, L'.get i = L.get (σ i) := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | cons a _ ih =>
    obtain ⟨σ, hσ⟩ := ih
    refine ⟨(finSuccEquiv _).trans ((Equiv.optionCongr σ).trans (finSuccEquiv _).symm),
      fun i => ?_⟩
    refine Fin.cases ?_ (fun k => ?_) i
    · rfl
    · simp only [Equiv.trans_apply, finSuccEquiv_succ, Equiv.optionCongr_apply, Option.map_some,
        finSuccEquiv_symm_some]
      exact hσ k
  | swap a b l =>
    refine ⟨Equiv.swap 0 1, fun i => ?_⟩
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨k + 2, hk⟩ =>
      rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
      rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨σ₁, h₁⟩ := ih₁
    obtain ⟨σ₂, h₂⟩ := ih₂
    exact ⟨σ₂.trans σ₁, fun i => (h₂ i).trans (h₁ _)⟩

/-- The multiset of a tuple is the sum of its singletons. -/
theorem coe_ofFn_eq_sum {j : ℕ} (y : Fin j → X) : (List.ofFn y : Multiset X) = ∑ r, {y r} := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.ofFn_succ, ← Multiset.cons_coe, ih, Fin.sum_univ_succ, Multiset.singleton_add]

end HT.Witnesses.AlgebraicTopology.Operad.Monad

namespace Operad

/-- In `M`, relabelling along `e` is left multiplication: `relabel e o = e * o`.
See more: May, The Geometry of Iterated Loop Spaces, §3, Definition 3.1(i).
Catalogue: ht-def-associative-operad. -/
theorem associative_relabel_eq_mul {n : ℕ} (e o : Equiv.Perm (Fin n)) :
    associative.relabel e o = e * o :=
  Equiv.Perm.ext_ofFn ((Data.associative_ofFn_relabel e o).trans List.map_ofFn)

/-- May's right action of `Σ_n` on `M(n)` is right multiplication. An operation of `M(n)` is
recorded here by its word, which is the inverse of May's permutation `τ`, and `τ · σ` is the
relabelling along `σ⁻¹`: it is the word of `τ * σ`.
See more: May, The Geometry of Iterated Loop Spaces, §3, Definition 3.1(i). -/
theorem associative_relabel_inv_inv {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    associative.relabel σ⁻¹ (τ⁻¹ : Equiv.Perm (Fin n)) = ((τ * σ)⁻¹ : Equiv.Perm (Fin n)) :=
  (associative_relabel_eq_mul σ⁻¹ τ⁻¹).trans (mul_inv_rev τ σ).symm

/-- `M(j)` is the symmetric group on `j` letters: it has `j!` elements, and `M(0)` is a point.
See more: May, The Geometry of Iterated Loop Spaces, §3, Definition 3.1(i). -/
theorem associative_card (j : ℕ) : Nat.card (associative.ops j) = j.factorial := by
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_perm (α := Fin j)).trans (by rw [Fintype.card_fin])

/-- In `M`, `γ(1; 1, …, 1) = 1`: the blocks in their own order, each block in its own order.
See more: May, The Geometry of Iterated Loop Spaces, §3, Definition 3.1(i).
Catalogue: ht-def-associative-operad. -/
theorem associative_comp_one {k : ℕ} (js : Fin k → ℕ) :
    associative.comp js (1 : associative.ops k) (fun i => (1 : associative.ops (js i))) = 1 := by
  refine Equiv.Perm.ext_ofFn ((Data.associative_ofFn_comp js 1 fun i => 1).trans ?_)
  show List.wordComp js (List.ofFn id) (fun i => List.ofFn id) = List.ofFn id
  have hw := (List.isWord_ofFn (1 : Equiv.Perm (Fin k))).wordComp js
    fun i => List.isWord_ofFn (1 : Equiv.Perm (Fin (js i)))
  have h1 := List.isWord_ofFn (1 : Equiv.Perm (Fin (∑ i, js i)))
  let g : ℕ → ℕ := fun a => if h : a < k then js ⟨a, h⟩ else 0
  have hS : ∀ i : Fin k, ∑ a : Fin i, js (Fin.castLE i.2.le a) = ∑ a ∈ Finset.range i, g a :=
    fun i => (Fintype.sum_congr _ _ fun a => (dif_pos (a.2.trans i.2)).symm).trans
      (Fin.sum_univ_eq_sum_range g i)
  have hle : ∀ i i' : Fin k, i < i' →
      ∑ a ∈ Finset.range i, g a + js i ≤ ∑ a ∈ Finset.range i', g a := by
    intro i i' h
    have hg : g i = js i := dif_pos i.2
    rw [← hg, ← Finset.sum_range_succ]
    exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (Nat.succ_le_of_lt h))
  have hval : ∀ (i : Fin k) (r : Fin (js i)),
      ((finSigmaFinEquiv ⟨i, r⟩ : Fin (∑ i, js i)) : ℕ) = ∑ a ∈ Finset.range i, g a + r :=
    fun i r => (finSigmaFinEquiv_apply _).trans (congrArg (· + (r : ℕ)) (hS i))
  have hsort : (List.wordComp js (List.ofFn id) fun i =>
      List.ofFn (id : Fin (js i) → Fin (js i))).Pairwise (· < ·) := by
    refine List.pairwise_flatMap.2 ⟨fun i _ => ?_, List.pairwise_ofFn.2 fun i i' h => ?_⟩
    · refine List.pairwise_map.2 (List.pairwise_ofFn.2 fun r r' h => ?_)
      dsimp only [id_eq]
      rw [Fin.lt_def, hval, hval]
      exact Nat.add_lt_add_left h _
    · intro x hx y hy
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨r', -, rfl⟩ := List.mem_map.1 hy
      rw [Fin.lt_def, hval, hval]
      have h2 := hle _ _ h
      have h3 := r.2
      dsimp only [id_eq] at h3 ⊢
      omega
  have hid : (List.ofFn (id : Fin (∑ i, js i) → Fin (∑ i, js i))).Pairwise (· < ·) :=
    List.pairwise_ofFn.2 fun i i' h => h
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h h' => (lt_asymm h h').elim) hsort hid
    ((List.perm_ext_iff_of_nodup hw.1 h1.1).2 fun a => iff_of_true (hw.2 a) (h1.2 a))

/-- May's extension by equivariance: `γ(o; p)` is `γ(1; 1, …, 1) = 1`, moved by the permutation
`⊕ᵢ p i` within the blocks after the block permutation of `o`.
See more: May, The Geometry of Iterated Loop Spaces, §3, Definition 3.1(i). -/
theorem associative_comp_eq_blocks {k : ℕ} (js : Fin k → ℕ) (o : Equiv.Perm (Fin k))
    (p : ∀ i, Equiv.Perm (Fin (js i))) :
    associative.comp js o p =
      associative.relabel (finSigmaFinEquiv.symm.trans
          ((Equiv.sigmaCongrRight p).trans finSigmaFinEquiv))
        (associative.relabel (finSigmaFinEquiv.symm.trans
            ((Equiv.sigmaCongrLeft (β := fun i => Fin (js i)) o).trans finSigmaFinEquiv))
          (1 : associative.ops (∑ i, js (o i)))) := by
  have ho : associative.relabel o (1 : associative.ops k) = o :=
    (associative_relabel_eq_mul o 1).trans (mul_one o)
  have hp : (fun i => associative.relabel (p i) (1 : associative.ops (js i))) = p :=
    funext fun i => (associative_relabel_eq_mul (p i) 1).trans (mul_one (p i))
  conv_lhs => rw [← ho, ← hp]
  rw [associative.comp_relabel_right js js p, associative.comp_relabel_left o js,
    associative_comp_one fun i => js (o i)]

/-- May's `cσ = relabel σ.symm c` is a right action: `c(στ) = (cσ)τ`.
See more: May, The Geometry of Iterated Loop Spaces, §2, Construction 2.4.
Catalogue: ht-con-monad-associated-to-an-operad. -/
theorem relabel_symm_mul (C : Operad.{v}) {j : ℕ} (σ τ : Equiv.Perm (Fin j)) (c : C.ops j) :
    C.relabel (σ * τ).symm c = C.relabel τ.symm (C.relabel σ.symm c) :=
  C.relabel_trans σ.symm τ.symm c

end Operad

end
