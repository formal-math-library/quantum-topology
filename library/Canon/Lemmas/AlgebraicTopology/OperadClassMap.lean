import Canon.AlgebraicTopology.Operad.Degeneracy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Functions on the labelled operations of an operad

Let `C` be an operad and `X` a set with a point `x₀`.  A labelled operation is a pair `(c, y)` of
an operation `c ∈ C(j)` and a tuple `y ∈ Xʲ`, for some `j ≥ 0`.  This file studies the functions
`ev` on labelled operations with `ev (σᵢ c, y) = ev (c, sᵢ y)`, where `sᵢ` inserts `x₀` at the
index `i`, and `ev (relabel σ c, y) = ev (c, y ∘ σ)`, and the values
`ev (γ(c; d₁, …, dₖ), (y₁, …, yₖ))` at composites: these values do not change when an inner pair
`(dᵢ, yᵢ)` is replaced by a pair with the same value of `ev` under the two rules, the composite
with the unit is the identity on both sides, and composites of composites are associative.  The
class map of the monad associated to `C` is such a function.
-/

universe u v w

open scoped BigOperators

namespace Operad

variable {C : Operad.{u}}

/-- Relabelling along the order-preserving bijection of an equality of arities is the transport
along the equality. -/
theorem relabel_finCongr {m n : ℕ} (h : m = n) (c : C.ops m) :
    C.relabel (finCongr h) c = h ▸ c := by
  subst h
  exact C.relabel_refl c

namespace ClassMap

variable {X : Type v} {T : Type w}

/-- A family of tuples evaluated at equal indices. -/
theorem sig_congr {k : ℕ} {js : Fin k → ℕ} (y : ∀ i, Fin (js i) → X) {s t : Σ i, Fin (js i)}
    (h : s = t) : y s.1 s.2 = y t.1 t.2 := by
  subst h
  rfl

/-- The value of `ev` at the pair `(c, y)`. -/
def cls (ev : (Σ j, C.ops j × (Fin j → X)) → T) {j : ℕ} (c : C.ops j) (y : Fin j → X) : T :=
  ev ⟨j, c, y⟩

/-- The value of `ev` at `(γ(c; d₁, …, dₖ), (y₁, …, yₖ))`. -/
def pre (ev : (Σ j, C.ops j × (Fin j → X)) → T) {k : ℕ} (c : C.ops k) (js : Fin k → ℕ)
    (d : ∀ i, C.ops (js i)) (y : ∀ i, Fin (js i) → X) : T :=
  cls ev (C.comp js c d) fun m => y (finSigmaFinEquiv.symm m).1 (finSigmaFinEquiv.symm m).2

/-- The value of `ev` at `(γ(c; d₁, …, dₖ), (y₁, …, yₖ))`, for a family of pairs
`pᵢ = (dᵢ, yᵢ)`. -/
def preMul (ev : (Σ j, C.ops j × (Fin j → X)) → T) {k : ℕ} (c : C.ops k)
    (p : Fin k → Σ j, C.ops j × (Fin j → X)) : T :=
  pre ev c (fun i => (p i).1) (fun i => (p i).2.1) fun i => (p i).2.2

/-- Two pairs `(c, y ∘ τ)` and `(relabel τ c, y)` that differ by a relabelling. -/
def RelStep (a b : Σ j, C.ops j × (Fin j → X)) : Prop :=
  ∃ τ : Fin a.1 ≃ Fin b.1, b.2.1 = C.relabel τ a.2.1 ∧ a.2.2 = b.2.2 ∘ τ

/-- `RelStep` is reflexive. -/
theorem RelStep.refl (a : Σ j, C.ops j × (Fin j → X)) : RelStep a a :=
  ⟨Equiv.refl _, (C.relabel_refl _).symm, rfl⟩

/-- Equal pairs differ by a relabelling. -/
theorem RelStep.of_eq {a b : Σ j, C.ops j × (Fin j → X)} (h : a = b) : RelStep a b := by
  subst h
  exact RelStep.refl _

/-- `RelStep` is transitive. -/
theorem RelStep.trans {a b c : Σ j, C.ops j × (Fin j → X)} (h : RelStep a b)
    (h' : RelStep b c) : RelStep a c := by
  obtain ⟨τ, h1, h2⟩ := h
  obtain ⟨τ', h1', h2'⟩ := h'
  refine ⟨τ.trans τ', ?_, ?_⟩
  · rw [h1', h1, C.relabel_trans]
  · rw [h2, h2']
    rfl

/-- `RelStep` is symmetric. -/
theorem RelStep.symm {a b : Σ j, C.ops j × (Fin j → X)} (h : RelStep a b) : RelStep b a := by
  obtain ⟨τ, h1, h2⟩ := h
  refine ⟨τ.symm, ?_, ?_⟩
  · rw [h1, ← C.relabel_trans, Equiv.self_trans_symm, C.relabel_refl]
  · rw [h2]
    funext m
    simp only [Function.comp_apply, Equiv.apply_symm_apply]

/-- A function of a family that does not change when one member is replaced by a related one
only depends on the classes of the members for the equivalence relation generated. -/
theorem congr_slots {α β : Type*} (r : α → α → Prop) {k : ℕ} (F : (Fin k → α) → β)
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
      exact congrArg F (funext fun i => by simp only [q, not_lt_zero, ↓reduceIte])
    | succ s ih =>
      rw [ih]
      by_cases hs : s < k
      · have e1 : q s = Function.update (q s) ⟨s, hs⟩ (p ⟨s, hs⟩) := by
          funext i
          by_cases hi : i = ⟨s, hs⟩
          · subst hi
            simp only [q, lt_self_iff_false, ↓reduceIte, Function.update_self]
          · rw [Function.update_of_ne hi]
        have e2 : q (s + 1) = Function.update (q s) ⟨s, hs⟩ (p' ⟨s, hs⟩) := by
          funext i
          by_cases hi : i = ⟨s, hs⟩
          · subst hi
            simp only [q, Nat.lt_add_one, ↓reduceIte, Function.update_self]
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
  simp only [q, Fin.is_lt, ↓reduceIte]

/-- The composite `γ(c; 1, …, ∗, …, 1)`, with the point `∗` of `C(0)` at the indices where `b`
is true and the unit elsewhere. -/
def degen {n : ℕ} (b : Fin n → Bool) (c : C.ops n) : C.ops (∑ l, cond (b l) 0 1) :=
  C.comp (fun l => cond (b l) 0 1) c fun l => C.toData.pointOrUnit (b l)

/-- `σ_q c` is a relabelling of `γ(c; 1, …, ∗, …, 1)`. -/
theorem degeneracy_eq {j : ℕ} (q : Fin (j + 1)) (c : C.ops (j + 1)) :
    C.degeneracy q c =
      C.relabel (finCongr (sum_arity_pointOrUnit q)) (degen (fun l => decide (l = q)) c) :=
  (relabel_finCongr _ _).symm

/-- In `σ_q`, the block of the input `q.succAbove l'` starts at the position `l'`. -/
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

/-- The block of a position of `σ_q c`. -/
theorem degen_fst {j : ℕ} (q : Fin (j + 1))
    (m : Fin (∑ l : Fin (j + 1), cond (decide (l = q)) 0 1)) :
    (finSigmaFinEquiv.symm m).1 = q.succAbove (finCongr (sum_arity_pointOrUnit q) m) := by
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

/-- Equal Boolean families give composites `γ(d; 1, …, ∗, …, 1)` that differ by a
relabelling. -/
theorem degen_relStep {n : ℕ} (b b' : Fin n → Bool) (hb : b = b') (d : C.ops n) (g : Fin n → X) :
    RelStep (C := C) ⟨_, degen b d, fun m => g (finSigmaFinEquiv.symm m).1⟩
      ⟨_, degen b' d, fun m => g (finSigmaFinEquiv.symm m).1⟩ := by
  subst hb
  exact RelStep.refl _

/-- `γ(d; 1, …, 1)` differs from `d` by a relabelling. -/
theorem degen_false_relStep {n : ℕ} (d : C.ops n) (g : Fin n → X) :
    RelStep (C := C) ⟨_, degen (fun _ => false) d, fun m => g (finSigmaFinEquiv.symm m).1⟩
      ⟨n, d, g⟩ := by
  refine RelStep.symm ⟨(Equiv.sigmaUnique (Fin n) fun _ ↦ Fin 1).symm.trans finSigmaFinEquiv,
    C.comp_one d, ?_⟩
  funext l
  simp only [Function.comp_apply, Equiv.trans_apply, Equiv.sigmaUnique_symm_apply,
    Equiv.symm_apply_apply]

/-- Two updates of a family by pairs that differ by a relabelling differ by a relabelling at
every index. -/
theorem relStep_update {k : ℕ} (P : Fin k → Σ j, C.ops j × (Fin j → X)) (i₀ : Fin k)
    (a b : Σ j, C.ops j × (Fin j → X)) (h : RelStep a b) (i : Fin k) :
    RelStep (Function.update P i₀ a i) (Function.update P i₀ b i) := by
  by_cases hi : i = i₀
  · subst hi
    simpa only [Function.update_self] using h
  · rw [Function.update_of_ne hi, Function.update_of_ne hi]
    exact RelStep.refl _

/-- The tuple of a composite of composites, read at a position of an inner block. -/
theorem delete_tuple {k : ℕ} (P : Fin k → Σ j, C.ops j × (Fin j → X))
    (ls : Fin (∑ i, (P i).1) → ℕ) (i : Fin k) (r : Fin (∑ l, ls (finSigmaFinEquiv ⟨i, l⟩))) :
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

/-- `γ(∗; ∅)` differs from the empty pair by a relabelling. -/
theorem point_relStep (b : Bool) (hb : b = true) (f : Fin (cond b 0 1) → ℕ)
    (F : ∀ t, C.ops (f t)) (g : Fin (∑ t, f t) → X) :
    RelStep (C := C) ⟨_, C.comp f (C.toData.pointOrUnit b) F, g⟩ ⟨0, default, Fin.elim0⟩ := by
  subst hb
  exact ⟨finCongr (by simp), Subsingleton.elim _ _,
    funext fun m => Fin.elim0 (finCongr (by simp) m)⟩

/-- `γ(1; d)` differs from `d` by a relabelling. -/
theorem unit_relStep (b : Bool) (hb : b = false) (f : Fin (cond b 0 1) → ℕ)
    (F : ∀ t, C.ops (f t)) (y : ∀ t, Fin (f t) → X) (t₀ : Fin (cond b 0 1)) :
    RelStep (C := C) ⟨_, C.comp f (C.toData.pointOrUnit b) F,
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
  simp only [Function.comp_apply, Equiv.trans_apply, Equiv.uniqueSigma_symm_apply,
    Equiv.symm_apply_apply]

/-- The empty pair `(∗, ∅)`. -/
def empty : Σ j, C.ops j × (Fin j → X) :=
  ⟨0, default, Fin.elim0⟩

/-- The value of `ev` at a pair of arity `0` is its value at the empty pair. -/
theorem cls_of_eq_zero (ev : (Σ j, C.ops j × (Fin j → X)) → T) {n : ℕ} (h : n = 0)
    (c : C.ops n) (y : Fin n → X) : cls ev c y = ev empty := by
  subst h
  exact congrArg ev (Sigma.ext rfl (heq_of_eq (Prod.ext (Subsingleton.elim _ _)
    (funext fun i => i.elim0))))

section Relabel

variable {ev : (Σ j, C.ops j × (Fin j → X)) → T}
  (hπ : ∀ (j : ℕ) (σ : Equiv.Perm (Fin j)) (c : C.ops j) (y : Fin j → X),
    ev ⟨j, C.relabel σ c, y⟩ = ev ⟨j, c, y ∘ σ⟩)

include hπ

/-- `ev (relabel e c, y) = ev (c, y ∘ e)` for a bijection `e` between two arities. -/
theorem cls_relabel {m n : ℕ} (e : Fin m ≃ Fin n) (c : C.ops m) (y : Fin n → X) :
    cls ev (C.relabel e c) y = cls ev c (y ∘ e) := by
  obtain rfl : m = n := Fin.equiv_iff_eq.1 ⟨e⟩
  exact hπ m e c y

/-- Two pairs that differ by a relabelling have the same value. -/
theorem RelStep.ev_eq {a b : Σ j, C.ops j × (Fin j → X)} (h : RelStep a b) : ev a = ev b := by
  obtain ⟨j, c, y⟩ := a
  obtain ⟨j', c', y'⟩ := b
  obtain ⟨τ, h1, h2⟩ := h
  dsimp only at τ h1 h2
  rw [h1, h2]
  exact (cls_relabel hπ τ c y').symm

/-- Inner relabellings pass through the value at a composite. -/
theorem pre_relabel {k : ℕ} (c : C.ops k) (js js' : Fin k → ℕ)
    (τ : ∀ i, Fin (js i) ≃ Fin (js' i)) (d : ∀ i, C.ops (js i)) (y : ∀ i, Fin (js' i) → X) :
    pre ev c js' (fun i => C.relabel (τ i) (d i)) y = pre ev c js d fun i => y i ∘ τ i := by
  unfold pre
  rw [C.comp_relabel_right, cls_relabel hπ]
  congr 1
  funext m
  exact sig_congr y (Equiv.symm_apply_apply _ _)

/-- The value at a composite does not change under relabellings of the inner pairs. -/
theorem preMul_congr {k : ℕ} (c : C.ops k) (p p' : Fin k → Σ j, C.ops j × (Fin j → X))
    (h : ∀ i, RelStep (p i) (p' i)) : preMul ev c p = preMul ev c p' := by
  choose τ hτ hy using h
  unfold preMul
  have h1 : (fun i => (p' i).2.1) = fun i => C.relabel (τ i) (p i).2.1 := funext hτ
  rw [h1, pre_relabel hπ]
  congr 1
  exact funext fun i => hy i

/-- Associativity of `γ` read on values:
`ev (γ(γ(c; d); e), z) = ev (γ(c; γ(dᵢ; e)), z')`. -/
theorem cls_comp_comp {k : ℕ} (js : Fin k → ℕ) (ls : Fin (∑ i, js i) → ℕ) (c : C.ops k)
    (D : ∀ i, C.ops (js i)) (e : ∀ m, C.ops (ls m)) (Z : Fin (∑ m, ls m) → X) :
    cls ev (C.comp ls (C.comp js c D) e) Z =
      pre ev c (fun i => ∑ l, ls (finSigmaFinEquiv ⟨i, l⟩))
        (fun i => C.comp (fun l => ls (finSigmaFinEquiv ⟨i, l⟩)) (D i)
          fun l => e (finSigmaFinEquiv ⟨i, l⟩))
        fun i r => Z (finSigmaFinEquiv ⟨finSigmaFinEquiv ⟨i, (finSigmaFinEquiv.symm r).1⟩,
          (finSigmaFinEquiv.symm r).2⟩) := by
  rw [C.comp_assoc, cls_relabel hπ]
  unfold pre
  congr 1

/-- A relabelling of the outer operation permutes the inner pairs. -/
theorem preMul_relabel {m n : ℕ} (e : Fin m ≃ Fin n) (c : C.ops m)
    (p : Fin n → Σ j, C.ops j × (Fin j → X)) :
    preMul ev (C.relabel e c) p = preMul ev c (p ∘ e) := by
  unfold preMul pre
  rw [C.comp_relabel_left, cls_relabel hπ]
  congr 1
  funext m
  simp only [Function.comp_apply, Equiv.trans_apply]
  exact sig_congr (fun i => (p i).2.2) (Equiv.symm_apply_apply _ _)

/-- Associativity: the value at a composite whose outer operation is a composite. -/
theorem preMul_comp {k : ℕ} (ls : Fin k → ℕ) (c : C.ops k) (E : ∀ l, C.ops (ls l))
    (p : Fin (∑ l, ls l) → Σ j, C.ops j × (Fin j → X)) :
    preMul ev (C.comp ls c E) p = preMul ev c fun l =>
      ⟨_, C.comp (fun t => (p (finSigmaFinEquiv ⟨l, t⟩)).1) (E l)
        (fun t => (p (finSigmaFinEquiv ⟨l, t⟩)).2.1),
        fun r => (p (finSigmaFinEquiv ⟨l, (finSigmaFinEquiv.symm r).1⟩)).2.2
          (finSigmaFinEquiv.symm r).2⟩ := by
  unfold preMul
  rw [pre, cls_comp_comp hπ]
  congr 1
  funext l r
  exact sig_congr (fun m => (p m).2.2) (Equiv.symm_apply_apply _ _)

/-- The value at `γ(σᵢ c; p)` is the value at `γ(c; p')`, where `p'` is `p` with the empty pair
inserted at the index `i`. -/
theorem preMul_degeneracy {j : ℕ} (i : Fin (j + 1)) (c : C.ops (j + 1))
    (p : Fin j → Σ j, C.ops j × (Fin j → X)) :
    preMul ev (C.degeneracy i c) p = preMul ev c (Fin.insertNth i empty p) := by
  rw [degeneracy_eq, preMul_relabel hπ]
  unfold degen
  rw [preMul_comp hπ]
  refine preMul_congr hπ c _ _ fun l => ?_
  rcases eq_or_ne l i with rfl | hl
  · rw [Fin.insertNth_apply_same]
    exact point_relStep _ (decide_eq_true rfl) _ _ _
  · obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hl
    rw [Fin.insertNth_apply_succAbove]
    have hb : decide (i.succAbove l' = i) = false := decide_eq_false (Fin.succAbove_ne i l')
    obtain ⟨t₀, -⟩ : ∃ t : Fin (cond (decide (i.succAbove l' = i)) 0 1), True :=
      ⟨⟨0, by rw [hb]; exact Nat.one_pos⟩, trivial⟩
    have hx : finCongr (sum_arity_pointOrUnit i) (finSigmaFinEquiv ⟨i.succAbove l', t₀⟩) = l' := by
      have := degen_fst i (finSigmaFinEquiv ⟨i.succAbove l', t₀⟩)
      rw [Equiv.symm_apply_apply] at this
      exact (Fin.succAbove_right_injective this).symm
    exact (unit_relStep _ hb _ _ (fun t => ((p ∘ finCongr (sum_arity_pointOrUnit i))
      (finSigmaFinEquiv ⟨i.succAbove l', t⟩)).2.2) t₀).trans (RelStep.of_eq (congrArg p hx))

/-- The composite of the unit with one pair has the value of the pair. -/
theorem preMul_one (a : Σ j, C.ops j × (Fin j → X)) : preMul ev C.one (fun _ => a) = ev a := by
  obtain ⟨j, c, y⟩ := a
  show cls ev (C.comp (fun _ : Fin 1 => j) C.one fun _ => c) _ = cls ev c y
  rw [C.one_comp, cls_relabel hπ]
  congr 1
  funext l
  simp only [Function.comp_apply, Equiv.trans_apply, Equiv.uniqueSigma_symm_apply,
    Equiv.symm_apply_apply]

/-- The composite of an operation `c` with the pairs `(1, yᵢ)` has the value of `(c, y)`. -/
theorem preMul_unit {k : ℕ} (c : C.ops k) (y : Fin k → X) :
    preMul ev c (fun i => ⟨1, C.one, fun _ => y i⟩) = ev ⟨k, c, y⟩ := by
  show cls ev (C.comp (fun _ => 1) c fun _ => C.one) _ = cls ev c y
  rw [C.comp_one, cls_relabel hπ]
  congr 1
  funext l
  simp only [Function.comp_apply, Equiv.trans_apply, Equiv.sigmaUnique_symm_apply,
    Equiv.symm_apply_apply]

/-- An inner relabelling in one member of the family does not change the value at the
composite. -/
theorem preMul_update_relabel {k : ℕ} (c : C.ops k) (P : Fin k → Σ j, C.ops j × (Fin j → X))
    (i : Fin k) {m n : ℕ} (e : Fin m ≃ Fin n) (d : C.ops m) (y : Fin n → X) :
    preMul ev c (Function.update P i ⟨n, C.relabel e d, y⟩) =
      preMul ev c (Function.update P i ⟨m, d, y ∘ e⟩) :=
  (preMul_congr hπ c _ _ (relStep_update P i _ _ ⟨e, rfl, rfl⟩)).symm

variable {x₀ : X}
  (hσ : ∀ (j : ℕ) (i : Fin (j + 1)) (c : C.ops (j + 1)) (y : Fin j → X),
    ev ⟨j, C.degeneracy i c, y⟩ = ev ⟨j + 1, c, Fin.insertNth i x₀ y⟩)

include hσ

/-- A pair with the entry `x₀` at the index `q` has the value of the pair
`(γ(c; 1, …, ∗, …, 1), y')`, with `∗` at the index `q` and `y'` the other entries. -/
theorem cls_delete {n : ℕ} (c : C.ops n) (y : Fin n → X) (q : Fin n) (hq : y q = x₀) :
    cls ev c y =
      cls ev (degen (fun l => decide (l = q)) c) fun m => y (finSigmaFinEquiv.symm m).1 := by
  cases n with
  | zero => exact q.elim0
  | succ j =>
    have hy : y = Fin.insertNth q x₀ (Fin.removeNth q y) := by
      rw [← hq, Fin.insertNth_self_removeNth]
    conv_lhs => rw [hy]
    refine (hσ j q c _).symm.trans ?_
    show cls ev (C.degeneracy q c) _ = _
    rw [degeneracy_eq, cls_relabel hπ]
    congr 1
    funext m
    simp only [Function.comp_apply, degen_fst]
    rfl

/-- Deleting an entry `x₀` of one member of the family does not change the value at the
composite. -/
theorem preMul_delete {k : ℕ} (c : C.ops k) (P : Fin k → Σ j, C.ops j × (Fin j → X))
    (i₀ : Fin k) (a : Σ j, C.ops j × (Fin j → X)) (hP : P i₀ = a) (q : Fin a.1)
    (hq : a.2.2 q = x₀) :
    preMul ev c P = preMul ev c (Function.update P i₀
      ⟨_, degen (fun l => decide (l = q)) a.2.1, fun m => a.2.2 (finSigmaFinEquiv.symm m).1⟩) := by
  subst hP
  have hY : (fun m => (P (finSigmaFinEquiv.symm m).1).2.2 (finSigmaFinEquiv.symm m).2)
      (finSigmaFinEquiv (n := fun i => (P i).1) ⟨i₀, q⟩) = x₀ :=
    (sig_congr (js := fun i => (P i).1) (fun i => (P i).2.2)
      (Equiv.symm_apply_apply finSigmaFinEquiv ⟨i₀, q⟩)).trans hq
  unfold preMul
  refine (cls_delete hπ hσ (C.comp (fun i => (P i).1) c fun i => (P i).2.1)
    (fun m => (P (finSigmaFinEquiv.symm m).1).2.2 (finSigmaFinEquiv.symm m).2)
    (finSigmaFinEquiv (n := fun i => (P i).1) ⟨i₀, q⟩) hY).trans ?_
  refine (cls_comp_comp hπ _ _ c _ _ _).trans ?_
  refine preMul_congr hπ c (fun i => ⟨_, _, fun r => _⟩) _ fun i => ?_
  refine (RelStep.of_eq (b := ⟨_, degen (fun l => decide (finSigmaFinEquiv
      (n := fun i => (P i).1) ⟨i, l⟩ = finSigmaFinEquiv ⟨i₀, q⟩)) (P i).2.1,
      fun r => (P i).2.2 (finSigmaFinEquiv.symm r).1⟩)
    (by
      refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (funext fun r => ?_)))
      exact delete_tuple P (fun m => cond (decide (m = finSigmaFinEquiv ⟨i₀, q⟩)) 0 1) i r)).trans
    ?_
  by_cases hi : i = i₀
  · subst hi
    rw [Function.update_self]
    refine degen_relStep _ _ (funext fun l => ?_) _ _
    simp only [EmbeddingLike.apply_eq_iff_eq, Sigma.mk.injEq, heq_eq_eq, true_and]
  · rw [Function.update_of_ne hi]
    refine (degen_relStep _ (fun _ => false) (funext fun l => ?_) _ _).trans
      (degen_false_relStep _ _)
    simp only [EmbeddingLike.apply_eq_iff_eq, Sigma.mk.injEq, hi, false_and, decide_false]

/-- Replacing a member `(σ_q d, y)` of the family by `(d, s_q y)` does not change the value at
the composite. -/
theorem preMul_update_degeneracy {k : ℕ} (c : C.ops k)
    (P : Fin k → Σ j, C.ops j × (Fin j → X)) (i : Fin k) {j : ℕ} (q : Fin (j + 1))
    (d : C.ops (j + 1)) (y : Fin j → X) :
    preMul ev c (Function.update P i ⟨j, C.degeneracy q d, y⟩) =
      preMul ev c (Function.update P i ⟨j + 1, d, Fin.insertNth q x₀ y⟩) := by
  rw [preMul_delete hπ hσ c (Function.update P i ⟨j + 1, d, Fin.insertNth q x₀ y⟩) i _
    (Function.update_self _ _ _) q (Fin.insertNth_apply_same (α := fun _ => X) q x₀ y),
    Function.update_idem]
  refine (preMul_congr hπ c _ _ (relStep_update P i _ _
    ⟨finCongr (sum_arity_pointOrUnit q), degeneracy_eq q d, ?_⟩)).symm
  funext m
  simp only [Function.comp_apply, degen_fst, Fin.insertNth_apply_succAbove]

end Relabel

end ClassMap

end Operad
