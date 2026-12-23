/-
Operators on sequences of intervals, acting beside further intervals.
-/
import Canon.ChainFactorization.CalabiYau.Extended
import Mathlib.Tactic.SplitIfs

/-!
# Operators beside intervals

A disc of an extended Calabi–Yau category acts beside any intervals, naturally in these and
compatibly with the comparison maps.  Composites of discs have the same properties, and two
operators that commute by the Koszul rule go on doing so after composition.  All that is needed
about permutations is that two of them are equal when they move every position to the same place.

## Main definitions

* `ChainFactorization.IntervalFunctor.Operator`: such families of maps.
* `ChainFactorization.IntervalFunctor.Operator.Commute`: the Koszul rule for two of them.

## Main results

* `ChainFactorization.IntervalFunctor.Operator.Commute.comp_left`, `comp_right`, `symm`: the
  rule passes to composites and is symmetric.
-/

universe w u v

open scoped TensorProduct

namespace ChainFactorization

variable {Λ : Type u}

namespace IntervalPerm

variable {α α' β β' γ : List (Λ × Λ)}

/-- Permutations moving every position to the same place are equal. -/
theorem ext_val {σ τ : IntervalPerm α β} (h : ∀ i, (σ.equiv i : ℕ) = τ.equiv i) : σ = τ :=
  IntervalPerm.ext (Equiv.ext fun i => Fin.ext (h i))

/-- The identity along an equality keeps positions. -/
theorem val_ofEq (h : α = β) (i : Fin α.length) : ((ofEq h).equiv i : ℕ) = i := rfl

/-- The identity keeps positions. -/
theorem val_refl (i : Fin α.length) : (((refl α).equiv i : Fin α.length) : ℕ) = i := rfl

/-- The positions under a composite. -/
theorem val_trans (σ : IntervalPerm α β) (τ : IntervalPerm β γ) (i : Fin α.length) :
    ((σ.trans τ).equiv i : ℕ) = τ.equiv (σ.equiv i) := rfl

/-- The positions under an exchange. -/
theorem val_swap (i : Fin (α ++ β).length) :
    ((swap α β).equiv i : ℕ) = if (i : ℕ) < α.length then β.length + i else i - α.length := by
  obtain ⟨s, rfl⟩ := (appendEquiv α β).symm.surjective i
  cases s <;> simp [swap, appendEquiv, finSumFinEquiv]

/-- The positions under two permutations side by side. -/
theorem val_append (σ : IntervalPerm α α') (τ : IntervalPerm β β') (i : Fin (α ++ β).length) :
    ((σ.append τ).equiv i : ℕ) =
      if h : (i : ℕ) < α.length then (σ.equiv ⟨i, h⟩ : ℕ)
      else α'.length + τ.equiv ⟨i - α.length, by
        have := i.isLt; simp only [List.length_append] at this; omega⟩ := by
  obtain ⟨s, rfl⟩ := (appendEquiv α β).symm.surjective i
  cases s <;> simp [append, appendEquiv, finSumFinEquiv]

/-- The positions under the exchange of the last two of three sequences. -/
theorem val_swapLast (i : Fin ((α ++ β) ++ γ).length) :
    ((swapLast α β γ).equiv i : ℕ) =
      if (i : ℕ) < α.length then (i : ℕ)
      else if (i : ℕ) < α.length + β.length then γ.length + i
      else i - β.length := by
  simp only [swapLast, val_trans, val_ofEq, val_append]
  split_ifs <;> simp only [val_refl, val_swap] at * <;> (try split_ifs) <;> omega

/-- A position of the first sequence in a concatenation. -/
def inl (a : Fin α.length) : Fin (α ++ β).length := (appendEquiv α β).symm (Sum.inl a)

/-- A position of the second sequence in a concatenation. -/
def inr (b : Fin β.length) : Fin (α ++ β).length := (appendEquiv α β).symm (Sum.inr b)

/-- Every position of a concatenation is of one of the two kinds. -/
theorem forall_append {P : Fin (α ++ β).length → Prop} :
    (∀ i, P i) ↔ (∀ a, P (inl a)) ∧ ∀ b, P (inr b) :=
  ⟨fun h => ⟨fun _ => h _, fun _ => h _⟩, fun h i => by
    obtain ⟨s, rfl⟩ := (appendEquiv α β).symm.surjective i
    cases s <;> [exact h.1 _; exact h.2 _]⟩

@[simp] theorem val_inl (a : Fin α.length) : ((inl a : Fin (α ++ β).length) : ℕ) = a := by
  simp [inl, appendEquiv, finSumFinEquiv]

@[simp] theorem val_inr (b : Fin β.length) :
    ((inr b : Fin (α ++ β).length) : ℕ) = α.length + b := by
  simp [inr, appendEquiv, finSumFinEquiv]

@[simp] theorem append_inl (σ : IntervalPerm α α') (τ : IntervalPerm β β') (a : Fin α.length) :
    (σ.append τ).equiv (inl a) = inl (σ.equiv a) := by simp [append, inl]

@[simp] theorem append_inr (σ : IntervalPerm α α') (τ : IntervalPerm β β') (b : Fin β.length) :
    (σ.append τ).equiv (inr b) = inr (τ.equiv b) := by simp [append, inr]

@[simp] theorem swap_inl (a : Fin α.length) : (swap α β).equiv (inl a) = inr a := by
  simp [swap, inl, inr]

@[simp] theorem swap_inr (b : Fin β.length) : (swap α β).equiv (inr b) = inl b := by
  simp [swap, inl, inr]

@[simp] theorem swapLast_inl_inl (a : Fin α.length) :
    (swapLast α β γ).equiv (inl (inl a)) = inl (inl a) := by
  apply Fin.ext
  simp [val_swapLast]

@[simp] theorem swapLast_inl_inr (b : Fin β.length) :
    (swapLast α β γ).equiv (inl (inr b)) = inr b := by
  apply Fin.ext
  simp [val_swapLast]; omega

@[simp] theorem swapLast_inr (c : Fin γ.length) :
    (swapLast α β γ).equiv (inr c) = inl (inr c) := by
  apply Fin.ext
  simp only [val_swapLast, val_inr, val_inl, List.length_append]
  split_ifs <;> omega

@[simp] theorem assoc_inl_inl (a : Fin α.length) :
    (ofEq (List.append_assoc α β γ)).equiv (inl (inl a)) = inl a := by
  apply Fin.ext
  simp [val_ofEq]

@[simp] theorem assoc_inl_inr (b : Fin β.length) :
    (ofEq (List.append_assoc α β γ)).equiv (inl (inr b)) = inr (inl b) := by
  apply Fin.ext
  simp [val_ofEq]

@[simp] theorem assoc_inr (c : Fin γ.length) :
    (ofEq (List.append_assoc α β γ)).equiv (inr c) = inr (inr c) := by
  apply Fin.ext
  simp [val_ofEq]; omega

@[simp] theorem assoc_symm_inl (a : Fin α.length) :
    (ofEq (List.append_assoc α β γ).symm).equiv (inl a) = inl (inl a) := by
  apply Fin.ext
  simp [val_ofEq]

@[simp] theorem assoc_symm_inr_inl (b : Fin β.length) :
    (ofEq (List.append_assoc α β γ).symm).equiv (inr (inl b)) = inl (inr b) := by
  apply Fin.ext
  simp [val_ofEq]

@[simp] theorem assoc_symm_inr_inr (c : Fin γ.length) :
    (ofEq (List.append_assoc α β γ).symm).equiv (inr (inr c)) = inr c := by
  apply Fin.ext
  simp [val_ofEq]; omega

@[simp] theorem refl_equiv (a : Fin α.length) : (refl α).equiv a = a := rfl

@[simp] theorem trans_equiv (σ : IntervalPerm α β) (τ : IntervalPerm β γ) (a : Fin α.length) :
    (σ.trans τ).equiv a = τ.equiv (σ.equiv a) := rfl

/-- Exchanging twice changes nothing. -/
theorem swapLast_trans_self (α β γ : List (Λ × Λ)) :
    (swapLast α β γ).trans (swapLast α γ β) = refl _ := by
  refine IntervalPerm.ext (Equiv.ext ?_)
  simp [forall_append]

/-- An exchange beside intervals, done twice, changes nothing. -/
theorem append_swap_trans_swap (α β γ : List (Λ × Λ)) :
    ((refl α).append (swap β γ)).trans ((refl α).append (swap γ β)) = refl _ := by
  refine IntervalPerm.ext (Equiv.ext ?_)
  simp [forall_append]

/-- An equality beside intervals and its inverse cancel. -/
theorem append_ofEq_trans (h : α = α') (β : List (Λ × Λ)) :
    ((ofEq h).append (refl β)).trans ((ofEq h.symm).append (refl β)) = refl _ := by
  subst h
  exact IntervalPerm.ext (Equiv.ext (forall_append.2
    ⟨fun a => by simp [ofEq], fun b => by simp [ofEq]⟩))

end IntervalPerm

namespace IntervalFunctor

variable {K : Type w} [CommRing K] (Φ : IntervalFunctor.{w, u, v} K Λ)

/-- A family of maps of degree `p` from the intervals `A` to the intervals `B` beside any others,
natural in those and compatible with the comparison maps. -/
structure Operator (A B : List (Λ × Λ)) (p : ℤ) where
  /-- The map beside `α`. -/
  app : ∀ α, Φ.obj (α ++ A) →ₗ[K] Φ.obj (α ++ B)
  app_mem : ∀ {α} {q : ℤ} {x : Φ.obj (α ++ A)},
    x ∈ Φ.deg (α ++ A) q → app α x ∈ Φ.deg (α ++ B) (q + p)
  app_perm : ∀ {α β} (σ : IntervalPerm α β) (x : Φ.obj (α ++ A)),
    Φ.perm (σ.append (IntervalPerm.refl B)) (app α x) =
      app β (Φ.perm (σ.append (IntervalPerm.refl A)) x)
  app_comparison : ∀ (γ α) {q : ℤ} {x : Φ.obj γ} (y : Φ.obj (α ++ A)), x ∈ Φ.deg γ q →
    Φ.comparison γ (α ++ B) (x ⊗ₜ app α y) =
      (q * p).negOnePow • Φ.perm (IntervalPerm.ofEq (List.append_assoc γ α B))
        (app (γ ++ α) (Φ.perm (IntervalPerm.ofEq (List.append_assoc γ α A).symm)
          (Φ.comparison γ (α ++ A) (x ⊗ₜ y))))

namespace Operator

variable {Φ} {A B C A' B' C' : List (Λ × Λ)} {p q r : ℤ}

/-- Two applications of an operator differ by a reordering of what stands beside it. -/
theorem app_congr (f : Φ.Operator A B p) {γ γ' X Y : List (Λ × Λ)} (σ : IntervalPerm γ γ')
    {P : IntervalPerm (γ ++ B) Y} {Q : IntervalPerm X (γ ++ A)}
    {P' : IntervalPerm (γ' ++ B) Y} {Q' : IntervalPerm X (γ' ++ A)}
    (hP : (σ.append (IntervalPerm.refl B)).trans P' = P)
    (hQ : Q.trans (σ.append (IntervalPerm.refl A)) = Q') (x : Φ.obj X) :
    Φ.perm P (f.app γ (Φ.perm Q x)) = Φ.perm P' (f.app γ' (Φ.perm Q' x)) := by
  rw [← hP, ← hQ, Φ.perm_trans, Φ.perm_trans, f.app_perm]

/-- Comparison after a permutation in the second factor. -/
theorem comparison_perm_right {α β γ : List (Λ × Λ)} (τ : IntervalPerm α β) (x : Φ.obj γ)
    (y : Φ.obj α) : Φ.comparison γ β (x ⊗ₜ Φ.perm τ y) =
      Φ.perm ((IntervalPerm.refl γ).append τ) (Φ.comparison γ α (x ⊗ₜ y)) := by
  rw [← Φ.comparison_perm, Φ.perm_refl]

/-- An operator beside intervals on both sides. -/
def between (f : Φ.Operator A B p) (α β : List (Λ × Λ)) :
    Φ.obj ((α ++ A) ++ β) →ₗ[K] Φ.obj ((α ++ B) ++ β) :=
  Φ.perm (IntervalPerm.swapLast α β B) ∘ₗ f.app (α ++ β) ∘ₗ
    Φ.perm (IntervalPerm.swapLast α A β)

/-- `between` keeps track of degrees. -/
theorem between_mem (f : Φ.Operator A B p) {α β : List (Λ × Λ)} {x : Φ.obj ((α ++ A) ++ β)}
    (hx : x ∈ Φ.deg _ q) : f.between α β x ∈ Φ.deg _ (q + p) :=
  Φ.perm_mem _ (f.app_mem (Φ.perm_mem _ hx))

/-- First `f`, then `g`. -/
def comp (f : Φ.Operator A B p) (g : Φ.Operator B C q) : Φ.Operator A C (p + q) where
  app α := g.app α ∘ₗ f.app α
  app_mem hx := by
    rw [← add_assoc]
    exact g.app_mem (f.app_mem hx)
  app_perm σ x := by
    simp only [LinearMap.comp_apply, g.app_perm, f.app_perm]
  app_comparison γ α {s x} y hx := by
    simp only [LinearMap.comp_apply, g.app_comparison γ α _ hx, f.app_comparison γ α _ hx,
      LinearMap.map_smul_of_tower, smul_smul]
    rw [mul_add, Int.negOnePow_add, mul_comm (s * p).negOnePow]
    congr 2
    rw [← Φ.perm_trans, show (IntervalPerm.ofEq (List.append_assoc γ α B)).trans
      (IntervalPerm.ofEq (List.append_assoc γ α B).symm) = IntervalPerm.refl _ from
        IntervalPerm.ext_val fun _ => rfl, Φ.perm_refl]

/-- The composite beside intervals on both sides. -/
theorem between_comp (f : Φ.Operator A B p) (g : Φ.Operator B C q) (α β : List (Λ × Λ))
    (x : Φ.obj ((α ++ A) ++ β)) :
    (f.comp g).between α β x = g.between α β (f.between α β x) := by
  simp only [between, comp, LinearMap.comp_apply]
  rw [← Φ.perm_trans (IntervalPerm.swapLast α β B),
    IntervalPerm.swapLast_trans_self, Φ.perm_refl]

/-- An operator with the intervals `E` carried along after it. -/
def whisker (f : Φ.Operator A B p) (E : List (Λ × Λ)) : Φ.Operator (A ++ E) (B ++ E) p where
  app α := Φ.perm (IntervalPerm.ofEq (List.append_assoc α B E)) ∘ₗ f.between α E ∘ₗ
    Φ.perm (IntervalPerm.ofEq (List.append_assoc α A E).symm)
  app_mem hx := Φ.perm_mem _ (f.between_mem (Φ.perm_mem _ hx))
  app_perm {α β} σ x := by
    simp only [between, LinearMap.comp_apply, ← Φ.perm_trans]
    refine f.app_congr (σ.append (IntervalPerm.refl E)) ?_ ?_ x
    · refine IntervalPerm.ext (Equiv.ext ?_)
      simp [-List.cons_append, -List.singleton_append, IntervalPerm.forall_append]
    · refine IntervalPerm.ext (Equiv.ext ?_)
      simp [-List.cons_append, -List.singleton_append, IntervalPerm.forall_append]
  app_comparison γ α {s x} y hx := by
    simp only [between, LinearMap.comp_apply, ← Φ.perm_trans, comparison_perm_right,
      f.app_comparison γ _ _ hx, LinearMap.map_smul_of_tower]
    congr 1
    refine f.app_congr (IntervalPerm.ofEq (List.append_assoc γ α E).symm) ?_ ?_ _
    · refine IntervalPerm.ext (Equiv.ext ?_)
      simp [-List.cons_append, -List.singleton_append, IntervalPerm.forall_append]
    · refine IntervalPerm.ext (Equiv.ext ?_)
      simp [-List.cons_append, -List.singleton_append, IntervalPerm.forall_append]

/-- Two operators commute by the Koszul rule on disjoint intervals. -/
def Commute (f : Φ.Operator A B p) (g : Φ.Operator A' B' q) : Prop :=
  ∀ (α) (x : Φ.obj ((α ++ A) ++ A')),
    g.app (α ++ B) (f.between α A' x) =
      (p * q).negOnePow • f.between α B' (g.app (α ++ A) x)

/-- Commutation passes to composites on the left. -/
theorem Commute.comp_left {f : Φ.Operator A B p} {f' : Φ.Operator B C r}
    {g : Φ.Operator A' B' q} (h : f.Commute g) (h' : f'.Commute g) : (f.comp f').Commute g := by
  intro α x
  rw [between_comp, between_comp, h', h, LinearMap.map_smul_of_tower, smul_smul,
    ← Int.negOnePow_add]
  congr 2
  ring

/-- Commutation passes to composites on the right. -/
theorem Commute.comp_right {f : Φ.Operator A B p} {g : Φ.Operator A' B' q}
    {g' : Φ.Operator B' C' r} (h : f.Commute g) (h' : f.Commute g') :
    f.Commute (g.comp g') := by
  intro α x
  simp only [comp, LinearMap.comp_apply]
  rw [h, LinearMap.map_smul_of_tower, h', smul_smul, ← Int.negOnePow_add]
  congr 2
  ring

/-- The Koszul rule is symmetric. -/
theorem Commute.symm {f : Φ.Operator A B p} {g : Φ.Operator A' B' q} (h : f.Commute g) :
    g.Commute f := by
  intro α x
  have H := h α (Φ.perm (IntervalPerm.swapLast α A' A) x)
  have inv : ∀ {U V : List (Λ × Λ)} (y : Φ.obj ((α ++ U) ++ V)),
      Φ.perm (IntervalPerm.swapLast α V U) (Φ.perm (IntervalPerm.swapLast α U V) y) = y := by
    intro U V y
    rw [← Φ.perm_trans, IntervalPerm.swapLast_trans_self, Φ.perm_refl]
  simp only [between, LinearMap.comp_apply, inv] at H ⊢
  -- `H : g (swap (f x)) = sign • swap (f (swap (g (swap x))))`
  have H' := congrArg (Φ.perm (IntervalPerm.swapLast α B B')) H
  rw [LinearMap.map_smul_of_tower, inv] at H'
  rw [H', smul_smul, mul_comm q p, ← Int.negOnePow_add, Int.negOnePow_even _ ⟨p * q, rfl⟩,
    one_smul]

/-- Commutation with an operator that carries intervals along. -/
theorem Commute.whisker {f : Φ.Operator A B p} {g : Φ.Operator A' B' q} (h : f.Commute g)
    (E : List (Λ × Λ)) : (f.whisker E).Commute g := by
  intro α x
  have H := h (α ++ E) (Φ.perm (((IntervalPerm.ofEq (List.append_assoc α A E).symm).trans
      (IntervalPerm.swapLast α A E)).append (IntervalPerm.refl A')) x)
  simp only [Operator.between, Operator.whisker, LinearMap.comp_apply, ← Φ.perm_trans] at H ⊢
  have nat : ∀ {δ δ' : List (Λ × Λ)} (σ : IntervalPerm δ δ') (y : Φ.obj (δ ++ A')),
      g.app δ' (Φ.perm (σ.append (IntervalPerm.refl A')) y) =
        Φ.perm (σ.append (IntervalPerm.refl B')) (g.app δ y) := fun σ y => (g.app_perm σ y).symm
  rw [nat, ← Φ.perm_trans] at H
  have H' := congrArg (Φ.perm (((IntervalPerm.swapLast α E B).trans
    (IntervalPerm.ofEq (List.append_assoc α B E))).append (IntervalPerm.refl B'))) H
  rw [g.app_perm, ← Φ.perm_trans, LinearMap.map_smul_of_tower, ← Φ.perm_trans] at H'
  refine Eq.trans ?_ (H'.trans ?_)
  · congr 1
    refine f.app_congr (((IntervalPerm.ofEq (List.append_assoc α A' E)).trans
      ((IntervalPerm.refl α).append (IntervalPerm.swap A' E))).trans
        (IntervalPerm.ofEq (List.append_assoc α E A').symm)) ?_ ?_ x
    · refine IntervalPerm.ext (Equiv.ext ?_)
      simp [-List.cons_append, -List.singleton_append, IntervalPerm.forall_append]
    · refine IntervalPerm.ext (Equiv.ext ?_)
      simp [-List.cons_append, -List.singleton_append, IntervalPerm.forall_append]
  · congr 1
    refine f.app_congr (((IntervalPerm.ofEq (List.append_assoc α E B')).trans
      ((IntervalPerm.refl α).append (IntervalPerm.swap E B'))).trans
        (IntervalPerm.ofEq (List.append_assoc α B' E).symm)) ?_ ?_ _
    · refine IntervalPerm.ext (Equiv.ext ?_)
      simp [-List.cons_append, -List.singleton_append, IntervalPerm.forall_append]
    · refine IntervalPerm.ext (Equiv.ext ?_)
      simp [-List.cons_append, -List.singleton_append, IntervalPerm.forall_append]

/-- Reorder what an operator takes in. -/
def precomp (f : Φ.Operator A B p) (σ : IntervalPerm A' A) : Φ.Operator A' B p where
  app α := f.app α ∘ₗ Φ.perm ((IntervalPerm.refl α).append σ)
  app_mem hx := f.app_mem (Φ.perm_mem _ hx)
  app_perm {α β} τ x := by
    simp only [LinearMap.comp_apply, f.app_perm, ← Φ.perm_trans]
    congr 3
    refine IntervalPerm.ext (Equiv.ext ?_)
    simp [-List.cons_append, -List.singleton_append, IntervalPerm.forall_append]
  app_comparison γ α {s x} y hx := by
    simp only [LinearMap.comp_apply, f.app_comparison γ α _ hx, comparison_perm_right,
      ← Φ.perm_trans]
    congr 5
    refine IntervalPerm.ext (Equiv.ext ?_)
    simp [-List.cons_append, -List.singleton_append, IntervalPerm.forall_append]

end Operator

end IntervalFunctor

end ChainFactorization
