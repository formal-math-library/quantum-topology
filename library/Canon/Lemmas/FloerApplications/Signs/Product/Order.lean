/-
Borders with their unknowns and equations in another order.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra
import Canon.Lemmas.InstantonFloer.FramingChain
import Mathlib.Data.List.Sort

/-!
# The order of unknowns and equations

Two borders that differ by the order of their unknowns and of their equations have the product of
the signs of the two permutations as relative sign.  Joining borders respects this relation, so
it can be followed through lists of borders that are not framings one by one.

## Main definitions

* `FarFloer.Signs.placeSign`: the sign of a bijection of places.
* `FarFloer.Signs.IsReordered`: the relation, with its sign.

## Main results

* `FarFloer.Signs.IsReordered.relSign_eq`: the relative sign.
* `FarFloer.Signs.IsReordered.append`: joined borders.
* `FarFloer.Signs.isReordered_append_comm`, `FarFloer.Signs.isReordered_append_assoc`: the laws of
  joining.
-/

open SingularInstanton FloerAnalysis.Orientation

noncomputable section

namespace FarFloer.Signs

/-- The sign of a bijection of places, as a permutation of the first. -/
def placeSign {m m' : ℕ} (σ : Fin m ≃ Fin m') : ℤ :=
  Equiv.Perm.sign (σ.trans (finCongr (Fin.equiv_iff_eq.1 ⟨σ.symm⟩)))

/-- For a permutation it is its sign. -/
theorem placeSign_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) : placeSign σ = Equiv.Perm.sign σ :=
  rfl

/-- Signs of bijections multiply. -/
theorem placeSign_trans {m m' m'' : ℕ} (σ : Fin m ≃ Fin m') (τ : Fin m' ≃ Fin m'') :
    placeSign (σ.trans τ) = placeSign σ * placeSign τ := by
  obtain rfl := Fin.equiv_iff_eq.1 ⟨σ⟩
  obtain rfl := Fin.equiv_iff_eq.1 ⟨τ⟩
  rw [placeSign_perm, placeSign_perm, placeSign_perm, Equiv.Perm.sign_trans, mul_comm]
  push_cast
  rfl

/-- The inverse has the same sign. -/
theorem placeSign_symm {m m' : ℕ} (σ : Fin m ≃ Fin m') : placeSign σ.symm = placeSign σ := by
  obtain rfl := Fin.equiv_iff_eq.1 ⟨σ⟩
  rw [placeSign_perm, placeSign_perm, Equiv.Perm.sign_symm]

/-- Renaming places in their order has the sign one. -/
theorem placeSign_finCongr {m m' : ℕ} (h : m = m') : placeSign (finCongr h) = 1 := by
  subst h
  rw [placeSign_perm]
  exact congrArg _ Equiv.Perm.sign_refl

/-- The bijection of two blocks of places. -/
def blockPlaces {m m' n n' : ℕ} (σ : Fin m ≃ Fin m') (τ : Fin n ≃ Fin n') :
    Fin (m + n) ≃ Fin (m' + n') :=
  finSumFinEquiv.symm.trans ((σ.sumCongr τ).trans finSumFinEquiv)

/-- The first block. -/
theorem blockPlaces_castAdd {m m' n n' : ℕ} (σ : Fin m ≃ Fin m') (τ : Fin n ≃ Fin n') (i : Fin m) :
    blockPlaces σ τ (Fin.castAdd n i) = Fin.castAdd n' (σ i) := by
  simp [blockPlaces]

/-- The second block. -/
theorem blockPlaces_natAdd {m m' n n' : ℕ} (σ : Fin m ≃ Fin m') (τ : Fin n ≃ Fin n') (i : Fin n) :
    blockPlaces σ τ (Fin.natAdd m i) = Fin.natAdd m' (τ i) := by
  simp [blockPlaces]

/-- Its sign is the product. -/
theorem placeSign_blockPlaces {m m' n n' : ℕ} (σ : Fin m ≃ Fin m') (τ : Fin n ≃ Fin n') :
    placeSign (blockPlaces σ τ) = placeSign σ * placeSign τ := by
  obtain rfl := Fin.equiv_iff_eq.1 ⟨σ⟩
  obtain rfl := Fin.equiv_iff_eq.1 ⟨τ⟩
  rw [placeSign_perm, placeSign_perm, placeSign_perm]
  have := Equiv.Perm.sign_permCongr finSumFinEquiv (Equiv.Perm.sumCongr σ τ)
  rw [Equiv.Perm.sign_sumCongr] at this
  exact_mod_cast congrArg (fun z : ℤˣ => (z : ℤ)) this

/-- The sign of exchanging two blocks of places. -/
theorem placeSign_finAddFlip (m n : ℕ) :
    placeSign (finAddFlip : Fin (m + n) ≃ Fin (n + m)) = (-1) ^ (m * n) := by
  rw [← sign_finRotate_pow, placeSign]
  refine congrArg (fun σ => (Equiv.Perm.sign σ : ℤ)) (Equiv.ext fun i => Fin.ext ?_)
  rw [val_finRotate_pow]
  induction i using Fin.addCases with
  | left i =>
    rw [Nat.mod_eq_of_lt (by simp)]
    simp [add_comm]
  | right i =>
    rw [show ((Fin.natAdd m i : Fin (m + n)) : ℕ) + n = m + n + i by simp; omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    simp

variable {U T : Type*}

/-- The border `f` is the border `g` with its unknowns and equations in another order, and `ε` is
the product of the signs of the two changes of order. -/
def IsReordered (f g : Border U T) (ε : ℤ) : Prop :=
  ∃ (σ : Fin f.m ≃ Fin g.m) (π : Fin f.n ≃ Fin g.n), (∀ j, f.ψ j = g.ψ (σ j)) ∧
    (∀ u i, f.Q u i = g.Q u (π i)) ∧ (∀ i j, f.M i j = g.M (π i) (σ j)) ∧
      placeSign π * placeSign σ = ε

namespace IsReordered

variable {f g h f' g' : Border U T} {ε ε' : ℤ}

/-- Every border is itself, with the sign one. -/
theorem refl (f : Border U T) : IsReordered f f 1 :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, by
    rw [placeSign_perm, placeSign_perm]
    simp⟩

/-- Changes of order compose. -/
theorem trans (h₁ : IsReordered f g ε) (h₂ : IsReordered g h ε') : IsReordered f h (ε * ε') := by
  obtain ⟨σ, π, a1, a2, a3, rfl⟩ := h₁
  obtain ⟨σ', π', b1, b2, b3, rfl⟩ := h₂
  refine ⟨σ.trans σ', π.trans π', fun j => (a1 j).trans (b1 _), fun u i => (a2 u i).trans (b2 u _),
    fun i j => (a3 i j).trans (b3 _ _), ?_⟩
  rw [placeSign_trans, placeSign_trans]
  ring

/-- A change of order is undone with its sign. -/
theorem symm (h₁ : IsReordered f g ε) : IsReordered g f ε := by
  obtain ⟨σ, π, a1, a2, a3, rfl⟩ := h₁
  refine ⟨σ.symm, π.symm, fun j => ?_, fun u i => ?_, fun i j => ?_, ?_⟩
  · rw [a1, σ.apply_symm_apply]
  · rw [a2, π.apply_symm_apply]
  · rw [a3, σ.apply_symm_apply, π.apply_symm_apply]
  · rw [placeSign_symm, placeSign_symm]

/-- **The relative sign** of two borders that differ by the order. -/
theorem relSign_eq [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {D : U → T}
    {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
    (hD : IsLinearMap ℝ fun u : U0 => D u) (h : IsReordered f g ε)
    (hg : g.IsFraming D U0 T0 Q0) :
    f.IsFraming D U0 T0 Q0 ∧ relSign D (U0 : Set U) T0 Q0 f g = ε := by
  obtain ⟨σ, π, h1, h2, h3, rfl⟩ := h
  refine ⟨isFraming_reindex σ π h1 h2 h3 hg, ?_⟩
  obtain ⟨m, n, ψ, Q, M⟩ := f
  obtain ⟨m', n', ψ', Q', M'⟩ := g
  obtain rfl : m = m' := Fin.equiv_iff_eq.1 ⟨σ⟩
  obtain rfl : n = n' := Fin.equiv_iff_eq.1 ⟨π⟩
  exact relSign_reindex (f := ⟨m, n, ψ, Q, M⟩) (g := ⟨m, n, ψ', Q', M'⟩) hD rfl rfl σ π h1 h2 h3 hg

/-- Joined borders change their order one by one. -/
theorem append (h : IsReordered f g ε) (h' : IsReordered f' g' ε') :
    IsReordered (f.append f') (g.append g') (ε * ε') := by
  obtain ⟨σ, π, a1, a2, a3, rfl⟩ := h
  obtain ⟨σ', π', b1, b2, b3, rfl⟩ := h'
  obtain ⟨m, n, ψ, Q, M⟩ := f
  obtain ⟨k, l, φ, R, N⟩ := g
  obtain ⟨m', n', ψ', Q', M'⟩ := f'
  obtain ⟨k', l', φ', R', N'⟩ := g'
  change ∀ j, ψ j = φ (σ j) at a1
  change ∀ j, ψ' j = φ' (σ' j) at b1
  change ∀ u i, Q u i = R u (π i) at a2
  change ∀ u i, Q' u i = R' u (π' i) at b2
  refine ⟨blockPlaces σ σ', blockPlaces π π', fun j => ?_, fun u i => ?_, fun i j => ?_, ?_⟩
  · change Fin (m + m') at j
    show Fin.append ψ ψ' j = Fin.append φ φ' (blockPlaces σ σ' j)
    induction j using Fin.addCases with
    | left j => simpa [blockPlaces_castAdd] using a1 j
    | right j => simpa [blockPlaces_natAdd] using b1 j
  · change Fin (n + n') at i
    show Fin.append (Q u) (Q' u) i = Fin.append (R u) (R' u) (blockPlaces π π' i)
    induction i using Fin.addCases with
    | left i => simpa [blockPlaces_castAdd] using a2 u i
    | right i => simpa [blockPlaces_natAdd] using b2 u i
  · change Fin (n + n') at i
    change Fin (m + m') at j
    show Fin.addCases (motive := fun _ => ℝ)
        (fun i₁ : Fin n => Fin.addCases (motive := fun _ => ℝ) (M i₁) (0 : Fin m' → ℝ) j)
        (fun i₂ => Fin.addCases (motive := fun _ => ℝ) (0 : Fin m → ℝ) (M' i₂) j) i =
      Fin.addCases (motive := fun _ => ℝ)
        (fun i₁ : Fin l => Fin.addCases (motive := fun _ => ℝ) (N i₁) (0 : Fin k' → ℝ)
          (blockPlaces σ σ' j))
        (fun i₂ => Fin.addCases (motive := fun _ => ℝ) (0 : Fin k → ℝ) (N' i₂)
          (blockPlaces σ σ' j)) (blockPlaces π π' i)
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [blockPlaces_castAdd, blockPlaces_natAdd, Fin.addCases_left, Fin.addCases_right,
        Pi.zero_apply]
    exacts [a3 _ _, b3 _ _]
  · refine (congrArg₂ (· * ·) (placeSign_blockPlaces π π') (placeSign_blockPlaces σ σ')).trans ?_
    ring

end IsReordered

/-- **Exchanging two borders** multiplies the signs of exchanging their unknowns and their
equations. -/
theorem isReordered_append_comm (f g : Border U T) :
    IsReordered (f.append g) (g.append f) ((-1) ^ (f.m * g.m + f.n * g.n)) := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  obtain ⟨m', n', ψ', Q', M'⟩ := g
  refine ⟨finAddFlip, finAddFlip, fun j => ?_, fun u i => ?_, fun i j => ?_, ?_⟩
  · change Fin (m + m') at j
    show Fin.append ψ ψ' j = Fin.append ψ' ψ (finAddFlip j)
    induction j using Fin.addCases <;> simp
  · change Fin (n + n') at i
    show Fin.append (Q u) (Q' u) i = Fin.append (Q' u) (Q u) (finAddFlip i)
    induction i using Fin.addCases <;> simp
  · change Fin (n + n') at i
    change Fin (m + m') at j
    show Fin.addCases (motive := fun _ => ℝ)
        (fun i₁ : Fin n => Fin.addCases (motive := fun _ => ℝ) (M i₁) (0 : Fin m' → ℝ) j)
        (fun i₂ => Fin.addCases (motive := fun _ => ℝ) (0 : Fin m → ℝ) (M' i₂) j) i =
      Fin.addCases (motive := fun _ => ℝ)
        (fun i₁ : Fin n' => Fin.addCases (motive := fun _ => ℝ) (M' i₁) (0 : Fin m → ℝ)
          (finAddFlip j))
        (fun i₂ => Fin.addCases (motive := fun _ => ℝ) (0 : Fin m' → ℝ) (M i₂) (finAddFlip j))
        (finAddFlip i)
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp
  · show placeSign (finAddFlip : Fin (n + n') ≃ Fin (n' + n)) *
      placeSign (finAddFlip : Fin (m + m') ≃ Fin (m' + m)) = (-1) ^ (m * m' + n * n')
    rw [placeSign_finAddFlip, placeSign_finAddFlip, pow_add, mul_comm]

/-- Bracketing does not change the order. -/
theorem isReordered_append_assoc (f g h : Border U T) :
    IsReordered ((f.append g).append h) (f.append (g.append h)) 1 := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  obtain ⟨m', n', ψ', Q', M'⟩ := g
  obtain ⟨m'', n'', ψ'', Q'', M''⟩ := h
  have e1 : ∀ {k k' k'' : ℕ} (i : Fin k), finCongr (add_assoc k k' k'')
      (Fin.castAdd k'' (Fin.castAdd k' i)) = Fin.castAdd (k' + k'') i := fun i => Fin.ext rfl
  have e2 : ∀ {k k' k'' : ℕ} (i : Fin k'), finCongr (add_assoc k k' k'')
      (Fin.castAdd k'' (Fin.natAdd k i)) = Fin.natAdd k (Fin.castAdd k'' i) := fun i => Fin.ext rfl
  have e3 : ∀ {k k' k'' : ℕ} (i : Fin k''), finCongr (add_assoc k k' k'')
      (Fin.natAdd (k + k') i) = Fin.natAdd k (Fin.natAdd k' i) := fun i =>
    Fin.ext (by simp [add_assoc])
  refine ⟨finCongr (add_assoc m m' m''), finCongr (add_assoc n n' n''), fun j => ?_, fun u i => ?_,
    fun i j => ?_, ?_⟩
  · change Fin (m + m' + m'') at j
    show Fin.append (Fin.append ψ ψ') ψ'' j =
      Fin.append ψ (Fin.append ψ' ψ'') (finCongr (add_assoc m m' m'') j)
    exact congrFun (Fin.append_assoc ψ ψ' ψ'') j
  · change Fin (n + n' + n'') at i
    show Fin.append (Fin.append (Q u) (Q' u)) (Q'' u) i =
      Fin.append (Q u) (Fin.append (Q' u) (Q'' u)) (finCongr (add_assoc n n' n'') i)
    exact congrFun (Fin.append_assoc (Q u) (Q' u) (Q'' u)) i
  · change Fin (n + n' + n'') at i
    change Fin (m + m' + m'') at j
    show Fin.addCases (motive := fun _ => ℝ) (fun i₁ : Fin (n + n') => Fin.addCases
        (motive := fun _ => ℝ) (fun j₁ : Fin (m + m') => Fin.addCases (motive := fun _ => ℝ)
          (fun i' : Fin n => Fin.addCases (motive := fun _ => ℝ) (M i') (0 : Fin m' → ℝ) j₁)
          (fun i' => Fin.addCases (motive := fun _ => ℝ) (0 : Fin m → ℝ) (M' i') j₁) i₁)
        (0 : Fin m'' → ℝ) j)
        (fun i₂ => Fin.addCases (motive := fun _ => ℝ) (0 : Fin (m + m') → ℝ) (M'' i₂) j) i =
      Fin.addCases (motive := fun _ => ℝ) (fun i₁ : Fin n => Fin.addCases (motive := fun _ => ℝ)
        (M i₁) (0 : Fin (m' + m'') → ℝ) (finCongr (add_assoc m m' m'') j))
        (fun i₂ : Fin (n' + n'') => Fin.addCases (motive := fun _ => ℝ) (0 : Fin m → ℝ)
          (fun j₂ : Fin (m' + m'') => Fin.addCases (motive := fun _ => ℝ)
            (fun i' : Fin n' => Fin.addCases (motive := fun _ => ℝ) (M' i') (0 : Fin m'' → ℝ) j₂)
            (fun i' => Fin.addCases (motive := fun _ => ℝ) (0 : Fin m' → ℝ) (M'' i') j₂) i₂)
          (finCongr (add_assoc m m' m'') j)) (finCongr (add_assoc n n' n'') i)
    induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases <;> induction j using Fin.addCases with
      | left j => induction j using Fin.addCases <;> simp only [e1, e2, Fin.addCases_left,
          Fin.addCases_right, Pi.zero_apply]
      | right j => simp only [e1, e2, e3, Fin.addCases_left, Fin.addCases_right, Pi.zero_apply]
    | right i =>
      induction j using Fin.addCases with
      | left j => induction j using Fin.addCases <;> simp only [e1, e2, e3, Fin.addCases_left,
          Fin.addCases_right, Pi.zero_apply]
      | right j => simp only [e3, Fin.addCases_right]
  · show placeSign (finCongr (add_assoc n n' n'')) * placeSign (finCongr (add_assoc m m' m'')) = 1
    rw [placeSign_finCongr, placeSign_finCongr, one_mul]

/-- **Exchanging the last two of three borders.** -/
theorem isReordered_append_swap (f g h : Border U T) :
    IsReordered ((f.append g).append h) ((f.append h).append g)
      ((-1) ^ (g.m * h.m + g.n * h.n)) := by
  have := ((isReordered_append_assoc f g h).trans
    ((IsReordered.refl f).append (isReordered_append_comm g h))).trans
      (isReordered_append_assoc f h g).symm
  simpa using this

section

variable {κ : Type*} (F : κ → Border U T)

/-- Further borders behind keep the change of order. -/
theorem IsReordered.foldl {f g : Border U T} {ε : ℤ} (h : IsReordered f g ε) (L : List κ) :
    IsReordered (L.foldl (fun b e => b.append (F e)) f) (L.foldl (fun b e => b.append (F e)) g)
      ε := by
  induction L generalizing f g with
  | nil => exact h
  | cons e L ih => exact ih (mul_one ε ▸ h.append (.refl (F e)))

/-- A list of borders joined behind `f` one by one or together. -/
theorem isReordered_append_foldl (f g : Border U T) (L : List κ) :
    IsReordered (f.append (L.foldl (fun b e => b.append (F e)) g))
      (L.foldl (fun b e => b.append (F e)) (f.append g)) 1 := by
  induction L generalizing g with
  | nil => exact .refl _
  | cons e L ih =>
    simpa using (ih (g.append (F e))).trans ((isReordered_append_assoc f g (F e)).symm.foldl F L)

/-- A border with evenly many unknowns and equations moves past a list without a sign. -/
theorem isReordered_foldl_append (f g : Border U T) (hm : Even g.m) (hn : Even g.n) (L : List κ) :
    IsReordered ((L.foldl (fun b e => b.append (F e)) f).append g)
      (L.foldl (fun b e => b.append (F e)) (f.append g)) 1 := by
  induction L generalizing f with
  | nil => exact .refl _
  | cons e L ih =>
    have h := isReordered_append_swap f (F e) g
    rw [((hm.mul_left _).add (hn.mul_left _)).neg_one_pow] at h
    simpa using (ih (f.append (F e))).trans (h.foldl F L)

/-- A border with evenly many unknowns and equations may stand anywhere in a list. -/
theorem isReordered_foldl_insert {x : κ} (hm : Even (F x).m) (hn : Even (F x).n) (f : Border U T)
    (L₁ L₂ : List κ) : IsReordered ((L₁ ++ x :: L₂).foldl (fun b e => b.append (F e)) f)
      ((x :: (L₁ ++ L₂)).foldl (fun b e => b.append (F e)) f) 1 := by
  rw [List.foldl_append, List.foldl_cons, List.foldl_cons, List.foldl_append]
  exact (isReordered_foldl_append F f (F x) hm hn L₁).foldl F L₂

end

/-- **A sorted list and an even one** are merged to a sorted list without a sign, for a family of
borders at once. -/
theorem exists_pairwise_isReordered {S κ : Type*} (F : S → κ → Border U T) {r : κ → κ → Prop}
    (hr : ∀ x y, r x y ∨ r y x) (ht : ∀ x y z, r x y → r y z → r x z) {L₁ L₂ : List κ}
    (h₁ : L₁.Pairwise r) (h₂ : ∀ x ∈ L₂, ∀ s, Even (F s x).m ∧ Even (F s x).n) :
    ∃ L : List κ, L.Perm (L₁ ++ L₂) ∧ L.Pairwise r ∧
      ∀ s f, IsReordered (L.foldl (fun b e => b.append (F s e)) f)
        ((L₁ ++ L₂).foldl (fun b e => b.append (F s e)) f) 1 := by
  classical
  have : Std.Total r := ⟨hr⟩
  have : IsTrans κ r := ⟨ht⟩
  induction L₂ with
  | nil => exact ⟨L₁, by simp, h₁, fun s f => by simpa using IsReordered.refl _⟩
  | cons x L₂ ih =>
    obtain ⟨hx, h₂⟩ := List.forall_mem_cons.1 h₂
    obtain ⟨L, hp, hs, hL⟩ := ih h₂
    refine ⟨L.orderedInsert r x, (L.perm_orderedInsert r x).trans ((hp.cons x).trans
      List.perm_middle.symm), hs.orderedInsert x L, fun s f => ?_⟩
    rw [List.orderedInsert_eq_take_drop]
    have h := isReordered_foldl_insert (F s) (hx s).1 (hx s).2 f (L.takeWhile fun b => ¬r x b)
      (L.dropWhile fun b => ¬r x b)
    rw [List.takeWhile_append_dropWhile] at h
    simpa using (h.trans (hL s (f.append (F s x)))).trans
      (isReordered_foldl_insert (F s) (hx s).1 (hx s).2 f L₁ L₂).symm

/-- **Transport between reordered framings.** -/
theorem transportSign_of_isReordered [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
    {D : ℝ → U → T} {U0 : Set U} {T0 : Set T} {Q0 : Set (U → ℝ)} {f₀ f₁ g₀ g₁ : Border U T}
    {s ε₀ ε₁ : ℤ} (h : TransportSign D U0 T0 Q0 f₀ f₁ s) (hs : s ≠ 0)
    (h₀ : IsReordered g₀ f₀ ε₀) (h₁ : IsReordered g₁ f₁ ε₁) :
    TransportSign D U0 T0 Q0 g₀ g₁ (ε₀ * s * ε₁) := by
  obtain ⟨k₀, k₁⟩ := h.isFraming hs
  obtain ⟨hl, hc⟩ := transportSign_iff_framingChain.1 h
  have i0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨⟨E, rfl, -⟩, F, rfl⟩ := hl 0 i0
  have l0 := (hl 0 i0).isLinearMap
  have l1 := (hl 1 i1).isLinearMap
  obtain ⟨hg₀, e₀⟩ := h₀.relSign_eq l0 k₀
  have hg₁ := (h₁.relSign_eq l1 k₁).1
  have k := (hc.change_left l0 hg₀ k₀).change_right l1 hg₁ k₁
  rw [e₀, (h₁.symm.relSign_eq l1 hg₁).2] at k
  exact transportSign_iff_framingChain.2 ⟨hl, k⟩

end FarFloer.Signs

end
