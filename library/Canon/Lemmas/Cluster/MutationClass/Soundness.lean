import Canon.Lemmas.Cluster.MutationClass.Arcs
import Canon.Lemmas.Cluster.MutationFinite.Basic

/-!
# A certified set of quivers is a union of finite mutation classes

If the certificates of all quivers in a trie pass, then every relabelling of each of these
quivers, and of its opposite, has a finite mutation class.
-/

namespace Cluster.MutationClass

/-! ### Relabellings coded by numbers -/

/-- The bits of the mask are the images of the vertices. -/
theorem testBit_mask (τ m b : ℕ) : (mask τ m).testBit b ↔ ∃ a < m, act τ a = b := by
  induction m with
  | zero => simp [mask]
  | succ m ih =>
    have e : mask τ (m + 1) = 2 ^ act τ m ||| mask τ m := by
      show Nat.lor (Nat.shiftLeft 1 (act τ m)) (mask τ m) = _
      rw [show Nat.shiftLeft 1 (act τ m) = 1 <<< act τ m from rfl, Nat.shiftLeft_eq, one_mul]
      rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro (h | ⟨a, ha, h⟩)
      · exact ⟨m, m.lt_succ_self, h⟩
      · exact ⟨a, ha.trans m.lt_succ_self, h⟩
    · rintro ⟨a, ha, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | rfl
      · exact Or.inr ⟨a, ha, h⟩
      · exact Or.inl h

/-- A full mask comes from a permutation of the vertices below `n`. -/
theorem exists_perm_of_mask {τ n : ℕ} (h : (mask τ n).beq ((Nat.shiftLeft 1 n).sub 1) = true) :
    ∃ f : Equiv.Perm (Fin n), ∀ a : Fin n, ((f a : Fin n) : ℕ) = act τ a := by
  have h : mask τ n = 2 ^ n - 1 := by
    rw [Nat.eq_of_beq_eq_true h]
    show 1 <<< n - 1 = _
    rw [Nat.shiftLeft_eq, one_mul]
  have hb : ∀ b, (∃ a < n, act τ a = b) ↔ b < n := fun b => by
    rw [← testBit_mask, h, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  let g : Fin n → Fin n := fun a => ⟨act τ a, (hb _).1 ⟨a, a.2, rfl⟩⟩
  have hs : Function.Surjective g := fun b =>
    let ⟨a, ha, he⟩ := (hb b).2 b.2
    ⟨⟨a, ha⟩, Fin.ext he⟩
  exact ⟨Equiv.ofBijective g ⟨Finite.injective_iff_surjective.2 hs, hs⟩, fun _ => rfl⟩

/-- Relabelling acts on each arc. -/
theorem move_cons (τ : ℕ) (x : Arc) (l : List Arc) :
    move τ (x :: l) = (act τ x.1, act τ x.2.1, x.2.2) :: move τ l := rfl

/-- Relabelled arcs have their ends below `n`. -/
theorem ends_move {n τ : ℕ} (hτ : ∀ a < n, act τ a < n) {l : List Arc} (h : Ends n l) :
    Ends n (move τ l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    intro y hy
    rw [move_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨hτ _ (h x List.mem_cons_self).1, hτ _ (h x List.mem_cons_self).2⟩
    · exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) y hy

/-- An injective relabelling keeps the multiplicities. -/
theorem count_move {m n τ : ℕ} {f : Fin m → Fin n} (hf : Function.Injective f)
    (hτ : ∀ a : Fin m, ((f a : Fin n) : ℕ) = act τ a) {l : List Arc} (h : Ends m l)
    (a b : Fin m) : count (move τ l) (f a) (f b) = count l a b := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨hx1, hx2⟩ := h x List.mem_cons_self
    rw [move_cons, count_cons, count_cons, ih fun z hz => h z (List.mem_cons_of_mem _ hz)]
    have e : ∀ (c : ℕ) (hc : c < m) (d : Fin m), act τ c = (f d : ℕ) ↔ c = d := by
      intro c hc d
      rw [← hτ ⟨c, hc⟩, Fin.val_inj, hf.eq_iff]
      exact ⟨fun he => congrArg Fin.val he, fun he => Fin.ext he⟩
    simp only [e x.1 hx1 a, e x.2.1 hx2 b]

/-- A relabelled list gives the relabelled matrix. -/
theorem toMatrix_move {n τ : ℕ} (f : Equiv.Perm (Fin n))
    (hf : ∀ a : Fin n, ((f a : Fin n) : ℕ) = act τ a) {l : List Arc} (h : Ends n l) :
    toMatrix n (move τ l) = (toMatrix n l).submatrix f.symm f.symm := by
  ext i j
  simp only [toMatrix, Matrix.submatrix_apply, Matrix.of_apply]
  rw [← count_move f.injective hf h, ← count_move f.injective hf h, f.apply_symm_apply, f.apply_symm_apply]

/-- Reversed arcs give the opposite matrix. -/
theorem toMatrix_rev (n : ℕ) (l : List Arc) : toMatrix n (rev l) = -toMatrix n l := by
  ext i j
  simp [toMatrix, count_rev]

/-! ### The tests -/

/-- Forced evaluation does not change the value. -/
theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by cases x <;> rfl

/-- A successful comparison gives the matrix up to relabelling and sign. -/
theorem checkImage_sound {n : ℕ} {P D Q : List Arc} {σ τ : ℕ} (hP : Ends n P) (hD : Ends n D)
    (hQ : Ends n Q) (ht : total P + total D + total Q < 1024)
    (h : checkImage n (weight n P) (weight n (rev P)) D σ τ Q = true) :
    ∃ f : Equiv.Perm (Fin n), toMatrix n (P ++ D) = (toMatrix n Q).submatrix f f ∨
      toMatrix n (P ++ D) = -(toMatrix n Q).submatrix f f := by
  rw [checkImage, Bool.and_eq_true] at h
  obtain ⟨f, hf⟩ := exists_perm_of_mask h.1
  have hτ : ∀ a < n, act τ a < n := fun a ha => hf ⟨a, ha⟩ ▸ (f ⟨a, ha⟩).2
  have hQ' := ends_move hτ hQ
  refine ⟨f.symm, ?_⟩
  have h2 := h.2
  cases hσ : σ.beq 0 with
  | true =>
    rw [hσ, cond_true] at h2
    left
    rw [← toMatrix_move f hf hQ]
    exact toMatrix_append_eq hP hD hQ' (by rw [total_move]; exact ht) (Nat.eq_of_beq_eq_true h2)
  | false =>
    rw [hσ, cond_false] at h2
    right
    rw [← toMatrix_move f hf hQ, ← toMatrix_rev]
    refine toMatrix_append_eq hP hD hQ'.rev (by rw [total_rev, total_move]; exact ht) ?_
    have e : rev (rev (move τ Q)) = move τ Q := by
      generalize move τ Q = l
      induction l with
      | nil => rfl
      | cons x l ih => rw [rev_cons, rev_cons, ih]
    rw [e]
    exact Nat.eq_of_beq_eq_true h2

/-- A successful test finds no arc from `b` to `a`. -/
theorem noArc_sound {b a : ℕ} {l : List Arc} (h : noArc b a l = true) : count l b a = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have h : (!(x.1.beq b && x.2.1.beq a) && noArc b a l) = true := h
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at h
    rw [count_cons, ih h.2, if_neg]
    rintro ⟨h1, h2⟩
    simp [h1, h2] at h

/-- The properties checked by `wellFormed`. -/
theorem wellFormed_sound {n : ℕ} {all l : List Arc} (h : wellFormed n all l = true) :
    Ends n l ∧ Loopless l ∧ ∀ x ∈ l, count all x.2.1 x.1 = 0 := by
  induction l with
  | nil => exact ⟨by simp [Ends], by simp [Loopless], by simp⟩
  | cons x l ih =>
    have h : ((((Nat.ble x.1.succ n && Nat.ble x.2.1.succ n) && !(x.1.beq x.2.1)) &&
      noArc x.2.1 x.1 all) && wellFormed n all l) = true := h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    obtain ⟨i1, i2, i3⟩ := ih h5
    refine ⟨?_, ?_, ?_⟩ <;> intro y hy <;> rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2⟩
    · exact i1 y hy
    · intro e; simp [e] at h3
    · exact i2 y hy
    · exact noArc_sound h4
    · exact i3 y hy

/-- The properties checked by `validArcs`. -/
theorem validArcs_sound {n : ℕ} {P : List Arc} (h : validArcs n P = true) :
    Ends n P ∧ Loopless P ∧ (∀ a b, count P a b = 0 ∨ count P b a = 0) ∧ total P ≤ 24 := by
  rw [validArcs, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := wellFormed_sound h.1
  refine ⟨h1, h2, fun a b => ?_, Nat.le_of_ble_eq_true h.2⟩
  by_contra hc
  rw [not_or] at hc
  have : ∀ l : List Arc, count l a b ≠ 0 → ∃ x ∈ l, x.1 = a ∧ x.2.1 = b := by
    intro l
    induction l with
    | nil => simp [count_nil]
    | cons x l ih =>
      intro hl
      rw [count_cons] at hl
      by_cases hx : x.1 = a ∧ x.2.1 = b
      · exact ⟨x, List.mem_cons_self, hx⟩
      · obtain ⟨y, hy, hy'⟩ := ih (by simpa [hx] using hl)
        exact ⟨y, List.mem_cons_of_mem _ hy, hy'⟩
  obtain ⟨x, hx, rfl, rfl⟩ := this P hc.1
  exact hc.2 (h3 x hx)

/-- Every quiver of the part `S` of the trie `T` passes its test. -/
def Certified (n : ℕ) (T S : Trie) : Prop :=
  ∀ i, ∃ cert, checkQuiver n T (arcs 32 (S.get i)) cert = true

/-- Reading a trie at a node. -/
theorem get_node (l r : Trie) (i : ℕ) :
    (Trie.node l r).get i =
      bif (i.mod 2).beq 0 then l.get (i.div 2) else r.get (i.div 2) := rfl

/-- Two certified branches give a certified node. -/
theorem Certified.node {n : ℕ} {T l r : Trie} (hl : Certified n T l) (hr : Certified n T r) :
    Certified n T (.node l r) := fun i => by
  rw [get_node]
  cases (i.mod 2).beq 0
  · exact hr _
  · exact hl _

/-- A successful test of a part of a trie certifies that part. -/
theorem certified_of_checkTrie {n : ℕ} {T S S' : Trie} (h : checkTrie n T S S' = true) :
    Certified n T S := by
  induction S generalizing S' with
  | leaf c =>
    cases S' with
    | leaf cert => exact fun _ => ⟨cert, h⟩
    | node l r => exact absurd (show false = true from h) (by simp)
  | node l r ihl ihr =>
    cases S' with
    | leaf cert => exact absurd (show false = true from h) (by simp)
    | node l' r' =>
      have h : (checkTrie n T l l' && checkTrie n T r r') = true := h
      rw [Bool.and_eq_true] at h
      exact (ihl h.1).node (ihr h.2)

/-- A trie has finitely many entries. -/
theorem finite_range_get (T : Trie) : (Set.range T.get).Finite := by
  induction T with
  | leaf c => exact (Set.finite_singleton c).subset (by rintro _ ⟨i, rfl⟩; rfl)
  | node l r hl hr =>
    refine (hl.union hr).subset ?_
    rintro _ ⟨i, rfl⟩
    rw [get_node]
    cases (i.mod 2).beq 0
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩

/-- The matrix of the quiver with index `i` in a trie. -/
noncomputable def entryMatrix (n : ℕ) (T : Trie) (i : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  toMatrix n (arcs 32 (T.get i))

/-- The relabellings of the quivers of a trie and of their opposites. -/
def orbitSet (n : ℕ) (T : Trie) : Set (Matrix (Fin n) (Fin n) ℤ) :=
  {B | ∃ (i : ℕ) (f : Equiv.Perm (Fin n)),
    B = (entryMatrix n T i).submatrix f f ∨ B = -(entryMatrix n T i).submatrix f f}

/-- The relabellings and opposites of the quivers of a trie are finitely many. -/
theorem finite_orbitSet (n : ℕ) (T : Trie) : (orbitSet n T).Finite := by
  have h := ((finite_range_get T).prod
    (Set.finite_univ (α := Equiv.Perm (Fin n) × Bool))).image fun x =>
      let M := (toMatrix n (arcs 32 x.1)).submatrix x.2.1 x.2.1
      if x.2.2 then M else -M
  refine h.subset ?_
  rintro B ⟨i, f, rfl | rfl⟩
  · exact ⟨(T.get i, f, true), ⟨⟨i, rfl⟩, trivial⟩, rfl⟩
  · exact ⟨(T.get i, f, false), ⟨⟨i, rfl⟩, trivial⟩, rfl⟩

/-- Mutation of square matrices commutes with negation. -/
theorem matrixMutation_neg_id {V : Type*} [DecidableEq V] {A : Matrix V V ℤ} (k : V) :
    matrixMutation id (-A) k = -matrixMutation id A k := by
  ext i j
  by_cases hk : i = k ∨ j = k
  · simp [matrixMutation, hk]
  · rw [not_or] at hk
    rw [Matrix.neg_apply, matrixMutation_of_ne id _ k i j hk.1 hk.2,
      matrixMutation_of_ne id A k i j hk.1 hk.2]
    simp only [Matrix.neg_apply, id, neg_neg]
    have h1 := max_zero_sub_max_neg_zero (A i k)
    have h2 := max_zero_sub_max_neg_zero (A k j)
    linear_combination A k j * h1 - A i k * h2

/-- The set of relabelled quivers of a certified trie is closed under mutation. -/
theorem matrixMutation_mem_orbitSet {n : ℕ} {T : Trie} (hT : Certified n T T)
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B ∈ orbitSet n T) (k : Fin n) :
    matrixMutation id B k ∈ orbitSet n T := by
  obtain ⟨i, e, hB⟩ := hB
  obtain ⟨cert, hc⟩ := hT i
  simp only [checkQuiver, Bool.and_eq_true, force_eq] at hc
  obtain ⟨hv, hs⟩ := hc
  obtain ⟨hE, hL, hO, hTot⟩ := validArcs_sound hv
  have key : ∀ m, checkSteps n T (arcs 32 (T.get i)) (weight n (arcs 32 (T.get i)))
      (weight n (rev (arcs 32 (T.get i)))) cert m = true → ∀ v < m,
      ∃ d, checkDigit n T (arcs 32 (T.get i)) (weight n (arcs 32 (T.get i)))
        (weight n (rev (arcs 32 (T.get i)))) v d = true := by
    intro m
    induction m with
    | zero => omega
    | succ m ih =>
      intro h v hv
      have h : (checkDigit n T (arcs 32 (T.get i)) (weight n (arcs 32 (T.get i)))
          (weight n (rev (arcs 32 (T.get i)))) m
          ((cert.shiftRight (Nat.mul 56 m)).mod 72057594037927936) &&
        checkSteps n T (arcs 32 (T.get i)) (weight n (arcs 32 (T.get i)))
          (weight n (rev (arcs 32 (T.get i)))) cert m) = true := h
      rw [Bool.and_eq_true] at h
      rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
      · exact ih h.2 v hv
      · exact ⟨_, h.1⟩
  obtain ⟨d, hd⟩ := key n hs (e k) (e k).2
  simp only [checkDigit, force_eq] at hd
  obtain ⟨cert', hc'⟩ := hT (d.mod 8192)
  simp only [checkQuiver, Bool.and_eq_true] at hc'
  obtain ⟨hE', -, -, hTot'⟩ := validArcs_sound hc'.1
  have hDel := total_delta_le (e k : ℕ) (arcs 32 (T.get i)) (arcs 32 (T.get i))
  have hDel' : total (delta (e k : ℕ) (arcs 32 (T.get i)) (arcs 32 (T.get i))) ≤ 24 * 26 :=
    hDel.trans (Nat.mul_le_mul hTot (by omega))
  obtain ⟨f, hf⟩ := checkImage_sound hE (ends_delta (e k).2 hE hE) hE' (by omega) hd
  rw [toMatrix_append_delta hL hO (e k)] at hf
  have hcomm : matrixMutation id ((entryMatrix n T i).submatrix e e) k =
      (matrixMutation id (entryMatrix n T i) (e k)).submatrix e e :=
    (Quiv.submatrix_matrixMutation e.toEmbedding _ k).symm
  refine ⟨d.mod 8192, e.trans f, ?_⟩
  rcases hB with rfl | rfl <;> rcases hf with hf | hf <;>
    simp only [matrixMutation_neg_id, hcomm] <;> unfold entryMatrix <;> rw [hf]
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl (by ext a b; simp)

/-- Every quiver of a certified trie, relabelled or reversed, has a finite mutation class. -/
theorem isMutationFinite_of_mem_orbitSet {n : ℕ} {T : Trie} (hT : Certified n T T)
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B ∈ orbitSet n T) : IsMutationFinite B := by
  refine (finite_orbitSet n T).subset fun C hC => ?_
  induction hC with
  | refl => exact hB
  | tail _ hXY ih =>
    obtain ⟨k, rfl⟩ := hXY
    exact matrixMutation_mem_orbitSet hT ih k

end Cluster.MutationClass
