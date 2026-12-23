/-
Tests for mutation classes, mutation-finiteness and connected quivers.
-/
import Canon.Cluster.MutationFinite
import Canon.Cluster.ExchangeMatrix.Sanity
import Canon.Lemmas.Cluster.ExchangeType
import Mathlib.Tactic

/-!
# Tests for mutation classes, mutation-finiteness and connected quivers

The mutation class is the least set that contains the matrix and is closed under mutations, and
it consists of the values of finite sequences of mutations.  Finiteness is unchanged by mutation,
relabelling and negation, and on a finite vertex set it agrees with finiteness up to relabelling
and with boundedness of the entries.  The Markov quiver and the quivers with two vertices are
mutation-finite; the cyclic triangle with three arrows on each side is not.  Connectedness is
compared with the absence of a splitting and tested on small quivers.
-/

namespace Cluster

namespace MutationFiniteSanity

open Matrix

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-! ### The mutation class -/

/-- A matrix is in its own class. -/
theorem mem_mutationClass_self (B : Matrix V V ℤ) : B ∈ mutationClass B :=
  Relation.ReflTransGen.refl

/-- The mutations of a matrix are in its class. -/
theorem matrixMutation_mem_mutationClass (B : Matrix V V ℤ) (k : V) :
    matrixMutation id B k ∈ mutationClass B :=
  Relation.ReflTransGen.single ⟨k, rfl⟩

/-- The class is closed under mutation at every vertex. -/
theorem mutationClass_closed {B B' : Matrix V V ℤ} (h : B' ∈ mutationClass B) (k : V) :
    matrixMutation id B' k ∈ mutationClass B :=
  Relation.ReflTransGen.tail h ⟨k, rfl⟩

/-- The class is contained in every set that contains the matrix and is closed under
mutations. -/
theorem mutationClass_subset {B : Matrix V V ℤ} {s : Set (Matrix V V ℤ)} (hB : B ∈ s)
    (hs : ∀ X ∈ s, ∀ k, matrixMutation id X k ∈ s) : mutationClass B ⊆ s := by
  intro X hX
  induction hX with
  | refl => exact hB
  | tail _ hYZ ih =>
    obtain ⟨k, rfl⟩ := hYZ
    exact hs _ ih k

/-- The class consists of the values of the finite sequences of mutations, the empty one
included. -/
theorem mem_mutationClass_iff_exists_list (B B' : Matrix V V ℤ) :
    B' ∈ mutationClass B ↔ ∃ l : List V, l.foldl (matrixMutation id) B = B' := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], rfl⟩
    | tail _ hYZ ih =>
      obtain ⟨k, rfl⟩ := hYZ
      obtain ⟨l, hl⟩ := ih
      exact ⟨l ++ [k], by rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hl]⟩
  · rintro ⟨l, rfl⟩
    induction l generalizing B with
    | nil => exact mem_mutationClass_self B
    | cons k l ih =>
      exact Relation.ReflTransGen.head ⟨k, rfl⟩ (ih (matrixMutation id B k))

/-- Being in the class is symmetric. -/
theorem mem_mutationClass_symm {B B' : Matrix V V ℤ} (h : B' ∈ mutationClass B) :
    B ∈ mutationClass B' :=
  reflTransGen_matrixMutation_symm h

/-- A matrix of the class has the same class. -/
theorem mutationClass_eq {B B' : Matrix V V ℤ} (h : B' ∈ mutationClass B) :
    mutationClass B' = mutationClass B :=
  Set.ext fun _ => ⟨fun hX => Relation.ReflTransGen.trans h hX,
    fun hX => Relation.ReflTransGen.trans (mem_mutationClass_symm h) hX⟩

/-- Skew-symmetry is kept throughout the class. -/
theorem skew_of_mem_mutationClass {B B' : Matrix V V ℤ} (hB : ∀ i j, B i j = -B j i)
    (h : B' ∈ mutationClass B) : ∀ i j, B' i j = -B' j i :=
  mutationClass_subset (s := {X | ∀ i j, X i j = -X j i}) hB
    (fun X hX k => ExchangeMatrixSanity.matrixMutation_skew X hX k) h

/-- The class of a zero matrix has one element. -/
theorem mutationClass_zero : mutationClass (0 : Matrix V V ℤ) = {0} := by
  refine Set.Subset.antisymm (mutationClass_subset rfl ?_) ?_
  · rintro X rfl k
    exact matrixMutation_zero id k
  · rintro X rfl
    exact mem_mutationClass_self _

/-- A relabelling carries one class onto the other. -/
theorem reindex_image_mutationClass (e : V ≃ W) (B : Matrix V V ℤ) :
    Matrix.reindex e e '' mutationClass B = mutationClass (Matrix.reindex e e B) := by
  refine Set.Subset.antisymm ?_ (mutationClass_subset ⟨B, mem_mutationClass_self B, rfl⟩ ?_)
  · rintro _ ⟨X, hX, rfl⟩
    exact reflTransGen_matrixMutation_reindex e hX
  · rintro _ ⟨X, hX, rfl⟩ k
    refine ⟨matrixMutation id X (e.symm k), mutationClass_closed hX _, ?_⟩
    rw [ExchangeMatrixSanity.matrixMutation_reindex, Equiv.apply_symm_apply]

omit [DecidableEq V] in
/-- Mutation equivalence up to relabelling is membership in the class of a relabelled
matrix. -/
theorem sameExchangeType_iff_mem_mutationClass (A : Matrix V V ℤ) (A' : Matrix W W ℤ) :
    SameExchangeType A A' ↔ ∃ e : V ≃ W, A' ∈ mutationClass (Matrix.reindex e e A) :=
  Iff.rfl

/-! ### Finite mutation type -/

/-- Mutation-finiteness depends only on the class. -/
theorem isMutationFinite_iff_of_mem {B B' : Matrix V V ℤ} (h : B' ∈ mutationClass B) :
    IsMutationFinite B' ↔ IsMutationFinite B := by
  rw [IsMutationFinite, IsMutationFinite, mutationClass_eq h]

/-- Mutation-finiteness is unchanged by relabelling. -/
theorem isMutationFinite_reindex (e : V ≃ W) (B : Matrix V V ℤ) :
    IsMutationFinite (Matrix.reindex e e B) ↔ IsMutationFinite B := by
  rw [IsMutationFinite, IsMutationFinite, ← reindex_image_mutationClass]
  exact Set.finite_image_iff (Matrix.reindex e e).injective.injOn

/-- The class of the opposite matrix is the opposite class. -/
theorem mutationClass_neg (B : Matrix V V ℤ) :
    mutationClass (-B) = (fun X => -X) '' mutationClass B := by
  refine Set.Subset.antisymm (mutationClass_subset ⟨B, mem_mutationClass_self B, rfl⟩ ?_) ?_
  · rintro _ ⟨X, hX, rfl⟩ k
    exact ⟨_, mutationClass_closed hX k, (ExchangeMatrixSanity.matrixMutation_neg id X k).symm⟩
  · rintro _ ⟨X, hX, rfl⟩
    induction hX with
    | refl => exact mem_mutationClass_self _
    | tail _ hYZ ih =>
      obtain ⟨k, rfl⟩ := hYZ
      show -matrixMutation id _ k ∈ mutationClass (-B)
      rw [← ExchangeMatrixSanity.matrixMutation_neg]
      exact mutationClass_closed ih k

/-- A quiver is mutation-finite exactly when its opposite is. -/
theorem isMutationFinite_neg (B : Matrix V V ℤ) :
    IsMutationFinite (-B) ↔ IsMutationFinite B := by
  rw [IsMutationFinite, IsMutationFinite, mutationClass_neg]
  exact Set.finite_image_iff neg_injective.injOn

/-- On a finite vertex set the class is finite exactly when the entries in it are bounded. -/
theorem isMutationFinite_iff_bounded [Finite V] (B : Matrix V V ℤ) :
    IsMutationFinite B ↔ ∃ N : ℤ, ∀ X ∈ mutationClass B, ∀ i j, |X i j| ≤ N := by
  constructor
  · intro h
    obtain ⟨N, hN⟩ := ((h.prod (Set.finite_univ (α := V × V))).image
      fun p => |p.1 p.2.1 p.2.2|).bddAbove
    exact ⟨N, fun X hX i j => hN ⟨(X, i, j), ⟨hX, Set.mem_univ _⟩, rfl⟩⟩
  · rintro ⟨N, hN⟩
    refine (Set.Finite.pi' (t := fun _ : V => {r : V → ℤ | ∀ j, r j ∈ Set.Icc (-N) N})
      fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-N) N).subset fun X hX i j => ?_
    exact abs_le.1 (hN X hX i j)

/-- On a finite vertex set a class is finite exactly when it has only finitely many matrices up
to relabelling: there is a finite set such that each matrix of the class is a relabelling of one
of its members. -/
theorem isMutationFinite_iff_up_to_relabelling [Finite V] (B : Matrix V V ℤ) :
    IsMutationFinite B ↔ ∃ s : Set (Matrix V V ℤ), s.Finite ∧
      ∀ X ∈ mutationClass B, ∃ σ : Equiv.Perm V, Matrix.reindex σ σ X ∈ s := by
  constructor
  · exact fun h => ⟨_, h, fun X hX => ⟨1, hX⟩⟩
  · rintro ⟨s, hs, h⟩
    refine ((hs.prod (Set.finite_univ (α := Equiv.Perm V))).image
      fun p => (Matrix.reindex p.2 p.2).symm p.1).subset fun X hX => ?_
    obtain ⟨σ, hσ⟩ := h X hX
    exact ⟨(Matrix.reindex σ σ X, σ), ⟨hσ, Set.mem_univ _⟩, Equiv.symm_apply_apply _ _⟩

/-! ### Examples -/

/-- The Markov quiver, of the once-punctured torus. -/
def markov : Matrix (Fin 3) (Fin 3) ℤ := !![0, 2, -2; -2, 0, 2; 2, -2, 0]

/-- The class of the Markov quiver consists of the quiver and its opposite. -/
theorem mutationClass_markov : mutationClass markov = {markov, -markov} := by
  refine Set.Subset.antisymm (mutationClass_subset (Or.inl rfl) ?_) ?_
  · have key : ∀ k : Fin 3, matrixMutation id markov k = -markov ∧
        matrixMutation id (-markov) k = markov := by decide
    rintro X (rfl | rfl) k
    · exact Or.inr (key k).1
    · exact Or.inl (key k).2
  · rintro X (rfl | rfl)
    · exact mem_mutationClass_self _
    · have h : matrixMutation id markov 0 = -markov := by decide
      exact h ▸ matrixMutation_mem_mutationClass markov 0

/-- The Markov quiver is mutation-finite. -/
theorem isMutationFinite_markov : IsMutationFinite markov := by
  rw [IsMutationFinite, mutationClass_markov]
  exact Set.toFinite _

/-- A quiver with two vertices is mutation-finite, whatever the number of its arrows. -/
theorem isMutationFinite_two (b : ℤ) : IsMutationFinite !![0, b; -b, 0] := by
  refine (Set.toFinite ({!![0, b; -b, 0], !![0, -b; b, 0]} : Set _)).subset
    (mutationClass_subset (Or.inl rfl) ?_)
  rintro X (rfl | rfl) k
  · refine Or.inr ?_
    ext i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [matrixMutation, mul_comm |b|]
  · refine Or.inl ?_
    ext i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [matrixMutation, mul_comm |b|]

/-- The cyclic triangle with `a`, `b`, `c` arrows on its sides. -/
def cyclic (a b c : ℤ) : Matrix (Fin 3) (Fin 3) ℤ := !![0, a, -c; -a, 0, b; c, -b, 0]

/-- Mutation of a cyclic triangle at its middle vertex. -/
theorem matrixMutation_cyclic_one {a b : ℤ} (c : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    matrixMutation id (cyclic a b c) 1 = -cyclic a b (a * b - c) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrixMutation, cyclic, abs_of_nonneg, ha, hb] <;> ring_nf <;> omega

/-- Mutation of the opposite of a cyclic triangle at its last vertex. -/
theorem matrixMutation_neg_cyclic_two (a : ℤ) {b c : ℤ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    matrixMutation id (-cyclic a b c) 2 = cyclic (b * c - a) b c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrixMutation, cyclic, abs_of_nonneg, hb, hc] <;> ring_nf <;> omega

/-- The cyclic triangle with three arrows on each side has infinite mutation class: alternating
mutations make the numbers of arrows grow without bound. -/
theorem not_isMutationFinite_cyclic_three : ¬ IsMutationFinite (cyclic 3 3 3) := by
  intro h
  obtain ⟨N, hN⟩ := (isMutationFinite_iff_bounded _).1 h
  have key : ∀ n : ℕ, ∃ x y : ℤ, (n : ℤ) + 3 ≤ x ∧ 0 ≤ y ∧ y ≤ x ∧
      cyclic x 3 y ∈ mutationClass (cyclic 3 3 3) := by
    intro n
    induction n with
    | zero => exact ⟨3, 3, by simp, by norm_num, le_rfl, mem_mutationClass_self _⟩
    | succ n ih =>
      obtain ⟨x, y, hx, hy, hyx, hmem⟩ := ih
      have h1 := mutationClass_closed hmem 1
      rw [matrixMutation_cyclic_one y (by omega) (by norm_num)] at h1
      have h2 := mutationClass_closed h1 2
      rw [matrixMutation_neg_cyclic_two x (by norm_num) (by omega)] at h2
      exact ⟨3 * (x * 3 - y) - x, x * 3 - y, by push_cast; omega, by omega, by omega, h2⟩
  obtain ⟨x, y, hx, -, -, hmem⟩ := key N.toNat
  have h01 := hN _ hmem 0 1
  have hval : cyclic x 3 y 0 1 = x := rfl
  rw [hval, abs_of_nonneg (by omega)] at h01
  omega

/-! ### Connected quivers -/

omit [DecidableEq V] in
/-- A quiver is connected exactly when it has a vertex and its vertices cannot be split into two
non-empty parts with no arrow between them. -/
theorem isConnectedQuiver_iff_no_splitting (B : Matrix V V ℤ) :
    IsConnectedQuiver B ↔ Nonempty V ∧ ∀ s : Set V, s.Nonempty → sᶜ.Nonempty →
      ∃ i ∈ s, ∃ j ∈ sᶜ, B i j ≠ 0 ∨ B j i ≠ 0 := by
  constructor
  · intro h
    refine ⟨h.nonempty, fun s hs hs' => ?_⟩
    obtain ⟨a, ha⟩ := hs
    obtain ⟨b, hb⟩ := hs'
    obtain ⟨p⟩ := h.preconnected a b
    obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart s ha hb
    exact ⟨d.fst, hd1, d.snd, hd2, d.adj.2⟩
  · rintro ⟨hne, h⟩
    refine ⟨fun a b => ?_⟩
    by_contra hab
    obtain ⟨i, hi, j, hj, hij⟩ :=
      h {x | (SimpleGraph.fromRel fun i j => B i j ≠ 0).Reachable a x}
        ⟨a, SimpleGraph.Reachable.refl a⟩ ⟨b, hab⟩
    exact hj (hi.trans (SimpleGraph.Adj.reachable
      (⟨fun he => hj (he ▸ hi), hij⟩ : (SimpleGraph.fromRel fun i j => B i j ≠ 0).Adj i j)))

/-- The Markov quiver is connected. -/
theorem isConnectedQuiver_markov : IsConnectedQuiver markov := by
  refine ⟨fun a b => ?_⟩
  by_cases hab : a = b
  · subst hab
    exact SimpleGraph.Reachable.refl a
  · exact SimpleGraph.Adj.reachable ⟨hab, Or.inl <| by
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide⟩

/-- The quiver with one vertex is connected. -/
theorem isConnectedQuiver_one (B : Matrix (Fin 1) (Fin 1) ℤ) : IsConnectedQuiver B :=
  (isConnectedQuiver_iff_no_splitting B).2 ⟨⟨0⟩, fun _ ⟨a, ha⟩ ⟨b, hb⟩ =>
    absurd (Subsingleton.elim a b ▸ ha) hb⟩

/-- The path with arrows in both senses from its middle vertex is connected, although no
directed path joins its ends. -/
theorem isConnectedQuiver_source : IsConnectedQuiver !![0, -1, 0; 1, 0, 1; 0, -1, 0] := by
  refine ⟨fun a b => ?_⟩
  have h : ∀ c : Fin 3, (SimpleGraph.fromRel fun i j =>
      !![(0 : ℤ), -1, 0; 1, 0, 1; 0, -1, 0] i j ≠ 0).Reachable 1 c := by
    intro c
    fin_cases c
    · exact SimpleGraph.Adj.reachable ⟨by decide, Or.inl (by decide)⟩
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable ⟨by decide, Or.inl (by decide)⟩
  exact (h a).symm.trans (h b)

/-- An arrow and a further isolated vertex do not form a connected quiver. -/
theorem not_isConnectedQuiver_isolated : ¬ IsConnectedQuiver !![0, 1, 0; -1, 0, 0; 0, 0, 0] := by
  intro h
  obtain ⟨i, hi, j, hj, hij⟩ := ((isConnectedQuiver_iff_no_splitting _).1 h).2 {(2 : Fin 3)}
    ⟨2, rfl⟩ ⟨0, by decide⟩
  obtain rfl : i = 2 := hi
  fin_cases j <;> simp_all

omit [DecidableEq V] in
/-- The quiver without vertices is not connected. -/
theorem not_isConnectedQuiver_of_isEmpty [IsEmpty V] (B : Matrix V V ℤ) :
    ¬ IsConnectedQuiver B := fun h => not_isEmpty_of_nonempty V (h := h.nonempty) inferInstance

omit [DecidableEq V] in
/-- A quiver is connected exactly when its opposite is. -/
theorem isConnectedQuiver_neg (B : Matrix V V ℤ) :
    IsConnectedQuiver (-B) ↔ IsConnectedQuiver B := by
  simp [isConnectedQuiver_iff_no_splitting]

end MutationFiniteSanity

end Cluster
