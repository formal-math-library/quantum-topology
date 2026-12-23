/-
Tests for the algebra `T^λ` of all blocks of Webster's tensor product algebra and its
subalgebras `T^λ_n` and `T^λ_α`.
-/
import Canon.KLR.TensorProductTotal
import Canon.Lemmas.KLR.TensorProductTotal
import Canon.Lemmas.KLR.TensorProductNontrivial
import Canon.Lemmas.Crystal.WeightLatticeSl2

/-!
# Tests for `KLR.TensorProductAlgebra.total`, `strandPart` and `weightPart`

Throughout, `T^λ_ν = KLR.TensorProductAlgebra Q lam ν` is the block of the diagrams whose black
strands carry the labels in the multiset `ν`, and `Pi.single ν x` is the element `x` of the
block of `ν`, read in the product of all blocks.

* `T^λ`: every element of a block lies in it, in particular the diagrams `e(s)` with straight
  strands and the dots; products are taken in the blocks, and elements of different blocks have
  product zero; the violated diagrams vanish; `T^λ` is the sum of its blocks and every element is
  the sum of its components. With infinitely many nonzero blocks `T^λ` has no unit and is
  smaller than the product of the blocks; without red strands it is the ground ring.
* `T^λ_n`: a nonzero element of the block of `ν` lies in `T^λ_n` exactly when `ν` has `n`
  elements; `T^λ_0` is the ground ring; `T^λ_n T^λ_m = 0` for `n ≠ m`, `T^λ_n` is a two-sided
  ideal of `T^λ`, the `T^λ_n` meet in zero, and `T^λ` is their sum; without red strands
  `T^λ = T^λ_0`; for one red strand of weight two the idempotent with one black strand lies in
  `T^λ_1` only.
* `T^λ_α`: a nonzero element of the block of `ν` lies in `T^λ_α` exactly when
  `λ - ∑_{i ∈ ν} α_i = α`; the diagram without black strands has weight `λ`; `T^λ` is the sum of
  the `T^λ_α`, which multiply to zero; for linearly independent simple roots `T^λ_α` is one
  block `KLR.TensorProductAlgebra Q n ν`; for `𝔰𝔩₂`, `T^λ_{λ - 2n} = T^λ_n`, and `T^λ_α = 0` for
  the weights `α` that are not of this form.
-/

namespace KLR.TensorProductTotalSanity

universe u v w

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-! ### The algebra `T^λ` -/

section Total

variable {l : ℕ} (lam : Fin l → I → ℕ) [DecidableEq I]

/-- Every element of the block of `ν`, in particular every diagram whose black strands carry the
labels in `ν`, is an element of `T^λ`. -/
theorem single_mem_total (ν : Multiset I) (x : TensorProductAlgebra Q lam ν) :
    (Pi.single ν x : ∀ ν : Multiset I, TensorProductAlgebra Q lam ν) ∈
      TensorProductAlgebra.total Q lam :=
  TensorProductAlgebra.single_mem_total Q lam ν x

/-- The diagram `e(s)` with straight strands, for a Stendhal triple `s` with black labels `ν`,
is an element of `T^λ`, and so is the diagram with a dot on one of its black strands. -/
theorem single_idem_mem_total_and_single_dot_mem_total {ν : Multiset I}
    (s : StendhalTriple lam ν) (a : Fin (Multiset.card ν)) :
    (Pi.single ν (TensorProductAlgebra.idem Q lam s) :
        ∀ ν : Multiset I, TensorProductAlgebra Q lam ν) ∈ TensorProductAlgebra.total Q lam ∧
      (Pi.single ν (TensorProductAlgebra.mk Q lam (StendhalAlgebra.dot Q lam a s)) :
        ∀ ν : Multiset I, TensorProductAlgebra Q lam ν) ∈ TensorProductAlgebra.total Q lam :=
  ⟨TensorProductAlgebra.single_mem_total Q lam ν _,
    TensorProductAlgebra.single_mem_total Q lam ν _⟩

/-- The product of two elements of one block is their product in the block: diagrams with the
same black labels are stacked. -/
theorem single_mul_single (ν : Multiset I) (x y : TensorProductAlgebra Q lam ν) :
    (Pi.single ν x * Pi.single ν y : ∀ ν : Multiset I, TensorProductAlgebra Q lam ν) =
      Pi.single ν (x * y) :=
  (Pi.single_mul ν x y).symm

/-- Elements of different blocks have product zero: diagrams with different black labels cannot
be stacked. -/
theorem single_mul_single_of_ne {ν μ : Multiset I} (h : ν ≠ μ)
    (x : TensorProductAlgebra Q lam ν) (y : TensorProductAlgebra Q lam μ) :
    (Pi.single ν x * Pi.single μ y : ∀ ν : Multiset I, TensorProductAlgebra Q lam ν) = 0 :=
  TensorProductAlgebra.single_mul_single_of_ne Q lam h x y

/-- The diagrams `e(s)` are idempotents of `T^λ`, and `e(s) e(t) = 0` for two different triples
with the same black labels. -/
theorem single_idem_mul_single_idem {ν : Multiset I} (s t : StendhalTriple lam ν) :
    (Pi.single ν (TensorProductAlgebra.idem Q lam s) *
        Pi.single ν (TensorProductAlgebra.idem Q lam s) :
      ∀ ν : Multiset I, TensorProductAlgebra Q lam ν) =
        Pi.single ν (TensorProductAlgebra.idem Q lam s) ∧
      (s ≠ t → (Pi.single ν (TensorProductAlgebra.idem Q lam s) *
        Pi.single ν (TensorProductAlgebra.idem Q lam t) :
      ∀ ν : Multiset I, TensorProductAlgebra Q lam ν) = 0) := by
  refine ⟨?_, fun h => ?_⟩
  · rw [← Pi.single_mul, TensorProductAlgebra.idem_mul_idem]
  · rw [← Pi.single_mul, TensorProductAlgebra.idem_mul_idem_of_ne Q lam h, Pi.single_zero]

/-- A violated diagram, one with a black strand on the left of all red strands, is zero in
`T^λ`: the algebra is made of the blocks of `T^λ`, not of those of `T̃^λ`. -/
theorem single_idem_eq_zero_of_isViolated {ν : Multiset I} {s : StendhalTriple lam ν}
    (h : s.IsViolated) :
    (Pi.single ν (TensorProductAlgebra.idem Q lam s) :
      ∀ ν : Multiset I, TensorProductAlgebra Q lam ν) = 0 := by
  rw [TensorProductAlgebra.idem_eq_zero_of_isViolated Q lam h, Pi.single_zero]

/-- Every element of `T^λ` is the sum of finitely many elements of blocks, its components. -/
theorem exists_eq_sum_single {x : ∀ ν : Multiset I, TensorProductAlgebra Q lam ν}
    (hx : x ∈ TensorProductAlgebra.total Q lam) :
    ∃ s : Finset (Multiset I), x = ∑ ν ∈ s, Pi.single ν (x ν) :=
  ⟨_, TensorProductAlgebra.eq_sum_single Q lam hx⟩

/-- `T^λ` is the sum of its blocks. -/
theorem toSubmodule_total_eq_iSup :
    (TensorProductAlgebra.total Q lam).toSubmodule =
      ⨆ ν : Multiset I, LinearMap.range
        (LinearMap.single k (fun ν : Multiset I => TensorProductAlgebra Q lam ν) ν) :=
  TensorProductAlgebra.toSubmodule_total_eq_iSup Q lam

/-- The sum of the blocks is direct: an element of `T^λ` whose components all vanish is zero, and
the component of an element of the block of `ν` in the block of `μ ≠ ν` is zero. -/
theorem single_apply_of_ne {ν μ : Multiset I} (h : μ ≠ ν) (x : TensorProductAlgebra Q lam ν) :
    (Pi.single ν x : ∀ ν : Multiset I, TensorProductAlgebra Q lam ν) μ = 0 :=
  Pi.single_eq_of_ne h x

end Total

section NoUnit

variable [Infinite I] [Nontrivial k] (lam : Fin 1 → I → ℕ)

/-- One red strand with `λ^i = 2` for every one of infinitely many labels `i`: the family of
the units of all blocks has infinitely many nonzero components, so it is not an element of
`T^λ`, which is smaller than the product of the blocks. -/
theorem one_notMem_total (hlam : ∀ i, lam 0 i = 2) :
    (1 : ∀ ν : Multiset I, TensorProductAlgebra Q lam ν) ∉ TensorProductAlgebra.total Q lam := by
  intro h
  have h1 : Set.Infinite (Set.range fun i : I => ({i} : Multiset I)) :=
    Set.infinite_range_of_injective fun _ _ h => Multiset.singleton_inj.1 h
  refine h1 (Set.Finite.subset h ?_)
  rintro _ ⟨i, rfl⟩
  exact TensorProductAlgebra.one_ne_zero_of_singleton Q lam i (hlam i)

/-- In that case `T^λ` has no unit. -/
theorem not_exists_unit [DecidableEq I] (hlam : ∀ i, lam 0 i = 2) :
    ¬ ∃ e ∈ TensorProductAlgebra.total Q lam,
      ∀ x ∈ TensorProductAlgebra.total Q lam, e * x = x := by
  rintro ⟨e, he, h⟩
  have h1 : Set.Infinite (Set.range fun i : I => ({i} : Multiset I)) :=
    Set.infinite_range_of_injective fun _ _ h => Multiset.singleton_inj.1 h
  refine h1 (Set.Finite.subset he ?_)
  rintro _ ⟨i, rfl⟩
  intro hi
  have h2 := congrFun (h _ (TensorProductAlgebra.single_mem_total Q lam {i} 1)) {i}
  rw [Pi.mul_apply, Pi.single_eq_same, hi, zero_mul] at h2
  exact TensorProductAlgebra.one_ne_zero_of_singleton Q lam i (hlam i) h2.symm

end NoUnit

section NoRed

variable [DecidableEq I] (lam : Fin 0 → I → ℕ)

/-- Without red strands every diagram with a black strand is violated, and `T^λ` is the ground
ring: every family is a multiple of the empty diagram. -/
theorem exists_eq_single_of_no_red (x : ∀ ν : Multiset I, TensorProductAlgebra Q lam ν) :
    ∃ r : k, x = Pi.single 0 (algebraMap k (TensorProductAlgebra Q lam 0) r) := by
  obtain ⟨r, hr⟩ := (TensorProductAlgebra.algebraMap_zero_bijective Q lam).2 (x 0)
  refine ⟨r, funext fun ν => ?_⟩
  by_cases hν : ν = 0
  · subst hν
    rw [Pi.single_eq_same, hr]
  · have := TensorProductAlgebra.subsingleton_of_no_red Q lam hν
    exact Subsingleton.elim _ _

/-- Without red strands `T^λ` is the whole product of the blocks, and it has the unit. -/
theorem one_mem_total_of_no_red :
    (1 : ∀ ν : Multiset I, TensorProductAlgebra Q lam ν) ∈ TensorProductAlgebra.total Q lam := by
  obtain ⟨r, hr⟩ := exists_eq_single_of_no_red Q lam 1
  rw [hr]
  exact TensorProductAlgebra.single_mem_total Q lam 0 _

end NoRed

/-! ### The subalgebras `T^λ_n` -/

section Strand

variable {l : ℕ} (lam : Fin l → I → ℕ)

/-- `T^λ_n` is contained in `T^λ`. -/
theorem strandPart_le_total (n : ℕ) :
    TensorProductAlgebra.strandPart Q lam n ≤ TensorProductAlgebra.total Q lam :=
  TensorProductAlgebra.strandPart_le_total Q lam n

/-- `T^λ_n T^λ_m = 0` for `n ≠ m`. -/
theorem mul_eq_zero_of_mem_strandPart {x y : ∀ ν : Multiset I, TensorProductAlgebra Q lam ν}
    {n m : ℕ} (h : n ≠ m) (hx : x ∈ TensorProductAlgebra.strandPart Q lam n)
    (hy : y ∈ TensorProductAlgebra.strandPart Q lam m) : x * y = 0 :=
  TensorProductAlgebra.mul_eq_zero_of_mem_strandPart Q lam h hx hy

/-- `T^λ_n` is a two-sided ideal of `T^λ`. -/
theorem mul_mem_strandPart {x y : ∀ ν : Multiset I, TensorProductAlgebra Q lam ν} {n : ℕ}
    (hx : x ∈ TensorProductAlgebra.strandPart Q lam n)
    (hy : y ∈ TensorProductAlgebra.total Q lam) :
    x * y ∈ TensorProductAlgebra.strandPart Q lam n ∧
      y * x ∈ TensorProductAlgebra.strandPart Q lam n :=
  ⟨TensorProductAlgebra.mul_mem_strandPart_of_mem_left Q lam hx hy,
    TensorProductAlgebra.mul_mem_strandPart_of_mem_right Q lam hy hx⟩

/-- The subalgebras `T^λ_n` and `T^λ_m` meet in zero for `n ≠ m`. -/
theorem strandPart_inf_strandPart {n m : ℕ} (h : n ≠ m) :
    TensorProductAlgebra.strandPart Q lam n ⊓ TensorProductAlgebra.strandPart Q lam m = ⊥ := by
  refine le_antisymm (fun x hx => ?_) bot_le
  rw [NonUnitalAlgebra.mem_inf] at hx
  rw [NonUnitalAlgebra.mem_bot]
  exact TensorProductAlgebra.eq_zero_of_mem_strandPart_of_mem_strandPart Q lam h hx.1 hx.2

variable [DecidableEq I]

/-- An element `x` of the block of `ν` lies in `T^λ_n` exactly when `ν` has `n` elements, or
`x = 0`: a diagram lies in `T^λ_n` when it has `n` black strands. -/
theorem single_mem_strandPart_iff {ν : Multiset I} {x : TensorProductAlgebra Q lam ν} {n : ℕ} :
    (Pi.single ν x : ∀ ν : Multiset I, TensorProductAlgebra Q lam ν) ∈
        TensorProductAlgebra.strandPart Q lam n ↔ Multiset.card ν = n ∨ x = 0 :=
  TensorProductAlgebra.single_mem_strandPart_iff Q lam

/-- The diagram `e(s)` of a Stendhal triple with `n` black strands lies in `T^λ_n`. -/
theorem single_idem_mem_strandPart {ν : Multiset I} (s : StendhalTriple lam ν) :
    (Pi.single ν (TensorProductAlgebra.idem Q lam s) :
      ∀ ν : Multiset I, TensorProductAlgebra Q lam ν) ∈
        TensorProductAlgebra.strandPart Q lam (Multiset.card ν) :=
  (TensorProductAlgebra.single_mem_strandPart_iff Q lam).2 (Or.inl rfl)

/-- Over a ring that is not zero, the empty diagram lies in `T^λ_n` only for `n = 0`. -/
theorem single_one_mem_strandPart_iff [Nontrivial k] (n : ℕ) :
    (Pi.single 0 1 : ∀ ν : Multiset I, TensorProductAlgebra Q lam ν) ∈
        TensorProductAlgebra.strandPart Q lam n ↔ n = 0 := by
  rw [TensorProductAlgebra.single_mem_strandPart_iff, Multiset.card_zero]
  exact ⟨fun h => h.elim Eq.symm fun h' =>
    absurd h' (TensorProductAlgebra.one_ne_zero_of_zero Q lam), fun h => Or.inl h.symm⟩

/-- `T^λ_0` is the ground ring: its elements are the multiples of the empty diagram. -/
theorem mem_strandPart_zero_iff (x : ∀ ν : Multiset I, TensorProductAlgebra Q lam ν) :
    x ∈ TensorProductAlgebra.strandPart Q lam 0 ↔
      ∃ r : k, x = Pi.single 0 (algebraMap k (TensorProductAlgebra Q lam 0) r) := by
  constructor
  · intro hx
    obtain ⟨r, hr⟩ := (TensorProductAlgebra.algebraMap_zero_bijective Q lam).2 (x 0)
    refine ⟨r, funext fun ν => ?_⟩
    by_cases hν : ν = 0
    · subst hν
      rw [Pi.single_eq_same, hr]
    · rw [Pi.single_eq_of_ne hν]
      exact hx.2 ν fun h => hν (Multiset.card_eq_zero.1 h)
  · rintro ⟨r, rfl⟩
    exact (TensorProductAlgebra.single_mem_strandPart_iff Q lam).2 (Or.inl rfl)

/-- `T^λ_n` is the sum of the blocks of the multisets with `n` elements. -/
theorem toSubmodule_strandPart_eq_iSup (n : ℕ) :
    (TensorProductAlgebra.strandPart Q lam n).toSubmodule =
      ⨆ (ν : Multiset I) (_ : Multiset.card ν = n), LinearMap.range
        (LinearMap.single k (fun ν : Multiset I => TensorProductAlgebra Q lam ν) ν) :=
  TensorProductAlgebra.toSubmodule_strandPart_eq_iSup Q lam n

/-- `T^λ` is the sum of the subalgebras `T^λ_n`. -/
theorem iSup_toSubmodule_strandPart :
    ⨆ n : ℕ, (TensorProductAlgebra.strandPart Q lam n).toSubmodule =
      (TensorProductAlgebra.total Q lam).toSubmodule :=
  TensorProductAlgebra.iSup_toSubmodule_strandPart Q lam

end Strand

section StrandExamples

/-- Without red strands `T^λ = T^λ_0`, the ground ring: every diagram with a black strand is
violated, so it is zero in `T^λ`. This fails for the blocks of `T̃^λ`, where violated diagrams
are kept. -/
theorem total_le_strandPart_zero_of_no_red (lam : Fin 0 → I → ℕ) :
    TensorProductAlgebra.total Q lam ≤ TensorProductAlgebra.strandPart Q lam 0 := by
  refine fun x hx => ⟨hx, fun ν hν => ?_⟩
  have := TensorProductAlgebra.subsingleton_of_no_red Q lam
    (fun h => hν (by rw [h, Multiset.card_zero]) : ν ≠ 0)
  exact Subsingleton.elim _ _

variable [DecidableEq I]

/-- Without red strands, `T^λ_n = 0` for `n ≥ 1`: every diagram with a black strand is
violated. -/
theorem strandPart_succ_eq_bot_of_no_red (lam : Fin 0 → I → ℕ) (n : ℕ) :
    TensorProductAlgebra.strandPart Q lam (n + 1) = ⊥ := by
  refine le_antisymm (fun x hx => ?_) bot_le
  rw [NonUnitalAlgebra.mem_bot]
  funext ν
  by_cases hν : ν = 0
  · subst hν
    exact hx.2 0 (by rw [Multiset.card_zero]; exact (Nat.succ_ne_zero n).symm)
  · have := TensorProductAlgebra.subsingleton_of_no_red Q lam hν
    exact Subsingleton.elim _ _

/-- One red strand with `λ^i = 2` and one black strand with label `i`, on the right of the red
strand: the diagram `e(s)` is not zero, it lies in `T^λ_1` and in no other `T^λ_n`. So `T^λ_1`
is not zero, and `T^λ_0` is not all of `T^λ`. -/
theorem single_idem_mem_strandPart_iff_of_oneStrand [Nontrivial k] (lam : Fin 1 → I → ℕ) (i : I)
    (hlam : lam 0 i = 2) (s : StendhalTriple lam ({i} : Multiset I)) (hs : s.kappa 0 = 0)
    (n : ℕ) :
    (Pi.single {i} (TensorProductAlgebra.idem Q lam s) :
        ∀ ν : Multiset I, TensorProductAlgebra Q lam ν) ≠ 0 ∧
      ((Pi.single {i} (TensorProductAlgebra.idem Q lam s) :
        ∀ ν : Multiset I, TensorProductAlgebra Q lam ν) ∈
          TensorProductAlgebra.strandPart Q lam n ↔ n = 1) := by
  have h0 : TensorProductAlgebra.idem Q lam s ≠ 0 := fun h => by
    have h1 := congrArg (TensorProductAlgebra.dualRep Q lam i hlam) h
    rw [TensorProductAlgebra.dualRep_idem Q lam i hlam hs, map_zero] at h1
    exact one_ne_zero (congrArg TrivSqZeroExt.fst h1)
  refine ⟨fun h => h0 ?_, ?_⟩
  · have h1 := congrFun h {i}
    rwa [Pi.single_eq_same] at h1
  · rw [TensorProductAlgebra.single_mem_strandPart_iff, Multiset.card_singleton]
    exact ⟨fun h => h.elim Eq.symm fun h' => absurd h' h0, fun h => Or.inl h.symm⟩

end StrandExamples

/-! ### The subalgebras `T^λ_α` -/

section Weight

variable {X : Type w} [AddCommGroup X] {C : QuantumGroup.CartanDatum I}
  (W : QuantumGroup.WeightLattice C X) {l : ℕ} (lam : Fin l → X)

/-- `T^λ_α` is contained in `T^λ`. -/
theorem weightPart_le_total (α : X) :
    TensorProductAlgebra.weightPart W Q lam α ≤
      TensorProductAlgebra.total Q (fun m i => (W.coroot i (lam m)).toNat) :=
  TensorProductAlgebra.weightPart_le_total Q W lam α

/-- `T^λ_α T^λ_β = 0` for `α ≠ β`. -/
theorem mul_eq_zero_of_mem_weightPart {α β : X} (h : α ≠ β)
    {x y : ∀ ν : Multiset I, TensorProductAlgebra Q (fun m i => (W.coroot i (lam m)).toNat) ν}
    (hx : x ∈ TensorProductAlgebra.weightPart W Q lam α)
    (hy : y ∈ TensorProductAlgebra.weightPart W Q lam β) : x * y = 0 :=
  TensorProductAlgebra.mul_eq_zero_of_mem_weightPart Q W lam h hx hy

variable [DecidableEq I]

/-- An element `x` of the block of `ν` lies in `T^λ_α` exactly when the sum of the simple roots
of the labels in `ν` is `λ - α`, that is `λ₁ + ⋯ + λ_ℓ - ∑_{i ∈ ν} α_i = α`, or `x = 0`. -/
theorem single_mem_weightPart_iff {ν : Multiset I} {α : X}
    {x : TensorProductAlgebra Q (fun m i => (W.coroot i (lam m)).toNat) ν} :
    (Pi.single ν x :
      ∀ ν : Multiset I, TensorProductAlgebra Q (fun m i => (W.coroot i (lam m)).toNat) ν) ∈
        TensorProductAlgebra.weightPart W Q lam α ↔
      (ν.map W.root).sum = ∑ m, lam m - α ∨ x = 0 := by
  rw [TensorProductAlgebra.single_mem_weightPart_iff, sub_eq_iff_eq_add, eq_sub_iff_add_eq,
    add_comm α, eq_comm]

/-- The diagram `e(s)` of a Stendhal triple with black labels `ν` lies in `T^λ_α` for
`α = λ - ∑_{i ∈ ν} α_i`. -/
theorem single_idem_mem_weightPart {ν : Multiset I}
    (s : StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) ν) :
    (Pi.single ν (TensorProductAlgebra.idem Q _ s) :
      ∀ ν : Multiset I, TensorProductAlgebra Q (fun m i => (W.coroot i (lam m)).toNat) ν) ∈
        TensorProductAlgebra.weightPart W Q lam (∑ m, lam m - (ν.map W.root).sum) :=
  (TensorProductAlgebra.single_mem_weightPart_iff Q W lam).2 (Or.inl rfl)

/-- The empty diagram has the weight `λ = λ₁ + ⋯ + λ_ℓ`: over a ring that is not zero it lies
in `T^λ_α` exactly when `α = λ`. -/
theorem single_one_mem_weightPart_iff [Nontrivial k] (α : X) :
    (Pi.single 0 1 :
      ∀ ν : Multiset I, TensorProductAlgebra Q (fun m i => (W.coroot i (lam m)).toNat) ν) ∈
        TensorProductAlgebra.weightPart W Q lam α ↔ α = ∑ m, lam m := by
  rw [TensorProductAlgebra.single_mem_weightPart_iff, Multiset.map_zero, Multiset.sum_zero,
    sub_zero]
  exact ⟨fun h => h.elim Eq.symm fun h' =>
    absurd h' (TensorProductAlgebra.one_ne_zero_of_zero Q _), fun h => Or.inl h.symm⟩

/-- `T^λ_α` is the sum of the blocks of weight `α`. -/
theorem toSubmodule_weightPart_eq_iSup (α : X) :
    (TensorProductAlgebra.weightPart W Q lam α).toSubmodule =
      ⨆ (ν : Multiset I) (_ : ∑ m, lam m - (ν.map W.root).sum = α), LinearMap.range
        (LinearMap.single k
          (fun ν : Multiset I =>
            TensorProductAlgebra Q (fun m i => (W.coroot i (lam m)).toNat) ν) ν) :=
  TensorProductAlgebra.toSubmodule_weightPart_eq_iSup Q W lam α

/-- `T^λ` is the sum of the subalgebras `T^λ_α`. -/
theorem iSup_toSubmodule_weightPart :
    ⨆ α : X, (TensorProductAlgebra.weightPart W Q lam α).toSubmodule =
      (TensorProductAlgebra.total Q (fun m i => (W.coroot i (lam m)).toNat)).toSubmodule :=
  TensorProductAlgebra.iSup_toSubmodule_weightPart Q W lam

/-- For linearly independent simple roots a weight has at most one block, and `T^λ_α`, for the
weight `α` of the block of `ν`, is that block `KLR.TensorProductAlgebra Q n ν` alone, with
`n m i = ⟨h_i, λ_m⟩`. -/
theorem toSubmodule_weightPart_eq_range_single (hW : LinearIndependent ℤ W.root)
    (ν : Multiset I) :
    (TensorProductAlgebra.weightPart W Q lam (∑ m, lam m - (ν.map W.root).sum)).toSubmodule =
      LinearMap.range (LinearMap.single k
        (fun ν : Multiset I =>
          TensorProductAlgebra Q (fun m i => (W.coroot i (lam m)).toNat) ν) ν) :=
  TensorProductAlgebra.toSubmodule_weightPart_eq_range_single Q W lam hW ν

end Weight

section WeightSl2

open QuantumGroup

variable (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k) {l : ℕ} (lam : Fin l → ℤ)

/-- For `𝔰𝔩₂` the sum of the simple roots of `n` black strands is `2 n`. -/
theorem sum_map_root_sl2 (ν : Multiset (Fin 1)) :
    (ν.map WeightLattice.sl2.root).sum = 2 * (Multiset.card ν : ℤ) := by
  have h : WeightLattice.sl2.root = fun _ => (2 : ℤ) := rfl
  rw [h, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_comm]

/-- For `𝔰𝔩₂` the weight of a diagram is `λ - 2 n` for its number `n` of black strands:
`T^λ_{λ - 2n} = T^λ_n`. -/
theorem weightPart_sl2_eq_strandPart (n : ℕ) :
    TensorProductAlgebra.weightPart WeightLattice.sl2 Q lam (∑ m, lam m - 2 * (n : ℤ)) =
      TensorProductAlgebra.strandPart Q
        (fun m i => (WeightLattice.sl2.coroot i (lam m)).toNat) n := by
  refine le_antisymm (TensorProductAlgebra.weightPart_le_strandPart Q _ lam fun ν hν => ?_)
    (TensorProductAlgebra.strandPart_le_weightPart Q _ lam fun ν hν => ?_)
  · rw [sum_map_root_sl2] at hν
    have h := sub_right_injective hν
    exact_mod_cast mul_left_cancel₀ (two_ne_zero' ℤ) h
  · rw [sum_map_root_sl2, hν]

/-- For `𝔰𝔩₂`, `T^λ_α = 0` when `λ - α` is odd: no sum of simple roots is odd. -/
theorem weightPart_sl2_eq_bot (α : ℤ) (hα : ∀ n : ℤ, ∑ m, lam m - α ≠ 2 * n) :
    TensorProductAlgebra.weightPart WeightLattice.sl2 Q lam α = ⊥ := by
  refine le_antisymm (fun x hx => ?_) bot_le
  rw [NonUnitalAlgebra.mem_bot]
  funext ν
  refine hx.2 ν fun h => hα (Multiset.card ν) ?_
  rw [sum_map_root_sl2] at h
  rw [← h]
  ring

/-- One red strand of weight `2` and one black strand, for `𝔰𝔩₂`: the diagram `e(s)` with the
black strand on the right of the red strand is not zero and has weight `0 = 2 - α`; it does not
lie in `T^λ_2`, the part of the empty diagram. -/
theorem single_idem_mem_weightPart_sl2 [Nontrivial k]
    (s : StendhalTriple (fun (m : Fin 1) (i : Fin 1) =>
      (WeightLattice.sl2.coroot i ((fun _ : Fin 1 => (2 : ℤ)) m)).toNat) ({0} : Multiset (Fin 1)))
    (hs : s.kappa 0 = 0) (α : ℤ) :
    (Pi.single {0} (TensorProductAlgebra.idem Q _ s) :
      ∀ ν : Multiset (Fin 1), TensorProductAlgebra Q (fun (m : Fin 1) (i : Fin 1) =>
        (WeightLattice.sl2.coroot i ((fun _ : Fin 1 => (2 : ℤ)) m)).toNat) ν) ∈
        TensorProductAlgebra.weightPart WeightLattice.sl2 Q (fun _ : Fin 1 => (2 : ℤ)) α ↔
      α = 0 := by
  have h0 : TensorProductAlgebra.idem Q _ s ≠ 0 := fun h => by
    have h1 := congrArg (TensorProductAlgebra.dualRep Q _ 0 rfl) h
    rw [TensorProductAlgebra.dualRep_idem Q _ 0 rfl hs, map_zero] at h1
    exact one_ne_zero (congrArg TrivSqZeroExt.fst h1)
  rw [TensorProductAlgebra.single_mem_weightPart_iff]
  have h2 : (({0} : Multiset (Fin 1)).map WeightLattice.sl2.root).sum = 2 := rfl
  rw [h2]
  constructor
  · rintro (h | h)
    · rw [← h]
      simp
    · exact absurd h h0
  · rintro rfl
    exact Or.inl (by simp)

end WeightSl2

end KLR.TensorProductTotalSanity
