import Canon.LambdaLattice.Dual
import Canon.Lemmas.LambdaLattice.Dual
import Canon.Lemmas.LambdaLattice.DualShift
import Canon.Lemmas.LambdaLattice.IndexTwoShift
import Canon.Lemmas.LambdaLattice.Tensor
import Canon.Lemmas.LambdaLattice.Trivial
import Canon.Lemmas.LambdaLattice.ToCommutingSquares
import Canon.Lemmas.TensorTower.Torus
import Canon.Subfactor.Witnesses.DualStandardInvariant

/-!
# Tests of the dual of a λ-lattice

* The lattices of index one and two and the tensor lattices are their own duals.
* The lattices of a crossed product by `S₃` and of its basic construction are each the dual of
  the other and are not isomorphic: the functions on the group against the group algebra.
* A dual is unique up to isomorphism, and a tracial λ-lattice is the dual of its dual, which
  sits two steps up in it.
-/

namespace CommutingSquareLattice.DualSanity

open LambdaLattice

/-- The λ-lattice of a subfactor of index two is its own dual: the shift of the generators. -/
theorem indexTwo_isDual_self :
    indexTwo.toCommutingSquareLattice.IsDual indexTwo.toCommutingSquareLattice := by
  refine ⟨IndexTwoAlg.shift, IndexTwoAlg.shift_injective,
    fun i j x => IndexTwoAlg.shift_mem_block_iff.symm,
    fun i j y hy => IndexTwoAlg.exists_shift_eq hy, fun j hj => ?_, fun i j x y h => ?_,
    fun i j x y h => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    exact IndexTwoAlg.shift_jones_succ m
  · show IndexTwoAlg.shift (IndexTwoAlg.expect i j x) = IndexTwoAlg.expect (i + 1) (j + 1) y
    rw [IndexTwoAlg.shift_expect, h]
  · show IndexTwoAlg.shift (IndexTwoAlg.expect (i + 1) j x) =
      IndexTwoAlg.expect (i + 1 + 1) (j + 1) y
    rw [IndexTwoAlg.shift_expect, h]

/-- The trivial λ-lattice is its own dual. -/
theorem trivial_isDual_self :
    trivial.toCommutingSquareLattice.IsDual trivial.toCommutingSquareLattice := by
  refine ⟨StarAlgHom.id ℂ ℂ, fun _ _ h => h, fun i j x => ?_, fun i j y _ => ⟨y, rfl⟩,
    fun j hj => ?_, fun i j x y h => ?_, fun i j x y h => ?_⟩
  · simp [LambdaLattice.toCommutingSquareLattice, LambdaLattice.trivial]
  · simp [LambdaLattice.toCommutingSquareLattice, LambdaLattice.trivial, show j ≠ 0 by omega]
  · exact h
  · exact h

/-- The trivial λ-lattice is not the dual of that of index two. -/
theorem not_isDual_indexTwo_trivial :
    ¬ indexTwo.toCommutingSquareLattice.IsDual trivial.toCommutingSquareLattice := by
  rintro ⟨ψ, -, hmem, hsurj, -⟩
  obtain ⟨x, hx⟩ := hsurj 0 2 (IndexTwoAlg.gen 1)
    (IndexTwoAlg.gen_mem_block.2 ⟨le_rfl, by norm_num⟩)
  have h : ψ x ∈ (⊥ : StarSubalgebra ℂ IndexTwoAlg) := by
    have : x = algebraMap ℂ ℂ x := rfl
    rw [this, AlgHomClass.commutes]
    exact algebraMap_mem _ _
  rw [hx, ← IndexTwoAlg.block_eq_bot (i := 1) (j := 2) le_rfl] at h
  have := IndexTwoAlg.gen_mem_block.1 h
  omega

/-- The dual has the dimensions of the algebras one step up. -/
theorem finrank_alg_eq {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅] {L : CommutingSquareLattice 𝔄}
    {L' : CommutingSquareLattice 𝔅} (h : L.IsDual L') (i j : ℕ) :
    Module.finrank ℂ (L'.alg i j) = Module.finrank ℂ (L.alg (i + 1) (j + 1)) := by
  obtain ⟨ψ, hinj, hmem, hsurj, -⟩ := h
  let f : L'.alg i j →ₗ[ℂ] L.alg (i + 1) (j + 1) :=
    { toFun := fun x => ⟨ψ x, (hmem i j x).1 x.2⟩
      map_add' := fun x y => Subtype.ext (map_add ψ _ _)
      map_smul' := fun c x => Subtype.ext (map_smul ψ c _) }
  refine (LinearEquiv.ofBijective f ⟨fun x y hxy => Subtype.ext (hinj (congrArg Subtype.val hxy)),
    fun y => ?_⟩).finrank_eq
  obtain ⟨x, hx⟩ := hsurj i j y y.2
  exact ⟨⟨x, (hmem i j x).2 (hx ▸ y.2)⟩, Subtype.ext hx⟩

/-- The shift of the sites carries the algebra of an interval onto that of the next one. -/
theorem shift_mem_interval_iff {n : ℕ} [NeZero n] (i j : ℕ) (x : TensorTower n) :
    x ∈ TensorTower.interval n i j ↔
      TensorTower.shift n x ∈ TensorTower.interval n (i + 1) (j + 1) := by
  have hIco : (Finset.Ico i j).map TensorTower.succEmb = Finset.Ico (i + 1) (j + 1) :=
    Finset.map_add_right_Ico i j 1
  constructor
  · intro hx
    have h := TensorTower.relabel_mem_loc TensorTower.succEmb hx
    rwa [hIco] at h
  · intro hx
    obtain ⟨y, hy, hxy⟩ := TensorTower.exists_relabel_eq TensorTower.succEmb (T := Finset.Ico i j)
      (y := TensorTower.shift n x) (by rw [hIco]; exact hx)
    rwa [← TensorTower.shift_injective hxy]

/-- The tensor λ-lattice is its own dual: the shift of the sites by one. -/
theorem tensorLattice_isDual_self (n : ℕ) [NeZero n] :
    (tensorLattice n).toCommutingSquareLattice.IsDual
      (tensorLattice n).toCommutingSquareLattice := by
  have hsurj : ∀ i j, ∀ y ∈ TensorTower.interval n (i + 1) (j + 1),
      ∃ x, TensorTower.shift n x = y := by
    intro i j y hy
    obtain ⟨x, -, hx⟩ := TensorTower.exists_relabel_eq TensorTower.succEmb
      (T := Finset.Ico i j) (y := y) (by
        rw [show (Finset.Ico i j).map TensorTower.succEmb = Finset.Ico (i + 1) (j + 1) from
          Finset.map_add_right_Ico i j 1]
        exact hy)
    exact ⟨x, hx⟩
  have hc : ∀ i j x, TensorTower.shift n (TensorTower.intervalCond i j x) =
      TensorTower.intervalCond (i + 1) (j + 1) (TensorTower.shift n x) := by
    intro i j x
    refine ((tensorLattice n).cond_eq_of_tr_mul_eq
      ((shift_mem_interval_iff i j _).1 (TensorTower.intervalCond_mem i j x)) fun z hz => ?_).symm
    obtain ⟨w, rfl⟩ := hsurj i j z hz
    show TensorTower.tr (TensorTower.shift n _ * TensorTower.shift n w) =
      TensorTower.tr (TensorTower.shift n x * TensorTower.shift n w)
    rw [← map_mul, ← map_mul, TensorTower.tr_shift, TensorTower.tr_shift]
    exact TensorTower.tr_intervalCond_mul i j x w ((shift_mem_interval_iff i j w).2 hz)
  refine ⟨TensorTower.shift n, TensorTower.shift_injective,
    fun i j x => shift_mem_interval_iff i j x, hsurj,
    fun j hj => TensorTower.shift_jones hj, fun i j x y h => ?_, fun i j x y h => ?_⟩
  · show TensorTower.shift n (TensorTower.intervalCond i j x) =
      TensorTower.intervalCond (i + 1) (j + 1) y
    rw [hc, h]
  · show TensorTower.shift n (TensorTower.intervalCond (i + 1) j x) =
      TensorTower.intervalCond (i + 1 + 1) (j + 1) y
    rw [hc, h]

/-- Two duals of one λ-lattice are isomorphic. -/
theorem isomorphic_of_isDual {𝔄 𝔅 ℭ : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅] [Ring ℭ] [StarRing ℭ]
    [Algebra ℂ ℭ] [StarModule ℂ ℭ] {L : CommutingSquareLattice 𝔄}
    {L' : CommutingSquareLattice 𝔅} {L'' : CommutingSquareLattice ℭ} (h : L.IsDual L')
    (h' : L.IsDual L'') : L'.Isomorphic L'' :=
  h.isomorphic h'

/-- **The dual of the dual.** A tracial λ-lattice is the dual of each of its duals. -/
theorem isDual_dual {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅] {L : LambdaLattice 𝔄}
    {L' : CommutingSquareLattice 𝔅} (h : L.toCommutingSquareLattice.IsDual L') :
    L'.IsDual L.toCommutingSquareLattice :=
  h.symm_of_tracial

/-- The dual of the dual sits two steps up: its algebra `A i j` and its Jones projection `e j`
become `A (i + 2) (j + 2)` and `e (j + 2)`. -/
theorem exists_two_steps {𝔄 𝔅 ℭ : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅] [Ring ℭ] [StarRing ℭ] [Algebra ℂ ℭ]
    [StarModule ℂ ℭ] {L : CommutingSquareLattice 𝔄} {L' : CommutingSquareLattice 𝔅}
    {L'' : CommutingSquareLattice ℭ} (h : L.IsDual L') (h' : L'.IsDual L'') :
    ∃ θ : ℭ →⋆ₐ[ℂ] 𝔄, Function.Injective θ ∧
      (∀ i j x, x ∈ L''.alg i j ↔ θ x ∈ L.alg (i + 2) (j + 2)) ∧
      (∀ i j, ∀ y ∈ L.alg (i + 2) (j + 2), ∃ x ∈ L''.alg i j, θ x = y) ∧
      ∀ j, 1 ≤ j → θ (L''.e j) = L.e (j + 2) := by
  obtain ⟨ψ, hψ, hmem, hsurj, he, -⟩ := h
  obtain ⟨χ, hχ, hmem', hsurj', he', -⟩ := h'
  refine ⟨ψ.comp χ, hψ.comp hχ, fun i j x => (hmem' i j x).trans (hmem (i + 1) (j + 1) (χ x)),
    fun i j y hy => ?_, fun j hj => ?_⟩
  · obtain ⟨x, hx⟩ := hsurj (i + 1) (j + 1) y hy
    have hxm : x ∈ L'.alg (i + 1) (j + 1) := (hmem _ _ x).2 (hx ▸ hy)
    obtain ⟨z, hz⟩ := hsurj' i j x hxm
    exact ⟨z, (hmem' i j z).2 (hz ▸ hxm), by simp [hz, hx]⟩
  · simp [he' j hj, he (j + 1) (by omega)]

/-- **A pair of duals that are not isomorphic**: the standard invariants of `N ⊆ N ⋊ S₃` and of
its basic construction, of index six. Each is the dual of the other. The first has the functions
on the group at `(0, 2)`, its dual the group algebra. -/
theorem exists_isDual_not_isomorphic :
    ∃ (𝔄 𝔅 : Type) (_ : Ring 𝔄) (_ : StarRing 𝔄) (_ : Algebra ℂ 𝔄) (_ : StarModule ℂ 𝔄)
      (_ : Ring 𝔅) (_ : StarRing 𝔅) (_ : Algebra ℂ 𝔅) (_ : StarModule ℂ 𝔅) (L : LambdaLattice 𝔄)
      (L' : CommutingSquareLattice 𝔅),
      L.toCommutingSquareLattice.IsDual L' ∧ L'.IsDual L.toCommutingSquareLattice ∧
        L.modulus ^ 2 = 6 ∧ ¬ L.toCommutingSquareLattice.Isomorphic L' ∧
        ¬ L.toCommutingSquareLattice.IsDual L.toCommutingSquareLattice ∧
        (∀ x ∈ L.alg 0 2, ∀ y ∈ L.alg 0 2, x * y = y * x) ∧
        ∃ x ∈ L'.alg 0 2, ∃ y ∈ L'.alg 0 2, x * y ≠ y * x := by
  obtain ⟨H, k₁, k₂, k₃, N, M, M₁, 𝔄, 𝔅, i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄, G, G', hidx, hirr, hG,
    -, hd, hd', hne, hcomm, hnot⟩ := Subfactor.exists_isDual_not_isomorphic
  obtain ⟨hN, hM, -, hfin⟩ :=
    Subfactor.StandardInvariantSanity.isIIOneFactor_and_index_ne_top hG
  obtain ⟨L, rfl⟩ :=
    (Subfactor.StandardInvariantSanity.exists_toCommutingSquareLattice_eq_iff_isExtremal hG).2
      (hirr.isExtremal hN hM hfin)
  have h6 : L.modulus ^ 2 = 6 := by
    have h := Subfactor.StandardInvariantSanity.jonesIndex_eq hG
    rw [hidx] at h
    have h' := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_ofReal (sq_nonneg _)] at h'
    simpa using h'.symm
  exact ⟨𝔄, 𝔅, i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄, L, G', hd, hd', h6, hne,
    fun hs => hne (hs.isomorphic hd), hcomm, hnot⟩

/-- The dual of a λ-lattice with commutative `A 0 2` need not have one. -/
theorem exists_isDual_comm_not_comm :
    ∃ (𝔄 𝔅 : Type) (_ : Ring 𝔄) (_ : StarRing 𝔄) (_ : Algebra ℂ 𝔄) (_ : StarModule ℂ 𝔄)
      (_ : Ring 𝔅) (_ : StarRing 𝔅) (_ : Algebra ℂ 𝔅) (_ : StarModule ℂ 𝔅)
      (L : CommutingSquareLattice 𝔄) (L' : CommutingSquareLattice 𝔅),
      L.IsDual L' ∧ (∀ x ∈ L.alg 0 2, ∀ y ∈ L.alg 0 2, x * y = y * x) ∧
        ∃ x ∈ L'.alg 0 2, ∃ y ∈ L'.alg 0 2, x * y ≠ y * x := by
  obtain ⟨𝔄, 𝔅, i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄, L, L', hd, -, -, -, -, hcomm, hnot⟩ :=
    exists_isDual_not_isomorphic
  exact ⟨𝔄, 𝔅, i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄, L.toCommutingSquareLattice, L', hd, hcomm, hnot⟩

/-- A tracial λ-lattice need not be its own dual. -/
theorem exists_not_isDual_self :
    ∃ (𝔄 : Type) (_ : Ring 𝔄) (_ : StarRing 𝔄) (_ : Algebra ℂ 𝔄) (_ : StarModule ℂ 𝔄)
      (L : LambdaLattice 𝔄),
      ¬ L.toCommutingSquareLattice.IsDual L.toCommutingSquareLattice := by
  obtain ⟨𝔄, 𝔅, i₁, i₂, i₃, i₄, -, -, -, -, L, -, -, -, -, -, hn, -⟩ :=
    exists_isDual_not_isomorphic
  exact ⟨𝔄, i₁, i₂, i₃, i₄, L, hn⟩

end CommutingSquareLattice.DualSanity
