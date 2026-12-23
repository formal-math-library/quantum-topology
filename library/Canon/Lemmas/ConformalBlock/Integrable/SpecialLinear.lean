/-
Integrable highest weight modules of affine `sl_N` on Laurent series exist.
-/
import Canon.Lemmas.ConformalBlock.Integrable.RootLoops
import Mathlib.Algebra.BigOperators.Fin

/-!
# Integrable highest weight modules of affine `sl_N`

For a level `K` and a dominant weight of `sl_N` whose value on the coroot of the highest root is at
most `K`, the irreducible highest weight module of the affine Lie algebra of traceless matrices on
Laurent series with the trace form is smooth and integrable: all root vectors act locally
nilpotently.

## Main results

* `LieAlgebra.AffineLaurent.exists_integrable_highestWeight`: the weight as a tuple `l` on the
  diagonal.
* `LieAlgebra.AffineLaurent.exists_integrable_highestWeight_sl`: the weight by its values on the
  simple coroots.
-/

noncomputable section

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.AffineLaurent

open SpecialLinear LaurentSeries

section Loop

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M]
  (ρ : LevelModule hκ hκs ℓ M)

/-- A multiple of the centre does not change a bracket. -/
theorem add_smul_center_lie (a : ℂ) (u w : AffineLaurent κ hκ hκs) :
    ⁅u + a • center hκ hκs, w⁆ = ⁅u, w⁆ := by
  rw [add_lie, smul_lie, center_lie, smul_zero, add_zero]

/-- The action of an element plus a multiple of the centre. -/
theorem add_smul_center_apply (a : ℂ) (u : AffineLaurent κ hκ hκs) (w : M) :
    ρ.toLieHom (u + a • center hκ hκs) w = ρ.toLieHom u w + (a * ℓ) • w := by
  rw [map_add, map_smul, ρ.map_center, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, Module.End.one_apply, smul_smul]

/-- A vector killed by the loops of `x - a y` and of `y` is killed by that of `x`. -/
theorem loop_apply_eq_zero_of_sub_smul {f : LaurentSeries ℂ} {x y : g} {a : ℂ} {w : M}
    (hxy : ρ.toLieHom (loop hκ hκs (f ⊗ₜ (x - a • y))) w = 0)
    (hy : ρ.toLieHom (loop hκ hκs (f ⊗ₜ y)) w = 0) :
    ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) w = 0 := by
  rw [← sub_add_cancel x (a • y), TensorProduct.tmul_add, TensorProduct.tmul_smul, map_add,
    map_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hxy, hy, smul_zero,
    add_zero]

/-- A vector killed by the loops of the series `f - a h` and `h` is killed by that of `f`. -/
theorem loop_apply_eq_zero_of_sub_smul_left {f h : LaurentSeries ℂ} {x : g} {a : ℂ} {w : M}
    (hfh : ρ.toLieHom (loop hκ hκs ((f - a • h) ⊗ₜ x)) w = 0)
    (hh : ρ.toLieHom (loop hκ hκs (h ⊗ₜ x)) w = 0) :
    ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) w = 0 := by
  rw [← sub_add_cancel f (a • h), TensorProduct.add_tmul, ← TensorProduct.smul_tmul', map_add,
    map_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hfh, hh, smul_zero,
    add_zero]

end Loop

section Grading

variable {N : ℕ}

/-- The traceless matrices with `X i j = 0` for `i - j > p`. -/
def matrixFiltration (N : ℕ) (p : ℤ) : Submodule ℂ (sl (Fin N) ℂ) where
  carrier := {X | ∀ i j : Fin N, p < (i : ℤ) - j → X.1 i j = 0}
  add_mem' := fun {X Y} hX hY i j h => by simp [hX i j h, hY i j h]
  zero_mem' := fun i j _ => rfl
  smul_mem' := fun c X hX i j h => by simp [hX i j h]

/-- Membership in the filtration. -/
theorem mem_matrixFiltration {p : ℤ} {X : sl (Fin N) ℂ} :
    X ∈ matrixFiltration N p ↔ ∀ i j : Fin N, p < (i : ℤ) - j → X.1 i j = 0 :=
  Iff.rfl

/-- The filtration is respected by products. -/
theorem mul_apply_eq_zero_of_mem_matrixFiltration {p q : ℤ} {X Y : sl (Fin N) ℂ}
    (hX : X ∈ matrixFiltration N p) (hY : Y ∈ matrixFiltration N q) {i j : Fin N}
    (h : p + q < (i : ℤ) - j) : (X.1 * Y.1) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases lt_or_ge p ((i : ℤ) - k) with hp | hp
  · rw [hX i k hp, zero_mul]
  · rw [hY k j (by omega), mul_zero]

/-- The filtration is respected by the bracket. -/
theorem lie_mem_matrixFiltration {p q : ℤ} {X Y : sl (Fin N) ℂ}
    (hX : X ∈ matrixFiltration N p) (hY : Y ∈ matrixFiltration N q) :
    ⁅X, Y⁆ ∈ matrixFiltration N (p + q) := fun i j h => by
  simp [LieRing.of_associative_ring_bracket, mul_apply_eq_zero_of_mem_matrixFiltration hX hY h,
    mul_apply_eq_zero_of_mem_matrixFiltration hY hX (by omega : q + p < (i : ℤ) - j)]

/-- The trace of a product of negative total degree vanishes. -/
theorem trace_mul_eq_zero_of_mem_matrixFiltration {p q : ℤ} {X Y : sl (Fin N) ℂ}
    (hX : X ∈ matrixFiltration N p) (hY : Y ∈ matrixFiltration N q) (h : p + q < 0) :
    (X.1 * Y.1).trace = 0 :=
  Finset.sum_eq_zero fun i _ => by
    simp [mul_apply_eq_zero_of_mem_matrixFiltration hX hY (i := i) (j := i) (by omega)]

/-- The traceless diagonal matrices. -/
def diagonalPart (N : ℕ) : Submodule ℂ (sl (Fin N) ℂ) where
  carrier := {X | ∀ i j : Fin N, i ≠ j → X.1 i j = 0}
  add_mem' := fun {X Y} hX hY i j h => by simp [hX i j h, hY i j h]
  zero_mem' := fun i j _ => rfl
  smul_mem' := fun c X hX i j h => by simp [hX i j h]

/-- The strictly lower triangular matrices. -/
def lowerPart (N : ℕ) : Submodule ℂ (sl (Fin N) ℂ) where
  carrier := {X | ∀ i j : Fin N, i ≤ j → X.1 i j = 0}
  add_mem' := fun {X Y} hX hY i j h => by simp [hX i j h, hY i j h]
  zero_mem' := fun i j _ => rfl
  smul_mem' := fun c X hX i j h => by simp [hX i j h]

/-- The strictly lower triangular matrices form a subalgebra. -/
theorem lie_mem_lowerPart {X Y : sl (Fin N) ℂ} (hX : X ∈ lowerPart N) (hY : Y ∈ lowerPart N) :
    ⁅X, Y⁆ ∈ lowerPart N := fun i j hij => by
  have h : ∀ {A B : sl (Fin N) ℂ}, A ∈ lowerPart N → B ∈ lowerPart N → (A.1 * B.1) i j = 0 :=
    fun {A B} hA hB => by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      rcases le_or_gt i k with hk | hk
      · simp [hA i k hk]
      · simp [hB k j (hk.le.trans hij)]
  simp [LieRing.of_associative_ring_bracket, h hX hY, h hY hX]

/-- A product with a diagonal matrix on the left. -/
theorem diagonalPart_mul_apply {X : sl (Fin N) ℂ} (hX : X ∈ diagonalPart N)
    (Y : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) : (X.1 * Y) i j = X.1 i i * Y i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i (fun k _ hk => by rw [hX i k hk.symm, zero_mul])
    (fun h => absurd (Finset.mem_univ i) h)]

/-- A product with a diagonal matrix on the right. -/
theorem mul_diagonalPart_apply {X : sl (Fin N) ℂ} (hX : X ∈ diagonalPart N)
    (Y : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) : (Y * X.1) i j = Y i j * X.1 j j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j (fun k _ hk => by rw [hX k j hk, mul_zero])
    (fun h => absurd (Finset.mem_univ j) h)]

/-- Diagonal matrices normalise the lower triangular ones. -/
theorem diagonalPart_lie_mem_lowerPart {X Y : sl (Fin N) ℂ} (hX : X ∈ diagonalPart N)
    (hY : Y ∈ lowerPart N) : ⁅X, Y⁆ ∈ lowerPart N := fun i j hij => by
  simp [LieRing.of_associative_ring_bracket, diagonalPart_mul_apply hX, mul_diagonalPart_apply hX,
    hY i j hij]

/-- Diagonal matrices commute. -/
theorem diagonalPart_lie_diagonalPart {X Y : sl (Fin N) ℂ} (hX : X ∈ diagonalPart N)
    (hY : Y ∈ diagonalPart N) : ⁅X, Y⁆ = 0 := by
  ext i j
  simp only [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, Matrix.sub_apply,
    diagonalPart_mul_apply hX, mul_diagonalPart_apply hX, ZeroMemClass.coe_zero, Matrix.zero_apply]
  rcases eq_or_ne i j with rfl | h
  · ring
  · rw [hY i j h]; ring

/-- The diagonal of a traceless matrix, as a traceless matrix. -/
def diagonalOf (X : sl (Fin N) ℂ) : sl (Fin N) ℂ :=
  ⟨Matrix.diagonal fun i => X.1 i i, by
    have h : X.1.trace = 0 := X.2
    show (Matrix.diagonal fun i => X.1 i i).trace = 0
    rw [Matrix.trace_diagonal]
    exact h⟩

/-- The strictly lower triangle of a matrix, as a traceless matrix. -/
def lowerOf (X : sl (Fin N) ℂ) : sl (Fin N) ℂ :=
  ⟨Matrix.of fun i j => if j < i then X.1 i j else 0, by
    show Matrix.trace (Matrix.of fun i j => if j < i then X.1 i j else 0) = 0
    exact Finset.sum_eq_zero fun i _ => by simp⟩

/-- Matrices are lower triangular plus diagonal plus of negative degree. -/
theorem lowerPart_sup_diagonalPart_sup_eq_top :
    lowerPart N ⊔ diagonalPart N ⊔ matrixFiltration N (-1) = ⊤ := by
  refine eq_top_iff.2 fun X _ => ?_
  rw [show X = lowerOf X + diagonalOf X + (X - lowerOf X - diagonalOf X) by abel]
  refine add_mem (Submodule.mem_sup_left (add_mem (Submodule.mem_sup_left fun i j h => ?_)
    (Submodule.mem_sup_right fun i j h => ?_))) (Submodule.mem_sup_right fun i j h => ?_)
  · simp [lowerOf, not_lt.2 h]
  · simp [diagonalOf, h]
  · rcases eq_or_ne i j with rfl | hne
    · simp [lowerOf, diagonalOf]
    · have hlt : j < i := lt_of_le_of_ne (Fin.le_def.2 (by omega)) hne.symm
      simp [lowerOf, diagonalOf, hne, hlt]

/-- Degree zero is diagonal plus negative degree. -/
theorem matrixFiltration_zero_le :
    matrixFiltration N 0 ≤ diagonalPart N ⊔ matrixFiltration N (-1) := fun X hX => by
  rw [← add_sub_cancel (diagonalOf X) X]
  refine add_mem (Submodule.mem_sup_left fun i j h => by simp [diagonalOf, h])
    (Submodule.mem_sup_right fun i j h => ?_)
  rcases eq_or_ne i j with rfl | hne
  · simp [diagonalOf]
  · have h0 : (0 : ℤ) < (i : ℤ) - j := by
      have : (i : ℕ) ≠ (j : ℕ) := fun h' => hne (Fin.ext h')
      omega
    simp [diagonalOf, hne, hX i j h0]

/-- The linear form of a tuple on the diagonal. -/
def diagonalForm (l : Fin N → ℂ) : sl (Fin N) ℂ →ₗ[ℂ] ℂ where
  toFun X := ∑ i, l i * X.1 i i
  map_add' X Y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c X := by simp [Finset.mul_sum, mul_left_comm]

/-- The form of a coroot. -/
theorem diagonalForm_singleSubSingle (l : Fin N → ℂ) {i j : Fin N} :
    diagonalForm l (singleSubSingle i j (1 : ℂ)) = l i - l j := by
  simp [diagonalForm, mul_sub, Finset.sum_sub_distrib, Matrix.single_apply]

/-- The coroot matrices are diagonal. -/
theorem singleSubSingle_mem_diagonalPart (i j : Fin N) :
    singleSubSingle i j (1 : ℂ) ∈ diagonalPart N := fun a b hab => by
  simp only [val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply]
  rw [if_neg, if_neg, sub_zero] <;> exact fun h => hab (h.1.symm.trans h.2)

/-- A subspace contains a matrix when it contains its diagonal and the root matrices of its
non-zero entries. -/
theorem mem_of_single_mem {W : Submodule ℂ (sl (Fin N) ℂ)} {X : sl (Fin N) ℂ}
    (hd : diagonalOf X ∈ W)
    (h : ∀ i j (hij : i ≠ j), X.1 i j ≠ 0 → single i j hij (1 : ℂ) ∈ W) : X ∈ W := by
  have hX : diagonalOf X + ∑ p : {p : Fin N × Fin N // p.1 ≠ p.2},
      X.1 p.1.1 p.1.2 • single p.1.1 p.1.2 p.2 (1 : ℂ) = X := by
    ext i j
    simp only [AddMemClass.coe_add, AddSubmonoidClass.coe_finsetSum, Matrix.add_apply,
      Matrix.sum_apply]
    rcases eq_or_ne i j with rfl | hij
    · rw [Finset.sum_eq_zero fun p _ => ?_, add_zero]
      · simp [diagonalOf]
      · have : ¬(p.1.1 = i ∧ p.1.2 = i) := fun e => p.2 (e.1.trans e.2.symm)
        simp [this]
    · rw [Finset.sum_eq_single ⟨(i, j), hij⟩ (fun p _ hp => ?_)
        (fun hn => absurd (Finset.mem_univ _) hn)]
      · simp [diagonalOf, hij]
      · have : ¬(p.1.1 = i ∧ p.1.2 = j) := fun e => hp (Subtype.ext (Prod.ext e.1 e.2))
        simp [this]
  rw [← hX]
  refine add_mem hd (sum_mem fun p _ => ?_)
  rcases eq_or_ne (X.1 p.1.1 p.1.2) 0 with h0 | h0
  · rw [h0, zero_smul]; exact zero_mem _
  · exact Submodule.smul_mem _ _ (h _ _ p.2 h0)

/-- The diagonal of a matrix is diagonal. -/
theorem diagonalOf_mem_diagonalPart (X : sl (Fin N) ℂ) : diagonalOf X ∈ diagonalPart N :=
  fun i j h => by simp [diagonalOf, h]

/-- A traceless matrix is diagonal up to root matrices. -/
theorem diagonalPart_sup_span_single_eq_top :
    diagonalPart N ⊔ Submodule.span ℂ
      (Set.range fun p : {p : Fin N × Fin N // p.1 ≠ p.2} => single p.1.1 p.1.2 p.2 (1 : ℂ)) = ⊤ :=
  eq_top_iff.2 fun X _ => mem_of_single_mem
    (Submodule.mem_sup_left (diagonalOf_mem_diagonalPart X))
    fun i j hij _ => Submodule.mem_sup_right (Submodule.subset_span ⟨⟨(i, j), hij⟩, rfl⟩)

/-- The diagonal traceless matrices are spanned by coroots. -/
theorem diagonalPart_le_span_singleSubSingle {n : ℕ} :
    diagonalPart (n + 1) ≤ Submodule.span ℂ
      (Set.range fun i : Fin (n + 1) => singleSubSingle i (Fin.last n) (1 : ℂ)) := fun X hX => by
  have h : ∑ i, X.1 i i • singleSubSingle i (Fin.last n) (1 : ℂ) = X := by
    ext a b
    simp only [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]
    have htr : ∑ i, X.1 i i = 0 := X.2
    rcases eq_or_ne a b with rfl | hab
    · simp [Matrix.single_apply, mul_sub, Finset.sum_sub_distrib, htr]
    · rw [hX a b hab]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [singleSubSingle_mem_diagonalPart i (Fin.last n) a b hab, -val_singleSubSingle]
  exact h ▸ sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The diagonal traceless matrices are spanned by the simple coroots. -/
theorem diagonalPart_le_span_coroot {n : ℕ} :
    diagonalPart (n + 2) ≤ Submodule.span ℂ
      (Set.range fun i : Fin (n + 1) => singleSubSingle i.castSucc i.succ (1 : ℂ)) := by
  refine diagonalPart_le_span_singleSubSingle.trans (Submodule.span_le.2 ?_)
  rintro _ ⟨a, rfl⟩
  induction a using Fin.reverseInduction with
  | last =>
    show singleSubSingle (Fin.last (n + 1)) (Fin.last (n + 1)) (1 : ℂ) ∈ Submodule.span ℂ _
    rw [show singleSubSingle (Fin.last (n + 1)) (Fin.last (n + 1)) (1 : ℂ) = 0 by ext1; simp]
    exact zero_mem _
  | cast a ih =>
    show singleSubSingle a.castSucc (Fin.last (n + 1)) (1 : ℂ) ∈ Submodule.span ℂ _
    rw [show singleSubSingle a.castSucc (Fin.last (n + 1)) (1 : ℂ) =
      singleSubSingle a.castSucc a.succ (1 : ℂ) +
        singleSubSingle a.succ (Fin.last (n + 1)) (1 : ℂ) by ext1; simp]
    exact add_mem (Submodule.subset_span ⟨a, rfl⟩) ih

end Grading

section Singular

variable {N : ℕ} {κ : LinearMap.BilinForm ℂ (sl (Fin N) ℂ)}
  {hκ : κ.lieInvariant (sl (Fin N) ℂ)} {hκs : κ.IsSymm}
  (htr : ∀ X Y : sl (Fin N) ℂ, κ X Y = (X.1 * Y.1).trace)


/-- The raising elements without the component of a simple root `(i, i')`. -/
def raisingAvoiding (i i' : Fin N) : Submodule ℂ (AffineLaurent κ hκ hκs) :=
  Submodule.span ℂ ({u | ∃ f x, (∀ n ≤ 0, f.coeff n = 0) ∧ u = (loop (g := sl (Fin N) ℂ) (κ := κ) hκ hκs) (f ⊗ₜ x)} ∪
    {u | ∃ x ∈ matrixFiltration N (-1), x.1 i i' = 0 ∧ u = (loop (g := sl (Fin N) ℂ) (κ := κ) hκ hκs) (1 ⊗ₜ x)})

/-- The raising elements without a simple root component are stable under the opposite root
vector. -/
theorem rootLoop_lie_mem_raisingAvoiding {i i' : Fin N} (h : i ≠ i')
    (hadj : (i' : ℕ) = (i : ℕ) + 1) {u : (AffineLaurent κ hκ hκs)}
    (hu : u ∈ raisingAvoiding (hκ := hκ) (hκs := hκs) i i') :
    ⁅rootLoop hκ hκs i' i h.symm 0, u⁆ ∈ raisingAvoiding i i' := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    rw [rootLoop, HahnSeries.single_zero_one]
    rcases hu with ⟨f, x, hf, rfl⟩ | ⟨x, hx, hxi, rfl⟩
    · rw [loop_one_lie_loop]
      exact Submodule.subset_span (Or.inl ⟨f, _, hf, rfl⟩)
    · rw [loop_one_lie_loop]
      refine Submodule.subset_span (Or.inr ⟨_, ?_, ?_, rfl⟩)
      · intro a b hab
        simp only [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
          Matrix.sub_apply, val_single]
        have h1 : (Matrix.single i' i (1 : ℂ) * x.1) a b = 0 := by
          rcases eq_or_ne a i' with rfl | ha
          · rw [Matrix.single_mul_apply_same, one_mul]
            rcases eq_or_ne b a with rfl | hb
            · exact hxi
            · exact hx i b (by
                have : (b : ℕ) ≠ (a : ℕ) := fun h' => hb (Fin.ext h')
                omega)
          · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ ha]
        have h2 : (x.1 * Matrix.single i' i (1 : ℂ)) a b = 0 := by
          rcases eq_or_ne b i with rfl | hb
          · rw [Matrix.mul_single_apply_same, mul_one]
            rcases eq_or_ne a b with rfl | ha
            · exact hxi
            · exact hx a i' (by
                have : (a : ℕ) ≠ (b : ℕ) := fun h' => ha (Fin.ext h')
                omega)
          · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hb]
        rw [h1, h2, sub_zero]
      · simp only [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
          Matrix.sub_apply, val_single]
        rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ h,
          Matrix.mul_single_apply_of_ne _ _ _ _ _ h.symm, sub_zero]
  | zero => rw [lie_zero]; exact zero_mem _
  | add _ _ _ _ ha hb => rw [lie_add]; exact add_mem ha hb
  | smul _ _ _ ha => rw [lie_smul]; exact Submodule.smul_mem _ _ ha

/-- The raising elements without the component of the affine simple root, for the first and last
indices `a` and `b`. -/
def raisingAvoidingAffine (a b : Fin N) : Submodule ℂ (AffineLaurent κ hκ hκs) :=
  Submodule.span ℂ ({u | ∃ f x, (∀ n ≤ 1, f.coeff n = 0) ∧ u = (loop (g := sl (Fin N) ℂ) (κ := κ) hκ hκs) (f ⊗ₜ x)} ∪
    {u | ∃ f x, (∀ n ≤ 0, f.coeff n = 0) ∧ x.1 b a = 0 ∧ u = (loop (g := sl (Fin N) ℂ) (κ := κ) hκ hκs) (f ⊗ₜ x)} ∪
    {u | ∃ x ∈ matrixFiltration N (-1), u = (loop (g := sl (Fin N) ℂ) (κ := κ) hκ hκs) (1 ⊗ₜ x)})

include htr

/-- The raising elements without the affine simple root component are stable under the opposite
root vector. -/
theorem rootLoop_lie_mem_raisingAvoidingAffine {a b : Fin N} (h : a ≠ b) (ha : (a : ℕ) = 0)
    (hb : (b : ℕ) + 1 = N) {u : (AffineLaurent κ hκ hκs)}
    (hu : u ∈ raisingAvoidingAffine (hκ := hκ) (hκs := hκs) a b) :
    ⁅rootLoop hκ hκs a b h (-1), u⁆ ∈ raisingAvoidingAffine a b := by
  have hsh : ∀ {f : LaurentSeries ℂ} {n : ℤ} (m : ℤ), (∀ k ≤ m, f.coeff k = 0) → n + 1 ≤ m →
      (HahnSeries.single (-1 : ℤ) (1 : ℂ) * f).coeff n = 0 := fun {f n} m hf hn => by
    rw [show n = n + 1 + -1 by omega, HahnSeries.coeff_single_mul_add, one_mul, hf _ hn]
  have hres : ∀ f : LaurentSeries ℂ, f.coeff 1 = 0 →
      residuePairing ℂ (HahnSeries.single (-1 : ℤ) (1 : ℂ)) f = 0 := fun f hf => by
    by_contra hne
    obtain ⟨i, j, hij, -, hi, hj⟩ := exists_coeff_ne_zero_of_residuePairing_ne_zero hne
    rw [HahnSeries.coeff_single] at hi
    split at hi
    · exact hj (by rw [show j = 1 by omega]; exact hf)
    · exact hi rfl
  have hform : ∀ x : sl (Fin N) ℂ, κ (single a b h (1 : ℂ)) x = x.1 b a := fun x => by
    rw [htr, val_single, Matrix.trace, Finset.sum_eq_single a (fun i _ hi => by
      rw [Matrix.diag_apply, Matrix.single_mul_apply_of_ne _ _ _ _ _ hi])
      (fun h => absurd (Finset.mem_univ a) h), Matrix.diag_apply, Matrix.single_mul_apply_same,
      one_mul]
  have hbr : ∀ x : sl (Fin N) ℂ, (⁅single a b h (1 : ℂ), x⁆).1 b a = 0 := fun x => by
    simp only [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, Matrix.sub_apply,
      val_single]
    rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ h.symm,
      Matrix.mul_single_apply_of_ne _ _ _ _ _ h, sub_zero]
  induction hu using Submodule.span_induction with
  | mem u hu =>
    rw [rootLoop]
    rcases hu with (⟨f, x, hf, rfl⟩ | ⟨f, x, hf, hx, rfl⟩) | ⟨x, hx, rfl⟩
    · rw [loop_lie_loop, hres f (hf 1 le_rfl), zero_mul, zero_smul, add_zero]
      exact Submodule.subset_span (Or.inl (Or.inr
        ⟨_, _, fun n hn => hsh 1 hf (by omega), hbr x, rfl⟩))
    · rw [loop_lie_loop, hform, hx, mul_zero, zero_smul, add_zero,
        ← partOn_add_partOn (HahnSeries.single (-1 : ℤ) (1 : ℂ) * f), TensorProduct.add_tmul,
        TensorProduct.add_tmul, map_add, map_add, ← TensorProduct.smul_tmul', map_smul,
        show partOn (Set.Iio 0) (HahnSeries.single (-1 : ℤ) (1 : ℂ) * f) = 0 from
          HahnSeries.ext (funext fun n => by
            show ite _ _ _ = (0 : ℂ)
            split
            · next hn => exact hsh 0 hf (Int.add_one_le_iff.2 hn)
            · rfl),
        TensorProduct.zero_tmul, map_zero, zero_add]
      refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨_, ?_, rfl⟩)))
        (Submodule.subset_span (Or.inl (Or.inr ⟨_, _, fun n hn => ?_, hbr x, rfl⟩)))
      · intro i j hij
        simp only [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
          Matrix.sub_apply, val_single]
        have h1 : (Matrix.single a b (1 : ℂ) * x.1) i j = 0 := by
          rcases eq_or_ne i a with rfl | hi
          · rw [Matrix.single_mul_apply_same, one_mul]
            rw [show j = i from Fin.ext (by omega)]
            exact hx
          · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hi]
        have h2 : (x.1 * Matrix.single a b (1 : ℂ)) i j = 0 := by
          rcases eq_or_ne j b with rfl | hj
          · rw [Matrix.mul_single_apply_same, mul_one]
            rw [show i = j from Fin.ext (by omega)]
            exact hx
          · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hj]
        rw [h1, h2, sub_zero]
      · exact if_neg (not_lt.2 hn)
    · rw [loop_lie_loop, residuePairing_one_right, zero_mul, zero_smul, add_zero, mul_one,
        show ⁅single a b h (1 : ℂ), x⁆ = 0 from ?_, TensorProduct.tmul_zero, map_zero]
      · exact zero_mem _
      ext i j
      simp only [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, Matrix.sub_apply,
        val_single, ZeroMemClass.coe_zero, Matrix.zero_apply]
      have h1 : (Matrix.single a b (1 : ℂ) * x.1) i j = 0 := by
        rcases eq_or_ne i a with rfl | hi
        · rw [Matrix.single_mul_apply_same, one_mul, hx b j (by omega)]
        · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hi]
      have h2 : (x.1 * Matrix.single a b (1 : ℂ)) i j = 0 := by
        rcases eq_or_ne j b with rfl | hj
        · rw [Matrix.mul_single_apply_same, mul_one, hx i a (by omega)]
        · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hj]
      rw [h1, h2, sub_zero]
  | zero => rw [lie_zero]; exact zero_mem _
  | add _ _ _ _ ha hb => rw [lie_add]; exact add_mem ha hb
  | smul _ _ _ ha => rw [lie_smul]; exact Submodule.smul_mem _ _ ha

omit htr in
/-- The constant root loop. -/
theorem rootLoop_zero {i j : Fin N} (h : i ≠ j) :
    rootLoop hκ hκs i j h 0 = (loop (g := sl (Fin N) ℂ) (κ := κ) hκ hκs) (1 ⊗ₜ single i j h (1 : ℂ)) := by
  rw [rootLoop, HahnSeries.single_zero_one]

/-- The bracket of opposite root loops acts on the second by `-2`. -/
theorem rootLoop_lie_rootLoop_symm_lie {i j : Fin N} (hij : i ≠ j) {a b : ℤ} (hab : a + b = 0) :
    ⁅⁅rootLoop hκ hκs i j hij a, rootLoop hκ hκs j i hij.symm b⁆, rootLoop hκ hκs j i hij.symm b⁆ =
      -((2 : ℂ) • rootLoop hκ hκs j i hij.symm b) := by
  rw [rootLoop_lie_rootLoop_symm htr hij, add_smul_center_lie,
    corootLoop_lie_rootLoop_symm htr hij, hab, zero_add]

/-- The bracket of opposite root loops on a weight vector. -/
theorem rootLoop_lie_rootLoop_symm_apply {ℓ : ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρ : LevelModule hκ hκs ℓ M) {v : M} {lam : sl (Fin N) ℂ →ₗ[ℂ] ℂ}
    (hH : ∀ x ∈ diagonalPart N, ρ.toLieHom ((loop (g := sl (Fin N) ℂ) (κ := κ) hκ hκs) (1 ⊗ₜ x)) v = lam x • v)
    {i j : Fin N} (hij : i ≠ j) {a b : ℤ} (hab : a + b = 0) :
    ρ.toLieHom ⁅rootLoop hκ hκs i j hij a, rootLoop hκ hκs j i hij.symm b⁆ v =
      (lam (singleSubSingle i j (1 : ℂ)) + (a : ℂ) * ℓ) • v := by
  rw [rootLoop_lie_rootLoop_symm htr hij, add_smul_center_apply, corootLoop, hab, if_pos rfl,
    HahnSeries.single_zero_one, hH _ (singleSubSingle_mem_diagonalPart i j), add_smul]

end Singular

section Weights

variable {n : ℕ} {κ : LinearMap.BilinForm ℂ (sl (Fin (n + 2)) ℂ)}
  {hκ : κ.lieInvariant (sl (Fin (n + 2)) ℂ)} {hκs : κ.IsSymm} {K : ℕ}
  {M : Type*} [AddCommGroup M] [Module ℂ M] (ρ : LevelModule hκ hκs (K : ℂ) M)
  (htr : ∀ X Y : sl (Fin (n + 2)) ℂ, κ X Y = (X.1 * Y.1).trace)
  {v : M} {ψ : M →ₗ[ℂ] ℂ} (hψv : ψ v = 1) (l : Fin (n + 2) → ℤ)
  (hH : ∀ x ∈ diagonalPart (n + 2),
    ρ.toLieHom (loop hκ hκs (1 ⊗ₜ x)) v = diagonalForm (fun i => (l i : ℂ)) x • v)
  (hN0 : ∀ x ∈ matrixFiltration (n + 2) (-1), ρ.toLieHom (loop hκ hκs (1 ⊗ₜ x)) v = 0)
  (hNpos : ∀ (f : LaurentSeries ℂ) (x : sl (Fin (n + 2)) ℂ), (∀ k ≤ 0, f.coeff k = 0) →
    ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) v = 0)
  (hsing : ∀ w, (∀ x ∈ matrixFiltration (n + 2) (-1),
      ρ.toLieHom (loop hκ hκs (1 ⊗ₜ x)) w = 0) →
    (∀ (f : LaurentSeries ℂ) (x : sl (Fin (n + 2)) ℂ), (∀ k ≤ 0, f.coeff k = 0) →
      ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) w = 0) → ∃ c : ℂ, w = c • v)

/-- The upper root matrices have negative degree. -/
theorem single_mem_matrixFiltration {i j : Fin (n + 2)} (h : i ≠ j) (hlt : i < j) :
    single i j h (1 : ℂ) ∈ matrixFiltration (n + 2) (-1) := fun a b hab => by
  rw [val_single, Matrix.single_apply, if_neg]
  rintro ⟨rfl, rfl⟩
  have := Fin.lt_def.1 hlt
  omega

include hψv hH hN0 hNpos hsing htr

/-- On the irreducible highest weight module of a dominant weight, the negative simple root vectors
of degree zero kill the highest weight vector after finitely many steps. -/
theorem exists_pow_simpleRootLoop_apply_eq_zero
    (hψn : ∀ x ∈ lowerPart (n + 2), ∀ w, ψ (ρ.toLieHom (loop hκ hκs (1 ⊗ₜ x)) w) = 0)
    (i : Fin (n + 1)) (hdom : l i.succ ≤ l i.castSucc) :
    ∃ k, (ρ.toLieHom (rootLoop hκ hκs i.succ i.castSucc Fin.castSucc_lt_succ.ne' 0) ^ k) v = 0 := by
  have hne : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  obtain ⟨m, hm⟩ : ∃ m : ℕ, l i.castSucc - l i.succ = m :=
    ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
  have hup := single_mem_matrixFiltration hne Fin.castSucc_lt_succ
  refine exists_pow_apply_eq_zero_of_singular ρ.toLieHom
    (e := rootLoop hκ hκs i.castSucc i.succ hne 0) (m := m)
    (rootLoop_lie_rootLoop_symm_lie htr hne (add_zero 0))
    (by rw [rootLoop_zero]; exact hN0 _ hup)
    (by rw [rootLoop_lie_rootLoop_symm_apply htr ρ hH hne (add_zero 0), Int.cast_zero, zero_mul,
      add_zero, diagonalForm_singleSubSingle, ← Int.cast_sub, hm, Int.cast_natCast])
    (raisingAvoiding i.castSucc i.succ)
    (fun u hu => rootLoop_lie_mem_raisingAvoiding hne (by simp) hu)
    (fun u hu => ?_) (fun w hP he => hsing w (fun x hx => ?_) fun g x hg => ?_) hψv fun w => ?_
  · induction hu using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨g, x, hg, rfl⟩ | ⟨x, hx, -, rfl⟩
      · exact hNpos g x hg
      · exact hN0 x hx
    | zero => rw [map_zero, LinearMap.zero_apply]
    | add _ _ _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
    | smul _ _ _ ha => rw [map_smul, LinearMap.smul_apply, ha, smul_zero]
  · refine loop_apply_eq_zero_of_sub_smul ρ (a := x.1 i.castSucc i.succ)
      (hP _ (Submodule.subset_span (Or.inr
        ⟨_, sub_mem hx (Submodule.smul_mem _ _ hup), by simp, rfl⟩))) ?_
    rwa [← rootLoop_zero hne]
  · exact hP _ (Submodule.subset_span (Or.inl ⟨g, x, hg, rfl⟩))
  · rw [rootLoop_zero]
    refine hψn _ (fun a b hab => ?_) w
    rw [val_single, Matrix.single_apply, if_neg]
    rintro ⟨rfl, rfl⟩
    exact absurd hab (not_le.2 Fin.castSucc_lt_succ)

/-- On the irreducible highest weight module of a weight of level at most `K`, the root vector of
the highest root of degree `-1` kills the highest weight vector after finitely many steps. -/
theorem exists_pow_affineRootLoop_apply_eq_zero
    (hψneg : ∀ (f : LaurentSeries ℂ) (x : sl (Fin (n + 2)) ℂ), (∀ k, 0 ≤ k → f.coeff k = 0) →
      ∀ w, ψ (ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) w) = 0)
    (hlev : l 0 - l (Fin.last (n + 1)) ≤ K) :
    ∃ k, (ρ.toLieHom (rootLoop hκ hκs 0 (Fin.last (n + 1)) Fin.last_pos.ne (-1)) ^ k) v = 0 := by
  have hne : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := Fin.last_pos.ne
  obtain ⟨m, hm⟩ : ∃ m : ℕ, l (Fin.last (n + 1)) - l 0 + K = m :=
    ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
  refine exists_pow_apply_eq_zero_of_singular ρ.toLieHom
    (e := rootLoop hκ hκs (Fin.last (n + 1)) 0 hne.symm 1) (m := m)
    (rootLoop_lie_rootLoop_symm_lie htr hne.symm (add_neg_cancel 1))
    (hNpos _ _ fun k hk => HahnSeries.coeff_single_of_ne (by omega))
    (by rw [rootLoop_lie_rootLoop_symm_apply htr ρ hH hne.symm (add_neg_cancel 1), Int.cast_one,
      one_mul, diagonalForm_singleSubSingle, ← Int.cast_sub, ← Int.cast_natCast K, ← Int.cast_add,
      hm, Int.cast_natCast])
    (raisingAvoidingAffine 0 (Fin.last (n + 1)))
    (fun u hu => rootLoop_lie_mem_raisingAvoidingAffine htr hne rfl rfl hu)
    (fun u hu => ?_) (fun w hP he => hsing w (fun x hx => ?_) fun g x hg => ?_) hψv fun w => ?_
  · induction hu using Submodule.span_induction with
    | mem u hu =>
      rcases hu with (⟨g, x, hg, rfl⟩ | ⟨g, x, hg, -, rfl⟩) | ⟨x, hx, rfl⟩
      · exact hNpos g x fun k hk => hg k (by omega)
      · exact hNpos g x hg
      · exact hN0 x hx
    | zero => rw [map_zero, LinearMap.zero_apply]
    | add _ _ _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
    | smul _ _ _ ha => rw [map_smul, LinearMap.smul_apply, ha, smul_zero]
  · exact hP _ (Submodule.subset_span (Or.inr ⟨x, hx, rfl⟩))
  · refine loop_apply_eq_zero_of_sub_smul_left ρ (a := g.coeff 1)
      (h := HahnSeries.single (1 : ℤ) (1 : ℂ))
      (hP _ (Submodule.subset_span (Or.inl (Or.inl ⟨_, x, fun k hk => ?_, rfl⟩)))) ?_
    · rcases eq_or_ne k 1 with rfl | hk1
      · simp
      · simp [HahnSeries.coeff_single_of_ne hk1, hg k (by omega)]
    · exact loop_apply_eq_zero_of_sub_smul ρ (a := x.1 (Fin.last (n + 1)) 0)
        (hP _ (Submodule.subset_span (Or.inl (Or.inr
          ⟨_, _, fun k hk => HahnSeries.coeff_single_of_ne (by omega), by simp, rfl⟩)))) he
  · exact hψneg _ _ (fun k hk => HahnSeries.coeff_single_of_ne (by omega)) w

end Weights

/-- **Integrable highest weight modules exist.**  For `l` on the diagonal whose successive
differences are natural numbers and `l 0 - l last ≤ K`, there is an irreducible smooth module of
level `K` with a highest weight vector of weight `l`, on which all root vectors are locally
nilpotent. -/
theorem exists_integrable_highestWeight {n : ℕ}
    {κ : LinearMap.BilinForm ℂ (sl (Fin (n + 2)) ℂ)}
    (hκ : κ.lieInvariant (sl (Fin (n + 2)) ℂ)) (hκs : κ.IsSymm)
    (htr : ∀ X Y : sl (Fin (n + 2)) ℂ, κ X Y = (X.1 * Y.1).trace) {K : ℕ}
    (l : Fin (n + 2) → ℤ) (hdom : ∀ i : Fin (n + 1), l i.succ ≤ l i.castSucc)
    (hlev : l 0 - l (Fin.last (n + 1)) ≤ K) :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℂ M)
      (ρ : LevelModule hκ hκs (K : ℂ) M) (v : M),
      v ≠ 0 ∧
      (∀ (f : LaurentSeries ℂ) (x : sl (Fin (n + 2)) ℂ), (∀ k ≤ 0, f.coeff k = 0) →
        ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) v = 0) ∧
      (∀ (i j : Fin (n + 2)) (h : i ≠ j), i < j →
        ρ.toLieHom (loop hκ hκs (1 ⊗ₜ single i j h (1 : ℂ))) v = 0) ∧
      (∀ i : Fin (n + 1), ρ.toLieHom
        (loop hκ hκs (1 ⊗ₜ singleSubSingle i.castSucc i.succ (1 : ℂ))) v =
          ((l i.castSucc - l i.succ : ℤ) : ℂ) • v) ∧
      (∀ S : Submodule ℂ M, (∀ u, ∀ w ∈ S, ρ.toLieHom u w ∈ S) → S = ⊥ ∨ S = ⊤) ∧
      (∀ w, ∃ m : ℤ, ∀ (f : LaurentSeries ℂ) (x : sl (Fin (n + 2)) ℂ),
        (∀ k < m, f.coeff k = 0) → ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) w = 0) ∧
      (∀ (i j : Fin (n + 2)) (h : i ≠ j) (m : ℤ) (w : M),
        ∃ k, (ρ.toLieHom (rootLoop hκ hκs i j h m) ^ k) w = 0) ∧
      ∀ x : sl (Fin (n + 2)) ℂ, x ∈ diagonalPart (n + 2) →
        ρ.toLieHom (loop hκ hκs (1 ⊗ₜ x)) v = diagonalForm (fun i => (l i : ℂ)) x • v := by
  obtain ⟨M, _, _, ρ, v, hH, hN0, hNpos, hirr, hsm, hsing, ψ, hψv, hψn, hψneg⟩ :=
    exists_irreducible_highestWeight (G := matrixFiltration (n + 2)) (c := (n : ℤ) + 2)
      (hκ := hκ) (hκs := hκs) (by omega)
      (fun p q hpq X hX i j h => hX i j (by omega))
      ((Submodule.eq_bot_iff _).2 fun X hX => Subtype.ext (Matrix.ext fun i j => hX i j (by
        have := i.isLt; have := j.isLt; omega)))
      (eq_top_iff.2 fun X _ i j h => absurd h (by have := i.isLt; have := j.isLt; omega))
      lie_mem_matrixFiltration
      (fun {p q X Y} hX hY h => by
        rw [htr]; exact trace_mul_eq_zero_of_mem_matrixFiltration hX hY h)
      (lowerPart (n + 2)) (diagonalPart (n + 2)) matrixFiltration_zero_le
      (fun X hX i j h => hX i j (fun e => by subst e; omega))
      lowerPart_sup_diagonalPart_sup_eq_top (fun X hX Y hY => lie_mem_lowerPart hX hY)
      (fun X hX Y hY => diagonalPart_lie_mem_lowerPart hX hY)
      (fun X hX Y hY => diagonalPart_lie_diagonalPart hX hY)
      (diagonalForm fun i => (l i : ℂ))
      (fun X hX => by simp [diagonalForm, fun i => hX i i le_rfl])
      (fun X hX => by simp [diagonalForm, fun i => hX i i (by omega)]) (K : ℂ)
  have hv0 : v ≠ 0 := fun h => by simp [h] at hψv
  have hgen : ∀ S : Submodule ℂ M, v ∈ S → (∀ u, ∀ w ∈ S, ρ.toLieHom u w ∈ S) → S = ⊤ :=
    fun S hS hstab => (hirr S hstab).resolve_left fun hbot =>
      hv0 ((Submodule.mem_bot ℂ).1 (hbot ▸ hS))
  have hpos : ∀ (i j : Fin (n + 2)) (h : i ≠ j) (m : ℤ), 0 < m ∨ m = 0 ∧ i < j →
      ρ.toLieHom (rootLoop hκ hκs i j h m) v = 0 := fun i j h m hm => by
    rcases hm with hm | ⟨rfl, hlt⟩
    · exact hNpos _ _ fun k hk => HahnSeries.coeff_single_of_ne (by omega)
    · rw [rootLoop, HahnSeries.single_zero_one]
      exact hN0 _ (single_mem_matrixFiltration h hlt)
  have hsimple := fun i => exists_pow_simpleRootLoop_apply_eq_zero ρ htr hψv l hH hN0 hNpos hsing
    hψn i (hdom i)
  have hzero := exists_pow_affineRootLoop_apply_eq_zero ρ htr hψv l hH hN0 hNpos hsing hψneg hlev
  refine ⟨M, inferInstance, inferInstance, ρ, v, hv0, hNpos,
    fun i j h hlt => hN0 _ (single_mem_matrixFiltration h hlt), fun i => ?_, hirr, hsm,
    forall_rootLoop_pow_apply_eq_zero ρ htr hgen hpos hsimple hzero, fun x hx => hH x hx⟩
  rw [hH _ (singleSubSingle_mem_diagonalPart _ _), diagonalForm_singleSubSingle,
    Int.cast_sub]

/-- **Integrable highest weight modules exist**, the weight given by its natural values `a` on
the simple coroots: the value `∑ a` on the coroot of the highest root is at most the level. -/
theorem exists_integrable_highestWeight_sl {n : ℕ}
    {κ : LinearMap.BilinForm ℂ (sl (Fin (n + 2)) ℂ)}
    (hκ : κ.lieInvariant (sl (Fin (n + 2)) ℂ)) (hκs : κ.IsSymm)
    (htr : ∀ X Y : sl (Fin (n + 2)) ℂ, κ X Y = (X.1 * Y.1).trace) {K : ℕ}
    (a : Fin (n + 1) → ℤ) (ha : ∀ i, 0 ≤ a i) (hlev : ∑ i, a i ≤ K) :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℂ M)
      (ρ : LevelModule hκ hκs (K : ℂ) M) (v : M),
      v ≠ 0 ∧
      (∀ (f : LaurentSeries ℂ) (x : sl (Fin (n + 2)) ℂ), (∀ k ≤ 0, f.coeff k = 0) →
        ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) v = 0) ∧
      (∀ (i j : Fin (n + 2)) (h : i ≠ j), i < j →
        ρ.toLieHom (loop hκ hκs (1 ⊗ₜ single i j h (1 : ℂ))) v = 0) ∧
      (∀ i : Fin (n + 1), ρ.toLieHom
        (loop hκ hκs (1 ⊗ₜ singleSubSingle i.castSucc i.succ (1 : ℂ))) v = (a i : ℂ) • v) ∧
      (∀ S : Submodule ℂ M, (∀ u, ∀ w ∈ S, ρ.toLieHom u w ∈ S) → S = ⊥ ∨ S = ⊤) ∧
      (∀ w, ∃ m : ℤ, ∀ (f : LaurentSeries ℂ) (x : sl (Fin (n + 2)) ℂ),
        (∀ k < m, f.coeff k = 0) → ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) w = 0) ∧
      ∀ (i j : Fin (n + 2)) (h : i ≠ j) (m : ℤ) (w : M),
        ∃ k, (ρ.toLieHom (rootLoop hκ hκs i j h m) ^ k) w = 0 := by
  let l : Fin (n + 2) → ℤ := fun i => ∑ j : Fin (n + 1), if (i : ℕ) ≤ (j : ℕ) then a j else 0
  have hstep : ∀ i : Fin (n + 1), l i.castSucc - l i.succ = a i := fun i => by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i (fun j _ hj => ?_)
      (fun h => absurd (Finset.mem_univ i) h)]
    · simp
    · have : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
      simp only [Fin.val_castSucc, Fin.val_succ]
      rcases Nat.lt_or_gt_of_ne this with h | h
      · rw [if_neg (by omega), if_neg (by omega), sub_zero]
      · rw [if_pos (by omega), if_pos (by omega), sub_self]
  have hends : l 0 - l (Fin.last (n + 1)) = ∑ i, a i := by
    have h : ∀ j : Fin (n + 1), ¬n < (j : ℕ) := fun j => by omega
    simp [l, h]
  obtain ⟨M, i₁, i₂, ρ, v, hv, hp, hu, hH, hirr, hsm, hnil, -⟩ :=
    exists_integrable_highestWeight hκ hκs htr l
      (fun i => by have := hstep i; have := ha i; omega) (hends.trans_le hlev)
  exact ⟨M, i₁, i₂, ρ, v, hv, hp, hu, fun i => by rw [hH i, hstep i], hirr, hsm, hnil⟩

end LieAlgebra.AffineLaurent
