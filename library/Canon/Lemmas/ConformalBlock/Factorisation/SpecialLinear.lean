/-
Reciprocity at a node for integrable modules of affine sl_N.
-/
import Canon.Lemmas.ConformalBlock.Factorisation.Reciprocity
import Canon.Lemmas.ConformalBlock.Propagation.SpecialLinear

/-!
# Reciprocity at a node for affine `sl_N`

For integrable modules of level `K` of affine `sl_N` the Borel subalgebra of the reciprocity at a
node is that of the upper triangular matrices, the weights are the dominant weights of level at
most `K`, and the relations of the simple lowering matrices make the modules universal.  So
evaluation at the highest weight vectors of the two branches identifies the conformal blocks with
the node blocks on which those relations hold.

## Main definitions

* `LieAlgebra.SpecialLinear.upperTriangular`, `LieAlgebra.SpecialLinear.weightForm`.
* `LieAlgebra.SpecialLinear.simpleRelations`: the relations of the simple lowering matrices.

## Main results

* `CFT.Propagation.isLevelWeight_weightForm`.
* `CFT.Propagation.exists_hom_of_isHighestVector`.
* `CFT.exists_conformalBlocks_equiv_nodeBlocks_sl`.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.SpecialLinear

open AffineLaurent

/-- The upper triangular traceless matrices. -/
def upperTriangular (N : ℕ) : LieSubalgebra ℂ (sl (Fin N) ℂ) :=
  { matrixFiltration N 0 with
    lie_mem' := fun {X Y} hX hY => by
      simpa using lie_mem_matrixFiltration (p := 0) (q := 0) hX hY }

/-- Membership: the entries below the diagonal vanish. -/
theorem mem_upperTriangular {N : ℕ} {X : sl (Fin N) ℂ} :
    X ∈ upperTriangular N ↔ ∀ i j : Fin N, j < i → X.1 i j = 0 :=
  ⟨fun h i j hij => h i j (by have := Fin.lt_def.1 hij; omega),
    fun h i j hij => h i j (Fin.lt_def.2 (by omega))⟩

/-- A root matrix above the diagonal is upper triangular. -/
theorem single_mem_upperTriangular {N : ℕ} {i j : Fin N} (h : i ≠ j) (hlt : i < j) :
    single i j h (1 : ℂ) ∈ upperTriangular N := mem_upperTriangular.2 fun a b hab => by
  rw [val_single, Matrix.single_apply, if_neg]
  rintro ⟨rfl, rfl⟩
  exact absurd hab hlt.not_gt

variable {n : ℕ}

/-- The form on diagonals with the values `a` on the simple coroots. -/
def weightForm (a : Fin (n + 1) → ℕ) : sl (Fin (n + 2)) ℂ →ₗ[ℂ] ℂ :=
  diagonalForm fun i => ∑ j : Fin (n + 1), if (i : ℕ) ≤ j then (a j : ℂ) else 0

/-- The values of a weight on the simple coroots. -/
theorem weightForm_coroot (a : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    weightForm a (singleSubSingle i.castSucc i.succ (1 : ℂ)) = a i := by
  rw [weightForm, diagonalForm_singleSubSingle, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ i) h)]
  · simp
  · have : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
    simp only [Fin.val_castSucc, Fin.val_succ]
    rcases Nat.lt_or_gt_of_ne this with h | h
    · rw [if_neg (by omega), if_neg (by omega), sub_zero]
    · rw [if_pos (by omega), if_pos (by omega), sub_self]

/-- A weight vanishes on the root matrices. -/
theorem weightForm_single (a : Fin (n + 1) → ℕ) {i j : Fin (n + 2)} (h : i ≠ j) :
    weightForm a (single i j h (1 : ℂ)) = 0 := by
  change ∑ k, (_ : ℂ) * (single i j h (1 : ℂ)).1 k k = 0
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [val_single, Matrix.single_apply, if_neg, mul_zero]
  rintro ⟨rfl, rfl⟩
  exact h rfl

/-- The relations of the simple lowering matrices on a highest weight vector of weight `a`. -/
def simpleRelations (a : Fin (n + 1) → ℕ) : Set (sl (Fin (n + 2)) ℂ × ℕ) :=
  Set.range fun i => (single i.succ i.castSucc Fin.castSucc_lt_succ.ne' (1 : ℂ), a i + 1)

end LieAlgebra.SpecialLinear

namespace CFT.Propagation

open LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear

variable {n : ℕ} {κ : LinearMap.BilinForm ℂ (sl (Fin (n + 2)) ℂ)}
  {hκ : κ.lieInvariant (sl (Fin (n + 2)) ℂ)} {hκs : κ.IsSymm}

/-- **A dominant weight of level at most `K`** is a level weight for the highest root. -/
theorem isLevelWeight_weightForm (htr : ∀ A B : sl (Fin (n + 2)) ℂ, κ A B = (A.1 * B.1).trace)
    {K : ℕ} {a : Fin (n + 1) → ℕ} (ha : ∑ i, a i ≤ K) :
    IsLevelWeight κ (K : ℂ) (upperTriangular (n + 2)) (weightForm a)
      (single 0 (Fin.last (n + 1)) Fin.last_pos.ne (1 : ℂ)) (K - ∑ i, a i) where
  lie_eq_zero X hX Y hY := by
    rw [mem_upperTriangular] at hX hY
    have hd : ∀ (A B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ), (∀ i j, j < i → A i j = 0) →
        (∀ i j, j < i → B i j = 0) → ∀ k, (A * B) k k = A k k * B k k := fun A B hA hB k => by
      rw [Matrix.mul_apply, Finset.sum_eq_single k (fun l _ hl => ?_)
        (fun h => absurd (Finset.mem_univ k) h)]
      rcases lt_or_gt_of_ne hl with h | h
      · rw [hA k l h, zero_mul]
      · rw [hB l k h, mul_zero]
    simp [weightForm, diagonalForm, LieSubalgebra.coe_bracket,
      LieRing.of_associative_ring_bracket, hd _ _ hX hY, hd _ _ hY hX, mul_comm]
  apply_self := weightForm_single a _
  lie_self x := by
    refine ⟨mem_upperTriangular.2 fun i j hij => ?_, ?_⟩
    · have hj : j ≠ Fin.last (n + 1) := (hij.trans_le (Fin.le_last i)).ne
      have hi : i ≠ 0 := ((Fin.zero_le j).trans_lt hij).ne'
      simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, Matrix.mul_apply,
        hj.symm, hi.symm]
    · have hκ : κ (single 0 (Fin.last (n + 1)) Fin.last_pos.ne (1 : ℂ)) x =
          x.1 (Fin.last (n + 1)) 0 := by
        rw [htr, val_single, Matrix.trace_single_mul, smul_eq_mul, one_mul]
      have hl : ∀ k, (⁅x, single 0 (Fin.last (n + 1)) Fin.last_pos.ne (1 : ℂ)⁆).1 k k =
          (if k = Fin.last (n + 1) then x.1 (Fin.last (n + 1)) 0 else 0) -
            if k = 0 then x.1 (Fin.last (n + 1)) 0 else 0 := fun k => by
        rw [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, val_single,
          Matrix.sub_apply]
        congr 1
        · split_ifs with h
          · subst h; simp
          · simp [h]
        · split_ifs with h
          · subst h; simp
          · simp [h]
      simp only [weightForm, diagonalForm, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [hl, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, hκ, Fin.val_last, Fin.val_zero, Nat.zero_le]
      rw [Finset.sum_eq_zero fun j _ => if_neg (by omega), zero_mul, Nat.cast_sub ha]
      push_cast
      ring

variable {ℓ : ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M] (ρ : LevelModule hκ hκs ℓ M)
  {a : Fin (n + 1) → ℕ} {v : M}

/-- A highest weight vector is one for the upper triangular matrices. -/
theorem isHighestVector_of_highestWeight
    (hpos : ∀ (f : LaurentSeries ℂ) (x : sl (Fin (n + 2)) ℂ), (∀ k ≤ 0, f.coeff k = 0) →
      ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) v = 0)
    (hupper : ∀ (i j : Fin (n + 2)) (h : i ≠ j), i < j →
      ρ.toLieHom (loop hκ hκs (1 ⊗ₜ single i j h (1 : ℂ))) v = 0)
    (hwt : ∀ i : Fin (n + 1), ρ.toLieHom
      (loop hκ hκs (1 ⊗ₜ singleSubSingle i.castSucc i.succ (1 : ℂ))) v = (a i : ℂ) • v) :
    IsHighestVector ρ (upperTriangular (n + 2)) (weightForm a) v where
  kill r hr x := hpos r x fun k hk => hr k (by omega)
  eigen X hX := by
    let T : sl (Fin (n + 2)) ℂ →ₗ[ℂ] M := LinearMap.applyₗ v ∘ₗ ρ.toLieHom.toLinearMap ∘ₗ
      loop hκ hκs ∘ₗ TensorProduct.mk ℂ (LaurentSeries ℂ) _ (HahnSeries.single 0 1)
    refine (?_ : X ∈ LinearMap.eqLocus T ((weightForm a).smulRight v))
    refine mem_of_single_mem ?_ fun i j hij hne => ?_
    · refine (diagonalPart_le_span_coroot.trans (Submodule.span_le.2 ?_))
        (diagonalOf_mem_diagonalPart X)
      rintro _ ⟨i, rfl⟩
      simp [T, weightForm_coroot, hwt]
    · have hlt : i < j := by
        rcases lt_or_gt_of_ne hij with h | h
        · exact h
        · exact absurd (mem_upperTriangular.1 hX i j h) hne
      simp [T, weightForm_single a hij, hupper i j hij hlt]

variable {K : ℕ} {ρ : LevelModule hκ hκs (K : ℂ) M}

/-- **The module of a dominant weight of level at most `K`** is universal among the modules with
a highest vector killed by the relations of the simple lowering matrices and of `E t⁻¹`. -/
theorem exists_hom_of_isHighestVector
    (htr : ∀ A B : sl (Fin (n + 2)) ℂ, κ A B = (A.1 * B.1).trace) (hv : v ≠ 0)
    (hpos : ∀ (f : LaurentSeries ℂ) (x : sl (Fin (n + 2)) ℂ), (∀ k ≤ 0, f.coeff k = 0) →
      ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) v = 0)
    (hupper : ∀ (i j : Fin (n + 2)) (h : i ≠ j), i < j →
      ρ.toLieHom (loop hκ hκs (1 ⊗ₜ single i j h (1 : ℂ))) v = 0)
    (hwt : ∀ i : Fin (n + 1), ρ.toLieHom
      (loop hκ hκs (1 ⊗ₜ singleSubSingle i.castSucc i.succ (1 : ℂ))) v = (a i : ℂ) • v)
    (hgen : ∀ S : Submodule ℂ M, v ∈ S → (∀ u, ∀ w ∈ S, ρ.toLieHom u w ∈ S) → S = ⊤)
    (hnil : ∀ (i j : Fin (n + 2)) (h : i ≠ j) (m : ℤ) (w : M),
      ∃ k, (ρ.toLieHom (rootLoop hκ hκs i j h m) ^ k) w = 0)
    {N : Type*} [AddCommGroup N] [Module ℂ N] (π : LevelModule hκ hκs (K : ℂ) N) {w : N}
    (hw : IsHighestVector π (upperTriangular (n + 2)) (weightForm a) w) {N₀ : ℕ}
    (hzero : (lowering π (single 0 (Fin.last (n + 1)) Fin.last_pos.ne (1 : ℂ)) ^ N₀) w = 0)
    (hrel : ∀ p ∈ simpleRelations a, (op π (HahnSeries.single 0 (1 : ℂ)) p.1 ^ p.2) w = 0) :
    ∃ G : M →ₗ[ℂ] N, G v = w ∧ ∀ f x m, G (op ρ f x m) = op π f x (G m) := by
  refine exists_hom_of_integrable htr (fun i => (a i : ℂ)) hv hpos hupper hwt hgen hnil π
    (fun f x hf => hw.kill f (fun k hk => hf k (by omega)) x) (fun i j h hij => ?_) (fun i => ?_)
    (fun i => ⟨a i + 1, ?_⟩) ⟨N₀, hzero⟩
  · have h' := hw.eigen _ (single_mem_upperTriangular h hij)
    rw [op, HahnSeries.single_zero_one] at h'
    rw [h', weightForm_single, zero_smul]
  · have h' := hw.eigen (singleSubSingle i.castSucc i.succ (1 : ℂ))
      (mem_upperTriangular.2 fun b c hbc => singleSubSingle_mem_diagonalPart _ _ b c hbc.ne')
    rwa [op, HahnSeries.single_zero_one, weightForm_coroot] at h'
  · exact hrel _ ⟨i, rfl⟩

end CFT.Propagation

namespace CFT

open LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear Propagation

variable {n K : ℕ} {κ : LinearMap.BilinForm ℂ (sl (Fin (n + 2)) ℂ)}
  {hκ : κ.lieInvariant (sl (Fin (n + 2)) ℂ)} {hκs : κ.IsSymm}
  {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {H : Option (Option ι) → Type*} [∀ j, AddCommGroup (H j)] [∀ j, Module ℂ (H j)]

/-- **Reciprocity at a node for affine `sl_N`.**  For integrable highest weight modules at all the
points, of weights `a` and `a'` at the two branches, evaluation at their highest weight vectors
identifies the conformal blocks with the node blocks of these weights, if the relations of the
simple lowering matrices hold on the node blocks. -/
theorem exists_conformalBlocks_equiv_nodeBlocks_sl (Q : InsertionData X (Option (Option ι)))
    (ρ : ∀ j, LevelModule hκ hκs (K : ℂ) (H j))
    (htr : ∀ A B : sl (Fin (n + 2)) ℂ, κ A B = (A.1 * B.1).trace) (v : ∀ j, H j)
    (hpos : ∀ j (f : LaurentSeries ℂ) (x : sl (Fin (n + 2)) ℂ), (∀ k ≤ 0, f.coeff k = 0) →
      (ρ j).toLieHom (loop hκ hκs (f ⊗ₜ x)) (v j) = 0)
    (hupper : ∀ j (b c : Fin (n + 2)) (h : b ≠ c), b < c →
      (ρ j).toLieHom (loop hκ hκs (1 ⊗ₜ single b c h (1 : ℂ))) (v j) = 0)
    (hweight : ∀ j (i : Fin (n + 1)), ∃ c : ℂ, (ρ j).toLieHom
      (loop hκ hκs (1 ⊗ₜ singleSubSingle i.castSucc i.succ (1 : ℂ))) (v j) = c • v j)
    (hgen : ∀ j (S : Submodule ℂ (H j)), v j ∈ S →
      (∀ u, ∀ w ∈ S, (ρ j).toLieHom u w ∈ S) → S = ⊤)
    (hnil : ∀ j (b c : Fin (n + 2)) (h : b ≠ c) (m : ℤ) (w : H j),
      ∃ k, ((ρ j).toLieHom (rootLoop hκ hκs b c h m) ^ k) w = 0)
    (hva : v (some none) ≠ 0) (hvb : v none ≠ 0) {a a' : Fin (n + 1) → ℕ}
    (ha : ∑ i, a i ≤ K) (ha' : ∑ i, a' i ≤ K)
    (hwta : ∀ i : Fin (n + 1), (ρ (some none)).toLieHom
      (loop hκ hκs (1 ⊗ₜ singleSubSingle i.castSucc i.succ (1 : ℂ))) (v (some none)) =
        (a i : ℂ) • v (some none))
    (hwtb : ∀ i : Fin (n + 1), (ρ none).toLieHom
      (loop hκ hκs (1 ⊗ₜ singleSubSingle i.castSucc i.succ (1 : ℂ))) (v none) =
        (a' i : ℂ) • v none)
    (hRA : ∀ ψ ∈ nodeBlocks Q ρ (upperTriangular (n + 2)) (weightForm a) (weightForm a'),
      ∀ p ∈ simpleRelations a, ∃ c : vanishingPart Q.expansions 1,
      VanishesBelow 1 (newPart _ c - HahnSeries.single 0 1) ∧
      ψ ∘ₗ (tupleAction (fun i => ρ (some (some i))) (oldPart _ c) p.1 ^ p.2) = 0)
    (hRB : ∀ ψ ∈ nodeBlocks Q ρ (upperTriangular (n + 2)) (weightForm a) (weightForm a'),
      ∀ p ∈ simpleRelations a', ∃ d ∈ Q.expansions,
      VanishesBelow 1 (d none - HahnSeries.single 0 1) ∧ VanishesBelow 1 (d (some none)) ∧
      ψ ∘ₗ (tupleAction (fun i => ρ (some (some i))) (fun i => d (some (some i))) p.1 ^ p.2)
        = 0) :
    ∃ e : conformalBlocks Q ρ ≃ₗ[ℂ]
        nodeBlocks Q ρ (upperTriangular (n + 2)) (weightForm a) (weightForm a'),
      ∀ φ t, (e φ).1 t =
        φ.1 (insertNone (v none) (insertNone (H := fun j => H (some j)) (v (some none)) t)) := by
  have hEE : κ (single (0 : Fin (n + 2)) (Fin.last (n + 1)) Fin.last_pos.ne (1 : ℂ))
      (single 0 (Fin.last (n + 1)) Fin.last_pos.ne (1 : ℂ)) = 0 :=
    (htr _ _).trans trace_highestRoot_mul_self
  have hEF : κ (single (0 : Fin (n + 2)) (Fin.last (n + 1)) Fin.last_pos.ne (1 : ℂ))
      (single (Fin.last (n + 1)) 0 Fin.last_pos.ne' (1 : ℂ)) ≠ 0 := by
    rw [form_single_symm htr Fin.last_pos.ne]; exact one_ne_zero
  have hV : ∀ j : Option ι, ∃ V : Submodule ℂ (H (some j)), V.FG ∧ v (some j) ∈ V ∧
      ∀ f : LaurentSeries ℂ, (∀ k < 0, f.coeff k = 0) → ∀ x, ∀ w ∈ V,
        op (ρ (some j)) f x w ∈ V := fun j =>
    exists_fg_stable_sl (ρ (some j)) (hpos _) (hupper _) (hweight _) (hnil _)
  choose V hfg hvV hstab using hV
  refine exists_conformalBlocks_equiv_nodeBlocks (isLevelWeight_weightForm htr ha)
    (isLevelWeight_weightForm htr ha') (highestRoot_lie_lie htr) hEE hEF
    (single_mem_upperTriangular _ Fin.last_pos)
    (fun j => exists_pow_loop_apply_eq_zero _ (isSmoothModule_of_cyclic (hpos _) (hgen _)) hEE
      fun m => hnil _ _ _ _ m) hfg hstab
    (fun j S hS hop => eq_top_of_op_mem _ (hgen _) S (hS (hvV j)) hop)
    span_single_union_mixedMatrix_eq_top (fun j x hx k w => ?_)
    (isHighestVector_of_highestWeight _ (hpos _) (hupper _) hwta)
    (eq_top_of_op_mem _ (hgen _))
    (isHighestVector_of_highestWeight _ (hpos _) (hupper _) hwtb)
    (eq_top_of_op_mem _ (hgen _)) (simpleRelations a) (simpleRelations a')
    (fun N _ _ π w hw hz hR => exists_hom_of_isHighestVector htr hva (hpos _) (hupper _) hwta
      (hgen _) (hnil _) π hw hz hR)
    (fun N _ _ π w hw hz hR => exists_hom_of_isHighestVector htr hvb (hpos _) (hupper _) hwtb
      (hgen _) (hnil _) π hw hz hR) hRA hRB
  rcases hx with ⟨b, c, h, rfl⟩ | ⟨b, c, h, rfl⟩
  · exact hnil _ b c h _ w
  · exact exists_pow_mixedMatrix_apply_eq_zero (ρ (some j)) htr (hnil _) b c h _ w

end CFT
