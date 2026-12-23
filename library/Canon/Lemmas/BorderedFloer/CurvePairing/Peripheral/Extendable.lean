/-
Extendability as vanishing of the homology glued to the peripheral circle.
-/
import Canon.Lemmas.BorderedFloer.CurveExistence.Reduction
import Canon.Lemmas.BorderedFloer.CurvePairing.BoxMorphisms.Glue
import Canon.Lemmas.BorderedFloer.CurvePairing.Peripheral.Code

/-!
# Extendability through the peripheral circle

For a nice structure `N` the complex glued with the structure of the peripheral circle has one
generator for each generator of `N` and each of its two sides, and its differential is the matrix
of `N` on corners.  So `N` is extendable exactly when this complex has no homology.

## Main statements

* `BorderedFloer.CurvePairing.Peripheral.isExtendable_iff_finrank_glueHomology`: extendability.
-/

namespace BorderedFloer.CurvePairing.Peripheral

open Matrix CurveClassification CurveTwist

variable {G : Type*} [Fintype G] [DecidableEq G]

/-- A function on corners as coefficients of pairs. -/
noncomputable def pairsEquiv (N : TypeD G) :
    (Corner N → ZMod 2) ≃ₗ[ZMod 2] idemPairs N.idem structureD.idem where
  toFun v := ⟨Matrix.of fun x k => if h : N.idem x = sideIdem k then v ⟨(x, k), h⟩ else 0,
    fun x k h => dif_neg h⟩
  map_add' v w := Subtype.ext (Matrix.ext fun x k => by
    by_cases h : N.idem x = sideIdem k <;> simp [h])
  map_smul' c v := Subtype.ext (Matrix.ext fun x k => by
    by_cases h : N.idem x = sideIdem k <;> simp [h])
  invFun f p := f.1 p.1.1 p.1.2
  left_inv v := funext fun p => dif_pos p.2
  right_inv f := Subtype.ext (Matrix.ext fun x k => by
    by_cases h : N.idem x = sideIdem k
    · exact dif_pos h
    · exact (dif_neg h).trans (f.2 x k h).symm)

/-- The coefficient matrices of the peripheral structure. -/
theorem block_structureD (k l : Fin 4) :
    block structureD.δ k l =
      if k = 2 ∧ l = 3 then Matrix.single 0 1 1
      else if k = 1 ∧ l = 2 then Matrix.single 1 2 1
      else if k = 0 ∧ l = 1 then Matrix.single 2 3 1
      else if k = 0 ∧ l = 3 then Matrix.single 0 3 1
      else 0 := by
  have h : ∀ k l i j : Fin 4, (coeff i j).1 k l =
      if (k = 2 ∧ l = 3 ∧ i = 0 ∧ j = 1) ∨ (k = 1 ∧ l = 2 ∧ i = 1 ∧ j = 2) ∨
        (k = 0 ∧ l = 1 ∧ i = 2 ∧ j = 3) ∨ (k = 0 ∧ l = 3 ∧ i = 0 ∧ j = 3) then 1 else 0 := by
    decide +kernel
  refine Matrix.ext fun i j => (h k l i j).trans ?_
  fin_cases k <;> fin_cases l <;> simp [Matrix.single_apply, eq_comm]

/-- The differential on pairs is the matrix on corners. -/
theorem glueDiff_pairsEquiv {N : TypeD G} (hN : IsNice N) (v : Corner N → ZMod 2) :
    glueDiff N structureD (pairsEquiv N v) =
      pairsEquiv N (v ᵥ* cornerMatrix N N N.δ) := by
  set F : Matrix G (Fin 4) (ZMod 2) := (pairsEquiv N v).1
  refine Subtype.ext (Matrix.ext fun y l => ?_)
  show glueTotal N structureD F y l = (pairsEquiv N (v ᵥ* cornerMatrix N N N.δ)).1 y l
  by_cases hy : N.idem y = sideIdem l
  swap
  · exact (glueTotal_mem N structureD F (pairsEquiv N v).2 y l hy).trans
      ((pairsEquiv N (v ᵥ* cornerMatrix N N N.δ)).2 y l hy).symm
  have hsum : (pairsEquiv N (v ᵥ* cornerMatrix N N N.δ)).1 y l =
      ∑ x, ∑ k, F x k * block N.δ k l x y := by
    rw [show (pairsEquiv N (v ᵥ* cornerMatrix N N N.δ)).1 y l =
      (v ᵥ* cornerMatrix N N N.δ) ⟨(y, l), hy⟩ from dif_pos hy]
    rw [← Fintype.sum_prod_type']
    refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_)
      ((Finset.sum_subtype (Finset.univ.filter fun r : G × Fin 4 => N.idem r.1 = sideIdem r.2)
        (by simp) fun r => F r.1 r.2 * block N.δ r.2 l r.1 y).symm.trans ?_)
    · exact congrArg (· * _) (show F p.1.1 p.1.2 = v p from dif_pos p.2).symm
    · refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
      rw [show F r.1 r.2 = 0 from (pairsEquiv N v).2 _ _ (by simpa [structureD] using hr), zero_mul]
  have hlow : ∀ {k : Fin 4}, l < k → ∀ x, block N.δ k l x y = 0 := fun h x =>
    congrFun (congrFun (block_eq_zero_of_lt N.δ h) x) y
  have hpar : ∀ k, sideIdem k ≠ N.idem y → ∀ j x, block N.δ j k x y = 0 := fun k hk j x => by
    by_contra hne
    exact hk (idem_of_block_ne_zero isCompatible_δ hne).2.symm
  have hcol : ∀ (M : Matrix G G (ZMod 2)) (i j : Fin 4),
      (M * (F * Matrix.single i j (1 : ZMod 2))) y l =
        if j = l then ∑ x, M y x * F x i else 0 := fun M i j => by
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and, eq_comm,
      mul_ite, Finset.sum_ite_irrel]
  have h03 : ∀ W : Matrix G (Fin 4) (ZMod 2), (block N.δ 0 1)ᵀ * ((block N.δ 1 2)ᵀ *
      ((block N.δ 2 3)ᵀ * W)) = (block N.δ 0 3)ᵀ * W := fun W => by
    rw [hN.block_03, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc,
      Matrix.mul_assoc]
  rw [hsum]
  simp only [glueTotal, glueMap, LinearMap.coe_mk, AddHom.coe_mk, block_structureD,
    Fin.reduceEq, and_self, and_false, false_and, if_true, if_false, Matrix.mul_zero, add_zero,
    zero_add, h03, Matrix.add_apply, hcol]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, innerDiff, Matrix.add_apply,
    Fin.sum_univ_four, Finset.sum_add_distrib, mul_comm (F _ _)]
  rcases (by decide : ∀ l : Fin 4, l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) l with
    rfl | rfl | rfl | rfl
  · have h := hpar 1 (by rw [hy]; decide)
    simp [h, hlow (show (0 : Fin 4) < 1 by decide), hlow (show (0 : Fin 4) < 2 by decide),
      hlow (show (0 : Fin 4) < 3 by decide)]
  · have h := hpar 0 (by rw [hy]; decide)
    simp [h, hlow (show (1 : Fin 4) < 2 by decide), hlow (show (1 : Fin 4) < 3 by decide), add_comm]
  · have h := hpar 1 (by rw [hy]; decide)
    simp [h, hlow (show (2 : Fin 4) < 3 by decide), hN.block_02, block_22, add_comm]
  · have h := hpar 0 (by rw [hy]; decide)
    simp [h, hN.block_13, block_33]
    abel

/-- A linear map with square zero and without homology has a contraction. -/
theorem exists_contraction {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {L : V →ₗ[ZMod 2] V} (hsq : ∀ v, L (L v) = 0)
    (hker : LinearMap.ker L ≤ LinearMap.range L) :
    ∃ h : V →ₗ[ZMod 2] V, ∀ v, h (L v) + L (h v) = v := by
  obtain ⟨s, hs⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  obtain ⟨g, hg⟩ := s.exists_extend
  have hLg : ∀ v, L (g (L v)) = L v := fun v => by
    have e : g (L v) = s (L.rangeRestrict v) :=
      congrFun (congrArg DFunLike.coe hg) (L.rangeRestrict v)
    rw [e]
    exact congrArg Subtype.val (congrFun (congrArg DFunLike.coe hs) (L.rangeRestrict v))
  refine ⟨g - g ∘ₗ g ∘ₗ L, fun v => ?_⟩
  obtain ⟨w, hw⟩ := hker (show v - g (L v) ∈ LinearMap.ker L by
    rw [LinearMap.mem_ker, map_sub, hLg, sub_self])
  have hfix : L (g (v - g (L v))) = v - g (L v) := by rw [← hw, hLg]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, hsq, map_zero, sub_zero]
  rw [← map_sub g, hfix]
  abel

/-- **A nice structure is extendable exactly when the complex glued with the peripheral circle is
acyclic.** -/
theorem isExtendable_iff_finrank_glueHomology {N : TypeD G} (hN : IsNice N) :
    N.IsExtendable ↔ Module.finrank (ZMod 2) (homology (glueDiff N structureD)) = 0 := by
  rw [CurveExistence.isExtendable_iff_exists_contraction,
    ← finrank_homology_congr (pairsEquiv N) (cornerMatrix N N N.δ).vecMulLinear
      (glueDiff N structureD) fun v => (glueDiff_pairsEquiv hN v).symm]
  set d := cornerMatrix N N N.δ
  have hdd : d * d = 0 := by
    rw [← cornerMatrix_mul isCompatible_δ, N.δ_mul_δ]
    rfl
  rw [Module.finrank_zero_iff, Submodule.Quotient.subsingleton_iff, Submodule.submoduleOf,
    Submodule.comap_subtype_eq_top]
  constructor
  · rintro ⟨e, he⟩ v hv
    replace hv : v ᵥ* d = 0 := hv
    refine ⟨v ᵥ* e, ?_⟩
    show (v ᵥ* e) ᵥ* d = v
    have := congrArg (v ᵥ* ·) he
    simp only [Matrix.vecMul_add, ← Matrix.vecMul_vecMul, hv, Matrix.zero_vecMul, zero_add,
      Matrix.vecMul_one] at this
    exact this
  · intro hker
    obtain ⟨h, hh⟩ := exists_contraction (L := d.vecMulLinear)
      (fun v => by simp [Matrix.vecMul_vecMul, hdd]) hker
    refine ⟨(LinearMap.toMatrix' h)ᵀ, Matrix.ext_iff_vecMul.2 fun v => ?_⟩
    simp only [Matrix.vecMul_add, ← Matrix.vecMul_vecMul, Matrix.vecMul_transpose,
      LinearMap.toMatrix'_mulVec, Matrix.vecMul_one]
    exact hh v

end BorderedFloer.CurvePairing.Peripheral
