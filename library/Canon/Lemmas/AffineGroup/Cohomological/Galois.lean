/-
Two points of `GL_n` with the same invariants differ by a point of the subgroup.
-/
import Canon.Lemmas.AffineGroup.Cohomological.OrbitMap
import Canon.Lemmas.AffineGroup.Cohomological.SectionIntegral

/-!
# The translation function of a chart

Let `A` be an algebra over the coordinate ring of `GL_n` on which a minor of the translates is
invertible, and let `B` contain the ratios of the translates by that minor.  The two points `x`,
`y` of `GL_n` over `A ⊗[B] A` have `x⁻¹ y` in the subgroup, and the resulting map
`H → A ⊗[B] A` is equivariant for the action on the right factor.

## Main results

* `AffineGroup.exists_translationHom`: the map.
-/

noncomputable section

open TensorProduct Coalgebra MvPolynomial
open RightComodule.IsAlgebraCoaction (leftFactor rightFactor toFibreSquare)

namespace AffineGroup

/-- Multiplying a sum of pure tensors by a pure tensor with second leg one. -/
theorem tmul_one_mul_sum {k R H ι : Type*} [Field k] [CommRing R] [Algebra k R] [CommRing H]
    [Algebra k H] [Fintype ι] (x : R) (y : ι → R) (h : ι → H) :
    (x ⊗ₜ[k] (1 : H)) * ∑ l, y l ⊗ₜ[k] h l = ∑ l, (x * y l) ⊗ₜ[k] h l := by
  simp [Finset.mul_sum]

variable {d : ℕ} {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {c : Fin d → Fin d → H} (hc : FDComod.IsComatrix (k := k) c)
  {A : Type*} [CommRing A] [Algebra k A] (α : GLCoord d k →ₐ[k] A) (B : Subalgebra k A)
  {m : ℕ} {b : Fin m → MvPolynomial (Fin d × Fin d) k}

include hc in
/-- The entries of `x⁻¹ y` satisfy the equations of the subgroup when `x` and `y` have the same
ratios of translates. -/
theorem aeval_inv_mul_eq_zero
    (hb : ∀ j, aeval (fun p : Fin d × Fin d ↦ c p.1 p.2) (b j) = 0)
    (L : Fin m → MvPolynomial (Fin d × Fin d) k →ₗ[k] k)
    (hL : IsUnit ((translateMinor L b).map α).det)
    (hrB : ∀ ℓ j, Matrix.vecMul (fun i ↦ α (translateEntry ℓ (b i)))
      ((translateMinor L b).map α)⁻¹ j ∈ B) (j : Fin m) :
    aeval (fun p : Fin d × Fin d ↦ ∑ l,
        leftFactor B (α ((Matrix.of (entryFun (d := d) (k := k)))⁻¹ p.1 l)) *
          rightFactor B (α (entryFun l p.2))) (b j) = 0 := by
  classical
  set T := (translateMinor L b).map α with hT
  set U := T⁻¹
  let t : (MvPolynomial (Fin d × Fin d) k →ₗ[k] k) → Fin m → A :=
    fun ℓ i ↦ α (translateEntry ℓ (b i))
  let X : Fin d → Fin d → A ⊗[B] A := fun i l ↦ leftFactor B (α (entryFun i l))
  let Y : Fin d → Fin d → A ⊗[B] A := fun i l ↦ rightFactor B (α (entryFun i l))
  let Xi : Fin d → Fin d → A ⊗[B] A := fun i l ↦
    leftFactor B (α ((Matrix.of (entryFun (d := d) (k := k)))⁻¹ i l))
  have hXiX : (fun i j ↦ ∑ l, Xi i l * X l j) =
      fun i j ↦ (1 : Matrix (Fin d) (Fin d) (A ⊗[B] A)) i j := by
    have h := map_inv_mul ((leftFactor B).comp α).toRingHom (isUnit_det_entryFun (d := d) (k := k))
    funext i j
    exact congrFun (congrFun h i) j
  let Γ' : Matrix (Fin m) (Fin m) (A ⊗[B] A) := U.map (leftFactor B) * T.map (rightFactor B)
  have hYX : ∀ j, polyCoact k Y (b j) = ∑ i, polyCoact k X (b i) * (1 ⊗ₜ Γ' i j) := by
    intro j
    refine eq_of_contract fun ℓ ↦ ?_
    have h1 : Matrix.vecMul (fun l ↦ leftFactor B (t ℓ l)) (U.map (leftFactor B)) =
        Matrix.vecMul (fun l ↦ rightFactor B (t ℓ l)) (U.map (rightFactor B)) := by
      funext l
      have := RightComodule.IsAlgebraCoaction.leftFactor_eq_rightFactor B (hrB ℓ l)
      simpa [t, Matrix.vecMul, dotProduct] using this
    have hrow : Matrix.vecMul (fun l ↦ leftFactor B (t ℓ l)) Γ' =
        fun l ↦ rightFactor B (t ℓ l) := by
      rw [← Matrix.vecMul_vecMul, h1, Matrix.vecMul_vecMul,
        show U.map (rightFactor B) * T.map (rightFactor B) = 1 from
          map_inv_mul (rightFactor B).toRingHom hL, Matrix.vecMul_one]
    have hY : contractWith ℓ (polyCoact k Y (b j)) = rightFactor B (t ℓ j) := by
      simp only [t, translateEntry, contractWith_map, map_polyCoact, Y]
    have hX : ∀ i, contractWith ℓ (polyCoact k X (b i)) = leftFactor B (t ℓ i) := fun i ↦ by
      simp only [t, translateEntry, contractWith_map, map_polyCoact, X]
    rw [hY, map_sum, ← congrFun hrow j]
    simp only [contractWith_mul, hX, Matrix.vecMul, dotProduct]
  let g : Fin d → Fin d → A ⊗[B] A := fun i j ↦ ∑ l, Xi i l * Y l j
  have h : polyCoact k g (b j) = ∑ i, b i ⊗ₜ[k] Γ' i j := by
    rw [show g = fun i j ↦ ∑ l, Xi i l * Y l j from rfl, ← translateExt_polyCoact, hYX, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, translateExt_one_tmul, translateExt_polyCoact, hXiX, polyCoact_one,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hb1 : ∀ i, aeval (fun p : Fin d × Fin d ↦
      (1 : Matrix (Fin d) (Fin d) k) p.1 p.2) (b i) = 0 := by
    intro i
    have hev : (Bialgebra.counitAlgHom k H).comp (aeval fun p : Fin d × Fin d ↦ c p.1 p.2) =
        aeval (fun p : Fin d × Fin d ↦ (1 : Matrix (Fin d) (Fin d) k) p.1 p.2) :=
      MvPolynomial.algHom_ext fun p ↦ by simp [hc.2, Matrix.one_apply]
    rw [← hev, AlgHom.comp_apply, hb, map_zero]
  change aeval (fun p : Fin d × Fin d ↦ g p.1 p.2) (b j) = 0
  rw [← contractWith_eval_polyCoact, h, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [contractWith_tmul, AlgHom.toLinearMap_apply, hb1, zero_smul]

/-- The map out of the coordinate ring of the subgroup that sends the entries to those of
`x⁻¹ y`, with its equivariance. -/
theorem exists_translationHom
    (htop : Algebra.adjoin k (Set.range fun p : Fin d × Fin d ↦ c p.1 p.2) = ⊤)
    (hspan : Ideal.span (Set.range b) =
      RingHom.ker (aeval fun p : Fin d × Fin d ↦ c p.1 p.2))
    (L : Fin m → MvPolynomial (Fin d × Fin d) k →ₗ[k] k)
    (hL : IsUnit ((translateMinor L b).map α).det)
    (hrB : ∀ ℓ j, Matrix.vecMul (fun i ↦ α (translateEntry ℓ (b i)))
      ((translateMinor L b).map α)⁻¹ j ∈ B)
    {P : RightComodule k H A} (hP : P.IsAlgebraCoaction)
    (hαδ : ∀ a, P.coact (α a) = Algebra.TensorProduct.map α (AlgHom.id k H) (coordCoact hc a)) :
    ∃ θ : H →ₐ[k] A ⊗[B] A, ∀ h, ∃ z : A ⊗[k] A, toFibreSquare B z = θ h ∧
      hP.rightFactorCoact B z = Algebra.TensorProduct.map θ (AlgHom.id k H) (comul h) := by
  classical
  set ev := aeval (R := k) fun p : Fin d × Fin d ↦ c p.1 p.2 with hev
  have hevsurj : Function.Surjective ev := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval]
    exact htop
  have hb : ∀ j, ev (b j) = 0 := fun j ↦
    RingHom.mem_ker.mp (hspan ▸ Ideal.subset_span ⟨j, rfl⟩)
  let z : Fin d → Fin d → A ⊗[k] A := fun i j ↦ ∑ l,
    α ((Matrix.of (entryFun (d := d) (k := k)))⁻¹ i l) ⊗ₜ[k] α (entryFun l j)
  let g : Fin d × Fin d → A ⊗[B] A := fun p ↦ toFibreSquare B (z p.1 p.2)
  have hker : ∀ a ∈ RingHom.ker ev, aeval g a = 0 := by
    intro a ha
    have : RingHom.ker ev ≤ RingHom.ker (aeval g) := by
      rw [← hspan, Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      have h := aeval_inv_mul_eq_zero hc α B hb L hL hrB j
      rw [SetLike.mem_coe, RingHom.mem_ker, ← h]
      congr 2
      funext p
      simp [g, z, toFibreSquare]
    exact this ha
  let θ : H →ₐ[k] A ⊗[B] A := (Ideal.Quotient.liftₐ (RingHom.ker ev) (aeval g) hker).comp
    (Ideal.quotientKerAlgEquivOfSurjective hevsurj).symm.toAlgHom
  have hθ : ∀ i j, θ (c i j) = toFibreSquare B (z i j) := by
    intro i j
    have h : (Ideal.quotientKerAlgEquivOfSurjective hevsurj).symm (c i j) =
        Ideal.Quotient.mk _ (MvPolynomial.X (i, j)) := by
      rw [AlgEquiv.symm_apply_eq]
      simp [hev]
    simp only [θ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, h]
    exact aeval_X g (i, j)
  have hz : ∀ i j, hP.rightFactorCoact B (z i j) = ∑ l, toFibreSquare B (z i l) ⊗ₜ[k] c l j := by
    intro i j
    simp only [z, map_sum, RightComodule.IsAlgebraCoaction.rightFactorCoact_tmul, hαδ, entryFun,
      coordCoact_entry, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, tmul_one_mul_sum,
      toFibreSquare,
      Algebra.TensorProduct.productMap_apply_tmul, TensorProduct.sum_tmul]
    exact Finset.sum_comm
  let S : Subalgebra k H :=
    { carrier := {h | ∃ z : A ⊗[k] A, toFibreSquare B z = θ h ∧
        hP.rightFactorCoact B z = Algebra.TensorProduct.map θ (AlgHom.id k H) (comul h)}
      mul_mem' := by
        rintro x y ⟨u, hu, hu'⟩ ⟨v, hv, hv'⟩
        exact ⟨u * v, by rw [map_mul, map_mul, hu, hv],
          by rw [map_mul, Bialgebra.comul_mul, map_mul, hu', hv']⟩
      add_mem' := by
        rintro x y ⟨u, hu, hu'⟩ ⟨v, hv, hv'⟩
        exact ⟨u + v, by rw [map_add, map_add, hu, hv],
          by rw [map_add, map_add, map_add, hu', hv']⟩
      algebraMap_mem' := fun r ↦ ⟨algebraMap k _ r, by rw [AlgHom.commutes, AlgHom.commutes],
        by rw [AlgHom.commutes, ← Bialgebra.comulAlgHom_apply, AlgHom.commutes, AlgHom.commutes]⟩ }
  have hS : S = ⊤ := by
    rw [eq_top_iff, ← htop]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨⟨i, j⟩, rfl⟩
    refine ⟨z i j, (hθ i j).symm, ?_⟩
    rw [hz, hc.1, map_sum]
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hθ]
  exact ⟨θ, fun h ↦ (show h ∈ S by rw [hS]; exact Algebra.mem_top)⟩

end AffineGroup
