import Canon.Lemmas.BandInsulator.LatticeTorus
import Canon.Lemmas.MeasureTheory.L2Multiplication
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.Normed

/-!
# Operators on lattice functions given by matrix-valued symbols

A continuous function on the Brillouin torus multiplies the Bloch transforms of square-summable
functions on the translations, isometrically in the supremum norm, and a continuous matrix-valued
function multiplies those of vector-valued functions.

## Main results

* `AltlandZirnbauer.LatticeSymmetry.scalarOp`: the scalar multiplier, as a star homomorphism.
* `AltlandZirnbauer.LatticeSymmetry.mulOp`: the operator of a matrix-valued symbol.
* `AltlandZirnbauer.LatticeSymmetry.mulOp_point`: its values on functions supported at a point.
* `AltlandZirnbauer.LatticeSymmetry.mulOp_comp`, `adjoint_mulOp`: products and adjoints.
* `AltlandZirnbauer.LatticeSymmetry.norm_entry_le_norm_mulOp`, `norm_mulOp_le`: the norm.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace Matrix

attribute [local instance] instMeasureSpaceUnitAddCircle
  instIsAddHaarMeasureUnitAddCircleVolume instIsProbabilityMeasureUnitAddCircleVolume

namespace AltlandZirnbauer.LatticeSymmetry

variable {d : ℕ} (σ : LatticeSymmetry d) {m m' m'' : ℕ}

/-- Square-summable scalar functions on the translations. -/
abbrev ScalarSpace : Type := lp (fun _ : σ.translations => ℂ) 2

/-- Multiplication of Bloch transforms by a continuous function on the Brillouin torus. -/
def scalarOp : C(σ.Torus, ℂ) →⋆ₐ[ℂ] σ.ScalarSpace →L[ℂ] σ.ScalarSpace :=
  (StarAlgHomClass.toStarAlgHom σ.torusBasis.repr.conjStarAlgEquiv).comp
    (Lp.continuousMul.comp σ.pull)

theorem scalarOp_apply (w : C(σ.Torus, ℂ)) (v : σ.ScalarSpace) :
    σ.scalarOp w v =
      σ.torusBasis.repr (Lp.continuousMul (σ.pull w) (σ.torusBasis.repr.symm v)) := rfl

theorem scalarOp_injective : Function.Injective σ.scalarOp :=
  σ.torusBasis.repr.conjStarAlgEquiv.injective.comp
    (Lp.continuousMul_injective.comp σ.pull_injective)

/-- The norm of a multiplier is the supremum of its modulus. -/
theorem norm_scalarOp (w : C(σ.Torus, ℂ)) : ‖σ.scalarOp w‖ = ‖w‖ :=
  letI : CStarAlgebra (σ.ScalarSpace →L[ℂ] σ.ScalarSpace) := {}
  NonUnitalStarAlgHom.norm_map σ.scalarOp σ.scalarOp_injective w

/-- A multiplier sends coefficients to the coefficients of the product. -/
theorem scalarOp_coefficients (w v : C(σ.Torus, ℂ)) :
    σ.scalarOp w (σ.coefficients v) = σ.coefficients (w * v) := by
  rw [scalarOp_apply, coefficients_apply, coefficients_apply, LinearIsometryEquiv.symm_apply_apply,
    Lp.continuousMul_toLp, map_mul σ.pull]

open Classical in
theorem scalarOp_single (w : C(σ.Torus, ℂ)) (n : σ.translations) :
    σ.scalarOp w (lp.single 2 n 1) = σ.coefficients (w * σ.charFun n) := by
  rw [← coefficients_charFun, scalarOp_coefficients]

/-- A component of a vector-valued lattice function. -/
def component (j : Fin m) : σ.LatticeSpace m →L[ℂ] σ.ScalarSpace :=
  lp.mapCLM 2 (fun _ => EuclideanSpace.proj j) zero_le_one fun _ =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v =>
      (PiLp.norm_apply_le v j).trans_eq (one_mul _).symm

/-- A scalar lattice function placed in one component. -/
def insertComponent (i : Fin m) : σ.ScalarSpace →L[ℂ] σ.LatticeSpace m :=
  lp.mapCLM 2 (fun _ => ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single i (1 : ℂ)))
    zero_le_one fun _ => by
      rw [ContinuousLinearMap.norm_toSpanSingleton, PiLp.norm_single, norm_one]

theorem component_apply (j : Fin m) (f : σ.LatticeSpace m) (l : σ.translations) :
    (σ.component j f : σ.translations → ℂ) l =
      (f : σ.translations → EuclideanSpace ℂ (Fin m)) l j := rfl

theorem insertComponent_apply (i : Fin m) (v : σ.ScalarSpace) (l : σ.translations) :
    (σ.insertComponent i v : σ.translations → EuclideanSpace ℂ (Fin m)) l =
      (v : σ.translations → ℂ) l • EuclideanSpace.single i (1 : ℂ) := rfl

theorem component_insertComponent (i j : Fin m) (v : σ.ScalarSpace) :
    σ.component j (σ.insertComponent i v) = if i = j then v else 0 := by
  refine lp.ext (funext fun l => ?_)
  rw [component_apply, insertComponent_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

theorem sum_insertComponent_component (f : σ.LatticeSpace m) :
    ∑ i, σ.insertComponent i (σ.component i f) = f := by
  refine lp.ext (funext fun l => PiLp.ext fun j => ?_)
  rw [lp.coeFn_sum, Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp [insertComponent_apply, component_apply]

/-- Two lattice functions with the same components are equal. -/
theorem ext_component {f f' : σ.LatticeSpace m} (h : ∀ i, σ.component i f = σ.component i f') :
    f = f' := by
  rw [← σ.sum_insertComponent_component f, ← σ.sum_insertComponent_component f']
  simp_rw [h]

theorem inner_eq_sum_component (f f' : σ.LatticeSpace m) :
    ⟪f, f'⟫_ℂ = ∑ i, ⟪σ.component i f, σ.component i f'⟫_ℂ := by
  simp only [lp.inner_eq_tsum]
  refine Eq.trans (tsum_congr fun l => ?_)
    (Summable.tsum_finsetSum fun i _ => lp.summable_inner (σ.component i f) (σ.component i f'))
  exact PiLp.inner_apply _ _

/-- An entry of a matrix-valued symbol. -/
def entry (K : C(σ.Torus, Matrix (Fin m') (Fin m) ℂ)) (i : Fin m') (j : Fin m) : C(σ.Torus, ℂ) :=
  ⟨fun χ => K χ i j, K.continuous.matrix_elem i j⟩

theorem entry_apply (K : C(σ.Torus, Matrix (Fin m') (Fin m) ℂ)) (i : Fin m') (j : Fin m)
    (χ : σ.Torus) : σ.entry K i j χ = K χ i j := rfl

/-- The operator multiplying Bloch transforms by a matrix-valued symbol. -/
def mulOp (K : C(σ.Torus, Matrix (Fin m') (Fin m) ℂ)) :
    σ.LatticeSpace m →L[ℂ] σ.LatticeSpace m' :=
  ∑ i, ∑ j, (σ.insertComponent i).comp ((σ.scalarOp (σ.entry K i j)).comp (σ.component j))

theorem component_mulOp (K : C(σ.Torus, Matrix (Fin m') (Fin m) ℂ)) (f : σ.LatticeSpace m)
    (i : Fin m') :
    σ.component i (σ.mulOp K f) = ∑ j, σ.scalarOp (σ.entry K i j) (σ.component j f) := by
  simp only [mulOp, FunLike.coe_sum, Finset.sum_apply, map_sum,
    ContinuousLinearMap.comp_apply, component_insertComponent]
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
  simp

open Classical in
theorem component_point (j : Fin m) (n : σ.translations) (v : EuclideanSpace ℂ (Fin m)) :
    σ.component j (σ.point n v) = v j • lp.single 2 n (1 : ℂ) := by
  refine lp.ext (funext fun l => ?_)
  rw [component_apply, point, lp.coeFn_smul, Pi.smul_apply, lp.single_apply, lp.single_apply]
  by_cases h : l = n
  · subst h; simp
  · simp [h]

/-- The image of the function at `n` with value `v` has Bloch transform `χ ↦ K χ (χ(n) v)`. -/
theorem mulOp_point (K : C(σ.Torus, Matrix (Fin m') (Fin m) ℂ)) (n : σ.translations)
    (v : EuclideanSpace ℂ (Fin m)) (l : σ.translations) :
    (σ.mulOp K (σ.point n v) : σ.translations → EuclideanSpace ℂ (Fin m')) l =
      σ.fourierCoefficient (fun χ => Matrix.toEuclideanLin (K χ) ((χ n : ℂ) • v)) l := by
  have hc : Continuous fun χ => Matrix.toEuclideanLin (K χ) ((χ n : ℂ) • v) := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    exact (PiLp.continuous_toLp 2 fun _ : Fin m' => ℂ).comp (K.continuous.matrix_mulVec
      ((PiLp.continuous_ofLp 2 fun _ : Fin m => ℂ).comp
        ((σ.charFun n).continuous.smul continuous_const)))
  ext i
  refine Eq.trans ?_ (σ.fourierCoefficient_apply ⟨_, hc⟩
    (∑ j, v j • (σ.entry K i j * σ.charFun n)) i (fun χ => by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, entry_apply,
        charFun_apply]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring) l).symm
  rw [← component_apply, component_mulOp, map_sum]
  simp only [component_point, map_smul, scalarOp_single]

/-- Products of symbols give composites of operators. -/
theorem mulOp_comp (K : C(σ.Torus, Matrix (Fin m'') (Fin m') ℂ))
    (L : C(σ.Torus, Matrix (Fin m') (Fin m) ℂ)) (M : C(σ.Torus, Matrix (Fin m'') (Fin m) ℂ))
    (h : ∀ χ, M χ = K χ * L χ) : (σ.mulOp K).comp (σ.mulOp L) = σ.mulOp M := by
  refine ContinuousLinearMap.ext fun f => σ.ext_component fun i => ?_
  rw [ContinuousLinearMap.comp_apply, component_mulOp, component_mulOp]
  simp only [component_mulOp, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : σ.entry M i j = ∑ k, σ.entry K i k * σ.entry L k j :=
    ContinuousMap.ext fun χ => by simp [entry_apply, h, Matrix.mul_apply]
  rw [he, map_sum, FunLike.coe_sum, Finset.sum_apply]
  simp only [map_mul, mul_apply_eq_comp]

/-- The identity symbol gives the identity. -/
theorem mulOp_one (K : C(σ.Torus, Matrix (Fin m) (Fin m) ℂ)) (h : ∀ χ, K χ = 1) :
    σ.mulOp K = ContinuousLinearMap.id ℂ (σ.LatticeSpace m) := by
  refine ContinuousLinearMap.ext fun f => σ.ext_component fun i => ?_
  have he : ∀ j, σ.entry K i j = if i = j then 1 else 0 := fun j =>
    ContinuousMap.ext fun χ => by by_cases hij : i = j <;> simp [entry_apply, h, hij]
  rw [component_mulOp, Finset.sum_eq_single i (fun j _ hj => by simp [he, Ne.symm hj]) (by simp)]
  simp [he, one_apply_eq_self]

/-- The conjugate transpose gives the adjoint. -/
theorem adjoint_mulOp (K : C(σ.Torus, Matrix (Fin m') (Fin m) ℂ))
    (L : C(σ.Torus, Matrix (Fin m) (Fin m') ℂ)) (h : ∀ χ, L χ = (K χ)ᴴ) :
    ContinuousLinearMap.adjoint (σ.mulOp K) = σ.mulOp L := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f f' => ?_).symm
  rw [inner_eq_sum_component, inner_eq_sum_component]
  simp only [component_mulOp, sum_inner, inner_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : σ.entry L j i = star (σ.entry K i j) :=
    ContinuousMap.ext fun χ => by simp [entry_apply, h]
  rw [he, map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

theorem mulOp_add (K L : C(σ.Torus, Matrix (Fin m') (Fin m) ℂ)) :
    σ.mulOp (K + L) = σ.mulOp K + σ.mulOp L := by
  refine ContinuousLinearMap.ext fun f => σ.ext_component fun i => ?_
  simp only [_root_.map_add, add_apply, component_mulOp,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show σ.entry (K + L) i j = σ.entry K i j + σ.entry L i j from rfl, map_add,
    add_apply]

theorem mulOp_smul (c : ℂ) (K : C(σ.Torus, Matrix (Fin m') (Fin m) ℂ)) :
    σ.mulOp (c • K) = c • σ.mulOp K := by
  refine ContinuousLinearMap.ext fun f => σ.ext_component fun i => ?_
  simp only [_root_.map_smul, smul_apply, component_mulOp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show σ.entry (c • K) i j = c • σ.entry K i j from rfl, map_smul,
    smul_apply]

theorem mulOp_sub (K L : C(σ.Torus, Matrix (Fin m') (Fin m) ℂ)) :
    σ.mulOp (K - L) = σ.mulOp K - σ.mulOp L := by
  rw [eq_sub_iff_add_eq, ← mulOp_add, sub_add_cancel]

/-- A multiple of the identity by the evaluation at a translation gives the translation. -/
theorem mulOp_charFun (K : C(σ.Torus, Matrix (Fin m) (Fin m) ℂ)) (n : σ.translations)
    (h : ∀ χ, K χ = (χ n : ℂ) • 1) (f : σ.LatticeSpace m) (l : σ.translations) :
    (σ.mulOp K f : σ.translations → EuclideanSpace ℂ (Fin m)) l =
      (f : σ.translations → EuclideanSpace ℂ (Fin m)) (n⁻¹ * l) := by
  classical
  ext i
  have he : ∀ j, σ.entry K i j = if i = j then σ.charFun n else 0 := fun j =>
    ContinuousMap.ext fun χ => by
      by_cases hij : i = j <;> simp [entry_apply, h, hij, charFun_apply]
  rw [← component_apply, component_mulOp,
    Finset.sum_eq_single i (fun j _ hj => by simp [he, Ne.symm hj]) (by simp),
    ← component_apply, he, if_pos rfl]
  have hs := (lp.hasSum_single (p := 2) (by simp) (σ.component i f)).map
    (((lp.evalCLM ℂ (fun _ : σ.translations => ℂ) 2 l).comp (σ.scalarOp (σ.charFun n))))
    (ContinuousLinearMap.continuous _)
  refine hs.unique ?_
  have hk : ∀ k, (σ.scalarOp (σ.charFun n)
      (lp.single 2 k ((σ.component i f : σ.translations → ℂ) k))
      : σ.translations → ℂ) l =
      if k = n⁻¹ * l then (σ.component i f : σ.translations → ℂ) k else 0 := fun k => by
    rw [show ((σ.component i f : σ.translations → ℂ) k) =
        (σ.component i f : σ.translations → ℂ) k • (1 : ℂ) by simp, lp.single_smul, map_smul,
      scalarOp_single, ← charFun_mul, coefficients_charFun, lp.coeFn_smul, Pi.smul_apply,
      lp.single_apply]
    by_cases h' : k = n⁻¹ * l
    · subst h'; simp
    · have : l ≠ n * k := fun e => h' (by rw [e, inv_mul_cancel_left])
      simp [h', this]
  refine (hasSum_ite_eq (n⁻¹ * l) ((σ.component i f : σ.translations → ℂ) (n⁻¹ * l))).congr_fun
    fun k => ?_
  show (σ.scalarOp (σ.charFun n) (lp.single 2 k _) : σ.translations → ℂ) l = _
  rw [hk]
  split_ifs with h' <;> simp [h']

theorem norm_component_le (j : Fin m) : ‖σ.component j‖ ≤ 1 :=
  lp.norm_mapCLM_le _ _ _ _

theorem norm_insertComponent_le (i : Fin m) : ‖σ.insertComponent i‖ ≤ 1 :=
  lp.norm_mapCLM_le _ _ _ _

/-- The operator norm is at most the sum of the norms of the entries. -/
theorem norm_mulOp_le (K : C(σ.Torus, Matrix (Fin m') (Fin m) ℂ)) :
    ‖σ.mulOp K‖ ≤ ∑ i, ∑ j, ‖σ.entry K i j‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  calc ‖(σ.insertComponent i).comp ((σ.scalarOp (σ.entry K i j)).comp (σ.component j))‖
      ≤ ‖σ.insertComponent i‖ * (‖σ.scalarOp (σ.entry K i j)‖ * ‖σ.component j‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖σ.entry K i j‖ * 1) := by
        rw [σ.norm_scalarOp]
        gcongr
        exacts [σ.norm_insertComponent_le i, σ.norm_component_le j]
    _ = _ := by ring

/-- The supremum of each entry is at most the operator norm. -/
theorem norm_entry_le_norm_mulOp (K : C(σ.Torus, Matrix (Fin m') (Fin m) ℂ)) (i : Fin m')
    (j : Fin m) : ‖σ.entry K i j‖ ≤ ‖σ.mulOp K‖ := by
  have h : σ.scalarOp (σ.entry K i j) =
      (σ.component i).comp ((σ.mulOp K).comp (σ.insertComponent j)) := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, component_mulOp,
      Finset.sum_eq_single j (fun k _ hk => by simp [component_insertComponent, Ne.symm hk])
        (by simp)]
    simp [component_insertComponent]
  rw [← σ.norm_scalarOp, h]
  calc _ ≤ ‖σ.component i‖ * (‖σ.mulOp K‖ * ‖σ.insertComponent j‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖σ.mulOp K‖ * 1) := by
        gcongr
        exacts [σ.norm_component_le i, σ.norm_insertComponent_le j]
    _ = _ := by ring

/-- An operator determines its symbol. -/
theorem mulOp_injective : Function.Injective (σ.mulOp (m := m) (m' := m')) := by
  intro K L h
  refine ContinuousMap.ext fun χ => Matrix.ext fun i j => ?_
  have h0 : ‖σ.entry (K - L) i j‖ ≤ 0 := by
    refine (σ.norm_entry_le_norm_mulOp _ i j).trans_eq ?_
    rw [mulOp_sub, h, sub_self, norm_zero]
  have h1 := DFunLike.congr_fun (norm_le_zero_iff.1 h0) χ
  simpa [entry_apply, sub_eq_zero] using h1

/-- Continuous additive maps that agree on functions supported at points are equal. -/
theorem eq_of_eq_point {E : Type*} [AddCommMonoid E] [TopologicalSpace E] [T2Space E]
    (A B : σ.LatticeSpace m →+ E) (hA : Continuous A) (hB : Continuous B)
    (h : ∀ n v, A (σ.point n v) = B (σ.point n v)) : A = B := by
  classical
  refine AddMonoidHom.ext fun f => ?_
  have hs := lp.hasSum_single (p := 2) (by simp) f
  refine (hs.map A hA).unique ((hs.map B hB).congr_fun fun n => ?_)
  simpa [point] using h n ((f : σ.translations → EuclideanSpace ℂ (Fin m)) n)

end AltlandZirnbauer.LatticeSymmetry

end
