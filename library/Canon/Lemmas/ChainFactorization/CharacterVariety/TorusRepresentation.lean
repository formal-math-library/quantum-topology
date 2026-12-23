/-
The representation of the moduli algebra of a torus by quantum tori.
-/
import Canon.ChainFactorization.ModuliAlgebra
import Canon.Lemmas.ChainFactorization.CharacterVariety.TorusModel

/-!
# The representation of the moduli algebra of a torus

For a group without roots the moduli algebra acts on the functions on `Λ ^ g`.

* `ChainFactorization.torusModel`: the representation.
* `ChainFactorization.map_torusModel_momentMatrix`: every boundary matrix acts as `1`.
-/

open CategoryTheory TensorProduct QuantumGroup ChainFactorization.ModuliGenerators
open ChainFactorization.TorusModel

noncomputable section

namespace ChainFactorization

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} (D : RibbonDatum G ℂ q) {g : ℕ}

/-- The inverse in the relations is `rMatrixInv`. -/
theorem inverse_rMatrix_eq (V W : FreeLusztigRep G ℂ q) :
    Ring.inverse (rMatrix D V W) = rMatrixInv D V W :=
  Ring.inverse_unit ⟨rMatrix D V W, rMatrixInv D V W, rMatrix_mul_rMatrixInv D V W,
    rMatrixInv_mul_rMatrix D V W⟩

variable [IsEmpty I]

/-- The operators satisfy the relations. -/
theorem freeLift_relator {r : TensorAlgebra ℂ (Space G q g)} (hr : Relator D g r) :
    freeLift D r = 0 := by
  have hm : ∀ (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q),
      Algebra.TensorProduct.map (AlgHom.id ℂ _) (freeLift D) (ModuliGenerators.matrix l V) =
        loopMat D l V :=
    map_freeLift_universalMatrix D
  cases hr with
  | unit l hl V hV hV₀ ξ =>
    refine freeLift_entriesOf_eq_zero D _ _ ?_ ξ
    rw [hm, map_one, unit_eq D l V hV₀]
  | naturality l hl f ξ =>
    refine freeLift_entriesOf_rTensor_sub D _ _ _ _ ?_ ξ
    rw [hm, hm]
    exact natural_eq D l f
  | fusion l hl V W ξ =>
    refine freeLift_entriesOf_eq_zero D _ _ ?_ ξ
    rw [inverse_rMatrix_eq D V W]
    refine (hm l (ModuliGenerators.tensorObj V W)).trans ((loopMat_tensor D l V W).trans ?_)
    rw [fusion_eq]
    simp only [map_mul, const, map_leftFactor, map_rightFactor, hm,
      Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
  | mulInv l V ξ =>
    refine freeLift_entriesOf_eq_zero D _ _ ?_ ξ
    rw [map_mul, hm, hm, map_one, inv_eq]
  | handle i V W ξ =>
    refine freeLift_entriesOf_eq_zero D _ _ ?_ ξ
    simp only [map_mul, const, map_leftFactor, map_rightFactor, hm,
      Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
    exact handle_eq D i V W
  | handles l m hl hm' hlm V W ξ =>
    refine freeLift_entriesOf_eq_zero D _ _ ?_ ξ
    simp only [inverse_rMatrix_eq D V W]
    simp only [map_mul, const, map_leftFactor, map_rightFactor, hm,
      Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
    exact handles_eq D hlm.ne V W

/-- For a torus the moduli algebra acts on the functions on `Λ ^ g`, the matrix of `a i` by the
functions `z ↦ q^B (x, z i)` and that of `b i` by the translations by `2 x`. -/
def torusModel : moduliAlgebra D g →ₐ[ℂ] Op Λ g :=
  RingQuot.liftAlgHom ℂ ⟨freeLift D, by
    rintro _ _ ⟨rfl, r, hr, h, rfl⟩
    refine (freeLift_tensorAct D h r).trans ?_
    rw [freeLift_relator D hr, smul_zero, map_zero]⟩

theorem map_torusModel_loopMatrix (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q) :
    Algebra.TensorProduct.map (AlgHom.id ℂ _) (torusModel D) (loopMatrix D g l V) =
      loopMat D l V := by
  rw [loopMatrix, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]
  have h : (torusModel D).comp (moduliAlgebra.mk D g) = freeLift D :=
    AlgHom.ext fun t => RingQuot.liftAlgHom_mkAlgHom_apply ℂ _ _ t
  rw [AlgHom.id_comp, h]
  exact map_freeLift_universalMatrix D l V

/-- For a torus every boundary matrix acts as `1`. -/
theorem map_torusModel_momentMatrix (V : FreeLusztigRep G ℂ q) :
    Algebra.TensorProduct.map (AlgHom.id ℂ _) (torusModel D) (momentMatrix D g V) = 1 := by
  rw [momentMatrix, map_list_prod]
  refine List.prod_eq_one fun M hM => ?_
  obtain ⟨N, hN, rfl⟩ := List.mem_map.1 hM
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hN
  simp only [handleMatrix, map_mul, map_torusModel_loopMatrix, Algebra.TensorProduct.map_tmul,
    map_one, AlgHom.id_apply]
  exact moment_eq D i V

end ChainFactorization

end
