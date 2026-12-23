/-
The reflection equations and the moment map equation in the moduli algebra.
-/
import Canon.ChainFactorization.ModuliAlgebra
import Canon.Lemmas.ChainFactorization.CharacterVariety.Braiding
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.LoopCommutation

/-!
# The moment map equation of `μ_q`

Since the exchange after `R` is a morphism, fusion and naturality give every loop `a i`, `b i`
its reflection equation.  With `P = R X_W R⁻¹` and `N = R₂₁⁻¹ X_W R₂₁` on `V ⊗ W`, the handle of
the loop `X` moves `P` to `N`, the later handles commute with `P` and the earlier ones with `N`,
so that the boundary matrix moves `P` to `N` in every genus.

## Main results

* `ChainFactorization.exchangeFactors`: the exchange of the factors on matrices.
* `ChainFactorization.loopMatrix_reflection_left`, `ChainFactorization.commute_loopMatrix_left`:
  the reflection equations of one loop, at every unit.
* `ChainFactorization.momentMatrix_mul_loopMatrix`: **the moment map equation**, in every genus
  and for every loop.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup

noncomputable section

namespace ChainFactorization

open ModuliGenerators

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} (D : RibbonDatum G ℂ q) {g : ℕ}
  (V W : FreeLusztigRep G ℂ q)

/-- A product in which one factor moves `P` to `N`, the later ones commute with `P` and the
earlier ones with `N`, moves `P` to `N`. -/
theorem prod_ofFn_semiconjBy {A : Type*} [Monoid A] {n : ℕ} (f : Fin n → A) (j : Fin n) {P N : A}
    (hj : SemiconjBy (f j) P N) (hlater : ∀ i, j < i → Commute (f i) P)
    (hearlier : ∀ i, i < j → Commute (f i) N) : SemiconjBy (List.ofFn f).prod P N := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]
    induction j using Fin.cases with
    | zero =>
      refine hj.mul_left (Commute.list_prod_left _ _ fun x hx => ?_)
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact hlater _ (Fin.succ_pos i)
    | succ j =>
      exact SemiconjBy.mul_left (hearlier 0 (Fin.succ_pos j))
        (ih _ j hj (fun i hi => hlater _ (Fin.succ_lt_succ_iff.2 hi))
          fun i hi => hearlier _ (Fin.succ_lt_succ_iff.2 hi))

/-- The exchange of the factors on matrices. -/
def exchangeFactors : Module.End ℂ (W.obj.V ⊗[ℂ] V.obj.V) ⊗[ℂ] moduliAlgebra D g →ₐ[ℂ]
    Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] moduliAlgebra D g :=
  Algebra.TensorProduct.map ((TensorProduct.comm ℂ W.obj.V V.obj.V).conjAlgEquiv ℂ).toAlgHom
    (AlgHom.id ℂ _)

theorem exchangeFactors_leftFactor (t : Module.End ℂ W.obj.V ⊗[ℂ] moduliAlgebra D g) :
    exchangeFactors D V W (leftFactor V.obj.V t) = rightFactor V.obj.V t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul e a =>
    simp only [exchangeFactors, leftFactor, rightFactor, Algebra.TensorProduct.map_tmul]
    congr 1
    exact TensorProduct.ext' fun v w => rfl
  | add u v hu hv => simp [hu, hv]

theorem exchangeFactors_rightFactor (t : Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g) :
    exchangeFactors D V W (rightFactor W.obj.V t) = leftFactor W.obj.V t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul e a =>
    simp only [exchangeFactors, leftFactor, rightFactor, Algebra.TensorProduct.map_tmul]
    congr 1
    exact TensorProduct.ext' fun v w => rfl
  | add u v hu hv => simp [hu, hv]

/-- A constant matrix in the moduli algebra. -/
abbrev scalarMatrix {M : Type*} [AddCommGroup M] [Module ℂ M] (f : Module.End ℂ M) :
    Module.End ℂ M ⊗[ℂ] moduliAlgebra D g :=
  f ⊗ₜ[ℂ] 1

theorem rMatrixOp_mul_rMatrixOpInv_eq :
    rMatrixOp D V W * rMatrixOpInv D V W = 1 ∧ rMatrixOpInv D V W * rMatrixOp D V W = 1 := by
  constructor <;> refine LinearMap.ext fun t => ?_ <;>
    simp [rMatrixOp, rMatrixOpInv, ← Module.End.mul_apply (rMatrix D W V),
      ← Module.End.mul_apply (rMatrixInv D W V)]

/-- The R-matrix as a unit among the matrices. -/
def rUnit : (Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] moduliAlgebra D g)ˣ where
  val := scalarMatrix D (rMatrix D V W)
  inv := scalarMatrix D (rMatrixInv D V W)
  val_inv := by simp [← Algebra.TensorProduct.one_def]
  inv_val := by simp [← Algebra.TensorProduct.one_def]

/-- `R₂₁` as a unit among the matrices. -/
def rOpUnit : (Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] moduliAlgebra D g)ˣ where
  val := scalarMatrix D (rMatrixOp D V W)
  inv := scalarMatrix D (rMatrixOpInv D V W)
  val_inv := by simp [(rMatrixOp_mul_rMatrixOpInv_eq D V W).1, ← Algebra.TensorProduct.one_def]
  inv_val := by simp [(rMatrixOp_mul_rMatrixOpInv_eq D V W).2, ← Algebra.TensorProduct.one_def]

theorem exchangeFactors_rUnit :
    exchangeFactors (g := g) D V W (rUnit D W V).val = (rOpUnit D V W).val ∧
      exchangeFactors (g := g) D V W (rOpUnit D W V).val = (rUnit D V W).val ∧
      exchangeFactors (g := g) D V W (rUnit D W V)⁻¹.val = (rOpUnit D V W)⁻¹.val ∧
      exchangeFactors (g := g) D V W (rOpUnit D W V)⁻¹.val = (rUnit D V W)⁻¹.val := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [exchangeFactors, rUnit, rOpUnit, Units.inv_mk, scalarMatrix,
      Algebra.TensorProduct.map_tmul, map_one] <;>
    congr 1 <;> refine TensorProduct.ext' fun v w => ?_ <;>
    simp [rMatrixOp, rMatrixOpInv, LinearEquiv.conjAlgEquiv_apply]

/-- The matrix `R X_W R⁻¹`. -/
def pushed (l : SurfaceLoop g) : Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] moduliAlgebra D g :=
  (rUnit D V W).val * rightFactor V.obj.V (loopMatrix D g l W) * (rUnit D V W)⁻¹.val

/-- The matrix `R₂₁⁻¹ X_W R₂₁`. -/
def pulled (l : SurfaceLoop g) : Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] moduliAlgebra D g :=
  (rOpUnit D V W)⁻¹.val * rightFactor V.obj.V (loopMatrix D g l W) * (rOpUnit D V W).val

/-- The matrix `R X_W R₂₁`. -/
def crossed (l : SurfaceLoop g) : Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] moduliAlgebra D g :=
  (rUnit D V W).val * rightFactor V.obj.V (loopMatrix D g l W) * (rOpUnit D V W).val

/-- The matrix of a loop on the first factor, as a unit. -/
def loopUnit (l : SurfaceLoop g) :
    (Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] moduliAlgebra D g)ˣ :=
  Units.map (leftFactor W.obj.V).toMonoidHom
    ⟨loopMatrix D g l V, loopMatrix D g l.inv V, loopMatrix_mul_loopMatrix_inv (D := D) l V,
      loopMatrix_inv_mul_loopMatrix (D := D) l V⟩

/-- An equation of intertwiners along a composite with an isomorphism is one between
conjugates. -/
theorem tmul_mul_eq_conj_mul {M N B : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] [Ring B] [Algebra ℂ B] (e : M ≃ₗ[ℂ] N) (R : Module.End ℂ M)
    (X : Module.End ℂ M ⊗[ℂ] B) (X' : Module.End ℂ N ⊗[ℂ] B)
    (h : EndIntertwines (e.toLinearMap ∘ₗ R) X X') :
    R ⊗ₜ[ℂ] 1 * X =
      Algebra.TensorProduct.map (e.symm.conjAlgEquiv ℂ).toAlgHom (AlgHom.id ℂ B) X' *
        R ⊗ₜ[ℂ] 1 := by
  let post : (M →ₗ[ℂ] N) →ₗ[ℂ] Module.End ℂ M := LinearMap.llcomp ℂ M N M e.symm.toLinearMap
  have h1 : ∀ t, post.rTensor B (afterMap B (e.toLinearMap ∘ₗ R) t) = R ⊗ₜ[ℂ] 1 * t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f a =>
      simp only [afterMap_tmul, LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul]
      congr 1
      exact LinearMap.ext fun x => by simp [post]
    | add u v hu hv => simp [hu, hv, mul_add]
  have h2 : ∀ t, post.rTensor B (beforeMap B (e.toLinearMap ∘ₗ R) t) =
      Algebra.TensorProduct.map (e.symm.conjAlgEquiv ℂ).toAlgHom (AlgHom.id ℂ B) t *
        R ⊗ₜ[ℂ] 1 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f a =>
      simp only [beforeMap_tmul, LinearMap.rTensor_tmul, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      congr 1
    | add u v hu hv => simp [hu, hv, add_mul]
  rw [← h1, h, h2]

/-- **The reflection equation** of a loop `a i` or `b i`: it moves `R X R⁻¹` to `R₂₁⁻¹ X R₂₁`. -/
theorem loopMatrix_reflection_left (l : SurfaceLoop g) (hl : l ∈ positiveLoops g) :
    SemiconjBy (leftFactor W.obj.V (loopMatrix D g l V)) (pushed D V W l) (pulled D V W l) := by
  obtain ⟨c, hc⟩ := exists_braiding D V W
  have hn := intertwines_loopMatrix (D := D) l c
  rw [hc] at hn
  have hf : ∀ A B : FreeLusztigRep G ℂ q,
      (show Module.End ℂ (A.obj.V ⊗[ℂ] B.obj.V) ⊗[ℂ] moduliAlgebra D g from
        loopMatrix D g l (A ⊗ B)) =
      (rUnit D A B)⁻¹.val * leftFactor B.obj.V (loopMatrix D g l A) * (rUnit D A B).val *
        rightFactor A.obj.V (loopMatrix D g l B) := by
    intro A B
    have : Module.Finite ℂ A.obj.V := A.property.1
    have : Module.Finite ℂ B.obj.V := B.property.1
    have h := map_mk_eq (D := D) fun ξ => Relator.fusion l hl A B ξ
    simp only [map_mul, map_leftFactor, map_rightFactor, ModuliGenerators.const,
      Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply,
      Ring.inverse_unit (⟨rMatrix D A B, rMatrixInv D A B, rMatrix_mul_rMatrixInv D A B,
        rMatrixInv_mul_rMatrix D A B⟩ : (Module.End ℂ (A.obj.V ⊗[ℂ] B.obj.V))ˣ)] at h
    exact h
  have h := tmul_mul_eq_conj_mul (TensorProduct.comm ℂ V.obj.V W.obj.V) (rMatrix D V W)
    (show Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] moduliAlgebra D g from
      loopMatrix D g l (V ⊗ W))
    (show Module.End ℂ (W.obj.V ⊗[ℂ] V.obj.V) ⊗[ℂ] moduliAlgebra D g from
      loopMatrix D g l (W ⊗ V)) hn
  rw [hf V W, hf W V, TensorProduct.comm_symm] at h
  change (rUnit D V W).val * _ = exchangeFactors D V W _ * (rUnit D V W).val at h
  simp only [map_mul, exchangeFactors_leftFactor, exchangeFactors_rightFactor] at h
  rw [(exchangeFactors_rUnit D V W).1, (exchangeFactors_rUnit D V W).2.2.1] at h
  simp only [← mul_assoc, Units.mul_inv, one_mul] at h
  have h' := congrArg (fun t => t * (rUnit D V W)⁻¹.val) h
  simp only [Units.mul_inv_cancel_right] at h'
  simpa [SemiconjBy, pushed, pulled, mul_assoc] using h'

/-- A loop `a i` or `b i` commutes with `R X R₂₁` of itself. -/
theorem commute_loopMatrix_left (l : SurfaceLoop g) (hl : l ∈ positiveLoops g) :
    Commute (leftFactor W.obj.V (loopMatrix D g l V)) (crossed D V W l) := by
  have h := congrArg (exchangeFactors D V W) (loopMatrix_reflection_left D W V l hl).eq
  simp only [pushed, pulled, map_mul, exchangeFactors_leftFactor, exchangeFactors_rightFactor,
    (exchangeFactors_rUnit D V W).1, (exchangeFactors_rUnit D V W).2.1,
    (exchangeFactors_rUnit D V W).2.2.1, (exchangeFactors_rUnit D V W).2.2.2] at h
  have h2 := congrArg (fun t => (rUnit D V W).val * t * (rOpUnit D V W).val) h
  simp only [← mul_assoc, Units.mul_inv, one_mul] at h2
  simp only [Units.inv_mul_cancel_right] at h2
  simpa [Commute, SemiconjBy, crossed, mul_assoc] using h2.symm

/-- The exchange of a handle moves `R A R₂₁` to `R₂₁⁻¹ A R₂₁` across `B`, and `R B R⁻¹` to
`R B R₂₁` across `A`. -/
theorem handle_semiconjBy (i : Fin g) :
    SemiconjBy (leftFactor W.obj.V (loopMatrix D g (.b i) V)) (crossed D V W (.a i))
        (pulled D V W (.a i)) ∧
      SemiconjBy (leftFactor W.obj.V (loopMatrix D g (.a i) V)) (pushed D V W (.b i))
        (crossed D V W (.b i)) := by
  have hh : ∀ A B : FreeLusztigRep G ℂ q,
      leftFactor B.obj.V (loopMatrix D g (.a i) A) * (rUnit D A B).val *
          rightFactor A.obj.V (loopMatrix D g (.b i) B) =
        (rUnit D A B).val * rightFactor A.obj.V (loopMatrix D g (.b i) B) *
          (rOpUnit D A B).val * leftFactor B.obj.V (loopMatrix D g (.a i) A) *
            (rUnit D A B).val := by
    intro A B
    have : Module.Finite ℂ A.obj.V := A.property.1
    have : Module.Finite ℂ B.obj.V := B.property.1
    have h := map_mk_eq (D := D) fun ξ => Relator.handle i A B ξ
    simp only [map_mul, map_leftFactor, map_rightFactor, ModuliGenerators.const,
      Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply] at h
    exact h
  constructor
  · have h := congrArg (fun t => (rOpUnit D V W)⁻¹.val * exchangeFactors D V W t) (hh W V)
    simp only [map_mul, exchangeFactors_leftFactor, exchangeFactors_rightFactor,
      (exchangeFactors_rUnit D V W).1, (exchangeFactors_rUnit D V W).2.1, ← mul_assoc,
      Units.inv_mul, one_mul] at h
    simpa [SemiconjBy, crossed, pulled, mul_assoc] using h.symm
  · have h := congrArg (fun t => t * (rUnit D V W)⁻¹.val) (hh V W)
    simp only [Units.mul_inv_cancel_right] at h
    simpa [SemiconjBy, crossed, pushed, mul_assoc] using h

/-- The loops of a later handle commute with `R X R⁻¹`, and those of an earlier one with
`R₂₁⁻¹ X R₂₁`. -/
theorem handles_commute {l m : SurfaceLoop g} (hl : l ∈ positiveLoops g)
    (hm : m ∈ positiveLoops g) (h : l.handle < m.handle) :
    Commute (leftFactor W.obj.V (loopMatrix D g m V)) (pushed D V W l) ∧
      Commute (leftFactor W.obj.V (loopMatrix D g l V)) (pulled D V W m) := by
  have hh : ∀ A B : FreeLusztigRep G ℂ q,
      (rUnit D A B)⁻¹.val * leftFactor B.obj.V (loopMatrix D g m A) * (rUnit D A B).val *
          rightFactor A.obj.V (loopMatrix D g l B) =
        rightFactor A.obj.V (loopMatrix D g l B) * (rUnit D A B)⁻¹.val *
          leftFactor B.obj.V (loopMatrix D g m A) * (rUnit D A B).val := by
    intro A B
    have : Module.Finite ℂ A.obj.V := A.property.1
    have : Module.Finite ℂ B.obj.V := B.property.1
    have h := map_mk_eq (D := D) fun ξ => Relator.handles l m hl hm h A B ξ
    simp only [map_mul, map_leftFactor, map_rightFactor, ModuliGenerators.const,
      Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply,
      Ring.inverse_unit (⟨rMatrix D A B, rMatrixInv D A B, rMatrix_mul_rMatrixInv D A B,
        rMatrixInv_mul_rMatrix D A B⟩ : (Module.End ℂ (A.obj.V ⊗[ℂ] B.obj.V))ˣ)] at h
    exact h
  constructor
  · have h := congrArg (fun t => (rUnit D V W).val * t * (rUnit D V W)⁻¹.val) (hh V W)
    simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right] at h
    simpa [Commute, SemiconjBy, pushed, mul_assoc] using h
  · have h := congrArg (exchangeFactors D V W) (hh W V)
    simp only [map_mul, exchangeFactors_leftFactor, exchangeFactors_rightFactor,
      (exchangeFactors_rUnit D V W).1, (exchangeFactors_rUnit D V W).2.2.1] at h
    simpa [Commute, SemiconjBy, pulled, mul_assoc] using h.symm

/-- The factor of a handle on the first factor, in units. -/
theorem leftFactor_handleMatrix (i : Fin g) :
    leftFactor W.obj.V (handleMatrix D g i V) =
      scalarMatrix D ((twistSqInv D V).rTensor W.obj.V) *
        ((loopUnit D V W (.b i)).val * ((loopUnit D V W (.a i))⁻¹.val *
          ((loopUnit D V W (.b i))⁻¹.val * (loopUnit D V W (.a i)).val))) := by
  simp only [handleMatrix, map_mul, mul_assoc]
  congr 1

/-- `θ⁻²` on the first factor commutes with `R X R⁻¹` and with `R₂₁⁻¹ X R₂₁`. -/
theorem twistSqInv_commute (l : SurfaceLoop g) :
    Commute (scalarMatrix D ((twistSqInv D V).rTensor W.obj.V)) (pushed D V W l) ∧
      Commute (scalarMatrix D ((twistSqInv D V).rTensor W.obj.V)) (pulled D V W l) := by
  obtain ⟨f, hf⟩ := exists_endo_twistSqInv D V
  set t := scalarMatrix (g := g) D ((twistSqInv D V).rTensor W.obj.V)
  have hR : Commute t (rUnit D V W).val := by
    have h := rMatrix_natural (D := D) f (𝟙 W)
    rw [hf] at h
    simp only [t, Commute, SemiconjBy, rUnit, scalarMatrix, Algebra.TensorProduct.tmul_mul_tmul]
    exact congrArg (· ⊗ₜ[ℂ] (1 * 1 : moduliAlgebra D g)) h
  have hO : Commute t (rOpUnit D V W).val := by
    simp only [t, Commute, SemiconjBy, rOpUnit, scalarMatrix, Algebra.TensorProduct.tmul_mul_tmul]
    exact congrArg (· ⊗ₜ[ℂ] (1 * 1 : moduliAlgebra D g))
      (rMatrixOp_comm_rTensor_twistSqInv D V W).eq
  have hX : Commute t (rightFactor V.obj.V (loopMatrix D g l W)) := by
    generalize loopMatrix D g l W = X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul e a =>
      simp only [t, Commute, SemiconjBy, scalarMatrix, rightFactor,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, mul_one]
      congr 1
      exact TensorProduct.ext' fun v w => rfl
    | add u v hu hv => simpa using hu.add_right hv
  exact ⟨(hR.mul_right hX).mul_right hR.units_inv_right,
    (hO.units_inv_right.mul_right hX).mul_right hO⟩

/-- **The moment map equation** for a loop `a j` or `b j`. -/
theorem momentMatrix_semiconjBy {l : SurfaceLoop g} (hl : l ∈ positiveLoops g) :
    SemiconjBy (leftFactor W.obj.V (momentMatrix D g V)) (pushed D V W l) (pulled D V W l) := by
  have hprod : leftFactor W.obj.V (momentMatrix D g V) =
      (List.ofFn fun i => leftFactor W.obj.V (handleMatrix D g i V)).prod := by
    let F : Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g →ₐ[ℂ]
        Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] moduliAlgebra D g := leftFactor W.obj.V
    have h := F.toRingHom.map_list_prod (List.ofFn fun i => handleMatrix D g i V)
    rw [List.map_ofFn] at h
    exact h
  rw [hprod]
  refine prod_ofFn_semiconjBy (A := Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] moduliAlgebra D g)
    (fun i => leftFactor W.obj.V (handleMatrix D g i V)) l.handle
    ?_ (fun i hi => ?_) fun i hi => ?_ <;>
    simp only [leftFactor_handleMatrix]
  · obtain ⟨j, rfl | rfl⟩ := hl
    · refine SemiconjBy.mul_left (twistSqInv_commute D V W _).2 ?_
      have h1 := loopMatrix_reflection_left D V W (.a j) ⟨j, Or.inl rfl⟩
      have h2 : SemiconjBy (loopUnit D V W (.b j))⁻¹.val (pulled D V W (.a j))
          (crossed D V W (.a j)) :=
        SemiconjBy.units_inv_symm_left (a := loopUnit D V W (.b j)) (handle_semiconjBy D V W j).1
      have h3 : Commute (loopUnit D V W (.a j))⁻¹.val (crossed D V W (.a j)) :=
        Commute.units_inv_left (u := loopUnit D V W (.a j))
          (commute_loopMatrix_left D V W (.a j) ⟨j, Or.inl rfl⟩)
      exact SemiconjBy.mul_left (handle_semiconjBy D V W j).1
        (SemiconjBy.mul_left h3 (SemiconjBy.mul_left h2 h1))
    · refine SemiconjBy.mul_left (twistSqInv_commute D V W _).2 ?_
      have h2 : Commute (loopUnit D V W (.b j))⁻¹.val (crossed D V W (.b j)) :=
        Commute.units_inv_left (u := loopUnit D V W (.b j))
          (commute_loopMatrix_left D V W (.b j) ⟨j, Or.inr rfl⟩)
      have h3 : SemiconjBy (loopUnit D V W (.a j))⁻¹.val (crossed D V W (.b j))
          (pushed D V W (.b j)) :=
        SemiconjBy.units_inv_symm_left (a := loopUnit D V W (.a j)) (handle_semiconjBy D V W j).2
      exact SemiconjBy.mul_left (loopMatrix_reflection_left D V W (.b j) ⟨j, Or.inr rfl⟩)
        (SemiconjBy.mul_left h3 (SemiconjBy.mul_left h2 (handle_semiconjBy D V W j).2))
  all_goals
    have hm : ∀ m ∈ positiveLoops g, m.handle = i → Commute (loopUnit D V W m).val _ :=
      fun m hm hi' => by first
        | exact (handles_commute D V W hl hm (hi' ▸ hi)).1
        | exact (handles_commute D V W hm hl (hi' ▸ hi)).2
    have ha := hm (.a i) ⟨i, Or.inl rfl⟩ rfl
    have hb := hm (.b i) ⟨i, Or.inr rfl⟩ rfl
    refine Commute.mul_left ?_ (hb.mul_left (ha.units_inv_left.mul_left
      (hb.units_inv_left.mul_left ha)))
  · exact (twistSqInv_commute D V W l).1
  · exact (twistSqInv_commute D V W l).2

/-- **The moment map equation** in every genus and for every loop:
`M_V (R X_W R⁻¹) = (R₂₁⁻¹ X_W R₂₁) M_V`. -/
theorem momentMatrix_mul_loopMatrix (l : SurfaceLoop g) :
    SemiconjBy (leftFactor W.obj.V (momentMatrix D g V)) (pushed D V W l) (pulled D V W l) := by
  rcases mem_positiveLoops_or l with hl | hl
  · exact momentMatrix_semiconjBy D V W hl
  · have h := momentMatrix_semiconjBy D V W hl
    let u : (Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] moduliAlgebra D g)ˣ :=
      Units.map (rightFactor V.obj.V).toMonoidHom
        ⟨loopMatrix D g l.inv W, loopMatrix D g l W, loopMatrix_inv_mul_loopMatrix (D := D) l W,
          loopMatrix_mul_loopMatrix_inv (D := D) l W⟩
    exact SemiconjBy.units_inv_right
      (x := rUnit D V W * u * (rUnit D V W)⁻¹) (y := (rOpUnit D V W)⁻¹ * u * rOpUnit D V W) h
      |> fun h => by simpa [pushed, pulled, u, mul_assoc, mul_inv_rev] using h

end ChainFactorization

end
