/-
Points of the moduli algebra for a trivial R-matrix.
-/
import Canon.Lemmas.ChainFactorization.CharacterVariety.Braiding
import Canon.Lemmas.ChainFactorization.CharacterVariety.FunctionMatrix
import Canon.Lemmas.QuantumGroup.LusztigRep.QuasiActionRankOne

/-!
# Points of the moduli algebra for a trivial R-matrix

When all R-matrices are `1`, a family of invertible matrices `d l V` with entries in a commutative
algebra `B`, natural and multiplicative in `V`, gives an algebra map to `B` of the moduli algebra:
the classical limit, in which such a family is a tuple of points of the group.  The translates of
the relations vanish as the matrices `U⁻¹ d U`, with `U` the matrix of `V` in the functions on the
quantum group, satisfy the relations too.

* `ChainFactorization.exists_classicalPoint`: the point.
* `ChainFactorization.rMatrix_slTwo_one`: for `SL₂` at `q = 1` the R-matrix is `1`.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup Coalgebra WithConv
open scoped RingTheory.LinearMap

noncomputable section

-- the tensor products with functions on the quantum group are semirings two classes deep
set_option maxSynthPendingDepth 3

namespace ChainFactorization

namespace ClassicalPoint

section Factors

variable {H : Type*} [Ring H] [HopfAlgebra ℂ H] {B : Type*} [CommRing B] [Algebra ℂ B]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem evalAt_leftFactor (h : H) (X : Module.End ℂ V ⊗[ℂ] WithConv (H →ₗ[ℂ] B)) :
    evalAt h (leftFactor W X) = leftFactor W (evalAt h X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul e u => simp [leftFactor, evalAt_tmul]
  | add s t hs ht => simp [hs, ht]

theorem evalAt_rightFactor (h : H) (X : Module.End ℂ W ⊗[ℂ] WithConv (H →ₗ[ℂ] B)) :
    evalAt h (rightFactor V X) = rightFactor V (evalAt h X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul e u => simp [rightFactor, evalAt_tmul]
  | add s t hs ht => simp [hs, ht]

theorem constMatrix_leftFactor (X : Module.End ℂ V ⊗[ℂ] B) :
    (constMatrix (leftFactor W X) :
      Module.End ℂ (V ⊗[ℂ] W) ⊗[ℂ] WithConv (H →ₗ[ℂ] B)) = leftFactor W (constMatrix X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul e u => simp [leftFactor, constMatrix]
  | add s t hs ht => simp [hs, ht]

theorem constMatrix_rightFactor (X : Module.End ℂ W ⊗[ℂ] B) :
    (constMatrix (rightFactor V X) :
      Module.End ℂ (V ⊗[ℂ] W) ⊗[ℂ] WithConv (H →ₗ[ℂ] B)) = rightFactor V (constMatrix X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul e u => simp [rightFactor, constMatrix]
  | add s t hs ht => simp [hs, ht]

/-- With commutative entries matrices on different factors commute. -/
theorem commute_leftFactor_rightFactor (X : Module.End ℂ V ⊗[ℂ] B) (Y : Module.End ℂ W ⊗[ℂ] B) :
    Commute (leftFactor W X) (rightFactor V Y) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simpa using hs.add_left ht
  | tmul e b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simpa using hs.add_right ht
    | tmul f c =>
      simp only [Commute, SemiconjBy, leftFactor, rightFactor, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_comm b c]
      congr 1
      exact TensorProduct.ext' fun v w => rfl

end Factors

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} (D : RibbonDatum G ℂ q)

section Trivial

variable {B : Type*} [CommRing B] [Algebra ℂ B]
  (hR : ∀ V W : FreeLusztigRep G ℂ q, rMatrix D V W = 1)
include hR

omit hR in
theorem repMatrix_tensor (V W : FreeLusztigRep G ℂ q) :
    (repUnit B (tensorRho V W)).1 =
      leftFactor W.obj.V (repUnit B V.obj.ρ).1 * rightFactor V.obj.V (repUnit B W.obj.ρ).1 := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have : Module.Finite ℂ W.obj.V := W.property.1
  refine ext_evalAt fun h => (evalAt_repMatrix _ h).trans ?_
  rw [evalAt_mul]
  simp only [evalAt_leftFactor, evalAt_rightFactor, repUnit, evalAt_repMatrix]
  rw [show (tensorRho V W).toLinearMap h = ∑ i ∈ (ℛ ℂ h).index, TensorProduct.map
      (V.obj.ρ ((ℛ ℂ h).left i)) (W.obj.ρ ((ℛ ℂ h).right i)) from
    tensorObj_rho_apply V.obj W.obj h, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [leftFactor, rightFactor, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  congr 1
  exact TensorProduct.ext' fun v w => rfl

theorem commute_repMatrix (V W : FreeLusztigRep G ℂ q) :
    Commute (leftFactor W.obj.V (repUnit B V.obj.ρ).1)
      (rightFactor V.obj.V (repUnit B W.obj.ρ).1) := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have : Module.Finite ℂ W.obj.V := W.property.1
  obtain ⟨c, hc⟩ := exists_braiding D V W
  rw [hR] at hc
  refine ext_evalAt fun h => ?_
  rw [evalAt_mul, evalAt_mul]
  simp only [evalAt_leftFactor, evalAt_rightFactor]
  simp only [repUnit, evalAt_repMatrix, leftFactor,
    rightFactor, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← TensorProduct.sum_tmul]
  congr 1
  refine TensorProduct.ext' fun v w => (TensorProduct.comm ℂ V.obj.V W.obj.V).injective ?_
  have hh : TensorProduct.comm ℂ V.obj.V W.obj.V (tensorRho V W h (v ⊗ₜ[ℂ] w)) =
      tensorRho W V h (w ⊗ₜ[ℂ] v) := by
    have hh := LinearMap.congr_fun (c.hom.2.1 h) (v ⊗ₜ[ℂ] w)
    rw [hc] at hh
    exact hh
  rw [show tensorRho V W h = _ from tensorObj_rho_apply V.obj W.obj h,
    show tensorRho W V h = _ from tensorObj_rho_apply W.obj V.obj h] at hh
  simp only [LinearMap.sum_apply, map_sum, Module.End.mul_apply] at hh ⊢
  exact hh

set_option maxHeartbeats 1600000 in
-- the units of four matrices on a tensor product
/-- The moved matrices on the two factors commute, and on a tensor product the moved matrix is
their product. -/
theorem moved_commute (V W : FreeLusztigRep G ℂ q) (d : Module.End ℂ V.obj.V ⊗[ℂ] B)
    (d' : Module.End ℂ W.obj.V ⊗[ℂ] B) :
    Commute (leftFactor W.obj.V (moved V.obj.ρ d)) (rightFactor V.obj.V (moved W.obj.ρ d')) ∧
      moved (tensorRho V W) (leftFactor W.obj.V d * rightFactor V.obj.V d') =
        leftFactor W.obj.V (moved V.obj.ρ d) * rightFactor V.obj.V (moved W.obj.ρ d') := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have : Module.Finite ℂ W.obj.V := W.property.1
  set L := Units.map (leftFactor W.obj.V : _ →ₐ[ℂ] _).toMonoidHom (repUnit B V.obj.ρ) with hL
  set R := Units.map (rightFactor V.obj.V : _ →ₐ[ℂ] _).toMonoidHom (repUnit B W.obj.ρ) with hR'
  set a := leftFactor W.obj.V (constMatrix (H := RestrictedUq G.latticeDatum ℂ q) d) with ha
  set b := rightFactor V.obj.V (constMatrix (H := RestrictedUq G.latticeDatum ℂ q) d') with hb
  have h1 : Commute L.1 R.1 := commute_repMatrix D hR V W
  have h2 : Commute a R.1 := ext_evalAt fun h => by
    rw [ha, ← constMatrix_leftFactor, (evalAt_constMatrix_mul _ _ _).1,
      (evalAt_constMatrix_mul _ _ _).2]
    exact (show evalAt h R.1 = rightFactor V.obj.V (evalAt h (repUnit B W.obj.ρ).1) from
      evalAt_rightFactor h _) ▸ commute_leftFactor_rightFactor d _
  have h3 : Commute L.1 b := ext_evalAt fun h => by
    rw [hb, ← constMatrix_rightFactor, (evalAt_constMatrix_mul _ _ _).1,
      (evalAt_constMatrix_mul _ _ _).2]
    exact (show evalAt h L.1 = leftFactor W.obj.V (evalAt h (repUnit B V.obj.ρ).1) from
      evalAt_leftFactor h _) ▸ commute_leftFactor_rightFactor _ d'
  have h4 : Commute a b := by
    rw [ha, hb, ← constMatrix_leftFactor, ← constMatrix_rightFactor]
    exact (commute_leftFactor_rightFactor d d').map constMatrix
  have e1 : leftFactor W.obj.V (moved V.obj.ρ d) = L⁻¹.1 * a * L.1 := by
    simp only [moved, map_mul, ha]; rfl
  have e2 : rightFactor V.obj.V (moved W.obj.ρ d') = R⁻¹.1 * b * R.1 := by
    simp only [moved, map_mul, hb]; rfl
  rw [e1, e2]
  refine ⟨Commute.mul_left (Commute.mul_left ?_ ?_) ?_, ?_⟩
  · exact (h1.units_inv_left.units_inv_right.mul_right h3.units_inv_left).mul_right
      h1.units_inv_left
  · exact (h2.units_inv_right.mul_right h4).mul_right h2
  · exact (h1.units_inv_right.mul_right h3).mul_right h1
  · have hU : (repUnit B (tensorRho V W) :
        (Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ]
          WithConv (RestrictedUq G.latticeDatum ℂ q →ₗ[ℂ] B))ˣ) = L * R :=
      Units.ext (repMatrix_tensor (B := B) V W)
    show (repUnit B (tensorRho V W))⁻¹.1 * constMatrix _ *
      (repUnit B (tensorRho V W)).1 = _
    rw [hU]
    rw [map_mul, constMatrix_leftFactor, constMatrix_rightFactor, ← ha, ← hb, mul_inv_rev,
      Units.val_mul, Units.val_mul]
    calc R⁻¹.1 * L⁻¹.1 * (a * b) * (L.1 * R.1) = R⁻¹.1 * L⁻¹.1 * a * (b * L.1) * R.1 := by
          simp only [mul_assoc]
      _ = R⁻¹.1 * (L⁻¹.1 * a * L.1) * b * R.1 := by rw [← h3.eq]; simp only [mul_assoc]
      _ = L⁻¹.1 * a * L.1 * R⁻¹.1 * b * R.1 := by
          rw [((h1.units_inv_left.units_inv_right.mul_left h2.units_inv_right).mul_left
            h1.units_inv_right).symm.eq]
      _ = L⁻¹.1 * a * L.1 * (R⁻¹.1 * b * R.1) := by simp only [mul_assoc]

end Trivial

end ClassicalPoint

open ClassicalPoint ModuliGenerators

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} (D : RibbonDatum G ℂ q) {g : ℕ}
  {B : Type*} [CommRing B] [Algebra ℂ B]

set_option maxHeartbeats 1600000 in
-- the relations are checked at once
/-- **Points for a trivial R-matrix.** -/
theorem exists_classicalPoint (hR : ∀ V W : FreeLusztigRep G ℂ q, rMatrix D V W = 1)
    (d : SurfaceLoop g → ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B)
    (hone : ∀ l (V : FreeLusztigRep G ℂ q), (∀ h v, V.obj.ρ h v = counit (R := ℂ) h • v) →
      V.obj.weight 0 = ⊤ → d l V = 1)
    (hnat : ∀ l {V W : FreeLusztigRep G ℂ q} (f : V ⟶ W),
      (LinearMap.llcomp ℂ V.obj.V V.obj.V W.obj.V f.hom.1).rTensor B (d l V) =
        (LinearMap.lcomp ℂ W.obj.V f.hom.1).rTensor B (d l W))
    (htensor : ∀ l V W, (show Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] B from
        d l (ModuliGenerators.tensorObj V W)) =
      leftFactor W.obj.V (d l V) * rightFactor V.obj.V (d l W))
    (hinv : ∀ l V, d l V * d l.inv V = 1) :
    ∃ φ : moduliAlgebra D g →ₐ[ℂ] B, ∀ l V,
      Algebra.TensorProduct.map (AlgHom.id ℂ _) φ (loopMatrix D g l V) = d l V := by
  let H := RestrictedUq G.latticeDatum ℂ q
  classical
  let _ : DecidableEq (SurfaceLoop g × FreeLusztigRep G ℂ q) := fun a b =>
    Classical.propDecidable (a = b)
  let Φ : TensorAlgebra ℂ (Space G q g) →ₐ[ℂ] WithConv (H →ₗ[ℂ] B) :=
    TensorAlgebra.lift ℂ (DFinsupp.lsum ℂ fun j : SurfaceLoop g × FreeLusztigRep G ℂ q =>
      (entriesOf (moved j.2.obj.ρ (d j.1 j.2))))
  have hΦ : ∀ l V, Algebra.TensorProduct.map (AlgHom.id ℂ _) Φ (ModuliGenerators.matrix l V) =
      moved V.obj.ρ (d l V) := fun l V => eq_of_entriesOf fun ξ => by
    rw [entriesOf_map, ModuliGenerators.matrix, universalMatrix, entriesOf_ofEntries,
      LinearMap.comp_apply, TensorAlgebra.lift_ι_apply]
    exact DFinsupp.lsum_single (R := ℂ) _ _ _ _
  have hzero : ∀ {M : Type _} [AddCommGroup M] [Module ℂ M] [Module.Free ℂ M]
      [Module.Finite ℂ M] (t : Module.End ℂ M ⊗[ℂ] TensorAlgebra ℂ (Space G q g))
      (ξ : Module.Dual ℂ (Module.End ℂ M)),
      Algebra.TensorProduct.map (AlgHom.id ℂ _) Φ t = 0 → Φ (entriesOf t ξ) = 0 := by
    intro M _ _ _ _ t ξ ht
    rw [← entriesOf_map, ht, map_zero, LinearMap.zero_apply]
  have hROp : ∀ V W : FreeLusztigRep G ℂ q, rMatrixOp D V W = 1 := fun V W => by
    rw [rMatrixOp, hR]
    exact TensorProduct.ext' fun v w => by simp
  have hrel : ∀ r, Relator D g r → Φ r = 0 := fun r hr => by
    cases hr with
    | unit l hl V hV hV₀ ξ =>
      have := V.property.1; have := V.property.2
      refine hzero _ ξ ?_
      rw [map_sub, map_one, hΦ, hone l V hV hV₀, moved, map_one, mul_one, Units.inv_mul, sub_self]
    | @naturality l hl V W f ξ =>
      have := V.property.1; have := V.property.2; have := W.property.1; have := W.property.2
      rw [map_sub, LinearMap.sub_apply, map_sub, sub_eq_zero]
      refine WithConv.ext (LinearMap.ext fun h => ?_)
      have key : ∀ (F : Module.End ℂ V.obj.V →ₗ[ℂ] (V.obj.V →ₗ[ℂ] W.obj.V))
          (X : Module.End ℂ V.obj.V ⊗[ℂ] TensorAlgebra ℂ (Space G q g)),
          (Φ (entriesOf (F.rTensor _ X) ξ)).ofConv h =
            entriesOf (F.rTensor B
              (evalAt h (Algebra.TensorProduct.map (AlgHom.id ℂ _) Φ X))) ξ := fun F X => by
        induction X using TensorProduct.induction_on with
        | zero => simp
        | tmul e a => simp [evalAt_tmul, entriesOf_tmul]
        | add s t hs ht => simp [hs, ht]
      have key' : ∀ (F : Module.End ℂ W.obj.V →ₗ[ℂ] (V.obj.V →ₗ[ℂ] W.obj.V))
          (X : Module.End ℂ W.obj.V ⊗[ℂ] TensorAlgebra ℂ (Space G q g)),
          (Φ (entriesOf (F.rTensor _ X) ξ)).ofConv h =
            entriesOf (F.rTensor B
              (evalAt h (Algebra.TensorProduct.map (AlgHom.id ℂ _) Φ X))) ξ := fun F X => by
        induction X using TensorProduct.induction_on with
        | zero => simp
        | tmul e a => simp [evalAt_tmul, entriesOf_tmul]
        | add s t hs ht => simp [hs, ht]
      rw [key, key', hΦ, hΦ, evalAt_moved, evalAt_moved]
      let K : (V.obj.V →ₗ[ℂ] W.obj.V) →ₗ[ℂ] V.obj.V →ₗ[ℂ] W.obj.V := ∑ i ∈ (ℛ ℂ h).index,
        (LinearMap.llcomp ℂ V.obj.V W.obj.V W.obj.V
          (W.obj.ρ (HopfAlgebra.antipode ℂ ((ℛ ℂ h).left i)))) ∘ₗ
          LinearMap.lcomp ℂ W.obj.V (V.obj.ρ ((ℛ ℂ h).right i))
      have hc : (LinearMap.llcomp ℂ V.obj.V V.obj.V W.obj.V f.hom.1) ∘ₗ conjMap V.obj.ρ h =
          K ∘ₗ LinearMap.llcomp ℂ V.obj.V V.obj.V W.obj.V f.hom.1 := by
        refine LinearMap.ext fun m => LinearMap.ext fun v => ?_
        rw [LinearMap.comp_apply, conjMap_apply _ _ _ _ (ℛ ℂ h).eq]
        simp only [K, LinearMap.llcomp_apply, map_sum, LinearMap.sum_apply, Module.End.mul_apply,
          LinearMap.comp_apply, LinearMap.lcomp_apply]
        exact Finset.sum_congr rfl fun i _ =>
          LinearMap.congr_fun (f.hom.2.1 _) (m (V.obj.ρ _ v))
      have hc' : (LinearMap.lcomp ℂ W.obj.V f.hom.1) ∘ₗ conjMap W.obj.ρ h =
          K ∘ₗ LinearMap.lcomp ℂ W.obj.V f.hom.1 := by
        refine LinearMap.ext fun m => LinearMap.ext fun v => ?_
        rw [LinearMap.comp_apply, conjMap_apply _ _ _ _ (ℛ ℂ h).eq]
        simp only [K, LinearMap.llcomp_apply, map_sum, LinearMap.sum_apply, Module.End.mul_apply,
          LinearMap.comp_apply, LinearMap.lcomp_apply]
        exact Finset.sum_congr rfl fun i _ => congrArg (fun x => W.obj.ρ _ (m x))
          (LinearMap.congr_fun (f.hom.2.1 _) v).symm
      rw [← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply, hc, hc',
        LinearMap.rTensor_comp_apply, LinearMap.rTensor_comp_apply, hnat l f]
    | fusion l hl V W ξ =>
      have := V.property.1; have := V.property.2; have := W.property.1; have := W.property.2
      refine hzero _ ξ ?_
      rw [hR V W, Ring.inverse_one, map_sub]
      simp only [ModuliGenerators.const, ← Algebra.TensorProduct.one_def, one_mul, mul_one, map_mul]
      rw [sub_eq_zero]
      refine (hΦ l (ModuliGenerators.tensorObj V W)).trans
        ((congrArg (moved (ModuliGenerators.tensorObj V W).obj.ρ) (htensor l V W)).trans ?_)
      refine ((moved_commute D hR V W _ _).2).trans ?_
      rw [← hΦ, ← hΦ]
      simp only [leftFactor, rightFactor, ← AlgHom.comp_apply,
        ← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id]
    | mulInv l V ξ =>
      have := V.property.1; have := V.property.2
      refine hzero _ ξ ?_
      rw [map_sub, map_one, map_mul, hΦ, hΦ, sub_eq_zero]
      simp only [moved, mul_assoc]
      rw [Units.mul_inv_cancel_left, ← mul_assoc (constMatrix (H := H) (d l V)), ← map_mul, hinv, map_one,
        one_mul, Units.inv_mul]
    | handle i V W ξ =>
      have := V.property.1; have := V.property.2; have := W.property.1; have := W.property.2
      refine hzero _ ξ ?_
      rw [hR V W, hROp V W]
      simp only [ModuliGenerators.const, ← Algebra.TensorProduct.one_def, one_mul, mul_one,
        map_sub, map_mul]
      rw [sub_eq_zero]
      have e := (moved_commute D hR V W (d (.a i) V) (d (.b i) W)).1.eq
      rw [← hΦ, ← hΦ] at e
      simpa only [leftFactor, rightFactor, ← AlgHom.comp_apply,
        ← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id] using e
    | handles l m hl hm h V W ξ =>
      have := V.property.1; have := V.property.2; have := W.property.1; have := W.property.2
      refine hzero _ ξ ?_
      rw [hR V W, Ring.inverse_one]
      simp only [ModuliGenerators.const, ← Algebra.TensorProduct.one_def, one_mul, mul_one,
        map_sub, map_mul]
      rw [sub_eq_zero]
      have e := (moved_commute D hR V W (d m V) (d l W)).1.eq
      rw [← hΦ, ← hΦ] at e
      simpa only [leftFactor, rightFactor, ← AlgHom.comp_apply,
        ← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id] using e
  let evalOne : WithConv (H →ₗ[ℂ] B) →ₐ[ℂ] B :=
    { toFun := fun u => u.ofConv 1
      map_one' := by simp
      map_mul' := fun u v => by
        rw [LinearMap.convMul_apply, Bialgebra.comul_one]
        exact congrArg (LinearMap.mul' ℂ B)
          (TensorProduct.map_tmul u.ofConv v.ofConv (1 : H) (1 : H))
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun c => by simp [Algebra.algebraMap_eq_smul_one] }
  have horbit : ∀ (t : TensorAlgebra ℂ (Space G q g)) (h : H),
      evalOne (Φ (tensorAct (ModuliGenerators.action G q g) h t)) = (Φ t).ofConv h := by
    intro t
    induction t using TensorAlgebra.induction with
    | algebraMap c =>
      intro h
      rw [tensorAct_algebraMap, map_smul, map_smul, AlgHom.commutes, AlgHom.commutes,
        LinearMap.convAlgebraMap_apply, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, smul_comm]
    | add a b ha hb => intro h; simp [ha, hb]
    | mul a b ha hb =>
      intro h
      rw [tensorAct_mul _ _ _ _ (ℛ ℂ h).eq, map_sum, map_sum, map_mul Φ a b,
        (ℛ ℂ h).convMul_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_mul, ha, hb]
    | ι x =>
      intro h
      rw [tensorAct_ι]
      induction x using DFinsupp.induction with
      | h0 => simp
      | ha j ζ f _ _ hf =>
        obtain ⟨l, V⟩ := j
        have := V.property.1; have := V.property.2
        simp only [map_add, hf, WithConv.ofConv_add, LinearMap.add_apply, add_left_inj]
        rw [ModuliGenerators.action, entryAction_single]
        simp only [Φ, TensorAlgebra.lift_ι_apply, DFinsupp.lsum_single]
        change (entriesOf (moved V.obj.ρ (d l V)) (coadjointAction V.obj.ρ h ζ)).ofConv 1 =
          (entriesOf (moved V.obj.ρ (d l V)) ζ).ofConv h
        rw [← entriesOf_evalAt, ← entriesOf_evalAt, evalAt_moved, evalAt_moved, conjMap_one]
        generalize d l V = X
        induction X using TensorProduct.induction_on with
        | zero => simp
        | tmul e b => simp [entriesOf_tmul, coadjointAction_apply]
        | add s t hs ht => simp [hs, ht]
  refine ⟨RingQuot.liftAlgHom ℂ ⟨evalOne.comp Φ, ?_⟩, fun l V => ?_⟩
  · rintro _ _ ⟨rfl, r, hr, h, rfl⟩
    rw [map_zero, AlgHom.comp_apply, horbit, hrel r hr]
    rfl
  · have := V.property.1; have := V.property.2
    refine eq_of_entriesOf fun ξ => ?_
    rw [entriesOf_map, loopMatrix, entriesOf_map]
    refine (RingQuot.liftAlgHom_mkAlgHom_apply ℂ _ _ _).trans ?_
    rw [AlgHom.comp_apply, ← entriesOf_map, hΦ]
    change (entriesOf (moved V.obj.ρ (d l V)) ξ).ofConv 1 = _
    rw [← entriesOf_evalAt, evalAt_moved, conjMap_one]
    simp [Module.End.one_eq_id]

/-- For `SL₂` at `q = 1` the R-matrix is `1`. -/
theorem rMatrix_slTwo_one (V W : FreeLusztigRep ReductiveDatum.sl2 ℂ ((1 : ℂˣ) ^ 2)) :
    rMatrix (LusztigRep.sl2RibbonDatum ℂ (1 : ℂˣ)) V W = 1 := by
  refine tensor_ext_homogeneous fun x v hv y w hw => ?_
  rw [rMatrix, Module.End.mul_apply, diagonalOperator_tmul _ V W hv hw, map_smul,
    quasiOperator_eq_conj, FreeLusztigRep.finsum_flipAction_eq_sum W V isQuasiRMatrix_quasiFamily,
    finsum_eq_single _ 0 fun n hn => by
      rw [show quasiRTermCoeff (((1 : ℂˣ) ^ 2) ^ ReductiveDatum.sl2.cartan.d default) n = 0 by
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        simp [quasiRTermCoeff], zero_smul]]
  simp [LusztigRep.sl2RibbonDatum_bicharacter, quasiRTermCoeff, RestrictedUq.E_zero,
    RestrictedUq.F_zero]

end ChainFactorization

end
