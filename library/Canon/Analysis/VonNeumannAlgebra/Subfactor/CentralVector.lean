import Canon.Analysis.VonNeumannAlgebra.Subfactor.PimsnerPopa
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

universe u

open scoped InnerProductSpace TensorProduct
open Function

noncomputable section


def Submodule.centralVectors (R S B : Type*) [Semiring S] [AddCommMonoid B] [Module S B]
    [DistribSMul R B] [DistribSMul Rᵐᵒᵖ B] [SMulCommClass R S B] [SMulCommClass Rᵐᵒᵖ S B] :
    Submodule S B where
  carrier := {b | ∀ r : R, r • b = MulOpposite.op r • b}
  add_mem' ha hb r := by rw [smul_add, smul_add, ha r, hb r]
  zero_mem' r := by rw [smul_zero, smul_zero]
  smul_mem' s b hb r := by rw [smul_comm r s b, smul_comm (MulOpposite.op r) s b, hb r]



@[simp] lemma Submodule.mem_centralVectors {R S B : Type*} [Semiring S] [AddCommMonoid B]
    [Module S B] [DistribSMul R B] [DistribSMul Rᵐᵒᵖ B] [SMulCommClass R S B]
    [SMulCommClass Rᵐᵒᵖ S B] {b : B} :
    b ∈ Submodule.centralVectors R S B ↔ ∀ r : R, r • b = MulOpposite.op r • b := Iff.rfl

namespace VonNeumannAlgebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}


def inclusion (h : N ≤ M) : N.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra :=
  StarSubalgebra.inclusion fun _ hx => h hx

def balancingSubmodule (h : N ≤ M) (k : ℕ) :
    Submodule ℂ (⨂[ℂ] _ : Fin k, ↥M.toStarSubalgebra) :=
  Submodule.span ℂ {t | ∃ (x : Fin k → M.toStarSubalgebra) (i j : Fin k)
    (n : N.toStarSubalgebra), (j : ℕ) = i + 1 ∧
    t = PiTensorProduct.tprod ℂ (update x i (x i * inclusion h n)) -
      PiTensorProduct.tprod ℂ (update x j (inclusion h n * x j))}

abbrev RelTensorPow (h : N ≤ M) (k : ℕ) :=
  (⨂[ℂ] _ : Fin k, ↥M.toStarSubalgebra) ⧸ balancingSubmodule h k

namespace RelTensorPow

def tmul (h : N ≤ M) {k : ℕ} (x : Fin k → M.toStarSubalgebra) : RelTensorPow h k :=
  Submodule.Quotient.mk (PiTensorProduct.tprod ℂ x)

def mapSlots (h : N ≤ M) {k : ℕ} (f : Fin k → M.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra)
    (hf : ∀ i j : Fin k, (j : ℕ) = i + 1 → ∀ (a : M.toStarSubalgebra) (n : N.toStarSubalgebra),
      f i (a * inclusion h n) = f i a * inclusion h n ∧
        f j (inclusion h n * a) = inclusion h n * f j a) :
    RelTensorPow h k →ₗ[ℂ] RelTensorPow h k :=
  Submodule.mapQ _ _ (PiTensorProduct.map f) <| Submodule.span_le.2 <| by
    rintro t ⟨x, i, j, n, hij, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, PiTensorProduct.map_tprod,
      PiTensorProduct.map_tprod]
    refine Submodule.subset_span ⟨fun s => f s (x s), i, j, n, hij, ?_⟩
    congr 2 <;> funext s
    · by_cases hs : s = i
      · simp only [hs, update_self, (hf i j hij (x i) n).1]
      · simp only [update_of_ne hs]
    · by_cases hs : s = j
      · simp only [hs, update_self, (hf i j hij (x j) n).2]
      · simp only [update_of_ne hs]

def leftMul (h : N ≤ M) {k : ℕ} [NeZero k] (m : M.toStarSubalgebra) :
    RelTensorPow h k →ₗ[ℂ] RelTensorPow h k :=
  mapSlots h (update (fun _ => LinearMap.id) 0 (LinearMap.mulLeft ℂ m)) fun i j hij a n => by
    have hj : j ≠ 0 := fun hj => by
      have h2 : (j : ℕ) = 0 := by rw [hj, Fin.val_zero]
      omega
    refine ⟨?_, by simp only [update_of_ne hj, LinearMap.id_coe, id_eq]⟩
    by_cases hi : i = 0
    · simp only [hi, update_self, LinearMap.mulLeft_apply, mul_assoc]
    · simp only [update_of_ne hi, LinearMap.id_coe, id_eq]

def rightMul (h : N ≤ M) {k : ℕ} [NeZero k] (m : M.toStarSubalgebra) :
    RelTensorPow h k →ₗ[ℂ] RelTensorPow h k :=
  mapSlots h (update (fun _ => LinearMap.id) ⟨k - 1, Nat.sub_one_lt (NeZero.ne k)⟩
    (LinearMap.mulRight ℂ m)) fun i j hij a n => by
    have hi : i ≠ ⟨k - 1, Nat.sub_one_lt (NeZero.ne k)⟩ := fun hi => by
      have h2 : (i : ℕ) = k - 1 := congrArg Fin.val hi
      have := j.isLt
      omega
    refine ⟨by simp only [update_of_ne hi, LinearMap.id_coe, id_eq], ?_⟩
    by_cases hj : j = ⟨k - 1, Nat.sub_one_lt (NeZero.ne k)⟩
    · simp only [hj, update_self, LinearMap.mulRight_apply, mul_assoc]
    · simp only [update_of_ne hj, LinearMap.id_coe, id_eq]

instance (h : N ≤ M) (k : ℕ) [NeZero k] : DistribSMul M.toStarSubalgebra (RelTensorPow h k) where
  smul m t := leftMul h m t
  smul_zero m := (leftMul h m).map_zero
  smul_add m := (leftMul h m).map_add

instance (h : N ≤ M) (k : ℕ) [NeZero k] :
    DistribSMul (M.toStarSubalgebra)ᵐᵒᵖ (RelTensorPow h k) where
  smul m t := rightMul h m.unop t
  smul_zero m := (rightMul h m.unop).map_zero
  smul_add m := (rightMul h m.unop).map_add

instance (h : N ≤ M) (k : ℕ) [NeZero k] : DistribSMul N.toStarSubalgebra (RelTensorPow h k) where
  smul n t := leftMul h (inclusion h n) t
  smul_zero n := (leftMul h (inclusion h n)).map_zero
  smul_add n := (leftMul h (inclusion h n)).map_add

instance (h : N ≤ M) (k : ℕ) [NeZero k] :
    DistribSMul (N.toStarSubalgebra)ᵐᵒᵖ (RelTensorPow h k) where
  smul n t := rightMul h (inclusion h n.unop) t
  smul_zero n := (rightMul h (inclusion h n.unop)).map_zero
  smul_add n := (rightMul h (inclusion h n.unop)).map_add

instance (h : N ≤ M) (k : ℕ) [NeZero k] :
    SMulCommClass M.toStarSubalgebra ℂ (RelTensorPow h k) :=
  ⟨fun m c t => map_smul (leftMul h m) c t⟩

instance (h : N ≤ M) (k : ℕ) [NeZero k] :
    SMulCommClass (M.toStarSubalgebra)ᵐᵒᵖ ℂ (RelTensorPow h k) :=
  ⟨fun m c t => map_smul (rightMul h m.unop) c t⟩

instance (h : N ≤ M) (k : ℕ) [NeZero k] :
    SMulCommClass N.toStarSubalgebra ℂ (RelTensorPow h k) :=
  ⟨fun n c t => map_smul (leftMul h (inclusion h n)) c t⟩

instance (h : N ≤ M) (k : ℕ) [NeZero k] :
    SMulCommClass (N.toStarSubalgebra)ᵐᵒᵖ ℂ (RelTensorPow h k) :=
  ⟨fun n c t => map_smul (rightMul h (inclusion h n.unop)) c t⟩

end RelTensorPow











def centralVectorSpace (h : N ≤ M) (k : ℕ) [NeZero k] : Submodule ℂ (RelTensorPow h k) :=
  Submodule.centralVectors N.toStarSubalgebra ℂ (RelTensorPow h k)

noncomputable def condExp (A : StarSubalgebra ℂ (H →L[ℂ] H)) (Ω : H) (x : H →L[ℂ] H) : A :=
  open Classical in
  if hx : ∃ y : A, (y : H →L[ℂ] H) Ω = (Submodule.span ℂ ((fun z : H →L[ℂ] H => z Ω) ''
      (A : Set (H →L[ℂ] H)))).topologicalClosure.starProjection (x Ω) then hx.choose else 0

namespace RelTensorPow














































theorem hom_ext_tmul (h : N ≤ M) {k : ℕ} {X : Type*} [AddCommGroup X] [Module ℂ X]
    {f g : RelTensorPow h k →ₗ[ℂ] X} (hfg : ∀ x, f (tmul h x) = g (tmul h x)) : f = g :=
  Submodule.linearMap_qext _ (PiTensorProduct.ext (MultilinearMap.ext hfg))

theorem leftMul_apply_tmul (h : N ≤ M) {k : ℕ} [NeZero k] (m : M.toStarSubalgebra)
    (x : Fin k → M.toStarSubalgebra) :
    leftMul h m (tmul h x) = tmul h (update x 0 (m * x 0)) := by
  have e : (fun i => update (fun _ : Fin k => (LinearMap.id : M.toStarSubalgebra →ₗ[ℂ] _)) 0
      (LinearMap.mulLeft ℂ m) i (x i)) = update x 0 (m * x 0) := by
    funext i
    by_cases hi : i = 0
    · subst hi
      simp only [update_self, LinearMap.mulLeft_apply]
    · simp only [update_of_ne hi, LinearMap.id_coe, id_eq]
  rw [← e]
  exact congrArg Submodule.Quotient.mk (PiTensorProduct.map_tprod _ x)

theorem rightMul_apply_tmul (h : N ≤ M) {k : ℕ} [NeZero k] (m : M.toStarSubalgebra)
    (x : Fin k → M.toStarSubalgebra) :
    rightMul h m (tmul h x) = tmul h (update x ⟨k - 1, Nat.sub_one_lt (NeZero.ne k)⟩
      (x ⟨k - 1, Nat.sub_one_lt (NeZero.ne k)⟩ * m)) := by
  have e : (fun i => update (fun _ : Fin k => (LinearMap.id : M.toStarSubalgebra →ₗ[ℂ] _))
      ⟨k - 1, Nat.sub_one_lt (NeZero.ne k)⟩ (LinearMap.mulRight ℂ m) i (x i)) =
      update x ⟨k - 1, Nat.sub_one_lt (NeZero.ne k)⟩
        (x ⟨k - 1, Nat.sub_one_lt (NeZero.ne k)⟩ * m) := by
    funext i
    by_cases hi : i = ⟨k - 1, Nat.sub_one_lt (NeZero.ne k)⟩
    · subst hi
      simp only [update_self, LinearMap.mulRight_apply]
    · simp only [update_of_ne hi, LinearMap.id_coe, id_eq]
  rw [← e]
  exact congrArg Submodule.Quotient.mk (PiTensorProduct.map_tprod _ x)

theorem leftMul_one (h : N ≤ M) {k : ℕ} [NeZero k] :
    leftMul h (k := k) 1 = LinearMap.id :=
  hom_ext_tmul h fun x => by
    rw [leftMul_apply_tmul, one_mul, update_eq_self, LinearMap.id_apply]

theorem leftMul_mul (h : N ≤ M) {k : ℕ} [NeZero k] (m m' : M.toStarSubalgebra) :
    leftMul h (k := k) (m * m') = (leftMul h m).comp (leftMul h m') :=
  hom_ext_tmul h fun x => by
    rw [LinearMap.comp_apply, leftMul_apply_tmul, leftMul_apply_tmul, leftMul_apply_tmul,
      update_self, update_idem, mul_assoc]

theorem leftMul_add (h : N ≤ M) {k : ℕ} [NeZero k] (m m' : M.toStarSubalgebra) :
    leftMul h (k := k) (m + m') = leftMul h m + leftMul h m' :=
  hom_ext_tmul h fun x => by
    rw [LinearMap.add_apply, leftMul_apply_tmul, leftMul_apply_tmul, leftMul_apply_tmul, add_mul]
    simp only [tmul, MultilinearMap.map_update_add, Submodule.Quotient.mk_add]

theorem leftMul_zero (h : N ≤ M) {k : ℕ} [NeZero k] :
    leftMul h (k := k) 0 = 0 :=
  hom_ext_tmul h fun x => by
    rw [LinearMap.zero_apply, leftMul_apply_tmul, zero_mul]
    simp only [tmul, MultilinearMap.map_update_zero, Submodule.Quotient.mk_zero]

theorem rightMul_one (h : N ≤ M) {k : ℕ} [NeZero k] :
    rightMul h (k := k) 1 = LinearMap.id :=
  hom_ext_tmul h fun x => by
    rw [rightMul_apply_tmul, mul_one, update_eq_self, LinearMap.id_apply]

theorem rightMul_mul (h : N ≤ M) {k : ℕ} [NeZero k] (a b : M.toStarSubalgebra) :
    rightMul h (k := k) (a * b) = (rightMul h b).comp (rightMul h a) :=
  hom_ext_tmul h fun x => by
    rw [LinearMap.comp_apply, rightMul_apply_tmul, rightMul_apply_tmul, rightMul_apply_tmul,
      update_self, update_idem, mul_assoc]

theorem rightMul_add (h : N ≤ M) {k : ℕ} [NeZero k] (a b : M.toStarSubalgebra) :
    rightMul h (k := k) (a + b) = rightMul h a + rightMul h b :=
  hom_ext_tmul h fun x => by
    rw [LinearMap.add_apply, rightMul_apply_tmul, rightMul_apply_tmul, rightMul_apply_tmul,
      mul_add]
    simp only [tmul, MultilinearMap.map_update_add, Submodule.Quotient.mk_add]

theorem rightMul_zero (h : N ≤ M) {k : ℕ} [NeZero k] :
    rightMul h (k := k) 0 = 0 :=
  hom_ext_tmul h fun x => by
    rw [LinearMap.zero_apply, rightMul_apply_tmul, mul_zero]
    simp only [tmul, MultilinearMap.map_update_zero, Submodule.Quotient.mk_zero]

theorem leftMul_comm_rightMul (h : N ≤ M) {k : ℕ} [NeZero k] (m m' : M.toStarSubalgebra) :
    (leftMul h (k := k) m).comp (rightMul h m') = (rightMul h m').comp (leftMul h m) :=
  hom_ext_tmul h fun x => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, rightMul_apply_tmul, leftMul_apply_tmul,
      leftMul_apply_tmul, rightMul_apply_tmul]
    congr 1
    funext i
    by_cases hL : (⟨k - 1, Nat.sub_one_lt (NeZero.ne k)⟩ : Fin k) = 0
    · rw [hL]
      simp only [update_self, update_idem, mul_assoc]
    · by_cases h0 : i = 0
      · subst h0
        simp only [update_self, update_of_ne (Ne.symm hL)]
      · by_cases hi : i = ⟨k - 1, Nat.sub_one_lt (NeZero.ne k)⟩
        · rw [hi]
          simp only [update_self, update_of_ne hL]
        · simp only [update_of_ne hi, update_of_ne h0]


instance instModuleRight (h : N ≤ M) (k : ℕ) [NeZero k] :
    Module (M.toStarSubalgebra)ᵐᵒᵖ (RelTensorPow h k) where
  smul m t := rightMul h m.unop t
  one_smul t := LinearMap.congr_fun (rightMul_one h) t
  mul_smul m m' t := LinearMap.congr_fun (rightMul_mul h m'.unop m.unop) t
  smul_zero m := (rightMul h m.unop).map_zero
  smul_add m := (rightMul h m.unop).map_add
  add_smul m m' t := LinearMap.congr_fun (rightMul_add h m.unop m'.unop) t
  zero_smul t := LinearMap.congr_fun (rightMul_zero h) t

instance instModuleLeft (h : N ≤ M) (k : ℕ) [NeZero k] :
    Module M.toStarSubalgebra (RelTensorPow h k) where
  smul m t := leftMul h m t
  one_smul t := LinearMap.congr_fun (leftMul_one h) t
  mul_smul m m' t := LinearMap.congr_fun (leftMul_mul h m m') t
  smul_zero m := (leftMul h m).map_zero
  smul_add m := (leftMul h m).map_add
  add_smul m m' t := LinearMap.congr_fun (leftMul_add h m m') t
  zero_smul t := LinearMap.congr_fun (leftMul_zero h) t

instance instSMulCommClassLeftRight (h : N ≤ M) (k : ℕ) [NeZero k] :
    SMulCommClass M.toStarSubalgebra (M.toStarSubalgebra)ᵐᵒᵖ (RelTensorPow h k) :=
  ⟨fun m m' t => LinearMap.congr_fun (leftMul_comm_rightMul h m m'.unop) t⟩

end RelTensorPow

end VonNeumannAlgebra

end
