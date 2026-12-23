import Canon.RingTheory.HopfAlgebra.Graded.Universal
import Canon.RingTheory.HopfAlgebra.Graded.Universal.Sanity
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Finiteness.Prod

open scoped TensorProduct DirectSum
open TensorProduct

namespace HT.Witnesses.RingTheory.HopfAlgebra.Graded.Universal

/-- The underlying algebra `ℚ[x]/(x²)` of `Λ[x]`. -/
abbrev E : Type := TrivSqZeroExt ℚ ℚ

/-- The generator `x = (0, 1)`. -/
def x : E := TrivSqZeroExt.inr 1

@[simp] theorem fst_x : x.fst = 0 := rfl
@[simp] theorem snd_x : x.snd = 1 := rfl
@[simp] theorem fst_one' : (1 : E).fst = 1 := rfl
@[simp] theorem snd_one' : (1 : E).snd = 0 := rfl

/-- `x` is a nonzero element of degree `1`: `Λ[x]` is not concentrated in degree `0`. -/
theorem x_ne_zero : x ≠ 0 := fun h => one_ne_zero (congrArg TrivSqZeroExt.snd h)

theorem x_mul_x : x * x = 0 := by
  ext <;> simp [x]

theorem E_eq (v : E) : v = v.fst • (1 : E) + v.snd • x := by
  ext <;> simp [x]

theorem E_ext {M : Type*} [AddCommGroup M] [Module ℚ M] {f g : E →ₗ[ℚ] M}
    (h1 : f 1 = g 1) (hx : f x = g x) : f = g :=
  LinearMap.ext fun v => by rw [E_eq v, map_add, map_add, map_smul, map_smul, map_smul,
    map_smul, h1, hx]

theorem E_tensor_ext {M : Type*} [AddCommGroup M] [Module ℚ M] {f g : E ⊗[ℚ] E →ₗ[ℚ] M}
    (h11 : f (1 ⊗ₜ 1) = g (1 ⊗ₜ 1)) (h1x : f (1 ⊗ₜ x) = g (1 ⊗ₜ x))
    (hx1 : f (x ⊗ₜ 1) = g (x ⊗ₜ 1)) (hxx : f (x ⊗ₜ x) = g (x ⊗ₜ x)) : f = g :=
  TensorProduct.ext' fun a b => by
    rw [E_eq a, E_eq b]
    simp only [add_tmul, tmul_add, ← smul_tmul', tmul_smul, map_add, map_smul, h11, h1x, hx1, hxx]

/-- Degree `n` of `Λ[x]`: `ℚ · 1` in degree `0`, `ℚ · x` in degree `1`, zero above. -/
def gr (n : ℕ) : Submodule ℚ E where
  carrier := {v | (n ≠ 0 → v.fst = 0) ∧ (n ≠ 1 → v.snd = 0)}
  add_mem' {v w} hv hw := ⟨fun h => by simp [hv.1 h, hw.1 h], fun h => by simp [hv.2 h, hw.2 h]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  smul_mem' r v hv := ⟨fun h => by simp [hv.1 h], fun h => by simp [hv.2 h]⟩

theorem mem_gr {n : ℕ} {v : E} : v ∈ gr n ↔ (n ≠ 0 → v.fst = 0) ∧ (n ≠ 1 → v.snd = 0) := Iff.rfl

theorem one_mem_gr : (1 : E) ∈ gr 0 := ⟨fun h => absurd rfl h, fun _ => rfl⟩

theorem x_mem_gr : x ∈ gr 1 := ⟨fun _ => rfl, fun h => absurd rfl h⟩

theorem eq_zero_of_mem_gr {n : ℕ} (hn : 2 ≤ n) {v : E} (hv : v ∈ gr n) : v = 0 := by
  ext
  · exact hv.1 (by omega)
  · exact hv.2 (by omega)

/-- The projection to degree `0`. -/
noncomputable def p0 : E →ₗ[ℚ] gr 0 :=
  LinearMap.codRestrict (gr 0) (Algebra.linearMap ℚ E ∘ₗ (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap)
    fun _ => ⟨fun h => absurd rfl h, fun _ => rfl⟩

/-- The projection to degree `1`. -/
noncomputable def p1 : E →ₗ[ℚ] gr 1 :=
  LinearMap.codRestrict (gr 1) (TrivSqZeroExt.inrHom ℚ ℚ ∘ₗ TrivSqZeroExt.sndHom ℚ ℚ)
    fun _ => ⟨fun _ => rfl, fun h => absurd rfl h⟩

/-- The decomposition into degrees. -/
noncomputable def dec : E →ₗ[ℚ] ⨁ n, gr n :=
  DirectSum.lof ℚ ℕ (fun n => gr n) 0 ∘ₗ p0 + DirectSum.lof ℚ ℕ (fun n => gr n) 1 ∘ₗ p1

theorem p0_apply (v : E) : (p0 v : E) = v.fst • (1 : E) := by
  change (Algebra.linearMap ℚ E ∘ₗ (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap) v = _
  ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]

theorem p1_apply (v : E) : (p1 v : E) = v.snd • x := by
  change (TrivSqZeroExt.inrHom ℚ ℚ ∘ₗ TrivSqZeroExt.sndHom ℚ ℚ) v = _
  ext <;> simp [x]

theorem dec_of_mem {i : ℕ} {y : E} (hy : y ∈ gr i) :
    dec y = DirectSum.lof ℚ ℕ (fun n => gr n) i ⟨y, hy⟩ := by
  simp only [dec, LinearMap.add_apply, LinearMap.comp_apply]
  rcases i with _ | _ | i
  · have e0 : p0 y = ⟨y, hy⟩ := Subtype.ext (show (p0 y : E) = y by
      rw [p0_apply]; ext <;> simp [hy.2 (by omega)])
    have e1 : p1 y = 0 := Subtype.ext (by rw [p1_apply, hy.2 (by omega)]; simp)
    rw [e0, e1, map_zero, add_zero]
  · have e0 : p0 y = 0 := Subtype.ext (by rw [p0_apply, hy.1 (by omega)]; simp)
    have e1 : p1 y = ⟨y, hy⟩ := Subtype.ext (show (p1 y : E) = y by
      rw [p1_apply]; ext <;> simp [hy.1 (by omega)])
    rw [e0, e1, map_zero, zero_add]
  · obtain rfl := eq_zero_of_mem_gr (by omega) hy
    have e0 : p0 0 = 0 := map_zero _
    have e1 : p1 0 = 0 := map_zero _
    have e2 : (⟨0, hy⟩ : gr (i + 2)) = 0 := rfl
    rw [e0, e1, e2, map_zero, map_zero, map_zero, add_zero]

/-- The decomposition `Λ[x] = ℚ · 1 ⊕ ℚ · x`. -/
noncomputable instance : DirectSum.Decomposition gr :=
  DirectSum.Decomposition.ofLinearMap _ dec
    (by
      refine E_ext ?_ ?_
      · simp only [LinearMap.comp_apply, dec_of_mem one_mem_gr, DirectSum.coeLinearMap_lof,
          LinearMap.id_apply]
      · simp only [LinearMap.comp_apply, dec_of_mem x_mem_gr, DirectSum.coeLinearMap_lof,
          LinearMap.id_apply])
    (by
      refine DirectSum.linearMap_ext _ fun i => ?_
      ext ⟨y, hy⟩ : 1
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_comp]
      exact dec_of_mem hy)

/-- `Λ[x]` is a graded algebra. -/
noncomputable instance : GradedAlgebra gr where
  one_mem := one_mem_gr
  mul_mem i j a b ha hb := by
    rw [mem_gr] at ha hb ⊢
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [TrivSqZeroExt.fst_mul]
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rw [hb.1 (by omega), mul_zero]
      · rw [ha.1 (by omega), zero_mul]
    · simp only [TrivSqZeroExt.snd_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op]
      rcases Nat.lt_or_ge 1 i with hi | hi
      · rw [ha.1 (by omega), ha.2 (by omega)]; ring
      rcases Nat.lt_or_ge 1 j with hj | hj
      · rw [hb.1 (by omega), hb.2 (by omega)]; ring
      rcases Nat.eq_zero_or_pos i with rfl | hi'
      · rw [hb.2 (by omega), ha.2 (by omega)]; ring
      · rw [ha.1 (by omega), hb.1 (by omega)]; ring

/-- The coproduct `ψ(r + s x) = r (1 ⊗ 1) + s (x ⊗ 1 + 1 ⊗ x)`: `1` is group-like and `x` is
primitive. -/
noncomputable def cm : E →ₗ[ℚ] E ⊗[ℚ] E :=
  (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap.smulRight (1 ⊗ₜ 1) +
    (TrivSqZeroExt.sndHom ℚ ℚ).smulRight (x ⊗ₜ 1 + 1 ⊗ₜ x)

/-- The counit: the coefficient of `1`. -/
noncomputable def cu : E →ₗ[ℚ] ℚ := (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap

theorem cm_apply (v : E) : cm v = v.fst • ((1 : E) ⊗ₜ[ℚ] (1 : E)) + v.snd • (x ⊗ₜ 1 + 1 ⊗ₜ x) :=
  rfl

@[simp] theorem cm_one : cm 1 = (1 : E) ⊗ₜ[ℚ] (1 : E) := by simp [cm_apply]

@[simp] theorem cm_x : cm x = x ⊗ₜ[ℚ] (1 : E) + (1 : E) ⊗ₜ[ℚ] x := by simp [cm_apply]

@[simp] theorem cu_apply (v : E) : cu v = v.fst := rfl

/-- `Λ[x] = H^*(S¹; ℚ)` as a coalgebra. -/
@[instance_reducible]
noncomputable def exteriorCoalgebra : Coalgebra ℚ E where
  comul := cm
  counit := cu
  coassoc := E_ext (by simp) (by simp [tmul_add, add_tmul, add_assoc])
  rTensor_counit_comp_comul := E_ext (by simp) (by simp)
  lTensor_counit_comp_comul := E_ext (by simp) (by simp)

attribute [local instance] exteriorCoalgebra

instance : Module.Finite ℚ E := inferInstanceAs (Module.Finite ℚ (ℚ × ℚ))

theorem tmul_mem_grade {i j n : ℕ} {a b : E} (ha : a ∈ gr i) (hb : b ∈ gr j) (h : i + j = n) :
    a ⊗ₜ[ℚ] b ∈ TensorProduct.grade gr gr n :=
  Submodule.mem_iSup_of_mem (⟨(i, j), h⟩ : {ij : ℕ × ℕ // ij.1 + ij.2 = n})
    (Submodule.apply_mem_map₂ _ ha hb)

/-- `ψ(x) = x ⊗ 1 + 1 ⊗ x` in the graded tensor product `Λ[x] ᵍ⊗ Λ[x]`. -/
noncomputable def X : gr ᵍ⊗[ℚ] gr := GradedTensorProduct.of ℚ gr gr (x ⊗ₜ 1 + 1 ⊗ₜ x)

theorem of_cm (v : E) : GradedTensorProduct.of ℚ gr gr (cm v) = v.fst • 1 + v.snd • X := by
  rw [cm_apply, map_add, map_smul, map_smul]
  rfl

/-- The Koszul sign at work: `ψ(x)² = x ⊗ x - x ⊗ x = 0`. -/
theorem X_mul_X : X * X = 0 := by
  have h1 : ((x ᵍ⊗ₜ[ℚ] (1 : E)) * (x ᵍ⊗ₜ[ℚ] (1 : E)) : gr ᵍ⊗[ℚ] gr) = 0 := by
    have := GradedTensorProduct.tmul_one_mul_coe_tmul gr gr x ⟨x, x_mem_gr⟩ (1 : E)
    rw [this, x_mul_x]
    exact congrArg (GradedTensorProduct.of ℚ gr gr) (TensorProduct.zero_tmul E (1 : E))
  have h2 : ((x ᵍ⊗ₜ[ℚ] (1 : E)) * ((1 : E) ᵍ⊗ₜ[ℚ] x) : gr ᵍ⊗[ℚ] gr) = x ᵍ⊗ₜ[ℚ] x := by
    rw [GradedTensorProduct.tmul_one_mul_one_tmul]
  have h3 : (((1 : E) ᵍ⊗ₜ[ℚ] x) * (x ᵍ⊗ₜ[ℚ] (1 : E)) : gr ᵍ⊗[ℚ] gr) = -(x ᵍ⊗ₜ[ℚ] x) := by
    have := GradedTensorProduct.tmul_coe_mul_coe_tmul gr gr (1 : E) ⟨x, x_mem_gr⟩ ⟨x, x_mem_gr⟩
      (1 : E)
    rw [this, one_mul, mul_one]
    simp [Units.neg_smul]
  have h4 : (((1 : E) ᵍ⊗ₜ[ℚ] x) * ((1 : E) ᵍ⊗ₜ[ℚ] x) : gr ᵍ⊗[ℚ] gr) = 0 := by
    have := GradedTensorProduct.tmul_coe_mul_one_tmul gr gr (1 : E) ⟨x, x_mem_gr⟩ x
    rw [this, x_mul_x]
    exact congrArg (GradedTensorProduct.of ℚ gr gr) (TensorProduct.tmul_zero E (1 : E))
  have hX : X = (x ᵍ⊗ₜ[ℚ] (1 : E)) + ((1 : E) ᵍ⊗ₜ[ℚ] x) := by
    rw [X, map_add]
  rw [hX, add_mul, mul_add, mul_add, h1, h2, h3, h4]
  abel

/-- The Koszul swap on homogeneous elements of `Λ[x] ᵍ⊗ Λ[x]`. -/
theorem comm_of_tmul {i j : ℕ} {a b : E} (ha : a ∈ gr i) (hb : b ∈ gr j) :
    GradedTensorProduct.comm gr gr (GradedTensorProduct.of ℚ gr gr (a ⊗ₜ b)) =
      (-1 : ℤˣ) ^ (j * i) • GradedTensorProduct.of ℚ gr gr (b ⊗ₜ a) :=
  GradedTensorProduct.comm_coe_tmul_coe gr gr ⟨a, ha⟩ ⟨b, hb⟩

/-- Inhabitant: the exterior Hopf algebra `Λ[x]` on one primitive generator of degree `1`,
`H^*(S¹; ℚ)`, is a Hopf algebra in the standing category of May–Ponto §21.4: connected,
graded-commutative and graded-cocommutative with the Koszul sign, of finite type. It is not the
unit Hopf algebra: `x ≠ 0` sits in degree `1` (`x_ne_zero`).
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 21.4.6(i).
See more: May, Hopf algebra notes, Ch. 2 §4, convention before Definition 4.6.
Catalogue: ht-def-universal-enveloping-hopf-algebra. -/
theorem isConnectedHopf_exterior : GradedAlgebra.IsConnectedHopf gr where
  free _ := inferInstance
  finite _ := inferInstance
  connected a ha := ⟨a.fst, by
    ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl, ha.2 (by omega)]⟩
  comul_mem n a ha := by
    change cm a ∈ _
    rw [cm_apply]
    rcases n with _ | _ | n
    · rw [ha.2 (by omega), zero_smul, add_zero]
      exact Submodule.smul_mem _ _ (tmul_mem_grade one_mem_gr one_mem_gr rfl)
    · rw [ha.1 (by omega), zero_smul, zero_add]
      exact Submodule.smul_mem _ _
        (add_mem (tmul_mem_grade x_mem_gr one_mem_gr rfl) (tmul_mem_grade one_mem_gr x_mem_gr rfl))
    · rw [eq_zero_of_mem_gr (by omega) ha]
      simp
  counit_eq_zero n hn a ha := ha.1 hn
  counit_one := rfl
  counit_mul a b := TrivSqZeroExt.fst_mul a b
  comul_one := cm_one
  comul_mul a b := by
    change GradedTensorProduct.of ℚ gr gr (cm (a * b)) =
      GradedTensorProduct.of ℚ gr gr (cm a) * GradedTensorProduct.of ℚ gr gr (cm b)
    rw [of_cm, of_cm, of_cm]
    simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, add_mul, mul_add, smul_mul_smul,
      one_mul, mul_one, X_mul_X, smul_zero, add_zero, add_smul]
    rw [mul_comm (TrivSqZeroExt.snd a) (TrivSqZeroExt.fst b)]
    abel
  isGradedComm := ⟨fun t => by
    have key : LinearMap.mul' ℚ E ∘ₗ (GradedTensorProduct.of ℚ gr gr).symm.toLinearMap ∘ₗ
        (GradedTensorProduct.comm gr gr).toLinearMap ∘ₗ
          (GradedTensorProduct.of ℚ gr gr).toLinearMap = LinearMap.mul' ℚ E := by
      refine E_tensor_ext ?_ ?_ ?_ ?_ <;>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgEquiv.toLinearMap_apply,
        comm_of_tmul one_mem_gr one_mem_gr, comm_of_tmul one_mem_gr x_mem_gr,
        comm_of_tmul x_mem_gr one_mem_gr, comm_of_tmul x_mem_gr x_mem_gr, map_zsmul_unit,
        LinearEquiv.symm_apply_apply, LinearMap.mul'_apply, x_mul_x, mul_one, one_mul,
        mul_zero, pow_zero, one_smul, smul_zero]
    exact LinearMap.congr_fun key t⟩
  isGradedCocomm := ⟨fun c => by
    have key : (TensorProduct.internalGradedComm gr gr).toLinearMap ∘ₗ cm = cm := by
      refine E_ext ?_ ?_ <;>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, cm_one, cm_x, map_add,
        UniversalHopfSanity.internalGradedComm_tmul gr gr one_mem_gr one_mem_gr,
        UniversalHopfSanity.internalGradedComm_tmul gr gr one_mem_gr x_mem_gr,
        UniversalHopfSanity.internalGradedComm_tmul gr gr x_mem_gr one_mem_gr,
        mul_zero, zero_mul, pow_zero, one_smul]
      exact add_comm _ _
    exact LinearMap.congr_fun key c⟩

end HT.Witnesses.RingTheory.HopfAlgebra.Graded.Universal
