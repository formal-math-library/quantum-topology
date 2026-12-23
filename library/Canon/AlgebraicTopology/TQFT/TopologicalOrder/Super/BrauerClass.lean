import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Super
import Canon.LinearAlgebra.CliffordAlgebra.TenfoldWay
import Canon.LinearAlgebra.CliffordAlgebra.CliffOne
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Super Brauer equivalence and the opposite algebra

The parity of the exponent of `2` in the dimension of an algebra does not change under super Brauer
equivalence. It is even for the field and odd for the complex Clifford algebra with one generator.
The opposite of a `ℤ/2`-graded algebra has the product with signs.
-/

universe u v

open CliffordAlgebra TenfoldWay
open scoped TensorProduct

namespace Algebra

theorem isMultifusion_of_surjective_algebraMap (k : Type u) [Field k] (A : Type v) [Ring A]
    [Algebra k A] (h : Function.Surjective (algebraMap k A)) : IsMultifusion k A := by
  refine ⟨1, fun w => ?_, by rw [Algebra.TensorProduct.one_def, LinearMap.mul'_apply, one_mul]⟩
  obtain ⟨c, rfl⟩ := h w
  rw [mul_one, one_mul, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

end Algebra

namespace CliffordAlgebra.CliffOne

theorem ι_one_mul_self_eq_neg_one :
    ι cliffOneForm 1 * ι cliffOneForm 1 = -1 := by
  rw [ι_sq_scalar, show cliffOneForm 1 = -1 by simp [cliffOneForm], map_neg, map_one]

theorem exists_eq_smul_one_add_smul_ι (z : CliffordAlgebra cliffOneForm) :
    ∃ a b : ℂ, z = a • (1 : CliffordAlgebra cliffOneForm) + b • ι cliffOneForm 1 := by
  have hx := ι_one_mul_self_eq_neg_one
  induction z using CliffordAlgebra.induction with
  | algebraMap r => exact ⟨r, 0, by rw [zero_smul, add_zero, Algebra.algebraMap_eq_smul_one]⟩
  | ι m => exact ⟨0, m, by rw [zero_smul, zero_add, ← map_smul, smul_eq_mul, mul_one]⟩
  | mul a b ha hb =>
    obtain ⟨a₁, b₁, rfl⟩ := ha
    obtain ⟨a₂, b₂, rfl⟩ := hb
    refine ⟨a₁ * a₂ - b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_⟩
    simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hx]
    module
  | add a b ha hb =>
    obtain ⟨a₁, b₁, rfl⟩ := ha
    obtain ⟨a₂, b₂, rfl⟩ := hb
    exact ⟨a₁ + a₂, b₁ + b₂, by module⟩

theorem eq_zero_of_smul_one_add_smul_ι_eq_zero {a b : ℂ}
    (h : a • (1 : CliffordAlgebra cliffOneForm) + b • ι cliffOneForm 1 = 0) : a = 0 ∧ b = 0 := by
  have hχ : ∀ s : ℂ, s * s = -1 → a + b * s = 0 := fun s hs => by
    let χ : CliffordAlgebra cliffOneForm →ₐ[ℂ] ℂ := lift cliffOneForm ⟨LinearMap.mulRight ℂ s, fun m => by
      simp only [LinearMap.mulRight_apply, cliffOneForm, neg_apply,
        QuadraticMap.sq_apply, Algebra.algebraMap_self, RingHom.id_apply]
      linear_combination (m * m) * hs⟩
    have h' := congrArg χ h
    simp only [map_add, map_smul, map_one, map_zero, χ, lift_ι_apply, LinearMap.mulRight_apply,
      smul_eq_mul, one_mul, mul_one] at h'
    exact h'
  have h₁ := hχ Complex.I Complex.I_mul_I
  have h₂ := hχ (-Complex.I) (by rw [neg_mul_neg, Complex.I_mul_I])
  have hb : b = 0 := by
    have : b * (2 * Complex.I) = 0 := by linear_combination h₁ - h₂
    simpa [Complex.I_ne_zero] using this
  exact ⟨by linear_combination h₁ - Complex.I * hb, hb⟩

theorem finrank_eq_two : Module.finrank ℂ (CliffordAlgebra cliffOneForm) = 2 := by
  have hli : LinearIndependent ℂ ![(1 : CliffordAlgebra cliffOneForm), ι cliffOneForm 1] :=
    LinearIndependent.pair_iff.mpr fun s t hst => eq_zero_of_smul_one_add_smul_ι_eq_zero hst
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range ![(1 : CliffordAlgebra cliffOneForm), ι cliffOneForm 1]) := by
    intro z _
    obtain ⟨a, b, rfl⟩ := exists_eq_smul_one_add_smul_ι z
    refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_fin]

theorem isMultifusion : Algebra.IsMultifusion ℂ (CliffordAlgebra cliffOneForm) := by
  obtain ⟨x, hxdef⟩ : ∃ x, x = ι cliffOneForm 1 := ⟨_, rfl⟩
  have hx : x * x = -1 := hxdef ▸ ι_one_mul_self_eq_neg_one
  obtain ⟨e, he⟩ : ∃ e : CliffordAlgebra cliffOneForm ⊗[ℂ] CliffordAlgebra cliffOneForm, e = (1 / 2 : ℂ) • (1 ⊗ₜ 1 - x ⊗ₜ x) :=
    ⟨_, rfl⟩
  have hxe : (x ⊗ₜ[ℂ] (1 : CliffordAlgebra cliffOneForm)) * e = e * ((1 : CliffordAlgebra cliffOneForm) ⊗ₜ[ℂ] x) := by
    simp only [he, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, hx]
    congr 1
    rw [TensorProduct.neg_tmul, TensorProduct.tmul_neg, sub_neg_eq_add, sub_neg_eq_add,
      add_comm]
  refine ⟨e, fun w => ?_, ?_⟩
  · obtain ⟨a, b, rfl⟩ := exists_eq_smul_one_add_smul_ι w
    rw [← hxdef, TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.tmul_smul, add_mul,
      mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
      ← Algebra.TensorProduct.one_def, one_mul, mul_one, hxe]
  · simp only [he, map_smul, map_sub, LinearMap.mul'_apply, mul_one, hx, sub_neg_eq_add]
    rw [← two_smul ℂ (1 : CliffordAlgebra cliffOneForm), smul_smul]
    norm_num

theorem hasTrivialSupercenter : Algebra.HasTrivialSupercenter (evenOdd cliffOneForm) := by
  set x := ι cliffOneForm 1 with hxdef
  have hx : x * x = -1 := ι_one_mul_self_eq_neg_one
  refine ⟨fun a b hab => ?_, fun i z hz => ?_⟩
  · have h : (a - b) • (1 : CliffordAlgebra cliffOneForm) + (0 : ℂ) • x = 0 := by
      rw [zero_smul, add_zero, sub_smul, ← Algebra.algebraMap_eq_smul_one,
        ← Algebra.algebraMap_eq_smul_one, hab, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_smul_one_add_smul_ι_eq_zero h).1
  obtain ⟨a, b, rfl⟩ := exists_eq_smul_one_add_smul_ι z
  simp only [← hxdef] at hz ⊢
  obtain rfl | rfl := (show ∀ j : ZMod 2, j = 0 ∨ j = 1 by decide) i
  ·
    have hodd : b • x ∈ evenOdd cliffOneForm 1 := Submodule.smul_mem _ _ (ι_mem_evenOdd_one _ 1)
    have h1 : a • (1 : CliffordAlgebra cliffOneForm) ∈ evenOdd cliffOneForm 0 :=
      Submodule.smul_mem _ _ (SetLike.GradedOne.one_mem)
    have heven : b • x ∈ evenOdd cliffOneForm 0 := by
      have := sub_mem hz.1 h1
      rwa [add_sub_cancel_left] at this
    have hzero : b • x = 0 := by
      rw [← DirectSum.decompose_of_mem_same (evenOdd cliffOneForm) heven,
        DirectSum.decompose_of_mem_ne (evenOdd cliffOneForm) hodd (by decide)]
    exact ⟨a, by rw [hzero, add_zero, Algebra.algebraMap_eq_smul_one]⟩
  ·
    have h := hz.2 1 x (ι_mem_evenOdd_one _ 1)
    rw [show ((1 : ZMod 2).val * (1 : ZMod 2).val) = 1 from rfl, pow_one, neg_one_smul] at h
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hx] at h
    have h' : (2 * a) • x + (-(2 * b)) • (1 : CliffordAlgebra cliffOneForm) = 0 := by
      rw [← sub_eq_zero.mpr h]
      module
    obtain ⟨hb, ha⟩ := eq_zero_of_smul_one_add_smul_ι_eq_zero
      (show (-(2 * b)) • (1 : CliffordAlgebra cliffOneForm) + (2 * a) • x = 0 by rw [add_comm]; exact h')
    have ha0 : a = 0 := by simpa using ha
    have hb0 : b = 0 := by simpa using hb
    exact ⟨0, by rw [ha0, hb0, zero_smul, zero_smul, add_zero, map_zero]⟩

end CliffordAlgebra.CliffOne

namespace FermionicTopologicalOrder

variable (k : Type u) [Field k]

/-- The field `k`, where all elements are even. -/
noncomputable def unitOrder : FermionicTopologicalOrder.{u, max u v} k where
  carrier := ULift.{v} k
  grading := pureEvenGrading k (ULift.{v} k)
  isFermionicTopologicalOrder :=
    ⟨Algebra.isMultifusion_of_surjective_algebraMap k _ fun z => ⟨z.down, rfl⟩,
      fun _ _ h => congrArg ULift.down h, fun _ z _ => ⟨z.down, rfl⟩⟩

/-- The complex Clifford algebra with one generator, whose square is `-1`, graded by even and odd
elements. -/
noncomputable def cliffOneOrder : FermionicTopologicalOrder.{0, 0} ℂ where
  carrier := CliffordAlgebra cliffOneForm
  grading := evenOdd cliffOneForm
  isFermionicTopologicalOrder := ⟨CliffOne.isMultifusion, CliffOne.hasTrivialSupercenter⟩

variable {k}

/-- The parity of the exponent of `2` in the dimension of the algebra. -/
noncomputable def dimTwoAdicParity (A : FermionicTopologicalOrder.{u, v} k) : ZMod 2 :=
  (padicValNat 2 (Module.finrank k A.carrier) : ZMod 2)

theorem IsSuperBrauerEquivalent.dimTwoAdicParity_eq {A B : FermionicTopologicalOrder.{u, v} k}
    (h : A.IsSuperBrauerEquivalent B) : A.dimTwoAdicParity = B.dimTwoAdicParity := by
  obtain ⟨n, m, -, -, e, hn, hm, -⟩ := h
  have hd := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_matrix, Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin] at hd
  unfold dimTwoAdicParity
  rw [ZMod.natCast_eq_natCast_iff']
  by_cases hA : Module.finrank k A.carrier = 0
  · have hB : Module.finrank k B.carrier = 0 := by
      rw [hA, mul_zero] at hd
      simpa [hm] using hd.symm
    rw [hA, hB]
  · have hB : Module.finrank k B.carrier ≠ 0 := fun hB => hA (by simpa [hn, hB] using hd)
    have := congrArg (padicValNat 2) hd
    rw [padicValNat.mul (mul_ne_zero hn hn) hA, padicValNat.mul (mul_ne_zero hm hm) hB,
      padicValNat.mul hn hn, padicValNat.mul hm hm] at this
    omega

theorem dimTwoAdicParity_unitOrder : (unitOrder.{u, v} k).dimTwoAdicParity = 0 := by
  have h : Module.finrank k (unitOrder.{u, v} k).carrier = 1 :=
    (ULift.moduleEquiv (R := k) (M := k) : ULift.{v} k ≃ₗ[k] k).finrank_eq.trans
      (Module.finrank_self k)
  rw [dimTwoAdicParity, h]
  simp

theorem dimTwoAdicParity_cliffOneOrder : cliffOneOrder.dimTwoAdicParity = 1 := by
  have h : Module.finrank ℂ cliffOneOrder.carrier = 2 := CliffOne.finrank_eq_two
  rw [dimTwoAdicParity, h, padicValNat_self, Nat.cast_one]

end FermionicTopologicalOrder

namespace Algebra

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]
  (𝒜 : ZMod 2 → Submodule k A) [GradedAlgebra 𝒜]

local notation "π₁" => GradedAlgebra.proj 𝒜 1

namespace SuperOpposite

theorem proj_zero_add_proj_one (x : A) : GradedAlgebra.proj 𝒜 0 x + π₁ x = x := by
  have h : ∑ i : ZMod 2, GradedAlgebra.proj 𝒜 i x = x := by
    conv_rhs => rw [← (DirectSum.decompose 𝒜).symm_apply_apply x,
      ← DirectSum.sum_univ_of (DirectSum.decompose 𝒜 x)]
    rw [DirectSum.decompose_symm_sum]
    simp only [DirectSum.decompose_symm_of, GradedAlgebra.proj_apply]
  exact (Fin.sum_univ_two (fun i : ZMod 2 => GradedAlgebra.proj 𝒜 i x)).symm.trans h

theorem proj_of_mem {i j : ZMod 2} {a : A} (ha : a ∈ 𝒜 i) :
    GradedAlgebra.proj 𝒜 j a = if j = i then a else 0 := by
  rw [GradedAlgebra.proj_apply]
  split_ifs with h
  · subst h; exact DirectSum.decompose_of_mem_same 𝒜 ha
  · exact DirectSum.decompose_of_mem_ne 𝒜 ha (Ne.symm h)

theorem sub_proj_one_mem (x : A) : x - π₁ x ∈ 𝒜 0 := by
  have h := proj_zero_add_proj_one 𝒜 x
  rw [show x - π₁ x = GradedAlgebra.proj 𝒜 0 x from by rw [eq_comm, eq_sub_iff_add_eq]; exact h]
  exact SetLike.coe_mem _

theorem proj_one_mul (x y : A) : π₁ (x * y) = (x - π₁ x) * π₁ y + π₁ x * (y - π₁ y) := by
  have hx0 := sub_proj_one_mem 𝒜 x
  have hx1 : π₁ x ∈ 𝒜 1 := SetLike.coe_mem _
  have hy0 := sub_proj_one_mem 𝒜 y
  have hy1 : π₁ y ∈ 𝒜 1 := SetLike.coe_mem _
  have hxy : x * y = (x - π₁ x) * (y - π₁ y) + (x - π₁ x) * π₁ y + π₁ x * (y - π₁ y) +
      π₁ x * π₁ y := by noncomm_ring
  have h00 := SetLike.GradedMul.mul_mem hx0 hy0
  have h01 := SetLike.GradedMul.mul_mem hx0 hy1
  have h10 := SetLike.GradedMul.mul_mem hx1 hy0
  have h11 := SetLike.GradedMul.mul_mem hx1 hy1
  rw [show (0 : ZMod 2) + 0 = 0 from rfl] at h00
  rw [show (0 : ZMod 2) + 1 = 1 from rfl] at h01
  rw [show (1 : ZMod 2) + 0 = 1 from rfl] at h10
  rw [show (1 : ZMod 2) + 1 = 0 from rfl] at h11
  conv_lhs => rw [hxy]
  simp only [map_add, proj_of_mem 𝒜 h00, proj_of_mem 𝒜 h01, proj_of_mem 𝒜 h10,
    proj_of_mem 𝒜 h11, show (1 : ZMod 2) ≠ 0 from by decide, ↓reduceIte, zero_add, add_zero]

theorem proj_one_proj_one (x : A) : π₁ (π₁ x) = π₁ x := by
  have h : π₁ x ∈ 𝒜 1 := SetLike.coe_mem _
  rw [proj_of_mem 𝒜 h, if_pos rfl]

theorem proj_one_one : π₁ (1 : A) = 0 := by
  rw [proj_of_mem 𝒜 (SetLike.GradedOne.one_mem (A := 𝒜)), if_neg (by decide)]

end SuperOpposite

open SuperOpposite

/-- The opposite product with signs: it takes elements `a` and `b` of degrees `i` and `j` to
`(-1)^(i j) b a`. -/
noncomputable def superMul (a b : A) : A :=
  b * a - 2 • (π₁ b * π₁ a)

theorem superMul_assoc (x y z : A) :
    superMul 𝒜 (superMul 𝒜 x y) z = superMul 𝒜 x (superMul 𝒜 y z) := by
  simp only [superMul, map_sub, map_nsmul, proj_one_mul, proj_one_proj_one]
  noncomm_ring

theorem one_superMul (x : A) : superMul 𝒜 1 x = x := by
  rw [superMul, proj_one_one, mul_zero, smul_zero, sub_zero, mul_one]

theorem superMul_one (x : A) : superMul 𝒜 x 1 = x := by
  rw [superMul, proj_one_one, zero_mul, smul_zero, sub_zero, one_mul]

theorem zero_superMul (x : A) : superMul 𝒜 0 x = 0 := by
  rw [superMul, map_zero, mul_zero, mul_zero, smul_zero, sub_zero]

theorem superMul_zero (x : A) : superMul 𝒜 x 0 = 0 := by
  rw [superMul, map_zero, zero_mul, zero_mul, smul_zero, sub_zero]

theorem superMul_add (x y z : A) :
    superMul 𝒜 x (y + z) = superMul 𝒜 x y + superMul 𝒜 x z := by
  simp only [superMul, map_add, add_mul, smul_add]
  abel

theorem add_superMul (x y z : A) :
    superMul 𝒜 (x + y) z = superMul 𝒜 x z + superMul 𝒜 y z := by
  simp only [superMul, map_add, mul_add, smul_add]
  abel

theorem smul_superMul (r : k) (x y : A) : superMul 𝒜 (r • x) y = r • superMul 𝒜 x y := by
  rw [superMul, superMul, map_smul, mul_smul_comm, mul_smul_comm, smul_sub, smul_comm r (2 : ℕ)]

theorem superMul_smul (r : k) (x y : A) : superMul 𝒜 x (r • y) = r • superMul 𝒜 x y := by
  rw [superMul, superMul, map_smul, smul_mul_assoc, smul_mul_assoc, smul_sub,
    smul_comm r (2 : ℕ)]

theorem superMul_mem {i j : ZMod 2} {a b : A} (ha : a ∈ 𝒜 i) (hb : b ∈ 𝒜 j) :
    superMul 𝒜 a b ∈ 𝒜 (i + j) := by
  refine sub_mem (add_comm j i ▸ SetLike.GradedMul.mul_mem hb ha)
    (Submodule.smul_of_tower_mem _ _ ?_)
  rw [proj_of_mem 𝒜 ha, proj_of_mem 𝒜 hb]
  split_ifs with h1 h2
  · subst h1 h2
    exact SetLike.GradedMul.mul_mem hb ha
  all_goals simp

/-- The opposite of the `ℤ/2`-graded algebra `A`: the same module, with the product `(-1)^(i j) b a`
for elements `a` and `b` of degrees `i` and `j`. -/
def SuperOpposite (_𝒜 : ZMod 2 → Submodule k A) : Type v := A

namespace SuperOpposite

noncomputable instance instRing : Ring (SuperOpposite 𝒜) :=
  { (inferInstanceAs (AddCommGroup A) : AddCommGroup (SuperOpposite 𝒜)) with
    mul := superMul (A := A) 𝒜
    one := (1 : A)
    mul_assoc := superMul_assoc (A := A) 𝒜
    one_mul := one_superMul (A := A) 𝒜
    mul_one := superMul_one (A := A) 𝒜
    zero_mul := zero_superMul (A := A) 𝒜
    mul_zero := superMul_zero (A := A) 𝒜
    left_distrib := superMul_add (A := A) 𝒜
    right_distrib := add_superMul (A := A) 𝒜 }

noncomputable instance instAlgebra : Algebra k (SuperOpposite 𝒜) :=
  letI : Module k (SuperOpposite 𝒜) := inferInstanceAs (Module k A)
  Algebra.ofModule (smul_superMul (A := A) 𝒜) (superMul_smul (A := A) 𝒜)

/-- The grading of the opposite algebra, which is that of `A`. -/
def grading (i : ZMod 2) : Submodule k (SuperOpposite 𝒜) where
  carrier := (𝒜 i : Set A)
  add_mem' := (𝒜 i).add_mem
  zero_mem' := (𝒜 i).zero_mem
  smul_mem' c _ hx := (𝒜 i).smul_mem c hx

instance instGradedMonoid : SetLike.GradedMonoid (grading 𝒜) where
  one_mem := (SetLike.GradedOne.one_mem (A := 𝒜) : (1 : A) ∈ 𝒜 0)
  mul_mem := fun _ _ _ _ ha hb => superMul_mem (A := A) 𝒜 ha hb

theorem isInternal_grading : DirectSum.IsInternal (grading 𝒜) :=
  DirectSum.Decomposition.isInternal 𝒜

noncomputable instance instGradedAlgebra : GradedAlgebra (grading 𝒜) :=
  { (inferInstance : SetLike.GradedMonoid (grading 𝒜)),
    (isInternal_grading 𝒜).chooseDecomposition with }

end SuperOpposite

end Algebra
