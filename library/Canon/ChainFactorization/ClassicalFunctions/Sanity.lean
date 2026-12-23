/-
Tests for the coordinate ring of a connected reductive group.
-/
import Canon.ChainFactorization.ClassicalFunctions
import Canon.Lemmas.FurtherNotions.SpecialLinearTwo.Equivalence
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Tests for `O(G)`

* coefficients multiply by tensor product, their counit is `φ v` and their coproduct is that of
  matrix coefficients; products differentiate by the Leibniz rules of first and second order;
* for a torus `O(T)` has as basis the group-like characters of the weight lattice, which multiply
  as the weights add; the half-integral character is not in it;
* for `SL₂` the functions are the polynomials in the entries of the defining representation, with
  the one relation `a d - b c = 1`; `b ^ 2` has second derivative `2` along `e`; the coproduct of
  `b` takes the value `-1` on `e ⊗ h`, that is `b` at the product `e h` in this order, and the
  antipode takes `b` to a function with value `-1` at `e`.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct WithConv

namespace ChainFactorization.ClassicalFunctions

open QuantumGroup QuantumGroup.ReductiveDatum QuantumGroup.ReductiveDatum.envelopingAlgebra

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}

/-- The functional of a function on `G`. -/
abbrev valueAt (f : ClassicalFunctions G) (a : G.envelopingAlgebra ℂ) : ℂ :=
  Hopf.DualSubalgebra.val (Hopf.FDRep.coeffSubalgebra (isGroupRep G)) f a

theorem valueAt_ext {f f' : ClassicalFunctions G} (h : ∀ a, valueAt f a = valueAt f' a) : f = f' :=
  Hopf.DualSubalgebra.val_injective _ (LinearMap.ext h)

theorem valueAt_coeff (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (v : V.V)
    (φ : Module.Dual ℂ V.V) (a : G.envelopingAlgebra ℂ) :
    valueAt (coeff V v φ) a = φ (V.ρ a v) :=
  rfl

theorem valueAt_sub (f f' : ClassicalFunctions G) (a : G.envelopingAlgebra ℂ) :
    valueAt (f - f') a = valueAt f a - valueAt f' a :=
  LinearMap.congr_fun (map_sub (Hopf.DualSubalgebra.val
    (Hopf.FDRep.coeffSubalgebra (isGroupRep G))) f f') a

/-- The product of two coefficients is the coefficient of the tensor product. -/
theorem coeff_mul (V W : ClassicalRep G ℂ) [Module.Finite ℂ V.V] [Module.Finite ℂ W.V]
    [Module.Finite ℂ (V ⊗ W : ClassicalRep G ℂ).V]
    (v : V.V) (φ : Module.Dual ℂ V.V) (w : W.V) (ψ : Module.Dual ℂ W.V) :
    coeff V v φ * coeff W w ψ =
      coeff (V ⊗ W) (v ⊗ₜ[ℂ] w) (TensorProduct.dualDistrib ℂ V.V W.V (φ ⊗ₜ[ℂ] ψ)) :=
  Subtype.ext (Hopf.FDRep.toConv_coeff_mul_toConv_coeff
    ({ V := V.V, ρ := V.ρ } : Hopf.FDRep ℂ (G.envelopingAlgebra ℂ))
    ({ V := W.V, ρ := W.ρ } : Hopf.FDRep ℂ (G.envelopingAlgebra ℂ)) v φ w ψ)

/-- The counit, the value at the identity, of a coefficient is `φ v`. -/
theorem counit_coeff (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (v : V.V)
    (φ : Module.Dual ℂ V.V) : Coalgebra.counit (R := ℂ) (coeff V v φ) = φ v := by
  change φ (V.ρ 1 v) = φ v
  rw [map_one]
  rfl

/-- The coproduct of a coefficient: the entries of a product of matrices. -/
theorem comul_coeff (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (v : V.V)
    (φ : Module.Dual ℂ V.V) :
    Coalgebra.comul (R := ℂ) (coeff V v φ) =
      ∑ i, coeff V (Module.finBasis ℂ V.V i) φ ⊗ₜ[ℂ]
        coeff V v ((Module.finBasis ℂ V.V).coord i) := by
  refine Hopf.DualSubalgebra.comul_eq
    (Hopf.FDRep.isClosed_coeffSubalgebra (isGroupRep_dual G)) fun x y => ?_
  refine (LinearMap.congr_fun (map_sum (Hopf.DualSubalgebra.tensor
    (Hopf.FDRep.coeffSubalgebra (isGroupRep G))) _ _) _).trans ?_
  rw [LinearMap.sum_apply]
  exact (Hopf.FDRep.coeff_mul_eq_sum
    ({ V := V.V, ρ := V.ρ } : Hopf.FDRep ℂ (G.envelopingAlgebra ℂ)) v φ x y).symm

/-- The antipode of a coefficient is its composite with the antipode of `U(𝔤)`. -/
theorem valueAt_antipode_coeff (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (v : V.V)
    (φ : Module.Dual ℂ V.V) (a : G.envelopingAlgebra ℂ) :
    valueAt (HopfAlgebra.antipode ℂ (coeff V v φ)) a = φ (V.ρ (HopfAlgebra.antipode ℂ a) v) :=
  Hopf.DualSubalgebra.val_antipode (Hopf.FDRep.isClosed_coeffSubalgebra (isGroupRep_dual G)) _ a

/-- At an element of `𝔤` a product of functions differentiates by the Leibniz rule: the product
is pointwise. -/
theorem commRing_mul_valueAt_ι (f f' : ClassicalFunctions G) (x : G.lieAlgebra ℂ) :
    valueAt ((commRing G).mul f f') (ι G ℂ x) =
      valueAt f (ι G ℂ x) * valueAt f' 1 + valueAt f 1 * valueAt f' (ι G ℂ x) := by
  refine (Hopf.DualSubalgebra.val_mul f f' (ι G ℂ x)).trans ?_
  rw [comul_ι]
  simp [valueAt]

/-- The coproduct of a product of two primitive elements. -/
theorem comul_mul_of_primitive {k A : Type*} [CommRing k] [Ring A] [Bialgebra k A] {x y : A}
    (hx : Coalgebra.comul (R := k) x = x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] x)
    (hy : Coalgebra.comul (R := k) y = y ⊗ₜ[k] 1 + 1 ⊗ₜ[k] y) :
    Coalgebra.comul (R := k) (x * y) =
      (x * y) ⊗ₜ[k] 1 + x ⊗ₜ[k] y + y ⊗ₜ[k] x + 1 ⊗ₜ[k] (x * y) := by
  rw [Bialgebra.comul_mul, hx, hy]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  abel

/-- At a product of two elements of `𝔤` a product of functions differentiates by the Leibniz rule
for second derivatives. -/
theorem commRing_mul_valueAt_ι_mul_ι (f f' : ClassicalFunctions G) (x y : G.lieAlgebra ℂ) :
    valueAt ((commRing G).mul f f') (ι G ℂ x * ι G ℂ y) =
      valueAt f (ι G ℂ x * ι G ℂ y) * valueAt f' 1 +
        valueAt f (ι G ℂ x) * valueAt f' (ι G ℂ y) + valueAt f (ι G ℂ y) * valueAt f' (ι G ℂ x) +
          valueAt f 1 * valueAt f' (ι G ℂ x * ι G ℂ y) := by
  refine (Hopf.DualSubalgebra.val_mul f f' _).trans ?_
  rw [comul_mul_of_primitive (comul_ι G ℂ x) (comul_ι G ℂ y)]
  simp [valueAt]

/-- The counit of the Hopf structure is the value at the identity, and its coproduct pairs with
two elements of `U(𝔤)` as the function does with their product. -/
theorem hopfAlgebra_counit_comul (f : ClassicalFunctions G) :
    (hopfAlgebra G).counit f = valueAt f 1 ∧ ∀ x y : G.envelopingAlgebra ℂ,
      Hopf.DualSubalgebra.tensor (Hopf.FDRep.coeffSubalgebra (isGroupRep G))
        ((hopfAlgebra G).comul f) (x ⊗ₜ[ℂ] y) = valueAt f (x * y) :=
  ⟨rfl, fun x y => Hopf.DualSubalgebra.tensor_comul
    (Hopf.FDRep.isClosed_coeffSubalgebra (isGroupRep_dual G)) f x y⟩

section Torus

instance finite_torusChar (x : Λ) : Module.Finite ℂ (ClassicalRep.torusChar ℂ x).V :=
  inferInstanceAs (Module.Finite ℂ ℂ)

/-- The basis vector of a character. -/
abbrev unitVec (x : Λ) : (ClassicalRep.torusChar ℂ x).V := (1 : ℂ)

/-- The coordinate of a character. -/
abbrev unitForm (x : Λ) : Module.Dual ℂ (ClassicalRep.torusChar ℂ x).V :=
  (LinearMap.id : ℂ →ₗ[ℂ] ℂ)

/-- The character of weight `x` of a torus, as a function on it. -/
abbrev char (x : Λ) : ClassicalFunctions (torus Λ) :=
  coeff (ClassicalRep.torusChar ℂ x) (unitVec x) (unitForm x)

/-- The character of a one-dimensional representation as an algebra map. -/
def charHom (c : (Λ →+ ℤ) →+ ℂ) : (torus Λ).envelopingAlgebra ℂ →ₐ[ℂ] ℂ :=
  AlgHom.ofLinearMap ((LinearMap.applyₗ (1 : ℂ)).comp (torusRep ℂ c).toLinearMap)
    (by simp)
    (fun a b => by
      have h : ∀ (f : Module.End ℂ ℂ) (z : ℂ), f z = z * f 1 := fun f z => by
        rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.applyₗ_apply_apply,
        map_mul, Module.End.mul_apply]
      rw [h (torusRep ℂ c a), mul_comm])

theorem valueAt_char (x : Λ) (a : (torus Λ).envelopingAlgebra ℂ) :
    valueAt (char x) a = charHom ((Int.castAddHom ℂ).comp (AddMonoidHom.eval x)) a :=
  rfl

theorem charHom_h (c : (Λ →+ ℤ) →+ ℂ) (μ : Λ →+ ℤ) :
    charHom c (ι (torus Λ) ℂ (lieAlgebra.h (torus Λ) ℂ μ)) = c μ :=
  (torusRep_h ℂ c μ 1).trans (mul_one _)

/-- In a representation of a torus a weight vector is moved only by the character of its
weight. -/
theorem apply_of_mem_weightSpace {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : (torus Λ).envelopingAlgebra ℂ →ₐ[ℂ] Module.End ℂ V) {x : Λ} {v : V}
    (hv : v ∈ weightSpace (torus Λ) ℂ ρ x) (a : (torus Λ).envelopingAlgebra ℂ) :
    ρ a v = valueAt (char x) a • v := by
  rw [valueAt_char]
  set c := charHom ((Int.castAddHom ℂ).comp (AddMonoidHom.eval x)) with hc
  let S : Subalgebra ℂ ((torus Λ).envelopingAlgebra ℂ) :=
    { carrier := {a | ρ a v = c a • v}
      mul_mem' := fun {a b} (ha : ρ a v = _) (hb : ρ b v = _) => by
        change ρ (a * b) v = c (a * b) • v
        rw [map_mul, Module.End.mul_apply, hb, map_smul, ha, map_mul, smul_smul, mul_comm]
      add_mem' := fun {a b} (ha : ρ a v = _) (hb : ρ b v = _) => by
        change ρ (a + b) v = c (a + b) • v
        rw [map_add, LinearMap.add_apply, ha, hb, map_add, add_smul]
      algebraMap_mem' := fun r => by
        change ρ (algebraMap ℂ _ r) v = c (algebraMap ℂ _ r) • v
        rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply]
        rfl }
  let L : LieSubalgebra ℂ ((torus Λ).lieAlgebra ℂ) :=
    { carrier := {y | ι (torus Λ) ℂ y ∈ S}
      add_mem' := fun {y z} hy hz => by
        change ιLinear (torus Λ) ℂ (y + z) ∈ S
        rw [map_add]
        exact S.add_mem hy hz
      zero_mem' := by
        change ιLinear (torus Λ) ℂ 0 ∈ S
        rw [map_zero]
        exact S.zero_mem
      smul_mem' := fun r y hy => by
        change ιLinear (torus Λ) ℂ (r • y) ∈ S
        rw [map_smul]
        exact S.smul_mem hy r
      lie_mem' := fun {y z} hy hz => by
        change ι (torus Λ) ℂ ⁅y, z⁆ ∈ S
        rw [ι_lie]
        exact S.sub_mem (S.mul_mem hy hz) (S.mul_mem hz hy) }
  have hle : Algebra.adjoin ℂ
      (LinearMap.range (ιLinear (torus Λ) ℂ) : Set ((torus Λ).envelopingAlgebra ℂ)) ≤ S :=
    Algebra.adjoin_le (by
      rintro _ ⟨y, rfl⟩
      refine lieAlgebra.mem_of_generators (torus Λ) ℂ L (fun μ => ?_) (fun i => i.elim0)
        (fun i => i.elim0) y
      change ρ (ι (torus Λ) ℂ (lieAlgebra.h (torus Λ) ℂ μ)) v = _
      rw [mem_weightSpace.1 hv μ, hc, charHom_h]
      rfl)
  rw [adjoin_range_ιLinear] at hle
  exact hle Algebra.mem_top

theorem charHom_injective :
    Function.Injective fun x : Λ => charHom ((Int.castAddHom ℂ).comp (AddMonoidHom.eval x)) := by
  intro x y h
  refine (Module.Free.chooseBasis ℤ Λ).ext_elem fun j => ?_
  have h' := DFunLike.congr_fun h (ι (torus Λ) ℂ (lieAlgebra.h (torus Λ) ℂ
    ((Module.Free.chooseBasis ℤ Λ).coord j).toAddMonoidHom))
  rw [charHom_h, charHom_h] at h'
  exact Int.cast_injective h'

/-- The characters are linearly independent functions. -/
theorem linearIndependent_char : LinearIndependent ℂ (char : Λ → ClassicalFunctions (torus Λ)) := by
  have h := (linearIndependent_algHom_toLinearMap ℂ ((torus Λ).envelopingAlgebra ℂ) ℂ).comp _
    (charHom_injective (Λ := Λ))
  have h' : LinearIndependent ℂ (M := Hopf.FDRep.coeffSubalgebra (isGroupRep (torus Λ)))
      (char : Λ → ClassicalFunctions (torus Λ)) :=
    LinearIndependent.of_comp (Hopf.DualSubalgebra.val _) h
  exact h'

/-- The characters span `O(T)`. -/
theorem span_char : Submodule.span ℂ (Set.range (char : Λ → ClassicalFunctions (torus Λ))) = ⊤ := by
  let c : Λ → Hopf.FDRep.coeffSubalgebra (isGroupRep (torus Λ)) := fun x => char x
  suffices hc : Submodule.span ℂ (Set.range c) = ⊤ from hc
  refine eq_top_iff.2 fun f _ => ?_
  obtain ⟨f, hf⟩ := f
  have hf' : f ∈ Hopf.FDRep.coeffSpan (isGroupRep (torus Λ)) := hf
  suffices h : ∀ (M : Hopf.FDRep ℂ ((torus Λ).envelopingAlgebra ℂ)), isGroupRep (torus Λ) M →
      ∀ (v : M.V) (φ : Module.Dual ℂ M.V), toConv (M.coeff v φ) ∈
        Submodule.span ℂ (Set.range fun x : Λ => (c x).1) by
    have hmem : f ∈ Submodule.span ℂ (Set.range fun x : Λ => (c x).1) :=
      Submodule.span_le.2 (by rintro _ ⟨M, hM, v, φ, rfl⟩; exact h M hM v φ) hf'
    have hr : Set.range (fun x : Λ => (c x).1) =
        Subtype.val '' Set.range c := by
      rw [← Set.range_comp]
      rfl
    rw [hr] at hmem
    replace hmem : f ∈ Submodule.map
        (Hopf.FDRep.coeffSubalgebra (isGroupRep (torus Λ))).val.toLinearMap
        (Submodule.span ℂ (Set.range c)) := by
      rw [Submodule.map_span]
      exact hmem
    obtain ⟨y, hy, hy'⟩ := hmem
    rwa [← (Subtype.ext hy' : y = ⟨f, hf⟩)]
  intro M hM v φ
  have hv : v ∈ ⨆ x, weightSpace (torus Λ) ℂ M.ρ x := hM.symm ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem x v hv =>
    have h : toConv (M.coeff v φ) = φ v • (c x).1 :=
      WithConv.ext (LinearMap.ext fun a => by
        change φ (M.ρ a v) = φ v * valueAt (char x) a
        rw [apply_of_mem_weightSpace M.ρ hv, map_smul, smul_eq_mul, mul_comm])
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  | zero =>
    rw [show toConv (M.coeff 0 φ) = 0 from
      WithConv.ext (LinearMap.ext fun a => by simp [Hopf.FDRep.coeff_apply])]
    exact Submodule.zero_mem _
  | add v w _ _ hv hw =>
    rw [show toConv (M.coeff (v + w) φ) = toConv (M.coeff v φ) + toConv (M.coeff w φ) from
      WithConv.ext (LinearMap.ext fun a => by simp [Hopf.FDRep.coeff_apply])]
    exact Submodule.add_mem _ hv hw

/-- The characters are group-like and multiply as the weights add. -/
theorem char_mul_and_grouplike (x y : Λ) :
    char x * char y = char (x + y) ∧ char (0 : Λ) = 1 ∧
      Coalgebra.comul (R := ℂ) (char x) = char x ⊗ₜ[ℂ] char x := by
  refine ⟨valueAt_ext fun a => ?_, valueAt_ext fun a => ?_, ?_⟩
  · have h1 : unitVec x ⊗ₜ[ℂ] unitVec y ∈ weightSpace (torus Λ) ℂ
        (Hopf.tensorRep (ClassicalRep.torusChar ℂ x).ρ (ClassicalRep.torusChar ℂ y).ρ) (x + y) := by
      refine mem_weightSpace.2 fun μ => ?_
      have hx : ∀ z : Λ, (ClassicalRep.torusChar ℂ z).ρ
          (ι (torus Λ) ℂ (lieAlgebra.h (torus Λ) ℂ μ)) (unitVec z) = (μ z : ℂ) • unitVec z :=
        fun z => torusRep_h ℂ _ μ 1
      rw [ClassicalRep.tensorRep_ι, hx, hx, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
        ← add_smul, map_add, Int.cast_add]
    have : Module.Finite ℂ (ClassicalRep.torusChar ℂ x ⊗ ClassicalRep.torusChar ℂ y :
        ClassicalRep (torus Λ) ℂ).V := inferInstanceAs
      (Module.Finite ℂ ((ClassicalRep.torusChar ℂ x).V ⊗[ℂ] (ClassicalRep.torusChar ℂ y).V))
    calc valueAt (char x * char y) a
        = TensorProduct.dualDistrib ℂ _ _ (unitForm x ⊗ₜ[ℂ] unitForm y)
            (Hopf.tensorRep (ClassicalRep.torusChar ℂ x).ρ (ClassicalRep.torusChar ℂ y).ρ a
              (unitVec x ⊗ₜ[ℂ] unitVec y)) := by
          rw [coeff_mul]
          rfl
      _ = valueAt (char (x + y)) a := by
          rw [apply_of_mem_weightSpace _ h1, map_smul, TensorProduct.dualDistrib_apply]
          exact (congrArg (valueAt (char (x + y)) a * ·) (one_mul (1 : ℂ))).trans (mul_one _)
  · let o : (ClassicalRep.trivial (torus Λ) ℂ).V := (1 : ℂ)
    have hρ : ∀ b, (ClassicalRep.trivial (torus Λ) ℂ).ρ b o = Coalgebra.counit (R := ℂ) b • o :=
      fun b => rfl
    have h0 : o ∈ weightSpace (torus Λ) ℂ (ClassicalRep.trivial (torus Λ) ℂ).ρ (0 : Λ) :=
      mem_weightSpace.2 fun μ => by rw [hρ, counit_ι, map_zero, Int.cast_zero]
    have h2 := apply_of_mem_weightSpace _ h0 a
    rw [hρ] at h2
    have h3 : Coalgebra.counit (R := ℂ) a * 1 = valueAt (char (0 : Λ)) a * 1 := h2
    rw [mul_one, mul_one] at h3
    exact h3.symm
  · refine Hopf.DualSubalgebra.comul_eq
      (Hopf.FDRep.isClosed_coeffSubalgebra (isGroupRep_dual (torus Λ))) fun a b => ?_
    exact (map_mul (charHom ((Int.castAddHom ℂ).comp (AddMonoidHom.eval x))) a b).symm

/-- The half-integral character of the Lie algebra of `GL₁` is not a function on `GL₁`. -/
theorem halfChar_notMem :
    toConv (charHom (AddMonoidHom.mk' (fun μ : ℤ →+ ℤ => (μ 1 : ℂ) / 2)
      fun μ ν => by simp [add_div])).toLinearMap ∉
      Hopf.FDRep.coeffSubalgebra (isGroupRep (torus ℤ)) := by
  set c := charHom (Λ := ℤ) (AddMonoidHom.mk' (fun μ : ℤ →+ ℤ => (μ 1 : ℂ) / 2)
    fun μ ν => by simp [add_div]) with hc
  intro hmem
  let e : ℤ → ((torus ℤ).envelopingAlgebra ℂ →ₐ[ℂ] ℂ) :=
    fun x => charHom ((Int.castAddHom ℂ).comp (AddMonoidHom.eval x))
  have hne : c ∉ Set.range e := by
    rintro ⟨x, hx⟩
    have h := DFunLike.congr_fun hx
      (ι (torus ℤ) ℂ (lieAlgebra.h (torus ℤ) ℂ (AddMonoidHom.id ℤ)))
    rw [hc, charHom_h, charHom_h] at h
    simp only [AddMonoidHom.coe_comp, Int.coe_castAddHom, Function.comp_apply,
      AddMonoidHom.eval_apply_apply, AddMonoidHom.id_apply, AddMonoidHom.mk'_apply,
      Int.cast_one] at h
    have h2 : ((2 * x : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by push_cast; rw [h]; norm_num
    have h3 := Int.cast_injective h2
    omega
  have h := (linearIndependent_algHom_toLinearMap ℂ ((torus ℤ).envelopingAlgebra ℂ)
    ℂ).notMem_span_image (s := Set.range e) hne
  apply h
  have hspan : (⟨_, hmem⟩ : ClassicalFunctions (torus ℤ)) ∈
      Submodule.span ℂ (Set.range (char : ℤ → _)) := span_char (Λ := ℤ) ▸ Submodule.mem_top
  have := Submodule.apply_mem_span_image_of_mem_span (Hopf.DualSubalgebra.val _) hspan
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨_, ⟨x, rfl⟩, rfl⟩

/-- Some character of `U(𝔱)` is not a function on the one-dimensional torus. -/
theorem exists_algHom_notMem :
    ∃ χ : (torus ℤ).envelopingAlgebra ℂ →ₐ[ℂ] ℂ,
      toConv χ.toLinearMap ∉ Hopf.FDRep.coeffSubalgebra (isGroupRep (torus ℤ)) :=
  ⟨_, halfChar_notMem⟩

end Torus

section SL2

instance finite_sl2Std : Module.Finite ℂ (ClassicalRep.sl2Std ℂ).V :=
  inferInstanceAs (Module.Finite ℂ (Fin 2 → ℂ))

/-- The entries of the defining representation of `SL₂`. -/
abbrev sl2Entry (i j : Fin 2) : ClassicalFunctions sl2 :=
  coeff (ClassicalRep.sl2Std ℂ) (Pi.single j (1 : ℂ)) (LinearMap.proj i)

/-- The entries of the defining representation have determinant one. -/
theorem sl2_det : sl2Entry 0 0 * sl2Entry 1 1 - sl2Entry 0 1 * sl2Entry 1 0 = 1 :=
  Subtype.ext FurtherNotions.SpecialLinearTwo.det_stdForm

/-- The functions on `SL₂` are the polynomials in the entries of a matrix modulo `det = 1`, as a
Hopf algebra. -/
theorem sl2_bialgEquiv :
    ∃ e : HopfAlgebra.SpecialLinearFunctions ℂ 2 ≃ₐc[ℂ] ClassicalFunctions sl2,
      ∀ i j, e (HopfAlgebra.SpecialLinearFunctions.entry ℂ 2 i j) = sl2Entry i j :=
  FurtherNotions.SpecialLinearTwo.exists_bialgEquiv

/-- The entry above the diagonal vanishes at the identity but is not zero. -/
theorem sl2Entry_ne_algebraMap : ∀ c : ℂ, sl2Entry 0 1 ≠ algebraMap ℂ _ c := by
  intro c h
  have h1 := congrArg (fun f => valueAt f (ι sl2 ℂ (lieAlgebra.e sl2 ℂ 0))) h
  rw [show valueAt (sl2Entry 0 1) _ = _ from valueAt_coeff _ _ _ _] at h1
  rw [show valueAt (algebraMap ℂ (ClassicalFunctions sl2) c) _ = c * _ from
    Hopf.DualSubalgebra.val_algebraMap c _, counit_ι, mul_zero] at h1
  have he : (ClassicalRep.sl2Std ℂ).ρ (ι sl2 ℂ (lieAlgebra.e sl2 ℂ 0))
      (Pi.single (1 : Fin 2) (1 : ℂ)) = (Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) :=
    sl2StdRep_e_single_one ℂ 0
  rw [he] at h1
  change (Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) 0 = 0 at h1
  rw [Pi.single_eq_same] at h1
  exact one_ne_zero h1

/-- Value. The square of the entry above the diagonal has second derivative `2` along `e`, as
`t ^ 2` has on the matrices `exp (t e)`. -/
theorem sl2_mul_value :
    valueAt ((commRing sl2).mul (sl2Entry 0 1) (sl2Entry 0 1))
      (ι sl2 ℂ (lieAlgebra.e sl2 ℂ 0) * ι sl2 ℂ (lieAlgebra.e sl2 ℂ 0)) = 2 := by
  have h1 : valueAt (sl2Entry 0 1) 1 = 0 := by
    refine (valueAt_coeff (ClassicalRep.sl2Std ℂ) _ _ _).trans ?_
    rw [map_one]
    exact Pi.single_eq_of_ne (M := fun _ : Fin 2 => ℂ) (i := 1) (i' := 0) (by decide) 1
  have he : valueAt (sl2Entry 0 1) (ι sl2 ℂ (lieAlgebra.e sl2 ℂ 0)) = 1 :=
    (congrArg (fun v : Fin 2 → ℂ => v 0) (sl2StdRep_e_single_one ℂ 0)).trans
      (Pi.single_eq_same (M := fun _ : Fin 2 => ℂ) 0 1)
  rw [commRing_mul_valueAt_ι_mul_ι, h1, he]
  norm_num

/-- Value. The coproduct of the entry above the diagonal takes the value `-1` on `e ⊗ h`, the
entry at the product `e h`; at `h e` it would be `1`. -/
theorem sl2_comul_value :
    Hopf.DualSubalgebra.tensor (Hopf.FDRep.coeffSubalgebra (isGroupRep sl2))
      ((hopfAlgebra sl2).comul (sl2Entry 0 1))
      (ι sl2 ℂ (lieAlgebra.e sl2 ℂ 0) ⊗ₜ[ℂ]
        ι sl2 ℂ (lieAlgebra.h sl2 ℂ (AddMonoidHom.id ℤ))) = -1 := by
  refine ((hopfAlgebra_counit_comul (sl2Entry 0 1)).2 _ _).trans ?_
  change (LinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →ₗ[ℂ] ℂ)
    (sl2StdRep ℂ (ι sl2 ℂ (lieAlgebra.e sl2 ℂ 0) *
      ι sl2 ℂ (lieAlgebra.h sl2 ℂ (AddMonoidHom.id ℤ))) (Pi.single 1 1)) = -1
  rw [map_mul, Module.End.mul_apply, sl2StdRep_h_single_one, map_smul, sl2StdRep_e_single_one]
  simp

/-- Value. The antipode takes the entry above the diagonal to a function with value `-1` at
`e`. -/
theorem sl2_antipode_value :
    valueAt ((hopfAlgebra sl2).antipode (sl2Entry 0 1)) (ι sl2 ℂ (lieAlgebra.e sl2 ℂ 0)) = -1 := by
  refine (valueAt_antipode_coeff _ _ _ _).trans ?_
  rw [antipode_ι]
  change (LinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →ₗ[ℂ] ℂ)
    (sl2StdRep ℂ (-ι sl2 ℂ (lieAlgebra.e sl2 ℂ 0)) (Pi.single 1 1)) = -1
  rw [map_neg, LinearMap.neg_apply, sl2StdRep_e_single_one]
  simp

end SL2

end ChainFactorization.ClassicalFunctions

end
