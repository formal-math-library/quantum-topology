import Canon.Lemmas.CliffordAlgebra.Injective
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.CliffordAlgebra.Even
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Group.Submonoid.Units

/-!
# The even part of a complexified real Clifford algebra

For a real quadratic form `Q` the complexified Clifford algebra `ℂ ⊗[ℝ] Cl(Q)` has an even part,
the image of `ℂ ⊗[ℝ] Cl(Q)^ev`. This file shows that it is the fixed subalgebra of the
complexified grade involution `1 ⊗ α`, that a unit lying in it has an even inverse, that the maps
induced by isometries preserve it, that the complex scalars embed, and that a vector on which `Q`
does not vanish is a unit and is not even. It also shows that the images of two isometries with
orthogonal ranges commute as soon as one of the two elements is even.
-/

open scoped TensorProduct

namespace CliffordAlgebra

variable {M : Type*} [AddCommGroup M] [Module ℝ M] (Q : QuadraticForm ℝ M)

/-- The complex scalars embed into the complexified Clifford algebra: `z ⊗ 1 = w ⊗ 1` forces
`z = w`. -/
theorem complex_tmul_one_injective :
    Function.Injective fun z : ℂ => (z ⊗ₜ[ℝ] (1 : CliffordAlgebra Q) : ℂ ⊗[ℝ] CliffordAlgebra Q) :=
  letI : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  Algebra.TensorProduct.includeLeft_injective (R := ℝ) (S := ℝ) (A := ℂ)
    (algebraMap_injective_of_invertible_two Q)

/-- The complexified Clifford algebra is not the zero ring. -/
theorem complex_tensor_one_ne_zero : (1 : ℂ ⊗[ℝ] CliffordAlgebra Q) ≠ 0 := fun h =>
  one_ne_zero (complex_tmul_one_injective Q
    (show (1 : ℂ) ⊗ₜ[ℝ] (1 : CliffordAlgebra Q) = (0 : ℂ) ⊗ₜ[ℝ] (1 : CliffordAlgebra Q) by
      rw [TensorProduct.zero_tmul, ← Algebra.TensorProduct.one_def, h]))

/-- The complexified grade involution fixes the even part of the complexified Clifford
algebra. -/
theorem map_involute_eq_of_mem_range_even {x : ℂ ⊗[ℝ] CliffordAlgebra Q}
    (hx : x ∈ (Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (even Q).val).range) :
    Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (involute (Q := Q)) x = x := by
  obtain ⟨t, rfl⟩ := (AlgHom.mem_range _).1 hx
  clear hx
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul z m =>
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, Subalgebra.coe_val,
      involute_eq_of_mem_even ((even_toSubmodule Q) ▸ m.2 : (m : CliffordAlgebra Q) ∈ evenOdd Q 0),
      AlgHom.id_apply]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- The sum of an element of a Clifford algebra and its image under the grade involution is
even. -/
theorem add_involute_mem_even (m : CliffordAlgebra Q) : m + involute m ∈ even Q := by
  have htop : m ∈ evenOdd Q 0 ⊔ evenOdd Q 1 := (evenOdd_isCompl Q).sup_eq_top ▸ Submodule.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 htop
  have h : a + b + involute (a + b) = a + a := by
    rw [map_add, involute_eq_of_mem_even ha, involute_eq_of_mem_odd hb]; abel
  rw [h]
  exact (even Q).add_mem ((even_toSubmodule Q) ▸ ha : a ∈ Subalgebra.toSubmodule (even Q))
    ((even_toSubmodule Q) ▸ ha : a ∈ Subalgebra.toSubmodule (even Q))

/-- An element of the complexified Clifford algebra that the complexified grade involution fixes
lies in the even part. -/
theorem mem_range_even_of_map_involute_eq {x : ℂ ⊗[ℝ] CliffordAlgebra Q}
    (hx : Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (involute (Q := Q)) x = x) :
    x ∈ (Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (even Q).val).range := by
  have key : ∀ y : ℂ ⊗[ℝ] CliffordAlgebra Q,
      y + Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (involute (Q := Q)) y ∈
        (Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (even Q).val).range := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero, add_zero]; exact Subalgebra.zero_mem _
    | tmul z m =>
      refine (AlgHom.mem_range _).2 ⟨z ⊗ₜ[ℝ] ⟨m + involute m, add_involute_mem_even Q m⟩, ?_⟩
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, Subalgebra.coe_val,
        AlgHom.id_apply, TensorProduct.tmul_add]
    | add a b ha hb =>
      rw [map_add, add_add_add_comm]
      exact Subalgebra.add_mem _ ha hb
  have h2 : x = (2⁻¹ : ℂ) •
      (x + Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (involute (Q := Q)) x) := by
    rw [hx, ← two_smul ℂ x, smul_smul, inv_mul_cancel₀ (two_ne_zero' ℂ), one_smul]
  rw [h2]
  exact Subalgebra.smul_mem _ (key x) _

/-- The complexified map of Clifford algebras induced by an isometry of quadratic forms carries
the even part into the even part. -/
theorem map_mem_range_even {N : Type*} [AddCommGroup N] [Module ℝ N] {Q' : QuadraticForm ℝ N}
    (f : Q →qᵢ Q') {x : ℂ ⊗[ℝ] CliffordAlgebra Q}
    (hx : x ∈ (Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (even Q).val).range) :
    Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (map f) x ∈
      (Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (even Q').val).range := by
  refine mem_range_even_of_map_involute_eq Q' ?_
  have hcl : (involute.comp (map f) : CliffordAlgebra Q →ₐ[ℝ] CliffordAlgebra Q') =
      (map f).comp involute :=
    hom_ext (LinearMap.ext fun v => by
      simp only [AlgHom.comp_toLinearMap, LinearMap.coe_comp, AlgHom.coe_toLinearMap,
        Function.comp_apply, map_apply_ι, involute_ι, map_neg])
  have hnat : (Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (involute (Q := Q'))).comp
      (Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (map f)) =
      (Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (map f)).comp
        (Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (involute (Q := Q))) := by
    rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp, hcl]
  have h := AlgHom.congr_fun hnat x
  rw [AlgHom.comp_apply, AlgHom.comp_apply, map_involute_eq_of_mem_range_even Q hx] at h
  exact h

/-- A vector on which the form does not vanish is not in the even part of the complexified
Clifford algebra. -/
theorem one_tmul_ι_notMem_range_even {v : M} (hv : Q v ≠ 0) :
    (1 : ℂ) ⊗ₜ[ℝ] ι Q v ∉ (Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (even Q).val).range :=
  fun h => by
  have h1 := map_involute_eq_of_mem_range_even Q h
  rw [Algebra.TensorProduct.map_tmul, involute_ι, TensorProduct.tmul_neg, AlgHom.id_apply,
    neg_eq_iff_add_eq_zero, ← two_smul ℂ] at h1
  have h0 : (1 : ℂ) ⊗ₜ[ℝ] ι Q v = 0 := by
    have := congrArg (fun y => (2⁻¹ : ℂ) • y) h1
    simpa only [smul_smul, inv_mul_cancel₀ (two_ne_zero' ℂ), one_smul, smul_zero] using this
  have hsq : ((1 : ℂ) ⊗ₜ[ℝ] ι Q v) * ((1 : ℂ) ⊗ₜ[ℝ] ι Q v) =
      ((Q v : ℝ) : ℂ) ⊗ₜ[ℝ] (1 : CliffordAlgebra Q) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, ι_sq_scalar, one_mul, Algebra.algebraMap_eq_smul_one,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul', Complex.real_smul, mul_one]
  rw [h0, zero_mul] at hsq
  have hz : ((Q v : ℝ) : ℂ) = 0 := complex_tmul_one_injective Q
    (show ((Q v : ℝ) : ℂ) ⊗ₜ[ℝ] (1 : CliffordAlgebra Q) = (0 : ℂ) ⊗ₜ[ℝ] (1 : CliffordAlgebra Q) by
      rw [← hsq, TensorProduct.zero_tmul])
  exact hv (Complex.ofReal_eq_zero.1 hz)

/-- An elementary tensor `z ⊗ m` with `m` even lies in the even part of the complexified Clifford
algebra. -/
theorem tmul_mem_range_even (z : ℂ) {m : CliffordAlgebra Q} (hm : m ∈ even Q) :
    z ⊗ₜ[ℝ] m ∈ (Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (even Q).val).range :=
  (AlgHom.mem_range _).2 ⟨z ⊗ₜ[ℝ] ⟨m, hm⟩, by
    rw [Algebra.TensorProduct.map_tmul, Subalgebra.coe_val, AlgHom.id_apply]⟩

/-- A unit of the complexified Clifford algebra that lies in the even part has an even inverse:
it is a unit of the even part. -/
theorem mem_units_range_even_iff (x : (ℂ ⊗[ℝ] CliffordAlgebra Q)ˣ) :
    x ∈ ((Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (even Q).val).range).toSubmonoid.units ↔
      (x : ℂ ⊗[ℝ] CliffordAlgebra Q) ∈
        (Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (even Q).val).range := by
  refine ⟨fun h => ((Submonoid.mem_units_iff _ x).1 h).1, fun h =>
    (Submonoid.mem_units_iff _ x).2 ⟨h, ?_⟩⟩
  have h1 : Units.map ((Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (involute (Q := Q)) :
      ℂ ⊗[ℝ] CliffordAlgebra Q →ₐ[ℂ] ℂ ⊗[ℝ] CliffordAlgebra Q) :
      ℂ ⊗[ℝ] CliffordAlgebra Q →* ℂ ⊗[ℝ] CliffordAlgebra Q) x = x :=
    Units.ext (map_involute_eq_of_mem_range_even Q h)
  have h2 := congrArg (fun u : (ℂ ⊗[ℝ] CliffordAlgebra Q)ˣ => ((u⁻¹ : (ℂ ⊗[ℝ] CliffordAlgebra Q)ˣ) :
    ℂ ⊗[ℝ] CliffordAlgebra Q)) h1
  rw [← map_inv] at h2
  exact mem_range_even_of_map_involute_eq Q h2

/-- A non-zero complex scalar is a unit of the complexified Clifford algebra, with inverse the
inverse scalar. -/
theorem exists_unit_tmul_one (z : ℂ) (hz : z ≠ 0) :
    ∃ x : (ℂ ⊗[ℝ] CliffordAlgebra Q)ˣ, (x : ℂ ⊗[ℝ] CliffordAlgebra Q) = z ⊗ₜ 1 ∧
      ((x⁻¹ : (ℂ ⊗[ℝ] CliffordAlgebra Q)ˣ) : ℂ ⊗[ℝ] CliffordAlgebra Q) = z⁻¹ ⊗ₜ 1 :=
  ⟨⟨z ⊗ₜ 1, z⁻¹ ⊗ₜ 1, by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_inv_cancel₀ hz, mul_one,
        Algebra.TensorProduct.one_def], by
      rw [Algebra.TensorProduct.tmul_mul_tmul, inv_mul_cancel₀ hz, mul_one,
        Algebra.TensorProduct.one_def]⟩, rfl, rfl⟩

/-- A vector on which the form takes the value `-1` is a unit of the complexified Clifford
algebra, with inverse its negative. -/
theorem exists_unit_one_tmul_ι {v : M} (hv : Q v = -1) :
    ∃ x : (ℂ ⊗[ℝ] CliffordAlgebra Q)ˣ, (x : ℂ ⊗[ℝ] CliffordAlgebra Q) = 1 ⊗ₜ ι Q v ∧
      ((x⁻¹ : (ℂ ⊗[ℝ] CliffordAlgebra Q)ˣ) : ℂ ⊗[ℝ] CliffordAlgebra Q) = (-1 : ℂ) ⊗ₜ ι Q v := by
  have hsq : ι Q v * ι Q v = -1 := by rw [ι_sq_scalar, hv, map_neg, map_one]
  exact ⟨⟨1 ⊗ₜ ι Q v, (-1 : ℂ) ⊗ₜ ι Q v, by
      rw [Algebra.TensorProduct.tmul_mul_tmul, hsq, one_mul, TensorProduct.neg_tmul,
        TensorProduct.tmul_neg, neg_neg, Algebra.TensorProduct.one_def], by
      rw [Algebra.TensorProduct.tmul_mul_tmul, hsq, mul_one, TensorProduct.neg_tmul,
        TensorProduct.tmul_neg, neg_neg, Algebra.TensorProduct.one_def]⟩, rfl, rfl⟩

/-- A vector on which the form does not vanish is a unit of the complexified Clifford algebra. -/
theorem exists_unit_one_tmul_ι_of_ne_zero {v : M} (hv : Q v ≠ 0) :
    ∃ x : (ℂ ⊗[ℝ] CliffordAlgebra Q)ˣ, (x : ℂ ⊗[ℝ] CliffordAlgebra Q) = 1 ⊗ₜ ι Q v := by
  have hsq : ∀ a b : ℂ, a * b = ((Q v)⁻¹ : ℝ) → (a ⊗ₜ[ℝ] ι Q v) * (b ⊗ₜ[ℝ] ι Q v) =
      (1 : ℂ ⊗[ℝ] CliffordAlgebra Q) := fun a b hab => by
    rw [Algebra.TensorProduct.tmul_mul_tmul, ι_sq_scalar, Algebra.algebraMap_eq_smul_one,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul', Complex.real_smul, hab,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hv, Complex.ofReal_one,
      Algebra.TensorProduct.one_def]
  exact ⟨⟨1 ⊗ₜ ι Q v, (((Q v)⁻¹ : ℝ) : ℂ) ⊗ₜ ι Q v, hsq _ _ (one_mul _), hsq _ _ (mul_one _)⟩,
    rfl⟩

/-- The product of two vectors lies in the even part of the complexified Clifford algebra. -/
theorem one_tmul_ι_mul_ι_mem_range_even (u v : M) :
    (1 : ℂ) ⊗ₜ[ℝ] (ι Q u * ι Q v) ∈
      (Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (even Q).val).range :=
  tmul_mem_range_even Q 1 ((even_toSubmodule Q) ▸ ι_mul_ι_mem_evenOdd_zero Q u v :
    ι Q u * ι Q v ∈ Subalgebra.toSubmodule (even Q))

/-- Let `f` and `g` be isometries into one quadratic space whose images are orthogonal. The image
under `f` of an element fixed by the complexified grade involution commutes with the image under
`g` of every element of the complexified Clifford algebra. -/
theorem commute_map_of_polar_eq_zero {N P : Type*} [AddCommGroup N] [Module ℝ N]
    [AddCommGroup P] [Module ℝ P] {Q₁ : QuadraticForm ℝ N} {Q₂ : QuadraticForm ℝ P}
    (f : Q₁ →qᵢ Q) (g : Q₂ →qᵢ Q) (h : ∀ v w, QuadraticMap.polar Q (f v) (g w) = 0)
    {x : ℂ ⊗[ℝ] CliffordAlgebra Q₁}
    (hx : Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (involute (Q := Q₁)) x = x)
    (y : ℂ ⊗[ℝ] CliffordAlgebra Q₂) :
    Commute (Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (map f) x)
      (Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (map g) y) := by
  have hanti : ∀ v w, ι Q (f v) * ι Q (g w) = -(ι Q (g w) * ι Q (f v)) := fun v w => by
    rw [eq_neg_iff_add_eq_zero, ι_mul_ι_add_swap, h v w, map_zero]
  have hc : ∀ (c : CliffordAlgebra Q₁) (w : P),
      map f (involute c) * ι Q (g w) = ι Q (g w) * map f c := fun c w => by
    induction c using CliffordAlgebra.induction with
    | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes, Algebra.commutes]
    | ι v => rw [involute_ι, map_neg, map_apply_ι, neg_mul, hanti, neg_neg]
    | mul a b ha hb => rw [map_mul, map_mul, map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
    | add a b ha hb => rw [map_add, map_add, map_add, add_mul, mul_add, ha, hb]
  have hw : ∀ (t : ℂ ⊗[ℝ] CliffordAlgebra Q₁) (w : P),
      Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (map f)
        (Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (involute (Q := Q₁)) t) *
          ((1 : ℂ) ⊗ₜ[ℝ] ι Q (g w)) =
        ((1 : ℂ) ⊗ₜ[ℝ] ι Q (g w)) * Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (map f) t :=
    fun t w => by
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, zero_mul, mul_zero]
    | tmul a c =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hc]
    | add a b ha hb => rw [map_add, map_add, map_add, add_mul, mul_add, ha, hb]
  have hι : ∀ w : P, Commute (Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (map f) x)
      ((1 : ℂ) ⊗ₜ[ℝ] ι Q (g w)) := fun w => by
    have := hw x w
    rwa [hx] at this
  have hcl : ∀ d : CliffordAlgebra Q₂,
      Commute (Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (map f) x)
        ((1 : ℂ) ⊗ₜ[ℝ] map g d) := fun d => by
    induction d using CliffordAlgebra.induction with
    | algebraMap r =>
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
        ← Algebra.TensorProduct.one_def]
      exact (Commute.one_right _).smul_right r
    | ι w =>
      rw [map_apply_ι]
      exact hι w
    | mul a b ha hb =>
      rw [map_mul, ← one_mul (1 : ℂ), ← Algebra.TensorProduct.tmul_mul_tmul]
      exact ha.mul_right hb
    | add a b ha hb =>
      rw [map_add, TensorProduct.tmul_add]
      exact ha.add_right hb
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Commute.zero_right _
  | tmul a d =>
    have ha : Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (map g) (a ⊗ₜ[ℝ] d) =
        a • ((1 : ℂ) ⊗ₜ[ℝ] map g d) := by
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, TensorProduct.smul_tmul', smul_eq_mul,
        mul_one]
    rw [ha]
    exact (hcl d).smul_right a
  | add a b ha hb =>
    rw [map_add]
    exact ha.add_right hb

end CliffordAlgebra
