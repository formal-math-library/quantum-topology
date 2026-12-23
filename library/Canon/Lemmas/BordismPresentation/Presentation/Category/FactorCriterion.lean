/-
A criterion for a multifusion category to be modular, factor by factor.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.FactorNumerics

/-!
# Modularity from the sums over pairs of simple objects

Let `C` be a braided multifusion category over an algebraically closed field with a ribbon
structure `θ`, and `s` a factor of the unit object, with dimensions `δ` and twists `ϑ`.

* `FactorScalars.nondegenerate_of_sum_twist_div`: if for some `κ ≠ 0` the sum over `i`, `j` of
  `δ i * δ j * ϑ i / ϑ j * dim Hom(i ⊗ j, l)` is `κ` at the class of `s` and zero elsewhere, then
  the S-matrix of `s` is non-degenerate.
* `FactorScalars.isMultimodular_of_sum_twist_div`: if this holds at every factor, then `C` is
  modular and `κ` is the product of the two Gauss sums of the factor.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module TensorCat

namespace BordismPresentation

namespace FactorScalars

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsMultifusion k C]
  [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]
  (θ : 𝟭 C ≅ 𝟭 C) (hθ : IsRibbon θ) (s : UnitFactor C)

include hθ in
/-- The weighted sums of pairings prescribed by the sums over pairs of simple objects. -/
theorem kirby_eq_of_sum_twist_div {κ : k}
    (hκ : ∀ l : SimpleClass C, ∑ i : SimpleClass C, ∑ j : SimpleClass C,
      dimAt k θ s i.out * dimAt k θ s j.out *
        (twistScalar k θ i.out * (twistScalar k θ j.out)⁻¹) *
        (finrank k (i.out ⊗ j.out ⟶ l.out) : k) = if l = unitClass s then κ else 0)
    (l : SimpleClass C) : kirby k θ s l = if l = unitClass s then κ else 0 := by
  have h := (sum_twist_div_eq k θ s hθ l).symm.trans (hκ l)
  split_ifs with hl
  · rw [if_pos hl, hl, twistScalar_unitClass k θ s hθ, one_mul] at h
    rwa [hl]
  · rw [if_neg hl] at h
    exact (mul_eq_zero.1 h).resolve_left (twistScalar_out_ne_zero k θ l)

include hθ in
/-- The products of the pairings with a simple object and with a dual simple object, summed over
the classes. -/
theorem sum_pairingAt_mul_pairingAt (κ : k)
    (hκ : ∀ l : SimpleClass C, kirby k θ s l = if l = unitClass s then κ else 0)
    (i : SimpleClass C) {l : SimpleClass C} (hl : l ∈ s.simples) :
    ∑ j : SimpleClass C, pairingAt k θ s j.out i.out * pairingAt k θ s j.out (l.outᘁ : C) =
      if i = l then κ else 0 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  calc ∑ j : SimpleClass C, pairingAt k θ s j.out i.out * pairingAt k θ s j.out (l.outᘁ : C)
      = ∑ j : SimpleClass C, (∑ w : SimpleClass C,
          (finrank k (w.out ⟶ i.out ⊗ (l.outᘁ : C)) : k) * pairingAt k θ s j.out w.out) *
            dimAt k θ s j.out := Finset.sum_congr rfl fun j _ => by
        rw [← pairingAt_mul k θ s hθ]
        exact congrArg (· * dimAt k θ s j.out) (scalar_sPairing_eq_sum k θ s j.out _)
    _ = ∑ w : SimpleClass C,
          (finrank k (w.out ⟶ i.out ⊗ (l.outᘁ : C)) : k) * kirby k θ s w := by
        simp only [kirby, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun j _ => by
          rw [pairingAt_symm k θ s w.out j.out]; ring
    _ = (finrank k (i.out ⟶ l.out) : k) * κ := by
        simp only [hκ, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        obtain ⟨e⟩ := (id hl : Nonempty ((s.subobject : C) ⊗ l.out ≅ l.out))
        obtain ⟨u⟩ := nonempty_unitClass_iso (C := C) s
        rw [← finrank_hom_tensor_eq_finrank_hom_tensor_rightDual k (unitClass s).out l.out
            (l.outᘁ : C) i.out,
          (Linear.homCongr k (Iso.refl i.out) (whiskerRightIso u l.out ≪≫ e)).finrank_eq]
    _ = _ := by
        have := IsLocallyFinite.hasKernels k C
        split_ifs with hil
        · subst hil
          have h1 : finrank k (End i.out) = 1 :=
            (LinearEquiv.ofBijective (Algebra.linearMap k (End i.out))
              (IsLocallyFinite.bijective_algebraMap_end k i.out)).finrank_eq.symm.trans
              (Module.finrank_self k)
          rw [show finrank k (i.out ⟶ i.out) = 1 from h1, Nat.cast_one, one_mul]
        · rw [finrank_hom_simple_simple_eq_zero_of_not_iso k fun e =>
            hil (SimpleClass.eq_of_nonempty_out_iso ⟨e⟩), Nat.cast_zero, zero_mul]

include hθ in
/-- A factor for which the sum over pairs of simple objects, twisted by one twist and one inverse
twist, is concentrated at the unit of the factor has a non-degenerate S-matrix. -/
theorem nondegenerate_of_sum_twist_div {κ : k} (hκ0 : κ ≠ 0)
    (hκ : ∀ l : SimpleClass C, ∑ i : SimpleClass C, ∑ j : SimpleClass C,
      dimAt k θ s i.out * dimAt k θ s j.out *
        (twistScalar k θ i.out * (twistScalar k θ j.out)⁻¹) *
        (finrank k (i.out ⊗ j.out ⟶ l.out) : k) = if l = unitClass s then κ else 0) :
    ∃ _ : Finite s.simples, (s.sMatrix k θ).Nondegenerate := by
  classical
  have hK := kirby_eq_of_sum_twist_div k θ hθ s hκ
  have key : ∀ v : s.simples → k, Matrix.vecMul v (s.sMatrix k θ) = 0 → v = 0 := by
    intro v hv
    funext ⟨l, hl⟩
    have h1 : ∀ j : SimpleClass C,
        ∑ i : s.simples, v i * pairingAt k θ s j.out i.1.out = 0 := fun j => by
      by_cases hj : j ∈ s.simples
      · refine (Finset.sum_congr rfl fun i _ => ?_).trans (congrFun hv ⟨j, hj⟩)
        rw [pairingAt_symm]
        rfl
      · simp [pairingAt_eq_zero_of_not_mem k θ s hj]
    have h2 : ∑ i : s.simples, v i * (if i.1 = l then κ else 0) = 0 := by
      simp only [← sum_pairingAt_mul_pairingAt k θ hθ s κ hK _ hl, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [← mul_assoc, ← Finset.sum_mul, h1 j, zero_mul]
    rw [Finset.sum_eq_single ⟨l, hl⟩ (fun i _ hi => by
      rw [if_neg fun h => hi (Subtype.ext h), mul_zero]) (by simp), if_pos rfl] at h2
    exact (mul_eq_zero.1 h2).resolve_right hκ0
  refine ⟨inferInstance, Matrix.separatingLeft_iff_forall_vecMul_eq_zero.2 key,
    Matrix.separatingRight_iff_forall_mulVec_eq_zero.2 fun v hv => key v ?_⟩
  rw [← Matrix.mulVec_transpose,
    show (s.sMatrix k θ).transpose = s.sMatrix k θ from
      Matrix.ext fun a b => pairingAt_symm k θ s b.1.out a.1.out]
  exact hv

include hθ in
/-- A ribbon multifusion category in which, on every factor, the sum over pairs of simple objects
is non-zero at the unit of the factor and vanishes elsewhere is modular, and that value is the
product of the two Gauss sums of the factor. -/
theorem isMultimodular_of_sum_twist_div (κ : UnitFactor C → k) (h0 : ∀ s, κ s ≠ 0)
    (hκ : ∀ (s : UnitFactor C) (l : SimpleClass C), ∑ i : SimpleClass C, ∑ j : SimpleClass C,
      dimAt k θ s i.out * dimAt k θ s j.out *
        (twistScalar k θ i.out * (twistScalar k θ j.out)⁻¹) *
        (finrank k (i.out ⊗ j.out ⟶ l.out) : k) = if l = unitClass s then κ s else 0) :
    IsMultimodular k θ ∧
      ∀ s : UnitFactor C, s.gaussSum k θ 1 * s.gaussSum k θ (-1) = κ s := by
  have hnd := fun s : UnitFactor C => nondegenerate_of_sum_twist_div k θ hθ s (h0 s) (hκ s)
  refine ⟨⟨inferInstance, hθ, fun s => ⟨?_, hnd s⟩⟩, fun s => ?_⟩
  · have := s.simple
    exact IsLocallyFinite.bijective_algebraMap_end k _
  · have h1 := kirby_eq k θ s hθ (hnd s) (unitClass s)
    rwa [kirby_eq_of_sum_twist_div k θ hθ s (hκ s), if_pos rfl, if_pos rfl,
      ← gauss_mul_gauss k θ s hθ (hnd s), eq_comm] at h1

end FactorScalars

end BordismPresentation
