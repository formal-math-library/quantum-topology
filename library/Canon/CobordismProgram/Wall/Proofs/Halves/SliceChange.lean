import Canon.CobordismGeneral.Slices.Proofs.Setting

/-!
# Changes of coefficients of sliced values

A linear automorphism of the coefficients of a sliced value that takes some last times to the old
ones gives an admissible value with these last times: its tangential parts are the combinations of
the old ones by the images of the basis vectors.  Shears along one coefficient, paired with a
vector, are such automorphisms; they change one entry of the last times.

## Main definitions

* `CobordismProgram.Walls.changeParts L e`: the tangential parts changed by a linear map.
* `CobordismProgram.Walls.shearAt a q s`: the automorphism changing the entry `a` by `s`.

## Main results

* `CobordismProgram.Walls.isAdmissible_changeParts`: changed values are admissible.
* `CobordismProgram.Walls.changeParts_shearMap`: the parts after a shear.
* `CobordismProgram.Walls.shearAt_apply_add_single`: it takes the new last times to the old.
-/

open Set HigherCat Canon.Bordism
open CobordismGeneral.Slices (LastTimes slicedType)

noncomputable section

namespace CobordismProgram.Walls

variable {n : ℕ}

/-- The tangential parts changed by a linear map of coefficients. -/
def changeParts (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ) (e : Fin (n + 1) → Ambient n)
    (j : Fin (n + 1)) : Ambient n :=
  ∑ i, L (Pi.single j 1) i • e i

/-- A combination of changed parts is the combination of the parts by the image. -/
theorem sum_smul_changeParts (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ)
    (e : Fin (n + 1) → Ambient n) (d : Fin (n + 1) → ℝ) :
    ∑ j, d j • changeParts L e j = ∑ i, L d i • e i := by
  simp only [changeParts, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_smul]
  refine congrArg (· • e i) ?_
  have h : L d = ∑ j, d j • L (Pi.single j 1) := by
    conv_lhs => rw [pi_eq_sum_univ d]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul]
    congr 2
    funext i
    rw [Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  simp [h, Finset.sum_apply]

/-- **An automorphism of coefficients that takes the new last times to the old keeps values
admissible.** -/
theorem isAdmissible_changeParts {W : Submodule ℝ (Ambient n)} {x : (slicedType n).Value}
    (hx : (slicedType n).IsAdmissible W x) (L : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] Fin (n + 1) → ℝ)
    (b : LastTimes n) (hb : L b.1 = x.2.1) :
    (slicedType n).IsAdmissible W (changeParts L.toLinearMap x.1, b) := by
  obtain ⟨hspan, hsum, hker⟩ := hx
  refine ⟨le_antisymm (Submodule.span_le.2 (range_subset_iff.2 fun j ↦ ?_)) ?_, ?_, fun d hd ↦ ?_⟩
  · rw [← hspan]
    change ∑ i, L (Pi.single j 1) i • x.1 i ∈ Submodule.span ℝ (range x.1)
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  · conv_lhs => rw [← hspan]
    refine Submodule.span_le.2 (range_subset_iff.2 fun i ↦ ?_)
    have e : x.1 i = ∑ j, (L.symm : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (Pi.single i 1) j •
        changeParts L.toLinearMap x.1 j := by
      rw [sum_smul_changeParts]
      simp [Pi.single_apply]
    rw [e]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j))
  · change ∑ j, b.1 j • changeParts L.toLinearMap x.1 j = 0
    rw [sum_smul_changeParts, LinearEquiv.coe_coe, hb]
    exact hsum
  · replace hd : ∑ j, d j • changeParts L.toLinearMap x.1 j = 0 := hd
    rw [sum_smul_changeParts] at hd
    obtain ⟨r, hr⟩ := hker _ hd
    refine ⟨r, L.injective ?_⟩
    rw [map_smul, hb]
    exact hr

/-- The shear that lowers the entry `a` by `r` times the pairing with `q`. -/
def shearMap (a : Fin (n + 1)) (q : Fin (n + 1) → ℝ) (r : ℝ) :
    (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ where
  toFun d := d - Pi.single a (r * (q ⬝ᵥ d))
  map_add' d d' := by
    rw [dotProduct_add, mul_add, Pi.single_add]
    abel
  map_smul' c d := by
    simp only [dotProduct_smul, smul_sub, RingHom.id_apply, ← Pi.single_smul, smul_eq_mul]
    congr 2
    ring

/-- The shears along one entry compose. -/
theorem shearMap_comp (a : Fin (n + 1)) (q : Fin (n + 1) → ℝ) (r r' : ℝ)
    (h : r + r' - r * r' * q a = 0) (d : Fin (n + 1) → ℝ) :
    shearMap a q r (shearMap a q r' d) = d := by
  change d - Pi.single a (r' * (q ⬝ᵥ d)) -
    Pi.single a (r * (q ⬝ᵥ (d - Pi.single a (r' * (q ⬝ᵥ d))))) = d
  rw [dotProduct_sub, dotProduct_single, sub_sub, ← Pi.single_add,
    show r' * (q ⬝ᵥ d) + r * (q ⬝ᵥ d - q a * (r' * (q ⬝ᵥ d))) = 0 by
      linear_combination (q ⬝ᵥ d) * h,
    Pi.single_zero, sub_zero]

/-- **The shear along the entry `a` by `s`**, for a vector `q` with `1 + s * q a` nonzero. -/
def shearAt (a : Fin (n + 1)) (q : Fin (n + 1) → ℝ) (s : ℝ) (h : 1 + s * q a ≠ 0) :
    (Fin (n + 1) → ℝ) ≃ₗ[ℝ] Fin (n + 1) → ℝ :=
  { shearMap a q (s / (1 + s * q a)) with
    invFun := shearMap a q (-s)
    left_inv := fun d ↦ shearMap_comp a q (-s) (s / (1 + s * q a)) (by field_simp; ring) d
    right_inv := fun d ↦ shearMap_comp a q (s / (1 + s * q a)) (-s) (by field_simp; ring) d }

/-- The shear takes last times raised at `a` by `s` to the last times, when `q` pairs to one with
them. -/
theorem shearAt_apply_add_single (a : Fin (n + 1)) (q : Fin (n + 1) → ℝ) (s : ℝ)
    (h : 1 + s * q a ≠ 0) (b : Fin (n + 1) → ℝ) (hq : q ⬝ᵥ b = 1) :
    shearAt a q s h (b + Pi.single a s) = b := by
  change b + Pi.single a s - Pi.single a (s / (1 + s * q a) * (q ⬝ᵥ (b + Pi.single a s))) = b
  rw [dotProduct_add, hq, dotProduct_single, mul_comm (q a), div_mul_cancel₀ _ h,
    add_sub_cancel_right]

/-- The parts after a shear. -/
theorem changeParts_shearMap (a : Fin (n + 1)) (q : Fin (n + 1) → ℝ) (r : ℝ)
    (e : Fin (n + 1) → Ambient n) (j : Fin (n + 1)) :
    changeParts (shearMap a q r) e j = e j - (r * q j) • e a := by
  change ∑ i, ((Pi.single j 1 : Fin (n + 1) → ℝ) -
    (Pi.single a (r * (q ⬝ᵥ Pi.single j 1)) : Fin (n + 1) → ℝ)) i • e i = _
  simp [sub_smul, Finset.sum_sub_distrib, Pi.single_apply, ite_smul]

end CobordismProgram.Walls
