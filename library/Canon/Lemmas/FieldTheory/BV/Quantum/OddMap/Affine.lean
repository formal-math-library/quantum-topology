/-
Derivations of observables given by a constant field and an operator on fields.
-/
import Canon.Lemmas.FieldTheory.BV.Insertion.Leibniz
import Canon.Lemmas.FieldTheory.BV.Insertion.Separate
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.Derivative
import Canon.Lemmas.FieldTheory.BV.Quantum.OddMap.OddDerivation

/-!
# Affine derivations

A smooth field `g` and a proper map `A` of fields, both of one odd degree, form an affine vector
field on the space of fields.  It acts on the observables by a derivation: `g` is put in front of
the arguments and `A` in each of them.  The derivation commutes with the contraction with a kernel
that `A` annihilates.

## Main definitions

* `BVTheory.affineDerivation`, `BVTheory.IsOddAffineField`.

## Main results

* `BVTheory.IsOddAffineField.isOddDerivation`: it is a derivation.
* `BVTheory.IsOddAffineField.isInvariantContraction`: contractions with invariant kernels.
-/

open scoped Manifold ContDiff
open Set Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {a e f : ℤ} {g : M → Fin E.size → ℝ} {A : FieldOp E} {K : Kernel E 2}
  {X : Jet E} {m : ℕ}

/-- The derivation that the affine vector field `g + A` makes on sequences of coefficients. -/
def affineDerivation (g : M → Fin E.size → ℝ) (A : FieldOp E) : Jet E →ₗ[ℝ] Jet E where
  toFun X m := onSmooth fun w => X (1 + m) (insertField g (parity w)) + opDerivation A (X m) w
  map_add' X Y := funext fun m => funext fun w => by
    by_cases hw : IsSmoothKernel w
    · simp only [onSmooth_apply _ hw, Pi.add_apply, opDerivation, Finset.sum_add_distrib]
      ring
    · simp [onSmooth_of_not _ hw]
  map_smul' c X := funext fun m => funext fun w => by
    by_cases hw : IsSmoothKernel w
    · simp only [onSmooth_apply _ hw, Pi.smul_apply, smul_eq_mul, opDerivation, Finset.mul_sum,
        RingHom.id_apply, mul_add]
    · simp [onSmooth_of_not _ hw]

/-- The derivation on a smooth array. -/
theorem affineDerivation_apply (g : M → Fin E.size → ℝ) (A : FieldOp E) (X : Jet E)
    {w : Kernel E m} (hw : IsSmoothKernel w) : affineDerivation g A X m w =
      X (1 + m) (insertField g (parity w)) + opDerivation A (X m) w :=
  onSmooth_apply (fun w => X (1 + m) (insertField g (parity w)) + opDerivation A (X m) w) hw

/-- An affine vector field with a smooth field `g` and a proper map `A` of the odd degree `a`. -/
structure IsOddAffineField (a : ℤ) (g : M → Fin E.size → ℝ) (A : FieldOp E) : Prop
    extends IsOddFieldMap a A where
  contMDiff : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ g
  apply_eq_zero : ∀ z c, E.degree c ≠ a → g z c = 0
  projectField_eq : E.projectField g = g

/-- The parity twist of an array with a field in front. -/
theorem parity_insertField (hg : ∀ z c, E.degree c ≠ a → g z c = 0) (w : Kernel E m) :
    parity (insertField g w) = (-1 : ℝ) ^ a • insertField g (parity w) := by
  funext y α
  by_cases hα : E.degree (α (Fin.castAdd m 0)) = a
  · have hs : E.wordDegree α = a + E.wordDegree (α ∘ Fin.natAdd 1) := by
      rw [← hα]
      simp [FieldBundle.wordDegree, Fin.sum_univ_add]
    simp only [parity, insertField, Pi.smul_apply, smul_eq_mul, hs,
      zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    ring
  · simp [parity, insertField, hg _ _ hα]

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

namespace IsOddAffineField

variable (h : IsOddAffineField a g A)
include h

/-- The derivation as a sum of those of the field and of the map. -/
theorem affineDerivation_eq (hX : IsClassicalObservable univ f X) :
    affineDerivation g A X = coderivation a (constantField g) X + observableDerivation A X := by
  rw [coderivation_constantField h.contMDiff h.apply_eq_zero h.projectField_eq hX]
  funext m w
  by_cases hw : IsSmoothKernel w
  swap
  · simp [affineDerivation, fieldDerivative, observableDerivation, opDerivationSmooth,
      onSmooth_of_not _ hw, hw]
  have hg := isSmoothKernel_insertField h.contMDiff hw
  have hd := hX.isDistribution (1 + m)
  have hc := (hX.hasCompactSupportIn (1 + m)).isCompact_distSupport
  have h1 := (hX.isOfDegree (1 + m)).apply_parity hd hc hg
  rw [parity_insertField h.apply_eq_zero, hd.map_smul _ _ ((isAdmissible_iff hc).2
    (isSmoothKernel_insertField h.contMDiff hw.parity)), h.odd.neg_one_zpow] at h1
  have h2 : (-1 : ℝ) ^ (a * (f + a)) = -(-1 : ℝ) ^ f := by
    rw [show -(-1 : ℝ) ^ f = (-1 : ℝ) ^ (f + 1) by
      rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one, mul_neg_one]]
    obtain ⟨r, hr⟩ := h.odd
    refine neg_one_zpow_congr ?_
    rw [hr]
    push_cast
    rw [show (2 : ZMod 2) = 0 from rfl]
    ring
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h2, fieldDerivative, observableDerivation,
    onSmooth_apply _ hw, opDerivationSmooth_apply _ _ hw, affineDerivation_apply _ _ _ hw]
  linarith

/-- **An affine vector field of odd degree acts by a derivation.** -/
theorem isOddDerivation : IsOddDerivation a (affineDerivation g A) where
  odd := h.odd
  mem f X hX := by
    rw [h.affineDerivation_eq hX]
    have h1 := coderivation_mem (isInsertion_constantField h.contMDiff h.apply_eq_zero
      h.projectField_eq) exists_compact_constantField hX
    exact isClassicalObservable_of_coeff fun k =>
      Submodule.add_mem _ (h1.coeff k) ((h.mem hX).coeff k)
  map_mul f f' X Y hX hY := by
    have hi := isInsertion_constantField h.contMDiff h.apply_eq_zero h.projectField_eq
    have hY' := coderivation_mem hi exists_compact_constantField hY
    rw [h.affineDerivation_eq (observableMul_mem hX hY), h.affineDerivation_eq hX,
      h.affineDerivation_eq hY, coderivation_observableMul hi exists_compact_constantField hX hY,
      h.observableDerivation_observableMul hX hY, observableMul_add_left,
      hX.observableMul_add_right hY' (h.mem hY), negOnePow_smul_of_odd h.odd, smul_add]
    abel
  congr m X Y h1 h2 := onSmooth_congr fun w _ => by rw [h1, h2]

/-- The constant field commutes with every contraction. -/
theorem apply_insertKernel_insertField (hK : IsSmoothKernel K)
    (hKe : ∀ x α, E.wordDegree α ≠ e → K x α = 0) (hX : IsClassicalObservable univ f X)
    {w : Kernel E m} (hw : IsSmoothKernel w) :
    X (1 + (2 + m)) (insertField g (insertKernel K w)) =
      (-1 : ℝ) ^ e * X (2 + (1 + m)) (insertKernel K (insertField g w)) := by
  have hcast : ∀ {k l : ℕ} (hkl : k = l) (v : Kernel E k), X k v = X l (castKernel hkl v) := by
    rintro k _ rfl v
    rfl
  have hd := hX.isDistribution (2 + (1 + m))
  have hc := (hX.hasCompactSupportIn (2 + (1 + m))).isCompact_distSupport
  have hv := isSmoothKernel_insertField h.contMDiff (hK.insertKernel hw)
  rw [hcast (one_add_add_eq 2 m), ← (hX.isSymmetric _).apply_reindex hd hc (frontFlip 2 m)
    (hv.castKernel _), ← hd.map_smul _ _ ((isAdmissible_iff hc).2
      (hK.insertKernel (isSmoothKernel_insertField h.contMDiff hw)))]
  refine congrArg (X (2 + (1 + m))) (funext fun y => funext fun γ => ?_)
  obtain ⟨x, r₀, rfl⟩ : ∃ x r₀, y = Fin.append x r₀ :=
    ⟨_, _, (Fin.append_castAdd_natAdd (f := y)).symm⟩
  obtain ⟨α, r, rfl⟩ : ∃ α r, γ = Fin.append α r :=
    ⟨_, _, (Fin.append_castAdd_natAdd (f := γ)).symm⟩
  obtain ⟨z, w₀, rfl⟩ : ∃ z w₀, r₀ = Fin.append z w₀ :=
    ⟨_, _, (Fin.append_castAdd_natAdd (f := r₀)).symm⟩
  obtain ⟨c, ν, rfl⟩ : ∃ c ν, r = Fin.append c ν :=
    ⟨_, _, (Fin.append_castAdd_natAdd (f := r)).symm⟩
  rw [reindex_frontFlip_apply]
  simp only [Pi.smul_apply, smul_eq_mul, insertField, insertKernel, Function.comp_def,
    Fin.append_left, Fin.append_right,
    show E.wordDegree c = E.degree (c 0) by simp [FieldBundle.wordDegree]]
  by_cases hα : E.wordDegree α = e
  · by_cases hc0 : E.degree (c 0) = a
    · obtain ⟨r, hr⟩ := h.odd
      rw [hα, hc0, neg_one_zpow_congr (b := e) (by
        rw [hr]
        push_cast
        rw [show (2 : ZMod 2) = 0 from rfl]
        ring)]
      ring
    · simp [h.apply_eq_zero _ _ hc0]
  · simp [hKe _ _ hα]

/-- **The derivation commutes with the contraction** with a kernel that the map annihilates. -/
theorem isInvariantContraction (hK : IsSmoothKernel K)
    (hKe : ∀ x α, E.wordDegree α ≠ e → K x α = 0) (hAK : ∑ j, applyAt 1 A j K = 0) :
    IsInvariantContraction K (affineDerivation g A) := fun f X hX => by
  have h1 := h.observableContract_observableDerivation hK hKe hX
  funext m w
  by_cases hw : IsSmoothKernel w
  swap
  · simp [observableContract, affineDerivation, onSmooth_of_not _ hw]
  have h2 := congrFun (congrFun h1 m) w
  have h0 : X (2 + m) (insertKernel 0 w) = 0 :=
    (congrArg (X (2 + m)) (funext fun y => funext fun γ => zero_mul _)).trans
      (hX.isDistribution (2 + m)).map_zero
  have hg := h.apply_insertKernel_insertField hK hKe hX hw.parity
  have hd := hX.isDistribution (1 + (2 + m))
  have hc := (hX.hasCompactSupportIn (1 + (2 + m))).isCompact_distSupport
  have hp : insertField g (parity (insertKernel K w)) =
      (-1 : ℝ) ^ e • insertField g (insertKernel K (parity w)) := by
    rw [parity_insertKernel hKe]
    funext y γ
    simp only [insertField, Pi.smul_apply, smul_eq_mul]
    ring
  have hp' := congrArg (X (1 + (2 + m))) hp
  rw [hd.map_smul _ _ ((isAdmissible_iff hc).2 (isSmoothKernel_insertField h.contMDiff
    (hK.insertKernel hw.parity))), hg, ← mul_assoc, neg_one_zpow_sq, one_mul] at hp'
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hAK, observableContract, contract,
    observableDerivation, onSmooth_apply _ hw, h0, mul_zero, add_zero,
    opDerivationSmooth_apply _ _ (hK.insertKernel hw), opDerivationSmooth_apply _ _ hw] at h2
  simp only [observableContract, contract, onSmooth_apply _ hw,
    affineDerivation_apply _ _ _ (hK.insertKernel hw), affineDerivation_apply _ _ _ hw, hp',
    onSmooth_apply _ (isSmoothKernel_insertField h.contMDiff hw.parity), mul_add, h2]

end IsOddAffineField

end BVTheory
