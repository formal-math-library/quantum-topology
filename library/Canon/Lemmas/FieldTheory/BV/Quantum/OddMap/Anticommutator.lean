/-
The anticommutator of two affine derivations of odd degree.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.OddMap.Affine

/-!
# The anticommutator of two affine derivations

The derivations of the observables that two affine vector fields of odd degree make have an
anticommutator: it is minus the derivation of the affine vector field of even degree with the
anticommutator of the two maps and the sum of the values of each map on the constant field of the
other.

## Main results

* `BVTheory.IsOddFieldMap.opDerivationSmooth_anticomm`: the anticommutator for two maps.
* `BVTheory.IsOddAffineField.affineDerivation_anticomm`: for two affine vector fields.
* `BVTheory.IsOddAffineField.affineDerivation_anticomm_eq_zero`: vector fields that anticommute.
* `BVTheory.IsOddAffineField.observableDerivation_anticomm`: for a map and an affine vector field.
-/

open scoped Manifold ContDiff
open Set Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {a b f : ℤ} {g g' : M → Fin E.size → ℝ} {A B : FieldOp E} {X : Jet E}
  {m : ℕ}

/-- Scalars come out of an array with a field in front. -/
theorem insertField_smul (g : M → Fin E.size → ℝ) (c : ℝ) (w : Kernel E m) :
    insertField g (c • w) = c • insertField g w :=
  funext fun _ => funext fun _ => mul_left_comm _ _ _

/-- The zero field in front of an array gives zero. -/
theorem insertField_zero (w : Kernel E m) : insertField (0 : M → Fin E.size → ℝ) w = 0 :=
  funext fun _ => funext fun _ => zero_mul _

/-- A map in one of the last places of an array with a field in front. -/
theorem IsOddFieldMap.applyAt_natAdd_insertField (hA : IsOddFieldMap a A)
    (hg : ∀ z c, E.degree c ≠ b → g z c = 0) (i : Fin m) {w : Kernel E m} (hw : IsSmoothKernel w) :
    applyAt 1 A (Fin.natAdd 1 i) (insertField g w) =
      (-1 : ℝ) ^ b • insertField g (applyAt 1 A i w) := by
  funext x α
  have hslot : slotField (Fin.natAdd 1 i) x α (insertField g w) =
      g (x (Fin.castAdd m 0)) (α (Fin.castAdd m 0)) •
        slotField i (x ∘ Fin.natAdd 1) (α ∘ Fin.natAdd 1) w := by
    funext y c
    have hne : Fin.castAdd m 0 ≠ Fin.natAdd 1 i := fun h => by
      have := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    simp only [slotField, insertField, Pi.smul_apply, smul_eq_mul, Function.update_of_ne hne,
      Function.update_comp_eq_of_injective _ (Fin.natAdd_injective m 1)]
  rw [applyAt_eq, hslot, hA.isProperFieldMap.map_smul _ _ (hw.contMDiff_slotField i _ _)]
  simp only [Pi.smul_apply, smul_eq_mul, insertField, applyAt_eq, Function.comp_apply]
  by_cases h : E.degree (α (Fin.castAdd m 0)) = b
  · have hsum : ∑ j ∈ Finset.univ.filter (· < Fin.natAdd 1 i), E.degree (α j) =
        b + ∑ j ∈ Finset.univ.filter (· < i), E.degree (α (Fin.natAdd 1 j)) := by
      rw [← h, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_add]
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_)
      · simp [Fin.lt_def]
      · exact if_congr (Fin.natAdd_lt_natAdd_iff 1) rfl rfl
    rw [hsum, one_mul, one_mul, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    ring
  · rw [hg _ _ h]
    ring

/-- A map in the place of the field in front. -/
theorem IsProperFieldMap.applyAt_castAdd_insertField (hA : IsProperFieldMap A) (d : ℤ)
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ g) (w : Kernel E m) :
    applyAt d A (Fin.castAdd m 0) (insertField g w) = insertField (A g) w := by
  funext x α
  have hslot : slotField (Fin.castAdd m 0) x α (insertField g w) =
      w (x ∘ Fin.natAdd 1) (α ∘ Fin.natAdd 1) • g := by
    funext y c
    have hne : ∀ l : Fin m, Fin.natAdd 1 l ≠ Fin.castAdd m 0 := fun l h => by
      have := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    simp only [slotField, insertField, Pi.smul_apply, smul_eq_mul, Function.update_self,
      Function.update_comp_eq_of_forall_ne _ _ hne]
    ring
  have hsum : ∑ l ∈ Finset.univ.filter (· < Fin.castAdd m (0 : Fin 1)), E.degree (α l) = 0 :=
    Finset.sum_eq_zero fun l hl => by
      have := (Finset.mem_filter.1 hl).2
      simp [Fin.lt_def] at this
  rw [applyAt_eq, hslot, hA.map_smul _ _ hg, hsum, mul_zero, zpow_zero, one_mul]
  simp only [Pi.smul_apply, smul_eq_mul, insertField]
  ring

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- **The anticommutator of the derivations of two maps** is minus their anticommutator in each
place. -/
theorem IsOddFieldMap.opDerivationSmooth_anticomm (hA : IsOddFieldMap a A) (hB : IsOddFieldMap b B)
    {F : Functional E m} (hF : IsDistribution F) (hFc : IsCompact (distSupport F)) {w : Kernel E m}
    (hw : IsSmoothKernel w) :
    opDerivationSmooth A (opDerivationSmooth B F) w +
        opDerivationSmooth B (opDerivationSmooth A F) w =
      -∑ i, F (applyAt 0 (fun u => A (B u) + B (A u)) i w) := by
  have hAp := hA.isProperFieldMap
  have hBp := hB.isProperFieldMap
  have hadm := fun {t : Kernel E m} (ht : IsSmoothKernel t) => (isAdmissible_iff hFc).2 ht
  have h : opDerivationSmooth A (opDerivationSmooth B F) +
      opDerivationSmooth B (opDerivationSmooth A F) =
        -∑ i, (slotMap 0 (B ∘ A : FieldOp E) i F + slotMap 0 (A ∘ B : FieldOp E) i F) := by
    simp only [opDerivationSmooth_eq_sum_slot, slotDerivation_finsetSum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single i (fun j _ hj =>
        slotDerivation_anticomm hAp hA.isHomogeneousFieldMap hA.odd hBp hB.isHomogeneousFieldMap
          hB.odd hj hF hFc) fun h => absurd (Finset.mem_univ i) h,
      slotDerivation_slotDerivation_self hAp hA.isHomogeneousFieldMap hA.odd hBp i hF hFc,
      slotDerivation_slotDerivation_self hBp hB.isHomogeneousFieldMap hB.odd hAp i hF hFc]
    abel
  refine (congrFun h w).trans ?_
  simp only [Pi.neg_apply, Finset.sum_apply, Pi.add_apply, slotMap_apply _ _ _ F hw]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  have h1 : IsSmoothKernel (applyAt 0 (B ∘ A : FieldOp E) i w) :=
    (hBp.comp hAp : IsProperFieldMap (B ∘ A : FieldOp E)).isSmoothKernel_applyAt 0 i hw
  have h2 : IsSmoothKernel (applyAt 0 (A ∘ B : FieldOp E) i w) :=
    (hAp.comp hBp : IsProperFieldMap (A ∘ B : FieldOp E)).isSmoothKernel_applyAt 0 i hw
  rw [← hF.map_add _ _ (hadm h1) (hadm h2)]
  refine congrArg F (funext fun x => funext fun α => ?_)
  simp only [Pi.add_apply, applyAt_eq, Function.comp_apply]
  ring

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- A map of odd degree is an affine vector field without constant field. -/
theorem IsOddFieldMap.isOddAffineField (hA : IsOddFieldMap a A) : IsOddAffineField a 0 A where
  toIsOddFieldMap := hA
  contMDiff := contMDiff_const
  apply_eq_zero _ _ _ := rfl
  projectField_eq := isProperFieldMap_projectField.map_zero

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The derivation of an affine vector field without constant field is that of its map. -/
theorem affineDerivation_zero_left (A : FieldOp E) (hX : IsClassicalObservable univ f X) :
    affineDerivation 0 A X = observableDerivation A X := by
  funext m w
  by_cases hw : IsSmoothKernel w
  · rw [affineDerivation_apply _ _ _ hw, observableDerivation, opDerivationSmooth_apply _ _ hw,
      insertField_zero, (hX.isDistribution _).map_zero, zero_add]
  · simp [affineDerivation, observableDerivation, opDerivationSmooth, onSmooth_of_not _ hw, hw]

namespace IsOddAffineField

variable (h : IsOddAffineField a g A) (hX : IsClassicalObservable univ f X)
include h hX

section

variable (h' : IsOddAffineField b g' B)
include h'

/-- Two constant fields in front anticommute. -/
theorem apply_insertField_insertField {w : Kernel E m} (hw : IsSmoothKernel w) :
    X (1 + (1 + m)) (insertField g' (insertField g w)) =
      -X (1 + (1 + m)) (insertField g (insertField g' w)) := by
  have hd := hX.isDistribution (1 + (1 + m))
  have hc := (hX.hasCompactSupportIn (1 + (1 + m))).isCompact_distSupport
  have hv := isSmoothKernel_insertField h'.contMDiff (isSmoothKernel_insertField h.contMDiff hw)
  have hv' := isSmoothKernel_insertField h.contMDiff (isSmoothKernel_insertField h'.contMDiff hw)
  rw [← (hX.isSymmetric _).apply_reindex hd hc (frontFlip 1 m) hv, ← neg_one_mul,
    ← hd.map_smul _ _ ((isAdmissible_iff hc).2 hv')]
  refine congrArg (X (1 + (1 + m))) (funext fun y => funext fun γ => ?_)
  obtain ⟨x, r₀, rfl⟩ : ∃ x r₀, y = Fin.append x r₀ :=
    ⟨_, _, (Fin.append_castAdd_natAdd (f := y)).symm⟩
  obtain ⟨α, r, rfl⟩ : ∃ α r, γ = Fin.append α r :=
    ⟨_, _, (Fin.append_castAdd_natAdd (f := γ)).symm⟩
  obtain ⟨z, w₀, rfl⟩ : ∃ z w₀, r₀ = Fin.append z w₀ :=
    ⟨_, _, (Fin.append_castAdd_natAdd (f := r₀)).symm⟩
  obtain ⟨c, ν, rfl⟩ : ∃ c ν, r = Fin.append c ν :=
    ⟨_, _, (Fin.append_castAdd_natAdd (f := r)).symm⟩
  refine (reindex_frontFlip_apply (insertField g' (insertField g w)) x z w₀ α c ν).trans ?_
  simp only [Pi.smul_apply, smul_eq_mul, insertField, Function.comp_def,
    Fin.append_left, Fin.append_right, FieldBundle.wordDegree, Fin.sum_univ_one]
  by_cases hα : E.degree (α 0) = a
  · by_cases hc0 : E.degree (c 0) = b
    · rw [hα, hc0, (h.odd.mul h'.odd).neg_one_zpow]
      ring
    · simp [h'.apply_eq_zero _ _ hc0]
  · simp [h.apply_eq_zero _ _ hα]

/-- **The anticommutator of two affine derivations** of odd degree. -/
theorem affineDerivation_anticomm {w : Kernel E m} (hw : IsSmoothKernel w) :
    affineDerivation g A (affineDerivation g' B X) m w +
        affineDerivation g' B (affineDerivation g A X) m w =
      -(X (1 + m) (insertField (A g' + B g) w) +
        ∑ i, X m (applyAt 0 (fun u => A (B u) + B (A u)) i w)) := by
  have hAp := h.isProperFieldMap
  have hBp := h'.isProperFieldMap
  have hd := hX.isDistribution
  have hc := fun k => (hX.hasCompactSupportIn k).isCompact_distSupport
  have key : ∀ {a b : ℤ} {g g' : M → Fin E.size → ℝ} {A B : FieldOp E},
      IsOddAffineField a g A → IsOddAffineField b g' B →
      affineDerivation g A (affineDerivation g' B X) m w =
        -X (1 + (1 + m)) (insertField g' (insertField g w)) - X (1 + m) (insertField (B g) w) +
          ∑ i, X (1 + m) (insertField g (applyAt 1 B i w)) -
          ∑ i, X (1 + m) (insertField g' (applyAt 1 A i w)) +
          opDerivationSmooth A (opDerivationSmooth B (X m)) w := by
    intro a b g g' A B h h'
    have hA := h.isProperFieldMap
    have hB := h'.isProperFieldMap
    have hadm := fun {k : ℕ} {t : Kernel E k} (ht : IsSmoothKernel t) =>
      (isAdmissible_iff (hc k)).2 ht
    have hg := fun {k : ℕ} {t : Kernel E k} (ht : IsSmoothKernel t) =>
      isSmoothKernel_insertField h.contMDiff ht
    have hg' := fun {k : ℕ} {t : Kernel E k} (ht : IsSmoothKernel t) =>
      isSmoothKernel_insertField h'.contMDiff ht
    have hp : parity (insertField g (parity w)) = (-1 : ℝ) • insertField g w := by
      rw [parity_insertField h.apply_eq_zero, parity_parity_self, h.odd.neg_one_zpow]
    have e1 : X (1 + (1 + m)) (insertField g' (parity (insertField g (parity w)))) =
        -X (1 + (1 + m)) (insertField g' (insertField g w)) := by
      rw [hp, insertField_smul, (hd _).map_smul _ _ (hadm (hg' (hg hw))), neg_one_mul]
    have e2 : opDerivation B (X (1 + m)) (insertField g (parity w)) =
        -X (1 + m) (insertField (B g) w) + ∑ i, X (1 + m) (insertField g (applyAt 1 B i w)) := by
      rw [opDerivation, Fin.sum_univ_add, Fin.sum_univ_one]
      simp only [hp, hB.applyAt_smul _ _ _ (hg hw)]
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
      · have hs := hB.isSmoothKernel_applyAt 1 (Fin.castAdd m 0) (hg hw)
        rw [(hd _).map_smul _ _ (hadm hs), hB.applyAt_castAdd_insertField 1 h.contMDiff,
          neg_one_mul]
      · rw [h'.applyAt_natAdd_insertField h.apply_eq_zero i hw, h.odd.neg_one_zpow, smul_smul,
          neg_one_mul, neg_neg, one_smul]
    have e3 : ∀ i, X (1 + m) (insertField g' (parity (applyAt 1 A i (parity w)))) =
        -X (1 + m) (insertField g' (applyAt 1 A i w)) := fun i => by
      rw [hA.parity_applyAt h.isHomogeneousFieldMap 1 i hw.parity, h.odd.neg_one_zpow,
        parity_parity_self, insertField_smul,
        (hd _).map_smul _ _ (hadm (hg' (hA.isSmoothKernel_applyAt 1 i hw))), neg_one_mul]
    rw [affineDerivation_apply _ _ _ hw, affineDerivation_apply _ _ _ (hg hw.parity), e1, e2,
      opDerivationSmooth_apply _ _ hw, opDerivation, opDerivation]
    simp only [affineDerivation_apply _ _ _ (hA.isSmoothKernel_applyAt 1 _ hw.parity), e3,
      opDerivationSmooth_apply _ _ (hA.isSmoothKernel_applyAt 1 _ hw.parity),
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
    ring
  have h1 := h.apply_insertField_insertField hX h' hw
  have h2 := h.toIsOddFieldMap.opDerivationSmooth_anticomm h'.toIsOddFieldMap (hd m) (hc m) hw
  have h3 : X (1 + m) (insertField (A g' + B g) w) =
      X (1 + m) (insertField (A g') w) + X (1 + m) (insertField (B g) w) := by
    have hadm := fun {u : M → Fin E.size → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) =>
      (isAdmissible_iff (hc (1 + m))).2 (isSmoothKernel_insertField hu hw)
    rw [← (hd _).map_add _ _ (hadm (hAp.contMDiff_apply h'.contMDiff))
      (hadm (hBp.contMDiff_apply h.contMDiff))]
    exact congrArg (X (1 + m)) (funext fun y => funext fun α => add_mul _ _ _)
  rw [key h h', key h' h, h1, h3]
  linarith

/-- **Affine vector fields that anticommute** have derivations that anticommute. -/
theorem affineDerivation_anticomm_eq_zero (hg : A g' + B g = 0)
    (hAB : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → A (B u) + B (A u) = 0) :
    affineDerivation g A (affineDerivation g' B X) +
      affineDerivation g' B (affineDerivation g A X) = 0 := by
  funext m w
  by_cases hw : IsSmoothKernel w
  · have h0 : ∀ i, applyAt 0 (fun u => A (B u) + B (A u) : FieldOp E) i w = 0 := fun i =>
      funext fun x => funext fun α => by
        rw [applyAt_eq, hAB _ (hw.contMDiff_slotField i x α)]
        exact mul_zero _
    refine (h.affineDerivation_anticomm hX h' hw).trans ?_
    simp [hg, h0, insertField_zero, (hX.isDistribution _).map_zero]
  · simp [affineDerivation, onSmooth_of_not _ hw]

end

/-- **The anticommutator of the derivation of a map and an affine derivation.** -/
theorem observableDerivation_anticomm (hB : IsOddFieldMap b B) {w : Kernel E m}
    (hw : IsSmoothKernel w) :
    observableDerivation B (affineDerivation g A X) m w +
        affineDerivation g A (observableDerivation B X) m w =
      -(X (1 + m) (insertField (B g) w) +
        ∑ i, X m (applyAt 0 (fun u => B (A u) + A (B u)) i w)) := by
  rw [← affineDerivation_zero_left B (h.isOddDerivation.mem f X hX),
    ← affineDerivation_zero_left B hX, hB.isOddAffineField.affineDerivation_anticomm hX h hw,
    h.isProperFieldMap.map_zero, add_zero]

end IsOddAffineField

end BVTheory
