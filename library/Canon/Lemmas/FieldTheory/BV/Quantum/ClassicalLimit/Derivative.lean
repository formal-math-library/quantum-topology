/-
Derivatives of classical observables in the direction of a field.
-/
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Basic
import Canon.Lemmas.FieldTheory.BV.Insertion.Coderivation
import Canon.Lemmas.FieldTheory.BV.Slice

/-!
# Derivatives in the direction of a field

A field put in the first place of the arguments turns a coefficient of degree `1 + k` into one of
degree `k`: the derivative in the direction of the field.  For a field of one degree it is, up to
a sign, the coderivation of the insertion that has no argument and the field as its value, so it
keeps compact supports and commutes with coderivations as insertions do.

## Main definitions and results

* `BVTheory.insertField`, `BVTheory.fieldDerivative`, `BVTheory.constantField`.
* `BVTheory.coderivation_constantField`: the derivative as a coderivation.
* `BVTheory.IsClassicalObservable.fieldDerivative`: it keeps observables.
-/

open scoped Manifold ContDiff Topology Nat
open Set Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k l m : ℕ} {u : M → Fin E.size → ℝ}

/-- The array with a field in the first place and an array in the others. -/
def insertField (u : M → Fin E.size → ℝ) (w : Kernel E k) : Kernel E (1 + k) :=
  fun y α => u (y (Fin.castAdd k 0)) (α (Fin.castAdd k 0)) *
    w (y ∘ Fin.natAdd 1) (α ∘ Fin.natAdd 1)

/-- The derivative of Taylor coefficients in the direction of a field. -/
def fieldDerivative (u : M → Fin E.size → ℝ) (B : Jet E) : Jet E :=
  fun k => onSmooth fun v => B (1 + k) (insertField u v)

/-- The operators with a field as their value and no argument. -/
def constantField (u : M → Fin E.size → ℝ) : (k : ℕ) → MultiOp E k
  | 0 => fun v z c => v Fin.elim0 Fin.elim0 * u z c
  | _ + 1 => 0

/-- The array of a smooth field and a smooth array is smooth. -/
theorem isSmoothKernel_insertField (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u)
    {w : Kernel E k} (hw : IsSmoothKernel w) : IsSmoothKernel (insertField u w) :=
  contMDiff_pi_space.2 fun _ =>
    ((contMDiff_pi_space.1 hu _).comp (contMDiff_pow_apply _)).mul
      ((contMDiff_pi_space.1 hw _).comp (contMDiff_pow_comp _))

/-- The points of such an array have the first in the support of the field. -/
theorem tsupport_insertField_subset (u : M → Fin E.size → ℝ) (w : Kernel E k) :
    tsupport (insertField u w) ⊆
      {y | y (Fin.castAdd k 0) ∈ tsupport u ∧ y ∘ Fin.natAdd 1 ∈ tsupport w} := by
  refine closure_minimal (fun y hy => ⟨subset_tsupport _ fun h => hy (funext fun α => ?_),
    subset_tsupport _ fun h => hy (funext fun α => ?_)⟩) ?_
  · simp [insertField, h]
  · simp [insertField, h]
  · exact ((isClosed_tsupport u).preimage (continuous_apply (Fin.castAdd k 0))).inter
      ((isClosed_tsupport w).preimage
        (continuous_pi fun i => continuous_apply (A := fun _ => M) (Fin.natAdd 1 i)))

/-- A test field and a test array give a test array. -/
theorem isTestKernel_insertField [T2Space M] (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u)
    (huc : HasCompactSupport u) {w : Kernel E k} (hw : IsTestKernel w) :
    IsTestKernel (insertField u w) := by
  refine ⟨isSmoothKernel_insertField hu hw.1,
    (((isCompact_univ_pi fun _ : Fin 1 => huc).prod hw.2).image
      (contMDiff_append (n := n)).continuous).of_isClosed_subset (isClosed_tsupport _) fun y hy => ?_⟩
  obtain ⟨h1, h2⟩ := tsupport_insertField_subset u w hy
  refine ⟨(y ∘ Fin.castAdd k, y ∘ Fin.natAdd 1), ⟨fun i _ => ?_, h2⟩,
    Fin.append_castAdd_natAdd (f := y)⟩
  rw [Subsingleton.elim i 0]
  exact h1

variable [IsManifold (𝓡 n) ∞ M] [T2Space M] {U : Set M} {b f : ℤ}

/-- **A field of one degree is an insertion without arguments.** -/
theorem isInsertion_constantField (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u)
    (hdeg : ∀ z c, E.degree c ≠ f → u z c = 0) (hproj : E.projectField u = u) :
    ∀ k, IsInsertion f (constantField u k)
  | 0 => by
    have hev : ∀ z c, evalFunctional (constantField u 0) z c =
        (u z c) • observableOne E 0 := fun z c => funext fun v => by
      simp [evalFunctional, onSmooth_apply _ (isSmoothKernel_zero_power v), constantField,
        observableOne, mul_comm]
    have hone := (observableOne_mem (E := E) (univ : Set M)).coeff 0
    exact
      { isDistribution := fun z c => hev z c ▸ (Submodule.smul_mem _ _ hone).1
        isCompact_distSupport := fun z c =>
          hev z c ▸ (Submodule.smul_mem _ (u z c) hone).2.1.isCompact_distSupport
        isOfDegree := fun z c => hev z c ▸ by
          intro s hs h0
          by_cases hc : E.degree c = f
          · rw [hc, sub_self] at h0
            exact (Submodule.smul_mem _ (u z c) hone).2.2.2 s hs h0
          · simp [hdeg z c hc]
        projectField_apply := fun s _ => funext fun z => funext fun a => by
          conv_rhs => rw [show constantField u 0 s z a = s Fin.elim0 Fin.elim0 * u z a from rfl,
            ← hproj]
          simp only [FieldBundle.projectField, Matrix.mulVec, dotProduct, constantField,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by ring
        apply_reindex := fun π s _ => by
          rw [Subsingleton.elim π 1, reindex_one]
        contMDiff_apply := fun m j i Φ hΦ => contMDiff_pi_space.2 fun c => by
          show ContMDiff _ _ _ fun p : EuclideanSpace ℝ (Fin m) × (Fin j → M) =>
            Φ p.1 p.2 Fin.elim0 Fin.elim0 * u (p.2 i) c
          refine ContMDiff.mul ?_
            ((contMDiff_pi_space.1 hu c).comp ((contMDiff_pow_apply i).comp contMDiff_snd))
          exact (contMDiff_pi_space.1 hΦ Fin.elim0).comp
            (contMDiff_id.prodMk (contMDiff_const (c := (Fin.elim0 : Fin 0 → M)))) }
  | k + 1 => by
    have hev : ∀ z c, evalFunctional (constantField u (k + 1)) z c =
        (0 : Functional E (k + 1)) := fun z c => funext fun v => by
      by_cases hv : IsSmoothKernel v
      · simp [evalFunctional, onSmooth_apply _ hv, constantField]
      · simp [evalFunctional, onSmooth_of_not _ hv]
    have hzero : ∀ d : ℤ, (0 : Functional E (k + 1)) ∈ observableTerms E (k + 1) univ d :=
      fun d => Submodule.zero_mem _
    exact
      { isDistribution := fun z c => hev z c ▸ (hzero 0).1
        isCompact_distSupport := fun z c => hev z c ▸ (hzero 0).2.1.isCompact_distSupport
        isOfDegree := fun z c => hev z c ▸ (hzero _).2.2.2
        projectField_apply := fun s _ => funext fun z => funext fun a => by
          simp [FieldBundle.projectField, Matrix.mulVec, dotProduct, constantField]
        apply_reindex := fun π s _ => rfl
        contMDiff_apply := fun m j i Φ _ => contMDiff_const }

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- The values of the insertion see no points. -/
theorem exists_compact_constantField (k : ℕ) :
    ∃ C ⊆ U, IsCompact C ∧ ∀ z c, distSupport (evalFunctional (constantField u k) z c) ⊆
      univ.pi fun _ => insert z C := by
  refine ⟨∅, empty_subset U, isCompact_empty, fun z c x hx => ?_⟩
  cases k with
  | zero => exact fun i => i.elim0
  | succ k =>
    obtain ⟨s, -, -, hne⟩ := hx univ isOpen_univ (mem_univ x)
    refine absurd ?_ hne
    by_cases hs : IsSmoothKernel s <;> simp [evalFunctional, onSmooth, hs, constantField]

variable {B : Jet E}

/-- **The derivative is the coderivation of the insertion**, up to a sign. -/
theorem coderivation_constantField (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u)
    (hdeg : ∀ z c, E.degree c ≠ f → u z c = 0) (hproj : E.projectField u = u)
    (hB : IsClassicalObservable U b B) :
    coderivation f (constantField u) B = (-1 : ℝ) ^ (f * (b + f)) • fieldDerivative u B := by
  funext m w
  simp only [Pi.smul_apply, smul_eq_mul, fieldDerivative]
  by_cases hw : IsSmoothKernel w
  swap
  · simp [coderivation, onSmooth_of_not _ hw]
  rw [coderivation_eq_sum_perm (isInsertion_constantField hu hdeg hproj) hB hw, onSmooth_apply _ hw]
  set W := degreeTwist f w with hW
  have hd := hB.isDistribution (1 + m)
  have hc := (hB.hasCompactSupportIn (1 + m)).isCompact_distSupport
  have hWs : IsSmoothKernel W := hw.degreeTwist f
  have hfirst : applyFirst (constantField u 0) (castKernel (Nat.zero_add m).symm W) =
      insertField u W := by
    funext y γ
    rw [applyFirst_eq]
    show castKernel _ W (Fin.append Fin.elim0 (y ∘ Fin.natAdd 1))
      (Fin.append Fin.elim0 (γ ∘ Fin.natAdd 1)) * u _ _ = _
    simp [insertField, castKernel, Fin.elim0_append, Function.comp_def, mul_comm]
  rw [Finset.sum_eq_single (0, m)]
  · rw [coderivationSum, dif_pos (Nat.zero_add m)]
    have hperm : ∀ π : Equiv.Perm (Fin (0 + m)), B (1 + m) (applyFirst (constantField u 0)
        (reindex π (castKernel (Nat.zero_add m).symm W))) = B (1 + m) (insertField u W) := fun π => by
      have hπ : π = blockPerm (1 : Equiv.Perm (Fin 0))
          ((finCongr (Nat.zero_add m)).permCongr π) := by
        refine Equiv.ext fun i => Fin.addCases (fun j => j.elim0) (fun j => ?_) i
        rw [blockPerm_natAdd]
        refine Fin.ext ?_
        simp [Equiv.permCongr_apply]
      rw [hπ, hB.apply_applyFirst_blockPerm (isInsertion_constantField hu hdeg hproj) _ _
        (hWs.castKernel _), hfirst]
    rw [Finset.sum_congr rfl fun π _ => hperm π, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, Nat.factorial_zero, Nat.one_mul,
      Nat.zero_add, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 m.factorial_ne_zero), one_mul,
      ← hd.map_smul _ _ ((isAdmissible_iff hc).2 (isSmoothKernel_insertField hu hw))]
    refine (hB.isOfDegree (1 + m)).apply_congr hd hc (isSmoothKernel_insertField hu hWs)
      ((isSmoothKernel_insertField hu hw).const_smul _) fun y γ hγ => ?_
    by_cases hγ0 : E.degree (γ (Fin.castAdd m 0)) = f
    · have hs : E.wordDegree (γ ∘ Fin.natAdd 1) = -b - f := by
        have hsum : E.wordDegree γ =
            E.degree (γ (Fin.castAdd m 0)) + E.wordDegree (γ ∘ Fin.natAdd 1) := by
          simp [FieldBundle.wordDegree, Fin.sum_univ_add]
        omega
      simp only [Pi.smul_apply, smul_eq_mul, insertField, hW, degreeTwist, hs]
      rw [show f * (-b - f) = -(f * (b + f)) by ring, zpow_neg, ← inv_zpow, inv_neg_one]
      ring
    · simp [insertField, hdeg _ _ hγ0]
  · rintro ⟨a, c⟩ hac hne
    rw [Finset.mem_antidiagonal] at hac
    obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := Nat.exists_eq_succ_of_ne_zero fun h => hne (by
      simp only [h, zero_add] at hac ⊢
      rw [hac])
    rw [coderivationSum, dif_pos hac, Finset.sum_eq_zero, mul_zero]
    intro π _
    refine (congrArg (B (1 + c)) ?_).trans (hB.isDistribution (1 + c)).map_zero
    funext y γ
    simp [applyFirst_eq, constantField]
  · intro h
    exact absurd (Finset.mem_antidiagonal.2 (Nat.zero_add m)) h

/-- **The derivative of an observable is an observable**, of the sum of the degrees. -/
theorem IsClassicalObservable.fieldDerivative (hB : IsClassicalObservable U b B)
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) (hdeg : ∀ z c, E.degree c ≠ f → u z c = 0)
    (hproj : E.projectField u = u) :
    IsClassicalObservable U (b + f) (BVTheory.fieldDerivative u B) := by
  have h := coderivation_mem (isInsertion_constantField hu hdeg hproj)
    exists_compact_constantField hB
  refine isClassicalObservable_of_coeff fun k => ?_
  have hk := Submodule.smul_mem _ ((-1 : ℝ) ^ (f * (b + f))) (h.coeff k)
  rwa [coderivation_constantField hu hdeg hproj hB, Pi.smul_apply, smul_smul,
    neg_one_zpow_mul_self, one_smul] at hk

end BVTheory
