/-
Infinitesimal translations of observables as coderivations.
-/
import Canon.Lemmas.FieldTheory.BV.Insertion.Local
import Canon.Lemmas.FieldTheory.BV.Quantum.Laplacian.Leibniz
import Canon.Lemmas.FieldTheory.BV.SlotDerivative
import Canon.Lemmas.FieldTheory.BV.Translation.Shift
import Canon.Lemmas.FurtherTheory.BV.PlaneDeRham
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Infinitesimal translations as coderivations

On the trivial bundle over `ℝⁿ` the derivative along an axis is an operator on the fields, and its
coderivation is the infinitesimal translation of observables.

## Main results

* `BVTheory.coderivation_partialDeriv`
-/

open scoped Manifold ContDiff Topology
open FurtherTheory.BVExamples FurtherNotions.PolyDifferential Set

noncomputable section

namespace BVTheory

variable {n k l : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))}

/-- The derivative of a smooth array in one place is smooth. -/
theorem isSmoothKernel_slotDeriv (j : Fin k) (v : EuclideanSpace ℝ (Fin n)) {s : Kernel E k}
    (hs : IsSmoothKernel s) : IsSmoothKernel (slotDeriv j v s) :=
  isSmoothKernel_iff_contDiff.2
    (((isSmoothKernel_iff_contDiff.1 hs).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

/-- The derivative in all places at once is the sum of those in one place. -/
theorem sum_slotDeriv (i : Fin n) (s : Kernel E k) :
    ∑ j, slotDeriv j (EuclideanSpace.single i 1) s = diagonalDeriv i s := by
  funext y
  simp only [Finset.sum_apply, slotDeriv, diagonalDeriv, ← map_sum]
  exact congrArg _ (Finset.univ_sum_single fun _ : Fin k => EuclideanSpace.single i (1 : ℝ))

/-- The derivative along an axis, in the first place of an array. -/
theorem applyFirst_partialDeriv (i : Fin n) {s : Kernel E (1 + l)} (hs : IsSmoothKernel s) :
    applyFirst (linearInsertion (partialDeriv i : FieldOp E) 1) s =
      slotDeriv (Fin.castAdd l 0) (EuclideanSpace.single i 1) s := by
  funext y γ
  have happ : ∀ {A : Type} (f : Fin (1 + l) → A) (a : A),
      Fin.append (fun _ : Fin 1 => a) (f ∘ Fin.natAdd 1) = Function.update f (Fin.castAdd l 0) a :=
    fun f a => funext fun j => Fin.addCases (fun j => by
      rw [Fin.append_left, Subsingleton.elim j 0, Function.update_self]) (fun j => by
      rw [Fin.append_right, Function.update_of_ne (by simp [Fin.ext_iff])]
      rfl) j
  let L : ((Fin (1 + l) → Fin E.size) → ℝ) →L[ℝ] Fin E.size → ℝ :=
    ContinuousLinearMap.pi fun c => ContinuousLinearMap.proj (Function.update γ (Fin.castAdd l 0) c)
  have h := L.hasFDerivAt.comp (y (Fin.castAdd l 0))
    ((((isSmoothKernel_iff_contDiff.1 hs).differentiable (by simp)) _).hasFDerivAt.comp
      (y (Fin.castAdd l 0)) (hasFDerivAt_update y (i := Fin.castAdd l 0) (y (Fin.castAdd l 0))))
  rw [applyFirst_eq]
  have hu :
      (fun z c => firstSlice (y ∘ Fin.natAdd 1) (γ ∘ Fin.natAdd 1) s (fun _ => z) fun _ => c) =
      L ∘ s ∘ Function.update y (Fin.castAdd l 0) := funext fun z => funext fun c => by
    simp only [firstSlice, happ]
    rfl
  show partialDeriv i (fun z c => firstSlice (y ∘ Fin.natAdd 1) (γ ∘ Fin.natAdd 1) s (fun _ => z)
    fun _ => c) (y (Fin.castAdd l 0)) (γ (Fin.castAdd l 0)) = _
  rw [hu, partialDeriv, h.fderiv]
  have h1 : (ContinuousLinearMap.pi (Pi.single (Fin.castAdd l 0)
      (.id ℝ (EuclideanSpace ℝ (Fin n)))) : EuclideanSpace ℝ (Fin n) →L[ℝ] Fin (1 + l) →
        EuclideanSpace ℝ (Fin n)) (EuclideanSpace.single i 1) =
      Pi.single (Fin.castAdd l 0) (EuclideanSpace.single i 1) := funext fun j => by
    by_cases hj : j = Fin.castAdd l 0
    · subst hj
      simp
    · simp [Pi.single_eq_of_ne hj]
  show fderiv ℝ s (Function.update y _ _) _ (Function.update γ _ _) = _
  rw [Function.update_eq_self, Function.update_eq_self]
  exact congrArg (fun v => fderiv ℝ s y v γ) h1

variable {U : Set (EuclideanSpace ℝ (Fin n))} {d : ℤ} {O : Jet E}

/-- The derivative along an axis is an operator on the fields of a trivial bundle. -/
theorem isFieldOperator_partialDeriv (hE : ∀ x, E.proj x = 1) (i : Fin n) :
    IsFieldOperator 0 (partialDeriv i : FieldOp E) := by
  have hproj : ∀ u, E.projectField u = u := fun u => funext fun x => by
    rw [FieldBundle.projectField, hE, Matrix.one_mulVec]
  have h1 : (partialDeriv i : FieldOp E) = firstOrder (fun j => if j = i then
      ContinuousLinearMap.id ℝ (Fin E.size → ℝ) else 0) (ContinuousLinearMap.id ℝ _) := by
    funext u x
    rw [firstOrder, Finset.sum_eq_single i (fun j _ hj => by rw [if_neg hj]; rfl) (by simp),
      if_pos rfl]
    rfl
  refine ⟨⟨1, h1 ▸ isDiffOpOfOrder_firstOrder _ _⟩, fun u _ => by rw [hproj],
    fun u _ => hproj _, fun u hu a x h0 => ?_⟩
  have h2 := partialDeriv_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) a)
    (contMDiff_iff_contDiff.1 hu) i
  refine (congrFun h2 x).symm.trans ?_
  rw [show (fun y => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) a (u y)) = fun _ => 0 from
    funext fun y => h0 y a (add_zero _), partialDeriv_const]
  rfl

/-- **Infinitesimal translations of observables are coderivations** of the derivatives along the
axes. -/
theorem coderivation_partialDeriv (i : Fin n) (hO : IsClassicalObservable U d O) :
    coderivation 0 (linearInsertion (partialDeriv i)) O = derivJet i O := by
  funext m w
  by_cases hw : IsSmoothKernel w
  swap
  · rw [coderivation, onSmooth_of_not _ hw]
    exact (onSmooth_of_not (fun s => O m (diagonalDeriv i s)) hw).symm
  have hc := (hO.hasCompactSupportIn m).isCompact_distSupport
  rw [derivJet_apply _ _ hw, ← sum_slotDeriv,
    (hO.isDistribution _).map_sum hc _ fun j _ => isSmoothKernel_slotDeriv j _ hw]
  rcases m with _ | m
  · rw [coderivation_linearInsertion_zero hO hw, Finset.univ_eq_empty, Finset.sum_empty]
  obtain ⟨l, hl⟩ : ∃ l, m + 1 = 1 + l := ⟨m, Nat.add_comm m 1⟩
  revert w hc
  rw [hl]
  intro w hw hc
  rw [coderivation_linearInsertion_apply hO hw,
    ← sum_shuffles_symm_apply fun j => O (1 + l) (slotDeriv j (EuclideanSpace.single i 1) w)]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [show degreeTwist 0 w = w from funext fun x => funext fun α => by simp [degreeTwist],
    applyFirst_partialDeriv i (hw.reindex π),
    slotDeriv_reindex _ _ π (isSmoothKernel_iff_contDiff.1 hw)]
  exact (hO.isSymmetric _).apply_reindex (hO.isDistribution _) hc π
    (isSmoothKernel_slotDeriv _ _ hw)

end BVTheory
