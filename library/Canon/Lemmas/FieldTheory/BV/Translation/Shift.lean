/-
Translations of observables on Euclidean space.
-/
import Canon.Lemmas.FieldTheory.BV.Translation.LocalMap
import Canon.Lemmas.FieldTheory.BV.Translation.SmoothFamily

/-!
# Translations of observables

For a bundle of fields on `ℝⁿ` with constant projector, translations of the arguments act on the
observables, with infinitesimal generators given by the derivatives of the arguments in all places
at once.

## Main definitions

* `BVTheory.translateJet`, `BVTheory.derivJet`: translations of observables and their generators.

## Main results

* `BVTheory.translateJet_mem`, `BVTheory.derivJet_mem`: they keep observables.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace BVTheory

variable {n k : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))}

/-- The array with its arguments moved by `x`. -/
def shiftKernel (x : EuclideanSpace ℝ (Fin n)) (s : Kernel E k) : Kernel E k :=
  fun y => s fun j => y j + x

/-- The derivative of an array along an axis in all places at once. -/
def diagonalDeriv (i : Fin n) (s : Kernel E k) : Kernel E k :=
  fun y => fderiv ℝ s y fun _ => EuclideanSpace.single i 1

/-- The translation of sequences of functionals by `x`. -/
def translateJet (x : EuclideanSpace ℝ (Fin n)) : Jet E →ₗ[ℝ] Jet E where
  toFun O := fun k => onSmooth fun s => O k (shiftKernel x s)
  map_add' O O' := funext fun k => by
    funext s
    by_cases hs : IsSmoothKernel s
    · simp [onSmooth_apply _ hs]
    · simp [onSmooth_of_not _ hs]
  map_smul' c O := funext fun k => by
    funext s
    by_cases hs : IsSmoothKernel s
    · simp [onSmooth_apply _ hs]
    · simp [onSmooth_of_not _ hs]

/-- The infinitesimal translation of sequences of functionals along an axis. -/
def derivJet (i : Fin n) : Jet E →ₗ[ℝ] Jet E where
  toFun O := fun k => onSmooth fun s => O k (diagonalDeriv i s)
  map_add' O O' := funext fun k => by
    funext s
    by_cases hs : IsSmoothKernel s
    · simp [onSmooth_apply _ hs]
    · simp [onSmooth_of_not _ hs]
  map_smul' c O := funext fun k => by
    funext s
    by_cases hs : IsSmoothKernel s
    · simp [onSmooth_apply _ hs]
    · simp [onSmooth_of_not _ hs]

theorem translateJet_apply (x : EuclideanSpace ℝ (Fin n)) (O : Jet E) {s : Kernel E k}
    (hs : IsSmoothKernel s) : translateJet x O k s = O k (shiftKernel x s) :=
  onSmooth_apply (fun s => O k (shiftKernel x s)) hs

theorem derivJet_apply (i : Fin n) (O : Jet E) {s : Kernel E k} (hs : IsSmoothKernel s) :
    derivJet i O k s = O k (diagonalDeriv i s) :=
  onSmooth_apply (fun s => O k (diagonalDeriv i s)) hs

/-- The derivative of a smooth family of arrays in all places at once, as one of the family. -/
theorem diagonalDeriv_family {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (i : Fin n)
    {σ : P → Kernel E k}
    (hσ : ContDiff ℝ ∞ fun p : P × (Fin k → EuclideanSpace ℝ (Fin n)) => σ p.1 p.2) (t : P)
    (y : Fin k → EuclideanSpace ℝ (Fin n)) :
    diagonalDeriv i (σ t) y =
      fderiv ℝ (fun p : P × (Fin k → EuclideanSpace ℝ (Fin n)) => σ p.1 p.2) (t, y)
        (0, fun _ => EuclideanSpace.single i 1) := by
  have h1 := (hσ.differentiable (by simp) (t, y)).hasFDerivAt.comp y
    (hasFDerivAt_prodMk_right t y)
  have h2 : diagonalDeriv i (σ t) y = fderiv ℝ ((fun p : P × (Fin k → EuclideanSpace ℝ (Fin n)) =>
      σ p.1 p.2) ∘ fun y => (t, y)) y fun _ => EuclideanSpace.single i 1 := rfl
  rw [h2, h1.fderiv]
  rfl

section Local

variable (hE : ∀ x y, E.proj x = E.proj y)

include hE

theorem isLocalArrayMap_shiftKernel (x : EuclideanSpace ℝ (Fin n)) :
    IsLocalArrayMap (shiftKernel x : Kernel E k → Kernel E k) fun y j => y j + x where
  continuous := by fun_prop
  map_add _ _ _ _ := rfl
  map_smul _ _ _ := rfl
  congr s t _ _ y h := (Continuous.tendsto (f := fun (y : Fin k → EuclideanSpace ℝ (Fin n)) j =>
    y j + x) (by fun_prop) y).eventually h
  projectKernel s _ := by
    funext y α
    simp only [shiftKernel, FieldBundle.projectKernel]
    exact Finset.sum_congr rfl fun β _ => congrArg (· * _) (Finset.prod_congr rfl fun i _ => by
      rw [hE _ (y i)])
  family m σ hσ := contMDiff_family_iff_contDiff.2 ((contMDiff_family_iff_contDiff.1 hσ).comp
    (contDiff_fst.prodMk (contDiff_pi.2 fun j =>
      ((contDiff_apply ℝ _ j).comp contDiff_snd).add contDiff_const)))

theorem isLocalArrayMap_diagonalDeriv (i : Fin n) :
    IsLocalArrayMap (diagonalDeriv i : Kernel E k → Kernel E k) id where
  continuous := continuous_id
  map_add s t hs ht := funext fun y => by
    have h1 := ((isSmoothKernel_iff_contDiff.1 hs).differentiable (by simp)) y
    have h2 := ((isSmoothKernel_iff_contDiff.1 ht).differentiable (by simp)) y
    simp only [diagonalDeriv]
    rw [fderiv_add h1 h2]
    rfl
  map_smul c s hs := funext fun y => by
    have h1 := ((isSmoothKernel_iff_contDiff.1 hs).differentiable (by simp)) y
    simp only [diagonalDeriv]
    rw [fderiv_const_smul h1]
    rfl
  congr s t _ _ y h := h.eventuallyEq_nhds.mono fun z hz => by
    simp only [diagonalDeriv]
    rw [hz.fderiv_eq]
  projectKernel s hs := by
    let L : ((Fin k → Fin E.size) → ℝ) →L[ℝ] (Fin k → Fin E.size) → ℝ :=
      ContinuousLinearMap.pi fun α => ∑ β : Fin k → Fin E.size,
        (∏ i, E.proj 0 (α i) (β i)) • ContinuousLinearMap.proj β
    have hL : ∀ t : Kernel E k, E.projectKernel t = fun y => L (t y) := fun t => by
      funext y α
      simp [L, FieldBundle.projectKernel, hE (y _) 0]
    rw [hL, hL]
    funext y
    have h1 := ((isSmoothKernel_iff_contDiff.1 hs).differentiable (by simp)) y
    exact congrArg (· fun _ => EuclideanSpace.single i 1)
      (L.hasFDerivAt.comp y h1.hasFDerivAt).fderiv
  family m σ hσ := by
    have h := contMDiff_family_iff_contDiff.1 hσ
    refine contMDiff_family_iff_contDiff.2 ?_
    simp only [fun p : EuclideanSpace ℝ (Fin m) × (Fin k → EuclideanSpace ℝ (Fin n)) =>
      diagonalDeriv_family i h p.1 p.2]
    exact (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

end Local

/-- Derivatives in all places at once do not depend on the order of the places. -/
theorem diagonalDeriv_reindex (i : Fin n) (π : Equiv.Perm (Fin k)) {s : Kernel E k}
    (hs : IsSmoothKernel s) : diagonalDeriv i (reindex π s) = reindex π (diagonalDeriv i s) := by
  funext y
  let R : (Fin k → EuclideanSpace ℝ (Fin n)) →L[ℝ] Fin k → EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (π j)
  let L : ((Fin k → Fin E.size) → ℝ) →L[ℝ] (Fin k → Fin E.size) → ℝ :=
    ContinuousLinearMap.pi fun α => koszulSign π α • ContinuousLinearMap.proj (α ∘ π)
  have h1 := ((isSmoothKernel_iff_contDiff.1 hs).differentiable (by simp) (R y)).hasFDerivAt
  exact congrArg (· fun _ => EuclideanSpace.single i 1)
    (L.hasFDerivAt.comp y (h1.comp y R.hasFDerivAt)).fderiv

/-- The derivative of a component is the component of the derivative. -/
theorem diagonalDeriv_apply (i : Fin n) {s : Kernel E k} (hs : IsSmoothKernel s)
    (y : Fin k → EuclideanSpace ℝ (Fin n)) (α : Fin k → Fin E.size) :
    diagonalDeriv i s y α = fderiv ℝ (fun z => s z α) y fun _ => EuclideanSpace.single i 1 := by
  have h1 := ((isSmoothKernel_iff_contDiff.1 hs).differentiable (by simp) y).hasFDerivAt
  exact congrArg (· fun _ => EuclideanSpace.single i 1)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k → Fin E.size => ℝ) α).hasFDerivAt.comp y
      h1).fderiv.symm

variable {U : Set (EuclideanSpace ℝ (Fin n))} {d : ℤ} {O : Jet E}

/-- **Translations keep observables.** -/
theorem translateJet_mem (hE : ∀ x y, E.proj x = E.proj y) (x : EuclideanSpace ℝ (Fin n))
    (hO : IsClassicalObservable U d O) :
    IsClassicalObservable ((fun y => y - x) ⁻¹' U) d (translateJet x O) :=
  isClassicalObservable_comp (fun _ => isLocalArrayMap_shiftKernel hE x)
    (fun m y hy j _ => by simpa using hy j trivial) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ h _ => h _ rfl _) hO

/-- **Infinitesimal translations keep observables.** -/
theorem derivJet_mem (hE : ∀ x y, E.proj x = E.proj y) (i : Fin n)
    (hO : IsClassicalObservable U d O) : IsClassicalObservable U d (derivJet i O) :=
  isClassicalObservable_comp (fun _ => isLocalArrayMap_diagonalDeriv hE i)
    (fun _ => mapsTo_id _) (fun _ π _ hs => diagonalDeriv_reindex i π hs)
    (fun _ s hs α h x => by simp [diagonalDeriv_apply i hs, h α rfl]) hO

end BVTheory
