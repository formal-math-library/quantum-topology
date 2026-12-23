/-
Theories on Euclidean space that translations do not change.
-/
import Canon.Lemmas.FieldTheory.BV.Insertion.Brackets
import Canon.Lemmas.FieldTheory.BV.ObservableAlgebra
import Canon.Lemmas.FieldTheory.BV.Translation.Product

/-!
# Translation-invariant theories

When the fields are a bundle with constant projector on `ℝⁿ` and the brackets commute with
translations, the differential of the observables commutes with translations of the arguments.
The same holds for the coderivation of every family of operators that commute with translations.

## Main definitions

* `BVTheory.LInfinityTheory.IsTranslationInvariant`: such theories.

## Main results

* `BVTheory.coderivation_translateJet`: coderivations that commute with translations.
* `BVTheory.LInfinityTheory.IsTranslationInvariant.ceDifferential_translateJet`: the differential
  commutes with translations.
* `BVTheory.LInfinityTheory.IsTranslationInvariant.ceDifferential_derivJet`: the differential
  commutes with infinitesimal translations.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set

noncomputable section

namespace BVTheory

section Operators

variable {n k l : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))}

/-- An operator that commutes with translations does so in the first places of an array. -/
theorem applyFirst_shiftKernel {B : MultiOp E k}
    (hB : ∀ (x : EuclideanSpace ℝ (Fin n)) (s : Kernel E k), IsSmoothKernel s →
      ∀ y, B (shiftKernel x s) y = B s (y + x))
    (x : EuclideanSpace ℝ (Fin n)) {s : Kernel E (k + l)} (hs : IsSmoothKernel s) :
    applyFirst B (shiftKernel x s) = shiftKernel x (applyFirst B s) := by
  funext y γ
  let r : Fin l → EuclideanSpace ℝ (Fin n) := fun j => y (Fin.natAdd 1 j) + x
  have ht : IsSmoothKernel (fun z α => s (Fin.append z r) (Fin.append α (γ ∘ Fin.natAdd 1)) :
      Kernel E k) := contMDiff_pi_space.2 fun α => (contMDiff_pi_space.1 hs _).comp
    (contMDiff_append.comp (contMDiff_id.prodMk contMDiff_const))
  refine Eq.trans ?_ (congrFun (hB x _ ht (y (Fin.castAdd l 0))) _)
  refine congrFun (congrFun (congrArg B (funext fun z => funext fun α => ?_)) _) _
  exact congrFun (congrArg s (funext fun j => append_add_const z _ x j)) _

/-- **The coderivation of operators that commute with translations commutes with them.** -/
theorem coderivation_translateJet {e : ℤ} {P : (k : ℕ) → MultiOp E k}
    (hP : ∀ k, IsInsertion e (P k))
    (hx : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) (s : Kernel E k), IsSmoothKernel s →
      ∀ y, P k (shiftKernel x s) y = P k s (y + x))
    (x : EuclideanSpace ℝ (Fin n)) (O : Jet E) :
    coderivation e P (translateJet x O) = translateJet x (coderivation e P O) := by
  funext m w
  by_cases hw : IsSmoothKernel w
  · rw [coderivation_apply _ _ hw, translateJet_apply _ _ hw, coderivation_apply _ _
      (hw.shiftKernel x)]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun π _ => ?_
    have h := ((hw.degreeTwist e).castKernel (Finset.mem_antidiagonal.mp p.2).symm).reindex π
    rw [coderivationArray, translateJet_apply _ _ ((hP _).isSmoothKernel_applyFirst h),
      ← applyFirst_shiftKernel (hx _) x h]
    rfl
  · simp [coderivation, translateJet, onSmooth_of_not _ hw]

end Operators

namespace LInfinityTheory

variable {n : ℕ} (T : LInfinityTheory n (EuclideanSpace ℝ (Fin n)))

/-- The fields and brackets of the theory do not change under translations. -/
structure IsTranslationInvariant : Prop where
  proj_eq : ∀ x y, T.bundle.proj x = T.bundle.proj y
  bracket_shiftKernel : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) (s : Kernel T.bundle k),
    IsSmoothKernel s → ∀ y, T.bracket k (shiftKernel x s) y = T.bracket k s (y + x)

variable {T}

/-- **The differential commutes with translations.** -/
theorem IsTranslationInvariant.ceDifferential_translateJet (hT : T.IsTranslationInvariant)
    (x : EuclideanSpace ℝ (Fin n)) (O : Jet T.bundle) :
    T.ceDifferential (translateJet x O) = translateJet x (T.ceDifferential O) := by
  rw [T.ceDifferential_eq_coderivation, T.ceDifferential_eq_coderivation,
    coderivation_translateJet T.isInsertion_bracket hT.bracket_shiftKernel]

/-- **The differential commutes with infinitesimal translations.** -/
theorem IsTranslationInvariant.ceDifferential_derivJet (hT : T.IsTranslationInvariant) (i : Fin n)
    {U : Set (EuclideanSpace ℝ (Fin n))} {d : ℤ} {O : Jet T.bundle}
    (hO : IsClassicalObservable U d O) :
    T.ceDifferential (derivJet i O) = derivJet i (T.ceDifferential O) := by
  refine (T.ceDifferential_mem (derivJet_mem hT.proj_eq i hO)).ext
    (derivJet_mem hT.proj_eq i (T.ceDifferential_mem hO)) fun m w hw => ?_
  have h1 := hasJetDeriv_translateJet (T.ceDifferential_mem hO) 0 i m w hw
  rw [translateJet_zero hT.proj_eq (derivJet_mem hT.proj_eq i (T.ceDifferential_mem hO))] at h1
  refine HasDerivAt.unique ?_ h1
  simp only [← hT.ceDifferential_translateJet, T.ceDifferential_apply _ hw]
  refine HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun π _ => ?_
  have h2 := hasJetDeriv_translateJet hO 0 i _ _
    (T.isSmoothKernel_ceArray (Finset.mem_antidiagonal.mp p.2) π hw)
  rwa [translateJet_zero hT.proj_eq (derivJet_mem hT.proj_eq i hO)] at h2

end LInfinityTheory

section Commute

variable {n : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))}

/-- Infinitesimal translations commute. -/
theorem derivJet_comm (hE : ∀ x y, E.proj x = E.proj y) (i j : Fin n)
    {U : Set (EuclideanSpace ℝ (Fin n))} {d : ℤ} {O : Jet E} (hO : IsClassicalObservable U d O) :
    derivJet i (derivJet j O) = derivJet j (derivJet i O) := by
  refine (derivJet_mem hE i (derivJet_mem hE j hO)).ext (derivJet_mem hE j (derivJet_mem hE i hO))
    fun m s hs => ?_
  have hj := (isLocalArrayMap_diagonalDeriv hE j).isSmoothKernel hs
  have h1 := hasJetDeriv_translateJet (derivJet_mem hE j hO) 0 i m s hs
  have h2 := hasJetDeriv_translateJet hO 0 i m _ hj
  rw [translateJet_zero hE (derivJet_mem hE i (derivJet_mem hE j hO))] at h1
  rw [translateJet_zero hE (derivJet_mem hE i hO)] at h2
  rw [derivJet_apply j _ hs]
  refine h1.unique ?_
  simpa only [translateJet_apply _ _ hs, translateJet_apply _ _ hj,
    derivJet_apply _ _ (hs.shiftKernel _), diagonalDeriv_shiftKernel] using h2

/-- Translations commute with infinitesimal ones. -/
theorem derivJet_translateJet (hE : ∀ x y, E.proj x = E.proj y) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) {U : Set (EuclideanSpace ℝ (Fin n))} {d : ℤ} {O : Jet E}
    (hO : IsClassicalObservable U d O) :
    derivJet i (translateJet x O) = translateJet x (derivJet i O) := by
  refine (derivJet_mem hE i (translateJet_mem hE x hO)).ext
    (translateJet_mem hE x (derivJet_mem hE i hO)) fun m s hs => ?_
  rw [derivJet_apply _ _ hs, translateJet_apply _ _ hs, translateJet_apply _ _
    ((isLocalArrayMap_diagonalDeriv hE i).isSmoothKernel hs), derivJet_apply _ _ (hs.shiftKernel x),
    diagonalDeriv_shiftKernel]

/-- Translations add up. -/
theorem translateJet_translateJet (x y : EuclideanSpace ℝ (Fin n)) (O : Jet E) :
    translateJet y (translateJet x O) = translateJet (x + y) O := by
  funext m s
  by_cases hs : IsSmoothKernel s
  · rw [translateJet_apply _ _ hs, translateJet_apply _ _ hs, translateJet_apply _ _
      (hs.shiftKernel y)]
    exact congrArg _ (funext fun z => congrArg s (funext fun j => by
      rw [add_assoc]))
  · simp [translateJet, onSmooth_of_not _ hs]

/-- Translations keep the unit. -/
theorem translateJet_observableOne (x : EuclideanSpace ℝ (Fin n)) :
    translateJet x (observableOne E) = observableOne E := by
  funext m s
  cases m with
  | zero =>
    rw [translateJet_apply _ _ (isSmoothKernel_zero_power s)]
    exact congrFun (congrArg s (Subsingleton.elim _ _)) _
  | succ m =>
    by_cases hs : IsSmoothKernel s
    · rw [translateJet_apply _ _ hs]
      rfl
    · simp [translateJet, onSmooth_of_not _ hs, observableOne]

end Commute

end BVTheory
