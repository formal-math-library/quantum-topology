/-
Observables that no smaller ball carries, for a theory and a retract of it.
-/
import Canon.Lemmas.FieldTheory.BV.StrictMap
import Canon.Lemmas.FieldTheory.LocalConstancy.FadingCycles

/-!
# Fading cycles and retracts of theories

A closed observable that no smaller ball carries, detected by cycles, gives such an observable for
every theory of which the first one is a retract by strict maps along linear maps that do not raise
the norm.

## Main definitions

* `BVTheory.LInfinityTheory.FadingCycles.ofRetract`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace BVTheory

variable {n n' k : ℕ}

/-- Arrays in other points and letters are not larger. -/
theorem norm_iteratedFDeriv_substArray_le {E : FieldBundle n (EuclideanSpace ℝ (Fin n))}
    {E' : FieldBundle n' (EuclideanSpace ℝ (Fin n'))} {s : Kernel E k} (hs : IsSmoothKernel s)
    {κ : EuclideanSpace ℝ (Fin n') →L[ℝ] EuclideanSpace ℝ (Fin n)} (hκ : ∀ x, ‖κ x‖ ≤ ‖x‖)
    (p : Fin E'.size → Option (Fin E.size)) (i : ℕ) (x : Fin k → EuclideanSpace ℝ (Fin n')) :
    ‖iteratedFDeriv ℝ i (substArray (E' := E') κ p k s) x‖ ≤ ‖iteratedFDeriv ℝ i s (κ ∘ x)‖ := by
  classical
  let P : (Fin k → EuclideanSpace ℝ (Fin n')) →L[ℝ] Fin k → EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.pi fun j => κ.comp (ContinuousLinearMap.proj j)
  let Q : ((Fin k → Fin E.size) → ℝ) →L[ℝ] (Fin k → Fin E'.size) → ℝ :=
    ContinuousLinearMap.pi fun β => if h : ∀ i, (p (β i)).isSome then
      ContinuousLinearMap.proj fun i => (p (β i)).get (h i) else 0
  have hP : ‖P‖ ≤ 1 := P.opNorm_le_bound zero_le_one fun v => by
    rw [one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => (hκ _).trans (norm_le_pi_norm v j)
  have hQ : ‖Q‖ ≤ 1 := Q.opNorm_le_bound zero_le_one fun v => by
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun β => ?_
    by_cases h : ∀ i, (p (β i)).isSome
    · simpa [Q, h] using norm_le_pi_norm v _
    · simp [Q, h]
  have hs' := isSmoothKernel_iff_contDiff.1 hs
  have e : substArray (E' := E') κ p k s = Q ∘ s ∘ P := by
    funext y β
    by_cases h : ∀ i, (p (β i)).isSome
    · simp [Q, P, substArray, h]
      rfl
    · simp [Q, P, substArray, h]
  rw [e, Q.iteratedFDeriv_comp_left (hs'.comp P.contDiff).contDiffAt (mod_cast le_top),
    P.iteratedFDeriv_comp_right hs' x (mod_cast le_top)]
  refine (Q.norm_compContinuousMultilinearMap_le _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) hQ).trans ?_
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
    fun _ _ => hP)

namespace LInfinityTheory

namespace FadingCycles

variable {T : LInfinityTheory n (EuclideanSpace ℝ (Fin n))}
  {T' : LInfinityTheory n' (EuclideanSpace ℝ (Fin n'))}
  {κ : EuclideanSpace ℝ (Fin n') →L[ℝ] EuclideanSpace ℝ (Fin n)}
  {κ' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n')}
  {p : Fin T'.bundle.size → Option (Fin T.bundle.size)}
  {p' : Fin T.bundle.size → Option (Fin T'.bundle.size)}

/-- **Fading cycles of a retract** of a theory are such cycles of the theory. -/
def ofRetract (c : T.FadingCycles) (h : IsStrictMap T T' κ p) (h' : IsStrictMap T' T κ' p')
    (hκ : ∀ x, ‖κ x‖ ≤ ‖x‖) (hκ' : ∀ x, ‖κ' x‖ ≤ ‖x‖) (hκκ' : ∀ x, κ (κ' x) = x)
    (hpp' : ∀ a, (p' a).bind p = some a) : T'.FadingCycles where
  degree := c.degree
  arity := c.arity
  array j := substArray κ p c.arity (c.array j)
  observable := substJet κ' p' c.observable
  isSmoothKernel j :=
    (isLocalArrayMap_substArray h.proj_eq h.proj_eq' h.contMDiff p _).isSmoothKernel
      (c.isSmoothKernel j)
  ceDifferential_array j B hB := by
    have h1 := congrFun (congrFun (h.ceDifferential_substJet B) c.arity) (c.array j)
    rw [substJet, onSmooth_apply _ (c.isSmoothKernel j)] at h1
    rw [← h1]
    exact c.ceDifferential_array j _ (h.substJet_mem (fun x hx => by
      rw [mem_ball_zero_iff] at hx ⊢
      exact (hκ x).trans_lt hx) hB)
  fades L hL hLc i ε hε := by
    have hc : Continuous fun x : Fin c.arity → EuclideanSpace ℝ (Fin n') => κ ∘ x :=
      continuous_pi fun j => κ.continuous.comp (continuous_apply j)
    refine (c.fades _ ?_ (hLc.image hc) i ε hε).mono fun j hj x hx => ?_
    · rintro _ ⟨x, hx, rfl⟩ j -
      have := hL hx j trivial
      rw [mem_ball_zero_iff] at this ⊢
      exact (hκ _).trans_lt this
    · exact (norm_iteratedFDeriv_substArray_le (c.isSmoothKernel j) hκ p i x).trans
        (hj _ ⟨x, hx, rfl⟩)
  isClassicalObservable := h'.substJet_mem (fun x hx => by
    rw [mem_ball_zero_iff] at hx ⊢
    exact (hκ' x).trans_lt hx) c.isClassicalObservable
  ceDifferential_observable := by
    rw [h'.ceDifferential_substJet, c.ceDifferential_observable]
    funext m s
    by_cases hs : IsSmoothKernel s
    · exact onSmooth_apply _ hs
    · exact onSmooth_of_not _ hs
  one_le j := by
    have e : substArray κ' p' c.arity (substArray κ p c.arity (c.array j)) = c.array j := by
      funext x α
      choose β h1 h2 using fun i => Option.bind_eq_some_iff.1 (hpp' (α i))
      rw [substArray_eq _ _ h1, substArray_eq _ _ h2]
      exact congrArg (c.array j · α) (funext fun i => hκκ' (x i))
    rw [substJet, onSmooth_apply _
      ((isLocalArrayMap_substArray h.proj_eq h.proj_eq' h.contMDiff p _).isSmoothKernel
        (c.isSmoothKernel j)), e]
    exact c.one_le j

end FadingCycles

end LInfinityTheory

end BVTheory
