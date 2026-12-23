/-
Values of the fields at a point as classical observables, and the wave equation.
-/
import Canon.FieldTheory.BV.LocalLInfinity.Sanity
import Canon.FieldTheory.BV.Observables.Sanity
import Canon.Lemmas.FieldTheory.BV.Insertion.Brackets

/-!
# Values of the fields at a point

The value of one component of the fields at a point is a classical observable on the open sets
around that point.  The differential of that of the antifield is the equation of motion.
-/

namespace BVTheory.FieldValue

open FunctionalTests LInfinityTests
open scoped Manifold ContDiff
open Finset

noncomputable section

variable {n N : ℕ} {deg : Fin N → ℤ}

/-- The value of the component `a` of the fields at the point `x`, as a Taylor sequence. -/
def fieldValue (deg : Fin N → ℤ) (x : Space n) (a : Fin N) : Jet (trivialBundle n deg) :=
  fun k => evalAt (fun _ => x) fun α => if k = 1 ∧ ∀ i, α i = a then 1 else 0

/-- Only the coefficient of degree one is there. -/
theorem fieldValue_of_ne (x : Space n) (a : Fin N) {k : ℕ} (hk : k ≠ 1) :
    fieldValue deg x a k = 0 := by
  funext s
  simp [fieldValue, evalAt, hk]

/-- On a field it is the value. -/
theorem fieldValue_one (x : Space n) (a : Fin N) {s : Kernel (trivialBundle n deg) 1}
    (hs : IsSmoothKernel s) : fieldValue deg x a 1 s = s (fun _ => x) fun _ => a := by
  rw [fieldValue, evalAt_apply _ _ hs, Finset.sum_eq_single fun _ => a]
  · simp
  · intro α _ hα
    rw [if_neg fun h => hα (funext h.2), zero_mul]
  · simp

/-- It is an observable on the sets that contain the point, of the degree opposite to that of the
component. -/
theorem isClassicalObservable_fieldValue_iff (x : Space n) (a : Fin N) {U : Set (Space n)} {p : ℤ} :
    IsClassicalObservable U p (fieldValue deg x a) ↔ x ∈ U ∧ p = -deg a := by
  constructor
  · intro h
    have hx : distSupport (fieldValue deg x a 1) = {fun _ => x} :=
      distSupport_evalAt _ _ (α := fun _ => a) (by simp)
    obtain ⟨C, hC, -, hsub⟩ := h.hasCompactSupportIn 1
    refine ⟨hC (hsub (show (fun _ => x) ∈ distSupport (fieldValue deg x a 1) by rw [hx]; rfl) 0
      trivial), by_contra fun hp => ?_⟩
    obtain ⟨s, hs, -, hval⟩ := exists_isTestKernel deg (fun _ : Fin 1 => a) (p := fun _ => x)
      isOpen_univ trivial
    let t : Kernel (trivialBundle n deg) 1 := fun y β => if β = fun _ => a then s y β else 0
    have ht : IsTestKernel t := by
      refine ⟨contMDiff_pi_space.2 fun β => ?_, hs.2.mono fun y hy h => hy ?_⟩
      · by_cases hβ : β = fun _ => a
        · simpa only [t, if_pos hβ] using contMDiff_pi_space.1 hs.1 β
        · simpa only [t, if_neg hβ] using contMDiff_const
      · funext β
        simp [t, show s y = 0 from h]
    have h0 := h.isOfDegree 1 t ht fun y β hβ => if_neg fun e => hp (by
      subst e
      simp [FieldBundle.wordDegree] at hβ
      omega)
    rw [fieldValue_one x a ht.1] at h0
    simp [t, hval] at h0
  · rintro ⟨hx, rfl⟩
    refine ⟨fun k => isDistribution_evalAt _ _, fun k π s hs => ?_, fun k s hs h => ?_,
      fun k => ⟨{x}, Set.singleton_subset_iff.2 hx, isCompact_singleton,
        (distSupport_evalAt_subset _ _).trans (by rintro _ rfl i -; rfl)⟩⟩
    · by_cases hk : k = 1
      · subst hk
        obtain rfl : π = 1 := Subsingleton.elim _ _
        exact congrArg (fieldValue deg x a 1) (reindex_one s)
      · rw [fieldValue_of_ne x a hk]
        rfl
    · by_cases hk : k = 1
      · subst hk
        rw [fieldValue_one x a hs.1]
        exact h _ _ (by simp [FieldBundle.wordDegree])
      · rw [fieldValue_of_ne x a hk]
        rfl

/-- The Chevalley–Eilenberg differential of brackets `B` takes the value of the component `a` at `x`
to that of the brackets. -/
theorem sum_fieldValue_applyFirst {B : (k : ℕ) → MultiOp (trivialBundle n deg) k}
    (hB : ∀ k, IsInsertion 1 (B k)) (x : Space n) (a : Fin N) (m : ℕ)
    {w : Kernel (trivialBundle n deg) m} (hw : IsSmoothKernel w) :
    ∑ p : antidiagonal m, ∑ π ∈ shuffles p.1.1 p.1.2, fieldValue deg x a (1 + p.1.2)
      (applyFirst (B p.1.1) (reindex π (castKernel (mem_antidiagonal.mp p.2).symm w))) =
        B m w x a := by
  rw [Finset.sum_eq_single ⟨(m, 0), by simp⟩]
  · dsimp only
    rw [ObservablesTests.shuffles_zero_right, Finset.sum_singleton]
    refine (congrArg (fun v => fieldValue deg x a 1 (applyFirst (l := 0) (B m) v))
      (BVTheory.reindex_one w)).trans ?_
    refine (fieldValue_one x a ((hB m).isSmoothKernel_applyFirst (l := 0) hw)).trans ?_
    refine congrFun (congrFun (congrArg (B m) (funext fun y => funext fun α => ?_)) _) a
    exact congrArg₂ w (funext fun i => Fin.append_left y _ i)
      (funext fun i => Fin.append_left α _ i)
  · intro p _ hp
    refine Finset.sum_eq_zero fun π _ => ?_
    have h : p.1.1 + p.1.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
    have h2 : 1 + p.1.2 ≠ 1 := fun h2 =>
      hp (Subtype.ext (Prod.ext (show p.1.1 = m by omega) (show p.1.2 = 0 by omega)))
    rw [fieldValue_of_ne x a h2]
    rfl
  · simp

/-- The tensor product of two values reads an array at the two points. -/
theorem tensor_fieldValue (x y : Space n) (a b : Fin N) {s : Kernel (trivialBundle n deg) 2}
    (hs : IsSmoothKernel s) : tensor (fieldValue deg x a 1) (fieldValue deg y b 1) s =
      (-1 : ℝ) ^ (deg a * deg b) * s ![x, y] ![a, b] := by
  have hd : IsDistribution (fieldValue deg y b 1) := isDistribution_evalAt _ _
  have hc : IsCompact (distSupport (fieldValue deg y b 1)) :=
    isCompact_singleton.of_isClosed_subset (isClosed_distSupport _) (distSupport_evalAt_subset _ _)
  rw [tensor_apply]
  refine (fieldValue_one x a (isSmoothKernel_apply_tensorSlice hd hc hs)).trans
    ((fieldValue_one y b (hs.tensorSlice _ _)).trans ?_)
  rw [tensorSlice, show Fin.append (fun _ : Fin 1 => x) (fun _ : Fin 1 => y) = ![x, y] by
    funext i; fin_cases i <;> rfl, show Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) =
      ![a, b] by funext i; fin_cases i <;> rfl]
  simp [FieldBundle.wordDegree]

/-- The product of the values of `a` at `x` and of `b` at `y`, on an array in two places. -/
theorem observableMul_fieldValue (x y : Space n) (a b : Fin N)
    {s : Kernel (trivialBundle n deg) 2} (hs : IsSmoothKernel s) :
    observableMul (fieldValue deg x a) (fieldValue deg y b) 2 s =
      (-1 : ℝ) ^ (deg a * deg b) * s ![x, y] ![a, b] + s ![y, x] ![b, a] := by
  rw [ObservablesTests.observableMul_of_smooth _ _ hs]
  simp only [jetMul, Finset.sum_apply]
  rw [Finset.sum_eq_single ⟨(1, 1), by simp⟩]
  · show shuffleProduct (fieldValue deg x a 1) (fieldValue deg y b 1) s = _
    have he : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    simp only [shuffleProduct, shuffles_one_one, he]
    rw [Finset.sum_insert (by decide), Finset.sum_singleton,
      tensor_fieldValue _ _ _ _ (hs.reindex _), tensor_fieldValue _ _ _ _ (hs.reindex _)]
    simp [reindex, koszulSign, Function.comp_def, Fin.prod_univ_two]
    rw [← mul_assoc, mul_comm (deg b) (deg a), ← mul_zpow]
    norm_num
    exact congrArg₂ s (funext fun i => by fin_cases i <;> rfl)
      (funext fun i => by fin_cases i <;> rfl)
  · intro p _ hp
    rcases Classical.em (p.1.1 = 1) with h1 | h1
    · have h2 : p.1.2 ≠ 1 := fun h2 => hp (Subtype.ext (Prod.ext h1 h2))
      show shuffleProduct (fieldValue deg x a p.1.1) (fieldValue deg y b p.1.2) _ = 0
      rw [fieldValue_of_ne y b h2]
      exact Finset.sum_eq_zero fun _ _ => by
        show fieldValue deg x a p.1.1 (0 : Kernel (trivialBundle n deg) p.1.1) = 0
        simp [fieldValue, evalAt]
    · show shuffleProduct (fieldValue deg x a p.1.1) (fieldValue deg y b p.1.2) _ = 0
      rw [fieldValue_of_ne x a h1]
      exact Finset.sum_eq_zero fun _ _ => rfl
  · simp

/-! ### The wave equation -/

variable (c : ℕ → ℝ) (h0 : c 0 = 0) (x : Space 1)

/-- The differential of the value of a component at `x` is that of the brackets. -/
theorem ceDifferential_fieldValue (a : Fin 2) {m : ℕ} {w : Kernel (scalarBundle 1) m}
    (hw : IsSmoothKernel w) : (waveTheory c h0).ceDifferential (fieldValue ![0, 1] x a) m w =
      waveBracket c m (parity w) x a :=
  (if_pos hw).trans (sum_fieldValue_applyFirst (waveTheory c h0).isInsertion_bracket x a m
    (degreeTwist_one w ▸ hw.degreeTwist 1))

/-- For the scalar on the line with the action `∫ φ (-φ'') / 2 + V(φ)` the differential of the
antifield at `x` is the equation of motion there: first `-φ''(x)`. -/
theorem ceDifferential_antifield_one {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    (waveTheory c h0).ceDifferential (fieldValue ![0, 1] x 1) 1
      (fun y _ => φ (Models.coord (y 0))) = -deriv (deriv φ) (Models.coord x) := by
  refine (ceDifferential_fieldValue c h0 x 1 ((isSmoothKernel_iff _).2 (contDiff_pi.2 fun _ =>
    hφ.comp (Models.contDiff_coord.comp (contDiff_apply ℝ (Space 1) (0 : Fin 1)))))).trans
      ((waveBracket_one c _ x 1).trans ?_)
  simp [Models.negSecond, parity, FieldBundle.wordDegree, Models.coord_linePoint]

/-- Then the derivative of the potential. -/
theorem ceDifferential_antifield {m : ℕ} (hm : m ≠ 1) {w : Kernel (scalarBundle 1) m}
    (hw : IsSmoothKernel w) :
    (waveTheory c h0).ceDifferential (fieldValue ![0, 1] x 1) m w =
      c m * w (fun _ => x) fun _ => (0 : Fin 2) := by
  rw [ceDifferential_fieldValue c h0 x 1 hw, waveBracket_eq c hm]
  simp [potentialBracket, parity, FieldBundle.wordDegree]

end

end BVTheory.FieldValue
