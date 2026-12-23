/-
Translations of products of observables and their derivatives.
-/
import Canon.Lemmas.FieldTheory.BV.Translation.Shift

/-!
# Translations of products of observables

Translations are multiplicative on observables and depend smoothly on the vector; so infinitesimal
translations are derivations.  Products of independently translated observables are smooth in all
the vectors, with partial derivatives given by the infinitesimal translations of the factors.

## Main results

* `BVTheory.translateJet_observableMul`, `BVTheory.derivJet_observableMul`: the Leibniz rule.
* `BVTheory.isSmoothJetFamily_prodTranslates`, `BVTheory.hasJetDeriv_prodTranslates`: products of
  translates.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace BVTheory

variable {n k : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))}
  {U V : Set (EuclideanSpace ℝ (Fin n))} {d e : ℤ} {A B O : Jet E}

theorem IsSmoothKernel.shiftKernel {s : Kernel E k} (hs : IsSmoothKernel s)
    (x : EuclideanSpace ℝ (Fin n)) : IsSmoothKernel (shiftKernel x s) :=
  isSmoothKernel_iff_contDiff.2 ((isSmoothKernel_iff_contDiff.1 hs).comp (by fun_prop))

theorem diagonalDeriv_shiftKernel (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) {s : Kernel E k} :
    diagonalDeriv i (shiftKernel x s) = shiftKernel x (diagonalDeriv i s) := by
  funext y
  have h := fderiv_comp_add_right (𝕜 := ℝ) (f := s) (x := y) (fun _ => x)
  exact congrArg (· fun _ => EuclideanSpace.single i 1) h

/-- **Translates of an observable form a smooth family.** -/
theorem isSmoothJetFamily_translateJet (hO : IsClassicalObservable U d O) :
    IsSmoothJetFamily fun x => translateJet x O := by
  intro m Q _ _ _ τ hτ s hs
  have hsq : ∀ q, IsSmoothKernel (s q) := fun q =>
    isSmoothKernel_iff_contDiff.2 (hs.comp (contDiff_const.prodMk contDiff_id))
  simp only [translateJet_apply _ _ (hsq _)]
  exact (hO.isDistribution m).contDiff_apply (hO.hasCompactSupportIn m).isCompact_distSupport
    (hs.comp (contDiff_fst.prodMk (contDiff_pi.2 fun j =>
      ((contDiff_apply ℝ _ j).comp contDiff_snd).add (hτ.comp contDiff_fst))))

/-- The smooth arrays to which the first factor of a product is applied. -/
theorem isSmoothKernel_apply_append (hB : IsClassicalObservable V e B) {k l m : ℕ} (h : k + l = m)
    {s : Kernel E m} (hs : IsSmoothKernel s) (π : Equiv.Perm (Fin (k + l))) :
    IsSmoothKernel (fun x α => B l fun y β => (-1 : ℝ) ^ (E.wordDegree α * E.wordDegree β) *
      reindex π (castKernel h.symm s) (Fin.append x y) (Fin.append α β) : Kernel E k) := by
  have hf : ∀ α : Fin k → Fin E.size, ContDiff ℝ ∞ fun q : ℝ × (Fin k → EuclideanSpace ℝ (Fin n)) =>
      B l fun y β => (-1 : ℝ) ^ (E.wordDegree α * E.wordDegree β) *
        reindex π (castKernel h.symm s) (Fin.append q.2 y) (Fin.append α β) := fun α =>
    (hB.isDistribution l).contDiff_apply (hB.hasCompactSupportIn l).isCompact_distSupport
      (contDiff_append_family (Q := ℝ) h (s := fun _ => s)
        ((isSmoothKernel_iff_contDiff.1 hs).comp contDiff_snd) π α)
  exact isSmoothKernel_iff_contDiff.2 ((contDiff_pi.2 hf).comp
    ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id))

/-- The value of a product on a smooth array. -/
theorem observableMul_apply {m : ℕ} {s : Kernel E m} (hs : IsSmoothKernel s) :
    observableMul A B m s = ∑ p : Finset.antidiagonal m, ∑ π ∈ shuffles p.1.1 p.1.2,
      A p.1.1 fun x α => B p.1.2 fun y β => (-1 : ℝ) ^ (E.wordDegree α * E.wordDegree β) *
        reindex π (castKernel (Finset.mem_antidiagonal.mp p.2).symm s) (Fin.append x y)
          (Fin.append α β) := by
  simp only [observableMul, onSmooth_apply _ hs, jetMul, Finset.sum_apply, castFunctional,
    shuffleProduct, tensor]

theorem append_add_const {k l : ℕ} (y : Fin k → EuclideanSpace ℝ (Fin n))
    (z : Fin l → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin (k + l)) :
    Fin.append y z i + x = Fin.append (fun j => y j + x) (fun j => z j + x) i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

/-- **Translations are multiplicative.** -/
theorem translateJet_observableMul (hE : ∀ x y, E.proj x = E.proj y) (x : EuclideanSpace ℝ (Fin n))
    (hB : IsClassicalObservable V e B) :
    translateJet x (observableMul A B) = observableMul (translateJet x A) (translateJet x B) := by
  funext m s
  by_cases hs : IsSmoothKernel s
  · rw [translateJet_apply x _ hs, observableMul_apply (hs.shiftKernel x), observableMul_apply hs]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun π _ => ?_
    have hp := Finset.mem_antidiagonal.mp p.2
    rw [translateJet_apply x _ (isSmoothKernel_apply_append (translateJet_mem hE x hB) hp hs π)]
    refine congrArg _ (funext fun y => funext fun α => ?_)
    have hs' : IsSmoothKernel (fun z β => (-1 : ℝ) ^ (E.wordDegree α * E.wordDegree β) *
        reindex π (castKernel hp.symm s) (Fin.append (fun j => y j + x) z) (Fin.append α β) :
          Kernel E p.1.2) :=
      isSmoothKernel_iff_contDiff.2 ((contDiff_append_family (Q := ℝ) hp (s := fun _ => s)
        ((isSmoothKernel_iff_contDiff.1 hs).comp contDiff_snd) π α).comp
          ((contDiff_const (c := ((0 : ℝ), fun j => y j + x))).prodMk contDiff_id))
    refine Eq.trans ?_ (translateJet_apply x B hs').symm
    refine congrArg _ (funext fun z => funext fun β => congrArg _ ?_)
    exact congrArg (koszulSign π (Fin.append α β) * ·)
      (congrFun (congrArg s (funext fun i => append_add_const y z x _)) _)
  · simp [translateJet, observableMul, onSmooth_of_not _ hs]

/-- A curve of sequences of functionals has the given derivative on every smooth array. -/
def HasJetDeriv (X : ℝ → Jet E) (X' : Jet E) : Prop :=
  ∀ (m : ℕ) (s : Kernel E m), IsSmoothKernel s → HasDerivAt (fun r => X r m s) (X' m s) 0

/-- The derivative of the translates of an observable. -/
theorem hasJetDeriv_translateJet (hO : IsClassicalObservable U d O)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    HasJetDeriv (fun r => translateJet (x + r • EuclideanSpace.single i 1) O)
      (translateJet x (derivJet i O)) := by
  intro m s hs
  have hσ : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin n) × (Fin m → EuclideanSpace ℝ (Fin n)) =>
      shiftKernel p.1 s p.2 := (isSmoothKernel_iff_contDiff.1 hs).comp (contDiff_pi.2 fun j =>
    ((contDiff_apply ℝ _ j).comp contDiff_snd).add contDiff_fst)
  have hc := (hO.hasCompactSupportIn m).isCompact_distSupport
  have h1 := ((hO.isDistribution m).contDiff_apply hc (σ := fun x => shiftKernel x s)
    hσ).differentiable (by simp) x
  have h2 : HasDerivAt (fun r : ℝ => x + r • (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin n)))
      (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i 1 :
      EuclideanSpace ℝ (Fin n))).const_add x
  have h3 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun r : ℝ => x + r •
    (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin n))) (by simpa using h1.hasFDerivAt) h2
  simp only [translateJet_apply _ _ hs]
  refine h3.congr_deriv ?_
  rw [(hO.isDistribution m).fderiv_apply hc (σ := fun x => shiftKernel x s) hσ,
    derivJet_apply _ _ (hs.shiftKernel x), diagonalDeriv_shiftKernel]
  refine congrArg _ (funext fun y => ?_)
  have h4 := ((isSmoothKernel_iff_contDiff.1 hs).differentiable (by simp)
    (fun j => y j + x)).hasFDerivAt
  have h5 : HasFDerivAt (fun (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) => y j + x)
      (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ _) x :=
    hasFDerivAt_pi.2 fun j => (hasFDerivAt_id x).const_add _
  exact congrArg (· (EuclideanSpace.single i 1)) (h4.comp x h5).fderiv

/-- The derivative of a product with a fixed second factor. -/
theorem HasJetDeriv.mul_right {X : ℝ → Jet E} {X' : Jet E} (hX : HasJetDeriv X X')
    (hB : IsClassicalObservable V e B) :
    HasJetDeriv (fun r => observableMul (X r) B) (observableMul X' B) := by
  intro m s hs
  simp only [observableMul_apply hs]
  exact HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun π _ =>
    hX _ _ (isSmoothKernel_apply_append hB (Finset.mem_antidiagonal.mp p.2) hs π)

/-- The derivative of a product with a fixed first factor. -/
theorem HasJetDeriv.mul_left {X : ℝ → Jet E} {X' : Jet E} (hX : HasJetDeriv X X')
    (hXm : ∀ r, IsClassicalObservable U d (X r)) (hX' : IsClassicalObservable U d X')
    (hB : IsClassicalObservable V e B) :
    HasJetDeriv (fun r => observableMul B (X r)) (observableMul B X') := by
  intro m s hs
  simp only [observableMul_comm hB (hXm _), observableMul_comm hB hX']
  have h := (hX.mul_right hB m s hs).const_mul (((e * d).negOnePow : ℤ) : ℝ)
  simpa [Units.smul_def] using h

theorem IsClassicalObservable.of_subset (hO : IsClassicalObservable U d O) (h : U ⊆ V) :
    IsClassicalObservable V d O :=
  isClassicalObservable_of_coeff fun k => observableTerms_mono h (hO.coeff k)

/-- Two sequences of functionals that vanish off the smooth arrays agree if they do on these. -/
theorem IsClassicalObservable.ext (hA : IsClassicalObservable U d A)
    (hB : IsClassicalObservable V e B)
    (h : ∀ (m : ℕ) (s : Kernel E m), IsSmoothKernel s → A m s = B m s) : A = B := by
  funext m s
  by_cases hs : IsSmoothKernel s
  · exact h m s hs
  · rw [(hA.isDistribution m).apply_of_not_isAdmissible s fun h => hs h.1,
      (hB.isDistribution m).apply_of_not_isAdmissible s fun h => hs h.1]

/-- The translation by zero. -/
theorem translateJet_zero (hE : ∀ x y, E.proj x = E.proj y) (hO : IsClassicalObservable U d O) :
    translateJet 0 O = O :=
  (translateJet_mem hE 0 hO).ext hO fun m s hs => by
    rw [translateJet_apply 0 O hs]
    exact congrArg _ (funext fun y => by simp [shiftKernel])

/-- Smooth families stay smooth in new parameters. -/
theorem IsSmoothJetFamily.comp {P P' : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup P'] [NormedSpace ℝ P'] {X : P → Jet E} (hX : IsSmoothJetFamily X)
    {τ : P' → P} (hτ : ContDiff ℝ ∞ τ) : IsSmoothJetFamily fun t => X (τ t) :=
  fun m Q _ _ _ τ' hτ' s hs => hX m Q (τ ∘ τ') (hτ.comp hτ') s hs

/-- A smooth family is smooth on every smooth array. -/
theorem IsSmoothJetFamily.contDiff {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {X : P → Jet E} (hX : IsSmoothJetFamily X) {m : ℕ} {s : Kernel E m}
    (hs : IsSmoothKernel s) : ContDiff ℝ ∞ fun t => X t m s :=
  hX m P id contDiff_id (fun _ => s) ((isSmoothKernel_iff_contDiff.1 hs).comp contDiff_snd)

/-- **Infinitesimal translations are derivations.** -/
theorem derivJet_observableMul (hE : ∀ x y, E.proj x = E.proj y) (i : Fin n)
    (hA : IsClassicalObservable U d A) (hB : IsClassicalObservable U e B) :
    derivJet i (observableMul A B) =
      observableMul (derivJet i A) B + observableMul A (derivJet i B) := by
  have hAB := derivJet_mem hE i (observableMul_mem hA hB)
  have h1 := observableMul_mem (derivJet_mem hE i hA) hB
  have h2 := observableMul_mem hA (derivJet_mem hE i hB)
  refine hAB.ext (isClassicalObservable_of_coeff fun k => add_mem (h1.coeff k) (h2.coeff k))
    fun m s hs => ?_
  let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  let f : ℝ × ℝ → ℝ := fun p =>
    observableMul (translateJet (0 + p.1 • v) A) (translateJet (0 + p.2 • v) B) m s
  have hf : ContDiff ℝ ∞ f := IsSmoothJetFamily.contDiff
    (((isSmoothJetFamily_translateJet hA).comp (τ := fun p : ℝ × ℝ => 0 + p.1 • v)
      (contDiff_const.add (contDiff_fst.smul contDiff_const))).mul
    ((isSmoothJetFamily_translateJet hB).comp (τ := fun p : ℝ × ℝ => 0 + p.2 • v)
      (contDiff_const.add (contDiff_snd.smul contDiff_const)))) hs
  have hl : ∀ w : ℝ × ℝ, HasDerivAt (fun r : ℝ => f (r • w)) (fderiv ℝ f 0 w) 0 := fun w => by
    have h := (hasDerivAt_id (0 : ℝ)).smul_const w
    rw [one_smul] at h
    have h0 : HasFDerivAt f (fderiv ℝ f 0) ((0 : ℝ) • w) := by
      rw [zero_smul]
      exact (hf.differentiable (by simp) 0).hasFDerivAt
    exact h0.comp_hasDerivAt (0 : ℝ) h
  have e1 : fderiv ℝ f 0 (1, 0) = observableMul (derivJet i A) B m s := by
    refine (hl (1, 0)).unique ?_
    have h := ((hasJetDeriv_translateJet hA 0 i).mul_right hB) m s hs
    rw [translateJet_zero hE (derivJet_mem hE i hA)] at h
    simpa [f, translateJet_zero hE hB] using h
  have e2 : fderiv ℝ f 0 (0, 1) = observableMul A (derivJet i B) m s := by
    refine (hl (0, 1)).unique ?_
    have h := ((hasJetDeriv_translateJet hB 0 i).mul_left
      (fun r => (translateJet_mem hE _ hB).of_subset (subset_univ _))
      ((translateJet_mem hE 0 (derivJet_mem hE i hB)).of_subset (subset_univ _)) hA) m s hs
    rw [translateJet_zero hE (derivJet_mem hE i hB)] at h
    simpa [f, translateJet_zero hE hA] using h
  have h3 := hl (1, 1)
  have h4 := hasJetDeriv_translateJet (observableMul_mem hA hB) 0 i m s hs
  rw [translateJet_zero hE hAB] at h4
  simp only [translateJet_observableMul hE _ hB] at h4
  rw [Pi.add_apply, Pi.add_apply, ← e1, ← e2, ← map_add]
  refine h4.unique ?_
  simpa [f] using h3

/-- The product of translates of several observables. -/
def prodTranslates : ∀ {k : ℕ}, (Fin k → Jet E) → (Fin k → EuclideanSpace ℝ (Fin n)) → Jet E
  | 0, _, _ => observableOne E
  | _ + 1, A, x => observableMul (translateJet (x 0) (A 0))
      (prodTranslates (fun j => A j.succ) fun j => x j.succ)

theorem prodTranslates_eq_foldr {k : ℕ} (A : Fin k → Jet E)
    (x : Fin k → EuclideanSpace ℝ (Fin n)) : prodTranslates A x =
      (List.ofFn fun j => translateJet (x j) (A j)).foldr observableMul (observableOne E) := by
  induction k with
  | zero => simp [prodTranslates]
  | succ k ih => simp [prodTranslates, List.ofFn_succ, ih]

theorem prodTranslates_mem_of {k : ℕ} {A : Fin k → Jet E} {p : Fin k → ℤ}
    {x : Fin k → EuclideanSpace ℝ (Fin n)}
    (hA : ∀ j, IsClassicalObservable U (p j) (translateJet (x j) (A j))) :
    IsClassicalObservable U (∑ j, p j) (prodTranslates A x) := by
  induction k with
  | zero =>
    rw [Fin.sum_univ_zero]
    exact observableOne_mem U
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    exact observableMul_mem (hA 0) (ih fun j => hA j.succ)

theorem prodTranslates_mem (hE : ∀ x y, E.proj x = E.proj y) {k : ℕ} {A : Fin k → Jet E}
    {p : Fin k → ℤ} (hA : ∀ j, IsClassicalObservable univ (p j) (A j))
    (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    IsClassicalObservable univ (∑ j, p j) (prodTranslates A x) :=
  prodTranslates_mem_of fun j => (translateJet_mem hE _ (hA j)).of_subset (subset_univ _)

/-- **Products of translates depend smoothly on all the vectors.** -/
theorem isSmoothJetFamily_prodTranslates {k : ℕ} {A : Fin k → Jet E}
    {p : Fin k → ℤ} (hA : ∀ j, IsClassicalObservable univ (p j) (A j)) :
    IsSmoothJetFamily (prodTranslates A) := by
  induction k with
  | zero =>
    have h := observableOne_mem (E := E) univ
    exact isSmoothJetFamily_const h.isDistribution fun k =>
      (h.hasCompactSupportIn k).isCompact_distSupport
  | succ k ih =>
    exact ((isSmoothJetFamily_translateJet (hA 0)).comp (contDiff_apply ℝ _ 0)).mul
      ((ih fun j => hA j.succ).comp (contDiff_pi.2 fun j => contDiff_apply ℝ _ j.succ))

theorem mem_update_derivJet (hE : ∀ x y, E.proj x = E.proj y) {k : ℕ} {A : Fin k → Jet E}
    {p : Fin k → ℤ} (hA : ∀ j, IsClassicalObservable U (p j) (A j)) (j : Fin k) (i : Fin n)
    (l : Fin k) : IsClassicalObservable U (p l) (Function.update A j (derivJet i (A j)) l) := by
  rcases eq_or_ne l j with rfl | h
  · rw [Function.update_self]
    exact derivJet_mem hE i (hA l)
  · rw [Function.update_of_ne h]
    exact hA l

/-- **The partial derivatives of products of translates.** -/
theorem hasJetDeriv_prodTranslates (hE : ∀ x y, E.proj x = E.proj y) {k : ℕ} {A : Fin k → Jet E}
    {p : Fin k → ℤ} (hA : ∀ j, IsClassicalObservable univ (p j) (A j))
    (x : Fin k → EuclideanSpace ℝ (Fin n)) (j : Fin k) (i : Fin n) :
    HasJetDeriv (fun r => prodTranslates A
        (x + r • (Pi.single j (EuclideanSpace.single i 1) : Fin k → EuclideanSpace ℝ (Fin n))))
      (prodTranslates (Function.update A j (derivJet i (A j))) x) := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · have h := (hasJetDeriv_translateJet (hA 0) (x 0) i).mul_right
        (prodTranslates_mem hE (fun j => hA j.succ) fun j => x j.succ)
      simpa [prodTranslates, Function.update_of_ne] using h
    · have h := (ih (fun j => hA j.succ) (fun j => x j.succ) j).mul_left
        (fun r => prodTranslates_mem hE (fun j => hA j.succ) _)
        (prodTranslates_mem hE (mem_update_derivJet hE (fun j => hA j.succ) j i) _)
        (translateJet_mem hE (x 0) (hA 0))
      have e1 : ∀ r : ℝ, (fun l : Fin k => (x + r • (Pi.single j.succ (EuclideanSpace.single i 1) :
          Fin (k + 1) → EuclideanSpace ℝ (Fin n))) l.succ) = (fun l => x l.succ) +
            r • (Pi.single j (EuclideanSpace.single i 1) : Fin k → EuclideanSpace ℝ (Fin n)) :=
          fun r => by
        funext l
        rcases eq_or_ne l j with rfl | hl
        · simp
        · simp [hl]
      have e2 : (fun l : Fin k => Function.update A j.succ (derivJet i (A j.succ)) l.succ) =
          Function.update (fun l => A l.succ) j (derivJet i (A j.succ)) := by
        funext l
        rcases eq_or_ne l j with rfl | hl
        · simp
        · simp [hl]
      have e3 : ∀ r : ℝ, (x + r • (Pi.single j.succ (EuclideanSpace.single i 1) :
          Fin (k + 1) → EuclideanSpace ℝ (Fin n))) 0 = x 0 := fun r => by simp
      simp only [prodTranslates]
      simpa only [e1, e2, e3, Function.update_of_ne (Fin.succ_ne_zero j).symm] using h

end BVTheory
