/-
Smooth families of functionals on fields over Euclidean space and their products.
-/
import Canon.Lemmas.FieldTheory.BV.Euclidean.Smooth
import Canon.Lemmas.FieldTheory.BV.ObservableMul
import Canon.Lemmas.Manifold.FamilyIncrement

/-!
# Smooth families of observables

A functional with compact support takes smooth families of arrays to smooth functions, whose
derivatives are its values at the derivatives of the family.  A family of sequences of functionals
is smooth when it does the same while it moves itself; products of smooth families are smooth.

## Main definitions

* `BVTheory.IsSmoothJetFamily`: smooth families of sequences of functionals.

## Main results

* `BVTheory.IsDistribution.fderiv_apply`: the derivative of a functional along a family.
* `BVTheory.IsSmoothJetFamily.mul`: products of smooth families.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace BVTheory

variable {n k : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {F : Functional E k}

/-- A functional with compact support takes smooth families to smooth functions. -/
theorem IsDistribution.contDiff_apply (hF : IsDistribution F) (hFc : IsCompact (distSupport F))
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {σ : P → Kernel E k}
    (hσ : ContDiff ℝ ∞ fun p : P × (Fin k → EuclideanSpace ℝ (Fin n)) => σ p.1 p.2) :
    ContDiff ℝ ∞ fun t => F (σ t) := by
  have h := hF.contDiff_family (Module.finrank ℝ P) (fun t => σ (toEuclidean.symm t))
    (contMDiff_family_iff_contDiff.2 (hσ.comp
      ((toEuclidean.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd))) fun _ =>
    ⟨univ, Filter.univ_mem, _, hFc, fun _ _ => inter_subset_right⟩
  simpa [Function.comp_def] using h.comp (toEuclidean (E := P)).contDiff

/-- The derivative of a functional along a smooth family is its value at the derivative of the
family. -/
theorem IsDistribution.fderiv_apply (hF : IsDistribution F) (hFc : IsCompact (distSupport F))
    {m : ℕ} {σ : EuclideanSpace ℝ (Fin m) → Kernel E k}
    (hσ : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin m) × (Fin k → EuclideanSpace ℝ (Fin n)) =>
      σ p.1 p.2) (t : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    fderiv ℝ (fun t => F (σ t)) t (EuclideanSpace.single i 1) =
      F fun y => fderiv ℝ (fun p => σ p y) t (EuclideanSpace.single i 1) := by
  obtain ⟨Q, hQ, hinc, hQ0, -⟩ := Manifold.exists_increments
    (I := 𝓘(ℝ, Fin k → EuclideanSpace ℝ (Fin n))) (f := fun p : EuclideanSpace ℝ (Fin m) ×
      (Fin k → EuclideanSpace ℝ (Fin n)) => σ p.1 p.2) (by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact hσ.contMDiff) t
  have hQ' : ∀ j, ContDiff ℝ ∞ (Q j) := fun j => by
    have h := hQ j
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiff
  have hs : ∀ j h, IsSmoothKernel (fun y => Q j (h, y) : Kernel E k) := fun j h =>
    isSmoothKernel_iff_contDiff.2 ((hQ' j).comp (contDiff_const.prodMk contDiff_id))
  have hst : IsSmoothKernel (σ t) :=
    isSmoothKernel_iff_contDiff.2 (hσ.comp (contDiff_const.prodMk contDiff_id))
  have key : ∀ h : EuclideanSpace ℝ (Fin m),
      F (σ (t + h)) = F (σ t) + ∑ j, h j * F fun y => Q j (h, y) := fun h => by
    have e : σ (t + h) = σ t + ∑ j, h j • (fun y => Q j (h, y) : Kernel E k) := by
      funext y
      rw [hinc h y, Pi.add_apply, Finset.sum_apply]
      rfl
    rw [e, hF.map_add _ _ ((isAdmissible_iff hFc).2 hst) ((isAdmissible_iff hFc).2
      (isSmoothKernel_sum _ fun j _ => (hs j h).const_smul _)), hF.map_sum hFc _
      fun j _ => (hs j h).const_smul _]
    exact congrArg _ (Finset.sum_congr rfl fun j _ =>
      hF.map_smul _ _ ((isAdmissible_iff hFc).2 (hs j h)))
  have hd : HasFDerivAt (fun h => F (σ (t + h))) (∑ j, (F fun y => Q j (0, y)) •
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)) 0 := by
    have h1 : ∀ j, HasFDerivAt (fun h : EuclideanSpace ℝ (Fin m) => h j * F fun y => Q j (h, y))
        ((F fun y => Q j (0, y)) • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)) 0 :=
      fun j => by
      have h2 := ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).hasFDerivAt
        (x := 0)).fun_mul (((hF.contDiff_apply hFc (σ := fun h y => Q j (h, y))
          (hQ' j)).differentiable (by simp) 0).hasFDerivAt)
      simpa using h2
    simp only [key]
    simpa using (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => h1 j).const_add (F (σ t))
  have h4 : fderiv ℝ (fun h => F (σ (t + h))) 0 = fderiv ℝ (fun t => F (σ t)) t := by
    simpa using fderiv_comp_add_left (f := fun t => F (σ t)) (x := (0 : EuclideanSpace ℝ (Fin m))) t
  rw [← h4, hd.fderiv]
  simp [hQ0]

/-- A family of sequences of functionals is smooth when its coefficients take smooth families of
arrays to smooth functions, while the parameter moves as well. -/
def IsSmoothJetFamily {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (O : P → Jet E) :
    Prop :=
  ∀ (m : ℕ) (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (τ : Q → P) (_ : ContDiff ℝ ∞ τ) (s : Q → Kernel E m)
    (_ : ContDiff ℝ ∞ fun p : Q × (Fin m → EuclideanSpace ℝ (Fin n)) => s p.1 p.2),
    ContDiff ℝ ∞ fun q => O (τ q) m (s q)

/-- A family of arrays on a power in the form of smooth coordinates. -/
theorem contDiff_append_family {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {k l m : ℕ}
    (h : k + l = m) {s : Q → Kernel E m}
    (hs : ContDiff ℝ ∞ fun p : Q × (Fin m → EuclideanSpace ℝ (Fin n)) => s p.1 p.2)
    (π : Equiv.Perm (Fin (k + l))) (α : Fin k → Fin E.size) :
    ContDiff ℝ ∞ fun p : (Q × (Fin k → EuclideanSpace ℝ (Fin n))) ×
      (Fin l → EuclideanSpace ℝ (Fin n)) => (fun β => (-1 : ℝ) ^ (E.wordDegree α * E.wordDegree β) *
        reindex π (castKernel h.symm (s p.1.1)) (Fin.append p.1.2 p.2) (Fin.append α β) :
          (Fin l → Fin E.size) → ℝ) := by
  subst h
  refine contDiff_pi.2 fun β => contDiff_const.mul (contDiff_const.mul ?_)
  refine (contDiff_pi.1 hs _).comp ((contDiff_fst.comp contDiff_fst).prodMk
    (contDiff_pi.2 fun i => ?_))
  show ContDiff ℝ ∞ fun p : (Q × (Fin k → EuclideanSpace ℝ (Fin n))) ×
      (Fin l → EuclideanSpace ℝ (Fin n)) => Fin.append p.1.2 p.2 (π i)
  refine Fin.addCases (motive := fun j => ContDiff ℝ ∞ fun p :
    (Q × (Fin k → EuclideanSpace ℝ (Fin n))) × (Fin l → EuclideanSpace ℝ (Fin n)) =>
      Fin.append p.1.2 p.2 j) (fun j => ?_) (fun j => ?_) (π i)
  · simp only [Fin.append_left]
    exact (contDiff_apply ℝ _ j).comp (contDiff_snd.comp contDiff_fst)
  · simp only [Fin.append_right]
    exact (contDiff_apply ℝ _ j).comp contDiff_snd

/-- **Products of smooth families are smooth.** -/
theorem IsSmoothJetFamily.mul {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {O O' : P → Jet E} (hO : IsSmoothJetFamily O) (hO' : IsSmoothJetFamily O') :
    IsSmoothJetFamily fun t => observableMul (O t) (O' t) := by
  intro m Q _ _ _ τ hτ s hs
  have hsq : ∀ q, IsSmoothKernel (s q) := fun q =>
    isSmoothKernel_iff_contDiff.2 (hs.comp (contDiff_const.prodMk contDiff_id))
  simp only [observableMul, onSmooth_apply _ (hsq _), jetMul, Finset.sum_apply, castFunctional,
    shuffleProduct, tensor]
  refine ContDiff.sum fun p _ => ContDiff.sum fun π _ => ?_
  have hp := Finset.mem_antidiagonal.mp p.2
  refine hO p.1.1 Q τ hτ _ (contDiff_pi.2 fun α => ?_)
  exact hO' p.1.2 (Q × (Fin p.1.1 → EuclideanSpace ℝ (Fin n))) (fun q => τ q.1)
    (hτ.comp contDiff_fst) _ (contDiff_append_family hp hs π α)

/-- A sequence of functionals with compact support is a smooth constant family. -/
theorem isSmoothJetFamily_const {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {O : Jet E}
    (hO : ∀ k, IsDistribution (O k)) (hOc : ∀ k, IsCompact (distSupport (O k))) :
    IsSmoothJetFamily fun _ : P => O :=
  fun m _ _ _ _ _ _ _ hs => (hO m).contDiff_apply (hOc m) hs

end BVTheory
