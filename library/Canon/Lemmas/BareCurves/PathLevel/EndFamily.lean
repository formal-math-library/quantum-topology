/-
Lemmas only: paths of perturbations with a given perturbation at one end.
-/
import Canon.Lemmas.BareCurves.Exact.MixedStructure
import Canon.Lemmas.BareCurves.NaturalOperations
import Canon.Lemmas.BareCurves.StructureNorm
import Canon.Lemmas.BareCurves.Value.Basic
import Canon.Lemmas.FurtherProofs.SkeinCount.ConstantPerturbation

/-!
# Paths with a given end

Let the form and the almost complex structure of a path be constant near one end.  A perturbation
there is given by coefficients, which can be cut off and carried to other structures.  So it is the
end of a path of perturbations.

## Main definitions

* `BareCurves.carriedField`: an almost complex structure, carried to another one.
* `BareCurves.Family.withEnd`: the path with a given end.
-/

open Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Carried structures as a function of four endomorphisms. -/
private def carried (a : Fin 4 → E →L[ℝ] E) : E →L[ℝ] E :=
  conjugateStructure (a 0) (a 3 * correction (a 1) 0 (a 2))

private theorem carried_eq {a : Fin 4 → E →L[ℝ] E} {s : ℝ} (h : a 3 = s • 1) :
    carried a = conjugateStructure (a 0) (s • coefficient (a 1) (a 2)) := by
  rw [carried, h, correction, conjugateStructure_zero, add_zero, mul_one, smul_one_mul]

private theorem carried_conj (T : E ≃L[ℝ] E) (a : Fin 4 → E →L[ℝ] E) :
    carried (fun j => (T : E →L[ℝ] E) ∘L a j ∘L (T.symm : E →L[ℝ] E)) =
      (T : E →L[ℝ] E) ∘L carried a ∘L (T.symm : E →L[ℝ] E) := by
  show carried (fun j => T.conjContinuousAlgEquiv (a j)) = T.conjContinuousAlgEquiv (carried a)
  simp only [carried, correction, coefficient, conjugateStructure, map_add, map_sub, map_mul,
    map_one, map_ringInverse, add_zero, mul_one]

private theorem contDiffAt_carried [CompleteSpace E] {a : Fin 4 → E →L[ℝ] E}
    (h1 : IsUnit (a 1 + a 2)) (h2 : IsUnit (1 + a 3 * coefficient (a 1) (a 2))) :
    ContDiffAt ℝ ∞ carried a := by
  have h (j : Fin 4) : ContDiffAt ℝ ∞ (fun a : Fin 4 → E →L[ℝ] E => a j) a :=
    (contDiff_apply ℝ _ j).contDiffAt
  have h4 : ContDiffAt ℝ ∞ (fun a : Fin 4 → E →L[ℝ] E => correction (a 1) 0 (a 2)) a :=
    (contDiffAt_correction (by simp) (by rwa [conjugateStructure_zero])).comp a
      (f := fun a : Fin 4 → E →L[ℝ] E => (a 1, 0, a 2))
      ((h 1).prodMk (contDiffAt_const.prodMk (h 2)))
  refine (contDiffAt_conjugateStructure ?_).comp a (f := fun a : Fin 4 → E →L[ℝ] E =>
    (a 0, a 3 * correction (a 1) 0 (a 2))) ((h 0).prodMk ((h 3).mul h4))
  rwa [correction, conjugateStructure_zero, add_zero, mul_one]

end Pointwise

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X]

/-- The structure `C`, **carried** from `B` to `A` and multiplied by `s`: the structure `A`, moved
by `s` times the coefficient of `C` with respect to `B`. -/
def carriedField (A B C : EndoField E X) (s : ℝ) : EndoField E X := fun x =>
  conjugateStructure (E := E) (structureAt A x)
    (s • coefficient (structureAt B x) (structureAt C x))

theorem carriedField_zero (A B C : EndoField E X) : carriedField A B C 0 = A := by
  funext x
  rw [carriedField, zero_smul, conjugateStructure_zero]
  rfl

theorem carriedField_of_eq {A B C : EndoField E X} {x : X} (h : C x = B x) (s : ℝ) :
    carriedField A B C s x = A x := by
  have h' : structureAt C x = structureAt B x := h
  rw [carriedField, coefficient, h', sub_self, mul_zero, smul_zero, conjugateStructure_zero]
  rfl

variable [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J A C : EndoField E X} {x : X} {δ s : ℝ}

section Within

variable (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 4)
  (hC : IsWithin σ J δ x (C x) (J x))
include hJ hσ hδ hδ' hC

theorem isUnit_structureAt_add_of_isWithin : IsUnit (structureAt J x + structureAt C x) :=
  isUnit_add (a := 0) (J := structureAt J x) (structureNorm_apply hσ hJ)
    (fun _ => eq_zero_of_structureNorm_eq_zero hσ) (by linarith) (fun v => by simp)
    ((isWithin_iff_structureNorm hσ hδ).1 hC)

theorem isWithin_smul_coefficient (hs : s ∈ Icc (0 : ℝ) 1) :
    IsWithin σ J δ x (s • coefficient (structureAt J x) (structureAt C x)) 0 := by
  refine (isWithin_zero_iff_structureNorm hσ hδ).2 fun v => ?_
  have h1 := mul_coefficient_le (structureNorm_apply hσ hJ)
    (fun _ => eq_zero_of_structureNorm_eq_zero hσ) (by linarith : δ < 2)
    ((isWithin_iff_structureNorm hσ hδ).1 hC) v
  have h2 := apply_nonneg (structureNorm hσ x) (coefficient (structureAt J x) (structureAt C x) v)
  rw [smul_apply, map_smul_eq_mul, Real.norm_of_nonneg hs.1]
  exact (mul_le_of_le_one_left h2 hs.2).trans ((le_mul_of_one_le_left h2 (by linarith)).trans h1)

theorem isUnit_one_add_smul_coefficient (hs : s ∈ Icc (0 : ℝ) 1) :
    IsUnit (1 + s • coefficient (structureAt J x) (structureAt C x)) :=
  isUnit_one_add_of_le (fun _ => eq_zero_of_structureNorm_eq_zero hσ) (by linarith : δ < 1)
    ((isWithin_zero_iff_structureNorm hσ hδ).1 (isWithin_smul_coefficient hJ hσ hδ hδ' hC hs))

end Within

omit [FiniteDimensional ℝ E] in
/-- Multiples of the identity are smooth. -/
private theorem isSmoothEndoAt_smul_one (hJ : IsAlmostComplexStructure J) (s : ℝ) (x : X) :
    IsSmoothEndoAt (E := E) (fun _ => s • 1) x :=
  StatementNotions.OpenModuli.contMDiffAt_of_conj (Φ := fun _ _ => s • 1) (fun T a b => by ext; simp)
    (fun T => by fun_prop) (hJ.contMDiff x) (hJ.contMDiff x)

section Family

variable {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : ℝ → EndoField E X} {L : Set X} {t₀ : ℝ}

/-- The four fields from which a branch of the path with a given end is made. -/
private def endFields (Γ : Family σ J J₀ L) (Λ : StaticFamily (σ t₀) (J t₀) L) (s t : ℝ)
    (u : BareMap L) (k : Fin (Γ.number * Λ.number)) : Fin 4 → u.carrier → EndoField E X :=
  ![Γ.branch t u (finProdFinEquiv.symm k).1, fun _ => J t₀,
    Λ.branch () u (finProdFinEquiv.symm k).2, fun _ _ => s • 1]

omit [FiniteDimensional ℝ E] in
private theorem contMDiffAt_endFields (Γ : Family σ J J₀ L) (Λ : StaticFamily (σ t₀) (J t₀) L)
    (hJ : IsAlmostComplexStructure (J t₀)) (s t : ℝ) (u : BareMap L)
    (k : Fin (Γ.number * Λ.number)) (j : Fin 4) (q : u.carrier × X) :
    ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : u.carrier × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (endFields Γ Λ s t u k j q.1 q.2)) q := by
  fin_cases j
  · exact Γ.contMDiff t u _ q
  · exact (hJ.contMDiff q.2).comp q contMDiffAt_snd
  · exact Λ.contMDiff () u _ q
  · exact (isSmoothEndoAt_smul_one hJ s q.2).comp q contMDiffAt_snd

private theorem contDiffAt_endFields (Γ : Family σ J J₀ L) (Λ : StaticFamily (σ t₀) (J t₀) L)
    (hJ : IsAlmostComplexStructure (J t₀)) (hσ : (σ t₀).IsTamed (J t₀)) {δ s : ℝ} (hδ : 0 ≤ δ)
    (hδ' : δ ≤ 1 / 4) (hΛ : Λ.IsSmall δ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) (u : BareMap L)
    (k : Fin (Γ.number * Λ.number)) (q : u.carrier × X) :
    ContDiffAt ℝ ∞ carried fun j => structureAt (endFields Γ Λ s t u k j q.1) q.2 := by
  have := FiniteDimensional.complete ℝ E
  have h1 := isUnit_one_add_smul_coefficient hJ hσ hδ hδ'
    (hΛ () u (finProdFinEquiv.symm k).2 q.1 q.2) hs
  rw [← smul_one_mul s] at h1
  exact contDiffAt_carried (isUnit_structureAt_add_of_isWithin hJ hσ hδ hδ' (hΛ () u _ q.1 q.2)) h1

/-- **The path with the end `Λ`** at the time `t₀`.  The perturbation `Λ` is carried to the
structures `J₀ t` and cut off by the function `χ` of the time, which vanishes where the form and the
structure `J t` are not constant. -/
def Family.withEnd (Γ : Family σ J J₀ L) (Λ : StaticFamily (σ t₀) (J t₀) L) {χ : ℝ → ℝ} {δ : ℝ}
    (hJ : IsAlmostComplexStructure (J t₀)) (hσ : (σ t₀).IsTamed (J t₀)) (hχ : Continuous χ)
    (hχ' : ∀ t, χ t ∈ Icc (0 : ℝ) 1)
    (h : ∀ t, (∀ᶠ s in 𝓝 t, χ s = 0) ∨ σ t = σ t₀ ∧ J t = J t₀) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 4)
    (hΛ : Λ.IsSmall δ) : Family σ J J₀ L where
  number := Γ.number * Λ.number
  number_pos := Nat.mul_pos Γ.number_pos Λ.number_pos
  branch t u k p := carriedField (Γ.branch t u (finProdFinEquiv.symm k).1 p) (J t₀)
    (Λ.branch () u (finProdFinEquiv.symm k).2 p) (χ t)
  comp_self t u k p x := conjugateStructure_mul_self (E := E)
    (isUnit_one_add_smul_coefficient hJ hσ hδ hδ' (hΛ () u _ p x) (hχ' t)) (Γ.comp_self t u _ p x)
  contMDiff t u k q := by
    have h1 (q : u.carrier × X) :
        carried (fun j => structureAt (endFields Γ Λ (χ t) t u k j q.1) q.2) =
          carriedField (Γ.branch t u (finProdFinEquiv.symm k).1 q.1) (J t₀)
            (Λ.branch () u (finProdFinEquiv.symm k).2 q.1) (χ t) q.2 := carried_eq rfl
    simp only [← h1]
    exact contMDiffAt_of_conj carried_conj (fun j => contMDiffAt_endFields Γ Λ hJ _ t u k j q)
      (contDiffAt_endFields Γ Λ hJ hσ hδ hδ' hΛ (hχ' t) t u k q)
  exists_support := by
    obtain ⟨K, hK, hKL, hΓ⟩ := Γ.exists_support
    obtain ⟨K', hK', hKL', hΛ'⟩ := Λ.exists_support
    refine ⟨K ∪ K', hK.union hK', disjoint_union_left.2 ⟨hKL, hKL'⟩, fun t u k p x hx => ?_⟩
    rw [mem_union, not_or] at hx
    rw [carriedField_of_eq (hΛ' () u _ p x hx.2), hΓ t u _ p x hx.1]
  continuity t u P O hO hPO K hK ε hε := by
    obtain h1 | ⟨h1, h2⟩ := h t
    · filter_upwards [Γ.continuity t u P O hO hPO K hK ε hε, Filter.tendsto_fst.eventually h1]
        with q ⟨π, hπ⟩ hq
      refine ⟨finProdFinEquiv.symm.trans ((π.prodCongr (.refl _)).trans finProdFinEquiv),
        fun k p hp x hx => ?_⟩
      rw [hq, h1.self_of_nhds, carriedField_zero, carriedField_zero]
      simpa using hπ _ p hp x hx
    choose η hη h3 using fun k => exists_forall_isWithin_of_conj (Φ := carried) carried_conj hJ hσ
      (A := endFields Γ Λ (χ t) t u k) (hO.isClosed_compl.isCompact.prod hK)
      (fun j q _ => (contMDiffAt_endFields Γ Λ hJ _ t u k j q).continuousAt)
      (fun q _ => (contDiffAt_endFields Γ Λ hJ hσ hδ hδ' hΛ (hχ' t) t u k q).continuousAt) hε
    obtain ⟨r, hr, hrη⟩ : ∃ r > 0, ∀ k, r ≤ η k := by
      have h4 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ k, r ≤ η k := nhdsWithin_le_nhds
        (Filter.eventually_all.2 fun k => eventually_le_nhds (hη k))
      obtain ⟨r, h4, hr⟩ := (h4.and self_mem_nhdsWithin).exists
      exact ⟨r, hr, h4⟩
    have h4 : ∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) u P, ∃ π : Equiv.Perm (Fin Λ.number), ∀ k,
        ∀ p ∉ O, ∀ x ∈ K, IsWithin (σ t₀) (J t₀) r x (Λ.branch () q.2.1 (π k) (q.2.2 p) x)
          (Λ.branch () u k p x) := by
      rw [h1, h2]
      exact (Filter.Tendsto.prodMk tendsto_const_nhds Filter.tendsto_snd).eventually
        (Λ.continuity () u P O hO hPO K hK r hr)
    filter_upwards [Γ.continuity t u P O hO hPO K hK r hr, h4, (Filter.tendsto_fst.eventually
      (hχ.continuousAt.eventually (Metric.closedBall_mem_nhds _ hr)))] with q ⟨π, hπ⟩ ⟨π', hπ'⟩ hq
    refine ⟨finProdFinEquiv.symm.trans ((π.prodCongr π').trans finProdFinEquiv),
      fun k p hp x hx => ?_⟩
    have h5 := h3 k (p, x) ⟨hp, hx⟩ ![Γ.branch q.1 q.2.1 (π (finProdFinEquiv.symm k).1) (q.2.2 p) x,
      J t₀ x, Λ.branch () q.2.1 (π' (finProdFinEquiv.symm k).2) (q.2.2 p) x, χ q.1 • 1] fun j =>
        isWithin_mono hσ hr.le (hrη k) (by
          fin_cases j
          · rw [h1, h2] at hπ
            exact hπ _ p hp x hx
          · exact isWithin_self hσ r x (J t₀ x)
          · exact hπ' _ p hp x hx
          · refine (isWithin_iff_structureNorm hσ hr.le).2 fun v => ?_
            refine (congrArg (structureNorm hσ x) (sub_smul (χ q.1) (χ t) v).symm).trans_le ?_
            rw [map_smul_eq_mul]
            exact mul_le_mul_of_nonneg_right hq (apply_nonneg _ _))
    have h6 : carried (E := E) ![Γ.branch q.1 q.2.1 (π (finProdFinEquiv.symm k).1) (q.2.2 p) x,
        J t₀ x, Λ.branch () q.2.1 (π' (finProdFinEquiv.symm k).2) (q.2.2 p) x, χ q.1 • 1] =
        carriedField (Γ.branch q.1 q.2.1 (π (finProdFinEquiv.symm k).1) (q.2.2 p)) (J t₀)
          (Λ.branch () q.2.1 (π' (finProdFinEquiv.symm k).2) (q.2.2 p)) (χ q.1) x := carried_eq rfl
    have h7 : carried (fun j => structureAt (endFields Γ Λ (χ t) t u k j p) x) =
        carriedField (Γ.branch t u (finProdFinEquiv.symm k).1 p) (J t₀)
          (Λ.branch () u (finProdFinEquiv.symm k).2 p) (χ t) x := carried_eq rfl
    rw [h1, h2]
    simpa using h6 ▸ h7 ▸ h5

end Family

end BareCurves
