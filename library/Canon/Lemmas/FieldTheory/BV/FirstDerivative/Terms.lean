/-
The coefficients with smooth first derivative.
-/
import Canon.FieldTheory.BV.Observables
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Family
import Canon.Lemmas.FieldTheory.BV.ObservableMul

/-!
# Coefficients with smooth first derivative

Among the coefficients of degree `m` of observables, those with smooth first derivative form a
submodule, which multiplication by smooth functions keeps.  An observable has smooth first
derivative exactly when all its coefficients lie there.

## Main results

* `BVTheory.smoothTerms`: the submodule.
* `BVTheory.mulFunctional_mem_smoothTerms`: products with functions.
* `BVTheory.LInfinityTheory.mem_smoothObservables_iff`: observables with smooth first derivative.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] {E : FieldBundle n M}
  {μ : Measure M} {k m : ℕ} {U V : Set M} {d : ℤ}

namespace IsFirstDerivative

variable {F G : Functional E (1 + k)} {δ η : M → Fin E.size → Functional E k}

variable (E k) in
omit [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M] in
/-- The zero functional has the derivative zero. -/
protected theorem zero [T2Space M] [IsManifold (𝓡 n) ∞ M] :
    IsFirstDerivative μ (0 : Functional E (1 + k)) 0 :=
  ⟨fun _ _ => (observableTerms E k univ 0).zero_mem.1, fun _ _ _ => contMDiff_const,
    fun _ _ => by simp⟩

/-- **Sums of first derivatives are first derivatives of sums.** -/
protected theorem add (hμ : IsSmoothPositiveDensity n μ)
    (hF : F ∈ observableTerms E (1 + k) U d) (hG : G ∈ observableTerms E (1 + k) U d)
    (h : IsFirstDerivative μ F δ) (h' : IsFirstDerivative μ G η) :
    IsFirstDerivative μ (F + G) (δ + η) := by
  obtain ⟨hFd, ⟨C, -, hC, hFC⟩, -, -⟩ := id hF
  obtain ⟨hGd, ⟨D, -, hD, hGD⟩, -, -⟩ := id hG
  refine ⟨fun x c => (Submodule.add_mem _ (h.mem_observableTerms hμ hF x c)
    (h'.mem_observableTerms hμ hG x c)).1,
    fun c w hw => (h.contMDiff_apply c w hw).add (h'.contMDiff_apply c w hw), fun s hs => ?_⟩
  simp only [Pi.add_apply, h.apply_eq s hs, h'.apply_eq s hs, Finset.sum_add_distrib]
  refine (integral_add (integrable_finsetSum _ fun c _ => ?_)
    (integrable_finsetSum _ fun c _ => ?_)).symm
  · simpa using (h.isSmoothFamily hC hFC hμ hFd).integrable_apply hC hμ c _
      (contMDiff_sliceFirst hs.1 c)
      (continuous_const (y := (1 : ℝ)))
  · simpa using (h'.isSmoothFamily hD hGD hμ hGd).integrable_apply hD hμ c _
      (contMDiff_sliceFirst hs.1 c)
      (continuous_const (y := (1 : ℝ)))

/-- Multiples of a first derivative are first derivatives of multiples. -/
protected theorem const_smul (hμ : IsSmoothPositiveDensity n μ)
    (hF : F ∈ observableTerms E (1 + k) U d) (h : IsFirstDerivative μ F δ) (a : ℝ) :
    IsFirstDerivative μ (a • F) (a • δ) :=
  ⟨fun x c => (Submodule.smul_mem _ a (h.mem_observableTerms hμ hF x c)).1,
    fun c w hw => contMDiff_const.mul (h.contMDiff_apply c w hw), fun s hs => by
      simp only [Pi.smul_apply, smul_eq_mul, h.apply_eq s hs, ← Finset.mul_sum, integral_const_mul]⟩

/-- **The product with a smooth function** has as derivative the products with its slices. -/
protected theorem mulFunctional (hμ : IsSmoothPositiveDensity n μ)
    (hF : F ∈ observableTerms E (1 + k) U d) (h : IsFirstDerivative μ F δ)
    {φ : (Fin (1 + k) → M) → ℝ} (hφ : ContMDiff (powModel n (1 + k)) 𝓘(ℝ, ℝ) ∞ φ) :
    IsFirstDerivative μ (BVTheory.mulFunctional φ F)
      fun x c => BVTheory.mulFunctional (fun z => φ (Fin.append ![x] z)) (δ x c) := by
  obtain ⟨hFd, ⟨C, -, hC, hFC⟩, -, -⟩ := id hF
  have hφx : ∀ x, ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ fun z => φ (Fin.append ![x] z) := fun x =>
    hφ.comp (contMDiff_append.comp (contMDiff_const.prodMk contMDiff_id))
  refine ⟨fun x c => ((h.isDistribution x c).mulFunctional_spec
    (h.isCompact_distSupport hC hFC hμ hFd x c) (hφx x)).1, fun c w hw => ?_, fun s hs => ?_⟩
  · simp only [mulFunctional_apply hw.1]
    have hx : ContMDiff ((𝓡 n).prod (powModel n k)) (powModel n (1 + k)) ∞
        fun q : M × (Fin k → M) => Fin.append ![q.1] q.2 :=
      contMDiff_append.comp ((contMDiff_pow_iff.2 fun r => contMDiff_fst.congr fun q => by
        rw [Subsingleton.elim r 0]; rfl).prodMk contMDiff_snd)
    exact (h.isSmoothFamily hC hFC hμ hFd).contMDiff_apply_point hC c
      (fun x => (fun z => φ (Fin.append ![x] z)) • w)
      (contMDiff_pi_space.2 fun β => ((hφ.comp hx).mul
        ((contMDiff_pi_space.1 hw.1 β).comp contMDiff_snd)).congr fun q => rfl)
  · rw [mulFunctional_apply hs.1,
      h.apply_eq _ ⟨hs.1.mul_fun hφ, hs.2.mono (Function.support_smul_subset_right φ s)⟩]
    refine integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun c _ => ?_)
    rw [mulFunctional_apply (hs.1.sliceFirst x c)]
    rfl

end IsFirstDerivative

variable (E m) in
/-- The coefficients of degree `m` of observables of degree `d` on `U` with smooth first
derivative. -/
def smoothTerms (hμ : IsSmoothPositiveDensity n μ) (U : Set M) (d : ℤ) :
    Submodule ℝ (Functional E m) where
  carrier := {F | F ∈ observableTerms E m U d ∧
    ∀ k (h : 1 + k = m), ∃ δ, IsFirstDerivative μ (castFunctional h.symm F) δ}
  add_mem' {F G} := by
    rintro ⟨hF, hFδ⟩ ⟨hG, hGδ⟩
    refine ⟨Submodule.add_mem _ hF hG, fun k hk => ?_⟩
    subst hk
    obtain ⟨δ, hδ⟩ := hFδ k rfl
    obtain ⟨η, hη⟩ := hGδ k rfl
    exact ⟨_, hδ.add hμ hF hG hη⟩
  zero_mem' := ⟨Submodule.zero_mem _, fun k _ => ⟨_, IsFirstDerivative.zero E k⟩⟩
  smul_mem' a F := by
    rintro ⟨hF, hFδ⟩
    refine ⟨Submodule.smul_mem _ a hF, fun k hk => ?_⟩
    subst hk
    obtain ⟨δ, hδ⟩ := hFδ k rfl
    exact ⟨_, hδ.const_smul hμ hF a⟩

variable {hμ : IsSmoothPositiveDensity n μ}

/-- Membership in positive degree. -/
theorem mem_smoothTerms_one_add {F : Functional E (1 + k)} :
    F ∈ smoothTerms E (1 + k) hμ U d ↔
      F ∈ observableTerms E (1 + k) U d ∧ ∃ δ, IsFirstDerivative μ F δ :=
  ⟨fun h => ⟨h.1, h.2 k rfl⟩, fun h => ⟨h.1, fun k' hk => by
    obtain rfl : k' = k := by omega
    exact h.2⟩⟩

/-- Coefficients with smooth first derivative are coefficients. -/
theorem smoothTerms_le : smoothTerms E m hμ U d ≤ observableTerms E m U d := fun _ h => h.1

/-- The coefficients on a smaller set are coefficients on a larger one. -/
theorem smoothTerms_mono (h : U ⊆ V) : smoothTerms E m hμ U d ≤ smoothTerms E m hμ V d :=
  fun _ hF => ⟨observableTerms_mono h hF.1, hF.2⟩

/-- **A product with a smooth function that is a coefficient has smooth first derivative.** -/
theorem mulFunctional_mem_smoothTerms {W : Set M} {e : ℤ} {F : Functional E m}
    (hF : F ∈ smoothTerms E m hμ U d) {φ : (Fin m → M) → ℝ}
    (hφ : ContMDiff (powModel n m) 𝓘(ℝ, ℝ) ∞ φ)
    (h : mulFunctional φ F ∈ observableTerms E m W e) :
    mulFunctional φ F ∈ smoothTerms E m hμ W e := by
  refine ⟨h, fun k hk => ?_⟩
  subst hk
  obtain ⟨δ, hδ⟩ := hF.2 k rfl
  exact ⟨_, hδ.mulFunctional hμ hF.1 hφ⟩

/-- **An observable with smooth first derivative** is a sequence of coefficients that have one. -/
theorem LInfinityTheory.mem_smoothObservables_iff (T : LInfinityTheory n M)
    {U : TopologicalSpace.Opens M} {d : ℤ} {O : Jet T.bundle} :
    O ∈ T.smoothObservables U d ↔
      ∀ m, O m ∈ smoothTerms T.bundle m T.isSmoothPositiveDensity (U : Set M) d := by
  refine ⟨fun h m => ⟨h.1.coeff m, fun k hk => ?_⟩, fun h =>
    ⟨isClassicalObservable_of_coeff fun m => (h m).1, fun k => (h (1 + k)).2 k rfl⟩⟩
  subst hk
  exact h.2 k

end BVTheory
