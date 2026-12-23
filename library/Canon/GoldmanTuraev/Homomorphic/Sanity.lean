/-
Tests for homomorphic expansions.
-/
import Canon.GoldmanTuraev.Homomorphic
import Canon.Lemmas.GoldmanTuraev.Annulus
import Canon.Lemmas.GoldmanTuraev.Assembly.Operations
import Canon.Lemmas.GoldmanTuraev.Solutions.Fits
import Canon.Lemmas.GoldmanTuraev.Solutions.NonHomomorphic
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.FreeLoopOperations

/-!
# Tests for homomorphic expansions

* The notion is the source's equation `δ⁺_θ = δ^alg` on a special expansion, which may be read on
  the combinations of loops; the bracket takes care of itself.
* It is the carrying of both operations to those of cyclic words.
* A solution of the Kashiwara–Vergne problem gives a homomorphic expansion.
* The annulus has a homomorphic expansion, and every special expansion of it is homomorphic; no
  expansion that is special for its loop is homomorphic for the loop run backwards.
* A disc with two holes has a special expansion that is not homomorphic.
-/

noncomputable section

set_option maxSynthPendingDepth 3

namespace GoldmanTuraev.HomomorphicSanity

open scoped TensorProduct

open KV GradedCompletion Annulus

variable {K : Type*} [Field K] [CharZero K]

/-- A special expansion is homomorphic exactly when it carries the framed cobracket of every
combination of loops to `δ^alg`. -/
theorem iff_cobracket {n : ℕ} {P : PlanarSurface n} {γ : Fin n → P.Pi}
    {θ : P.Pi →* Ass K (Fin n)} (hθ : IsSpecialExpansion γ θ)
    {f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)} (hf : IsInducedMap θ f) :
    IsHomomorphicExpansion γ θ ↔
      ∀ x cd, pairCoeff f cd (framedTuraevCobracket K P x) = divCobracket (extendLoops f x) cd := by
  refine ⟨?_, fun h => ⟨hθ, f, hf, hθ.carriesFramed_of_transport hf h⟩⟩
  rintro ⟨-, f', hf', hC⟩ x cd
  obtain rfl : f' = f := funext fun p => by
    obtain ⟨α, rfl⟩ := P.classOf_surjective p
    rw [hf', hf]
  exact hC.pairCoeff_cobracket x cd

/-- A homomorphic expansion is special: it sends the product of the loops to the exponential of the
sum of the letters. -/
theorem homomorphic_prod {n : ℕ} {P : PlanarSurface n} {γ : Fin n → P.Pi}
    {θ : P.Pi →* Ass K (Fin n)} (h : IsHomomorphicExpansion γ θ) :
    θ (List.ofFn γ).prod = exp (∑ i, Ass.gen i) :=
  h.1.2.2.1

/-- A homomorphic expansion transports the bracket of loops to the necklace bracket too. -/
theorem homomorphic_carries_bracket {n : ℕ} {P : PlanarSurface n} {γ : Fin n → P.Pi}
    {θ : P.Pi →* Ass K (Fin n)} (h : IsHomomorphicExpansion γ θ)
    {f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)} (hf : IsInducedMap θ f) :
    CarriesBracket γ θ f necklaceBracket :=
  h.1.carriesBracket_necklace hf

/-- An expansion is homomorphic exactly when it carries the two operations of the Lie bialgebra of
loops to those of cyclic words. -/
theorem iff_carriesOperations {n : ℕ} {P : PlanarSurface n} {γ : Fin n → P.Pi}
    {θ : P.Pi →* Ass K (Fin n)} {f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)}
    (hf : IsInducedMap θ f) :
    IsHomomorphicExpansion γ θ ↔ CarriesOperations γ θ f necklaceBracket divCobracket := by
  refine ⟨?_, fun h => ⟨h.isSpecialExpansion, f, hf, h.carriesFramedCobracket⟩⟩
  rintro ⟨hθ, f', hf', hC⟩
  obtain rfl : f' = f := funext fun p => by
    obtain ⟨α, rfl⟩ := P.classOf_surjective p
    rw [hf', hf]
  exact ⟨hθ, hθ.carriesBracket_necklace hf, hC, rfl⟩

/-- A solution `F = exp u` of the Kashiwara–Vergne problem of type `(0, n + 1)` gives the
homomorphic expansion `γᵢ ↦ F⁻¹(e^{xᵢ})` of every surface with `n` holes. -/
theorem of_isKVSolution {n : ℕ} {P : PlanarSurface n} {γ : Fin n → P.Pi}
    (hγ : P.IsStandardSystem γ) {u : Fin n → Ass K (Fin n)} (hu : IsKVSolution u) :
    ∃ θ : P.Pi →* Ass K (Fin n), IsHomomorphicExpansion γ θ ∧
      ∀ i, θ (γ i) = tanExp (-u) (exp (Ass.gen i)) := by
  have hlie := mem_tangentialDerivations_iff.1 hu.1
  obtain ⟨θ, hθ, hv, hfit⟩ := exists_isSpecialExpansion_tanExp hγ hlie hu.2.1
  exact ⟨θ, hθ.isHomomorphic hlie hfit hu.2.2, hv⟩

/-- The loop system of the annulus. -/
def γ : Fin 1 → annulus.Pi := ![annulus.outerLoop]

/-- The value of a special expansion of the annulus on the loop. -/
theorem apply_loop {θ : annulus.Pi →* Ass K (Fin 1)} (hθ : IsSpecialExpansion γ θ) :
    θ (γ 0) = exp (Ass.gen 0) := by
  have h := hθ.2.2.1
  simpa only [γ, List.ofFn_succ, List.ofFn_zero, List.prod_singleton, Matrix.cons_val_zero,
    Fin.sum_univ_one] using h

attribute [local instance] LieRing.ofAssociativeRing in
/-- The zero tuple fits every special expansion of the annulus, and has a Duflo function. -/
theorem zero_fits {θ : annulus.Pi →* Ass K (Fin 1)} (hθ : IsSpecialExpansion γ θ) :
    (∀ i, (0 : Fin 1 → Ass K (Fin 1)) i ∈ lie K (Fin 1)) ∧
      (∀ i, tanExp (-(0 : Fin 1 → Ass K (Fin 1))) (Ass.gen i) = log (θ (γ i))) ∧
      HasDufloFunction (0 : Fin 1 → Ass K (Fin 1)) := by
  refine ⟨fun i => Submodule.zero_mem (lie K (Fin 1)).toSubmodule, fun i => ?_,
    ⟨0, by simp [jacobian, dufloSeries, Ass.evalSeries, ← Pi.zero_def]⟩⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [neg_zero, tanExp_zero, Module.End.one_apply, apply_loop hθ,
    log_exp (Ass.component_zero_eq_zero_iff.2 (by simp [Ass.coeff_gen]))]

attribute [local instance] LieRing.ofAssociativeRing in
/-- The annulus has a special expansion. -/
theorem exists_special : ∃ θ : annulus.Pi →* Ass K (Fin 1), IsSpecialExpansion γ θ := by
  obtain ⟨θ, hθ, -, -⟩ := exists_isSpecialExpansion_tanExp (K := K) (u := 0)
    Annulus.isStandardSystem (fun _ => Submodule.zero_mem (lie K (Fin 1)).toSubmodule)
    (by simp [tanExp_zero, bchList, List.ofFn_succ,
      log_exp (Ass.component_zero_eq_zero_iff.2
        (show Ass.coeff [] (Ass.gen 0 : Ass K (Fin 1)) = 0 by simp [Ass.coeff_gen]))])
  exact ⟨θ, hθ⟩

/-- Every special expansion of the annulus is homomorphic. -/
theorem annulus_homomorphic {θ : annulus.Pi →* Ass K (Fin 1)} (hθ : IsSpecialExpansion γ θ) :
    IsHomomorphicExpansion γ θ := by
  obtain ⟨hu, hfit, hD⟩ := zero_fits hθ
  exact hθ.isHomomorphic hu hfit hD

/-- The annulus has a homomorphic expansion. -/
theorem exists_homomorphic : ∃ θ : annulus.Pi →* Ass K (Fin 1), IsHomomorphicExpansion γ θ := by
  obtain ⟨θ, hθ⟩ := exists_special (K := K)
  exact ⟨θ, annulus_homomorphic hθ⟩

/-- An expansion that is special for the loop of the annulus is not homomorphic for the loop run
backwards. -/
theorem not_homomorphic_reversed {θ : annulus.Pi →* Ass K (Fin 1)} (hθ : IsSpecialExpansion γ θ) :
    ¬IsHomomorphicExpansion ![annulus.outerLoop⁻¹] θ := by
  rintro ⟨⟨-, -, h, -⟩, -⟩
  have h0 : Ass.coeff [] (Ass.gen 0 : Ass K (Fin 1)) = 0 := by simp [Ass.coeff_gen]
  have e : θ annulus.outerLoop = exp (Ass.gen 0) := apply_loop hθ
  have h1 : θ annulus.outerLoop⁻¹ * θ annulus.outerLoop = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_singleton, Matrix.cons_val_zero,
    Fin.sum_univ_one] at h
  rw [h, e] at h1
  have h' := congrArg (Ass.coeff [0]) h1
  simp [Ass.coeff_mul, Ass.coeff_exp, Finset.sum_range_succ, Ass.coeff_one, Ass.coeff_gen]
    at h'

attribute [local instance] LieRing.ofAssociativeRing in
/-- A disc with two holes has a special expansion that is not homomorphic. -/
theorem exists_special_not_homomorphic (P : PlanarSurface 2) (γ : Fin 2 → P.Pi)
    (hγ : P.IsStandardSystem γ) :
    ∃ θ : P.Pi →* Ass K (Fin 2), IsSpecialExpansion γ θ ∧ ¬IsHomomorphicExpansion γ θ := by
  obtain ⟨u, hu, hsum, hne⟩ := exists_tanExp_sum_not_hasDufloFunction (K := K)
  obtain ⟨θ, hθ, -, hfit⟩ := exists_isSpecialExpansion_tanExp hγ hu hsum
  refine ⟨θ, hθ, fun h => ?_⟩
  obtain ⟨u', hu', hfit', hD⟩ := h.exists_hasDufloFunction
  choose c hc using exists_eq_add_smul_gen_of_tanExp_gen_eq hu hu' fun i =>
    (hfit i).trans (hfit' i).symm
  exact hne c (by rw [funext hc] at hD; exact hD)

end GoldmanTuraev.HomomorphicSanity

end
