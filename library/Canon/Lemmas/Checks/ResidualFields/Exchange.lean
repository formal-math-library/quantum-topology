/-
The residual fields of abelian BF theory in dimension three after an exchange of the
representations.
-/
import Canon.Lemmas.FieldTheory.BVBFV.ResidualPairing
import Canon.Lemmas.Manifold.LocalCohomology.ExternalWedge

/-!
# Exchanging the representations in dimension three

In abelian BF theory with fields `A` of degree one in dimension three both fields have the same
degrees.  Exchanging the representations on the two parts of the boundary then gives residual
fields with an isomorphism that preserves degrees and pairings.

## Main results

* `Checks.residualPairing_exchange`: the isomorphism preserves the pairings.
-/

open Module Manifold LocalCohomology BVBFV
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Checks

/-- Families over the numbers equal to one integer, for two descriptions of the integer. -/
def piNatCastCongr {a b : ℤ} (h : a = b) {F F' : ℕ → Type} [∀ k, AddCommGroup (F k)]
    [∀ k, Module ℝ (F k)] [∀ k, AddCommGroup (F' k)] [∀ k, Module ℝ (F' k)]
    (e : ∀ k, F k ≃ₗ[ℝ] F' k) :
    ((k : {k : ℕ // (k : ℤ) = a}) → F k.1) ≃ₗ[ℝ] ((k : {k : ℕ // (k : ℤ) = b}) → F' k.1) where
  toFun u k := e k.1 (u ⟨k.1, k.2.trans h.symm⟩)
  invFun u k := (e k.1).symm (u ⟨k.1, k.2.trans h⟩)
  map_add' _ _ := funext fun k => map_add (e k.1) _ _
  map_smul' c _ := funext fun k => map_smul (e k.1) c _
  left_inv _ := funext fun k => (e k.1).symm_apply_apply _
  right_inv _ := funext fun k => (e k.1).apply_symm_apply _

variable {n : ℕ} (P : PolarisedManifold n)

/-- The manifold `P` with the two representations exchanged. -/
abbrev exchange : PolarisedManifold n :=
  { P with aPart := P.aPartᶜ, isClopen_aPart := P.isClopen_aPart.compl }

/-- Classes relative to equal parts. -/
def partCongr {s t : TopologicalSpace.Opens P.N} (h : s = t) (q : ℕ) :
    P.dirichletCohomology s q ≃ₗ[ℝ]
      P.dirichletCohomology t q := by
  subst h
  exact LinearEquiv.refl ℝ _

theorem partCongr_relativeClass {s t : TopologicalSpace.Opens P.N} (h : s = t) {q : ℕ}
    (α : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s q))
    (β : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl t q))
    (hαβ : α.1.1 = β.1.1) :
    partCongr P h q (P.dirichletClass s q α) =
      P.dirichletClass t q β := by
  subst h
  exact congrArg (P.dirichletClass s q) (Subtype.ext (Subtype.ext hαβ))

/-- After the exchange the classes relative to `∂₂M` are those relative to `∂₁M` before. -/
def exchangeClass (q : ℕ) : P.cohomologyA q ≃ₗ[ℝ] (exchange P).cohomologyB q :=
  partCongr P (TopologicalSpace.Opens.ext (compl_compl P.aPart).symm) q

/-- The integral of a product in the other order. -/
theorem wedgeIntegral_comm {p q : ℕ}
    (α : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ)
    (β : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ) :
    P.wedgeIntegral α β = (-1) ^ (p * q) * P.wedgeIntegral β α := by
  by_cases h : q + p = n + 1
  · rw [PolarisedManifold.wedgeIntegral, PolarisedManifold.wedgeIntegral, wedgeForms_comm α β,
      integral_smul_form _ _ _ (by rw [finrank_euclideanSpace_fin]; omega), integral_castForm]
  · rw [P.wedgeIntegral_eq_zero_of_ne h, P.wedgeIntegral_eq_zero_of_ne (by omega), mul_zero]

theorem classPairing_exchange {p q : ℕ} (x : P.cohomologyA q) (y : P.cohomologyB p) :
    classPairing (exchange P) p q (exchangeClass P q x) y =
      (-1) ^ (p * q) * classPairing P q p y x := by
  obtain ⟨α, rfl⟩ := classA_surjective P _ x
  obtain ⟨β, rfl⟩ := classB_surjective P _ y
  let α' : (exchange P).closedB q :=
    ⟨⟨α.1.1, α.1.2.1, fun y hy => α.1.2.2 y (not_not.1 hy)⟩, α.2⟩
  have h : exchangeClass P q (P.classA q α) = (exchange P).classB q α' :=
    partCongr_relativeClass P (s := ⟨P.aPart, P.isClopen_aPart.isOpen⟩)
      (t := ⟨(exchange P).bPart, (exchange P).isClopen_aPart.compl.isOpen⟩) _ α α' rfl
  rw [h, classPairing_apply, mul_comm p q]
  exact (classPairing_apply (exchange P) α' β).trans (wedgeIntegral_comm P _ _)

/-- **The residual fields in dimension three after the exchange.** -/
def exchangeResidual (hn : n = 2) (g : ℤ) :
    ResidualFields P g ≃ₗ[ℝ] ResidualFields (exchange P) g :=
  (LinearEquiv.prodComm ℝ _ _).trans
    (LinearEquiv.prodCongr (piNatCastCongr (by omega) fun _ => LinearEquiv.refl ℝ _)
      (piNatCastCongr (by omega) (exchangeClass P)))

variable {P} (hn : n = 2) {g h : ℤ}

theorem compA_exchangeResidual (p : ℕ) (v : ResidualFields P g) :
    compA (exchange P) g p (exchangeResidual P hn g v) = compB P g p v := by
  rw [compA, compB]
  split_ifs with h h' h' <;> first | rfl | omega

theorem compB_exchangeResidual (q : ℕ) (v : ResidualFields P g) :
    compB (exchange P) g q (exchangeResidual P hn g v) = exchangeClass P q (compA P g q v) := by
  rw [compA, compB]
  split_ifs with h h' h'
  · rfl
  · omega
  · omega
  · exact (map_zero _).symm

theorem orderedPairing_exchange (v : ResidualFields P g) (w : ResidualFields P h) :
    orderedPairing (exchange P) g h (exchangeResidual P hn g v) (exchangeResidual P hn h w) =
      orderedPairing P h g w v := by
  subst hn
  rw [orderedPairing_apply, orderedPairing_apply]
  refine (Finset.sum_range_reflect _ _).symm.trans (Finset.sum_congr rfl fun p hp => ?_)
  rw [Finset.mem_range] at hp
  rw [compA_exchangeResidual, compB_exchangeResidual, classPairing_exchange]
  interval_cases p <;> norm_num

/-- **The exchange preserves the pairing of the residual fields.** -/
theorem residualPairing_exchange (v : ResidualFields P g) (w : ResidualFields P h) :
    residualPairing (exchange P) g h (exchangeResidual P hn g v) (exchangeResidual P hn h w) =
      residualPairing P g h v w := by
  rw [residualPairing_apply, residualPairing_apply, orderedPairing_exchange,
    orderedPairing_exchange, add_comm]

end Checks
