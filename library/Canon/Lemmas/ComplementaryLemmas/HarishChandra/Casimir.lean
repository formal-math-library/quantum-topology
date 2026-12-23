/-
The value of the infinitesimal characters on the Casimir element.
-/
import Canon.Lemmas.ComplementaryLemmas.HarishChandra.Homomorphism
import Canon.Lemmas.ComplementaryLemmas.KacMoodyModules.KillingCasimir

/-!
# The infinitesimal characters on the Casimir element

The infinitesimal character of `λ` sends the Casimir element of the Killing form to
`(λ, λ) - (ρ, ρ)`, where `ρ` is half the sum of the positive roots.  So the shift by `ρ` in the
definition of the characters makes this value invariant under the Weyl group.

## Main definitions

* `ComplementaryLemmas.HarishChandra.casimirPart`: the image of the Casimir element under the
  Harish-Chandra homomorphism.

## Main results

* `ComplementaryLemmas.HarishChandra.harishChandraHom_killingCasimir`: it is this image.
* `ComplementaryLemmas.HarishChandra.infinitesimalCharacter_killingCasimir`: the value of the characters.
-/

open LieModule Module LieAlgebra LieAlgebra.IsKilling UniversalEnvelopingAlgebra
open FurtherTheory.GinzburgKazhdan.Generation

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace ComplementaryLemmas.HarishChandra

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (rootSystem H).Base)

include b in
/-- A basis of the Cartan subalgebra and opposite root vectors expand every element of the Lie
algebra. -/
theorem exists_rootVectors_sum : ∃ e f : H.root → L,
    (∀ α : H.root, e α ∈ rootSpace H (α.1 : H → K) ∧
      f α ∈ rootSpace H (((rootSystem H).reflectionPerm α α).1 : H → K) ∧
        killingForm K L (e α) (f α) = 1) ∧
    ∀ y, ∑ k, killingForm K L y ((cartanEquivDual H).symm ((finBasis K H).coord k) : H) •
      (finBasis K H k : L) + ∑ α, killingForm K L y (f α) • e α = y := by
  obtain ⟨e, f, hef⟩ := exists_rootVectors (H := H)
  refine ⟨e, f, hef, ?_⟩
  let Φ : L →ₗ[K] L :=
    ∑ k, ((killingForm K L).flip ((cartanEquivDual H).symm ((finBasis K H).coord k) : H)).smulRight
      (finBasis K H k : L) + ∑ α, ((killingForm K L).flip (f α)).smulRight (e α)
  have hΦ (y) : Φ y =
      ∑ k, killingForm K L y ((cartanEquivDual H).symm ((finBasis K H).coord k) : H) •
        (finBasis K H k : L) + ∑ α, killingForm K L y (f α) • e α := by
    simp [Φ, LinearMap.sum_apply]
  have hroot0 (α : H.root) {x : L} (hx : x ∈ rootSpace H (α.1 : H → K)) (y : H) :
      killingForm K L x y = 0 := by
    have hy : (y : L) ∈ rootSpace H (0 : H → K) := by
      rw [← LieSubmodule.mem_toSubmodule, rootSpace_zero_eq]
      exact y.2
    refine killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero K L H hx hy ?_
    rw [add_zero]
    exact fun h ↦ (Finset.mem_filter.1 α.2).2 h
  suffices h : ⊤ ≤ LinearMap.eqLocus Φ LinearMap.id by
    intro y
    exact (hΦ y).symm.trans (h (Submodule.mem_top (x := y)))
  have hH : H.toSubmodule ≤ LinearMap.eqLocus Φ LinearMap.id := fun y hy ↦ by
    have h1 (k) : killingForm K L y ((cartanEquivDual H).symm ((finBasis K H).coord k) : H) =
        (finBasis K H).repr ⟨y, hy⟩ k := by
      rw [traceForm_comm]
      exact LinearMap.congr_fun
        ((cartanEquivDual H).apply_symm_apply ((finBasis K H).coord k)) ⟨y, hy⟩
    have h2 (α) : killingForm K L y (f α) = 0 := by
      rw [traceForm_comm]
      exact hroot0 _ (hef α).2.1 ⟨y, hy⟩
    have h3 := congrArg H.toSubmodule.subtype ((finBasis K H).sum_repr ⟨y, hy⟩)
    rw [map_sum] at h3
    refine (hΦ y).trans ?_
    simp only [h1, h2, zero_smul, Finset.sum_const_zero, add_zero]
    exact h3
  have hα (α : H.root) : (rootSpace H (α : Weight K H L)).toSubmodule ≤
      LinearMap.eqLocus Φ LinearMap.id := fun y hy ↦ by
    have he : e α ≠ 0 := fun h ↦ by simpa [h] using (hef α).2.2
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨e α, (hef α).1⟩ : rootSpace H (α.1 : H → K))
      (by simpa [Subtype.ext_iff] using he)).1
        (finrank_rootSpace_eq_one α.1 (Finset.mem_filter.1 α.2).2) ⟨y, hy⟩
    obtain rfl : c • e α = y := congrArg Subtype.val hc
    refine Submodule.smul_mem _ c ((hΦ _).trans ?_)
    have h1 (β) (hβ : β ≠ α) : killingForm K L (e α) (f β) = 0 := by
      refine killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero K L H (hef α).1 (hef β).2.1
        fun h ↦ hβ (Subtype.ext (DFunLike.coe_injective ?_))
      rw [coe_reflectionPerm_self] at h
      exact (add_neg_eq_zero.1 h).symm
    rw [Finset.sum_eq_single α (fun β _ hβ ↦ by rw [h1 β hβ, zero_smul]) (by simp), (hef α).2.2,
      one_smul]
    simp only [hroot0 α (hef α).1, zero_smul, Finset.sum_const_zero, zero_add]
    rfl
  exact (sup_rootSpaces_eq_top b).ge.trans
    (sup_le hH (sup_le (iSup₂_le fun α _ ↦ hα α) (iSup₂_le fun α _ ↦ hα α)))

open scoped Classical in
/-- The element of the enveloping algebra of the Cartan subalgebra to which the Casimir element is
congruent. -/
def casimirPart : UniversalEnvelopingAlgebra K H :=
  ∑ k, ι K (finBasis K H k) * ι K ((cartanEquivDual H).symm ((finBasis K H).coord k)) +
    ∑ α with ¬b.IsPos α, ι K ((cartanEquivDual H).symm ((rootSystem H).root α))

open KacMoodyModules in
/-- The Harish-Chandra homomorphism on the Casimir element. -/
theorem harishChandraHom_killingCasimir :
    harishChandraHom H b ⟨killingCasimir K L, killingCasimir_mem_center K L⟩ = casimirPart b := by
  classical
  obtain ⟨e, f, hef, hsum⟩ := exists_rootVectors_sum b
  refine harishChandraHom_eq b ?_
  have h1 : killingCasimir K L =
      ∑ k, ι K (finBasis K H k : L) * ι K ((cartanEquivDual H).symm ((finBasis K H).coord k) : L) +
        ∑ α, ι K (e α) * ι K (f α) := by
    have h := killingCasimir_eq_sum (k := K) (w := Sum.elim (fun k ↦ (finBasis K H k : L)) e)
      (w' := Sum.elim (fun k ↦ ((cartanEquivDual H).symm ((finBasis K H).coord k) : L)) f)
      fun y ↦ by simpa using hsum y
    simpa using h
  have h2 : lift K ((ι K).comp H.incl) (casimirPart b) =
      ∑ k, ι K (finBasis K H k : L) * ι K ((cartanEquivDual H).symm ((finBasis K H).coord k) : L) +
        ∑ α with ¬b.IsPos α, ι K ((cartanEquivDual H).symm ((rootSystem H).root α) : L) := by
    simp only [casimirPart, map_add, map_sum, map_mul, lift_ι_apply]
    rfl
  have h3 (α : H.root) : ι K (e α) * ι K (f α) = ι K (f α) * ι K (e α) +
      ι K ((cartanEquivDual H).symm ((rootSystem H).root α) : L) := by
    rw [← lie_rootVectors (hef α).1 (hef α).2.1 (hef α).2.2, LieHom.map_lie, Ring.lie_def]
    abel
  have hI {α : H.root} (hα : b.IsPos α) {x : L} (hx : x ∈ rootSpace H (α.1 : H → K)) (c) :
      ι K x * c ∈ (positiveRootSpaces H b).map (ι K).toLinearMap * ⊤ :=
    Submodule.mul_mem_mul (Submodule.mem_map_of_mem
      (Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem hα hx))) Submodule.mem_top
  have h4 : killingCasimir K L - lift K ((ι K).comp H.incl) (casimirPart b) =
      ∑ α with b.IsPos α, ι K (e α) * ι K (f α) + ∑ α with ¬b.IsPos α, ι K (f α) * ι K (e α) := by
    rw [h1, h2, ← Finset.sum_filter_add_sum_filter_not Finset.univ b.IsPos,
      Finset.sum_congr rfl fun α (_ : α ∈ Finset.univ.filter fun α ↦ ¬b.IsPos α) ↦ h3 α,
      Finset.sum_add_distrib]
    abel
  refine h4 ▸ add_mem (sum_mem fun α hα ↦ hI (Finset.mem_filter.1 hα).2 (hef α).1 _)
    (sum_mem fun α hα ↦ hI ?_ (hef α).2.1 _)
  let := (rootSystem H).indexNeg
  exact (RootPairing.Base.IsPos.or_neg b α).resolve_left (Finset.mem_filter.1 hα).2

omit [CharZero K] [IsTriangularizable K H L] in
/-- The Killing form on the Cartan subalgebra gives a symmetric form on its dual. -/
theorem apply_cartanEquivDual_symm_comm (μ ν : Dual K H) :
    μ ((cartanEquivDual H).symm ν) = ν ((cartanEquivDual H).symm μ) := by
  have h (μ ν : Dual K H) : μ ((cartanEquivDual H).symm ν) =
      traceForm K H L ((cartanEquivDual H).symm μ) ((cartanEquivDual H).symm ν) :=
    (LinearMap.congr_fun ((cartanEquivDual H).apply_symm_apply μ) _).symm
  rw [h μ ν, traceForm_comm, ← h ν μ]

open scoped Classical in
/-- The sum of the roots that are not positive is the negative of twice the half-sum `ρ`. -/
theorem sum_not_isPos : ∑ α with ¬b.IsPos α, (rootSystem H).root α = -(2 : K) • b.rho := by
  let := (rootSystem H).indexNeg
  have h0 : ∑ α, (rootSystem H).root α = -∑ α, (rootSystem H).root α := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.neg H.root) _ _ fun α ↦ ?_
    change _ = -(rootSystem H).root ((rootSystem H).reflectionPerm α α)
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, neg_neg]
  have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ b.IsPos (rootSystem H).root
  have h2 : b.rho = (2 : K)⁻¹ • ∑ α with b.IsPos α, (rootSystem H).root α := rfl
  have h3 : (2 : K) • ∑ α, (rootSystem H).root α = 0 := by
    rw [two_smul, ← eq_neg_iff_add_eq_zero]
    exact h0
  rw [(smul_eq_zero.1 h3).resolve_left two_ne_zero] at h1
  rw [h2, smul_smul, neg_mul, mul_inv_cancel₀ two_ne_zero, neg_one_smul]
  exact eq_neg_of_add_eq_zero_right h1

omit [CharZero K] [IsTriangularizable K H L] in
/-- The value of an element of the dual at the element that represents it, in a basis. -/
theorem sum_mul_apply (μ : Dual K H) :
    ∑ k, μ (finBasis K H k) * μ ((cartanEquivDual H).symm ((finBasis K H).coord k)) =
      μ ((cartanEquivDual H).symm μ) := by
  have h := congrArg μ ((finBasis K H).sum_repr ((cartanEquivDual H).symm μ))
  rw [← h, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul, ← Basis.coord_apply, mul_comm, apply_cartanEquivDual_symm_comm]

open KacMoodyModules in
/-- **The infinitesimal characters on the Casimir element.**  The character of `λ` has the value
`(λ, λ) - (ρ, ρ)`, for the form on the dual of the Cartan subalgebra that the Killing form gives. -/
theorem infinitesimalCharacter_killingCasimir (l : Dual K H) :
    infinitesimalCharacter H b l ⟨killingCasimir K L, killingCasimir_mem_center K L⟩ =
      l ((cartanEquivDual H).symm l) - b.rho ((cartanEquivDual H).symm b.rho) := by
  classical
  have h (x : H) : lift K (lieCharacterEquivLinearDual.symm (l + b.rho)) (ι K x) = (l + b.rho) x :=
    lift_ι_apply K _ x
  rw [infinitesimalCharacter, harishChandraHom_killingCasimir, casimirPart, map_add, map_sum,
    map_sum]
  simp only [map_mul, h]
  rw [sum_mul_apply, ← map_sum, ← map_sum, sum_not_isPos]
  simp only [map_add, map_smul, LinearMap.add_apply, smul_eq_mul]
  rw [apply_cartanEquivDual_symm_comm l b.rho]
  ring

end ComplementaryLemmas.HarishChandra
