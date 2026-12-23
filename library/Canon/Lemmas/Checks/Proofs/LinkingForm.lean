/-
The linking form of a closed oriented manifold on torsion cohomology classes.
-/
import Canon.Bridge.Proofs.Manifold.PoincareDualMap
import Canon.Lemmas.Manifold.LinkingFormValue

/-!
# The linking form in cohomology

The source defines the linking form of a closed oriented manifold `M` of dimension `2k + 1` on the
torsion subgroup `T` of `H^{k+1}(M; ℤ)`, by `(a, b) ↦ ⟨δ⁻¹(a) ∪ b, [M]⟩`, where `δ` is the
connecting homomorphism from `H^k(M; ℚ/ℤ)` of the coefficient sequence `0 → ℤ → ℚ → ℚ/ℤ → 0`.
`Manifold.IsLinkingValue` is a relation on torsion classes of `H_k(M; ℤ)`.  Poincaré duality carries
one to the other, and every pair of torsion classes has exactly one value.

## Main results

* `Checks.LinkingForm.exists_isConnecting`: the image of `δ` contains `T`.
* `Checks.LinkingForm.isLinkingValue_iff`: on the Poincaré duals of two classes of `T` the value of
  the linking form is that of the source, for every choice of `δ⁻¹(a)`.
* `Checks.LinkingForm.existsUnique_isLinkingValue`: the linking form is defined on all torsion
  classes.
-/

open AlgebraicTopology BordismB Manifold CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace Checks.LinkingForm

variable {X : Type} [TopologicalSpace X] {k : ℕ}

/-- The connecting homomorphism `δ` of the coefficient sequence `0 → ℤ → ℚ → ℚ/ℤ → 0` sends the
class `c` to the class `a`: a cocycle that represents `c` is the reduction modulo `ℤ` of a rational
cochain whose coboundary is an integral cocycle that represents `a`. -/
def IsConnecting (c : singularCohomologyB ℤ X (AddCircle (1 : ℚ)) k)
    (a : singularCohomologyB ℤ X ℤ (k + 1)) : Prop :=
  ∃ (γ : singularCochain X ℚ k) (χ : singularCocyclesB ℤ X (AddCircle (1 : ℚ)) k)
    (α : singularCocyclesB ℤ X ℤ (k + 1)),
    (∀ σ, χ.1 σ = ((γ σ : ℚ) : AddCircle (1 : ℚ))) ∧
      (∀ σ, singularCoboundary ℤ X ℚ k γ σ = (α.1 σ : ℚ)) ∧
      Submodule.Quotient.mk χ = c ∧ Submodule.Quotient.mk α = a

/-- Every torsion class is in the image of the connecting homomorphism: if `n a = 0`, then `n` times
a cocycle of `a` is the coboundary of an integral cochain `β`, and `β / n` is a rational cochain to
reduce. -/
theorem exists_isConnecting {a : singularCohomologyB ℤ X ℤ (k + 1)} (ha : IsOfFinAddOrder a) :
    ∃ c, IsConnecting c a := by
  obtain ⟨n, hn, hna⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 ha
  obtain ⟨α, rfl⟩ := singularCohomologyB.exists_mk_eq a
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  obtain ⟨β, hβ⟩ := mem_singularCoboundaries_succ.1
    (singularCohomologyB.mk_eq_zero_iff.1 (show Submodule.Quotient.mk (n • α) = _ from hna))
  have hγ : ∀ σ, singularCoboundary ℤ X ℚ k (fun τ => (β τ : ℚ) * (n : ℚ)⁻¹) σ = (α.1 σ : ℚ) := by
    intro σ
    have h := congrFun (singularCoboundary_comp_addMonoidHom (X := X) ℤ
      ((AddMonoidHom.mulRight (n : ℚ)⁻¹).comp (Int.castAddHom ℚ)) k β) σ
    refine h.trans ?_
    rw [hβ]
    simp [mul_comm, hn0]
  obtain ⟨χ, hχ⟩ := exists_singularCocycles_eq_coe α.1 _ hγ
  exact ⟨_, _, χ, α, fun σ => congrFun hχ σ, hγ, rfl, rfl⟩

variable {M : ClosedOrientedManifold (k + (k + 1))}
  {y z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M.carrier)}

/-- The Poincaré dual of a torsion class is a torsion class. -/
theorem isOfFinAddOrder_of_isPoincareDual {a : singularCohomologyB ℤ M.carrier ℤ (k + 1)}
    (ha : IsOfFinAddOrder a) (hy : M.IsPoincareDual a y) : IsOfFinAddOrder y := by
  rw [← ClosedOrientedManifold.isPoincareDual_iff_poincareDualMap_eq.1 hy]
  exact M.poincareDualMap.toAddMonoidHom.isOfFinAddOrder ha

/-- **The linking form in cohomology.**  Let `a` and the class of the cocycle `β` be torsion classes
of `H^{k+1}(M; ℤ)`, let `y` and `z` be their Poincaré duals, and let `δ` send the class of the
cocycle `χ` to `a`.  The value of the linking form of `M` on `y` and `z` is `⟨χ ∪ β, [M]⟩`. -/
theorem isLinkingValue_iff {a : singularCohomologyB ℤ M.carrier ℤ (k + 1)}
    {β : singularCocyclesB ℤ M.carrier ℤ (k + 1)}
    {χ : singularCocyclesB ℤ M.carrier (AddCircle (1 : ℚ)) k} (ha : IsOfFinAddOrder a)
    (hβ : IsOfFinAddOrder (Submodule.Quotient.mk β : singularCohomologyB ℤ M.carrier ℤ (k + 1)))
    (hχ : IsConnecting (Submodule.Quotient.mk χ) a) (hy : M.IsPoincareDual a y)
    (hz : M.IsPoincareDual (Submodule.Quotient.mk β) z) (q : AddCircle (1 : ℚ)) :
    IsLinkingValue M.orientation y z q ↔
      q = singularCohomologyB.kronecker ℤ M.carrier (AddCircle (1 : ℚ)) (k + (k + 1))
        (Submodule.Quotient.mk ⟨cochainCup (LinearMap.lsmul ℤ (AddCircle (1 : ℚ))).flip k (k + 1)
          χ.1 β.1, cochainCup_mem_singularCocycles _ χ.2 β.2⟩) M.fundamentalClass := by
  rw [← hz.kronecker_eq χ]
  suffices h : IsLinkingValue M.orientation y z
      (singularCohomologyB.kronecker ℤ M.carrier (AddCircle (1 : ℚ)) k
        (Submodule.Quotient.mk χ) z) from ⟨fun h' => h'.unique h, fun h' => h' ▸ h⟩
  obtain ⟨μ, hμ⟩ := M.exists_isFundamentalCycle
  obtain ⟨γ, χ', α, hχ', hγ, hχχ', rfl⟩ := hχ
  obtain ⟨-, γ', -, β', -, hγ', -, hβ'⟩ := exists_isConnecting hβ
  rw [← hβ'] at hz
  obtain ⟨c, hc, hcα⟩ := exists_cycles_singularChainEval_eq_cochainCup (p := k) α.1
    (mem_singularCocycles.1 α.2) μ hμ.boundary_eq_zero
  obtain ⟨c', hc', hcβ⟩ := exists_cycles_singularChainEval_eq_cochainCup (p := k) β'.1
    (mem_singularCocycles.1 β'.2) μ hμ.boundary_eq_zero
  have hyt := isOfFinAddOrder_of_isPoincareDual ha hy
  have hzt := isOfFinAddOrder_of_isPoincareDual (hβ' ▸ hβ) hz
  obtain rfl := ((ClosedOrientedManifold.isPoincareDual_mk_iff α hμ).1 hy).trans hcα.symm
  obtain rfl := ((ClosedOrientedManifold.isPoincareDual_mk_iff β' hμ).1 hz).trans hcβ.symm
  rw [← hχχ']
  exact isLinkingValue_of_capProducts M.orientation μ hμ α.1 β'.1 γ γ' χ' c c' hγ hγ' hχ' hc hc' hyt
    hzt

/-- **The linking form is defined on all torsion classes.**  On a closed oriented manifold of
dimension `2k + 3` every pair of torsion classes of degree `k + 1` has exactly one value: by
Poincaré duality the classes are the duals of torsion classes. -/
theorem existsUnique_isLinkingValue {M : ClosedOrientedManifold (k + 1 + (k + 1 + 1))}
    {y z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M.carrier)} (hy : IsOfFinAddOrder y)
    (hz : IsOfFinAddOrder z) : ∃! q, IsLinkingValue M.orientation y z q := by
  have hbij := M.bijective_poincareDualMap (q := k) (p := k + 1)
  obtain ⟨a, rfl⟩ := hbij.2 y
  obtain ⟨b, rfl⟩ := hbij.2 z
  obtain ⟨β, rfl⟩ := singularCohomologyB.exists_mk_eq b
  have hinj (x : singularCohomologyB ℤ M.carrier ℤ (k + 1 + 1)) :=
    hbij.1.isOfFinAddOrder_iff (f := M.poincareDualMap.toAddMonoidHom) (x := x)
  obtain ⟨c, hc⟩ := exists_isConnecting ((hinj _).1 hy)
  obtain ⟨χ, rfl⟩ := singularCohomologyB.exists_mk_eq c
  have h := isLinkingValue_iff ((hinj _).1 hy) ((hinj _).1 hz) hc
    (ClosedOrientedManifold.isPoincareDual_poincareDualMap a)
    (ClosedOrientedManifold.isPoincareDual_poincareDualMap (Submodule.Quotient.mk β))
  exact ⟨_, (h _).2 rfl, fun q hq => (h q).1 hq⟩

end Checks.LinkingForm
