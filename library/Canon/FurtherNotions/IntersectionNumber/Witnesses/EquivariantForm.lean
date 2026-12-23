/-
The intersection form of an infinite cyclic covering.
-/
import Canon.FurtherNotions.IntersectionNumber.Witnesses.WallForm
import Canon.Topology.InfiniteCyclicCovering.Sanity

/-!
# The intersection form of an infinite cyclic covering

An infinite cyclic covering is a regular covering, and its group is the group of the integers.  The
equivariant intersection number is the Wall intersection number for this group.

## Main results

* `FurtherNotions.Wall.exists_intMulEquiv`: the comparison with the Wall intersection number.
* `MixedLemmas.IsEquivariantIntersectionNumber.translate_left`,
  `MixedLemmas.IsEquivariantIntersectionNumber.symm`: the form is sesquilinear and hermitian.
-/

open AlgebraicTopology CategoryTheory Set TopManifold Topology
open FurtherNotions.Wall (H push)
open scoped LaurentPolynomial

noncomputable section

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] {k : ℕ} {o : Orientation (k + k) E}
  {p : C(E, X)} {t : E ≃ₜ E} {x y : H k E} {f g : ℤ[T;T⁻¹]}

namespace FurtherNotions.Wall

/-- The neutral elements of the two rings. -/
theorem coeff_one {G : Type*} [Group G] (φ : Multiplicative ℤ ≃* G) (n : ℤ) :
    (1 : MonoidAlgebra ℤ G).coeff (φ (.ofAdd n)) = (1 : ℤ[T;T⁻¹]).coeff n := by
  classical
  rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    ← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]
  exact if_congr ((eq_comm.trans (map_eq_one_iff φ φ.injective)).trans
    (ofAdd_eq_one.trans eq_comm)) rfl rfl

/-- **The group of the integers.**  For an infinite cyclic covering the group `π₁(X)/N` is infinite
cyclic, and the Wall intersection number is the equivariant intersection number. -/
theorem exists_intMulEquiv {e₀ : E} {N : Subgroup (FundamentalGroup.Concat X (p e₀))} [N.Normal]
    (hp : IsInfiniteCyclicCovering p t) (hN : (FundamentalGroup.Concat.map p rfl).range = N) :
    ∃ φ : Multiplicative ℤ ≃* FundamentalGroup.Concat X (p e₀) ⧸ N,
      (∀ (n : ℤ) (τ : deckTransformations p), τ.1 = t ^ n → ∀ γ : Path e₀ (τ.1 e₀),
        φ (.ofAdd n) = loop (congrFun τ.2 e₀) γ) ∧
      ∀ {o : Orientation (k + k) E} {x y} {f : ℤ[T;T⁻¹]} {g},
        (∀ n : ℤ, g.coeff (φ (.ofAdd n)) = f.coeff n) →
          (MixedLemmas.IsEquivariantIntersectionNumber o p t x y f ↔
            IsIntersectionNumber o p N x y g) := by
  have := hp.2.2.1
  obtain ⟨ψ, hψ⟩ := exists_mulEquiv_deck hp
  have hψ' : ∀ n : Multiplicative ℤ, (ψ n).1 = t ^ n.toAdd := fun n => congrArg _ (hψ n.toAdd)
  obtain ⟨φ, hφ⟩ := exists_deckMulEquiv (isNormalCovering hp) hN
  refine ⟨ψ.trans φ, fun n τ hτ γ => ?_, fun {o x y f g} hfg => ⟨fun h => ?_, fun h =>
    ⟨hp, h.2.2.2.1, fun n => ?_⟩⟩⟩
  · rw [← hφ, MulEquiv.trans_apply, hψ]
    exact congrArg φ (Subtype.ext hτ.symm)
  · refine (isIntersectionNumber_iff (isNormalCovering hp) hp.2.1 h.2.1 hN hφ).2 fun τ => ?_
    obtain ⟨n, rfl⟩ := ψ.surjective τ
    have h1 := h.2.2 n.toAdd
    rwa [← hfg, ← hψ'] at h1
  · have h1 := (isIntersectionNumber_iff (isNormalCovering hp) hp.2.1 h.2.2.2.1 hN hφ).1 h
      (ψ (.ofAdd n))
    rwa [hψ', ← MulEquiv.trans_apply, hfg] at h1

end FurtherNotions.Wall

namespace MixedLemmas

/-- **Existence.**  Two classes of an infinite cyclic covering with an intersection number have an
equivariant one. -/
theorem exists_isEquivariantIntersectionNumber [T2Space X] (hp : IsInfiniteCyclicCovering p t)
    (ho : ∃ o' : Orientation (k + k) X, ∀ e, ∃ U ∈ 𝓝 e, o.PreservesOn o' p U) {m : ℤ}
    (h : IsIntersectionNumber o x y m) : ∃ f, IsEquivariantIntersectionNumber o p t x y f := by
  have := hp.2.2.1
  obtain ⟨φ, hφ⟩ := FurtherNotions.Wall.exists_mulEquiv_deck hp
  obtain ⟨f, hf⟩ := FurtherNotions.Wall.exists_finsupp (ρ := fun n : ℤ => t ^ n) (fun C K hC hK =>
    ((FurtherNotions.Wall.finite_setOf_deck_mem (FurtherNotions.Wall.isNormalCovering hp) hC hK).preimage
      (f := fun n : ℤ => φ (.ofAdd n)) φ.injective.injOn).subset fun n hn => by
        rwa [mem_preimage, hφ]) h
  exact ⟨.ofCoeff f, hp, ho, hf⟩

namespace IsEquivariantIntersectionNumber

/-- The inverse transformation inverts the variable. -/
theorem inv (h : IsEquivariantIntersectionNumber o p t x y f) :
    IsEquivariantIntersectionNumber o p t⁻¹ x y (LaurentPolynomial.invert f) :=
  ⟨h.1.inv, h.2.1, fun n => by
    rw [LaurentPolynomial.invert_apply, inv_zpow']
    exact h.2.2 (-n)⟩

/-- **Translates of the second class**: `λ(x, tᵐ y) = t⁻ᵐ λ(x, y)`. -/
theorem translate_right (h : IsEquivariantIntersectionNumber o p t x y f) (m : ℤ) :
    IsEquivariantIntersectionNumber o p t x (push ((t ^ m : E ≃ₜ E) : C(E, E)) y)
      (LaurentPolynomial.T (-m) * f) := by
  refine ⟨h.1, h.2.1, fun n => ?_⟩
  have h1 : push ((t ^ n : E ≃ₜ E) : C(E, E)) (push ((t ^ m : E ≃ₜ E) : C(E, E)) y) =
      push ((t ^ (n + m) : E ≃ₜ E) : C(E, E)) y := by
    rw [FurtherNotions.Wall.push_push, zpow_add]
    rfl
  have h2 : (LaurentPolynomial.T (-m) * f).coeff n = f.coeff (n + m) := by
    rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_neg, add_comm]
  exact h1 ▸ h2 ▸ h.2.2 (n + m)

variable (hE : IsTopologicalManifold (k + k) E) (hX : IsTopologicalManifold (k + k) X) (hk : 0 < k)

include hE hX hk

/-- The covering transformations keep the intersection numbers. -/
theorem map_zpow (h : IsEquivariantIntersectionNumber o p t x y f) (m n : ℤ) :
    IsIntersectionNumber o (push ((t ^ m : E ≃ₜ E) : C(E, E)) x)
      (push ((t ^ (m + n) : E ≃ₜ E) : C(E, E)) y) (f.coeff n) := by
  have := hE.t2Space
  have : NeZero (k + k) := ⟨by omega⟩
  obtain ⟨hp, ⟨o', ho'⟩, h⟩ := h
  have h1 := (h n).map (t ^ m) (FurtherNotions.Wall.preservesOn_deck hE hX hp.1.isLocalHomeomorph ho'
    ⟨t ^ m, (hp.comp_eq_iff_mem_zpowers _).2 ⟨m, rfl⟩⟩)
  rw [zpow_add]
  rwa [FurtherNotions.Wall.push_push] at h1

/-- **Translates**: `λ(tᵐ x, y) = tᵐ λ(x, y)`. -/
theorem translate_left (h : IsEquivariantIntersectionNumber o p t x y f) (m : ℤ) :
    IsEquivariantIntersectionNumber o p t (push ((t ^ m : E ≃ₜ E) : C(E, E)) x) y
      (LaurentPolynomial.T m * f) := by
  refine ⟨h.1, h.2.1, fun n => ?_⟩
  have h1 := h.map_zpow hE hX hk m (n - m)
  rwa [add_sub_cancel, ← neg_add_eq_sub, ← one_mul (f.coeff _),
    ← AddMonoidAlgebra.coeff_single_mul_apply] at h1

/-- **Symmetry**: `λ(y, x)` is `(-1)ᵏ` times the conjugate of `λ(x, y)`. -/
theorem symm (h : IsEquivariantIntersectionNumber o p t x y f)
    (h' : IsEquivariantIntersectionNumber o p t y x g) :
    g = (-1 : ℤ) ^ k • LaurentPolynomial.invert f := by
  ext n
  have h1 := h.map_zpow hE hX hk n (-n)
  rw [add_neg_cancel, zpow_zero] at h1
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, LaurentPolynomial.invert_apply, smul_eq_mul]
  exact IsIntersectionNumber.symm hE hk (FurtherNotions.Wall.push_id y ▸ h1) (h'.2.2 n)

end IsEquivariantIntersectionNumber

end MixedLemmas
