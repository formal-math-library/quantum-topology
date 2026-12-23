/-
The orders of the Alexander module of a presented group read from its Alexander matrix.
-/
import Canon.Alexander.FoxCalculus
import Canon.Lemmas.Alexander.MultiFoxCrowell

/-!
# Orders of the Alexander module and the Alexander matrix

For a finitely presented group mapped onto `ℤⁿ`, `n ≥ 2`, the orders of the Alexander module are
the greatest common divisors of the first elementary ideal of the Alexander matrix
(`Alexander.isOrder_multiModule_iff_matrix`).
-/

namespace Alexander

open AddMonoidAlgebra

variable {n k m : ℕ}

/-- The Alexander matrix of a presentation, pushed along a homomorphism of the abelianised
presented group, is the matrix of the free differentials read along the composite. -/
theorem matrix_map_lift (r : Fin m → FreeGroup (Fin k))
    (χ : PresentedGroup (Set.range r) →* Multiplicative (Fin n → ℤ)) :
    (matrix r).map (MonoidAlgebra.lift ℤ (AddMonoidAlgebra ℤ (Fin n → ℤ)) _
      ((AddMonoidAlgebra.of ℤ (Fin n → ℤ)).comp (Abelianization.lift χ))) =
      multiMatrix r (χ.comp (PresentedGroup.mk (Set.range r))) := by
  refine Matrix.ext fun i j => ?_
  change MonoidAlgebra.lift ℤ (AddMonoidAlgebra ℤ (Fin n → ℤ)) _
      ((AddMonoidAlgebra.of ℤ (Fin n → ℤ)).comp (Abelianization.lift χ))
      (MonoidAlgebra.mapDomainRingHom ℤ (Abelianization.of.comp (PresentedGroup.mk (Set.range r)))
        (FreeGroup.foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup (Fin k)) (r i)))) =
    multiHom (χ.comp (PresentedGroup.mk (Set.range r)))
      (FreeGroup.foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup (Fin k)) (r i)))
  induction FreeGroup.foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup (Fin k)) (r i)) using
    MonoidAlgebra.induction_on with
  | of g =>
    rw [multiHom_of, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainRingHom_apply,
      MonoidAlgebra.mapDomain_single, MonoidAlgebra.lift_single, one_smul]
    rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | smul c x hx => rw [map_zsmul, map_zsmul, hx, map_zsmul]

/-- For a finitely presented group with a homomorphism onto `ℤⁿ`, `n ≥ 2`, the orders of the
Alexander module are the greatest common divisors of the first elementary ideal of the Alexander
matrix. -/
theorem isOrder_multiModule_iff_matrix (hn : 2 ≤ n) {G : Type*} [Group G]
    (ψ : G →* Multiplicative (Fin n → ℤ)) (hψ : Function.Surjective ψ)
    (r : Fin m → FreeGroup (Fin k)) (e : PresentedGroup (Set.range r) ≃* G)
    (Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    Module.IsOrderB (AddMonoidAlgebra ℤ (Fin n → ℤ)) (MultiModule ψ hψ) Δ ↔
      ((matrix r).map (MonoidAlgebra.lift ℤ (AddMonoidAlgebra ℤ (Fin n → ℤ)) _
          ((AddMonoidAlgebra.of ℤ (Fin n → ℤ)).comp
            (Abelianization.lift (ψ.comp e.toMonoidHom))))).elementaryIdeal 1 ≤ Ideal.span {Δ} ∧
        ∀ d : AddMonoidAlgebra ℤ (Fin n → ℤ),
          ((matrix r).map (MonoidAlgebra.lift ℤ (AddMonoidAlgebra ℤ (Fin n → ℤ)) _
            ((AddMonoidAlgebra.of ℤ (Fin n → ℤ)).comp
              (Abelianization.lift (ψ.comp e.toMonoidHom))))).elementaryIdeal 1 ≤
            Ideal.span {d} → d ∣ Δ := by
  have := isGCDMonoid_int_pi n
  have := isNoetherianRing_int_pi n
  rw [matrix_map_lift, MonoidHom.comp_assoc]
  have hπ : Function.Surjective (e.toMonoidHom.comp (PresentedGroup.mk (Set.range r))) :=
    e.surjective.comp (PresentedGroup.mk_surjective _)
  have hker : (e.toMonoidHom.comp (PresentedGroup.mk (Set.range r))).ker =
      Subgroup.normalClosure (Set.range r) := by
    rw [← MonoidHom.comap_ker, (MonoidHom.ker_eq_bot_iff _).2 e.injective,
      MonoidHom.comap_bot]
    exact QuotientGroup.ker_mk' _
  obtain ⟨a₀, h₀⟩ := hψ (Multiplicative.ofAdd (Pi.single ⟨0, by lia⟩ 1))
  obtain ⟨a₁, h₁⟩ := hψ (Multiplicative.ofAdd (Pi.single ⟨1, by lia⟩ 1))
  obtain ⟨g₀, hg₀⟩ := hπ a₀
  obtain ⟨g₁, hg₁⟩ := hπ a₁
  refine isOrder_multiModule_iff_of_isRelPrime r _ ψ hπ hker hψ g₀ g₁ ?_ Δ
  rw [hg₀, hg₁, h₀, h₁]
  exact isRelPrime_single_sub_one fun h => by simp [Fin.ext_iff] at h

end Alexander
