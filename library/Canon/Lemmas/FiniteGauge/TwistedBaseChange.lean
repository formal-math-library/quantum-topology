/-
The characteristic class of principal bundles moved along a homeomorphism of the base and of
disjoint unions of bundles.
-/
import Canon.AlgebraicTopology.HomologySphere
import Canon.Lemmas.FiniteGauge.BaseChange
import Canon.Lemmas.FiniteGauge.CharClassNaturality
import Canon.Lemmas.SingularCohomology.Kronecker

/-!
# The characteristic class under homeomorphisms and disjoint unions

The characteristic class is natural along maps of bundles
(`FiniteGauge.PrincipalBundleB.charClass_eq_map`).  Here are the two cases used for the action:
the class of the bundle moved along a homeomorphism of the base, the class of a disjoint union
of bundles, and the values of these classes on homology classes.

* `FiniteGauge.PrincipalBundleB.kronecker_charClass_mapHomeomorph`: a homeomorphism of the base
  does not change the value of the class on a homology class.
* `FiniteGauge.PrincipalBundleB.kronecker_charClass_sum`: on a disjoint union the value is the
  sum of the values on the two parts.
-/

universe u v w

open AlgebraicTopology

namespace FiniteGauge

namespace PrincipalBundleB

variable {Γ : Type v} [Group Γ] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

variable {A : Type w} [CommGroup A]

/-- The class of a bundle is the pull-back, along a homeomorphism of the base, of the class of
the bundle moved along that homeomorphism. -/
theorem charClass_eq_map_mapHomeomorph (φ : X ≃ₜ Y) (P : PrincipalBundleB Γ X)
    {n : ℕ} {ω : (Fin n → Γ) → A}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut A) ω) :
    P.charClass ω =
      singularCohomologyB.map ℤ (Additive A) n (φ : C(X, Y)) ((P.mapHomeomorph φ).charClass ω) :=
  (P.mapHomeomorph φ).charClass_eq_map P (φ : C(X, Y)) (F := id) continuous_id
    (fun _ _ => rfl) (fun _ => rfl) hω

/-- The first summand of a disjoint union of bundles has the class of the union pulled back
along the inclusion of the first part of the base. -/
theorem charClass_eq_map_sum_inl (P : PrincipalBundleB Γ X) (Q : PrincipalBundleB Γ Y)
    {n : ℕ} {ω : (Fin n → Γ) → A}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut A) ω) :
    P.charClass ω =
      singularCohomologyB.map ℤ (Additive A) n (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y))
        ((P.sum Q).charClass ω) :=
  (P.sum Q).charClass_eq_map P (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)) (F := Sum.inl)
    continuous_inl (fun _ _ => rfl) (fun _ => rfl) hω

/-- The second summand of a disjoint union of bundles has the class of the union pulled back
along the inclusion of the second part of the base. -/
theorem charClass_eq_map_sum_inr (P : PrincipalBundleB Γ X) (Q : PrincipalBundleB Γ Y)
    {n : ℕ} {ω : (Fin n → Γ) → A}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut A) ω) :
    Q.charClass ω =
      singularCohomologyB.map ℤ (Additive A) n (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y))
        ((P.sum Q).charClass ω) :=
  (P.sum Q).charClass_eq_map Q (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)) (F := Sum.inr)
    continuous_inr (fun _ _ => rfl) (fun _ => rfl) hω

/-- Moving a bundle and a homology class along a homeomorphism of the base does not change the
value of the characteristic class on the homology class. -/
theorem kronecker_charClass_mapHomeomorph (φ : X ≃ₜ Y) (P : PrincipalBundleB Γ X)
    {n : ℕ} {ω : (Fin n → Γ) → A}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut A) ω)
    (μ : singularHomology ℤ n X) :
    singularCohomologyB.kronecker ℤ Y (Additive A) n ((P.mapHomeomorph φ).charClass ω)
        ((((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom (φ : C(X, Y)))).hom μ) =
      singularCohomologyB.kronecker ℤ X (Additive A) n (P.charClass ω) μ := by
  rw [charClass_eq_map_mapHomeomorph φ P hω]
  exact (singularCohomologyB.kronecker_map _ _ _ _).symm

/-- On a disjoint union of bundles the value of the characteristic class on the sum of the
images of a homology class of each part is the sum of the values on the two parts. -/
theorem kronecker_charClass_sum (P : PrincipalBundleB Γ X) (Q : PrincipalBundleB Γ Y)
    {n : ℕ} {ω : (Fin n → Γ) → A}
    (hω : groupCohomology.IsMulCocycleOf (1 : Γ →* MulAut A) ω)
    (μ : singularHomology ℤ n X) (ν : singularHomology ℤ n Y) :
    singularCohomologyB.kronecker ℤ (X ⊕ Y) (Additive A) n ((P.sum Q).charClass ω)
        ((((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
            (TopCat.ofHom (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)))).hom μ +
          (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
            (TopCat.ofHom (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)))).hom ν) =
      singularCohomologyB.kronecker ℤ X (Additive A) n (P.charClass ω) μ +
        singularCohomologyB.kronecker ℤ Y (Additive A) n (Q.charClass ω) ν := by
  rw [map_add, charClass_eq_map_sum_inl P Q hω, charClass_eq_map_sum_inr P Q hω]
  congr 1
  · exact (singularCohomologyB.kronecker_map _ _ _ _).symm
  · exact (singularCohomologyB.kronecker_map _ _ _ _).symm

end PrincipalBundleB

end FiniteGauge
