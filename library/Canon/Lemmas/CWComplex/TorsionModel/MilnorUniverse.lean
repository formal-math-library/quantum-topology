/-
Lemmas only: Milnor torsions along homeomorphisms between universes.
-/
import Canon.Lemmas.CWComplex.MilnorTorsionPush
import Canon.Lemmas.CWComplex.TorsionModel.Map
import Canon.Lemmas.CWComplex.TorsionModel.Universe

/-!
# Milnor torsions along homeomorphisms between universes

A homeomorphism `X ≃ₜ Y` of finite CW complexes in any two universes carries a maximal abelian
covering of `X` to one of `Y`, and so the Milnor torsions of `X` to those of `Y`, along the
isomorphism of first homology modulo torsion.

## Main results

* `IsMaximalAbelianCovering.exists_congr`: the covering.
* `Topology.CWComplex.IsMilnorTorsion.exists_push`: the torsions.
-/

open CategoryTheory AlgebraicTopology Topology

universe u v

noncomputable section

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]

/-- **A maximal abelian covering along a homeomorphism** between universes. -/
theorem IsMaximalAbelianCovering.exists_congr (Φ : X ≃ₜ Y)
    (θ : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X) ≃+
      ((singularHomologyFunctor (ModuleCat.{v} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{v} ℤ))).obj (TopCat.of Y))
    (hθ : ∀ h, θ h = singularHomologyCongr ℤ Φ 1 h) {E : Type u} [TopologicalSpace E]
    [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E] {p : C(E, X)}
    (hp : IsMaximalAbelianCovering p) :
    ∃ (E' : Type v) (_ : TopologicalSpace E')
      (_ : AddAction (((singularHomologyFunctor (ModuleCat.{v} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{v} ℤ))).obj (TopCat.of Y)) E') (p' : C(E', Y)) (e : E ≃ₜ E'),
      IsMaximalAbelianCovering p' ∧
      ∀ h x, e (h +ᵥ x) = θ h +ᵥ e x := by
  classical
  have : Small.{v} X := small_of_injective Φ.injective
  have : Small.{v} (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) := small_of_injective θ.injective
  have : Small.{v} E := by
    refine small_of_surjective (f := fun y : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) × X =>
        y.1 +ᵥ Function.surjInv hp.1.surjective y.2) fun x => ?_
    obtain ⟨g, hg⟩ := hp.1.apply_eq_iff_mem_orbit.1
      (Function.surjInv_eq hp.1.surjective (p x)).symm
    exact ⟨(g, p x), hg⟩
  let e : E ≃ₜ Shrink.{v} E := Shrink.homeomorph E
  let _ : AddAction (((singularHomologyFunctor (ModuleCat.{v} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{v} ℤ))).obj (TopCat.of Y)) (Shrink.{v} E) :=
    { vadd := fun h y => e (θ.symm h +ᵥ e.symm y)
      zero_vadd := fun y => by
        show e (θ.symm 0 +ᵥ e.symm y) = y
        rw [map_zero, zero_vadd, e.apply_symm_apply]
      add_vadd := fun h h' y => by
        show e (θ.symm (h + h') +ᵥ e.symm y) = e (θ.symm h +ᵥ e.symm (e (θ.symm h' +ᵥ e.symm y)))
        rw [e.symm_apply_apply, map_add, add_vadd] }
  have hvadd : ∀ h x, e (h +ᵥ x) = θ h +ᵥ e x := fun h x => by
    show _ = e (θ.symm (θ h) +ᵥ e.symm (e x))
    rw [θ.symm_apply_apply, e.symm_apply_apply]
  have hcov := hp.1
  have := hp.2.1
  refine ⟨Shrink.{v} E, inferInstance, inferInstance,
    ⟨fun y => Φ (p (e.symm y)), Φ.continuous.comp (p.continuous.comp e.symm.continuous)⟩, e,
    ⟨?_, e.surjective.pathConnectedSpace e.continuous, fun σ h hσ => ?_⟩, hvadd⟩
  · refine
      { toIsQuotientMap :=
          (Φ.isQuotientMap.comp hcov.toIsQuotientMap).comp e.symm.isQuotientMap
        continuous_const_vadd := fun h =>
          e.continuous.comp ((hcov.continuous_const_vadd _).comp e.symm.continuous)
        apply_eq_iff_mem_orbit := fun {y₁ y₂} => ?_
        disjoint := fun y => ?_ }
    · refine Φ.injective.eq_iff.trans (hcov.apply_eq_iff_mem_orbit.trans ⟨?_, ?_⟩)
      · rintro ⟨g, hg⟩
        refine ⟨θ g, ?_⟩
        show e (θ.symm (θ g) +ᵥ e.symm y₂) = y₁
        rw [θ.symm_apply_apply]
        exact (congrArg e hg).trans (e.apply_symm_apply y₁)
      · rintro ⟨h, rfl⟩
        refine ⟨θ.symm h, ?_⟩
        exact (e.symm_apply_apply _).symm
    · obtain ⟨U, hU, hU'⟩ := hcov.disjoint (e.symm y)
      refine ⟨e.symm ⁻¹' U, e.symm.continuous.continuousAt.preimage_mem_nhds hU, fun h hh => ?_⟩
      obtain ⟨-, ⟨z, hz, rfl⟩, hz'⟩ := hh
      have h0 := hU' (θ.symm h)
        ⟨θ.symm h +ᵥ e.symm z, ⟨e.symm z, hz, rfl⟩, by
          rw [← e.symm_apply_apply (θ.symm h +ᵥ e.symm z)]
          exact hz'⟩
      rwa [AddEquiv.map_eq_zero_iff] at h0
  · obtain ⟨z, hz, hh⟩ := hp.2.2 ((e.symm : C(Shrink.{v} E, E)).comp σ) (θ.symm h) (by
      show e.symm (σ _) = θ.symm h +ᵥ e.symm (σ _)
      rw [hσ]
      exact e.symm_apply_apply _)
    obtain ⟨z', hz'⟩ := exists_cycle_singularChainCongr Φ 1 z
    refine ⟨z', hz'.trans ((congrArg _ hz).trans (singularChainCongr_simplexChain Φ _)), ?_⟩
    refine (singularHomologyCongr_homologyπ Φ 1 z z' hz').symm.trans ?_
    rw [hh, ← hθ]
    exact θ.apply_symm_apply h

/-- Solving an equation up to a sign and a group element. -/
theorem MonoidAlgebra.eq_sign_mul_of_eq {G : Type*} [CommGroup G] {K : Type*} [CommRing K]
    (φ : MonoidAlgebra ℤ G →+* K) (ε : ℤˣ) (g : G) {a b : K}
    (h : b = ((ε : ℤ) : K) * φ (MonoidAlgebra.of ℤ G g) * a) :
    a = ((ε : ℤ) : K) * φ (MonoidAlgebra.of ℤ G g⁻¹) * b := by
  have hε : ((ε : ℤ) : K) * ((ε : ℤ) : K) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hg : φ (MonoidAlgebra.of ℤ G g⁻¹) * φ (MonoidAlgebra.of ℤ G g) = 1 := by
    rw [← map_mul φ, ← map_mul, inv_mul_cancel, map_one, map_one]
  calc a = (((ε : ℤ) : K) * ((ε : ℤ) : K)) *
        (φ (MonoidAlgebra.of ℤ G g⁻¹) * φ (MonoidAlgebra.of ℤ G g)) * a := by
        rw [hε, hg, one_mul, one_mul]
    _ = _ := by
        rw [h]
        ring

namespace Topology.CWComplex

/-- The homomorphisms to the fields of fractions along an isomorphism of first homology. -/
theorem milnorHom_comp_mapDomainRingEquiv
    (θ : ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) ⧸ AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) ≃+
      ((((singularHomologyFunctor (ModuleCat.{v} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{v} ℤ))).obj (TopCat.of Y)) ⧸ AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{v} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{v} ℤ))).obj (TopCat.of Y))))
    (θ₁ : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) ≃+ (((singularHomologyFunctor (ModuleCat.{v} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{v} ℤ))).obj (TopCat.of Y)))
    (hθ : ∀ g, θ (QuotientAddGroup.mk g) = QuotientAddGroup.mk (θ₁ g))
    (σ : FractionRing (MonoidAlgebra ℤ (Multiplicative
        ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) ⧸ AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))) →+*
      FractionRing (MonoidAlgebra ℤ (Multiplicative
        ((((singularHomologyFunctor (ModuleCat.{v} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{v} ℤ))).obj (TopCat.of Y)) ⧸ AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{v} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{v} ℤ))).obj (TopCat.of Y))))))
    (hσ : ∀ r, σ (algebraMap _ _ r) = algebraMap _ _
      (MonoidAlgebra.mapDomainRingEquiv ℤ (AddEquiv.toMultiplicative θ) r)) :
    σ.comp (milnorHom X) = (milnorHom Y).comp
      (MonoidAlgebra.mapDomainRingEquiv ℤ (AddEquiv.toMultiplicative θ₁)).toRingHom := by
  refine MonoidAlgebra.ringHom_ext (fun k => ?_) fun a => ?_
  · simp [milnorHom, hσ]
  · simp only [milnorHom, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      MonoidAlgebra.mapDomainRingEquiv_single]
    rw [hσ]
    simp [hθ]

end Topology.CWComplex

namespace Topology.CWComplex.IsMilnorTorsion

open Topology.RelCWComplex

variable [T2Space X] [ConnectedSpace X] [CWComplex (Set.univ : Set X)]
  [Finite (Set.univ : Set X)] [T2Space Y] [ConnectedSpace Y] [CWComplex (Set.univ : Set Y)]
  [Finite (Set.univ : Set Y)]

/-- **Milnor torsions along a homeomorphism** between universes: if `x / s` is one of `X`, then
the image of `x / s` is one of `Y`. -/
theorem exists_push (Φ : X ≃ₜ Y)
    (θ : ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) ≃+
      ((((singularHomologyFunctor (ModuleCat.{v} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{v} ℤ))).obj (TopCat.of Y)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{v} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{v} ℤ))).obj (TopCat.of Y))))
    (hθ : ∀ g, θ (QuotientAddGroup.mk g) = QuotientAddGroup.mk (singularHomologyCongr ℤ Φ 1 g))
    {τ} (hτ : IsMilnorTorsion (X := X) τ) {s x}
    (hx : τ * algebraMap _ (FractionRing _) s = algebraMap _ (FractionRing _) x) :
    ∃ τ', IsMilnorTorsion (X := Y) τ' ∧
      τ' * algebraMap _ (FractionRing _)
          (MonoidAlgebra.mapDomainRingEquiv ℤ (AddEquiv.toMultiplicative θ) s) =
        algebraMap _ (FractionRing _)
          (MonoidAlgebra.mapDomainRingEquiv ℤ (AddEquiv.toMultiplicative θ) x) := by
  obtain ⟨E, _, _, p, hp, hT⟩ := hτ
  have hτ' : IsMilnorTorsion (X := X) τ := ⟨E, inferInstance, inferInstance, p, hp, hT⟩
  let θ₁ : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X) ≃+
      ((singularHomologyFunctor (ModuleCat.{v} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{v} ℤ))).obj (TopCat.of Y) :=
    (singularHomologyCongr ℤ Φ 1).toAddEquiv
  obtain ⟨E', _, _, p', e, hp', he⟩ := hp.exists_congr Φ θ₁ fun _ => rfl
  have := hp.1.toMultiplicative.toContinuousConstSMul
  have := hp'.1.toMultiplicative.toContinuousConstSMul
  obtain ⟨τ₁, -, hmodel⟩ := exists_isModelTorsion hp
  obtain ⟨ε, g, hg⟩ := exists_eq_mul_of_isModelTorsion hp hτ' hmodel
  let κ := MonoidAlgebra.mapDomainRingEquiv ℤ (AddEquiv.toMultiplicative θ)
  let σ := IsFractionRing.ringEquivOfRingEquiv (K := FractionRing (MonoidAlgebra ℤ (Multiplicative
      ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))))
    (L := FractionRing (MonoidAlgebra ℤ (Multiplicative
      ((((singularHomologyFunctor (ModuleCat.{v} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{v} ℤ))).obj (TopCat.of Y)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{v} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{v} ℤ))).obj (TopCat.of Y)))))) κ
  have hσ : ∀ r, σ (algebraMap _ _ r) = algebraMap _ _ (κ r) := fun r =>
    IsFractionRing.ringEquivOfRingEquiv_algebraMap κ r
  have hhom := milnorHom_comp_mapDomainRingEquiv θ θ₁ hθ σ.toRingHom hσ
  have hmodel' : IsModelTorsion E' (milnorHom Y) (σ τ₁) :=
    hmodel.congr_universe e
      (AddEquiv.toMultiplicative θ₁)
      (fun a y => he a.toAdd y) σ.toRingHom fun r => RingHom.congr_fun hhom r
  obtain ⟨τ₂, hτ₂, -⟩ := exists_isModelTorsion hp'
  obtain ⟨ε₂, g₂, hg₂⟩ := exists_eq_mul_of_isModelTorsion hp' hτ₂ hmodel'
  refine ⟨σ τ, ?_, by rw [← hσ, ← hσ, ← map_mul, hx]⟩
  have h₁ : IsMilnorTorsion (X := Y) (σ τ₁) := by
    rw [MonoidAlgebra.eq_sign_mul_of_eq (algebraMap _ _) ε₂ g₂ hg₂]
    exact hτ₂.mul ε₂ g₂⁻¹
  have h₂ : σ τ = ((ε : ℤ) : FractionRing _) * algebraMap _ _
      (MonoidAlgebra.of ℤ _ (AddEquiv.toMultiplicative θ g)) * σ τ₁ := by
    rw [hg, map_mul, map_mul, map_intCast, hσ]
    simp only [κ, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainRingEquiv_single]
  rw [h₂]
  exact h₁.mul ε _

end Topology.CWComplex.IsMilnorTorsion

end
