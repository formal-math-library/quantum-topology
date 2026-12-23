/-
Homology facts for the pieces of a double covering along a plane.
-/
import Canon.Lemmas.CassonGordon.SliceCover.BranchedChart
import Canon.Lemmas.SingularHomology.Basic

/-!
# Pieces of the double covering along a plane

Coefficient changes between `ℤ` and its lift, the homology of the punctured squaring model, and
the fact that the preimage of a punctured tube carries first homology injectively.

## Main results

* `CassonGordon.intCoeffEquiv`, `CassonGordon.intCoeffEquiv_map`.
* `CassonGordon.punctured_squareDomain_homology`.
* `CassonGordon.injective_map_preimage_val`.
-/

open Set Metric Topology CategoryTheory AlgebraicTopology

noncomputable section

namespace CassonGordon

/-- Homology with coefficients in the lift of `ℤ` is homology with coefficients in `ℤ`. -/
def intCoeffEquiv (k : ℕ) (X : Type) [TopologicalSpace X] :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of X) ≃ₗ[ℤ]
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X) :=
  singularHomologyLinearEquivOfCoefficients (A := ModuleCat.of ℤ (ULift.{0} ℤ))
    (B := ModuleCat.of ℤ ℤ) ULift.moduleEquiv k X

/-- The change of coefficients is natural. -/
theorem intCoeffEquiv_map {k : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (c) :
    intCoeffEquiv k Y ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)).hom c) =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom f)).hom (intCoeffEquiv k X c) :=
  congrArg (fun h => h.hom c)
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).mapIso
      (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso).hom.naturality (TopCat.ofHom f))

/-- Over a contractible space the punctured domain of the squaring model is path-connected, has
infinite cyclic first homology and none above. -/
theorem punctured_squareDomain_homology (B : Type) [TopologicalSpace B] [ContractibleSpace B]
    {r : ℝ} (hr : 0 < r) :
    PathConnectedSpace (B × ↥(planeSq ⁻¹' (ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0}))) ∧
    Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (B × ↥(planeSq ⁻¹' (ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0})))) ≃+ ℤ) ∧
    ∀ k : ℕ, 2 ≤ k → Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of (B × ↥(planeSq ⁻¹' (ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0}))))) := by
  obtain ⟨hpc, ⟨e₁⟩, h₂⟩ := FoxMilnor.punctured_product_homology B (Real.sqrt_pos.2 hr)
  have h : ∀ w : ℂ, w ∈ planeSq ⁻¹' (ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0}) ↔
      complexPlane w ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (√r) \ {0} := by
    intro w
    simp [norm_planeSq, planeSq_eq_zero_iff, Real.lt_sqrt (norm_nonneg w)]
  let φ := (Homeomorph.refl B).prodCongr (complexPlane.toHomeomorph.subtype h).symm
  refine ⟨φ.surjective.pathConnectedSpace φ.continuous,
    ⟨(singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ ℤ) 1 φ).symm.toAddEquiv.trans e₁⟩,
    fun k hk => ?_⟩
  have := h₂ k hk
  exact (singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ ℤ) k φ).symm.toEquiv.subsingleton

/-- A non-zero additive map between infinite cyclic groups is injective. -/
theorem injective_of_addEquiv_int {A B : Type*} [AddCommGroup A] [AddCommGroup B] (eA : A ≃+ ℤ)
    (eB : B ≃+ ℤ) (l : A →+ B) {a₀ : A} (h : l a₀ ≠ 0) : Function.Injective l := by
  have key : ∀ a, eB (l a) = eA a * eB (l (eA.symm 1)) := fun a => by
    conv_lhs => rw [show a = eA a • eA.symm 1 from eA.injective (by simp)]
    rw [map_zsmul, map_zsmul, smul_eq_mul]
  refine (injective_iff_map_eq_zero l).2 fun a ha => eA.map_eq_zero_iff.1 ?_
  have h1 : eA a * eB (l (eA.symm 1)) = 0 := by rw [← key, ha, map_zero]
  refine (mul_eq_zero.1 h1).resolve_right fun h0 => h (eB.map_eq_zero_iff.1 ?_)
  rw [key, h0, mul_zero]

variable {X E W : Type} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace W]
  [PathConnectedSpace X] [PathConnectedSpace E] [PathConnectedSpace W] {p : E → X}

/-- **The preimage of a tube injects.**  In a connected double covering, if the first homologies
of the base and of the preimage of the image of `W` are infinite cyclic and `W` maps onto the
first, then the inclusion of the preimage is injective on first homology. -/
theorem injective_map_preimage_val (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (h2 : ∀ x, Nat.card (p ⁻¹' {x}) = 2) (g : C(W, X))
    (hg : Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom g)).hom)
    (eX : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X) ≃+ ℤ)
    (eW : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥(p ⁻¹' range g)) ≃+ ℤ) :
    Function.Injective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(p ⁻¹' range g), E)))).hom := by
  obtain ⟨c, hc⟩ := hg (eX.symm 1)
  obtain ⟨c', hc'⟩ := exists_map_eq_add_self hp hs h2 g c
  have h0 : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom ((⟨p, hp.continuous⟩ : C(E, X)).comp
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(p ⁻¹' range g), E))))).hom c' ≠ 0 := by
    intro h
    have h1 := congrArg eX (hc'.symm.trans h)
    rw [map_add, hc, map_add, eX.apply_symm_apply, map_zero] at h1
    omega
  have hinj := injective_of_addEquiv_int eW eX
    ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom ((⟨p, hp.continuous⟩ : C(E, X)).comp
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(p ⁻¹' range g), E))))).hom.toAddMonoidHom)
    h0
  intro a b hab
  refine hinj ?_
  simp only [LinearMap.toAddMonoidHom_coe, TopCat.ofHom_comp, Functor.map_comp,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [hab]

end CassonGordon
