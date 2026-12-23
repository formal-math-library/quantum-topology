/-
Periods on the complement of the core of a tube whose core has finite order.
-/
import Canon.Bridge.Proofs.Manifold.FirstHomology
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SurgeryLinkingForm
import Canon.Other.Proofs.Manifold.Surgery.Presentation.Proofs.LickorishWallace
import Mathlib.Algebra.Module.CharacterModule

/-!
# Periods on the complement of a knot of finite order

When the core of an oriented tube in a closed connected oriented 3-manifold has finite order in
first homology, its meridian has infinite order in the homology of the complement, and some
rational period homomorphism of the complement is one on the meridian.  Modulo one it extends
over the whole manifold.

## Main results

* `Canon.IsOrientedTube.meridian_zsmul_eq_zero_iff`: the meridian has infinite order.
* `Canon.IsOrientedTube.exists_periods`: the periods and their extension.
-/

noncomputable section

open Set Topology CategoryTheory AlgebraicTopology Function
open scoped Manifold ContDiff

namespace Canon

open AbelianizedFundamentalGroup

/-- The class in singular homology of a closed curve. -/
def curveLoopClass {X : Type} [TopologicalSpace X] (c : C(Circle, X)) :
    AlgebraicTopology.singularHomology ℤ 1 X :=
  Hurewicz.loopClass (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) (c 1)
    (Additive.ofMul (curveClass c))

section Curve

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map carries the class of a closed curve to that of its image. -/
theorem map_curveLoopClass (f : C(X, Y)) (c : C(Circle, X)) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)).hom (curveLoopClass c) =
      curveLoopClass (f.comp c) :=
  Hurewicz.loopClass_map _ f (c 1) _

variable [PathConnectedSpace X]

/-- The isomorphism with singular homology sends a loop to its class. -/
theorem abelianizedHomologyEquiv_abelianizedClass {x : X} (g : FundamentalGroup X x) :
    abelianizedHomologyEquiv x (abelianizedClass g) =
      Hurewicz.loopClass (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) x (Additive.ofMul g) :=
  Hurewicz.hurewiczAddEquiv_apply _ x g

/-- The isomorphism with singular homology ignores a change of base point. -/
theorem abelianizedHomologyEquiv_conj {x y : X} (a : Path x y)
    (c : AbelianizedFundamentalGroup X x) :
    abelianizedHomologyEquiv y (conj a c) = abelianizedHomologyEquiv x c := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective _ (Additive.toMul c)
  obtain rfl : abelianizedClass g = c := congrArg Additive.ofMul hg
  rw [conj_homologyClass, abelianizedHomologyEquiv_abelianizedClass,
    abelianizedHomologyEquiv_abelianizedClass]
  exact Hurewicz.loopClass_fundamentalGroupMulEquivOfPath _ a (Additive.ofMul g)

/-- The class of a closed curve, moved to any base point, is its class in singular homology. -/
theorem abelianizedHomologyEquiv_conj_curveClass {y : X} (c : C(Circle, X)) (a : Path (c 1) y) :
    abelianizedHomologyEquiv y (conj a (abelianizedClass (curveClass c))) = curveLoopClass c :=
  (abelianizedHomologyEquiv_conj a _).trans (abelianizedHomologyEquiv_abelianizedClass _)

end Curve

namespace IsOrientedTube

variable {M : ClosedOrientedManifold 3} [ConnectedSpace M.carrier] {K : Set M.carrier}
  {τ : Circle × ℂ → M.carrier} (hτ : IsOrientedTube M.orientation K τ)

include hτ in
/-- The complement of the core is path-connected. -/
theorem pathConnectedSpace_compl : PathConnectedSpace ↥Kᶜ := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M.carrier
  let τ' : SolidTorus → M.carrier := fun v => τ (v.1, v.2)
  have ht : IsTube τ' := ⟨τ, hτ.isOpenEmbedding, fun _ => rfl⟩
  obtain rfl : K = tubeCore τ' := hτ.range_core.symm
  exact isPathConnected_iff_pathConnectedSpace.1 ht.isPathConnected_compl_tubeCore

/-- When the core has finite order, no non-zero multiple of the meridian dies in the homology of
the complement. -/
theorem meridian_zsmul_eq_zero_iff (hb : IsOfFinAddOrder (curveLoopClass hτ.core)) (s : ℤ) :
    s • curveLoopClass hτ.meridian = 0 ↔ s = 0 := by
  refine ⟨fun hs => ?_, fun h => by rw [h, zero_smul]⟩
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M.carrier
  have : PathConnectedSpace M.carrier := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have := hτ.pathConnectedSpace_compl
  obtain ⟨L, N, hN, hMN⟩ := lickorish_wallace_proved M
  obtain ⟨φ, hφ, hker, hval⟩ :=
    ClosedOrientedManifold.IsPresentedBy.exists_linkingValue (L := L) (M := M) ⟨N, hN, hMN.symm⟩
      (τ (1, 0))
  let b : AbelianizedFundamentalGroup M.carrier (τ (1, 0)) :=
    abelianizedClass (curveClass hτ.core)
  have hbt : b ∈ Submodule.torsion ℤ (AbelianizedFundamentalGroup M.carrier (τ (1, 0))) := by
    obtain ⟨n, hn, hn0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hb
    refine ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (by omega)⟩, ?_⟩
    change (n : ℤ) • b = 0
    apply (abelianizedHomologyEquiv (τ (1, 0))).injective
    rw [map_zsmul, map_zero, natCast_zsmul,
      show (abelianizedHomologyEquiv (τ (1, 0))) b = curveLoopClass hτ.core from
        abelianizedHomologyEquiv_abelianizedClass _]
    exact hn0
  obtain ⟨y, w, l, hy, hl, hw⟩ := exists_torsion_witness hφ hker ⟨b, hbt⟩
  have hμ0 : s • abelianizedClass (curveClass hτ.meridian) = 0 := by
    apply (abelianizedHomologyEquiv (hτ.meridian 1)).injective
    rw [map_zsmul, map_zero, abelianizedHomologyEquiv_abelianizedClass]
    exact hs
  let γ : C(Circle, ↥Kᶜ) := ContinuousMap.const _ (hτ.meridian 1)
  have hγ : ∀ {X : Type} [TopologicalSpace X] (v : X),
      abelianizedClass (curveClass (ContinuousMap.const Circle v)) = 0 := fun v => by
    have h : curveClass (ContinuousMap.const Circle v) = 1 := by
      refine congrArg Path.Homotopic.Quotient.mk (Path.ext ?_)
      rfl
    rw [h]
    exact congrArg Additive.ofMul (map_one _)
  by_contra hs0
  have key := hval hτ hτ.meridian (fun _ => rfl) γ
    (PathConnectedSpace.somePath _ _) (Path.refl _) (Path.refl _) (2 * s) s 0 y w l
    ?_ ?_ ?_ (by omega) hl hw
  · have hsq : ((s : ℚ) / ((2 * s : ℤ) : ℚ)) = 1 / 2 := by
      have : (s : ℚ) ≠ 0 := by exact_mod_cast hs0
      push_cast; field_simp
    rw [hsq, zero_dotProduct, Int.cast_zero, neg_zero, zero_div,
      AddCircle.coe_zero, AddCircle.coe_eq_zero_iff] at key
    obtain ⟨n, hn⟩ := key
    rw [zsmul_eq_mul, mul_one] at hn
    have h2 : ((2 * n : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by push_cast; linarith
    have h3 : 2 * n = 1 := by exact_mod_cast h2
    omega
  · rw [hμ0]
    exact (congrArg ((2 * s) • ·) ((congrArg _ (hγ _)).trans (map_zero _))).trans (smul_zero _)
  · rw [map_zero]
    exact ((congrArg _ (hγ _)).trans (map_zero _)).symm
  · rw [hy]
    exact ((congrFun (congrArg DFunLike.coe (conj_eq (Path.refl _) (Path.refl _))) _).trans
      (conj_refl _)).symm

/-- **Periods of the complement.**  When the core has finite order, a rational period homomorphism
of the complement is one on the meridian and extends modulo one over the manifold. -/
theorem exists_periods (hb : IsOfFinAddOrder (curveLoopClass hτ.core)) :
    ∃ (ξ : AlgebraicTopology.singularHomology ℤ 1 ↥Kᶜ →+ ℚ)
      (χ : AlgebraicTopology.singularHomology ℤ 1 M.carrier →+ AddCircle (1 : ℚ)),
      ξ (curveLoopClass hτ.meridian) = 1 ∧
      ∀ z, χ ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom ((ContinuousMap.id M.carrier).restrict Kᶜ))).hom z) =
        (ξ z : AddCircle (1 : ℚ)) := by
  have hord := hτ.meridian_zsmul_eq_zero_iff hb
  have := hτ.pathConnectedSpace_compl
  -- the rational homomorphism
  let f : ℤ →+ AlgebraicTopology.singularHomology ℤ 1 ↥Kᶜ :=
    zmultiplesHom _ (curveLoopClass hτ.meridian)
  have hf : Injective f := (injective_iff_map_eq_zero f).2 fun s hs => (hord s).1 hs
  obtain ⟨ξ, hξ⟩ := (Module.Baer.of_divisible ℚ).extension_property_addMonoidHom f hf
    (Int.castAddHom ℚ)
  have hξμ : ξ (curveLoopClass hτ.meridian) = 1 := by
    have h := DFunLike.congr_fun hξ 1
    simpa [f] using h
  refine ⟨ξ, ?_⟩
  suffices hχ : ∃ χ : AlgebraicTopology.singularHomology ℤ 1 M.carrier →+ AddCircle (1 : ℚ),
      ∀ z, χ ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom ((ContinuousMap.id M.carrier).restrict Kᶜ))).hom z) =
        (ξ z : AddCircle (1 : ℚ)) by
    obtain ⟨χ, hχ⟩ := hχ
    exact ⟨χ, hξμ, hχ⟩
  -- its reduction kills the meridian, so descends along the filling by the meridian
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M.carrier
  have : PathConnectedSpace M.carrier := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  let τ' : SolidTorus → M.carrier := fun v => τ (v.1, v.2)
  have ht : IsTube τ' := ⟨τ, hτ.isOpenEmbedding, fun _ => rfl⟩
  obtain rfl : K = tubeCore τ' := hτ.range_core.symm
  have := ht.pathConnectedSpace_knotExterior
  let b₀ : ↥(tubeCore τ')ᶜ := ht.torusInCompl (1, 1)
  let a₀ : knotExterior τ' := ht.isTubeFamily.boundaryTorus () (1, 1)
  let q : ℚ →+ AddCircle (1 : ℚ) := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))
  let Q : FundamentalGroup ↥(tubeCore τ')ᶜ b₀ →* Multiplicative (AddCircle (1 : ℚ)) :=
    AddMonoidHom.toMultiplicativeRight
      (q.comp (ξ.comp (Hurewicz.loopClass (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) b₀)))
  let μc : C(Circle, ↥(tubeCore τ')ᶜ) := ht.torusInCompl.comp ⟨fun w => (1, w), by fun_prop⟩
  have hμc : curveLoopClass hτ.meridian = curveLoopClass μc :=
    congrArg curveLoopClass (ContinuousMap.ext fun w => Subtype.ext rfl)
  have hslope : ht.slopeLoopClass 1 0 = curveClass μc :=
    mapOfEq_torusBaseClass ht.torusInCompl μc 1 0
      (fun z => congrArg ht.torusInCompl
        (show torusCurve 1 0 z = ((1 : Circle), z) by simp [torusCurve])) rfl
  have hQ : Q (ht.slopeLoopClass 1 0) = 1 := by
    have h1 : ξ (Hurewicz.loopClass (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) b₀
        (Additive.ofMul (ht.slopeLoopClass 1 0))) = 1 := by
      rw [hslope]
      exact (congrArg ξ hμc.symm).trans hξμ
    exact congrArg Multiplicative.ofAdd ((congrArg q h1).trans
      ((AddCircle.coe_eq_zero_iff (1 : ℚ)).2 ⟨1, one_smul _ _⟩))
  obtain ⟨Φ, hΦ⟩ := ht.exists_perm_surgery_exterior ht.isDehnFillingBy_meridian (p := 1) (q := 0)
    (hpq := isCoprime_one_left) rfl (EuclideanSpace ℝ (Fin 3)) Q hQ
  obtain ⟨χ₁, hχ₁⟩ := exists_hom_of_mulRight _
    (ht.isDehnFillingBy_meridian.surjective_map a₀)
    (Q.comp (FundamentalGroup.map (knotExteriorToCompl τ') a₀)) Φ hΦ
  refine ⟨(AddMonoidHom.toMultiplicativeRight.symm (Abelianization.lift χ₁)).comp
    (abelianizedHomologyEquiv (X := M.carrier) _).symm.toAddMonoidHom, fun z => ?_⟩
  obtain ⟨g, rfl⟩ := Hurewicz.loopClass_surjective (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) b₀ z
  obtain ⟨x, hx⟩ := ht.surjective_map_knotExteriorToCompl a₀ g.toMul
  obtain rfl : Additive.ofMul (FundamentalGroup.map (knotExteriorToCompl τ') a₀ x) = g :=
    congrArg Additive.ofMul hx
  let j : C(knotExterior τ', M.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcomp : FundamentalGroup.map ((ContinuousMap.id M.carrier).restrict (tubeCore τ')ᶜ) b₀
      (FundamentalGroup.map (knotExteriorToCompl τ') a₀ x) = FundamentalGroup.map j a₀ x := by
    induction x using Quotient.inductionOn
    rfl
  have hmap := Hurewicz.loopClass_map (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ)
    ((ContinuousMap.id M.carrier).restrict (tubeCore τ')ᶜ) b₀
    (Additive.ofMul (FundamentalGroup.map (knotExteriorToCompl τ') a₀ x))
  refine Eq.trans (congrArg _ (hmap.trans (congrArg _ (congrArg Additive.ofMul hcomp)))) ?_
  have hsymm : (abelianizedHomologyEquiv (j a₀)).symm (Hurewicz.loopClass
      (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) (j a₀)
        (Additive.ofMul (FundamentalGroup.map j a₀ x))) =
      abelianizedClass (FundamentalGroup.map j a₀ x) := by
    exact (AddEquiv.symm_apply_eq _).2 (abelianizedHomologyEquiv_abelianizedClass _).symm
  exact (congrArg (fun c => Multiplicative.toAdd (Abelianization.lift χ₁ (Additive.toMul c)))
    hsymm).trans (congrArg Multiplicative.toAdd
      ((Abelianization.lift_apply_of χ₁ _).trans (hχ₁ x)))

end IsOrientedTube

end Canon
