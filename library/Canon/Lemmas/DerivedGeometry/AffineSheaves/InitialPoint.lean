import Canon.DerivedGeometry.ExteriorProduct
import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.InfinityCat.CoCartesianBaseEquivalence
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.StronglyInitialEquivalence
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.InfinityCat.Filtered.LeftKan

/-!
# Sheaves on the point and on affine prestacks

The ground ring is strongly initial among the dg points of the point, and, when dg algebras model
animated algebras, the identity is strongly initial among those of an affine prestack.  So sheaves
on the point are complexes and sheaves on the spectrum of the animated algebra of `R` are modules
over `R`, as evaluation at a strongly initial dg point is an equivalence of all families.

The module family is assumed to be a coCartesian fibration.

## Main results

* `DerivedGeometry.Prestack.isStronglyInitial_dgPoint_of_point`
* `DerivedGeometry.Prestack.isEquivalence_evaluation_of_isStronglyInitial`
* `DerivedGeometry.Prestack.isVectAtGround`
* `DerivedGeometry.Prestack.isModulesAtIdentity`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  MorphismProperty

namespace InfinityCat

/-- A left fibration is a coCartesian fibration. -/
theorem isCoCartesianFibration_of_leftFibrations {X S : SSet.{u}} {q : X ⟶ S}
    (hq : leftFibrations q) : IsCoCartesianFibration q := by
  refine ⟨SSet.leftFibrations.innerFibration hq, fun x f hf => ?_⟩
  have := hq _ (leftHornInclusions.intro (n := 0) 0 (by decide))
  have sq : CommSq (SSet.const x : (Λ[1, 0] : SSet.{u}) ⟶ X) Λ[1, 0].ι q
      (SSet.yonedaEquiv.symm f) := ⟨by
    rw [const_comp, horn_one_zero_ι, const_comp, yonedaEquiv_symm_app_zero, hf]⟩
  refine ⟨SSet.yonedaEquiv sq.lift, ?_, ?_, fun n σ₀ τ h₀ _ => ?_⟩
  · rw [← yonedaEquiv_symm_app_zero, Equiv.symm_apply_apply]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left (op ⦋0⦌))
      InfinityCat.hornZeroVertex).trans
      (const_app_zero x InfinityCat.hornZeroVertex :)
  · rw [← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]
  · have := hq _ (leftHornInclusions.intro (n := n + 1) 0 Fin.last_pos)
    have sq : CommSq σ₀ Λ[n + 2, 0].ι q τ := ⟨h₀⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

end InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- When dg algebras model animated algebras, a dg point over a strongly initial point is strongly
initial. -/
theorem isStronglyInitial_dgPoint_of_point (hT : InfinityCat.IsEquivalence (toAnimated k))
    (Y : Prestack k) {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hy : InfinityCat.IsStronglyInitial y.1.1) : InfinityCat.IsStronglyInitial y := by
  obtain ⟨-, -, G, -, hG⟩ := id hT
  have := animatedAlgebras.quasicategory k
  exact ((InfinityCat.isCoCartesianFibration_of_leftFibrations
    Y.2).exists_isEquivalence_lift_of_isPullback
      (isPullback_dgPoints Y) hT hG.symm).1.isStronglyInitial_of_app hy

variable [Algebra ℚ k] (hq : InfinityCat.IsCoCartesianFibration (moduleFamilyProj k))
include hq

/-- Evaluation at a strongly initial dg point is an equivalence of all families. -/
theorem isEquivalence_evaluation_of_isStronglyInitial (Y : Prestack k)
    {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hy : InfinityCat.IsStronglyInitial y) :
    InfinityCat.IsEquivalence (evaluation Y y) := by
  have := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1}) := ⟨fun n i σ h0 hn => by
    obtain ⟨l₁, h₁⟩ := Quasicategory.hornFilling h0 hn (σ ≫ fst _ _)
    obtain ⟨l₂, h₂⟩ := Quasicategory.hornFilling h0 hn (σ ≫ snd _ _)
    exact ⟨lift l₁ l₂, CartesianMonoidalCategory.hom_ext _ _ (by simpa using h₁)
      (by simpa using h₂)⟩⟩
  have := hq.1
  have : InnerFibration (modProj ((dgPoints.algebra Y).app _ y)) :=
    ⟨MorphismProperty.of_isPullback (P := innerFibrations) (isPullback_mod _)
      (mem_innerFibrations _)⟩
  have : Quasicategory (Mod ((dgPoints.algebra Y).app _ y) : SSet.{u + 1}) :=
    SSet.quasicategory_of_innerFibration (modProj _)
  have hf := rlp_evaluation_of_isStronglyInitial hq Y hy
  have := SSet.quasicategory_of_trivialFibrations hf
  exact InfinityCat.isEquivalence_of_trivialFibration _ fun n => hf _ (monomorphisms.infer_property _)

/-- Sheaves on the point are the complexes, by their values at the ground ring. -/
theorem isVectAtGround : InfinityCat.IsEquivalence (evaluation (point k) (groundPoint k)) :=
  isEquivalence_evaluation_of_isStronglyInitial hq (point k)
    ((isStronglyInitial_dgPoint_iff (point k) trivialFibrations_point (groundPoint k)).1
      (isStronglyInitial_groundSemifree k))

/-- When dg algebras model animated algebras, sheaves on the spectrum of the animated algebra of
`R` are the modules over `R`, by their values at the identity. -/
theorem isModulesAtIdentity (hT : InfinityCat.IsEquivalence (toAnimated k))
    (R : (DGAlgebra k) _⦋0⦌) : InfinityCat.IsEquivalence
      (evaluation (Spec ((toAnimated k).app _ R)) (Spec.dgIdentityPoint R)) :=
  have := animatedAlgebras.quasicategory k
  isEquivalence_evaluation_of_isStronglyInitial hq _
    (isStronglyInitial_dgPoint_of_point hT _
      (InfinityCat.HomInitial.isStronglyInitial_identity ((toAnimated k).app _ R)))

end DerivedGeometry.Prestack
