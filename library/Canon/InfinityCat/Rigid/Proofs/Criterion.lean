import Canon.InfinityFoundations.AdjointFunctor.Proofs
import Canon.InfinityCat.TensoredMappingObject
import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.Proofs.ExteriorCompact
import Canon.Lemmas.InfinityCat.Proofs.MultiplicationContinuous
import Canon.Lemmas.InfinityCat.Rigid.ProjectionFormula

/-!
# Compactly generated categories with dualisable compact objects are rigid

Let `A` be compactly generated with compact unit and dualisable compact objects.  Given a tensor
square of `A` with its multiplication and points `U ⟶ A` of compact objects, as for spectra, the
right adjoint of multiplication preserves small colimits and is linear: `A` is rigid.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry*, Chapter 1, Lemma 9.1.5.

## Main results

* `InfinityCat.SymmetricMonoidalInfinityCategory.isRigid_of_tensorSquare`: the criterion.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Cardinal

namespace InfinityCat

attribute [local instance] InfinityCat.Adjunction.quasicategory_obj

/-- With points of compact objects, exterior products of compact objects are compact. -/
theorem isCardinalCompact_exterior_of_points {U X T : SSet.QCat.{u}} {S : U.obj _⦋0⦌}
    {a : TwoCells.timesQCat U X ⟶ X}
    (ha : IsStableTensorProduct.{w} (C := U.obj) (D := X.obj) a.hom)
    (hS : AreNaturallyEquivalent (lift (SSet.const S) (𝟙 X.obj) ≫ a.hom) (𝟙 X.obj))
    (hpoint : ∀ c : X.obj _⦋0⦌, SSet.IsCardinalCompact.{w} ℵ₀ c →
      ∃ (F : U ⟶ X) (G : X ⟶ U),
        Nonempty (InfinityCat.Adjunction F G) ∧ SSet.PreservesSmallColimits.{w} F.hom ∧
        SSet.PreservesSmallColimits.{w} G.hom ∧
        ∃ e : Edge (F.hom.app _ S) c, IsInvertibleEdge e)
    {P : X.obj ⊗ X.obj ⟶ T.obj} (hP : IsStableTensorProduct.{w} P) (x y : X.obj _⦋0⦌)
    (hx : SSet.IsCardinalCompact.{w} ℵ₀ x) (hy : SSet.IsCardinalCompact.{w} ℵ₀ y) :
    SSet.IsCardinalCompact.{w} ℵ₀ (P.app _ (x, y)) := by
  obtain ⟨F, G, ⟨adjF⟩, hF, hG, e, he⟩ := hpoint x hx
  exact IsStableTensorProduct.isCardinalCompact_app_of_point
    (P := (ObjectProperty.homMk P : TwoCells.timesQCat X X ⟶ T)) ha hP hS adjF hF hG e he hy

namespace SymmetricMonoidalInfinityCategory

variable {A B : SymmetricMonoidalInfinityCategory.{u}}

/-- A compactly generated `A` with compact unit and dualisable compact objects is rigid, given
its tensor square with multiplication and points of its compact objects. -/
theorem isRigid_of_tensorSquare (hA : A.IsPresentablyStableSymmetricMonoidal.{w})
    (hgen : IsCompactlyGenerated.{w} (underlying A.proj : SSet.{u}))
    (hu : ∀ x, A.IsUnitObject x → SSet.IsCardinalCompact.{w} ℵ₀ x)
    (hdual : ∀ x : (underlying A.proj : SSet.{u}) _⦋0⦌,
      SSet.IsCardinalCompact.{w} ℵ₀ x → IsDualisable A.proj x)
    {i : Fin 2 → (A.total ⟶ B.total)} {m : B.total ⟶ A.total}
    (hm : A.IsMultiplication.{w} i m) {U : SSet.QCat.{u}} {S : U.obj _⦋0⦌}
    {a : TwoCells.timesQCat U (underlyingQCat A) ⟶ underlyingQCat A}
    (ha : IsStableTensorProduct.{w} (C := U.obj) (D := (underlyingQCat A).obj) a.hom)
    (hS : AreNaturallyEquivalent (lift (SSet.const S) (𝟙 (underlyingQCat A).obj) ≫ a.hom)
      (𝟙 (underlyingQCat A).obj))
    (hpoint : ∀ c : (underlyingQCat A).obj _⦋0⦌, SSet.IsCardinalCompact.{w} ℵ₀ c →
      ∃ (F : U ⟶ underlyingQCat A) (G : underlyingQCat A ⟶ U),
        Nonempty (Adjunction F G) ∧ SSet.PreservesSmallColimits.{w} F.hom ∧
        SSet.PreservesSmallColimits.{w} G.hom ∧
        ∃ e : Edge (F.hom.app _ S) c, IsInvertibleEdge e) :
    A.IsRigid.{w} := by
  obtain ⟨hB, hmf, hmc, -⟩ := id hm
  obtain ⟨⟨_, hBp⟩, -⟩ := hB.1.1
  obtain ⟨⟨_, hAp⟩, -⟩ := hA.1
  obtain ⟨hBP, hi, T, -, -⟩ := id hB
  obtain ⟨R₀, hR₀⟩ := (InfinityFoundations.adjointFunctorTheorem_proved.1 _ _ hBp hAp
    (underlyingMap m hmf.1)).1.2 hmc
  let R : underlyingQCat A ⟶ underlyingQCat B := ObjectProperty.homMk R₀
  obtain ⟨adj⟩ := IsLeftAdjoint.nonempty_adjunction (F := underlyingFunctor hmf) (G := R) hR₀
  have hR := preservesSmallColimits_multiplication_rightAdjoint hA hgen hu hdual hB
    (fun _ _ _ hP x y => isCardinalCompact_exterior_of_points (T := underlyingQCat B) ha hS hpoint
      hP x y) hmf adj
  exact ⟨hA, hu, B, i, fun k => (hi k).1, m, hmf, R, adj, hm, hR, fun k a b =>
    exists_invertible_projectionMap_multiplication hA.1 hgen hdual hB (fun k => (hi k).1) hmf adj
      hR k a b⟩

end SymmetricMonoidalInfinityCategory

end InfinityCat
