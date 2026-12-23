import Canon.Lemmas.Algebra.Homology.DerivedCategory.TensorShift
import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.DerivedRightAdjoint
import Canon.Lemmas.CategoryTheory.Monoidal.InternalHomRestriction
import Canon.Lemmas.CategoryTheory.Monoidal.UniversalArrowTensor
import Canon.Lemmas.CategoryTheory.UniversalArrowCommShift
import Canon.Lemmas.EtaleDuality.Dual
import Canon.Lemmas.EtaleDuality.Duality
import Canon.Lemmas.EtaleDuality.PullSquare
import Canon.Lemmas.EtaleDuality.ShriekGenerators
import Canon.Lemmas.EtaleDuality.Tensor.BaseChange
import Canon.Lemmas.EtaleDuality.Tensor.Derived
import Canon.Lemmas.Homology.DerivedTensorComp

/-!
# Duals of direct images along projective lines

Let `f : P ⟶ S` be a projective line over a noetherian scheme over an algebraically closed field.
We show that the derived direct image of the dual of a constructible complex on `P` is the dual of
the direct image of the complex, shifted by `-2`.

## Main results

* `EtaleDuality.exists_push_iso_dual`
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open DerivedCategory Opposite MonoidalClosed ComparisonTheorems.GeometricCanonicalBasis

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace EtaleDuality

attribute [local instance] hasDerivedCategory Sheaf.monoidalCategory Sheaf.symmetricCategory
  derivedMonoidal

variable {κ : Type u} [Field κ]

/-- Let `η` be a universal arrow from a complex `K` to the inverse image of a complex `P`. If base
change holds for étale morphisms, then the direct image of the dual of `K` is the dual of `P`. -/
theorem nonempty_push_iso_dual_of_isUniversalArrowTo {T Y : Scheme.{u}} {f : T ⟶ Y}
    (h : ∀ {V T' : Scheme.{u}} {j' : T' ⟶ T} {f' : T' ⟶ V} {j : V ⟶ Y} [Etale j] [IsAffine V]
      (sq : IsPullback j' f' f j) (Z : EtaleComplex κ V),
        IsIso ((EtaleComplex.baseChange sq.w.symm).app Z))
    {K L : EtaleComplex κ T} {P : EtaleComplex κ Y} {η : K ⟶ (EtaleComplex.pull κ f).obj P}
    (hη : (EtaleComplex.pull κ f).IsUniversalArrowTo η)
    (a : L.obj ≅ (dual κ T).obj (op K.obj)) :
    Nonempty (((EtaleComplex.push κ f).obj L).obj ≅ (dual κ Y).obj (op P.obj)) := by
  obtain ⟨c, hc⟩ := (EtaleSheaf.pullPushAdj κ f).exists_bijective_map_comp L
  let i : L.obj ≅ (ihom K.obj).obj ((EtaleSheaf.pull κ f).mapDerivedCategory.obj (𝟙_ _)) :=
    a ≪≫ (ihom K.obj).mapIso (Functor.Monoidal.εIso _)
  obtain ⟨ψ, hψ⟩ := exists_ihom_hom (F := (EtaleSheaf.pull κ f).mapDerivedCategory) (P := P.obj)
    η.hom (c ≫ i.hom) fun N ↦ by
      simp_rw [← Category.assoc]
      exact i.homToEquiv.bijective.comp (hc N)
  have : IsIso ψ := isIso_of_bijective_shriek ψ fun {V} j _ _ n ↦ (hψ _).2 (by
    have sq := IsPullback.of_hasPullback f j
    have (Z : EtaleComplex κ V) := h sq Z
    have : (EtaleSheaf.pullSquareIso κ sq.w).symm.hom.IsMonoidal :=
      inferInstanceAs (EtaleSheaf.pullSquareIso κ sq.w).inv.IsMonoidal
    have := DerivedTensor.isMonoidal_squareIso (EtaleSheaf.pullSquareIso κ sq.w).symm
    obtain ⟨b⟩ := DerivedTensor.nonempty_single_tensor_single (C := EtaleSheaf κ V) n
    let M : DerivedCategory (EtaleSheaf κ V) := (singleFunctor _ n).obj (𝟙_ _)
    have hu := (EtaleSheaf.shriekPullAdj κ j).mapDerived.isUniversalArrowTo_unit M
    exact bijective_whiskerRight_of_square
      (DerivedTensor.squareIso (EtaleSheaf.pullSquareIso κ sq.w).symm)
      (isUniversalArrowTo_derivedPull j P.obj M (𝟙_ _))
      ((EtaleSheaf.shriekPullAdj κ (pullback.fst f j)).mapDerived.isUniversalArrowTo_whiskerLeft
        (isUniversalArrowTo_derivedPull (pullback.fst f j) K.obj _)
        (isUniversalArrowTo_map_squareIso sq hu) _)
      (bijective_whiskerRight_of_invertible (β_ _ _ ≪≫ b) b (b ≪≫ Functor.Monoidal.εIso _)
        (bijective_map_comp_squareIso sq.w hη
          ((Plus.singleFunctor _ (-n)).obj (𝟙_ (EtaleSheaf κ V))))))
  exact ⟨(asIso ψ).symm⟩

variable {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
  [Finite κ] [Algebra (ZMod ℓ) κ]

include hℓ

/-- **Duality for projective lines**: the direct image of the dual of a constructible complex is the
dual of the direct image, up to a shift. -/
theorem exists_push_iso_dual {P S : Scheme.{u}} [IsNoetherian S] (s : S ⟶ Spec (.of k))
    {f : P ⟶ S} (L : ProjectiveLine f) {K : EtaleComplex κ P} (hK : K.IsConstructible) :
    ∃ K' : EtaleComplex κ P, Nonempty (Plus.ι.obj K' ≅ (dual κ P).obj (op (Plus.ι.obj K))) ∧
      Nonempty (Plus.ι.obj ((EtaleComplex.push κ f).obj K') ≅
        ((dual κ S).obj (op (Plus.ι.obj ((EtaleComplex.push κ f).obj K))))⟦(-2 : ℤ)⟧) := by
  obtain ⟨b, hb⟩ := hK.1
  have hb' : K.obj.IsLE b := (isLE_iff _ _).2 ((plus_isLE_iff _ _).1 hb)
  have h₀ : (𝟙_ (DerivedCategory (EtaleSheaf κ P))).IsGE 0 :=
    TStructure.t.isGE_of_iso (DerivedTensor.unitIso (EtaleSheaf κ P)).symm 0
  let K' : EtaleComplex κ P := ⟨(dual κ P).obj (op K.obj), 0 - b,
    DerivedTensor.isGE_ihom.{u} K.obj (𝟙_ _) b 0⟩
  refine ⟨K', ⟨Iso.refl _⟩, ?_⟩
  obtain ⟨η, hη⟩ := EtaleComplex.exists_projectiveLine_duality hℓ s L K
  have := L.isNoetherian
  have := L.smoothOfRelativeDimension
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  obtain ⟨e⟩ := nonempty_push_iso_dual_of_isUniversalArrowTo (L := K')
    (fun {V T' j' f' j} _ _ sq Z ↦ by
      have := LocallyOfFiniteType.isLocallyNoetherian j
      have : IsNoetherian V := {}
      exact EtaleComplex.isIso_baseChange_smooth hℓ s sq.flip Z)
    ((EtaleComplex.pull κ f).isUniversalArrowTo_commShiftIso_inv hη) (Iso.refl _)
  exact ⟨e ≪≫ (dual κ S).mapIso ((Plus.ι.commShiftIso (2 : ℤ)).app _).symm.op ≪≫
    ((dual κ S).nonempty_obj_shift_iso _ 2 (-2) (by lia)).some⟩

end EtaleDuality
