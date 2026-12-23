import Canon.Lemmas.CategoryTheory.Monoidal.InternalHomMaps
import Canon.Lemmas.EtaleDuality.Affine.FiniteComplement
import Canon.Lemmas.EtaleDuality.DualPull
import Canon.Lemmas.EtaleDuality.ProjectionLine

/-!
# The cohomology sheaves of the dual of an étale sheaf

Let `κ` be a field. The cohomology sheaves of the dual of an étale sheaf of `κ`-modules are
compatible with inverse images along étale morphisms, and for finite fields also with those along
affine spaces.

## Main definitions and results

* `EtaleDuality.dualSheaf n F`: the cohomology sheaf in degree `n` of the dual.
* `EtaleDuality.nonempty_pull_dualSheaf_iso_of_etale`: étale morphisms.
* `EtaleDuality.nonempty_pull_dualSheaf_iso_affineSpace`: affine spaces.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Functor.LaxMonoidal Opposite
open DerivedCategory MonoidalClosed ComparisonTheorems.GeometricCanonicalBasis

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace EtaleDuality

attribute [local instance] hasDerivedCategory Sheaf.monoidalCategory Sheaf.symmetricCategory
  derivedMonoidal

section

variable {κ : Type u} [Field κ]

/-- The cohomology sheaf `Ext^n(F, κ)` in degree `n` of the dual of an étale sheaf `F`. -/
abbrev dualSheaf {X : Scheme.{u}} (n : ℤ) (F : EtaleSheaf κ X) : EtaleSheaf κ X :=
  (homologyFunctor _ n).obj ((dual κ X).obj (op ((singleFunctor _ 0).obj F)))

/-- Isomorphic sheaves have isomorphic duals. -/
def dualSheafIso {X : Scheme.{u}} {F G : EtaleSheaf κ X} (e : F ≅ G) (n : ℤ) :
    dualSheaf n G ≅ dualSheaf n F :=
  (homologyFunctor _ n).mapIso ((dual κ X).mapIso ((singleFunctor _ 0).mapIso e).op)

/-- Let functors `P` and `P'` commute with functors `S` and `H`, and let `P'` take the value of a
functor `D` on `S F` to one of a functor `D'`. Then `P` takes `H D S F` to `H' D' S' P F`. -/
def comparisonIso {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
    {P : A ⥤ B} {P' : A' ⥤ B'} {S : A ⥤ A'} {S' : B ⥤ B'} {H : A' ⥤ A} {H' : B' ⥤ B}
    {D : A'ᵒᵖ ⥤ A'} {D' : B'ᵒᵖ ⥤ B'} (h : P' ⋙ H' ≅ H ⋙ P) (s : S ⋙ P' ≅ P ⋙ S') {F : A}
    (i : P'.obj (D.obj (op (S.obj F))) ≅ D'.obj (op (P'.obj (S.obj F)))) :
    P.obj (H.obj (D.obj (op (S.obj F)))) ≅ H'.obj (D'.obj (op (S'.obj (P.obj F)))) :=
  (h.app _).symm ≪≫ H'.mapIso (i ≪≫ D'.mapIso (s.symm.app F).op)

/-- The inverse images of the cohomology sheaves of a dual are those of the dual of the inverse
image, if the inverse image of the dual is the dual of the inverse image. -/
theorem nonempty_pull_dualSheaf_iso {X Y : Scheme.{u}} {f : Y ⟶ X} {F : EtaleSheaf κ X}
    (h : IsIso ((internalHomComparison (EtaleSheaf.pull κ f).mapDerivedCategory (𝟙_ _)).app
      (op ((singleFunctor _ 0).obj F)))) (n : ℤ) :
    Nonempty ((EtaleSheaf.pull κ f).obj (dualSheaf n F) ≅
      dualSheaf n ((EtaleSheaf.pull κ f).obj F)) :=
  (nonempty_obj_dual_iso h).map fun i ↦
    comparisonIso (mapDerivedCategoryHomologyIso (EtaleSheaf.pull κ f) n)
      ((EtaleSheaf.pull κ f).mapDerivedCategorySingleFunctor 0) i

/-- Inverse images along étale morphisms take duals to duals. -/
theorem nonempty_pull_dualSheaf_iso_of_etale {X Y : Scheme.{u}} (f : Y ⟶ X) [Etale f]
    (F : EtaleSheaf κ X) (n : ℤ) :
    Nonempty ((EtaleSheaf.pull κ f).obj (dualSheaf n F) ≅
      dualSheaf n ((EtaleSheaf.pull κ f).obj F)) :=
  nonempty_pull_dualSheaf_iso (isIso_internalHomComparison (EtaleSheaf.shriekPullAdj κ f).mapDerived
      (isUniversalArrowTo_derivedPull f _) (𝟙_ _)) n

/-- Inverse images along composites take duals to duals, if those along both morphisms do. -/
theorem nonempty_pull_dualSheaf_iso_comp {X Y Z : Scheme.{u}} {g : Z ⟶ Y} {f : Y ⟶ X}
    {h : Z ⟶ X} (w : g ≫ f = h) {F : EtaleSheaf κ X} {n : ℤ}
    (h₁ : Nonempty ((EtaleSheaf.pull κ f).obj (dualSheaf n F) ≅
      dualSheaf n ((EtaleSheaf.pull κ f).obj F)))
    (h₂ : Nonempty ((EtaleSheaf.pull κ g).obj
      (dualSheaf n ((EtaleSheaf.pull κ f).obj F)) ≅
        dualSheaf n ((EtaleSheaf.pull κ g).obj ((EtaleSheaf.pull κ f).obj F)))) :
    Nonempty ((EtaleSheaf.pull κ h).obj (dualSheaf n F) ≅
      dualSheaf n ((EtaleSheaf.pull κ h).obj F)) := by
  obtain ⟨e₁⟩ := h₁
  obtain ⟨e₂⟩ := h₂
  let c := EtaleSheaf.pullComp (κ := κ) w
  exact ⟨c.app _ ≪≫ (EtaleSheaf.pull κ g).mapIso e₁ ≪≫ e₂ ≪≫ dualSheafIso (c.app F) n⟩

end

variable {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
  {κ : Type u} [Field κ] [Finite κ] [Algebra (ZMod ℓ) κ]

include hℓ

/-- Inverse images along projective lines take duals of bounded complexes to duals. -/
theorem isIso_internalHomComparison_projectiveLine {P S : Scheme.{u}} [IsNoetherian S]
    (s : S ⟶ Spec (.of k)) {f : P ⟶ S} (L : ProjectiveLine f) {K : EtaleComplex κ S} {b : ℤ}
    (hb : K.IsLE b) :
    IsIso ((internalHomComparison (EtaleSheaf.pull κ f).mapDerivedCategory (𝟙_ _)).app
      (op K.obj)) := by
  have hb' : K.obj.IsLE b := (isLE_iff _ _).2 ((plus_isLE_iff _ _).1 hb)
  have := L.isNoetherian
  have := L.smoothOfRelativeDimension
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have h₀ : (𝟙_ (DerivedCategory (EtaleSheaf κ S))).IsGE 0 :=
    TStructure.t.isGE_of_iso (DerivedTensor.unitIso (EtaleSheaf κ S)).symm 0
  let W : EtaleComplex κ S := ⟨𝟙_ _, 0, h₀⟩
  let R : EtaleComplex κ S :=
    ⟨(ihom K.obj).obj (𝟙_ _), 0 - b, DerivedTensor.isGE_ihom.{u} K.obj _ b 0⟩
  refine isIso_of_bijective_shriek _ fun {V} j _ _ n ↦ ?_
  let N : EtaleComplex κ P := (EtaleComplex.shriek κ j).obj ((Plus.singleFunctor _ n).obj (𝟙_ _))
  obtain ⟨η, hη⟩ := EtaleComplex.exists_projectiveLine_duality hℓ s L N
  replace hη := (EtaleComplex.pull κ f).isUniversalArrowTo_commShiftIso_inv hη
  have hN : N.obj.IsLE n :=
    have : ((singleFunctor _ n).obj ((EtaleSheaf.shriek κ j).obj (𝟙_ _))).IsLE n := inferInstance
    TStructure.t.isLE_of_iso (X := (singleFunctor _ n).obj ((EtaleSheaf.shriek κ j).obj (𝟙_ _)))
      (Plus.ι.mapIso ((EtaleComplex.shriekSingleIso κ j n).symm.app (𝟙_ (EtaleSheaf κ V)))) n
  have h (X Y : EtaleComplex κ S) : Function.Bijective fun φ : X ⟶ Y ↦ Plus.ι.map φ :=
    ⟨Plus.ι.map_injective, Plus.ι.map_surjective⟩
  have h' (X Y : EtaleComplex κ P) : Function.Bijective fun φ : X ⟶ Y ↦ Plus.ι.map φ :=
    ⟨Plus.ι.map_injective, Plus.ι.map_surjective⟩
  refine bijective_comp_internalHomComparison (F := (EtaleSheaf.pull κ f).mapDerivedCategory)
    (Plus.ι.map (η ≫ ((EtaleComplex.pull κ f).commShiftIso (2 : ℤ)).inv.app _)) ?_
      (bijective_whiskerLeft_of_whiskerRight _ (bijective_whiskerRight_pull
        (fun {V T' j' f' j} _ _ sq Z ↦ by
          have := LocallyOfFiniteType.isLocallyNoetherian j
          have : IsNoetherian V := {}
          exact EtaleComplex.isIso_baseChange_smooth hℓ s sq.flip Z) hη n K.obj W))
  exact (Function.Bijective.of_comp_iff _ (h _ R)).1 ((h' _ _).comp (hη R))

/-- Inverse images on affine lines take duals to duals. -/
theorem nonempty_pull_dualSheaf_iso_line {A : Type u} [CommRing A] [IsNoetherianRing A]
    (s : Spec (.of A) ⟶ Spec (.of k)) (F : EtaleSheaf κ (Spec (.of A))) (n : ℤ) :
    Nonempty ((EtaleSheaf.pull κ (Spec.map (CommRingCat.ofHom Polynomial.C))).obj
      (dualSheaf n F) ≅
        dualSheaf n ((EtaleSheaf.pull κ (Spec.map (CommRingCat.ofHom Polynomial.C))).obj F)) := by
  obtain ⟨P, f, ⟨L⟩⟩ := exists_projectiveLine (Spec (.of A))
  obtain ⟨e⟩ := nonempty_pull_dualSheaf_iso (isIso_internalHomComparison_projectiveLine hℓ s L
    (K := (Plus.singleFunctor _ 0).obj F) (b := 0) inferInstance) n
  obtain ⟨e'⟩ := nonempty_pull_dualSheaf_iso_of_etale (polynomialChart L)
    ((EtaleSheaf.pull κ f).obj F) n
  let c := EtaleSheaf.pullComp (κ := κ) (polynomialChart_comp L)
  exact ⟨c.app _ ≪≫ (EtaleSheaf.pull κ _).mapIso e ≪≫ e' ≪≫
    dualSheafIso (c.app F) n⟩

/-- Inverse images on affine spaces take duals to duals. -/
theorem nonempty_pull_dualSheaf_iso_affineSpace {A : Type u} [CommRing A] [IsNoetherianRing A]
    (s : Spec (.of A) ⟶ Spec (.of k)) (F : EtaleSheaf κ (Spec (.of A))) (n : ℤ) (d : ℕ) :
    Nonempty ((EtaleSheaf.pull κ (Spec.map (CommRingCat.ofHom
      (MvPolynomial.C : A →+* MvPolynomial (Fin d) A)))).obj (dualSheaf n F) ≅
        dualSheaf n ((EtaleSheaf.pull κ (Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : A →+* MvPolynomial (Fin d) A)))).obj F)) := by
  induction d with
  | zero =>
    have : IsIso (CommRingCat.ofHom (MvPolynomial.C : A →+* MvPolynomial (Fin 0) A)) :=
      inferInstanceAs (IsIso (MvPolynomial.isEmptyRingEquiv A (Fin 0)).symm.toCommRingCatIso.hom)
    exact nonempty_pull_dualSheaf_iso_of_etale _ F n
  | succ d ih =>
    let e : CommRingCat.of (Polynomial (MvPolynomial (Fin d) A)) ≅
        .of (MvPolynomial (Fin (d + 1)) A) :=
      (MvPolynomial.finSuccEquiv A d).symm.toRingEquiv.toCommRingCatIso
    have h : (CommRingCat.ofHom (MvPolynomial.C : A →+* MvPolynomial (Fin d) A) ≫
        CommRingCat.ofHom Polynomial.C) ≫ e.hom = CommRingCat.ofHom MvPolynomial.C :=
      CommRingCat.hom_ext (RingHom.ext fun a ↦ (MvPolynomial.finSuccEquiv A d).symm.commutes a)
    have w : Spec.map e.hom ≫ Spec.map (CommRingCat.ofHom Polynomial.C) ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.C : A →+* MvPolynomial (Fin d) A)) =
          Spec.map (CommRingCat.ofHom
            (MvPolynomial.C : A →+* MvPolynomial (Fin (d + 1)) A)) := by
      rw [← Spec.map_comp, ← Spec.map_comp, h]
    exact nonempty_pull_dualSheaf_iso_comp w (nonempty_pull_dualSheaf_iso_comp rfl ih
      (nonempty_pull_dualSheaf_iso_line hℓ (Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫ s) _ n))
        (nonempty_pull_dualSheaf_iso_of_etale _ _ n)

end EtaleDuality
