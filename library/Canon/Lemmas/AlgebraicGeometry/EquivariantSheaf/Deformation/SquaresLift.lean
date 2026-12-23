/-
Lifts over thickenings of modules given by two commutative squares.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.SquaresLift
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Deformation.Thickening

/-!
# Lifts over thickenings of modules given by two commutative squares

Two squares of functors over direct images along principal closed morphisms, compatible with the
twists and with the parameters, give a lift of totalised functors to the thickenings of modules.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.IsPrincipalThickening.squaresLift`,
  `IsPrincipalThickening.isFlat_squaresLift`
-/

open CategoryTheory Limits

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram.IsPrincipalThickening

variable {P Q : Type} [Preorder P] [Preorder Q] {W A : GradedRingDiagram P}
  {W' A' : GradedRingDiagram Q} {app : ∀ U, W.ring U →ₐ[ℂ] A.ring U} {η : ∀ U, W.ring U} {m : ℤ}
  (hη : IsPrincipalThickening app η m) {app' : ∀ U, W'.ring U →ₐ[ℂ] A'.ring U}
  {η' : ∀ U, W'.ring U} (hη' : IsPrincipalThickening app' η' m) {ι : Type} [LinearOrder ι]
  {I : Finset (Finset ι)} (hI : AlternatingCech.IsUpperFamily I)
  {Z Z' : Type*} [Category* Z] [Preadditive Z] [Category* Z'] [Preadditive Z']
  {F : A.Modules ⥤ Z} [F.Additive] {F' : W.Modules ⥤ Z'} [F'.Additive]
  [PreservesFiniteColimits F'] {S : Z ⥤ Finset ι ⥤ A'.Modules} [S.Additive]
  {S' : Z' ⥤ Finset ι ⥤ W'.Modules} [S'.Additive]
  [∀ s, PreservesFiniteColimits (S' ⋙ (evaluation (Finset ι) W'.Modules).obj s)]
  {σ : Z ⥤ Z'} {T : Z ⥤ Z} {T' : Z' ⥤ Z'} (e : hη.comorphism.directImage ⋙ F' ≅ F ⋙ σ)
  (g : σ ⋙ S' ≅ S ⋙ (Functor.whiskeringRight _ _ _).obj hη'.comorphism.directImage)
  (t : A.twist m ⋙ F ≅ F ⋙ T) (r : T ⋙ S ≅ S ⋙ (Functor.whiskeringRight _ _ _).obj (A'.twist m))
  (t' : W.twist m ⋙ F' ≅ F' ⋙ T')
  (r' : T' ⋙ S' ≅ S' ⋙ (Functor.whiskeringRight _ _ _).obj (W'.twist m)) (δ : T' ⟶ 𝟭 Z')
  (hδ : ∀ M, F'.map (hη.actNatTrans.app M) = t'.hom.app M ≫ δ.app (F'.obj M))
  (hr : ∀ Y s, (S'.map (δ.app Y)).app s =
    (r'.hom.app Y).app s ≫ hη'.actNatTrans.app ((S'.obj Y).obj s))
  (v : σ ⋙ T' ⟶ T ⋙ σ)
  (h₁ : ∀ M : A.Modules,
    CategoryStruct.comp (X := F'.obj ((W.twist m).obj (hη.comorphism.directImage.obj M)))
        (Y := F'.obj (hη.comorphism.directImage.obj ((A.twist m).obj M)))
        (Z := σ.obj (T.obj (F.obj M)))
        (F'.map ((hη.comorphism.twistImage m).hom.app M))
        (CategoryStruct.comp (Y := σ.obj (F.obj ((A.twist m).obj M)))
          (e.hom.app ((A.twist m).obj M)) (σ.map (t.hom.app M))) =
      CategoryStruct.comp (Y := T'.obj (F'.obj (hη.comorphism.directImage.obj M)))
        (t'.hom.app (hη.comorphism.directImage.obj M))
        (CategoryStruct.comp (Y := T'.obj (σ.obj (F.obj M)))
          (T'.map (e.hom.app M)) (v.app (F.obj M))))
  (h₂ : ∀ Y : Z, S'.map (v.app Y) ≫ g.hom.app (T.obj Y) ≫
      ((Functor.whiskeringRight _ _ _).obj hη'.comorphism.directImage).map (r.hom.app Y) =
    r'.hom.app (σ.obj Y) ≫
      ((Functor.whiskeringRight _ _ _).obj (W'.twist m)).map (g.hom.app Y) ≫
        Functor.whiskerLeft (S.obj Y) (hη'.comorphism.twistImage m).hom)

/-- The lift given by two squares over two thickenings of modules. -/
def squaresLift : SquareZeroThickening.Lift (hη.moduleThickening.mapComplexes (ComplexShape.up ℤ))
    (hη'.moduleThickening.mapComplexes (ComplexShape.up ℤ)) :=
  SquareZeroThickening.squaresLift (𝔗 := hη.moduleThickening) (𝔖 := hη'.moduleThickening) hI
    e g t r t' r' δ hδ hr v h₁ h₂

/-- A value of it is flat if the values of the systems are. -/
theorem isFlat_squaresLift {K : CochainComplex W.Modules ℤ}
    (h : ∀ s ∈ I, ∀ q, hη'.moduleThickening.IsFlat ((S'.obj (F'.obj (K.X q))).obj s)) :
    (hη'.moduleThickening.mapComplexes (ComplexShape.up ℤ)).IsFlat
      ((hη.squaresLift hη' hI e g t r t' r' δ hδ hr v h₁ h₂).G'.obj K) :=
  SquareZeroThickening.isFlat_squaresLift hI (𝔗 := hη.moduleThickening)
    (𝔖 := hη'.moduleThickening) e g t r t' r' δ hδ hr v h₁ h₂ h

end AlgebraicGeometry.GradedRingDiagram.IsPrincipalThickening

end
