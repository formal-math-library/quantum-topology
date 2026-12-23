/-
Natural isomorphisms on bounded coherent objects.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.BoundedCoherentDevissage
import Canon.Lemmas.CategoryTheory.Triangulated.IsoLocus

/-!
# Transformations invertible at coherent sheaves

A natural transformation of triangulated functors, not assumed to commute with the shifts, that
is invertible at every shift of every coherent sheaf is invertible at all bounded coherent
objects.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.isIso_app_of_isBoundedCoherent`
-/

open CategoryTheory Limits Pretriangulated

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] {Y : GradedRingDiagram P} {D : Type*} [Category D]
  [HasShift D ℤ] [HasZeroObject D] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]

/-- **A transformation invertible at the shifts of coherent sheaves is invertible at bounded
coherent objects.** -/
theorem isIso_app_of_isBoundedCoherent {F G : DerivedCategory Y.Modules ⥤ D} [F.CommShift ℤ]
    [G.CommShift ℤ] [F.IsTriangulated] [G.IsTriangulated] (τ : F ⟶ G)
    (h : ∀ M : Y.Modules, IsCoherent M → ∀ n : ℤ,
      IsIso (τ.app ((DerivedCategory.singleFunctor Y.Modules n).obj M)))
    {A : DerivedCategory Y.Modules} (hA : isBoundedCoherent Y A) : IsIso (τ.app A) := by
  let K := DerivedCategory.Q.objPreimage A
  let e : DerivedCategory.Q.obj K ≅ A := DerivedCategory.Q.objObjPreimageIso A
  obtain ⟨⟨a, b, hab⟩, hc⟩ := (isBoundedCoherent Y).prop_of_iso e.symm hA
  have hH (i : ℤ) : (DerivedCategory.homologyFunctor Y.Modules i).obj (DerivedCategory.Q.obj K) ≅
      K.homology i :=
    (DerivedCategory.homologyFunctorFactors Y.Modules i).app K
  have : K.IsGE a := (CochainComplex.isGE_iff _ _).2 fun i hi =>
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
      ((hab i (Or.inl hi)).of_iso (hH i).symm)
  have : K.IsLE b := (CochainComplex.isLE_iff _ _).2 fun i hi =>
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
      ((hab i (Or.inr hi)).of_iso (hH i).symm)
  have key : τ.shiftInvertible (DerivedCategory.Q.obj K) := by
    refine CochainComplex.induction_truncation (a := a) (b := b)
      (fun L => τ.shiftInvertible (DerivedCategory.Q.obj L)) ?_
      (fun {L L'} f hf => ?_) (fun S hS h₁ h₃ => ?_) K fun p H ⟨i⟩ => ?_
    · exact τ.shiftInvertible.prop_of_isZero (DerivedCategory.Q.map_isZero (isZero_zero _))
    · have : IsIso (DerivedCategory.Q.map f) :=
        (DerivedCategory.isIso_Q_map_iff_quasiIso _ f).2 hf
      exact ⟨τ.shiftInvertible.prop_of_iso (asIso (DerivedCategory.Q.map f)),
        τ.shiftInvertible.prop_of_iso (asIso (DerivedCategory.Q.map f)).symm⟩
    · exact τ.shiftInvertible.ext_of_isTriangulatedClosed₂ _
        (DerivedCategory.triangleOfSES_distinguished hS) h₁ h₃
    · refine τ.shiftInvertible.prop_of_iso
        ((DerivedCategory.singleFunctorIsoCompQ Y.Modules p).app H) fun n => ?_
      exact (NatTrans.isIso_app_iff_of_iso τ
        (((DerivedCategory.singleFunctors Y.Modules).shiftIso n (p - n) p (by omega)).app H)).2
          (h H ((hc p).of_iso (hH p ≪≫ i.symm)) (p - n))
  exact (NatTrans.isIso_app_iff_of_iso τ ((shiftFunctorZero _ ℤ).app _ ≪≫ e)).1 (key 0)

end AlgebraicGeometry.GradedRingDiagram
