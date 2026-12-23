/-
Transformations of exact functors on bounded coherent objects.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.BoundedCoherentInvertible
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CoherentEndomorphisms

/-!
# Transformations defined on bounded coherent objects only

A transformation of exact functors, defined on the bounded derived category of coherent sheaves
and not assumed to commute with the shifts, is invertible as soon as it is invertible at the
shifts of coherent sheaves.  An endomorphism of a bounded coherent object is invertible as soon
as in every degree it is an epimorphism or a split monomorphism in cohomology, and an epimorphism
in cohomology may be tested on coherent sheaves surjecting onto the given one.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.isIso_app_of_isIso_single`
* `AlgebraicGeometry.GradedRingDiagram.isIso_of_epi_or_isSplitMono_homology`
* `AlgebraicGeometry.GradedRingDiagram.isIso_app_of_epi_or_isSplitMono_homology`
* `AlgebraicGeometry.GradedRingDiagram.epi_homology_app_of_cover`
-/

open CategoryTheory Limits Pretriangulated

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] {Y : GradedRingDiagram P}

/-- An endomorphism of a coherent sheaf with a retraction is an isomorphism. -/
theorem IsCoherent.isIso_of_retraction {M : Y.Modules} (hM : IsCoherent M) {f g : M ⟶ M}
    (h : f ≫ g = 𝟙 M) : IsIso f := by
  have := hM.isIso_of_section h
  exact IsIso.of_isIso_fac_right h

/-- **An endomorphism of a bounded coherent object that is in every degree an epimorphism or a
split monomorphism in cohomology is an isomorphism.** -/
theorem isIso_of_epi_or_isSplitMono_homology {A : DerivedCategory Y.Modules}
    (hA : isBoundedCoherent Y A) (t : A ⟶ A)
    (h : ∀ j, Epi ((DerivedCategory.homologyFunctor Y.Modules j).map t) ∨
      IsSplitMono ((DerivedCategory.homologyFunctor Y.Modules j).map t)) : IsIso t := by
  refine (DerivedCategory.isIso_iff (C := Y.Modules) t).2 fun j => ?_
  rcases h j with hj | hj
  · exact (hA.2 j).isIso_of_epi _
  · exact (hA.2 j).isIso_of_retraction (IsSplitMono.id (f := _))

variable [IsNoetherianFlat Y]

/-- **A transformation on bounded coherent objects invertible at the shifts of coherent sheaves
is invertible.** -/
theorem isIso_app_of_isIso_single {D : Type*} [Category D] [HasShift D ℤ] [HasZeroObject D]
    [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    {F G : DerivedCategory Y.Modules ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ] [F.IsTriangulated]
    [G.IsTriangulated] (τ : (isBoundedCoherent Y).ι ⋙ F ⟶ (isBoundedCoherent Y).ι ⋙ G)
    (h : ∀ (M : Y.Modules) (hM : IsCoherent M) (n : ℤ),
      IsIso (τ.app ⟨_, isBoundedCoherent_singleFunctor hM n⟩))
    (A : BoundedCoherentDerived Y) : IsIso (τ.app A) := by
  let K := DerivedCategory.Q.objPreimage A.obj
  let e : DerivedCategory.Q.obj K ≅ A.obj := DerivedCategory.Q.objObjPreimageIso A.obj
  have hQK : isBoundedCoherent Y (DerivedCategory.Q.obj K) :=
    (isBoundedCoherent Y).prop_of_iso e.symm A.property
  obtain ⟨⟨a, b, hab⟩, hc⟩ := hQK
  have hH (i : ℤ) : (DerivedCategory.homologyFunctor Y.Modules i).obj (DerivedCategory.Q.obj K) ≅
      K.homology i :=
    (DerivedCategory.homologyFunctorFactors Y.Modules i).app K
  have : K.IsGE a := (CochainComplex.isGE_iff _ _).2 fun i hi =>
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
      ((hab i (Or.inl hi)).of_iso (hH i).symm)
  have : K.IsLE b := (CochainComplex.isLE_iff _ _).2 fun i hi =>
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
      ((hab i (Or.inr hi)).of_iso (hH i).symm)
  obtain ⟨hK, key⟩ : ∃ hK : isBoundedCoherent Y (DerivedCategory.Q.obj K),
      τ.shiftInvertible ⟨_, hK⟩ := by
    refine CochainComplex.induction_truncation (a := a) (b := b)
      (fun L => ∃ hL : isBoundedCoherent Y (DerivedCategory.Q.obj L), τ.shiftInvertible ⟨_, hL⟩)
      ?_ (fun {L L'} f hf => ?_) (fun S hS h₁ h₃ => ?_) K fun p H ⟨i⟩ => ?_
    · have h0 := DerivedCategory.Q.map_isZero (isZero_zero (CochainComplex Y.Modules ℤ))
      refine ⟨(isBoundedCoherent Y).prop_of_isZero h0, τ.shiftInvertible.prop_of_isZero ?_⟩
      exact (IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ (h0.eq_of_src _ _))
    · have : IsIso (DerivedCategory.Q.map f) :=
        (DerivedCategory.isIso_Q_map_iff_quasiIso _ f).2 hf
      constructor
      · rintro ⟨hL, hL'⟩
        refine ⟨(isBoundedCoherent Y).prop_of_iso (asIso (DerivedCategory.Q.map f)) hL, ?_⟩
        exact τ.shiftInvertible.prop_of_iso
          ((isBoundedCoherent Y).isoMk (asIso (DerivedCategory.Q.map f))) hL'
      · rintro ⟨hL, hL'⟩
        refine ⟨(isBoundedCoherent Y).prop_of_iso (asIso (DerivedCategory.Q.map f)).symm hL, ?_⟩
        exact τ.shiftInvertible.prop_of_iso
          ((isBoundedCoherent Y).isoMk (asIso (DerivedCategory.Q.map f)).symm) hL'
    · obtain ⟨h₁, h₁'⟩ := h₁
      obtain ⟨h₃, h₃'⟩ := h₃
      let T := DerivedCategory.triangleOfSES hS
      have hT : T ∈ distTriang _ := DerivedCategory.triangleOfSES_distinguished hS
      have h₂ : isBoundedCoherent Y T.obj₂ := isBoundedCoherent_obj₂ hT h₁ h₃
      refine ⟨h₂, ?_⟩
      let T' : Triangle (BoundedCoherentDerived Y) :=
        Triangle.mk (X := ⟨T.obj₁, h₁⟩) (Y := ⟨T.obj₂, h₂⟩) (Z := ⟨T.obj₃, h₃⟩)
          (ObjectProperty.homMk T.mor₁) (ObjectProperty.homMk T.mor₂)
          ((isBoundedCoherent Y).fullyFaithfulι.preimage
            (T.mor₃ ≫ ((isBoundedCoherent Y).ι.commShiftIso (1 : ℤ)).inv.app ⟨T.obj₁, h₁⟩))
      have hT' : T' ∈ distTriang _ := isomorphic_distinguished _ hT _
        (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
          ((Category.comp_id _).trans (Category.id_comp _).symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm) (by
            erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
            exact (Category.assoc _ _ _).trans
              ((T.mor₃ ≫= Iso.inv_hom_id_app ((isBoundedCoherent Y).ι.commShiftIso (1 : ℤ))
                (⟨T.obj₁, h₁⟩ : BoundedCoherentDerived Y)).trans (Category.comp_id _))))
      exact τ.shiftInvertible.ext_of_isTriangulatedClosed₂ T' hT' h₁' h₃'
    · let e' := (DerivedCategory.singleFunctorIsoCompQ Y.Modules p).app H
      have hH' : IsCoherent H := (hc p).of_iso (hH p ≪≫ i.symm)
      have hs := isBoundedCoherent_singleFunctor hH' p
      refine ⟨(isBoundedCoherent Y).prop_of_iso e' hs, fun n => ?_⟩
      refine (NatTrans.isIso_app_iff_of_iso τ ?_).1 (h H hH' (p - n))
      exact (isBoundedCoherent Y).isoMk
        ((((DerivedCategory.singleFunctors Y.Modules).shiftIso n (p - n) p (by omega)).app H).symm
          ≪≫ (shiftFunctor _ n).mapIso e' ≪≫
            (((isBoundedCoherent Y).ι.commShiftIso n).app ⟨_, _⟩).symm)
  exact (NatTrans.isIso_app_iff_of_iso τ
    ((shiftFunctorZero _ ℤ).app _ ≪≫
      (isBoundedCoherent Y).isoMk (X := ⟨_, hK⟩) (Y := A) e)).1 (key 0)

variable {Q : Type} [Preorder Q] {X : GradedRingDiagram Q}
  {F : DerivedCategory Y.Modules ⥤ DerivedCategory X.Modules} [F.CommShift ℤ] [F.IsTriangulated]

/-- **An endomorphism of an exact functor on bounded coherent objects is invertible if on shifts
of coherent sheaves it is in every degree an epimorphism or a split monomorphism in
cohomology.** -/
theorem isIso_app_of_epi_or_isSplitMono_homology
    (hF : ∀ A, isBoundedCoherent Y A → isBoundedCoherent X (F.obj A))
    (t : (isBoundedCoherent Y).ι ⋙ F ⟶ (isBoundedCoherent Y).ι ⋙ F)
    (h : ∀ (M : Y.Modules) (hM : IsCoherent M) (n j : ℤ),
      Epi ((DerivedCategory.homologyFunctor X.Modules j).map
          (t.app ⟨_, isBoundedCoherent_singleFunctor hM n⟩)) ∨
        IsSplitMono ((DerivedCategory.homologyFunctor X.Modules j).map
          (t.app ⟨_, isBoundedCoherent_singleFunctor hM n⟩)))
    (A : BoundedCoherentDerived Y) : IsIso (t.app A) :=
  isIso_app_of_isIso_single t
    (fun M hM n => isIso_of_epi_or_isSplitMono_homology
      (hF _ (isBoundedCoherent_singleFunctor hM n)) _ (h M hM n)) A

omit [IsNoetherianFlat Y] [F.CommShift ℤ] [F.IsTriangulated] in
/-- An epimorphism in cohomology passes along a morphism of sheaves that gives an epimorphism
there. -/
theorem epi_homology_app_of_cover
    (t : (isBoundedCoherent Y).ι ⋙ F ⟶ (isBoundedCoherent Y).ι ⋙ F) {L M : Y.Modules}
    (hL : IsCoherent L) (hM : IsCoherent M) (f : L ⟶ M) (n j : ℤ)
    [Epi ((DerivedCategory.homologyFunctor X.Modules j).map
      (F.map ((DerivedCategory.singleFunctor Y.Modules n).map f)))]
    [Epi ((DerivedCategory.homologyFunctor X.Modules j).map
      (t.app ⟨_, isBoundedCoherent_singleFunctor hL n⟩))] :
    Epi ((DerivedCategory.homologyFunctor X.Modules j).map
      (t.app ⟨_, isBoundedCoherent_singleFunctor hM n⟩)) := by
  have e : F.map ((DerivedCategory.singleFunctor Y.Modules n).map f) ≫
      t.app ⟨_, isBoundedCoherent_singleFunctor hM n⟩ =
      t.app ⟨_, isBoundedCoherent_singleFunctor hL n⟩ ≫
        F.map ((DerivedCategory.singleFunctor Y.Modules n).map f) :=
    t.naturality (ObjectProperty.homMk ((DerivedCategory.singleFunctor Y.Modules n).map f) :
      (⟨_, isBoundedCoherent_singleFunctor hL n⟩ : BoundedCoherentDerived Y) ⟶
        ⟨_, isBoundedCoherent_singleFunctor hM n⟩)
  have e' := congrArg (DerivedCategory.homologyFunctor X.Modules j).map e
  rw [Functor.map_comp, Functor.map_comp] at e'
  have : Epi ((DerivedCategory.homologyFunctor X.Modules j).map
      (F.map ((DerivedCategory.singleFunctor Y.Modules n).map f)) ≫
      (DerivedCategory.homologyFunctor X.Modules j).map
        (t.app ⟨_, isBoundedCoherent_singleFunctor hM n⟩)) := by
    rw [e']
    exact epi_comp _ _
  exact epi_of_epi ((DerivedCategory.homologyFunctor X.Modules j).map
    (F.map ((DerivedCategory.singleFunctor Y.Modules n).map f))) _

end AlgebraicGeometry.GradedRingDiagram
