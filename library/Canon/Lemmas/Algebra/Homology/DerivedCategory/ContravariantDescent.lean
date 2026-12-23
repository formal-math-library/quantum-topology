import Canon.Lemmas.Algebra.Homology.DerivedCategory.ContravariantLocus

/-!
# Descent of natural quasi-isomorphisms of contravariant functors

A natural map of contravariant functors of complexes which respect quasi-isomorphisms identifies
the functors they induce on the derived category over any class of objects where it is invertible.

## Main results

* `DerivedCategory.le_quasiIsoLocus_of_forall`: invertibility is checked on complexes.
* `DerivedCategory.nonempty_iso_of_le_quasiIsoLocus`: the identification.
* `DerivedCategory.le_quasiIsoLocus_whiskerRight_comp`: the criterion for a whiskered map
  followed by an isomorphism.
-/

noncomputable section

universe w w' v v' u u'

open CategoryTheory Limits Opposite

namespace DerivedCategory

section Descent

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {C' : Type u'} [Category.{v'} C'] [Abelian C'] [HasDerivedCategory.{w'} C']
  {F G : (CochainComplex C ℤ)ᵒᵖ ⥤ CochainComplex C' ℤ}
  (hF : (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)).op.IsInvertedBy (F ⋙ Q))
  (hG : (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)).op.IsInvertedBy (G ⋙ Q))
  (τ : F ⟶ G)

/-- A class lies where a natural map is invertible when it is so on the complexes of the class. -/
theorem le_quasiIsoLocus_of_forall (P : ObjectProperty (DerivedCategory C))
    [P.IsClosedUnderIsomorphisms] (h : ∀ K, P (Q.obj K) → QuasiIso (τ.app (op K))) :
    P ≤ quasiIsoLocus hF hG τ := fun A hA => by
  have := Localization.essSurj (Q (C := C)) (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
  let e := (Q (C := C)).objObjPreimageIso A
  exact (quasiIsoLocus hF hG τ).prop_of_iso e
    ((quasiIsoLocus_Q_iff hF hG τ _).2 (h _ (P.prop_of_iso e.symm hA)))

/-- **A natural quasi-isomorphism of contravariant functors on a class identifies the induced
functors there.** -/
theorem nonempty_iso_of_le_quasiIsoLocus {D₁ D₂ : (DerivedCategory C)ᵒᵖ ⥤ DerivedCategory C'}
    (e₁ : (Q (C := C)).op ⋙ D₁ ≅ F ⋙ Q) (e₂ : (Q (C := C)).op ⋙ D₂ ≅ G ⋙ Q)
    (P : ObjectProperty (DerivedCategory C)) (hP : P ≤ quasiIsoLocus hF hG τ) :
    Nonempty (P.ι.op ⋙ D₁ ≅ P.ι.op ⋙ D₂) := by
  let W := (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)).op
  have : Localization.Lifting (Q (C := C)).op W (F ⋙ Q) D₁ := ⟨e₁⟩
  have : Localization.Lifting (Q (C := C)).op W (G ⋙ Q) D₂ := ⟨e₂⟩
  let d₁ : D₁ ≅ Localization.lift (F ⋙ Q) hF (Q (C := C)).op :=
    Localization.liftNatIso (Q (C := C)).op W (F ⋙ Q) (F ⋙ Q) _ _ (Iso.refl _)
  let d₂ : Localization.lift (G ⋙ Q) hG (Q (C := C)).op ≅ D₂ :=
    Localization.liftNatIso (Q (C := C)).op W (G ⋙ Q) (G ⋙ Q) _ _ (Iso.refl _)
  let θ := Functor.whiskerLeft P.ι.op (descendOpNatTrans hF hG τ)
  have : ∀ M, IsIso (θ.app M) := fun M => hP _ M.unop.property
  have : IsIso θ := NatIso.isIso_of_isIso_app θ
  exact ⟨Functor.isoWhiskerLeft P.ι.op d₁ ≪≫ asIso θ ≪≫ Functor.isoWhiskerLeft P.ι.op d₂⟩

end Descent

variable {C : Type*} [Category C] [Abelian C] {V : Type*} [Category V]
  [Abelian V] {W : Type*} [Category W] [Abelian W] [HasDerivedCategory W]

/-- A contravariant functor after a covariant one inverts quasi-isomorphisms on the derived
category when the composite sends them to quasi-isomorphisms. -/
theorem isInvertedBy_op_comp_Q (E : CochainComplex C ℤ ⥤ CochainComplex V ℤ)
    (S : (CochainComplex V ℤ)ᵒᵖ ⥤ CochainComplex W ℤ)
    (h : ∀ ⦃K L : CochainComplex C ℤ⦄ (g : K ⟶ L) [QuasiIso g], QuasiIso (S.map (E.map g).op)) :
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)).op.IsInvertedBy ((E.op ⋙ S) ⋙ Q) :=
  fun _ _ g hg => by
    have : QuasiIso g.unop := hg
    exact (isIso_Q_map_iff_quasiIso _ _).2 (h g.unop)

variable [HasDerivedCategory C]

/-- A class lies where a whiskered natural map followed by an isomorphism is invertible when the
natural map is invertible on the complexes of the class. -/
theorem le_quasiIsoLocus_whiskerRight_comp (L : V ⥤ W) [L.Additive] [L.PreservesHomology]
    {F₁ F₂ : (CochainComplex C ℤ)ᵒᵖ ⥤ CochainComplex V ℤ} (α : F₁ ⟶ F₂)
    {G : (CochainComplex C ℤ)ᵒᵖ ⥤ CochainComplex W ℤ}
    (β : F₂ ⋙ L.mapHomologicalComplex (ComplexShape.up ℤ) ⟶ G) [IsIso β]
    (hF : (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)).op.IsInvertedBy
      ((F₁ ⋙ L.mapHomologicalComplex (ComplexShape.up ℤ)) ⋙ Q))
    (hG : (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)).op.IsInvertedBy (G ⋙ Q))
    (P : ObjectProperty (DerivedCategory C)) [P.IsClosedUnderIsomorphisms]
    (h : ∀ K, P (Q.obj K) → QuasiIso (α.app (op K))) :
    P ≤ quasiIsoLocus hF hG
      (Functor.whiskerRight α (L.mapHomologicalComplex (ComplexShape.up ℤ)) ≫ β) :=
  le_quasiIsoLocus_of_forall hF hG _ P fun K hK => by
    have := h K hK
    have : QuasiIso ((L.mapHomologicalComplex (ComplexShape.up ℤ)).map (α.app (op K))) :=
      HomologicalComplex.quasiIso_map_of_preservesHomology _ L
    exact quasiIso_comp ((L.mapHomologicalComplex (ComplexShape.up ℤ)).map (α.app (op K)))
      (β.app (op K))

end DerivedCategory

end
