import Canon.AlgebraicGeometry.RanSpace.Independent
import Canon.Lemmas.ComplementaryLemmas.DModuleTheory.Basic
import Canon.Lemmas.ComplementaryLemmas.RanSpace.ColimitOfProduct
import Canon.Lemmas.ComplementaryLemmas.RanSpace.ColimitOverTerminal
import Canon.Lemmas.InfinityCat.EmptyColimit
import Canon.Lemmas.InfinityCat.Exchange
import Canon.Lemmas.InfinityCat.FamilyColimitUnique
import Canon.Lemmas.InfinityCat.OrderedMonoidPresentable
import Canon.Lemmas.InfinityCat.RelativeNerveConeValue
import Canon.Lemmas.SSet.HomSpaceNerve
import Mathlib.CategoryTheory.Limits.Connected

universe w v u

open CategoryTheory Limits MonoidalCategory Simplicial Opposite

namespace SSet

/-- The simplices of `Δ[0]` are unique. -/
instance (m : SimplexCategoryᵒᵖ) : Subsingleton ((stdSimplex.{w}.obj ⦋0⦌).obj m) :=
  ⟨fun _ _ => stdSimplex.objEquiv.injective (Subsingleton.elim _ _)⟩

/-- The face map `[0] → [1]` of `Δs` hitting the vertex `i`. -/
def faceZeroOne (i : Fin 2) : ⦋0⦌ₛ ⟶ ⦋1⦌ₛ :=
  SemiSimplexCategory.homEquiv.symm (OrderEmbedding.ofStrictMono (fun _ => i) fun a b h => by
    have ha : a.val < 1 := a.2
    have hb : b.val < 1 := b.2
    rw [Fin.lt_def] at h
    omega)

/-- Descent data are invertible: every object `F` of `lim_{Δs} X` comes with an edge of `X^1`
from the pullback of `F_0` along the face `1` to its pullback along the face `0` (the inverse of
the transition edge `d_0^! F_0 → d_1^! F_0`). -/
theorem semiTot_inverse_edge {X : SemiSimplexCategory ⥤ SSet.{w}} (φ : (semiTot X) _⦋0⦌) :
    ∃ s : (X.obj ⦋1⦌ₛ) _⦋1⦌,
      (X.obj ⦋1⦌ₛ).δ 1 s = (X.map (faceZeroOne 1)).app _ ((semiTot.forget X).app _ φ) ∧
      (X.obj ⦋1⦌ₛ).δ 0 s = (X.map (faceZeroOne 0)).app _ ((semiTot.forget X).app _ φ) := by
  refine ⟨((φ : Subtype _).1 ⦋1⦌ₛ).app (op ⦋1⦌) (stdSimplex.const 0 0 _,
    ComposableArrows.mk₁ (X₀ := ⟨⟨(1 : Fin 2)⟩⟩) (X₁ := ⟨⟨(0 : Fin 2)⟩⟩) ⟨⟩), ?_, ?_⟩
  · change _ = ((φ : Subtype _).1 ⦋0⦌ₛ ≫ X.map (faceZeroOne 1)).app _ _
    rw [(φ : Subtype _).2 (faceZeroOne 1), SSet.comp_app]
    erw [CategoryTheory.comp_apply,
      ← NatTrans.naturality_apply ((φ : Subtype _).1 ⦋1⦌ₛ) (SimplexCategory.δ 1).op]
    exact congrArg (fun p => ((φ : Subtype _).1 ⦋1⦌ₛ).app _ p)
      (Prod.ext (Subsingleton.elim _ _) (ComposableArrows.ext₀ rfl))
  · change _ = ((φ : Subtype _).1 ⦋0⦌ₛ ≫ X.map (faceZeroOne 0)).app _ _
    rw [(φ : Subtype _).2 (faceZeroOne 0), SSet.comp_app]
    erw [CategoryTheory.comp_apply,
      ← NatTrans.naturality_apply ((φ : Subtype _).1 ⦋1⦌ₛ) (SimplexCategory.δ 0).op]
    exact congrArg (fun p => ((φ : Subtype _).1 ⦋1⦌ₛ).app _ p)
      (Prod.ext (Subsingleton.elim _ _) (ComposableArrows.ext₀ rfl))

/-- For a constant diagram `X^n = C`, every object of `C` lifts to `lim_{Δs} X` through the
forgetful functor (`Δs` is weakly contractible). -/
theorem semiTot_const_forget_surjective (C : SSet.{w}) (c : C _⦋0⦌) :
    ∃ φ : (semiTot ((Functor.const SemiSimplexCategory).obj C)) _⦋0⦌,
      (semiTot.forget _).app _ φ = c := by
  refine ⟨⟨fun _ => SSet.const c, fun _ _ _ => by
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id, comp_const]⟩, ?_⟩
  change C.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op c = c
  exact (congrArg (fun f => C.map f c) (Quiver.Hom.unop_inj (Subsingleton.elim _ _) :
    (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 _)).trans
      (by simp only [CategoryTheory.Functor.map_id, id_apply])

end SSet

namespace AlgebraicGeometry.DModuleTheory

variable (T : DModuleTheory.{u}) {S : Type v} [Category.{v} S]
  {Z : S ⥤ (AffineScheme.{u}ᵒᵖ ⥤ Type u)}

/-- The tautological functors are compatible with the transitions:
`(Z(I) → Z(J))^! ∘ e(J)^! = e(I)^!`. -/
theorem restrictLeg_comp (c : Cocone Z) {I J : S} (f : I ⟶ J) :
    T.restrictLeg c J ≫ T.upperShriek (Z.map f) = T.restrictLeg c I := by
  rw [restrictLeg, restrictLeg, ← T.upperShriek_comp, c.w]

/-- If `Z(I) → Y` is an isomorphism (e.g. `I` terminal in `S`), `e(I)^!` is an isomorphism. -/
theorem isIso_restrictLeg (c : Cocone Z) (I : S) [IsIso (c.ι.app I)] :
    IsIso (T.restrictLeg c I) :=
  ⟨T.upperShriek (inv (c.ι.app I)),
    by rw [restrictLeg, ← T.upperShriek_comp, IsIso.inv_hom_id, T.upperShriek_id],
    by rw [restrictLeg, ← T.upperShriek_comp, IsIso.hom_inv_id, T.upperShriek_id]⟩

/-- `e(I)_!` is the *left* adjoint: there is a unit `id → e(I)^! ∘ e(I)_!` on `D(Z(I))`. -/
theorem PushforwardData.nonempty_unit {c : Cocone Z} (P : T.PushforwardData c) (I : S) :
    Nonempty (@Quiver.Hom _ (Bicategory.homCategory (B := SSet.QCat.{u + 1}) _ _).toQuiver
      (𝟙 (T.qcat (Z.obj I))) (P.left I ≫ ObjectProperty.homMk (T.restrictLeg c I))) :=
  ⟨(P.adj I).unit⟩

section Pushforward

attribute [local instance] homCategoryQCat

variable {T : DModuleTheory.{u}} {S : Type v} [Category.{v} S]
  {Z : S ⥤ (AffineScheme.{u}ᵒᵖ ⥤ Type u)} {c : Cocone Z}

/-- The pushforwards compose along the diagram: `e(J)_! ∘ (Z f)_! ≃ e(I)_!` for `f : I ⟶ J` and
every left adjoint `(Z f)_!` of `(Z f)^!`. -/
theorem PushforwardData.nonempty_comp_left_iso (P : T.PushforwardData c) {I J : S} (f : I ⟶ J)
    {L : T.qcat (Z.obj I) ⟶ T.qcat (Z.obj J)}
    (adj : Bicategory.Adjunction L (ObjectProperty.homMk (T.upperShriek (Z.map f)))) :
    Nonempty (L ≫ P.left J ≅ P.left I) := by
  have h : (ObjectProperty.homMk (T.restrictLeg c J) : T.qcat c.pt ⟶ T.qcat (Z.obj J)) ≫
      (ObjectProperty.homMk (T.upperShriek (Z.map f)) : T.qcat (Z.obj J) ⟶ T.qcat (Z.obj I)) =
        ObjectProperty.homMk (T.restrictLeg c I) :=
    ObjectProperty.hom_ext _ (T.restrictLeg_comp c f)
  exact ⟨((Bicategory.conjugateIsoEquiv (adj.comp (P.adj J)) (P.adj I)).symm (eqToIso h)).symm⟩

end Pushforward

section ColimitPresentation

attribute [local instance] homCategoryQCat

variable {T : DModuleTheory.{u}} {S : Type u} [SmallCategory S]
  {Z : S ⥤ (AffineScheme.{u}ᵒᵖ ⥤ Type u)} {c : Cocone Z} (P : T.ColimitPresentation c)

/-- (1.5): `Φ` and `Ψ` are mutually inverse, `Ψ ∘ Φ ≃ id` and `Φ ∘ Ψ ≃ id`. -/
theorem ColimitPresentation.nonempty_equivalence :
    Nonempty (P.fromColim ≫ P.toColim ≅ 𝟙 P.colim) ∧
      Nonempty (P.toColim ≫ P.fromColim ≅ 𝟙 (T.qcat c.pt)) :=
  ⟨⟨(@asIso _ _ _ _ P.adjColim.unit P.isIso_unit).symm⟩,
    ⟨@asIso _ _ _ _ P.adjColim.counit P.isIso_counit⟩⟩

/-- The insertion is `Ψ ∘ e(I)_!`: `ins_I ≃ Ψ ∘ Φ ∘ ins_I ≃ Ψ ∘ e(I)_!`. -/
theorem ColimitPresentation.nonempty_ins_iso (I : S) :
    Nonempty (P.ins I ≅ P.left I ≫ P.toColim) :=
  ⟨(Bicategory.rightUnitor _).symm ≪≫
    Bicategory.whiskerLeftIso _ (@asIso _ _ _ _ P.adjColim.unit P.isIso_unit) ≪≫
    (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso (P.fromColimIns I) _⟩

/-- `Ψ` is determined by `Φ`: every right adjoint of `Φ` is isomorphic to `Ψ`. -/
theorem ColimitPresentation.nonempty_toColim_iso {R : T.qcat c.pt ⟶ P.colim}
    (adj : Bicategory.Adjunction P.fromColim R) : Nonempty (R ≅ P.toColim) :=
  ⟨Bicategory.conjugateIsoEquiv adj P.adjColim (Iso.refl _)⟩

/-- The insertions are compatible with the `!`-pushforwards: `ins_J ∘ (Z f)_! ≃ ins_I` for
`f : I ⟶ J` and every left adjoint `(Z f)_!` of `(Z f)^!`. -/
theorem ColimitPresentation.nonempty_comp_ins_iso {I J : S} (f : I ⟶ J)
    {L : T.qcat (Z.obj I) ⟶ T.qcat (Z.obj J)}
    (adj : Bicategory.Adjunction L (ObjectProperty.homMk (T.upperShriek (Z.map f)))) :
    Nonempty (L ≫ P.ins J ≅ P.ins I) := by
  obtain ⟨i⟩ := P.nonempty_ins_iso I
  obtain ⟨j⟩ := P.nonempty_ins_iso J
  obtain ⟨l⟩ := P.nonempty_comp_left_iso f adj
  exact ⟨Bicategory.whiskerLeftIso L j ≪≫ (Bicategory.associator _ _ _).symm ≪≫
    Bicategory.whiskerRightIso l _ ≪≫ i.symm⟩

end ColimitPresentation

section Colimit

open ComplementaryLemmas.DModuleTheory

variable {T : DModuleTheory.{u}} {S : Type u} [SmallCategory S]
  {Z : S ⥤ (AffineScheme.{u}ᵒᵖ ⥤ Type u)} {c : Cocone Z}

/-- `colim_S D(Z(I))` is unique: two presentations have equivalent colimits, by a functor that
preserves colimits and carries the insertions of one to those of the other. -/
theorem ColimitPresentation.exists_isEquivalence (P Q : T.ColimitPresentation c) :
    ∃ f : P.colim.obj ⟶ Q.colim.obj, SSet.PreservesSmallColimits.{u} f ∧
      InfinityCat.IsEquivalence f ∧ InfinityCat.AreNaturallyEquivalent (P.cocone ≫ f) Q.cocone := by
  have := P.isFamilyColimit.1.1
  have : (nerve (AsSmall.{u + 1} Sᵒᵖ)).op.Quasicategory := SSet.JoyalHorn.quasicategory_op
  have : (pullbackFamily T Z).Quasicategory := SSet.quasicategory_of_innerFibration
    (LanglandsStatement.restrictionFamily.proj (pullbackDiagram T Z))
  exact P.isFamilyColimit.exists_isEquivalence Q.isFamilyColimit

/-- If `t` is a terminal index, then `Y` is `Z(t)`. -/
theorem ColimitPresentation.isIso_app_of_isTerminal (P : T.ColimitPresentation c) {t : S}
    (ht : IsTerminal t) : IsIso (c.ι.app t) :=
  P.isColimit.isIso_ι_app_of_isTerminal t ht

/-- `colim_S D(Z(I))` is cocomplete: it has an initial object. -/
theorem ColimitPresentation.exists_initial (P : T.ColimitPresentation c) :
    ∃ x : P.colim.obj _⦋0⦌, ∀ y, Nonempty (SSet.Edge x y) := by
  obtain ⟨_, h⟩ := P.isFamilyColimit.2.2.2.1
  have h₀ : IsEmpty ((⊥ : P.colim.obj.Subcomplex).toSSet _⦋0⦌) := ⟨fun x => x.2⟩
  obtain ⟨k, x, -, hx⟩ := h.hasColimitsOfShape (K := ((⊥ : P.colim.obj.Subcomplex) : SSet.{u + 1}))
    (fun _ => @Countable.toSmall _ (@Finite.to_countable _ (@Finite.of_subsingleton _
      ⟨fun x => x.2.elim⟩))) (SSet.Subcomplex.ι _)
  exact ⟨x, fun y => hx.nonempty_edge_of_isEmpty y⟩

/-- (1.7) for the empty diagram: `Ψ(F)` is an initial object, with a morphism to every object `y`
of the colimit. -/
theorem ColimitPresentation.nonempty_edge_toColim [IsEmpty S] (P : T.ColimitPresentation c)
    (F : (T.D c.pt) _⦋0⦌) (y : P.colim.obj _⦋0⦌) :
    Nonempty (SSet.Edge (P.toColim.hom.app _ F) y) := by
  obtain ⟨h, -, -, hc⟩ := P.toColim_isColimit
  have : IsEmpty ((nerve (AsSmall.{u + 1, u, u} Sᵒᵖ)).op _⦋0⦌) := ⟨fun x =>
    isEmptyElim (ULift.down
      ((SSet.opObjEquiv x : ComposableArrows (AsSmall.{u + 1, u, u} Sᵒᵖ) 0).obj 0)).unop⟩
  exact (hc F).nonempty_edge_of_isEmpty y

end Colimit

section Diagram

open CartesianMonoidalCategory ComplementaryLemmas.DModuleTheory

variable {S : Type u} [SmallCategory S] {Z : S ⥤ (AffineScheme.{u}ᵒᵖ ⥤ Type u)}

/-- The diagram in (1.7) has the value `ins_I(e(I)^! F)` at `I`: over the vertex `I` of the base,
`(F, I) ↦ e(I)^! F` is `e(I)^!` followed by the inclusion of `D(Z(I))`. -/
theorem lift_restriction (c : Cocone Z) (I : S) :
    lift (𝟙 (T.D c.pt)) (SSet.const (SSet.opObjEquiv.symm
      (ComposableArrows.mk₀ (AsSmall.up.obj (op I) : AsSmall.{u + 1} Sᵒᵖ)))) ≫ restriction T c =
        T.restrictLeg c I ≫ member T Z I := by
  ext n x
  exact congrArg SSet.opObjEquiv.symm (ConcreteCategory.congr_hom (NatTrans.congr_app
    (InfinityCat.lift_relativeNerveCone (G := pullbackDiagram T Z ⋙ SSet.opFunctor)
      (C := (T.D c.pt).op)
      { app := fun J => SSet.opFunctor.map (T.restrictLeg c (AsSmall.down.obj J).unop)
        naturality := fun J K f => (Category.id_comp _).trans
          ((congrArg SSet.opFunctor.map (T.restrictLeg_comp c _).symm).trans
            (SSet.opFunctor.map_comp _ _)) } (AsSmall.up.obj (op I)))
    _) (SSet.opObjEquiv.symm x))

end Diagram

section Examples

open CartesianMonoidalCategory ComplementaryLemmas.DModuleTheory InfinityCat

attribute [local instance] homCategoryQCat

variable (T : DModuleTheory.{u}) {S : Type u} [SmallCategory S]
  {Z : S ⥤ (AffineScheme.{u}ᵒᵖ ⥤ Type u)} {c : Cocone Z}

/-- The functors `e(I)^!`, as a cone of the diagram of the `D(Z(I))`. -/
noncomputable def restrictionCone (c : Cocone Z) :
    (Functor.const _).obj (T.qcat c.pt).obj ⟶ pullbackDiagram T Z where
  app I := T.restrictLeg c (AsSmall.down.obj I).unop
  naturality _ _ _ := (Category.id_comp _).trans (T.restrictLeg_comp c _).symm

/-- **A diagram with a terminal object has the presentation** if its `!`-pullbacks have left adjoints. -/
theorem nonempty_colimitPresentation_of_isTerminal {t : S} (ht : IsTerminal t) (hc : IsColimit c)
    (hP : ∀ I, ∃ _ : (T.D (Z.obj I)).Quasicategory, InfinityCat.IsPresentable.{u} (T.D (Z.obj I)))
    (hl : ∀ {I J : S} (f : I ⟶ J), ∃ l : T.qcat (Z.obj I) ⟶ T.qcat (Z.obj J),
      Nonempty (InfinityCat.Adjunction l (ObjectProperty.homMk (T.upperShriek (Z.map f))))) :
    Nonempty (T.ColimitPresentation c) := by
  have ht' : IsInitial (AsSmall.up.obj (op t) : AsSmall.{u + 1} Sᵒᵖ) :=
    IsInitial.isInitialObj AsSmall.equiv.functor _ (initialOpOfTerminal ht)
  have : IsIso (c.ι.app t) := hc.isIso_ι_app_of_isTerminal t ht
  have : IsIso ((T.restrictionCone c).app (AsSmall.up.obj (op t))) := T.isIso_restrictLeg c t
  obtain ⟨C, j, Ψ, hj, ha, hx⟩ := ComplementaryLemmas.RestrictionFamily.exists_colimit_of_isInitial.{u} ht'
    (fun I => T.quasicategory _) (fun I => (hP _).2) (fun f => hl (AsSmall.down.map f).unop)
    (T.restrictionCone c)
  obtain ⟨a, h₂, h₃⟩ := ComplementaryLemmas.RestrictionFamily.exists_adjunction_of_iso Ψ
  exact ⟨{ left := fun I => ObjectProperty.homMk (member T Z I ≫ j) ≫ Ψ.inv
           adj := fun I => (ha (AsSmall.up.obj (op I))).some
           isColimit := hc
           colim := C
           cocone := j
           isFamilyColimit := hj
           fromColim := Ψ.inv
           fromColimIns := fun I => Iso.refl _
           toColim := Ψ.hom
           toColim_isColimit := hx
           adjColim := a
           isIso_unit := h₂
           isIso_counit := h₃ }⟩

/-- **A disjoint union has the presentation** if `D` carries it to the product of the `D(Z(I))`. -/
theorem nonempty_colimitPresentation_of_isDiscrete [IsDiscrete S] (hc : IsColimit c)
    (hP : ∀ I, ∃ _ : (T.D (Z.obj I)).Quasicategory, InfinityCat.IsPresentable.{u} (T.D (Z.obj I)))
    (hD : ∀ (K : SSet.{u + 1}) (f : ∀ I, K ⟶ T.D (Z.obj I)),
      ∃! g : K ⟶ T.D c.pt, ∀ I, g ≫ T.restrictLeg c I = f I) :
    Nonempty (T.ColimitPresentation c) := by
  have : IsDiscrete (AsSmall.{u + 1} Sᵒᵖ) :=
    { subsingleton := fun I J => ⟨fun f g => ULift.ext _ _ (Subsingleton.elim _ _)⟩
      eq_of_hom := fun f => ULift.ext _ _ (IsDiscrete.eq_of_hom (AsSmall.down.map f)) }
  have : Small.{u} (AsSmall.{u + 1} Sᵒᵖ) := small_of_surjective
    (f := fun I : S => AsSmall.up.obj (op I)) fun I => ⟨(AsSmall.down.obj I).unop, rfl⟩
  choose l hl hu using hD
  have h : IsLimit (Cone.mk (T.qcat c.pt).obj (T.restrictionCone c)) :=
    { lift := fun s => l s.pt fun I => s.π.app (AsSmall.up.obj (op I))
      fac := fun s I => hl s.pt (fun I => s.π.app (AsSmall.up.obj (op I))) (AsSmall.down.obj I).unop
      uniq := fun s m hm => hu s.pt (fun I => s.π.app (AsSmall.up.obj (op I))) m fun I =>
        hm (AsSmall.up.obj (op I)) }
  obtain ⟨C, j, Φ, Ψ, hj, ⟨a, h₂, h₃⟩, ha, hx⟩ :=
    ComplementaryLemmas.RestrictionFamily.exists_colimit_of_isDiscrete.{u}
      (fun I => T.quasicategory _) (fun I => (hP _).2) h
  exact ⟨{ left := fun I => ObjectProperty.homMk (member T Z I ≫ j) ≫ Φ
           adj := fun I => (ha (AsSmall.up.obj (op I))).some
           isColimit := hc
           colim := C
           cocone := j
           isFamilyColimit := hj
           fromColim := Φ
           fromColimIns := fun I => Iso.refl _
           toColim := Ψ
           toColim_isColimit := hx
           adjColim := a
           isIso_unit := h₂
           isIso_counit := h₃ }⟩

end Examples

section Constant

attribute [local instance] homCategoryQCat

open InfinityCat

local instance : MulLeftMono PUnit.{u + 1} := ⟨fun _ _ _ _ => le_rfl⟩

/-- The two truth values, with conjunction as product. -/
abbrev TruthValue : Type u := WithZero PUnit.{u + 1}

/-- A constant `D`-module theory: `D(Y)` is the ordered set of the two truth values for every `Y`,
with conjunction as tensor product. It does not carry colimits of prestacks to limits. -/
noncomputable def constantTheory : DModuleTheory.{u} :=
  ComplementaryLemmas.DModuleTheory.ofPullback
    (cat := fun _ => ⟨_, OrderedMonoidModule.proj TruthValue.{u + 1},
      (OrderedMonoidModule.isCommutativeModule _).isSymmetricMonoidal⟩)
    (pullback := fun _ _ _ => 𝟙 _) (fun _ _ _ => ⟨Category.id_comp _, fun _ h => h⟩)
    (fun _ => rfl) fun _ _ _ _ _ => (Category.comp_id _).symm

/-- The objects of the constant theory are the truth values. -/
noncomputable def constantTheoryIso (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) :
    nerve TruthValue.{u + 1} ≅ constantTheory.D Y :=
  OrderedMonoidModule.pointIso _ (OrderedMonoidModule.monoidFunctor _) (FinPtd.of 1)
    (OrderIso.funUnique (Fin 1) _).symm

/-- The truth value of an object of the constant theory. -/
noncomputable def value {Y : AffineScheme.{u}ᵒᵖ ⥤ Type u} (x : (constantTheory.D Y) _⦋0⦌) :
    TruthValue.{u + 1} :=
  nerveEquiv ((constantTheoryIso Y).inv.app _ x)

/-- Two objects of the constant theory that are joined by a morphism are in order. -/
theorem value_le_of_edge {Y : AffineScheme.{u}ᵒᵖ ⥤ Type u} {x y : (constantTheory.D Y) _⦋0⦌}
    (e : SSet.Edge x y) : value x ≤ value y :=
  leOfHom (nerve.homEquiv (e.map (constantTheoryIso Y).inv))

/-- Naturally equivalent functors between values of the constant theory are in order both ways. -/
theorem value_le_of_areNaturallyEquivalent {Y : AffineScheme.{u}ᵒᵖ ⥤ Type u}
    {f g : constantTheory.D Y ⟶ constantTheory.D Y} (h : AreNaturallyEquivalent f g)
    (x : (constantTheory.D Y) _⦋0⦌) : value (f.app _ x) ≤ value (g.app _ x) := by
  obtain ⟨k, rfl, rfl, -⟩ := h
  exact value_le_of_edge (SSet.Edge.mk _ (δ_one_component k x) (δ_zero_component k x))

variable {S : Type u} [SmallCategory S] {Z : S ⥤ (AffineScheme.{u}ᵒᵖ ⥤ Type u)}

/-- The constant theory has no presentation (1.7) of the colimit of an empty diagram: `D(∅)` would
have to be `0`. -/
theorem isEmpty_colimitPresentation_constantTheory [IsEmpty S] (c : Cocone Z) :
    IsEmpty (constantTheory.ColimitPresentation c) := by
  refine ⟨fun P => ?_⟩
  let x (t : TruthValue.{u + 1}) : (constantTheory.D c.pt) _⦋0⦌ :=
    (constantTheoryIso c.pt).hom.app _ (nerveEquiv.symm t)
  have hx (t : TruthValue.{u + 1}) : value (x t) = t :=
    (congrArg nerveEquiv (ConcreteCategory.congr_hom
      (NatTrans.congr_app (constantTheoryIso c.pt).hom_inv_id _) _)).trans
        (nerveEquiv.apply_symm_apply t)
  obtain ⟨e⟩ := P.nonempty_edge_toColim (x 1) (P.toColim.hom.app _ (x 0))
  let i := @asIso _ _ _ _ P.adjColim.counit P.isIso_counit
  have h₁ := value_le_of_areNaturallyEquivalent
    (areNaturallyEquivalent_of_isIso i.inv (hm := i.isIso_inv)) (x 1)
  have h₀ := value_le_of_areNaturallyEquivalent
    (areNaturallyEquivalent_of_isIso i.hom (hm := i.isIso_hom)) (x 0)
  have h := h₁.trans ((value_le_of_edge (e.map P.fromColim.hom)).trans h₀)
  exact (WithZero.zero_lt_coe _).not_ge ((hx 1).symm.le.trans (h.trans (hx 0).le))

end Constant

section NotColimit

/-- The identity cocone `Y` of the constant diagram over two points at a nonempty
prestack `Y` is not a colimit (the colimit is `Y ⊔ Y`). -/
theorem not_isColimit_idCocone_bool (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u)
    (X : AffineScheme.{u}ᵒᵖ) (y : Y.obj X) :
    IsEmpty (IsColimit ({ pt := Y, ι := 𝟙 _ } :
      Cocone ((Functor.const (Discrete (ULift.{u} Bool))).obj Y))) := by
  refine ⟨fun hc => ?_⟩
  let P : AffineScheme.{u}ᵒᵖ ⥤ Type u :=
    { obj X := Y.obj X × ULift.{u} Bool
      map f := ↾fun p => (Y.map f p.1, p.2)
      map_id X := by ext p <;>
        simp only [CategoryTheory.Functor.map_id, id_apply, Prod.mk.eta, TypeCat.hom_ofHom,
          TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk]
      map_comp f g := by ext p <;>
        simp only [Functor.map_comp, comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply,
          TypeCat.Fun.coe_mk] }
  let s : Cocone ((Functor.const (Discrete (ULift.{u} Bool))).obj Y) :=
    { pt := P
      ι := { app b := { app X := ↾fun y => (y, b.as) }
             naturality := by rintro ⟨a⟩ ⟨b⟩ ⟨⟨⟨⟩⟩⟩; rfl } }
  have ht := hc.fac s ⟨⟨true⟩⟩
  have hf := hc.fac s ⟨⟨false⟩⟩
  have e : s.ι.app ⟨⟨true⟩⟩ = s.ι.app ⟨⟨false⟩⟩ := by
    rw [← ht, ← hf]; rfl
  have := congrArg (fun g => ((g.app X) y).2.down) e
  simp only [Functor.const_obj_obj, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, Bool.true_eq_false,
    s] at this

/-- The presentation (1.7) needs `Y = colim_S Z(I)`: for a nonempty prestack `Y`, the identity
cocone `Y` of the constant diagram over two points at `Y` has no presentation (its `colim` would
be `D(Y) × D(Y)`, not `D(Y)`). -/
theorem isEmpty_colimitPresentation_idCocone_bool (T : DModuleTheory.{u})
    (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) (X : AffineScheme.{u}ᵒᵖ) (y : Y.obj X) :
    IsEmpty (T.ColimitPresentation ({ pt := Y, ι := 𝟙 _ } :
      Cocone ((Functor.const (Discrete (ULift.{u} Bool))).obj Y))) :=
  ⟨fun P => (not_isColimit_idCocone_bool Y X y).false P.isColimit⟩

end NotColimit

end AlgebraicGeometry.DModuleTheory

namespace AlgebraicGeometry.CommDAlgebra

open scoped TensorProduct

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

/-- The sections `1 ⊗ b` of `R' ⊗ O_X` are horizontal: `∇_θ(1 ⊗ b) = 0`. -/
theorem constant_conn_one_tmul (B : CommAlgCat.{u} k) (θ : Derivation k R R) (b : B) :
    ((constant (R := R)).obj B).conn θ ((1 : R) ⊗ₜ[k] b) = 0 := by
  change constDerivation B θ ((1 : R) ⊗ₜ[k] b) = 0
  simp only [constDerivation, Derivation.coe_mk', TensorProduct.map_tmul, Derivation.coeFn_coe,
    Derivation.map_one_eq_zero, LinearMap.id_coe, id_eq, TensorProduct.zero_tmul]

/-- Degenerate case `R' = k` (the unit of `ComAlg(Vect)`): `k ⊗ O_X` is `O_X` with its own
connection, i.e. `Algebra.TensorProduct.rid : R ⊗_k k ≃ R` carries `∇_θ` to `θ`. -/
theorem constant_self_conn_rid (θ : Derivation k R R) (a : R ⊗[k] k) :
    Algebra.TensorProduct.rid k k R
      (((constant (R := R)).obj (CommAlgCat.of k k)).conn θ a) =
      θ (Algebra.TensorProduct.rid k k R a) := by
  change Algebra.TensorProduct.rid k k R (constDerivation (CommAlgCat.of k k) θ a) = _
  induction a using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a a' ha ha' => simp only [map_add, ha, ha']
  | tmul r c => simp only [constDerivation, Derivation.coe_mk', TensorProduct.map_tmul,
      Derivation.coeFn_coe, LinearMap.id_coe, id_eq, Algebra.TensorProduct.rid_tmul,
      Derivation.map_smul]

/-- The value of the functor `Fact` at `A` is the factorization space of the `D`-scheme `Spec A`. -/
theorem fact_obj (A : CommDAlgebra k R) : fact.obj (op A) = A.conn.fact :=
  rfl

/-- The map `Spec Fact(B) → Spec Fact(A)` of a horizontal map `ψ : A → B` composes the horizontal
sections of `Spec B` with `ψ`. -/
theorem fact_map_toFun {A B : CommDAlgebra k R} (ψ : A ⟶ B)
    {S : (Prestack.AffineOver (Spec (CommRingCat.of k)))ᵒᵖ} (t : B.conn.fact.space.obj S) (J hJ a) :
    ((fact.map ψ.op).toMap.app S t).2.toFun J hJ a = t.2.toFun J hJ (ψ.1 a) :=
  rfl

open scoped Polynomial in
/-- The commutative `D`-algebra `R' ⊗ O_X = ℚ[x] ⊗_ℚ ℚ[y]` on the affine line
`X = A¹ = Spec ℚ[x]`, with `∇_θ = θ ⊗ id`: the constant algebra of §C.9.1 for `R' = ℚ[y]`,
i.e. functions on `X × A¹` as a `D_X`-algebra.
See more: GLC II (Kac–Moody localization and the FLE), §C.8.4, §C.9.1. -/
noncomputable def affineLineConstant : CommDAlgebra ℚ ℚ[X] :=
  (constant (k := ℚ) (R := ℚ[X])).obj (CommAlgCat.of ℚ ℚ[X])

end AlgebraicGeometry.CommDAlgebra

