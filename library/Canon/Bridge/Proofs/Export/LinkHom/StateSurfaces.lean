/-
Comparisons at the states of a diagram, as surfaces between its smoothings.
-/
import Canon.Bridge.Proofs.Export.LinkHom.StateComparisons

/-!
# Comparisons as surfaces between smoothings

Along the renaming of the circles of a smoothing as those of the drawn state, the isomorphism of a
comparison is that of the drawn code.  So where that is a multiple of a surface, it is the same
multiple of the surface of that shape between the smoothings.

## Main results

* `Export.homEquiv_stateComparisonIso_hom`, `Export.homEquiv_stateComparisonIso_inv`;
* `Export.exists_surface_relabel`: every surface is a relabelled one of this form.
-/

noncomputable section

open CategoryTheory
open ClarkMorrisonWalker (DisCob homEquivOfRelabellings DisorientedSmoothing otherClass)
open BarNatan (OrientedTangleDiagram)
open Canon.ClarkMorrisonWalker (dottedMap plainFunctor FormalComparison Relabelling)
open Canon.ClarkMorrisonWalker.DisorientedSurface (plainSurface)

attribute [local instance] ClarkMorrisonWalker.DisorientedSmoothing.circleFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sourceFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sinkFintype

namespace Export

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- Circles renamed along a bijection. -/
def renameCircles {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ε : A ≃ B) : Relabelling (Canon.ClarkMorrisonWalker.DisorientedSmoothing.ofCircles A)
      (Canon.ClarkMorrisonWalker.DisorientedSmoothing.ofCircles B) where
  circle := ε
  mark := Equiv.refl Empty
  isSink_mark m := m.elim
  interval_mark x := x.1.elim

/-- The plain surface of a renaming of circles is the renamed product. -/
theorem isHomeomorphic_plainSurface_relabel {U V : Canon.BarNatan.Smoothing 0}
    (ε : U.Circle ≃ V.Circle) (hm : V.matching = U.matching) :
    (plainSurface (S := Canon.ClarkMorrisonWalker.DisorientedSmoothing.ofCircles U.Circle)
        (T := Canon.ClarkMorrisonWalker.DisorientedSmoothing.ofCircles V.Circle)
        (Canon.ClarkMorrisonWalker.circlesCobordism
          (Canon.BarNatan.Cobordism.relabel ε hm))).IsHomeomorphic
      ((Canon.ClarkMorrisonWalker.DisorientedSurface.refl
          (Canon.ClarkMorrisonWalker.DisorientedSmoothing.ofCircles U.Circle)).relabel
        (Relabelling.refl _) (renameCircles ε)) := by
  classical
  refine Canon.ClarkMorrisonWalker.DisorientedSurface.IsHomeomorphic.trans ?_
    ((Canon.ClarkMorrisonWalker.DisorientedSurface.isHomeomorphic_plainSurface_id
      (Canon.ClarkMorrisonWalker.DisorientedSmoothing.ofCircles U.Circle)).relabel _ _)
  refine ⟨Equiv.refl Empty, fun m => isEmptyElim m, ?_⟩
  refine (Multiset.map_map _ _ _).trans ((Multiset.map_map _ _ _).trans (Eq.trans ?_
    (Multiset.map_map _ _ _).symm))
  refine Multiset.map_congr rfl fun p _ => Canon.BarNatan.ComponentData.ext ?_ rfl rfl
  simp only [Function.comp_apply]
  refine (Finset.image_image).trans ((Finset.image_image).trans (Eq.trans ?_
    (Finset.image_image).symm))
  refine Finset.image_congr fun a _ => ?_
  rcases a with a | a | a <;> first | rfl | exact a.elim0

variable (X : OrientedTangleDiagram []) {hD : X.linkTangle.IsPlanar}

/-- The circles of a smoothing as those of the drawn state. -/
def stateRelabelling (hD : X.linkTangle.IsPlanar) (s : X.State) :
    Relabelling (DisorientedSmoothing.ofCircles (X.smoothing s).Loop).toOther
      (Canon.ClarkMorrisonWalker.DisorientedSmoothing.ofCircles
        (Canon.UnorientedVirtualTangleDiagram.stateSmoothing hD (X.stateSet s)).Circle) where
  circle := X.loopCircleEquiv hD s
  mark := @Equiv.equivOfIsEmpty _ _ ⟨Sum.elim PEmpty.elim PEmpty.elim⟩ _
  isSink_mark m := m.elim PEmpty.elim PEmpty.elim
  interval_mark x := x.1.elim PEmpty.elim PEmpty.elim

/-- Renaming forwards carries the circles to those of the drawn state. -/
theorem upperCylinder_comp_plainStateIso (s : X.State) :
    (otherClass (Canon.ClarkMorrisonWalker.DisorientedSurface.upperCylinder
        (plainRelabelling (X.smoothing s))) ≫ dottedMap (plainStateIso (R := R) (ω := ω) X hD s).hom :
      (_ : Canon.ClarkMorrisonWalker.DisorientedLocalCob
        (Canon.ClarkMorrisonWalker.dottedDisorientedRelations R ω)) ⟶ _) =
      otherClass (Canon.ClarkMorrisonWalker.DisorientedSurface.upperCylinder
        (stateRelabelling X hD s)) := by
  let α := plainRelabelling (X.smoothing s)
  let ρ := renameCircles (X.loopCircleEquiv hD s)
  have hρ : dottedMap (plainStateIso (R := R) (ω := ω) X hD s).hom =
      otherClass (Canon.ClarkMorrisonWalker.DisorientedSurface.upperCylinder ρ) := by
    refine (congrArg (fun z => dottedMap ((plainFunctor R ω).map z))
      (Canon.BarNatan.UndottedCob.changeRing_map_ofCobordism (Int.castRingHom R)
        (Canon.BarNatan.Cobordism.relabel (S := BarNatan.otherSmoothing (X.smoothing s))
          (T := Canon.UnorientedVirtualTangleDiagram.stateSmoothing hD (X.stateSet s))
          (X.loopCircleEquiv hD s) (OrientedTangleDiagram.matching_eq _ _))
        (Canon.BarNatan.UndottedCob.isUndotted_relabel _ _))).trans ?_
    refine (congrArg (fun z => dottedMap z)
      (Canon.ClarkMorrisonWalker.plainFunctor_map_ofCobordism _
        (Canon.BarNatan.UndottedCob.isUndotted_relabel _ _))).trans ?_
    exact congrArg otherClass (Quotient.sound (isHomeomorphic_plainSurface_relabel _ _))
  refine (congrArg (otherClass _ ≫ ·) hρ).trans ((ClarkMorrisonWalker.otherClass_comp _ _).trans
    (congrArg otherClass ?_))
  refine (Canon.ClarkMorrisonWalker.DottedDisorientedCobordism.comp_mk _ _).trans
    (Quotient.sound ?_)
  have h1 := ((Canon.ClarkMorrisonWalker.DisorientedSurface.isHomeomorphic_refl_relabel α).symm.relabel
    (Relabelling.refl _) ρ).trans
      (Canon.ClarkMorrisonWalker.DisorientedSurface.isHomeomorphic_relabel_relabel _ _ _ _ _)
  refine ((Canon.ClarkMorrisonWalker.DisorientedSurface.isHomeomorphic_refl _).stack h1).trans ?_
  refine (Canon.ClarkMorrisonWalker.DisorientedSurface.isHomeomorphic_relabel_stack_relabel
    _ _ (Relabelling.refl _) (α.trans (Relabelling.refl _)) (α.trans ρ)).trans ?_
  refine ((Canon.ClarkMorrisonWalker.DisorientedSurface.isHomeomorphic_refl_stack _).relabel
    _ _).trans ?_
  have hβ : ∀ a b : Relabelling (DisorientedSmoothing.ofCircles (X.smoothing s).Loop).toOther
      (Canon.ClarkMorrisonWalker.DisorientedSmoothing.ofCircles
        (Canon.UnorientedVirtualTangleDiagram.stateSmoothing hD (X.stateSet s)).Circle),
      a.circle = b.circle → a = b := by
    rintro ⟨a, a', _, _⟩ ⟨b, b', _, _⟩ (rfl : a = b)
    obtain rfl : a' = b' := Equiv.ext fun m => m.elim PEmpty.elim PEmpty.elim
    rfl
  rw [hβ (α.trans ρ) (stateRelabelling X hD s) (Equiv.ext fun _ => rfl)]
  exact Canon.ClarkMorrisonWalker.DisorientedSurface.isHomeomorphic_refl _

variable (κ : FormalComparison (D := X.toCode.1.toLinkDiagram X.toCode.2) (plainFunctor R ω) hD)

/-- Renaming the source of a composite. -/
theorem comp_eq_of_renamed_source {C : Type*} [Category C] {A A' P B : C} {lS : A' ⟶ A}
    {uS : A ⟶ A'} {lA : P ⟶ A} {uA : A ⟶ P} {p : P ⟶ A'} {k : A' ⟶ B} {x : A ⟶ B}
    (h₁ : lS ≫ uS = 𝟙 _) (h₂ : uA ≫ lA = 𝟙 _) (hu : uA ≫ p = uS) (h : lA ≫ x = p ≫ k) :
    lS ≫ x = k := by
  rw [← Category.id_comp x, ← h₂, Category.assoc, h, ← Category.assoc uA, hu, ← Category.assoc,
    h₁, Category.id_comp]

/-- Renaming the target of a composite. -/
theorem comp_eq_of_renamed_target {C : Type*} [Category C] {A A' P B M : C} {uS : A ⟶ A'}
    {uA : A ⟶ P} {p : P ⟶ A'} {q : A' ⟶ P} {k : B ⟶ A'} {l : B ⟶ M} {x : M ⟶ A}
    (hu : uA ≫ p = uS) (hq : q ≫ p = 𝟙 _) (h : l ≫ x ≫ uA = k ≫ q) :
    l ≫ x ≫ uS = k := by
  rw [← hu, ← Category.assoc x, ← Category.assoc l, h, Category.assoc, hq, Category.comp_id]

/-- **Forwards, the comparison is that of the drawn code.** -/
theorem homEquiv_stateComparisonIso_hom (s : X.State) :
    homEquivOfRelabellings R ω (stateRelabelling X hD s)
        (X.toCode.1.codeRelabelling X.toCode.2 (X.toCode.1.mem_stateFinset s))
        (stateComparisonIso X κ s).hom = dottedMap (κ.iso (X.stateSet s)).hom :=
  comp_eq_of_renamed_source (ClarkMorrisonWalker.otherClass_lower_upper _)
    (ClarkMorrisonWalker.otherClass_upper_lower _) (upperCylinder_comp_plainStateIso X s)
    ((homEquiv_stateComparisonHom X κ s).trans (Canon.ClarkMorrisonWalker.dottedMap_comp _ _))

/-- **Backwards, the comparison is that of the drawn code.** -/
theorem homEquiv_stateComparisonIso_inv (s : X.State) :
    homEquivOfRelabellings R ω
        (X.toCode.1.codeRelabelling X.toCode.2 (X.toCode.1.mem_stateFinset s))
        (stateRelabelling X hD s)
        (stateComparisonIso X κ s).inv = dottedMap (κ.iso (X.stateSet s)).inv :=
  (ClarkMorrisonWalker.homEquivOfRelabellings_apply _ _ _).trans <| comp_eq_of_renamed_target (upperCylinder_comp_plainStateIso X s)
    ((Canon.ClarkMorrisonWalker.dottedMap_comp _ _).symm.trans
      ((congrArg dottedMap (plainStateIso X hD s).inv_hom_id).trans
        ((Canon.ClarkMorrisonWalker.UndottedDisorientedCob.toDotted R ω).map_id _)))
    ((ClarkMorrisonWalker.homEquivOfRelabellings_apply _ _ _).symm.trans <|
      (homEquiv_stateComparisonInv X κ s).trans (Canon.ClarkMorrisonWalker.dottedMap_comp _ _))

/-- Every surface between relabelled smoothings is a relabelled one of this form. -/
theorem exists_surface_relabel {S T : DisorientedSmoothing}
    {S' T' : Canon.ClarkMorrisonWalker.DisorientedSmoothing}
    (α : Relabelling S.toOther S') (β : Relabelling T.toOther T')
    (f : Canon.ClarkMorrisonWalker.DisorientedSurface S' T') :
    ∃ Y : ClarkMorrisonWalker.DisorientedSurface S T,
      (Y.toOther.relabel α β).IsHomeomorphic f := by
  obtain ⟨c, hc⟩ := ClarkMorrisonWalker.toOtherCob_surjective
    (Canon.ClarkMorrisonWalker.DottedDisorientedCobordism.mk (f.relabel α.symm β.symm))
  obtain ⟨Y, rfl⟩ := c.exists_mk_eq
  rw [ClarkMorrisonWalker.toOtherCob_mk] at hc
  exact ⟨Y, ((Quotient.exact hc).relabel α β).trans
    ((Canon.ClarkMorrisonWalker.DisorientedSurface.isHomeomorphic_relabel_relabel f
      α.symm β.symm α β).trans
      (Canon.ClarkMorrisonWalker.DisorientedSurface.isHomeomorphic_relabel_of_eq f _ _
        (fun c => α.circle.apply_symm_apply c) (fun m => α.mark.apply_symm_apply m)
        (fun c => β.circle.apply_symm_apply c) fun m => β.mark.apply_symm_apply m))⟩

/-- A multiple of the class of a surface is read as that multiple of any surface of its shape. -/
theorem eq_smul_ofSurface_of_homEquiv {S T : DisorientedSmoothing}
    {S' T' : Canon.ClarkMorrisonWalker.UndottedDisorientedCob R ω}
    (α : Relabelling S.toOther S'.smoothing) (β : Relabelling T.toOther T'.smoothing)
    {x : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T} {z : S' ⟶ T'} {c : R}
    {f : Canon.ClarkMorrisonWalker.DisorientedSurface S'.smoothing T'.smoothing}
    (hf : f.IsUndotted) (hx : homEquivOfRelabellings R ω α β x = dottedMap z)
    (hz : z = c • Canon.ClarkMorrisonWalker.UndottedDisorientedCob.ofSurface f hf)
    {Y : ClarkMorrisonWalker.DisorientedSurface S T}
    (hY : (Y.toOther.relabel α β).IsHomeomorphic f) :
    x = c • DisCob.ofSurface Y := by
  refine (homEquivOfRelabellings R ω α β).injective (hx.trans (Eq.trans ?_
    (map_smul _ c _).symm))
  refine ((congrArg dottedMap hz).trans (Canon.ClarkMorrisonWalker.dottedMap_smul c _)).trans ?_
  refine congrArg (c • ·) (Eq.trans ?_
    (ClarkMorrisonWalker.homEquivOfRelabellings_ofSurface α β Y).symm)
  exact congrArg otherClass (Quotient.sound hY.symm)

end Export

end
