/-
Homotopy final functors: cancellation and localisations.
-/
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Fibred
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Opposite
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Homotopy final functors and localisations

A functor is homotopy final when its categories of structured arrows have weakly contractible
nerves. If a composite and its first functor are homotopy final, so is the second. If the
functors from the objects over each object, along a functor `p`, to the slice over that object are
homotopy final, then so is `p`.

## Main results

* `FactorizationHomology.Bridge.isWeakEquivalence_structuredArrow_of_comp`
* `FactorizationHomology.Bridge.isWeakEquivalence_structuredArrow_of_slices`
-/

open CategoryTheory Limits Canon Opposite

namespace FactorizationHomology.Bridge

/-- A functor all whose values are terminal is homotopy final when its source has a weakly
contractible nerve. -/
theorem isWeakEquivalence_structuredArrow_const {A C : Type} [SmallCategory A] [SmallCategory C]
    (hA : IsWeakEquivalence (terminal.from (nerve A))) (c : C)
    (F : A ⥤ C) (hF : ∀ a, Nonempty (IsTerminal (F.obj a))) :
    IsWeakEquivalence (terminal.from (nerve (StructuredArrow c F))) := by
  have hu : ∀ {a : A} (f g : c ⟶ F.obj a), f = g := fun {a} f g ↦ (hF a).some.hom_ext f g
  have : (StructuredArrow.proj c F).Full :=
    ⟨fun f ↦ ⟨StructuredArrow.homMk f (hu _ _), rfl⟩⟩
  have : (StructuredArrow.proj c F).EssSurj :=
    ⟨fun a ↦ ⟨StructuredArrow.mk (Y := a) ((hF a).some.from c), ⟨Iso.refl _⟩⟩⟩
  have : (StructuredArrow.proj c F).IsEquivalence := { }
  exact isWeakEquivalence_terminalFrom_nerve_of_isEquivalence (StructuredArrow.proj c F) hA

/-- If a composite and its first functor are homotopy final, so is the second. -/
theorem isWeakEquivalence_structuredArrow_of_comp {A B C : Type} [SmallCategory A]
    [SmallCategory B] [SmallCategory C] (Φ : A ⥤ B) (Ψ : B ⥤ C)
    (hΦ : ∀ b, IsWeakEquivalence (terminal.from (nerve (StructuredArrow b Φ)))) (c : C)
    (hΦΨ : IsWeakEquivalence (terminal.from (nerve (StructuredArrow c (Φ ⋙ Ψ))))) :
    IsWeakEquivalence (terminal.from (nerve (StructuredArrow c Ψ))) := by
  let P := StructuredArrow.pre c Φ Ψ
  have hP : IsWeakEquivalence (nerveMap P) := isWeakEquivalence_nerveMap_of_final P fun x ↦ by
    let E : StructuredArrow x P ⥤ StructuredArrow x.right Φ :=
      { obj := fun y ↦ StructuredArrow.mk (Y := y.right.right) y.hom.right
        map := fun f ↦ StructuredArrow.homMk f.right.right
          (congrArg (fun g ↦ g.right) (StructuredArrow.w f)) }
    let E' : StructuredArrow x.right Φ ⥤ StructuredArrow x P :=
      { obj := fun z ↦ StructuredArrow.mk
          (Y := (StructuredArrow.mk (Y := z.right) (x.hom ≫ Ψ.map z.hom) :
            StructuredArrow c (Φ ⋙ Ψ)))
          (StructuredArrow.homMk (z.hom : x.right ⟶ Φ.obj z.right) rfl)
        map := fun f ↦ StructuredArrow.homMk (StructuredArrow.homMk f.right (by
          show (x.hom ≫ Ψ.map _) ≫ Ψ.map (Φ.map f.right) = x.hom ≫ Ψ.map _
          rw [Category.assoc, ← Ψ.map_comp, StructuredArrow.w f]))
          (StructuredArrow.hom_ext _ _ (StructuredArrow.w f)) }
    have h₁ : HasNatTrans (E ⋙ E') (𝟭 _) :=
      ⟨{ app := fun y ↦ StructuredArrow.homMk (StructuredArrow.homMk (𝟙 y.right.right) (by
          show (x.hom ≫ Ψ.map y.hom.right) ≫ Ψ.map (Φ.map (𝟙 _)) = y.right.hom
          rw [Φ.map_id]
          exact ((congrArg (_ ≫ ·) (Ψ.map_id _)).trans (Category.comp_id _)).trans
            (StructuredArrow.w y.hom)))
          (StructuredArrow.hom_ext _ _ (by
            show y.hom.right ≫ Φ.map (𝟙 _) = y.hom.right
            exact (congrArg (_ ≫ ·) (Φ.map_id _)).trans (Category.comp_id _)))
         naturality := fun y y' f ↦ StructuredArrow.hom_ext _ _ (StructuredArrow.hom_ext _ _
          ((Category.comp_id _).trans (Category.id_comp _).symm)) }⟩
    have h₂ : HasNatTrans (E' ⋙ E) (𝟭 _) :=
      ⟨{ app := fun z ↦ StructuredArrow.homMk (𝟙 z.right)
            ((congrArg (_ ≫ ·) (Φ.map_id _)).trans (Category.comp_id _))
         naturality := fun z z' f ↦ StructuredArrow.hom_ext _ _
          ((Category.comp_id _).trans (Category.id_comp _).symm) }⟩
    have := (isWeakEquivalence_nerveMap_of_eqvGen E E' (.rel _ _ h₁) (.rel _ _ h₂)).comp
        (hΦ x.right)
    rwa [terminal.comp_from] at this
  exact hP.comp_iff_right.1 (by rwa [terminal.comp_from])

/-- If the functors to the slices from the objects over each object along `p` are homotopy final,
so is `p`. -/
theorem isWeakEquivalence_structuredArrow_of_slices {T B : Type} [SmallCategory T]
    [SmallCategory B] (p : T ⥤ B)
    (hp : ∀ (b : B) (l : Over b),
      IsWeakEquivalence (terminal.from (nerve (StructuredArrow l (CostructuredArrow.toOver p b)))))
    (d : B) : IsWeakEquivalence (terminal.from (nerve (StructuredArrow d p))) := by
  let F : StructuredArrow d p ⥤ Under d :=
    { obj := fun x ↦ Under.mk x.hom
      map := fun f ↦ Under.homMk (p.map f.right) (StructuredArrow.w f) }
  have hF : ∀ u : (Under d)ᵒᵖ,
      IsWeakEquivalence (terminal.from (nerve (StructuredArrow u F.op))) := by
    intro u
    let v : Under d := u.unop
    let l : Over v.right := Over.mk v.hom
    let P := StructuredArrow l (CostructuredArrow.toOver p v.right)
    let R : StructuredArrow u F.op ⥤ Pᵒᵖ :=
      { obj := fun x ↦ op (StructuredArrow.mk
          (Y := (CostructuredArrow.mk x.hom.unop.right : CostructuredArrow p v.right))
          (Over.homMk x.right.unop.hom (Under.w x.hom.unop)))
        map := fun {x y} f ↦ (StructuredArrow.homMk
          (CostructuredArrow.homMk f.right.unop.right
            (congrArg (fun g ↦ g.unop.right) (StructuredArrow.w f)))
          (Over.OverMorphism.ext (StructuredArrow.w f.right.unop))).op }
    let L : Pᵒᵖ ⥤ StructuredArrow u F.op :=
      { obj := fun z ↦ StructuredArrow.mk
          (Y := op (StructuredArrow.mk (Y := z.unop.right.left) z.unop.hom.left :
            StructuredArrow d p))
          (Under.homMk z.unop.right.hom (Over.w z.unop.hom)).op
        map := fun {z z'} f ↦ StructuredArrow.homMk
          (StructuredArrow.homMk f.unop.right.left
            (congrArg (fun g ↦ g.left) (StructuredArrow.w f.unop))).op
          (Quiver.Hom.unop_inj (Under.UnderMorphism.ext (by
            show p.map f.unop.right.left ≫ z.unop.right.hom = z'.unop.right.hom
            exact CostructuredArrow.w f.unop.right))) }
    have h₁ : HasNatTrans (R ⋙ L) (𝟭 _) :=
      ⟨{ app := fun x ↦ 𝟙 x
         naturality := fun _ _ f ↦ (Category.comp_id _).trans (Category.id_comp f).symm }⟩
    have h₂ : HasNatTrans (L ⋙ R) (𝟭 _) :=
      ⟨{ app := fun z ↦ 𝟙 z
         naturality := fun _ _ f ↦ (Category.comp_id _).trans (Category.id_comp f).symm }⟩
    have := (isWeakEquivalence_nerveMap_of_eqvGen R L (.rel _ _ h₁) (.rel _ _ h₂)).comp
      (isWeakEquivalence_terminalFrom_nerve_op (hp v.right l))
    rwa [terminal.comp_from] at this
  have hU : IsWeakEquivalence (terminal.from (nerve (Under d))) :=
    isWeakEquivalence_terminalFrom_nerve_of_eqvGen (Under.mk (𝟙 d))
      (.symm _ _ (.rel _ _ ⟨{
        app := fun x ↦ Under.homMk x.hom (Category.id_comp _)
        naturality := fun x y f ↦ Under.UnderMorphism.ext
          ((Category.id_comp _).trans (Under.w f).symm) }⟩))
  have := isWeakEquivalence_terminalFrom_nerve_op
    (isWeakEquivalence_terminalFrom_nerve_of_final F.op hF
      (isWeakEquivalence_terminalFrom_nerve_op hU))
  exact isWeakEquivalence_terminalFrom_nerve_of_isEquivalence
    (opOp (StructuredArrow d p)) this

end FactorizationHomology.Bridge
