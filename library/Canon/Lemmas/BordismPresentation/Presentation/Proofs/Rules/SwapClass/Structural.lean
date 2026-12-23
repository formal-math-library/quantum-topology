/-
Structure cells without labelled points are carried.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.SwapClass.Carried

/-!
# Structure cells without labelled points

The units and counits of the unitors and two of the 2-unitors are classes of mapping cylinders in
the bordism bicategory, so their values are carried for the empty labelling.

## Main results

* `IsCarried.leftUnitorUnit`, `leftUnitorCounit`, `rightUnitorUnit`: units and counits.
* `IsCarried.leftUnit₂`, `middleUnit₂`: the left and middle 2-unitors.
-/

universe w v u₁ u x

open CategoryTheory Bicategory BordismB
open BordismB.BordismBicat (monoidalCells)
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace BordismPresentation.SwapClass

open Generation
open TwoBordism (Class)

variable {P : SymmetricMonoidalPresentation.{u}} {N : SymMonBicat.{w, v, u₁}}
  {φ₀ : P.Model (BordismBicat 1)} {φ : P.Model N} {A : Type x}

/-- A mapping cylinder whiskered by a bordism before it is a mapping cylinder. -/
theorem exists_whiskerLeft {X Y Z : Oriented.CobBicat 1} (f : X ⟶ Y) {g g' : Y ⟶ Z} (c : g ⟶ g')
    (h : ∃ q : CollarDiffeo (M := Y.as) (N := Z.as) g g', c = Class.ofDiffeo q) :
    ∃ q : CollarDiffeo (M := X.as) (N := Z.as) (f ≫ g) (f ≫ g'), f ◁ c = Class.ofDiffeo q := by
  obtain ⟨q, rfl⟩ := h
  refine ⟨glueDiffeo (CollarDiffeo.refl f) q, Eq.trans ?_ (Class.hglue_ofDiffeo _ q)⟩
  refine Eq.trans ?_ (congrArg (Class.hglue · _) (Class.ofDiffeo_refl _).symm)
  exact ((congrArg (· ≫ _) (id_whiskerRight f g)).trans (Category.id_comp _)).symm.trans
    (Oriented.CobBicat.whiskerRight_comp_whiskerLeft_eq (𝟙 f) _)

/-- Composites of mapping cylinders are mapping cylinders. -/
theorem exists_comp {X Y : Oriented.CobBicat 1} {f g h : X ⟶ Y} {c : f ⟶ g} {c' : g ⟶ h}
    (h₁ : ∃ q : CollarDiffeo (M := X.as) (N := Y.as) f g, c = Class.ofDiffeo q)
    (h₂ : ∃ q : CollarDiffeo (M := X.as) (N := Y.as) g h, c' = Class.ofDiffeo q) :
    ∃ q : CollarDiffeo (M := X.as) (N := Y.as) f h, c ≫ c' = Class.ofDiffeo q := by
  obtain ⟨q, rfl⟩ := h₁
  obtain ⟨r, rfl⟩ := h₂
  exact ⟨q.trans r, Class.vcomp_ofDiffeo q r⟩

/-- An inverse of a mapping cylinder is a mapping cylinder. -/
theorem exists_inv {X Y : (BordismBicat 1).carrier} {f g : X ⟶ Y} (e : f ≅ g)
    (h : ∃ q : CollarDiffeo (M := X.as) (N := Y.as) f g, e.hom = Class.ofDiffeo q) :
    ∃ q : CollarDiffeo (M := X.as) (N := Y.as) g f, e.inv = Class.ofDiffeo q :=
  h.elim fun q hq => ⟨q.symm, inv_eq_ofDiffeo e hq⟩

/-- A line class is a mapping cylinder. -/
theorem exists_of_isLineClass {n : ℕ} {M N : ClosedOrientedManifold n} {S T : BordismB M N}
    {L : S.carrier → M.carrier ⊕ N.carrier → Prop} {L' : T.carrier → M.carrier ⊕ N.carrier → Prop}
    {c : Class S T} (h : c.IsLineClass L L') : ∃ q : CollarDiffeo S T, c = Class.ofDiffeo q :=
  let ⟨_, hc, _⟩ := h
  let ⟨q, hq, _⟩ := exists_collarDiffeo_of_isMappingCylinder hc
  ⟨q, hq⟩

namespace IsCarried

/-- A symbol whose value is a mapping cylinder is carried for empty labels. -/
theorem of_none {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    (s : BinaryWord₂.Symbol P.gen₁ f g)
    (h : ∃ q : CollarDiffeo (valueBordism φ₀.obj φ₀.hom f) (valueBordism φ₀.obj φ₀.hom g),
      ((BordismBicat 1).evalSymbol₂ φ₀.obj φ₀.hom s).hom = Class.ofDiffeo q) :
    IsCarried (A := A) φ₀ f g (N.evalSymbol₂ φ.obj φ.hom s) (fun _ => none) fun _ => none := by
  obtain ⟨q, hq⟩ := h
  exact of_symbol (φ := φ) s (Θ := q) ⟨q.toDiffeomorph, q.preserves, q.inCollar, q.outCollar,
    fun _ => rfl, hq⟩ fun _ => rfl

variable (a b : FreeMonoidalCategory P.gen₀)

/-- The unit of the left unitor is carried. -/
theorem leftUnitorUnit :
    IsCarried (A := A) φ₀ (BinarySentence.id (FreeMonoidalCategory.unit.tensor a))
      ((BinarySentence.word (.symInv (.leftUnitor a))).comp (.word (.sym (.leftUnitor a))))
      (N.monoidal.tensorUnit.leftUnitor.unitAppIso (φ.word a)) (fun _ => none) fun _ => none :=
  of_none (φ := φ) (.unit (.leftUnitor a))
    (exists_of_isLineClass ((monoidalCells 1).leftUnitorUnit (φ₀.word a)).1)

/-- The counit of the left unitor is carried. -/
theorem leftUnitorCounit :
    IsCarried (A := A) φ₀
      ((BinarySentence.word (.sym (.leftUnitor a))).comp (.word (.symInv (.leftUnitor a))))
      (BinarySentence.id a) (N.monoidal.tensorUnit.leftUnitor.counitAppIso (φ.word a))
      (fun _ => none) fun _ => none :=
  of_none (φ := φ) (.counit (.leftUnitor a))
    (exists_of_isLineClass ((monoidalCells 1).leftUnitorUnit (φ₀.word a)).2)

/-- The unit of the inverse right unitor is carried. -/
theorem rightUnitorUnit :
    IsCarried (A := A) φ₀ (BinarySentence.id a)
      ((BinarySentence.word (.symInv (.rightUnitor a))).comp (.word (.sym (.rightUnitor a))))
      (N.monoidal.tensorUnit.rightUnitor.counitAppIso (φ.word a)).symm
      (fun _ => none) fun _ => none :=
  of_none (φ := φ) (.unit (.rightUnitor a))
    (exists_inv ((BordismBicat 1).monoidal.tensorUnit.rightUnitor.counitAppIso (φ₀.word a))
      (exists_of_isLineClass ((monoidalCells 1).rightUnitorUnit (φ₀.word a)).2))

/-- The left 2-unitor is carried. -/
theorem leftUnit₂ :
    IsCarried (A := A) φ₀ ((BinarySentence.word (.sym (.leftUnitor a))).tensor
      (BinarySentence.id b))
      ((BinarySentence.word (.sym (.leftUnitor (a.tensor b)))).comp
        (.word (.sym (.assoc .unit a b))))
      (N.monoidal.twoUnitors.leftApp (φ.word a) (φ.word b)).symm (fun _ => none) fun _ => none :=
  of_none (φ := φ) (.leftUnitor₂ a b)
    (exists_inv ((BordismBicat 1).monoidal.twoUnitors.leftApp (φ₀.word a) (φ₀.word b))
      (exists_of_isLineClass ((monoidalCells 1).twoUnitors (φ₀.word a) (φ₀.word b)).1))

/-- The middle 2-unitor is carried. -/
theorem middleUnit₂ :
    IsCarried (A := A) φ₀
      ((((BinarySentence.id a).tensor (.word (.sym (.leftUnitor b)))).comp
        (.word (.sym (.assoc a .unit b)))).comp
        ((BinarySentence.word (.sym (.rightUnitor a))).tensor (BinarySentence.id b)))
      (BinarySentence.id (a.tensor b)) (N.middleUnitorIso (φ.word a) (φ.word b))
      (fun _ => none) fun _ => none := by
  refine of_none (φ := φ) (.middleUnitor a b) ?_
  refine exists_comp (exists_whiskerLeft _ _ (exists_of_isLineClass
    ((monoidalCells 1).twoUnitors (φ₀.word a) (φ₀.word b)).2.1))
    (exists_comp ?_ (exists_comp ?_
      (exists_of_isLineClass ((monoidalCells 1).tensorId (φ₀.word a) (φ₀.word b)))))
  · obtain ⟨Θ, hΘ, -⟩ := (monoidalCells 1).tensorComp
      ((BordismBicat 1).rightUnitorInvApp (φ₀.word a))
      ((BordismBicat 1).monoidal.tensorUnit.rApp (φ₀.word a)) (𝟙 (φ₀.word b)) (𝟙 (φ₀.word b))
    obtain ⟨q, hq, -⟩ := exists_collarDiffeo_of_isMappingCylinder hΘ
    exact exists_inv _ ⟨q, hq⟩
  · obtain ⟨q, hq⟩ := exists_of_isLineClass
      ((monoidalCells 1).rightUnitorUnit (φ₀.word a)).2
    obtain ⟨Θ, hΘ, -⟩ := (monoidalCells 1).leftUnitor (𝟙 (φ₀.word b))
    obtain ⟨r, hr, -⟩ := exists_collarDiffeo_of_isMappingCylinder hΘ
    exact ⟨q.sum r, (congrArg₂ (tensorMap₂ (BordismBicat 1).monoidal.tensor) hq hr).trans
      (Class.sum_ofDiffeo q r)⟩

end IsCarried

end BordismPresentation.SwapClass
