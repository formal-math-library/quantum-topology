/-
Split values along boundaries joined over rows.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.ForgetRows
import Canon.FusionFieldTheory.Proofs.Extension.RowHomotopy

/-!
# Split values along boundaries joined over rows

A homotopy which joins two boundaries over rows is a strict boundary on the cylinder, so split
values on the two rows of a curve cut at three times move along a chain of such homotopies,
keeping their middle 1-morphism and composing the two cells with isomorphisms of the rows.

## Main results

* `FusionFieldTheory.CircleValue.exists_rowPair_of_eqvGen`: **split values along joined
  boundaries.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model IsTarget)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Extension
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex joinRight lineIndex)
open MonoidalCategory (tensorRight)
open SSet.modelCategoryQuillen
open SimplexCategory (δ const)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.CircleValue

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌} {X : Local.Diagram 1}

variable {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model C))} {m : ℕ}
  {e a b : LabelBicat hM m} {u : levelPoint (pinned (labelCells (model C) m)) 0}

/-- The outer pins of two rows whose values have boundaries on both sides agree. -/
private theorem rowPair_ends {W : joinIndex ⋙ X ⟶ onLevels shiftLevels ⋙ model C}
    {κf κg : (X.obj (lineIndex m ⦋1⦌)) _⦋0⦌} {f : a ⟶ b} {g : b ⟶ a} {Fa : e ⟶ a} {F₁ : e ⟶ b}
    {V : Fa ≫ f ⟶ F₁} {V' : F₁ ≫ g ⟶ Fa} (hV : IsRowValue W u κf V)
    (hV' : IsRowValue W u κg V') :
    startOf f.edge = endOf g.edge ∧ endOf f.edge = startOf g.edge := by
  have hcol : ∀ {κ κ' : (X.obj (lineIndex m ⦋0⦌)) _⦋0⦌}
      {x x' : levelPoint (pinned (labelCells (model C) m)) 0}
      {E : levelPoint (pinned (labelCells (model C) m)) 1},
      IsBoundary W u κ x E → IsBoundary W u κ' x' E → x = x' := fun h h' ↦
    (degenerateColumn_zero _).symm.trans ((h.column 1).symm.trans
      ((h'.column 1).trans (degenerateColumn_zero _)))
  exact ⟨hcol hV.isBoundary.1 hV'.isBoundary.2, hcol hV.isBoundary.2 hV'.isBoundary.1⟩

variable {A A' : joinIndex ⋙ X ⟶ onLevels shiftLevels ⋙ model C}

/-- **Split values along joined boundaries.** Along a chain of boundaries joined over rows, split
values on the two rows of a curve cut at three times, equal at the outer two, at one end give
split values at the other, through the same middle 1-morphism and isomorphisms of the rows. -/
theorem exists_rowPair_of_eqvGen (h : Relation.EqvGen (IsJoinedOverRows p) A A')
    {φ φ' : forgetLast ⋙ X ⟶ model C}
    (hφ : A ≫ tailRestrict (model C) = Functor.whiskerRight joinRight X ≫ φ)
    (hφ' : A' ≫ tailRestrict (model C) = Functor.whiskerRight joinRight X ≫ φ')
    (hu : imageAt (pinnedι _) u = headValue ((unitVertices C p).app
      (Local.Index.mk m (cellIndex 0 0)) ≫ (model C).map (headCell m 0 0)) 0)
    (hue : markOf (pinnedMark _) u = e.mark)
    (κ : (X.obj (lineIndex m ⦋2⦌)) _⦋0⦌)
    (hout : cutsAt (const ⦋0⦌ ⦋2⦌ 0) κ = cutsAt (const ⦋0⦌ ⦋2⦌ 2) κ)
    {f : a ⟶ b} {g : b ⟶ a}
    (hf : mapPoint (pinnedι _) f.edge =
      (curveCells φ m 1 0).app (op ⦋0⦌) (cutsAt (δ (2 : Fin 3)) κ))
    (hg : mapPoint (pinnedι _) g.edge =
      (curveCells φ m 1 0).app (op ⦋0⦌) (cutsAt (δ (0 : Fin 3)) κ))
    {Fa : e ⟶ a} {F₁ : e ⟶ b} (hFa : DimensionTwo.DualPart.IsInvertible Fa) {R : a ⟶ b}
    {w : Fa ≫ R ≅ F₁} {cf : f ⟶ R} {cg : R ≫ g ⟶ 𝟙 a}
    (hVf : IsRowValue A u (cutsAt (δ (2 : Fin 3)) κ) (Fa ◁ cf ≫ w.hom))
    (hVg : IsRowValue A u (cutsAt (δ (0 : Fin 3)) κ)
      (w.inv ▷ g ≫ (α_ _ _ _).hom ≫ Fa ◁ cg ≫ (ρ_ Fa).hom)) :
    ∃ (f' : a ⟶ b) (g' : b ⟶ a) (Fa' : e ⟶ a) (F₁' : e ⟶ b) (w' : Fa' ≫ R ≅ F₁')
      (η₁ : f' ≅ f) (η₂ : g' ≅ g),
      DimensionTwo.DualPart.IsInvertible Fa' ∧
      mapPoint (pinnedι _) f'.edge =
        (curveCells φ' m 1 0).app (op ⦋0⦌) (cutsAt (δ (2 : Fin 3)) κ) ∧
      mapPoint (pinnedι _) g'.edge =
        (curveCells φ' m 1 0).app (op ⦋0⦌) (cutsAt (δ (0 : Fin 3)) κ) ∧
      startOf f'.edge = endOf g'.edge ∧ endOf f'.edge = startOf g'.edge ∧
      IsRowValue A' u (cutsAt (δ (2 : Fin 3)) κ) (Fa' ◁ (η₁.hom ≫ cf) ≫ w'.hom) ∧
      IsRowValue A' u (cutsAt (δ (0 : Fin 3)) κ)
        (w'.inv ▷ g' ≫ (α_ _ _ _).hom ≫ Fa' ◁ (R ◁ η₂.hom ≫ cg) ≫ (ρ_ Fa').hom) := by
  -- a property of two ordered boundaries with rows, proved in both orders at once
  let Moves (U : joinIndex ⋙ X ⟶ onLevels shiftLevels ⋙ model C) (ψ : forgetLast ⋙ X ⟶ model C)
      (U' : joinIndex ⋙ X ⟶ onLevels shiftLevels ⋙ model C) (ψ' : forgetLast ⋙ X ⟶ model C) :
      Prop :=
    ∀ {f : a ⟶ b} {g : b ⟶ a}, mapPoint (pinnedι _) f.edge =
        (curveCells ψ m 1 0).app (op ⦋0⦌) (cutsAt (δ (2 : Fin 3)) κ) →
      mapPoint (pinnedι _) g.edge =
        (curveCells ψ m 1 0).app (op ⦋0⦌) (cutsAt (δ (0 : Fin 3)) κ) →
    ∀ {Fa : e ⟶ a} {F₁ : e ⟶ b}, DimensionTwo.DualPart.IsInvertible Fa →
    ∀ {w : Fa ≫ R ≅ F₁} {cf : f ⟶ R} {cg : R ≫ g ⟶ 𝟙 a},
      IsRowValue U u (cutsAt (δ (2 : Fin 3)) κ) (Fa ◁ cf ≫ w.hom) →
      IsRowValue U u (cutsAt (δ (0 : Fin 3)) κ)
        (w.inv ▷ g ≫ (α_ _ _ _).hom ≫ Fa ◁ cg ≫ (ρ_ Fa).hom) →
    ∃ (f' : a ⟶ b) (g' : b ⟶ a) (Fa' : e ⟶ a) (F₁' : e ⟶ b) (w' : Fa' ≫ R ≅ F₁')
      (η₁ : f' ≅ f) (η₂ : g' ≅ g),
      DimensionTwo.DualPart.IsInvertible Fa' ∧
      mapPoint (pinnedι _) f'.edge =
        (curveCells ψ' m 1 0).app (op ⦋0⦌) (cutsAt (δ (2 : Fin 3)) κ) ∧
      mapPoint (pinnedι _) g'.edge =
        (curveCells ψ' m 1 0).app (op ⦋0⦌) (cutsAt (δ (0 : Fin 3)) κ) ∧
      startOf f'.edge = endOf g'.edge ∧ endOf f'.edge = startOf g'.edge ∧
      IsRowValue U' u (cutsAt (δ (2 : Fin 3)) κ) (Fa' ◁ (η₁.hom ≫ cf) ≫ w'.hom) ∧
      IsRowValue U' u (cutsAt (δ (0 : Fin 3)) κ)
        (w'.inv ▷ g' ≫ (α_ _ _ _).hom ≫ Fa' ◁ (R ◁ η₂.hom ≫ cg) ≫ (ρ_ Fa').hom)
  suffices key : Moves A φ A' φ' ∧ Moves A' φ' A φ from key.1 hf hg hFa hVf hVg
  clear hf hg hFa hVf hVg
  induction h generalizing φ φ' with
  | rel U U' h =>
    obtain ⟨Φ, H, h₀, h₁, hh, ht⟩ := h
    let j₀ : X ⟶ X ⋙ tensorRight (Δ[1] : SSet.{0}) := { app _ := SSet.ι₀ }
    let j₁ : X ⟶ X ⋙ tensorRight (Δ[1] : SSet.{0}) := { app _ := SSet.ι₁ }
    have hends : ∀ (j : X ⟶ X ⋙ tensorRight (Δ[1] : SSet.{0}))
        {V : joinIndex ⋙ X ⟶ onLevels shiftLevels ⋙ model C} {ψ : forgetLast ⋙ X ⟶ model C},
        (∀ d, j.app (joinIndex.obj d) ≫ H.app d = V.app d) →
        V ≫ tailRestrict (model C) = Functor.whiskerRight joinRight X ≫ ψ →
        ∀ d, j.app (forgetLast.obj d) ≫ Φ.app d = ψ.app d := by
      intro j V ψ hj hψ d
      refine NatTrans.congr_app (eq_of_whiskerRight_joinRight (φ' := ψ)
        (φ := Functor.whiskerLeft forgetLast j ≫ Φ) (Eq.trans ?_ hψ)) d
      refine NatTrans.ext (funext fun d ↦ Eq.symm ?_)
      refine (congrArg (· ≫ _) (hj d).symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (NatTrans.congr_app ht d)).trans ?_))
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Φ.app d) (j.naturality _).symm).trans
        (Category.assoc _ _ _))
    have hH := isStrictBoundary_of_eq Φ H (unitVertices C p) hh ht m
    have hφs : ∀ d, SSet.ι₀ ≫ Φ.app d = (![φ, φ'] 0).app d ∧
        SSet.ι₁ ≫ Φ.app d = (![φ, φ'] 1).app d :=
      fun d ↦ ⟨hends j₀ h₀ hφ d, hends j₁ h₁ hφ' d⟩
    have hWs : ∀ d, SSet.ι₀ ≫ H.app d = (![U, U'] 0).app d ∧
        SSet.ι₁ ≫ H.app d = (![U, U'] 1).app d := fun d ↦ ⟨h₀ d, h₁ d⟩
    exact ⟨fun hf hg _ _ hFa _ _ _ hVf hVg ↦
        exists_rowPair_homotopy hH hu hue hφs hWs κ hout 0 hf hg hFa hVf hVg,
      fun hf hg _ _ hFa _ _ _ hVf hVg ↦
        exists_rowPair_homotopy hH hu hue hφs hWs κ hout 1 hf hg hFa hVf hVg⟩
  | refl U =>
    obtain rfl : φ = φ' := eq_of_whiskerRight_joinRight (hφ.symm.trans hφ')
    have hrefl : Moves U φ U φ := by
      intro f g hf hg Fa F₁ hFa w cf cg hVf hVg
      obtain ⟨e₁, e₂⟩ := rowPair_ends hVf hVg
      exact ⟨f, g, Fa, F₁, w, Iso.refl _, Iso.refl _, hFa, hf, hg, e₁, e₂, by simpa using hVf,
        by simpa using hVg⟩
    exact ⟨hrefl, hrefl⟩
  | symm U U' _ ih => exact (ih hφ' hφ).symm
  | trans U V U' h₁ _ ih ih' =>
    obtain ⟨ψ, hψ⟩ := (π₀_mk_rows_of_eqvGen h₁).1.1 ⟨φ, hφ⟩
    have htrans : ∀ {U V U' φ ψ φ'}, Moves U φ V ψ → Moves V ψ U' φ' → Moves U φ U' φ' := by
      intro U V U' φ ψ φ' i₁ i₂ f g hf hg Fa F₁ hFa w cf cg hVf hVg
      obtain ⟨f', g', Fa', F₁', w', η₁, η₂, hFa', hf', hg', -, -, hVf', hVg'⟩ :=
        i₁ hf hg hFa hVf hVg
      obtain ⟨f'', g'', Fa'', F₁'', w'', θ₁, θ₂, hFa'', hf'', hg'', e₁, e₂, hVf'', hVg''⟩ :=
        i₂ hf' hg' hFa' hVf' hVg'
      refine ⟨f'', g'', Fa'', F₁'', w'', θ₁ ≪≫ η₁, θ₂ ≪≫ η₂, hFa'', hf'', hg'', e₁, e₂, ?_, ?_⟩
      · simpa using hVf''
      · simpa using hVg''
    exact ⟨htrans (ih hφ hψ).1 (ih' hψ hφ').1, htrans (ih' hψ hφ').2 (ih hφ hψ).2⟩

end FusionFieldTheory.CircleValue
