/-
The cells at the arc of the selected cap as conjugates.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.ArcRowValue
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SelectedArc
import Canon.FusionFieldTheory.Proofs.Extension.RowConjugates

/-!
# The cells at the arc of the selected cap

In a diagram under the curves the cut circle of the selected boundary is a row cut in two, whose
long part is the arc of the square of the cap. So where shifted cells have the theory of curves as
outer faces, a cell read from the value on that arc is, after the bracket of the short edges of
the selected boundary, a cell over a conjugate, as soon as strong arrows carry the values on the
two halves to two composable triangles.

## Main results

* `FusionFieldTheory.TwoDim.curveCells_topCurve`, `arcCurve_topCut`: the row and its long part.
* `FusionFieldTheory.TwoDim.exists_selectedConjugates`: **the cells at the arc as conjugates.**
* `FusionFieldTheory.TwoDim.exists_selectedClass`: **the class at the arc over a conjugate.**
-/

open CategoryTheory Simplicial Opposite Canon.Bordism
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge (pinned pinnedι mapPoint levelPoint)
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast directionSimplices)
open CobordismGeneral.Values (planeCapBoundary)
open FusionFieldTheory.Codiagonal (joinIndex joinRight lineIndex lineMap onLevels shiftLevels)
open FusionFieldTheory.CircleValue (curves headRestrict tailRestrict pointFrom rowBack rowLine
    arcCurve)
open FusionFieldTheory.Extension (IsRowValue curveCells cutsAt headValue isStrictBoundary_of_eq)
open FusionFieldTheory.RotationSphere
open FusionFieldTheory.BicatCoslice (IsStrong homMk)
open Canon (mapSpace)
open scoped Bicategory

universe w₂ v₂ u₂

noncomputable section

namespace FusionFieldTheory.TwoDim

set_option backward.isDefEq.respectTransparency false

/-- An arrow into `c` with free end `b` is one from `b`. -/
theorem exists_sourceIncl_eq {Y : SimplicialObject SSet.{0}} {b c : (Y _⦋0⦌) _⦋0⦌}
    (x : (arrowsInto Y c) _⦋0⦌) (hb : (hoPullback.snd _ _).app (op ⦋0⦌) x = b) :
    ∃ r : (HigherCat.mapSpace Y b c) _⦋0⦌, (sourceIncl Y c b).app (op ⦋0⦌) r = x := by
  let xc : Δ[0] ⟶ arrowsInto Y c := SSet.const x
  have hs : xc ≫ hoPullback.snd _ _ = SSet.const b := by
    rw [SSet.const_comp]
    exact congrArg SSet.const hb
  refine ⟨SSet.yonedaEquiv (hoPullback.mk (xc ≫ hoPullback.fst _ _) (𝟙 Δ[0])
    (xc ≫ hoPullback.path _ _) ?_ ?_), ?_⟩
  · rw [Category.assoc, Category.assoc]
    exact congrArg (xc ≫ ·) (hoPullback.condition₀ _ _)
  · rw [Category.assoc, ← hoPullback.condition₁, Category.id_comp, reassoc_of% hs]
    ext : 1 <;> simp [SSet.comp_const]
  · have : SSet.yonedaEquiv.symm x = xc := SSet.yonedaEquiv_symm_zero x
    refine SSet.yonedaEquiv.symm.injective ?_
    rw [yonedaEquiv_symm_app, Equiv.symm_apply_apply, this]
    refine hoPullback.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, sourceIncl_fst, hoPullback.mk_fst]
    · rw [Category.assoc, sourceIncl_snd, SSet.comp_const, hs]
    · rw [Category.assoc, sourceIncl_path, hoPullback.mk_path]

variable {F : Local.Diagram 1} (q : curves ⟶ F)

/-- The cut circle of the selected boundary, as a row cut in two of the diagram. -/
def topCurve (s : directionSimplices _⦋0⦌) : (F.obj (lineIndex 1 ⦋2⦌)) _⦋0⦌ :=
  (curves.map (rowBack 1 2) ≫ q.app _).app (op ⦋0⦌) (topArcs s)

/-- Its long part is the arc of the square of the cap. -/
theorem arcCurve_topCut (s : directionSimplices _⦋0⦌) :
    (arcCurve q).app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare s)) =
      cutsAt (SimplexCategory.δ (1 : Fin 3)) (topCurve q s) := by
  have e : forgetLast.map (Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
      ((SimplexCategory.δ (1 : Fin 3), 𝟙 ⦋0⦌) :
        ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋2⦌, ⦋0⦌)))) ≫ rowBack 1 1 =
      rowBack 1 2 ≫ lineMap 1 (SimplexCategory.δ (1 : Fin 3)) := by
    refine Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
    fin_cases i
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ by fin_cases j <;> rfl))
  have key : curves.map (forgetLast.map (Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
      ((SimplexCategory.δ (1 : Fin 3), 𝟙 ⦋0⦌) :
        ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋2⦌, ⦋0⦌))))) ≫
          curves.map (rowBack 1 1) ≫ q.app _ =
      (curves.map (rowBack 1 2) ≫ q.app _) ≫ F.map (lineMap 1 (SimplexCategory.δ (1 : Fin 3))) := by
    rw [← Category.assoc, ← curves.map_comp, e, curves.map_comp, Category.assoc, q.naturality,
      ← Category.assoc]
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app key (op ⦋0⦌)) (topArcs s))
  exact congrArg ((curves.map (rowBack 1 1) ≫ q.app _).app (op ⦋0⦌)) (topArcs_long s)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌}
  {g : planeRegular.toDiagram ⟶ model C}
  (hcut : planeInclusion ≫ g =
    Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫ strictHom u)
  {φ : forgetLast ⋙ F ⟶ model C} (hφ : Functor.whiskerLeft forgetLast q ≫ φ = strictHom u)
  (s : directionSimplices _⦋0⦌)

include hcut hφ in
/-- The theory of curves at it is the top of the selected boundary. -/
theorem curveCells_topCurve :
    (curveCells φ 1 2 0).app (op ⦋0⦌) (topCurve q s) =
      boundaryTop ((mapSpace.precomp (planeCapBoundary s) (model C)).app (op ⦋0⦌)
        (mapSpace.ofHom g)) := by
  refine Eq.trans ?_ (boundaryTop_eq_topArcs hcut s).symm
  have e : rowBack 1 2 ≫ Extension.lineCell 1 2 0 = 𝟙 _ := CircleValue.rowBack_rowLine 1 2
  have key : curves.map (rowBack 1 2) ≫ q.app _ ≫ curveCells φ 1 2 0 =
      (strictHom u).app (Local.Index.mk 1 (cellIndex 2 0)) := by
    rw [← hφ, ← Category.assoc, NatTrans.comp_app, Functor.whiskerLeft_app, ← Category.assoc,
      Category.assoc (curves.map _), ← q.naturality, ← Category.assoc (curves.map _),
      ← curves.map_comp, e, curves.map_id]
    exact congrArg (· ≫ _) (Category.id_comp _)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app key (op ⦋0⦌)) (topArcs s)

variable (hC : IsSymmetricMonoidalComplete C)
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ model C}
  {z : (Functor.const _).obj (MonoidalCategoryStruct.tensorUnit SSet.{0}) ⟶ onLevels
      Codiagonal.colLevels ⋙ model C}
  (hW : W ≫ headRestrict (model C) = pointFrom _ ≫ z)
  (hWt : W ≫ tailRestrict (model C) = Functor.whiskerRight joinRight F ≫ φ)
  {B : Type u₂} [Bicategory.{w₂, v₂} B]

include hcut hφ hW hWt in
/-- **The cells at the arc of the cap as conjugates.** -/
theorem exists_selectedConjugates {L : levelPoint (pinned (diagramCells (model C))) 2}
    (hL : mapPoint (pinnedι _) L = boundaryTop ((mapSpace.precomp (planeCapBoundary s)
      (model C)).app (op ⦋0⦌) (mapSpace.ofHom g)))
    {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
    (Φ : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel ⥤ᵖ B)
    {f₁ : a ⟶ b} {f₂ : b ⟶ a} {l : a ⟶ a}
    (h₁ : f₁.edge = edgeOf (pinned (diagramCells (model C))) L 0 1)
    (h₂ : f₂.edge = edgeOf (pinned (diagramCells (model C))) L 1 2)
    (hl : l.edge = edgeOf (pinned (diagramCells (model C))) L 0 2)
    {p₀ : levelPoint (pinned (diagramCells (model C))) 0}
    (hp₀ : imageAt (pinnedι _) p₀ = headValue (z.app (Local.Index.mk 1 (cellIndex 0 0)) ≫
      (model C).map (CircleValue.headCell 1 0 0)) 0)
    {Fa : a ⟶ a} {F₁ : a ⟶ b} (ι : 𝟙 a ≅ Fa) {Vf : Fa ≫ f₁ ⟶ F₁} {Vg : F₁ ≫ f₂ ⟶ Fa}
    (hVf : IsRowValue W p₀ (cutsAt (SimplexCategory.δ (2 : Fin 3)) (topCurve q s)) Vf)
    (hVg : IsRowValue W p₀ (cutsAt (SimplexCategory.δ (0 : Fin 3)) (topCurve q s)) Vg)
    {p p' : B} {G : Φ.obj a ⟶ p} {G₁ : Φ.obj a ⟶ p'} {c : p ⟶ p'} {c' : p' ⟶ p}
    (β : G ≫ c ⟶ G₁) (δ' : G₁ ≫ c' ⟶ G)
    {k₀ k₂ : (BicatCoslice.map Φ rfl).obj ⟨a, Fa⟩ ⟶ ⟨p, G⟩} (hk₀ : IsStrong k₀)
    (hk₂ : IsStrong k₂) {k₁ : (BicatCoslice.map Φ rfl).obj ⟨b, F₁⟩ ⟶ ⟨p', G₁⟩}
    (hk₁ : IsStrong k₁)
    (hs₁ : (BicatCoslice.map Φ rfl).map (homMk (X := ⟨a, Fa⟩) (Y := ⟨b, F₁⟩) f₁ Vf) ≫ k₁ =
      k₀ ≫ homMk (X := ⟨p, G⟩) (Y := ⟨p', G₁⟩) c β)
    (hs₂ : (BicatCoslice.map Φ rfl).map (homMk (X := ⟨b, F₁⟩) (Y := ⟨a, Fa⟩) f₂ Vg) ≫ k₂ =
      k₁ ≫ homMk (X := ⟨p', G₁⟩) (Y := ⟨p, G⟩) c' δ')
    (K : c ≫ c' ⟶ 𝟙 p) (hK : G ◁ K ≫ (ρ_ G).hom = (α_ _ _ _).inv ≫ β ▷ c' ≫ δ') :
    ∃ (e₀ : Bicategory.Equivalence (Φ.obj a) p) (e₁ : Bicategory.Equivalence (Φ.obj b) p')
      (j₁ : Φ.map f₁ ≅ (e₀.hom ≫ c) ≫ e₁.inv) (j₂ : Φ.map f₂ ≅ e₁.hom ≫ c' ≫ e₀.inv),
      (∀ {d : levelPoint (pinned (diagramCells (model C))) 1} (hd : Fa.edge = d)
        (v : (⟨edgeOf (pinned (diagramCells (model C))) L 0 2⟩ : HoPoint
          ((isMarked_label (Local.isSymmetricMonoidalComplete_curry_model hC)
            oneLabel).isPinned.segal 1)) ⟶ ⟨d⟩)
        {Vl : Fa ≫ l ⟶ Fa},
        IsRowValue W p₀
          ((arcCurve q).app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare s))) Vl →
        v = eqToHom (congrArg HoPoint.mk hl.symm) ≫
            (show l.point ⟶ Fa.point from (λ_ l).inv ≫ ι.hom ▷ l ≫ Vl) ≫
            eqToHom (congrArg HoPoint.mk hd) →
        ∃ (g' : a ⟶ a) (ψ : f₁ ≫ f₂ ⟶ g')
          (o : g'.point ⟶ (⟨d⟩ : HoPoint ((isMarked_label
            (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel).isPinned.segal 1)))
          (t : Φ.map g' ≅ e₀.hom ≫ 𝟙 p ≫ e₀.inv),
          IsIso o ∧
          v = bracket (i := 0) (j := 1) (k := 2) (f := f₁) (g := f₂) (by decide) (by decide)
              (eqToHom (congrArg HoPoint.mk h₁.symm)) (eqToHom (congrArg HoPoint.mk h₂.symm)) ≫
            (show (f₁ ≫ f₂).point ⟶ g'.point from ψ) ≫ o ∧
          Φ.map₂ ψ ≫ t.hom =
            (conjugateMapCompIso Φ e₀ e₁ j₁ j₂).hom ≫ e₀.hom ◁ (K ▷ e₀.inv)) ∧
      ∀ {X : p ⟶ p'} (γ : G ≫ X ≅ G₁) {β₀ : c ⟶ X} {δ₀ : X ≫ c' ⟶ 𝟙 p},
        G ◁ β₀ ≫ γ.hom = β → G ◁ δ₀ ≫ (ρ_ G).hom = (α_ _ _ _).inv ≫ γ.hom ▷ c' ≫ δ' →
        BicatCoslice.HasConjugateHalves Φ e₀ e₁ j₁ j₂ Vf Vg β₀ δ₀ := by
  obtain ⟨e₀, e₁, j₁, j₂, hv, hhalf⟩ := Extension.exists_conjugates_of_rowValues Φ
    (isStrictBoundary_of_eq φ W z hW hWt 1) hp₀ (hL.trans (curveCells_topCurve q hcut hφ s).symm)
    h₁.symm h₂.symm hl.symm ι hVf hVg β δ' hk₀ hk₂ hk₁ hs₁ hs₂ K hK
  exact ⟨e₀, e₁, j₁, j₂, fun hd v Vl hVl h ↦ hv (arcCurve_topCut q s ▸ hVl) hd v h, hhalf⟩

include hcut hφ hW hWt in
/-- **The class at the arc of the cap over a conjugate.** Where the class of an arrow out of the
long edge of the selected boundary is read from the value on its arc through a cell from the
identity, it is, after the bracket of the short edges, over the conjugate of `K`. -/
theorem exists_selectedClass {L : levelPoint (pinned (diagramCells (model C))) 2}
    (hL : mapPoint (pinnedι _) L = boundaryTop ((mapSpace.precomp (planeCapBoundary s)
      (model C)).app (op ⦋0⦌) (mapSpace.ofHom g)))
    {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
    (Φ : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel ⥤ᵖ B)
    {f₁ : a ⟶ b} {f₂ : b ⟶ a} {l : a ⟶ a}
    (h₁ : f₁.edge = edgeOf (pinned (diagramCells (model C))) L 0 1)
    (h₂ : f₂.edge = edgeOf (pinned (diagramCells (model C))) L 1 2)
    (hl : l.edge = edgeOf (pinned (diagramCells (model C))) L 0 2)
    {p₀ : levelPoint (pinned (diagramCells (model C))) 0}
    (hp₀ : imageAt (pinnedι _) p₀ = headValue (z.app (Local.Index.mk 1 (cellIndex 0 0)) ≫
      (model C).map (CircleValue.headCell 1 0 0)) 0)
    {d : levelPoint (pinned (diagramCells (model C))) 1} {Fa : a ⟶ a} (hd : Fa.edge = d)
    {V : Fa ≫ l ⟶ Fa}
    (hV : IsRowValue W p₀ ((arcCurve q).app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare s))) V)
    {x : (arrowsInto (pinned (diagramCells (model C)) _⦋1⦌) d) _⦋0⦌}
    (hxb : (hoPullback.snd _ _).app (op ⦋0⦌) x = edgeOf (pinned (diagramCells (model C))) L 0 2)
    (hcl : ∀ r : (HigherCat.mapSpace (pinned (diagramCells (model C)) _⦋1⦌) l.edge d) _⦋0⦌,
      (sourceIncl (pinned (diagramCells (model C)) _⦋1⦌) d l.edge).app (op ⦋0⦌) r = x →
      ∀ v : l ⟶ Fa, HoPoint.arrow v = ⟨l.edge, d, SSet.π₀.mk r⟩ →
        ∃ ι : 𝟙 a ≅ Fa, v = (λ_ l).inv ≫ ι.hom ▷ l ≫ V)
    {F₁ : a ⟶ b} {Vf : Fa ≫ f₁ ⟶ F₁} {Vg : F₁ ≫ f₂ ⟶ Fa}
    (hVf : IsRowValue W p₀ (cutsAt (SimplexCategory.δ (2 : Fin 3)) (topCurve q s)) Vf)
    (hVg : IsRowValue W p₀ (cutsAt (SimplexCategory.δ (0 : Fin 3)) (topCurve q s)) Vg)
    {p p' : B} {G : Φ.obj a ⟶ p} {G₁ : Φ.obj a ⟶ p'} {c : p ⟶ p'} {c' : p' ⟶ p}
    (β : G ≫ c ⟶ G₁) (δ' : G₁ ≫ c' ⟶ G)
    {k₀ k₂ : (BicatCoslice.map Φ rfl).obj ⟨a, Fa⟩ ⟶ ⟨p, G⟩} (hk₀ : IsStrong k₀)
    (hk₂ : IsStrong k₂) {k₁ : (BicatCoslice.map Φ rfl).obj ⟨b, F₁⟩ ⟶ ⟨p', G₁⟩}
    (hk₁ : IsStrong k₁)
    (hs₁ : (BicatCoslice.map Φ rfl).map (homMk (X := ⟨a, Fa⟩) (Y := ⟨b, F₁⟩) f₁ Vf) ≫ k₁ =
      k₀ ≫ homMk (X := ⟨p, G⟩) (Y := ⟨p', G₁⟩) c β)
    (hs₂ : (BicatCoslice.map Φ rfl).map (homMk (X := ⟨b, F₁⟩) (Y := ⟨a, Fa⟩) f₂ Vg) ≫ k₂ =
      k₁ ≫ homMk (X := ⟨p', G₁⟩) (Y := ⟨p, G⟩) c' δ')
    (K : c ≫ c' ⟶ 𝟙 p) (hK : G ◁ K ≫ (ρ_ G).hom = (α_ _ _ _).inv ≫ β ▷ c' ≫ δ') :
    ∃ (e₀ : Bicategory.Equivalence (Φ.obj a) p) (e₁ : Bicategory.Equivalence (Φ.obj b) p')
      (j₁ : Φ.map f₁ ≅ (e₀.hom ≫ c) ≫ e₁.inv) (j₂ : Φ.map f₂ ≅ e₁.hom ≫ c' ≫ e₀.inv),
      (∀ r : (HigherCat.mapSpace (pinned (diagramCells (model C)) _⦋1⦌)
          (edgeOf (pinned (diagramCells (model C))) L 0 2) d) _⦋0⦌,
        (sourceIncl (pinned (diagramCells (model C)) _⦋1⦌) d _).app (op ⦋0⦌) r = x →
        ∀ v : (⟨edgeOf (pinned (diagramCells (model C))) L 0 2⟩ : HoPoint
            ((isMarked_label (Local.isSymmetricMonoidalComplete_curry_model hC)
              oneLabel).isPinned.segal 1)) ⟶ ⟨d⟩,
          HoPoint.arrow v =
              ⟨edgeOf (pinned (diagramCells (model C))) L 0 2, d, SSet.π₀.mk r⟩ →
          ∃ (g' : a ⟶ a) (ψ : f₁ ≫ f₂ ⟶ g')
            (o : g'.point ⟶ (⟨d⟩ : HoPoint ((isMarked_label
              (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel).isPinned.segal 1)))
            (t : Φ.map g' ≅ e₀.hom ≫ 𝟙 p ≫ e₀.inv),
            IsIso o ∧
            v = bracket (i := 0) (j := 1) (k := 2) (f := f₁) (g := f₂) (by decide) (by decide)
                (eqToHom (congrArg HoPoint.mk h₁.symm)) (eqToHom (congrArg HoPoint.mk h₂.symm)) ≫
              (show (f₁ ≫ f₂).point ⟶ g'.point from ψ) ≫ o ∧
            Φ.map₂ ψ ≫ t.hom =
              (conjugateMapCompIso Φ e₀ e₁ j₁ j₂).hom ≫ e₀.hom ◁ (K ▷ e₀.inv)) ∧
      ∀ {X : p ⟶ p'} (γ : G ≫ X ≅ G₁) {β₀ : c ⟶ X} {δ₀ : X ≫ c' ⟶ 𝟙 p},
        G ◁ β₀ ≫ γ.hom = β → G ◁ δ₀ ≫ (ρ_ G).hom = (α_ _ _ _).inv ≫ γ.hom ▷ c' ≫ δ' →
        BicatCoslice.HasConjugateHalves Φ e₀ e₁ j₁ j₂ Vf Vg β₀ δ₀ := by
  subst hd
  obtain ⟨le, hls, hlt⟩ := l
  obtain rfl : le = edgeOf (pinned (diagramCells (model C))) L 0 2 := hl
  obtain ⟨r₀, hr₀⟩ := exists_sourceIncl_eq x hxb
  obtain ⟨v₀, hv₀⟩ := HoPoint.exists_arrow_eq
    (hZ := (isMarked_label (Local.isSymmetricMonoidalComplete_curry_model hC)
      oneLabel).isPinned.segal 1)
    ⟨edgeOf (pinned (diagramCells (model C))) L 0 2, Fa.edge, SSet.π₀.mk r₀⟩
    (p := (⟨edgeOf (pinned (diagramCells (model C))) L 0 2, hls, hlt⟩ : a ⟶ a).point)
    (q := Fa.point) rfl rfl
  obtain ⟨ι, hι⟩ := hcl r₀ hr₀ v₀ hv₀
  obtain ⟨e₀, e₁, j₁, j₂, hv, hhalf⟩ := exists_selectedConjugates q hcut hφ s hC hW hWt hL Φ h₁ h₂
    (l := ⟨_, hls, hlt⟩) rfl hp₀ ι hVf hVg β δ' hk₀ hk₂ hk₁ hs₁ hs₂ K hK
  refine ⟨e₀, e₁, j₁, j₂, fun r hr v hva ↦ hv rfl v hV ?_, hhalf⟩
  obtain rfl : r = r₀ := sourceIncl_injective _ _ (hr.trans hr₀.symm)
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (HoPoint.arrow_injective (hva.trans hv₀.symm)).trans hι

end FusionFieldTheory.TwoDim
