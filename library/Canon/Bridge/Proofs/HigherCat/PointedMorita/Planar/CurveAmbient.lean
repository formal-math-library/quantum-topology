import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.ReversalNatural
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.CurveHomotopy

/-!
# Maps of curves and their homotopies commute with maps of ambients

A map of diagrams over finite pointed sets which keeps families of composite algebras commutes
with the maps of valid curves and with the homotopies of deleting visits.

## Main results

* `Canon.Planar.curveMap_ambient`, `Canon.Planar.deletesHomotopy_ambient`
* `Canon.Planar.straightHomotopy_ambient`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

noncomputable section

namespace Canon.Planar

open SymmetricMonoidalQuasicategory

variable {S S' : SymmetricMonoidalQuasicategory.{u}} {m : ℕ} {p p' : SegalGamma}
  {v v' : MultiSimplex (m + 1)} {q : SimplexCategory}
  (η : S.diagram ⟶ S'.diagram)

section System

variable {Φ₀ Φ₁ : (Over ((MultiSimplex.firstIndices m).obj v'))ᵒᵖ ⥤
    (Over ((MultiSimplex.firstIndices m).obj v))ᵒᵖ}
  (θ₀ : Φ₀ ⋙ (Over.forget _).op ⋙ levelIndex p m ⟶ (Over.forget _).op ⋙ levelIndex p' m)
  (θ₁ : Φ₁ ⋙ (Over.forget _).op ⋙ levelIndex p m ⟶ (Over.forget _).op ⋙ levelIndex p' m)
  (rl : v' (Fin.last m) ⟶ v (Fin.last m))
  (s : NerveSection (moritaProjection v q) ((S.gridDiagram m).obj p))

/-- Carrying along a system of lines commutes with a map of diagrams. -/
theorem systemFamily_push :
    systemFamily θ₀ rl (s.push ((gridDiagramMap S S' η m).app p)) =
      (systemFamily θ₀ rl s).push ((gridDiagramMap S S' η m).app p') :=
  NerveSection.ext (funext fun d ↦ funext fun _ ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app (η.naturality _) d) _).symm)

/-- The families of a homotopy of systems commute with a map of diagrams. -/
theorem homotopyFamily_push (α : Φ₀ ⟶ Φ₁)
    (h : Functor.whiskerRight α ((Over.forget _).op ⋙ levelIndex p m) ≫ θ₁ = θ₀) (c : q ⟶ ⦋1⦌) :
    homotopyFamily θ₀ θ₁ rl α h c (s.push ((gridDiagramMap S S' η m).app p)) =
      (homotopyFamily θ₀ θ₁ rl α h c s).push ((gridDiagramMap S S' η m).app p') :=
  NerveSection.ext (funext fun d ↦ funext fun _ ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app (η.naturality _) d) _).symm)

end System

variable (h : ∀ ⦃j : SegalGamma⦄ ⦃v : MultiSimplex (m + 1)⦄ ⦃q : SimplexCategory⦄
    (s : NerveSection (moritaProjection v q) ((S.gridDiagram m).obj j)),
      IsMoritaFamily (S.gridDiagram m) s →
        IsMoritaFamily (S'.gridDiagram m) (s.push ((gridDiagramMap S S' η m).app j)))
  {A : SimplexCategory} {C D : Curve p p' A} (hC : C.IsValid) (hD : D.IsValid)
  (r : v' ⟶ v) (y : Fin m) (a : v' y.castSucc ⟶ A)
  (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn m))
  (hgood' : HasGoodEnRelativeTensorProducts (S'.underlyingEn m))
  (hv : ∀ i : Fin m, (v' i.castSucc).len ≤ 1)

/-- The map of a curve commutes with a map of spaces of composite algebras. -/
theorem curveMap_ambient :
    (moritaSpaceMap (gridDiagramMap S S' η m) h).app (p, op v) ≫
        curveMap hC r y a hgood' hv =
      curveMap hC r y a hgood hv ≫
        (moritaSpaceMap (gridDiagramMap S S' η m) h).app (p', op v') :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext (systemFamily_push η _ _ x.1)

/-- The homotopy of a deletion commutes with a map of spaces of composite algebras. -/
theorem deletesHomotopy_ambient (P : Curve.Deletes D C) :
    (moritaSpaceMap (gridDiagramMap S S' η m) h).app (p, op v) ▷ SSet.stdSimplex.obj ⦋1⦌ ≫
        (deletesHomotopy hC hD r y a hgood' hv P).h =
      (deletesHomotopy hC hD r y a hgood hv P).h ≫
        (moritaSpaceMap (gridDiagramMap S S' η m) h).app (p', op v') :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext (homotopyFamily_push η _ _ _ x.1.1 _ _ _)

/-- The homotopy of the straight curve commutes with a map of spaces of composite algebras. -/
theorem straightHomotopy_ambient (φ : p ⟶ p') (a : v' y.castSucc ⟶ ⦋0⦌)
    (hr : ∀ u, (r y.castSucc).toOrderHom u = 0) :
    (moritaSpaceMap (gridDiagramMap S S' η m) h).app (p, op v) ▷ SSet.stdSimplex.obj ⦋1⦌ ≫
        (straightHomotopy φ r y hgood' hv a hr).h =
      (straightHomotopy φ r y hgood hv a hr).h ≫
        (moritaSpaceMap (gridDiagramMap S S' η m) h).app (p', op v') :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext (homotopyFamily_push η _ _ _ x.1.1 _ _ _)

end Canon.Planar
