import Canon.AlgebraicTopology.HomotopyColimit.Basic.Resolution
import Canon.HT.Witnesses.AlgebraicTopology.HomotopyColimit.Basic

universe u

open CategoryTheory Simplicial

namespace HT.Witnesses.AlgebraicTopology.HomotopyColimit.Basic

/-- The simplicial diagram over the constant simplicial category `S` of a functor
`F : S ⥤ Type`: its category of elements is (constantly) `∫ F`, with projection
`CategoryOfElements.π F`, a discrete opfibration. -/
def elementsDiagram {S : Type u} [SmallCategory S] (F : S ⥤ Type u) :
    SSet.SimplicialDiagram (constCat S) where
  elements := (SimplicialObject.const _).obj (Cat.of F.Elements)
  proj :=
    { app _ := (CategoryOfElements.π F).toCatHom
      naturality _ _ _ := rfl }
  lift_unique _ e j f :=
    ⟨⟨⟨j, F.map f e.2⟩, ⟨f, rfl⟩⟩, ⟨rfl, Category.comp_id f⟩, by
      rintro ⟨⟨j', y⟩, g⟩ ⟨h, hgf⟩
      have h' : j' = j := h
      subst h'
      have hgf' : g.1 = f := by
        refine Eq.trans ?_ hgf
        exact (Category.comp_id _).symm
      have hy : y = F.map f e.2 := by rw [← hgf']; exact g.2.symm
      subst hy
      congr 1
      exact Subtype.ext hgf'⟩

/-- The diagram `S⁰ → *` over the walking arrow: `X(0) = Bool`, `X(1) = PUnit`. -/
def collapseFunctor : Fin 2 ⥤ Type :=
  ComposableArrows.mk₁ (↾(fun _ : Bool ↦ PUnit.unit) : Bool ⟶ PUnit)

/-- The simplicial diagram `S⁰ → *` over the constant simplicial category `[1]`; its homotopy
colimit is the mapping cylinder of `S⁰ → *`. -/
def collapseDiagram : SSet.SimplicialDiagram (constCat (Fin 2)) :=
  elementsDiagram collapseFunctor

/-- The constant resolution of the walking arrow `[1]`: `Ĩ = [1]` in every degree, with the
identity map `Ĩ → [1]`. -/
def walkingArrowResolution : Resolution (Fin 2) where
  cat := constCat (Fin 2)
  π := 𝟙 _
  isWeakEquivalence i j := by
    have : CategoryOn.homSSetMap (𝟙 (constCat (Fin 2))) i j = 𝟙 _ := rfl
    rw [this]
    exact HomotopyColimitSanity.isWeakEquivalence_id _

end HT.Witnesses.AlgebraicTopology.HomotopyColimit.Basic

