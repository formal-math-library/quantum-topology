import Canon.CobordismLurie.HomotopyBicategory.Proofs.CompComparison

/-!
# Functors to the edges between two marks

A functor to the edges over two marks is an equivalence when, on points, it is an equivalence
followed by a map of Segal spaces which is bijective on classes of arrows and meets every
component of those edges.

## Main results

* `CobordismLurie.HomotopyBicategory.isEquivalence_of_comp_pointFunctor`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

namespace CobordismLurie.HomotopyBicategory

section Marked

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b : MarkedBicat h}
  {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z} (φ : Z ⟶ W _⦋1⦌)
  {C : Type*} [Category C] {F : C ⥤ MarkedArr h a b} (G : C ⥤ HoPoint hZ)

/-- A functor to the edges over two marks which on points is an equivalence followed by a map of
Segal spaces is an equivalence when this map is bijective on classes of arrows and meets every
component of those edges. -/
theorem isEquivalence_of_comp_pointFunctor [G.IsEquivalence]
    (i : F ⋙ pointFunctor a b ≅ G ⋙ HoPoint.map (hZ' := h.isPinned.segal 1) φ)
    (hbij : ∀ x y, Function.Bijective (SSet.mapπ₀ (mapSpace.map φ x y)))
    (hsurj : ∀ e : MarkedArr h a b, ∃ z : (Z _⦋0⦌) _⦋0⦌,
      SSet.π₀.mk ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) z) = SSet.π₀.mk e.edge) :
    F.IsEquivalence := by
  have : (pointFunctor a b).Faithful := ⟨fun e => e⟩
  have : (HoPoint.map (hZ := hZ) (hZ' := h.isPinned.segal 1) φ).Faithful :=
    ⟨fun {p q} _ _ e => (hbij p.point q.point).1 e⟩
  have : (HoPoint.map (hZ := hZ) (hZ' := h.isPinned.segal 1) φ).Full :=
    ⟨fun {p q} c => (hbij p.point q.point).2 c⟩
  have := Functor.Faithful.of_iso i.symm
  have := Functor.Full.of_iso i.symm
  exact
    { faithful := Functor.Faithful.of_comp F (pointFunctor a b)
      full := Functor.Full.of_comp_faithful F (pointFunctor a b)
      essSurj := ⟨fun e => by
        obtain ⟨z, hz⟩ := hsurj e
        obtain ⟨x, ⟨j⟩⟩ := Functor.EssSurj.mem_essImage (F := G) (⟨z⟩ : HoPoint hZ)
        obtain ⟨k⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := h.isPinned.segal 1)
          (p := (HoPoint.map (hZ := hZ) (hZ' := h.isPinned.segal 1) φ).obj ⟨z⟩) (q := e.point) hz
        exact ⟨x, ⟨isoOfCell (f := F.obj x) (g := e)
          (i.app x ≪≫ (HoPoint.map φ).mapIso j ≪≫ k)⟩⟩⟩ }

end Marked

end CobordismLurie.HomotopyBicategory
