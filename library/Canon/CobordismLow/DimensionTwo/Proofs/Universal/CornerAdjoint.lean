import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ConstantPins
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CapSerre
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerUnit

/-!
# The short edges of a unit square are adjoint

A square carrying a unit has pins of its triangle in which the short edges are adjoint.  The short
edges of any triangle in the component of that one, with constant pins at their ends, are conjugate
to those by the equivalences of the pins, and so adjoint up to an invertible 1-morphism between
the two outer ends.

## Main results

* `CobordismLow.DimensionTwo.DualPart.IsUnitSquare.exists_adjunction_valueArr`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open scoped Bicategory

namespace CategoryTheory.Bicategory

variable {B : Type*} [Bicategory B] {a m a₀ m₀ a₂ : B}

/-- An invertible 1-morphism is left adjoint to its inverse. -/
theorem nonempty_adjunction_of_iso_id {p : a ⟶ m} {p' : m ⟶ a} (i : 𝟙 a ≅ p ≫ p')
    (j : p' ≫ p ≅ 𝟙 m) : Nonempty (p ⊣ p') :=
  let E := Equivalence.mkOfAdjointifyCounit i j
  ⟨{ unit := E.unit.hom, counit := E.counit.hom, left_triangle := E.left_triangle_hom,
     right_triangle := E.right_triangle_hom }⟩

/-- Adjoint 1-morphisms written as conjugates of two others by equivalences make these adjoint,
the right one followed by an equivalence. -/
theorem nonempty_adjunction_of_conj {f : a ⟶ m} {g : m ⟶ a} (adj : f ⊣ g) {p : a ⟶ a₀}
    {p' : a₀ ⟶ a} {q : m ⟶ m₀} {q' : m₀ ⟶ m} {o' : a₂ ⟶ a}
    (i : 𝟙 a ≅ p ≫ p') (j : p' ≫ p ≅ 𝟙 a₀) (k : 𝟙 m ≅ q ≫ q') (l : q' ≫ q ≅ 𝟙 m₀)
    {f₀ : a₀ ⟶ m₀} {g₀ : m₀ ⟶ a₂} (e : f ≅ p ≫ f₀ ≫ q')
    (e' : g ≅ q ≫ g₀ ≫ o') :
    Nonempty (f₀ ⊣ g₀ ≫ o' ≫ p) := by
  obtain ⟨adjp⟩ := nonempty_adjunction_of_iso_id j.symm i.symm
  obtain ⟨adjq⟩ := nonempty_adjunction_of_iso_id k l
  have eL : p' ≫ f ≫ q ≅ f₀ :=
    whiskerLeftIso p' (whiskerRightIso e q ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso p (α_ _ _ _ ≪≫
      whiskerLeftIso f₀ l ≪≫ ρ_ f₀)) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso j f₀ ≪≫ λ_ f₀
  have eR : (q' ≫ g) ≫ p ≅ g₀ ≫ o' ≫ p :=
    whiskerRightIso (whiskerLeftIso q' e' ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso l (g₀ ≫ o') ≪≫
      λ_ (g₀ ≫ o')) p ≪≫ α_ _ _ _
  exact ⟨((adjp.comp (adj.comp adjq)).ofIsoLeft eL).ofIsoRight eR⟩

end CategoryTheory.Bicategory

namespace CobordismLow.DimensionTwo.DualPart

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}
  {hrows : ∀ a, IsSegalSpace (Y.obj a)}
  {hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}

/-- **The short edges of a unit square are adjoint**, and so are those of every triangle in the
component of its triangle: with constant pins at the ends, up to an invertible 1-morphism from the
last end to the first. -/
theorem IsUnitSquare.exists_adjunction_valueArr {U : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌} {z₀ z : levelPoint Y 2}
    (hU : IsUnitSquare hrows hcols U z₀) (hz₀ : SSet.π₀.mk z₀ = SSet.π₀.mk z)
    {x y t : levelPoint Y 0}
    (hs : startOf (edgeOf Y z 0 1) = x) (hm : endOf (edgeOf Y z 0 1) = y)
    (hm' : startOf (edgeOf Y z 1 2) = y) (ht : endOf (edgeOf Y z 1 2) = t) :
    ∃ e : valueObj hrows hcols t ⟶ valueObj hrows hcols x, IsInvertible e ∧
      Nonempty (valueArr hrows hcols (edgeOf Y z 0 1) hs hm ⊣
        valueArr hrows hcols (edgeOf Y z 1 2) hm' ht ≫ e) := by
  obtain ⟨L₀, _, _, _, a, m, f, g, α₀, β₀, _, adj, rfl, -, -, hα, hβ, -, -⟩ := hU
  let h := isMarked_pinned hrows hcols
  have := (hrows (op ⦋2⦌)).1 0
  let hK : IsSegalSpace (constSimplicialSpace ((Y _⦋2⦌) _⦋0⦌)) := isSegalSpace_const _
  obtain ⟨i₀⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hK)
    (p := ⟨mapPoint (pinnedι Y) L₀⟩) (q := ⟨z⟩) hz₀
  obtain ⟨L, -, -, -, hL, hLπ⟩ :=
    exists_pinned_transport hrows hcols L₀ (HoPoint.arrow i₀.hom) rfl
  replace hL : mapPoint (pinnedι Y) L = z := hL
  have hLz : mapPoint (pinnedι Y) L = mapPoint (pinnedι Y) (pinAt z) :=
    hL.trans (mapPoint_pinnedι_pinAt z).symm
  have side : ∀ u v : Fin 3, Nonempty ((⟨edgeOf (pinned Y) L u v⟩ : HoPoint (h.isPinned.segal 1))
      ≅ ⟨edgeOf (pinned Y) L₀ u v⟩) := fun u v =>
    HoPoint.nonempty_iso_of_π₀_eq (IsMarked.π₀_levelMap_eq _ hLπ)
  let α : h.isPinned.Cell (edgeOf (pinned Y) L 0 1) f.edge :=
    ((side 0 1).some ≪≫ asIso α₀).hom
  let β : h.isPinned.Cell (edgeOf (pinned Y) L 1 2) g.edge :=
    ((side 1 2).some ≪≫ asIso β₀).hom
  obtain ⟨ma, mm⟩ := markAt_eq_of_cell (h := isMarked_pinned hrows hcols)
    (by decide : (0 : Fin 3) ≤ 1) α
  obtain ⟨-, ma'⟩ := markAt_eq_of_cell (h := isMarked_pinned hrows hcols)
    (by decide : (1 : Fin 3) ≤ 2) β
  have hv : ∀ u : Fin 3,
      mapPoint (pinnedι Y) (levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ u) L) =
        mapPoint (pinnedι Y) (levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ u) (pinAt z)) := fun u => by
    rw [← levelMap_mapPoint, ← levelMap_mapPoint, hLz]
  have hz : ∀ u : Fin 3, markAt (pinnedMark Y) (pinAt z) u =
      levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ u) z := markAt_pinAt z
  have hx : levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (0 : Fin 3)) z = x :=
    (IsPinned.levelMap_edge_vertex z (by decide : (0 : Fin 3) ≤ 1)).1.symm.trans hs
  have hy : levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (1 : Fin 3)) z = y :=
    (IsPinned.levelMap_edge_vertex z (by decide : (0 : Fin 3) ≤ 1)).2.symm.trans hm
  have hw : levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (2 : Fin 3)) z = t :=
    (IsPinned.levelMap_edge_vertex z (by decide : (1 : Fin 3) ≤ 2)).2.symm.trans ht
  obtain ⟨p, p', ⟨i⟩, ⟨j⟩, hp, -⟩ := exists_equivalence_of_pins (hrows := hrows) (hcols := hcols)
    (a := a) (a' := valueObj hrows hcols x) (hv 0) ma ((hz 0).trans hx)
  obtain ⟨q, q', ⟨i₁⟩, ⟨j₁⟩, hq, hq'⟩ :=
    exists_equivalence_of_pins (hrows := hrows) (hcols := hcols) (a := m)
      (a' := valueObj hrows hcols y) (hv 1) mm ((hz 1).trans hy)
  obtain ⟨o, o', ⟨i₂⟩, ⟨j₂⟩, -, ho'⟩ :=
    exists_equivalence_of_pins (hrows := hrows) (hcols := hcols) (a := a)
      (a' := valueObj hrows hcols t) (hv 2) ma' ((hz 2).trans hw)
  obtain ⟨e⟩ := exists_conj_iso (hrows := hrows) (hcols := hcols) hLz
    (by decide : (0 : Fin 3) ≤ 1) (f := f) (f₀ := valueArr hrows hcols (edgeOf Y z 0 1) hs hm)
    hp hq' α (eqToHom (congrArg HoPoint.mk (levelMap_pinAt _ z)))
  obtain ⟨e'⟩ := exists_conj_iso (hrows := hrows) (hcols := hcols) hLz
    (by decide : (1 : Fin 3) ≤ 2) (f := g) (f₀ := valueArr hrows hcols (edgeOf Y z 1 2) hm' ht)
    hq ho' β (eqToHom (congrArg HoPoint.mk (levelMap_pinAt _ z)))
  exact ⟨o' ≫ p, IsInvertible.comp ⟨o, ⟨j₂.symm⟩, ⟨i₂.symm⟩⟩ ⟨p', ⟨i⟩, ⟨j⟩⟩,
    Bicategory.nonempty_adjunction_of_conj adj i j i₁ j₁ e e'⟩

end CobordismLow.DimensionTwo.DualPart
