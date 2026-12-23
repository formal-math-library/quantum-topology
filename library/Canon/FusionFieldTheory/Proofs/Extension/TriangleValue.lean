/-
The cell of a lax triangle read off a triangle and a cell out of its long side.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.MapFunctor
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.Staircase

/-!
# The values of lax triangles

A triangle of a marked bisimplicial space whose short sides are joined to two edges `F` and `g`,
with a cell out of its long side to an edge `F'`, gives a cell `F ≫ g ⟶ F'` of the homotopy
bicategory. It is natural in cells between triangles, in particular along paths of triangles, and
maps of marked spaces carry it to the value of the image, read through their comparison of
composites.

## Main definitions and results

* `FusionFieldTheory.Extension.triangleValue`: the cell of a triangle.
* `FusionFieldTheory.Extension.triangleValue_eq_whiskerLeft`: naturality in cells of triangles.
* `FusionFieldTheory.Extension.triangleValue_eq_of_staircase`: the value on a long side is the
  pasting of the values on its two short sides, after the comparison with their composite.
* `FusionFieldTheory.Extension.cell_triangleValue`: the image under a map of marked spaces.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b c : MarkedBicat h}
  {F : a ⟶ b} {g g' : b ⟶ c} {F' : a ⟶ c} {N M : ℕ} {ω : levelPoint W N} {ω' : levelPoint W M}
  {i j k : Fin (N + 1)} {i' j' k' : Fin (M + 1)}

/-- The cell of a lax triangle: back from the composite of the short sides to the long side, then
the cell out of the long side. -/
def triangleValue (hij : i ≤ j) (hjk : j ≤ k)
    (c₀ : h.isPinned.Cell (edgeOf W ω i j) F.edge) [IsIso c₀]
    (c₁ : h.isPinned.Cell (edgeOf W ω j k) g.edge) [IsIso c₁]
    (v : h.isPinned.Cell (edgeOf W ω i k) F'.edge) : F ≫ g ⟶ F' :=
  have := isIso_bracket (hij := hij) (hjk := hjk) c₀ c₁
  CategoryStruct.comp (obj := HoPoint (h.isPinned.segal 1)) (inv (bracket hij hjk c₀ c₁)) v

/-- The bracket followed by the value is the cell out of the long side. -/
theorem bracket_comp_triangleValue (hij : i ≤ j) (hjk : j ≤ k)
    (c₀ : h.isPinned.Cell (edgeOf W ω i j) F.edge) [IsIso c₀]
    (c₁ : h.isPinned.Cell (edgeOf W ω j k) g.edge) [IsIso c₁]
    (v : h.isPinned.Cell (edgeOf W ω i k) F'.edge) :
    CategoryStruct.comp (obj := HoPoint (h.isPinned.segal 1)) (bracket hij hjk c₀ c₁)
      (triangleValue hij hjk c₀ c₁ v) = v :=
  have := isIso_bracket (hij := hij) (hjk := hjk) c₀ c₁
  IsIso.hom_inv_id_assoc _ _

/-- **Naturality.** For cells between two triangles which on the short sides are the identity of
`F` and a cell `η`, and which carry one cell out of the long sides to the other, the first value is
`η` beside `F` followed by the second. -/
theorem triangleValue_eq_whiskerLeft (hij : i ≤ j) (hjk : j ≤ k) (hij' : i' ≤ j') (hjk' : j' ≤ k')
    (c₀ : h.isPinned.Cell (edgeOf W ω i j) F.edge) [IsIso c₀]
    (c₁ : h.isPinned.Cell (edgeOf W ω j k) g.edge) [IsIso c₁]
    (v : h.isPinned.Cell (edgeOf W ω i k) F'.edge)
    (c₀' : h.isPinned.Cell (edgeOf W ω' i' j') F.edge) [IsIso c₀']
    (c₁' : h.isPinned.Cell (edgeOf W ω' j' k') g'.edge) [IsIso c₁']
    (v' : h.isPinned.Cell (edgeOf W ω' i' k') F'.edge)
    (w₀ : h.isPinned.Cell (edgeOf W ω i j) (edgeOf W ω' i' j'))
    (w₁ : h.isPinned.Cell (edgeOf W ω j k) (edgeOf W ω' j' k')) (η : g ⟶ g')
    (hw₀ : w₀ ≫ c₀' = c₀) (hw₁ : w₁ ≫ c₁' = c₁ ≫ η)
    (hv : paste h.isPinned hij hjk hij' hjk' w₀ w₁ ≫ v' = v) :
    triangleValue hij hjk c₀ c₁ v = F ◁ η ≫ triangleValue hij' hjk' c₀' c₁' v' := by
  have := isIso_bracket (hij := hij) (hjk := hjk) c₀ c₁
  refine (cancel_epi (C := HoPoint (h.isPinned.segal 1)) (bracket hij hjk c₀ c₁)).1 ?_
  refine (bracket_comp_triangleValue hij hjk c₀ c₁ v).trans (hv.symm.trans ?_)
  refine (congrArg (paste h.isPinned hij hjk hij' hjk' w₀ w₁ ≫ ·)
    (bracket_comp_triangleValue hij' hjk' c₀' c₁' v').symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine ((congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _))
  rw [paste_bracket, hw₀, hw₁]
  exact ((bracket_horCell c₀ c₁ (𝟙 F.point) η).trans
    (congrArg₂ (bracket hij hjk) (Category.comp_id _) rfl)).symm

section Staircase

variable {d : MarkedBicat h} {g : b ⟶ c} {g₂ : c ⟶ d} {l : b ⟶ d} {F₁ : a ⟶ c} {F₂ : a ⟶ d}
  {ω : levelPoint W 3} {θ : levelPoint W 2}

/-- **Composites.** In a tetrahedron on `a, b, c, d` with a cell of its face on `a, c, d` to a
second triangle, let `c₁₃` join the side from `b` to `d` to `l`, so that `i` compares `l` with the
composite of the two short sides. The value on `l` is `i` beside the boundary followed by the
pasting of the values on the short sides. -/
theorem triangleValue_eq_of_staircase
    (c₀ : h.isPinned.Cell (edgeOf W ω 0 1) F.edge) [IsIso c₀]
    (cg : h.isPinned.Cell (edgeOf W ω 1 2) g.edge) [IsIso cg]
    (cg₂ : h.isPinned.Cell (edgeOf W ω 2 3) g₂.edge)
    (cl : h.isPinned.Cell (edgeOf W ω 1 3) l.edge) [IsIso cl]
    (d₁ : h.isPinned.Cell (edgeOf W θ 0 1) F₁.edge) [IsIso d₁]
    (dg₂ : h.isPinned.Cell (edgeOf W θ 1 2) g₂.edge) [IsIso dg₂]
    (w₁ : h.isPinned.Cell (edgeOf W ω 0 2) (edgeOf W θ 0 1))
    (w₂ : h.isPinned.Cell (edgeOf W ω 2 3) (edgeOf W θ 1 2)) (hw₂ : w₂ ≫ dg₂ = cg₂)
    (v : h.isPinned.Cell (edgeOf W θ 0 2) F₂.edge) (i : l ⟶ g ≫ g₂)
    (hi : cl ≫ i =
      bracket (i := 1) (j := 2) (k := 3) (f := g) (g := g₂) (by decide) (by decide) cg cg₂) :
    triangleValue (i := 0) (j := 1) (k := 3) (by decide) (by decide) c₀ cl
        (paste h.isPinned (i := 0) (j := 2) (k := 3) (i' := 0) (j' := 1) (k' := 2) (by decide)
          (by decide) (by decide) (by decide) w₁ w₂ ≫ v) =
      F ◁ i ≫ (α_ F g g₂).inv ≫
        triangleValue (i := 0) (j := 1) (k := 2) (by decide) (by decide) c₀ cg (w₁ ≫ d₁) ▷ g₂ ≫
          triangleValue (i := 0) (j := 1) (k := 2) (by decide) (by decide) d₁ dg₂ v := by
  have := isIso_bracket (hij := (by decide : (0 : Fin 4) ≤ 1))
    (hjk := (by decide : (1 : Fin 4) ≤ 3)) c₀ cl
  have hl : CategoryStruct.comp (obj := HoPoint (h.isPinned.segal 1))
      (bracket (i := 0) (j := 1) (k := 3) (by decide) (by decide) c₀ cl) (F ◁ i) =
      bracket (i := 0) (j := 1) (k := 3) (by decide) (by decide) c₀
        (bracket (i := 1) (j := 2) (k := 3) (f := g) (g := g₂) (by decide) (by decide) cg cg₂) :=
    (bracket_horCell c₀ cl (𝟙 F.point) i).trans
      (congrArg₂ (bracket _ _) (Category.comp_id _) hi)
  refine (cancel_epi (C := HoPoint (h.isPinned.segal 1))
    (bracket (i := 0) (j := 1) (k := 3) (by decide) (by decide) c₀ cl)).1 ?_
  refine (bracket_comp_triangleValue _ _ c₀ cl _).trans ?_
  refine Eq.trans ?_ (((congrArg (· ≫ _) hl).symm).trans (Category.assoc _ _ _))
  exact (CircleValue.bracket_comp_staircase c₀ cg cg₂ d₁ dg₂ w₁ w₂ hw₂ v _
    (bracket_comp_triangleValue (by decide) (by decide) c₀ cg (w₁ ≫ d₁)) _
    (bracket_comp_triangleValue (by decide) (by decide) d₁ dg₂ v)).symm

end Staircase

variable {W' : SimplicialObject (SimplicialObject SSet.{u})} {S' : Type u}
  {σ' : W' _⦋0⦌ ⟶ discreteSpace S'} {h' : IsMarked σ'} (Φ : MarkMap h h')

/-- **Images.** A map of marked spaces carries the value of a triangle to the value of the image,
after the comparison of composites. -/
theorem cell_triangleValue (hij : i ≤ j) (hjk : j ≤ k)
    (c₀ : h.isPinned.Cell (edgeOf W ω i j) F.edge) [IsIso c₀]
    (c₁ : h.isPinned.Cell (edgeOf W ω j k) g.edge) [IsIso c₁]
    (v : h.isPinned.Cell (edgeOf W ω i k) F'.edge) :
    Φ.mapHom₂ (triangleValue hij hjk c₀ c₁ v) =
      (Φ.mapCompIso F g).hom ≫
        @triangleValue _ _ _ h' _ _ _ (Φ.mapHom F) (Φ.mapHom g) (Φ.mapHom F') _
          (mapPoint Φ.space ω) i j k hij hjk (Φ.toArr c₀) (Φ.isIso_toArr c₀) (Φ.toArr c₁)
          (Φ.isIso_toArr c₁) (Φ.toArr v) := by
  have := Φ.isIso_toArr c₀
  have := Φ.isIso_toArr c₁
  have := isIso_bracket (hij := hij) (hjk := hjk) c₀ c₁
  have := Φ.isIso_toArr (bracket hij hjk c₀ c₁)
  refine (cancel_epi (C := HoPoint (h'.isPinned.segal 1)) (Φ.toArr (bracket hij hjk c₀ c₁))).1 ?_
  refine (Φ.toArr_comp (bracket hij hjk c₀ c₁) (triangleValue hij hjk c₀ c₁ v)).symm.trans ?_
  rw [bracket_comp_triangleValue]
  refine Eq.trans ?_ (Category.assoc (obj := HoPoint (h'.isPinned.segal 1)) _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) (Φ.toArr_bracket hij hjk c₀ c₁).symm)
  exact (bracket_comp_triangleValue hij hjk (Φ.toArr c₀) (Φ.toArr c₁) (Φ.toArr v)).symm

end FusionFieldTheory.Extension
