import Canon.CobordismLurie.HomotopyBicategory.Proofs.CompComparison
import Canon.CobordismLurie.HomotopyBicategory.Proofs.UnitorCells

/-!
# Brackets in faces of a simplex, and the comparison of associators

In a marked bisimplicial space a bracket taken in a face of a simplex is the bracket on the
corresponding vertices of the simplex.  So a family of cells that turns brackets into brackets
compares the two associators.

## Main results

* `CobordismLurie.HomotopyBicategory.bracket_face`: brackets of sides moved to a face.
* `CobordismLurie.HomotopyBicategory.bracket_faces_associator`: the associator compares the two
  bracketings taken in the faces of a 3-simplex.
* `CobordismLurie.HomotopyBicategory.TriangleReading.compComparison_associator`: comparisons of
  composites read from four readings of triangles are compatible with associators.
-/

universe v u w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

namespace CobordismLurie.HomotopyBicategory

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b c d : MarkedBicat h}
  {N M : ℕ} (θ : ⦋M⦌ ⟶ ⦋N⦌) (ω : levelPoint W N)

/-- A bracket of sides moved to a face is the bracket of the simplex, moved to that face. -/
theorem bracket_face {ω' : levelPoint W M} (e : levelMap θ ω = ω') {i j k : Fin (M + 1)}
    (hij : i ≤ j) (hjk : j ≤ k) {i' j' k' : Fin (N + 1)} (hi : θ.toOrderHom i = i')
    (hj : θ.toOrderHom j = j') (hk : θ.toOrderHom k = k') (hij' : i' ≤ j') (hjk' : j' ≤ k')
    {f : MarkedArr h a b} {g : MarkedArr h b c}
    (α : h.isPinned.Cell (edgeOf W ω i' j') f.edge) (β : h.isPinned.Cell (edgeOf W ω j' k') g.edge)
    (x : edgeOf W ω' i j = edgeOf W ω i' j') (y : edgeOf W ω' j k = edgeOf W ω j' k') :
    bracket hij hjk (eqToHom (congrArg HoPoint.mk x) ≫ α) (eqToHom (congrArg HoPoint.mk y) ≫ β) =
      eqToHom (congrArg HoPoint.mk (show edgeOf W ω' i k = edgeOf W ω i' k' by
          rw [← e, edgeOf_levelMap θ ω (hij.trans hjk), hi, hk])) ≫
        bracket hij' hjk' α β := by
  subst e hi hj hk
  rw [bracket_levelMap, eqToHom_trans_assoc, eqToHom_trans_assoc]
  simp

variable {ω : levelPoint W 3} {ω₀ ω₁ ω₂ ω₃ : levelPoint W 2}
  {f : MarkedArr h a b} {g : MarkedArr h b c} {k : MarkedArr h c d}

/-- The associator compares the two bracketings taken in the four faces of a 3-simplex. -/
theorem bracket_faces_associator (e₀ : levelMap (SimplexCategory.δ (0 : Fin 4)) ω = ω₀)
    (e₁ : levelMap (SimplexCategory.δ (1 : Fin 4)) ω = ω₁)
    (e₂ : levelMap (SimplexCategory.δ (2 : Fin 4)) ω = ω₂)
    (e₃ : levelMap (SimplexCategory.δ (3 : Fin 4)) ω = ω₃)
    (A : h.isPinned.Cell (edgeOf W ω 0 1) f.edge) (B : h.isPinned.Cell (edgeOf W ω 1 2) g.edge)
    (C : h.isPinned.Cell (edgeOf W ω 2 3) k.edge)
    (x₃ : edgeOf W ω₃ 0 1 = edgeOf W ω 0 1) (y₃ : edgeOf W ω₃ 1 2 = edgeOf W ω 1 2)
    (x₁ : edgeOf W ω₁ 0 1 = edgeOf W ω₃ 0 2) (y₁ : edgeOf W ω₁ 1 2 = edgeOf W ω 2 3)
    (x₀ : edgeOf W ω₀ 0 1 = edgeOf W ω 1 2) (y₀ : edgeOf W ω₀ 1 2 = edgeOf W ω 2 3)
    (x₂ : edgeOf W ω₂ 0 1 = edgeOf W ω 0 1) (y₂ : edgeOf W ω₂ 1 2 = edgeOf W ω₀ 0 2)
    (z : edgeOf W ω₁ 0 2 = edgeOf W ω₂ 0 2) :
    bracket (ω := ω₁) (i := 0) (j := 1) (k := 2) (by decide) (by decide)
        (eqToHom (congrArg HoPoint.mk x₁) ≫
          bracket (ω := ω₃) (i := 0) (j := 1) (k := 2) (by decide) (by decide)
            (eqToHom (congrArg HoPoint.mk x₃) ≫ A) (eqToHom (congrArg HoPoint.mk y₃) ≫ B))
        (eqToHom (congrArg HoPoint.mk y₁) ≫ C) ≫ (assocIso f g k).hom =
      eqToHom (congrArg HoPoint.mk z) ≫
        bracket (ω := ω₂) (i := 0) (j := 1) (k := 2) (by decide) (by decide)
          (eqToHom (congrArg HoPoint.mk x₂) ≫ A)
          (eqToHom (congrArg HoPoint.mk y₂) ≫
            bracket (ω := ω₀) (i := 0) (j := 1) (k := 2) (by decide) (by decide)
              (eqToHom (congrArg HoPoint.mk x₀) ≫ B) (eqToHom (congrArg HoPoint.mk y₀) ≫ C)) := by
  rw [bracket_face _ _ e₃ _ _ (i' := 0) (j' := 1) (k' := 2) rfl rfl rfl (by decide) (by decide)
      A B x₃ y₃, ← Category.assoc (eqToHom _) (eqToHom _), eqToHom_trans,
    bracket_face _ _ e₁ _ _ (i' := 0) (j' := 2) (k' := 3) rfl rfl rfl (by decide) (by decide)
      (bracket (by decide) (by decide) A B) C
      (x₁.trans (by rw [← e₃, edgeOf_levelMap _ ω (by decide)]; rfl)) y₁,
    bracket_face _ _ e₀ _ _ (i' := 1) (j' := 2) (k' := 3) rfl rfl rfl (by decide) (by decide)
      B C x₀ y₀, ← Category.assoc (eqToHom _) (eqToHom _), eqToHom_trans,
    bracket_face _ _ e₂ _ _ (i' := 0) (j' := 1) (k' := 3) rfl rfl rfl (by decide) (by decide)
      A (bracket (by decide) (by decide) B C) x₂
      (y₂.trans (by rw [← e₀, edgeOf_levelMap _ ω (by decide)]; rfl)), Category.assoc,
    bracket_bracket_associator,
    eqToHom_trans_assoc]

/-- Cells which read brackets in the four faces of a 3-simplex intertwine a comparison of the two
bracketings with the associator.  Here `P`, `Q`, `L`, `R` stand for the images of `fg`, `gk`,
`(fg)k`, `f(gk)`, the `φ` are their comparisons with the composites, and `α` is the image of the
associator, known on the long side of the simplex. -/
theorem comparison_associator (e₀ : levelMap (SimplexCategory.δ (0 : Fin 4)) ω = ω₀)
    (e₁ : levelMap (SimplexCategory.δ (1 : Fin 4)) ω = ω₁)
    (e₂ : levelMap (SimplexCategory.δ (2 : Fin 4)) ω = ω₂)
    (e₃ : levelMap (SimplexCategory.δ (3 : Fin 4)) ω = ω₃)
    (A : h.isPinned.Cell (edgeOf W ω 0 1) f.edge) (B : h.isPinned.Cell (edgeOf W ω 1 2) g.edge)
    (C : h.isPinned.Cell (edgeOf W ω 2 3) k.edge)
    {P : MarkedArr h a c} {Q : MarkedArr h b d} {L R : MarkedArr h a d}
    (φP : P.point ⟶ (compArr f g).point) (φQ : Q.point ⟶ (compArr g k).point)
    (φL : L.point ⟶ (compArr P k).point) (φR : R.point ⟶ (compArr f Q).point)
    (α : L.point ⟶ R.point)
    (cP : h.isPinned.Cell (edgeOf W ω₃ 0 2) P.edge) (cQ : h.isPinned.Cell (edgeOf W ω₀ 0 2) Q.edge)
    (cL : h.isPinned.Cell (edgeOf W ω₁ 0 2) L.edge) (cR : h.isPinned.Cell (edgeOf W ω₂ 0 2) R.edge)
    [IsIso cL]
    (x₃ : edgeOf W ω₃ 0 1 = edgeOf W ω 0 1) (y₃ : edgeOf W ω₃ 1 2 = edgeOf W ω 1 2)
    (x₁ : edgeOf W ω₁ 0 1 = edgeOf W ω₃ 0 2) (y₁ : edgeOf W ω₁ 1 2 = edgeOf W ω 2 3)
    (x₀ : edgeOf W ω₀ 0 1 = edgeOf W ω 1 2) (y₀ : edgeOf W ω₀ 1 2 = edgeOf W ω 2 3)
    (x₂ : edgeOf W ω₂ 0 1 = edgeOf W ω 0 1) (y₂ : edgeOf W ω₂ 1 2 = edgeOf W ω₀ 0 2)
    (z : edgeOf W ω₁ 0 2 = edgeOf W ω₂ 0 2)
    (hP : cP ≫ φP = bracket (ω := ω₃) (i := 0) (j := 1) (k := 2) (by decide) (by decide)
      (eqToHom (congrArg HoPoint.mk x₃) ≫ A) (eqToHom (congrArg HoPoint.mk y₃) ≫ B))
    (hQ : cQ ≫ φQ = bracket (ω := ω₀) (i := 0) (j := 1) (k := 2) (by decide) (by decide)
      (eqToHom (congrArg HoPoint.mk x₀) ≫ B) (eqToHom (congrArg HoPoint.mk y₀) ≫ C))
    (hL : cL ≫ φL = bracket (ω := ω₁) (i := 0) (j := 1) (k := 2) (by decide) (by decide)
      (eqToHom (congrArg HoPoint.mk x₁) ≫ cP) (eqToHom (congrArg HoPoint.mk y₁) ≫ C))
    (hR : cR ≫ φR = bracket (ω := ω₂) (i := 0) (j := 1) (k := 2) (by decide) (by decide)
      (eqToHom (congrArg HoPoint.mk x₂) ≫ A) (eqToHom (congrArg HoPoint.mk y₂) ≫ cQ))
    (hα : cL ≫ α = eqToHom (congrArg HoPoint.mk z) ≫ cR) :
    α ≫ φR ≫ horCell (𝟙 f.point) φQ =
      φL ≫ horCell φP (𝟙 k.point) ≫ (assocIso f g k).hom := by
  refine (cancel_epi cL).1 ?_
  conv_lhs =>
    rw [← Category.assoc, hα, Category.assoc, ← Category.assoc cR, hR, bracket_horCell,
      Category.comp_id, Category.assoc, hQ]
  conv_rhs =>
    rw [← Category.assoc, hL, ← Category.assoc, bracket_horCell, Category.assoc, hP,
      Category.comp_id]
  exact (bracket_faces_associator e₀ e₁ e₂ e₃ A B C x₃ y₃ x₁ y₁ x₀ y₀ x₂ y₂ z).symm

namespace TriangleReading

variable {Pab Pbc Pcd Pac Pbd Pad T₀ T₁ T₂ T₃ : Type w} [Category.{v} Pab] [Category.{v} Pbc]
  [Category.{v} Pcd] [Category.{v} Pac] [Category.{v} Pbd] [Category.{v} Pad] [Category.{v} T₀]
  [Category.{v} T₁] [Category.{v} T₂] [Category.{v} T₃]
  {Fab : Pab ⥤ MarkedArr h a b} {Fbc : Pbc ⥤ MarkedArr h b c} {Fcd : Pcd ⥤ MarkedArr h c d}
  {Fac : Pac ⥤ MarkedArr h a c} {Fbd : Pbd ⥤ MarkedArr h b d} {Fad : Pad ⥤ MarkedArr h a d}
  {p₃ : T₃ ⥤ Pab} {q₃ : T₃ ⥤ Pbc} {r₃ : T₃ ⥤ Pac} {p₁ : T₁ ⥤ Pac} {q₁ : T₁ ⥤ Pcd}
  {r₁ : T₁ ⥤ Pad} {p₀ : T₀ ⥤ Pbc} {q₀ : T₀ ⥤ Pcd} {r₀ : T₀ ⥤ Pbd} {p₂ : T₂ ⥤ Pab}
  {q₂ : T₂ ⥤ Pbd} {r₂ : T₂ ⥤ Pad}
  (D₃ : TriangleReading a b c Fab Fbc Fac p₃ q₃ r₃)
  (D₁ : TriangleReading a c d Fac Fcd Fad p₁ q₁ r₁)
  (D₀ : TriangleReading b c d Fbc Fcd Fbd p₀ q₀ r₀)
  (D₂ : TriangleReading a b d Fab Fbd Fad p₂ q₂ r₂)
  {l₃ : Pab × Pbc ⥤ T₃} {l₁ : Pac × Pcd ⥤ T₁} {l₀ : Pbc × Pcd ⥤ T₀} {l₂ : Pab × Pbd ⥤ T₂}
  (c₃ : l₃ ⋙ p₃.prod' q₃ ≅ 𝟭 _) (c₁ : l₁ ⋙ p₁.prod' q₁ ≅ 𝟭 _)
  (c₀ : l₀ ⋙ p₀.prod' q₀ ≅ 𝟭 _) (c₂ : l₂ ⋙ p₂.prod' q₂ ≅ 𝟭 _)
  {x : Pab} {y : Pbc} {z : Pcd}

/-- The comparisons of composites are compatible with an associator which, read in the four faces
of a 3-simplex, is the change from one bracketing to the other.  The conclusion is the equation of
the two bracketings in that simplex. -/
theorem compComparison_associator {ω : levelPoint W 3} {t₃ : T₃} {t₁ : T₁} {t₀ : T₀} {t₂ : T₂}
    (e₀ : levelMap (SimplexCategory.δ (0 : Fin 4)) ω = (D₀.tri.obj t₀).point)
    (e₁ : levelMap (SimplexCategory.δ (1 : Fin 4)) ω = (D₁.tri.obj t₁).point)
    (e₂ : levelMap (SimplexCategory.δ (2 : Fin 4)) ω = (D₂.tri.obj t₂).point)
    (e₃ : levelMap (SimplexCategory.δ (3 : Fin 4)) ω = (D₃.tri.obj t₃).point)
    (A : h.isPinned.Cell (edgeOf W ω 0 1) (Fab.obj x).edge)
    (B : h.isPinned.Cell (edgeOf W ω 1 2) (Fbc.obj y).edge)
    (C : h.isPinned.Cell (edgeOf W ω 2 3) (Fcd.obj z).edge)
    (w₃ : l₃.obj (x, y) ⟶ t₃) (α₃ : p₃.obj t₃ ⟶ x) (β₃ : q₃.obj t₃ ⟶ y)
    (hα₃ : p₃.map w₃ ≫ α₃ = (c₃.hom.app (x, y)).1) (hβ₃ : q₃.map w₃ ≫ β₃ = (c₃.hom.app (x, y)).2)
    (k₃ : r₃.obj t₃ ⟶ r₃.obj (l₃.obj (x, y))) (hk₃ : k₃ ≫ r₃.map w₃ = 𝟙 _)
    (w₀ : l₀.obj (y, z) ⟶ t₀) (α₀ : p₀.obj t₀ ⟶ y) (β₀ : q₀.obj t₀ ⟶ z)
    (hα₀ : p₀.map w₀ ≫ α₀ = (c₀.hom.app (y, z)).1) (hβ₀ : q₀.map w₀ ≫ β₀ = (c₀.hom.app (y, z)).2)
    (k₀ : r₀.obj t₀ ⟶ r₀.obj (l₀.obj (y, z))) (hk₀ : k₀ ≫ r₀.map w₀ = 𝟙 _)
    (w₁ : l₁.obj (r₃.obj (l₃.obj (x, y)), z) ⟶ t₁)
    (α₁ : p₁.obj t₁ ⟶ r₃.obj (l₃.obj (x, y))) (β₁ : q₁.obj t₁ ⟶ z)
    (hα₁ : p₁.map w₁ ≫ α₁ = (c₁.hom.app (r₃.obj (l₃.obj (x, y)), z)).1)
    (hβ₁ : q₁.map w₁ ≫ β₁ = (c₁.hom.app (r₃.obj (l₃.obj (x, y)), z)).2)
    (k₁ : r₁.obj t₁ ⟶ r₁.obj (l₁.obj (r₃.obj (l₃.obj (x, y)), z))) [IsIso k₁]
    (hk₁ : k₁ ≫ r₁.map w₁ = 𝟙 _)
    (w₂ : l₂.obj (x, r₀.obj (l₀.obj (y, z))) ⟶ t₂)
    (α₂ : p₂.obj t₂ ⟶ x) (β₂ : q₂.obj t₂ ⟶ r₀.obj (l₀.obj (y, z)))
    (hα₂ : p₂.map w₂ ≫ α₂ = (c₂.hom.app (x, r₀.obj (l₀.obj (y, z)))).1)
    (hβ₂ : q₂.map w₂ ≫ β₂ = (c₂.hom.app (x, r₀.obj (l₀.obj (y, z)))).2)
    (k₂ : r₂.obj t₂ ⟶ r₂.obj (l₂.obj (x, r₀.obj (l₀.obj (y, z)))))
    (hk₂ : k₂ ≫ r₂.map w₂ = 𝟙 _)
    (x₃ : edgeOf W (D₃.tri.obj t₃).point 0 1 = edgeOf W ω 0 1)
    (y₃ : edgeOf W (D₃.tri.obj t₃).point 1 2 = edgeOf W ω 1 2)
    (x₁ : edgeOf W (D₁.tri.obj t₁).point 0 1 = edgeOf W (D₃.tri.obj t₃).point 0 2)
    (y₁ : edgeOf W (D₁.tri.obj t₁).point 1 2 = edgeOf W ω 2 3)
    (x₀ : edgeOf W (D₀.tri.obj t₀).point 0 1 = edgeOf W ω 1 2)
    (y₀ : edgeOf W (D₀.tri.obj t₀).point 1 2 = edgeOf W ω 2 3)
    (x₂ : edgeOf W (D₂.tri.obj t₂).point 0 1 = edgeOf W ω 0 1)
    (y₂ : edgeOf W (D₂.tri.obj t₂).point 1 2 = edgeOf W (D₀.tri.obj t₀).point 0 2)
    (z₁ : edgeOf W (D₁.tri.obj t₁).point 0 2 = edgeOf W (D₂.tri.obj t₂).point 0 2)
    (hA₃ : D₃.firstCell t₃ ≫ asCell (Fab.map α₃) = eqToHom (congrArg HoPoint.mk x₃) ≫ A)
    (hB₃ : D₃.secondCell t₃ ≫ asCell (Fbc.map β₃) = eqToHom (congrArg HoPoint.mk y₃) ≫ B)
    (hB₀ : D₀.firstCell t₀ ≫ asCell (Fbc.map α₀) = eqToHom (congrArg HoPoint.mk x₀) ≫ B)
    (hC₀ : D₀.secondCell t₀ ≫ asCell (Fcd.map β₀) = eqToHom (congrArg HoPoint.mk y₀) ≫ C)
    (hP₁ : D₁.firstCell t₁ ≫ asCell (Fac.map α₁) =
      eqToHom (congrArg HoPoint.mk x₁) ≫ D₃.longCell t₃ ≫ asCell (Fac.map k₃))
    (hC₁ : D₁.secondCell t₁ ≫ asCell (Fcd.map β₁) = eqToHom (congrArg HoPoint.mk y₁) ≫ C)
    (hA₂ : D₂.firstCell t₂ ≫ asCell (Fab.map α₂) = eqToHom (congrArg HoPoint.mk x₂) ≫ A)
    (hQ₂ : D₂.secondCell t₂ ≫ asCell (Fbd.map β₂) =
      eqToHom (congrArg HoPoint.mk y₂) ≫ D₀.longCell t₀ ≫ asCell (Fbd.map k₀))
    {as : r₁.obj (l₁.obj (r₃.obj (l₃.obj (x, y)), z)) ⟶
      r₂.obj (l₂.obj (x, r₀.obj (l₀.obj (y, z))))}
    (has : D₁.longCell t₁ ≫ asCell (Fad.map (k₁ ≫ as)) =
      eqToHom (congrArg HoPoint.mk z₁) ≫ D₂.longCell t₂ ≫ asCell (Fad.map k₂)) :
    ∃ θ : h.isPinned.Cell (edgeOf W ω 0 3)
        (Fad.obj (r₁.obj (l₁.obj (r₃.obj (l₃.obj (x, y)), z)))).edge, IsIso θ ∧
      θ ≫ asCell (D₁.compComparison c₁ (r₃.obj (l₃.obj (x, y)), z)).hom ≫
          horCell (asCell (D₃.compComparison c₃ (x, y)).hom) (𝟙 (Fcd.obj z).point) =
        bracket (i := 0) (j := 2) (k := 3) (by decide) (by decide)
          (bracket (i := 0) (j := 1) (k := 2) (by decide) (by decide) A B) C ∧
      θ ≫ asCell (Fad.map as) ≫
          asCell (D₂.compComparison c₂ (x, r₀.obj (l₀.obj (y, z)))).hom ≫
          horCell (𝟙 (Fab.obj x).point) (asCell (D₀.compComparison c₀ (y, z)).hom) =
        bracket (i := 0) (j := 1) (k := 3) (by decide) (by decide)
          A (bracket (i := 1) (j := 2) (k := 3) (by decide) (by decide) B C) := by
  have hP := (D₃.longCell_compComparison c₃ w₃ α₃ β₃ hα₃ hβ₃ k₃ hk₃).trans
    (congrArg₂ (bracket _ _) hA₃ hB₃)
  have hQ := (D₀.longCell_compComparison c₀ w₀ α₀ β₀ hα₀ hβ₀ k₀ hk₀).trans
    (congrArg₂ (bracket _ _) hB₀ hC₀)
  have hL := (D₁.longCell_compComparison c₁ w₁ α₁ β₁ hα₁ hβ₁ k₁ hk₁).trans
    (congrArg₂ (bracket _ _) hP₁ hC₁)
  have hR := (D₂.longCell_compComparison c₂ w₂ α₂ β₂ hα₂ hβ₂ k₂ hk₂).trans
    (congrArg₂ (bracket _ _) hA₂ hQ₂)
  rw [← Category.assoc] at hP hQ hL hR
  rw [Functor.map_comp, asCell_comp, ← Category.assoc] at has
  have : IsIso (asCell (Fad.map k₁)) :=
    ⟨asCell (Fad.map (inv k₁)), by rw [← asCell_comp, ← Functor.map_comp, IsIso.hom_inv_id,
        CategoryTheory.Functor.map_id, asCell_id],
      by rw [← asCell_comp, ← Functor.map_comp, IsIso.inv_hom_id,
        CategoryTheory.Functor.map_id, asCell_id]⟩
  have e₁₃ : edgeOf W ω 0 3 = edgeOf W (D₁.tri.obj t₁).point 0 2 := by
    rw [← e₁, edgeOf_levelMap _ ω (by decide)]
    rfl
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = eqToHom (congrArg HoPoint.mk e₁₃) ≫
      D₁.longCell t₁ ≫ asCell (Fad.map k₁) := ⟨_, rfl⟩
  have h₁ : θ ≫ asCell (D₁.compComparison c₁ (r₃.obj (l₃.obj (x, y)), z)).hom ≫
          horCell (asCell (D₃.compComparison c₃ (x, y)).hom) (𝟙 (Fcd.obj z).point) =
        bracket (i := 0) (j := 2) (k := 3) (by decide) (by decide)
          (bracket (i := 0) (j := 1) (k := 2) (by decide) (by decide) A B) C := by
    rw [hθ, Category.assoc, ← Category.assoc (D₁.longCell t₁ ≫ _), hL, bracket_horCell,
      Category.assoc (eqToHom _), hP, Category.comp_id,
      bracket_face _ _ e₃ _ _ (i' := 0) (j' := 1) (k' := 2) rfl rfl rfl (by decide) (by decide)
        A B x₃ y₃, ← Category.assoc (eqToHom _) (eqToHom _), eqToHom_trans,
      bracket_face _ _ e₁ _ _ (i' := 0) (j' := 2) (k' := 3) rfl rfl rfl (by decide) (by decide)
        (bracket (by decide) (by decide) A B) C
        (x₁.trans (by rw [← e₃, edgeOf_levelMap _ ω (by decide)]; rfl)) y₁,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  refine ⟨θ, by rw [hθ]; infer_instance, h₁, ?_⟩
  rw [comparison_associator e₀ e₁ e₂ e₃ A B C _ _ _ _ _ _ _ _ _ x₃ y₃ x₁ y₁ x₀ y₀ x₂ y₂ z₁
    hP hQ hL hR has]
  rw [← bracket_bracket_associator, ← h₁]
  simp only [Category.assoc]

end TriangleReading

end CobordismLurie.HomotopyBicategory
