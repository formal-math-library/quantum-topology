/-
Planar isotopy is compatible with composition and tensor product of diagrams.
-/
import Canon.Lemmas.Autonomous.WordDiagrams

/-!
# Planar isotopy is a congruence

Drawing one diagram after another and drawing one diagram above another are compatible with
planar isotopy.  Both facts hold in every category of diagrams, where a diagram represents a
morphism and the diagrams of a morphism form one class of planar isotopy; such a category
exists over every signature.
-/

namespace Autonomous

universe u

open CategoryTheory MonoidalCategory

variable {S : Signature.{u}}

section General

variable [Category.{u} (List (S.Obj × ℤ))] [MonoidalCategory (List (S.Obj × ℤ))]
  [RigidCategory (List (S.Obj × ℤ))] {i : Interpretation S (List (S.Obj × ℤ))}

/-- In a category of diagrams, drawing one diagram after another is compatible with planar
isotopy. -/
theorem IsDiagramsModuloIsotopy.planarIsotopic_of_isComp (h : IsDiagramsModuloIsotopy i)
    {F D E F' D' E' : Diagram S} (hF : F.IsComp D E) (hF' : F'.IsComp D' E')
    (hD : D.PlanarIsotopic D') (hE : E.PlanarIsotopic E') : F.PlanarIsotopic F' := by
  obtain ⟨-, -, -, -, -, rep, h1, h2, h3, h4, h5, h6, -⟩ := h
  obtain ⟨f, hf⟩ := h2 D
  have hY : E.dom = D.cod := by rw [Diagram.dom, Diagram.cod, hF.2.1]
  have key : ∀ Y, E.dom = Y → ∃ g : Y ⟶ E.cod, rep g E := by
    rintro _ rfl
    exact h2 E
  obtain ⟨g, hg⟩ := key _ hY
  have hf' := (h4 f D D' hf).2 hD
  have hg' := (h4 g E E' hg).2 hE
  exact (h4 (f ≫ g) F F' (h6 f g D E F hf hg hF)).1 (h6 f g D' E' F' hf' hg' hF')

/-- In a category of diagrams, drawing one diagram above another is compatible with planar
isotopy. -/
theorem IsDiagramsModuloIsotopy.planarIsotopic_of_isTensor (h : IsDiagramsModuloIsotopy i)
    {F D E F' D' E' : Diagram S} (hF : F.IsTensor D E) (hF' : F'.IsTensor D' E')
    (hD : D.PlanarIsotopic D') (hE : E.PlanarIsotopic E') : F.PlanarIsotopic F' := by
  obtain ⟨-, -, -, -, -, rep, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := h
  obtain ⟨f, hf⟩ := h2 D
  obtain ⟨g, hg⟩ := h2 E
  have hf' := (h4 f D D' hf).2 hD
  have hg' := (h4 g E E' hg).2 hE
  exact (h4 (f ⊗ₘ g) F F' (h8 f g D E F hf hg hF)).1 (h8 f g D' E' F' hf' hg' hF')

end General

/-- Planar isotopy is compatible with drawing one diagram after another: if `F` is `D` followed
by `E` and `F'` is `D'` followed by `E'`, where `D` is planar isotopic to `D'` and `E` to `E'`,
then `F` is planar isotopic to `F'`. -/
theorem Diagram.IsComp.planarIsotopic {F D E F' D' E' : Diagram S} (hF : F.IsComp D E)
    (hF' : F'.IsComp D' E') (hD : D.PlanarIsotopic D') (hE : E.PlanarIsotopic E') :
    F.PlanarIsotopic F' :=
  @IsDiagramsModuloIsotopy.planarIsotopic_of_isComp S
    (inferInstanceAs (Category (WordCat.Obj S.wordSig)))
    (inferInstanceAs (MonoidalCategory (WordCat.Obj S.wordSig)))
    (inferInstanceAs (RigidCategory (WordCat.Obj S.wordSig))) (wordInterp S)
    (isDiagramsModuloIsotopy_wordInterp S) _ _ _ _ _ _ hF hF' hD hE

/-- Planar isotopy is compatible with drawing one diagram above another: if `F` is `D` above
`E` and `F'` is `D'` above `E'`, where `D` is planar isotopic to `D'` and `E` to `E'`, then `F`
is planar isotopic to `F'`. -/
theorem Diagram.IsTensor.planarIsotopic {F D E F' D' E' : Diagram S} (hF : F.IsTensor D E)
    (hF' : F'.IsTensor D' E') (hD : D.PlanarIsotopic D') (hE : E.PlanarIsotopic E') :
    F.PlanarIsotopic F' :=
  @IsDiagramsModuloIsotopy.planarIsotopic_of_isTensor S
    (inferInstanceAs (Category (WordCat.Obj S.wordSig)))
    (inferInstanceAs (MonoidalCategory (WordCat.Obj S.wordSig)))
    (inferInstanceAs (RigidCategory (WordCat.Obj S.wordSig))) (wordInterp S)
    (isDiagramsModuloIsotopy_wordInterp S) _ _ _ _ _ _ hF hF' hD hE

end Autonomous
