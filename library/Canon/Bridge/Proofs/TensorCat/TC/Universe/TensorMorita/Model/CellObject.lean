import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.CellBasic
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CellExistence
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.StringEnds
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.UnitEquivalence

/-!
# Every string of length zero over a point is that of a finite tensor category

A diagram of the Morita 3-category on `[0]` over one point is connected by a string of length `1`
to that of a finite tensor category, and the one coming from no point to that of vector spaces.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

universe w

noncomputable section

open CategoryTheory Simplicial Opposite

namespace Canon

variable {k : Type w} [Field k] {P : Type} [Preorder P]

/-- A morphism of the collages of two diagrams on one point is the component of a morphism between
them. -/
theorem moritaCondition.exists_levelHom (L L' : (moritaCondition k).Obj 1 P)
    (H : CollageHom (L.1.collage (fullColour 1)) (L'.1.collage (fullColour 1))) :
    ∃ G : LevelHom L.1 L'.1, G.hom (fullColour 1) = H := by
  obtain ⟨B, hB, rfl⟩ : ∃ B hB, L = moritaCondition.ofCollage B hB :=
    ⟨_, _, moritaCondition.eq_ofCollage L⟩
  obtain ⟨B', hB', rfl⟩ : ∃ B hB, L' = moritaCondition.ofCollage B hB :=
    ⟨_, _, moritaCondition.eq_ofCollage L'⟩
  exact ⟨LevelHom.ofCollageHom H, rfl⟩

/-- The trivial collage on a point is that of vector spaces. -/
theorem UnitVect.trivialCollage_eq_collage :
    trivialCollage k (Fin ((⦋0⦌ : SimplexCategory).len + 1)) =
      (FiniteTensorCat.vect k).collage :=
  Collage.eq_point _

namespace moritaStrings

/-- Every string of length `0` on `[0]` is joined to that of a finite tensor category. -/
theorem exists_obj (x : (moritaStrings k).cat 1 0 0) :
    ∃ (S : FiniteTensorCat.{w, w, w + 1} k) (f : (moritaStrings k).cat 1 0 1),
      ((moritaStrings k).restrB 1 0 (SimplexCategory.δ 1)).obj f = x ∧
        ((moritaStrings k).restrB 1 0 (SimplexCategory.δ 0)).obj f = S.moritaObj := by
  obtain ⟨S, ⟨H⟩⟩ := exists_collageHom_point _ ((x.1 0).2.1.isMoritaDiagram (fullColour 1))
  obtain ⟨G, -⟩ := moritaCondition.exists_levelHom (x.1 0)
    (moritaCondition.ofCollage S.collage S.isMoritaDiagram_collage) H
  obtain ⟨f, h₁, h₀, -⟩ := LevelCondition.exists_string_ends (C := moritaCondition k) x
    (LevelCondition.constString (moritaCondition.ofCollage S.collage S.isMoritaDiagram_collage)) G
  exact ⟨S, f, h₁, h₀⟩

/-- The string coming from no point is joined to that of vector spaces. -/
theorem exists_unit (u : (moritaStrings k).cat 0 0 0) :
    ∃ f : (moritaStrings k).cat 1 0 1,
      ((moritaStrings k).restrB 1 0 (SimplexCategory.δ 1)).obj f =
          ((moritaStrings k).restrGamma TensorMoritaDiagram.unitMap 0 0).obj u ∧
        ((moritaStrings k).restrB 1 0 (SimplexCategory.δ 0)).obj f =
          (FiniteTensorCat.vect k).moritaObj := by
  let S := FiniteTensorCat.vect k
  let v := ((moritaStrings k).restrGamma TensorMoritaDiagram.unitMap 0 0).obj u
  have hφ : SegalGamma.colour TensorMoritaDiagram.unitMap = ColourMap.empty 1 0 :=
    ColourMap.ext (funext fun _ ↦ funext fun i : Fin 0 ↦ i.elim0)
  have hL : (v.1 0).1 = LevelData.ofCollage S.collage := by
    change (u.1 0).1.pullback (SegalGamma.colour TensorMoritaDiagram.unitMap) OrderHom.id = _
    rw [moritaCondition.eq_empty (u.1 0), hφ]
    exact (LevelData.pullback_empty_empty (P := Fin 1) (Q := Fin 1) OrderHom.id).trans
      (congrArg LevelData.ofCollage UnitVect.trivialCollage_eq_collage)
  have H : CollageHom ((v.1 0).1.collage (fullColour 1)) S.collage := by
    rw [hL]
    exact CollageHom.id S.collage
  obtain ⟨G, -⟩ := moritaCondition.exists_levelHom (v.1 0)
    (moritaCondition.ofCollage S.collage S.isMoritaDiagram_collage)
    H
  obtain ⟨f, h₁, h₀, -⟩ := LevelCondition.exists_string_ends (C := moritaCondition k)
    (((moritaStrings k).restrGamma TensorMoritaDiagram.unitMap 0 0).obj u)
    (LevelCondition.constString (moritaCondition.ofCollage S.collage S.isMoritaDiagram_collage)) G
  exact ⟨f, h₁, h₀⟩

end moritaStrings

end Canon

end
