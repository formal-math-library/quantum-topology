/-
All values of the states in the well of a sheet with a dent.
-/
import Canon.Lemmas.CircleCore.States.Dent
import Canon.Lemmas.CircleCore.States.DentPaths
import Canon.Lemmas.CircleCore.States.DentSurfaces
import Canon.Lemmas.CircleCore.States.StateInsertion

/-!
# The values of the states under a dent

If a sheet has a dent over a circle, then all endomorphisms of the plain sheet are values of states
on the circle. Such a sheet can be found over the bounding circle.

## Main results

* `AdditionalLemmas.CircleCore.DentCells.exists_section`
* `AdditionalLemmas.CircleCore.SheetOver.exists_section`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace AdditionalLemmas.CircleCore

open SpaceSpan (hoTriangle)

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hR : IsStrictTarget R)
  (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L))) {x : (R.obj (1 : ℕ)).Obj}
  {s : ((grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋0⦌)).Obj} {D : WellSheet x s}

/-- **All endomorphisms of the plain sheet are values of states** in the well of a sheet with a
dent, if six parts of this sheet are transparent. -/
theorem DentCells.exists_section (B : DentCells R)
    (t₁ : IsTransparent (0, 0, 0) (B.edge.face (gridFace 1 ![1, 0] ![0, 0] ![0, 0, 1])))
    (t₂ : IsTransparent (0, 0, 1) (B.edge.face (gridFace 1 ![1, 0] ![0, 0] ![0, 1, 1])))
    (t₃ : IsTransparent (0, 1, 0) (B.arc.face (gridFace 1 ![1, 0] ![0, 1, 1] ![0, 0])))
    (t₄ : IsTransparent (0, 0, 0) (B.arc.face (gridFace 1 ![1, 0] ![0, 0, 1] ![0, 0])))
    (t₅ : IsTransparent (0, 1, 0) (B.upper.face (gridFace 1 ![1] ![0, 1, 1, 3] ![0, 0])))
    (t₆ : IsTransparent (0, 0, 1) (B.total.face (gridFace 1 ![1] ![0, 1] ![0, 2, 2, 3])))
    (hD : D.HasPlace B.low (B.total.face (gridFace 1 ![1] ![0, 1] ![0, 1, 3]))) :
    ∃ (q : Cell R 1 1 1) (A : hoCat (placed 0 q) ⥤ hoCat (Fillings s)),
      (A ⋙ D.value hR h₀).IsEquivalence := by
  have hq : HasPlaceBelow h₀ (B.low.face (cellAt (1, 0, 0))) s := hD.hasPlaceBelow h₀
  obtain ⟨F₁, h₁⟩ := exists_isInsertion hR (π := (1, 0, 0)) (p := B.low)
    (q := B.low.face (cellAt (1, 0, 0))) (q' := B.low.face (wholeCell 2 1 1)) (.refl _ _)
    (.refl _ _)
  obtain ⟨F₂, h₂⟩ := exists_isInsertion hR (π := (0, 0, 0))
    (p := B.total.face (gridFace 1 ![1] ![0, 1] ![0, 1, 3])) (q := B.low.face (wholeCell 2 1 1))
    (.face_face_of_eq B.total_low (𝟙 _)) (.refl _ _)
  obtain ⟨q, A, _⟩ := B.exists_isEquivalence hR t₁ t₂ t₃ t₄ t₅ t₆ h₁ h₂
  obtain ⟨z, _, ⟨i⟩⟩ := hD.exists_iso hR h₀ hq h₁ h₂
  have : (hoCat.map z).IsEquivalence :=
    isEquivalence_hoCat_map_of_rlp (MorphismProperty.of_isIso _ z)
  have j : hoCat.map (inv hq.toPlaced) ⋙ D.value hR h₀ ⋙ hoCat.map z ≅ F₁ ⋙ F₂ :=
    Functor.isoWhiskerLeft _ i ≪≫ triangleIso (hoTriangle (IsIso.inv_hom_id _) ≪≫
      eqToIso (hoCat.map_id _)) (F₁ ⋙ F₂) ≪≫ (F₁ ⋙ F₂).leftUnitor
  have : (((A ⋙ hoCat.map (inv hq.toPlaced)) ⋙ D.value hR h₀) ⋙ hoCat.map z).IsEquivalence :=
    Functor.isEquivalence_of_iso (A.isoWhiskerLeft j).symm
  exact ⟨q, A ⋙ hoCat.map (inv hq.toPlaced), Functor.isEquivalence_of_comp_right _ (hoCat.map z)⟩

include h₀ in
/-- **All endomorphisms of the plain sheet are values of states on the bounding circle**, in any
sheet. -/
theorem SheetOver.exists_section {f : PBordFrGamma 3 3 ⟶ R} (h : IsAdapted f x)
    (e : SheetOver Discs.circle) :
    ∃ (q : Cell R 1 1 1) (A : hoCat (placed 0 q) ⥤ hoCat (Fill f Discs.circle)),
      (A ⋙ e.value h (𝟭 _)).IsEquivalence := by
  obtain ⟨q, A, hA⟩ := (Dent.cells f).exists_section h.target h₀
    (Dent.isTransparent_edge_zero h.target) (Dent.isTransparent_edge_one h.target)
    (Dent.isTransparent_arc_one h.target) (Dent.isTransparent_arc_zero h.target)
    (Dent.isTransparent_upper h.target h.sheets) (Dent.isTransparent_total h.target h.sheets)
    (Dent.hasPlace h)
  rw [← Dent.circleSheet.value_eq h h₀] at hA
  exact ⟨q, A, Functor.isEquivalence_of_iso (A.isoWhiskerLeft (Dent.circleSheet.change h (𝟭 _) e))⟩

end AdditionalLemmas.CircleCore

end
