/-
States on a circle can be recovered from their values.
-/
import Canon.Lemmas.CircleCore.Fillings.Lifts
import Canon.Lemmas.CircleCore.States.Bowl
import Canon.Lemmas.CircleCore.States.StateInsertion

/-!
# States can be recovered from their values

A state in the well of a sheet gives an endomorphism of the plain sheet. If the sheet is the falling
side of a bowl, then the bowl makes of this endomorphism a state on a circle around the bowl. So the
states on this circle can be recovered from their values.

## Main results

* `AdditionalLemmas.CircleCore.BowlCells.exists_recovery`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace AdditionalLemmas.CircleCore

open SpaceSpan (hoTriangle)

section

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L))) (hR : IsStrictTarget R)

include hR in
/-- **States below a chain of surfaces** are states on its lower end. -/
theorem isEquivalence_face_last {a : ℕ} {k : ((grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋a + 1⦌)).Obj}
    (hk : HasUnitSides h₀ k) {t : ((grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋a⦌)).Obj}
    (h : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ (Fin.last (a + 1)))) k = t) :
    (hoCat.map (fillingsFace (Fin.last (a + 1)) h)).IsEquivalence :=
  isEquivalence_hoCat_map_of_rlp (rlp_fillingsFace_last h₀ hR.fibrant hR.segal hk h)

/-- Surfaces with a place below them have the unit as their sides. -/
theorem HasPlaceBelow.hasUnitSides {a : ℕ} {p : ((grids R).obj (gridObj 1 1 (a + 1))).Obj}
    {s : ((grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋a⦌)).Obj} (h : HasPlaceBelow h₀ p s) :
    HasUnitSides h₀ s := fun i => by
  rw [← objMap_unitObj h₀ (rowFace 1 0 (SimplexCategory.δ (0 : Fin (a + 2))).op), ← h.side i,
    ← h.upper]
  exact objMap_map_eq p rfl

end

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hR : IsStrictTarget R)
  {h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L))} {x : (R.obj (1 : ℕ)).Obj}
  {s s' : ((grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋1⦌)).Obj}
  {c₀ c₁ c : ((grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋0⦌)).Obj} {D : WellSheet x c₁}

include hR in
/-- **The states on a circle can be recovered from their values**, if they can be put into a bowl
from below. -/
theorem BowlCells.exists_recovery (B : BowlCells R)
    (hG : HasPlaceBelow h₀ (B.top.face (gridFace 1 ![1] ![0, 1] ![0, 1, 4])) s)
    (hC : HasPlaceBelow h₀ (B.deep.face (gridFace 1 ![0, 1] ![0, 1] ![0, 1, 2])) s')
    (hD : D.HasPlace (B.pieces.face (gridFace 2 ![1, 0, 2] ![0, 1] ![0, 1]))
      (B.sides.face (gridFace 1 ![1, 0] ![0, 1] ![0, 1, 2])))
    (l : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 1)) s = c₀)
    (u : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 0)) s = c)
    (l' : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 1)) s' = c₀)
    (u' : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ 0)) s' = c₁)
    {V : hoCat (Fillings c) ⥤ hoCat (strictGrids x ⦋1⦌ ⦋1⦌)}
    {V₀ : hoCat (Fillings c₀) ⥤ hoCat (strictGrids x ⦋1⦌ ⦋1⦌)}
    (κ : hoCat.map (fillingsFace 0 u) ⋙ V ≅ hoCat.map (fillingsFace 1 l) ⋙ V₀)
    (κ' : hoCat.map (fillingsFace 0 u') ⋙ D.value hR h₀ ≅ hoCat.map (fillingsFace 1 l') ⋙ V₀) :
    ∃ K : hoCat (strictGrids x ⦋1⦌ ⦋1⦌) ⥤ hoCat (Fillings c),
      Nonempty (hoCat.map (fillingsFace 0 u) ⋙ V ⋙ K ≅ hoCat.map (fillingsFace 0 u)) := by
  have := isEquivalence_face_last h₀ hR hC.hasUnitSides l'
  let q₀ := (B.top.face (gridFace 1 ![1] ![0, 1] ![0, 1, 4])).face (cellAt (0, 0, 0))
  let q := (B.top.face (gridFace 1 ![1] ![0, 1] ![0, 1, 4])).face (wholeCell 1 1 2)
  let q₁ := (B.deep.face (gridFace 1 ![0, 1] ![0, 1] ![0, 1, 2])).face (wholeCell 1 1 2)
  have h₀' : HasPlaceBelow h₀ q₀ c₀ := hG.face 1 l
  have h : HasPlaceBelow h₀ q c := hG.face 0 u
  have h₁ : HasPlaceBelow h₀ q₁ c₁ := hC.face 0 u'
  have h₁' : HasPlaceBelow h₀
      ((B.deep.face (gridFace 1 ![0, 1] ![0, 1] ![0, 1, 2])).face (cellAt (0, 0, 0))) c₀ :=
    hC.face 1 l'
  obtain ⟨C, iC⟩ := exists_isInsertion hR (π := (0, 0, 0))
    (p := B.deep.face (gridFace 1 ![0, 1] ![0, 1] ![0, 1, 2])) (q := q₀) (q' := q₁)
    (h₁'.agreeOff h₀') (.refl _ _)
  obtain ⟨F₁, i₁⟩ := exists_isInsertion hR (π := (1, 0, 0))
    (p := B.pieces.face (gridFace 2 ![1, 0, 2] ![0, 1] ![0, 1])) (q := q₁)
    ((hD.hasPlaceBelow h₀).agreeOff h₁) (.refl _ _)
  obtain ⟨F₂, i₂⟩ := exists_isInsertion hR (π := (0, 0, 0))
    (p := B.sides.face (gridFace 1 ![1, 0] ![0, 1] ![0, 1, 2]))
    (q := (B.pieces.face (gridFace 2 ![1, 0, 2] ![0, 1] ![0, 1])).face (wholeCell 2 1 1))
    (.of_face_eq B.sides_eq (gridFace 1 ![1, 0] ![0, 1] ![0, 1]) (.refl _ _)) (.refl _ _)
  obtain ⟨G, iG⟩ := exists_isInsertion hR (π := (0, 0, 0))
    (p := B.top.face (gridFace 1 ![1] ![0, 1] ![0, 1, 4])) (q := q₀) (q' := q)
    (.refl _ _) (.refl _ _)
  obtain ⟨K, ⟨i⟩⟩ := B.exists_iso hR iC i₁ i₂ iG
  obtain ⟨z, -, ⟨v⟩⟩ := hD.exists_iso hR h₀ h₁ i₁ i₂
  obtain ⟨g⟩ := iG.nonempty_iso hG h₀' h l u
  obtain ⟨d⟩ := iC.nonempty_iso hC h₀' h₁ l' u'
  let j : V₀ ⋙ hoCat.map z ⋙ K ≅ hoCat.map h₀'.toPlaced ⋙ G :=
    ((Functor.whiskeringLeft _ _ _).obj (hoCat.map (fillingsFace 1 l'))).preimageIso
      (squareIso κ'.symm (hoCat.map z ⋙ K) ≪≫ Functor.isoWhiskerLeft _ (squareIso v K) ≪≫
        squareIso d.symm _ ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ C _ ≪≫
          Functor.isoWhiskerLeft _ (C.isoWhiskerLeft (F₁.associator F₂ K) ≪≫ i)))
  let k := squareIso κ (hoCat.map z ⋙ K) ≪≫ Functor.isoWhiskerLeft _ j ≪≫ g
  exact ⟨(hoCat.map z ⋙ K) ⋙ hoCat.map (inv h.toPlaced),
    ⟨Functor.isoWhiskerRight k (hoCat.map (inv h.toPlaced)) ≪≫ Functor.isoWhiskerLeft _
      (hoTriangle (IsIso.hom_inv_id _) ≪≫ eqToIso (hoCat.map_id _))⟩⟩

end AdditionalLemmas.CircleCore

end
