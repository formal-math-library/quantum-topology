/-
All that is seen of a sheet with a dent comes from the disc under the dent.
-/
import Canon.Lemmas.CircleCore.Insertion.Dent
import Canon.Lemmas.CircleCore.States.Bowl
import Canon.Lemmas.CircleCore.States.TransparentCells

/-!
# What comes through a dent

What is put into a disc under a dent in a sheet can be put into the low part of the sheet, beside
the rest of this part, and then into the whole sheet. All that can be put into the whole sheet
comes from the disc in this way, if six parts of the sheet are transparent, for example because
they are isotopic to plain sheets. For if one puts something into the falling side of the dent, then
the whole sheet can be put together in several ways, and in one of them there are only transparent
parts.

## Main results

* `AdditionalLemmas.CircleCore.DentCells.exists_isEquivalence`
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

section Faces

variable {m a b m' a' b' m₁ a₁ b₁ m₂ a₂ b₂ m₃ a₃ b₃ : ℕ} {p : Cell R m a b} {p' : Cell R m' a' b'}
  {s : gridObj m a b ⟶ gridObj m₁ a₁ b₁} {t : gridObj m₁ a₁ b₁ ⟶ gridObj m₂ a₂ b₂}
  {π : Fin m₂ × Fin a₂ × Fin b₂}

/-- A face of a face. -/
theorem AgreeOff.face_face {r : gridObj m a b ⟶ gridObj m₂ a₂ b₂}
    (e : s ≫ t = r := by exact gridObj_hom_ext) : AgreeOff π ((p.face s).face t) (p.face r) :=
  .of_eq ((p.face_face s t).trans (congrArg p.face e))

/-- The whole cell as a face of a face. -/
theorem AgreeOff.face_face_self {π : Fin m × Fin a × Fin b} {t : gridObj m₁ a₁ b₁ ⟶ gridObj m a b}
    (e : s ≫ t = 𝟙 _ := by exact gridObj_hom_ext) : AgreeOff π ((p.face s).face t) p :=
  .of_eq ((p.face_face s t).trans ((congrArg p.face e).trans
    (congrArg (objMap · p) ((grids R).map_id _))))

/-- A face of a face of one of two cells with a common face. -/
theorem AgreeOff.face_face_of_eq {u : gridObj m a b ⟶ gridObj m₃ a₃ b₃}
    {u' : gridObj m' a' b' ⟶ gridObj m₃ a₃ b₃} (h : p.face u = p'.face u')
    (v : gridObj m₃ a₃ b₃ ⟶ gridObj m₂ a₂ b₂) {r : gridObj m' a' b' ⟶ gridObj m₂ a₂ b₂}
    (e : s ≫ t = u ≫ v := by exact gridObj_hom_ext)
    (e' : r = u' ≫ v := by exact gridObj_hom_ext) : AgreeOff π ((p.face s).face t) (p'.face r) :=
  .of_eq ((p.face_face s t).trans (Cell.face_congr h v e e'))

end Faces

variable (hR : IsStrictTarget R)

include hR in
/-- **All that is seen of a sheet with a dent comes from the disc under the dent.** Some functor
into the things that can be put into the disc becomes an equivalence when these are put into the low
part of the sheet, and this part into the whole sheet. -/
theorem DentCells.exists_isEquivalence (B : DentCells R)
    (t₁ : IsTransparent (0, 0, 0) (B.edge.face (gridFace 1 ![1, 0] ![0, 0] ![0, 0, 1])))
    (t₂ : IsTransparent (0, 0, 1) (B.edge.face (gridFace 1 ![1, 0] ![0, 0] ![0, 1, 1])))
    (t₃ : IsTransparent (0, 1, 0) (B.arc.face (gridFace 1 ![1, 0] ![0, 1, 1] ![0, 0])))
    (t₄ : IsTransparent (0, 0, 0) (B.arc.face (gridFace 1 ![1, 0] ![0, 0, 1] ![0, 0])))
    (t₅ : IsTransparent (0, 1, 0) (B.upper.face (gridFace 1 ![1] ![0, 1, 1, 3] ![0, 0])))
    (t₆ : IsTransparent (0, 0, 1) (B.total.face (gridFace 1 ![1] ![0, 1] ![0, 2, 2, 3])))
    {q₁ q₂ q₃ : Cell R 1 1 1} {F₁ : hoCat (placed 0 q₁) ⥤ hoCat (placed 0 q₂)}
    {F₂ : hoCat (placed 0 q₂) ⥤ hoCat (placed 0 q₃)} (h₁ : IsInsertion (1, 0, 0) B.low F₁)
    (h₂ : IsInsertion (0, 0, 0) (B.total.face (gridFace 1 ![1] ![0, 1] ![0, 1, 3])) F₂) :
    ∃ (q₀ : Cell R 1 1 1) (A : hoCat (placed 0 q₀) ⥤ hoCat (placed 0 q₁)),
      (A ⋙ F₁ ⋙ F₂).IsEquivalence := by
  obtain ⟨a₁, a₂, -⟩ := id h₁
  obtain ⟨-, b₃, -⟩ := id h₂
  -- things that may be put in
  let c₀ := (B.points.face (gridFace 2 ![1, 2, 0] ![0, 0] ![0, 0])).face (cellAt (0, 0, 0))
  let c₁ := (B.points.face (gridFace 2 ![1, 2, 0] ![0, 0] ![0, 0])).face (wholeCell 2 1 1)
  let c₂ := (B.row.face (gridFace 1 ![0, 1] ![0, 1, 1, 2] ![0, 0])).face (wholeCell 1 3 1)
  obtain ⟨K₁, k₁⟩ := exists_isInsertion hR (π := (0, 0, 0))
    (p := B.points.face (gridFace 2 ![1, 2, 0] ![0, 0] ![0, 0])) (q := c₀) (q' := c₁) (.refl _ _)
    (.refl _ _)
  obtain ⟨K₂, k₂⟩ := exists_isInsertion hR (π := (0, 1, 0))
    (p := B.row.face (gridFace 1 ![0, 1] ![0, 1, 1, 2] ![0, 0])) (q := c₁) (q' := c₂)
    (.of_face_eq B.row_points (gridFace 1 ![0, 1] ![0, 0] ![0, 0]) (.refl _ _)) (.refl _ _)
  obtain ⟨K₃, k₃⟩ := exists_isInsertion hR (π := (0, 0, 1))
    (p := B.low.face (gridFace 1 ![0, 1] ![0, 1] ![0, 1, 1])) (q := c₂) (q' := q₁)
    (.of_face_eq B.low_row (gridFace 1 ![0, 1] ![0, 1] ![0, 0]) (.refl _ _)) (.trans .face_face a₁)
  -- the stages of what lies beside the dent
  let d₁ := (B.low.face (gridFace 2 ![1, 2] ![0, 1] ![1, 1])).face (wholeCell 2 1 1)
  let d₂ := (B.row.face (gridFace 2 ![1, 2] ![1, 1] ![0, 0])).face (wholeCell 2 1 1)
  let d₃ := (B.total.face (gridFace 1 ![1] ![0, 1] ![1, 1, 2])).face (wholeCell 1 1 2)
  let d₄ := (B.middle.face (gridFace 1 ![1] ![1, 1] ![0, 0, 1])).face (wholeCell 1 1 2)
  obtain ⟨G₁, g₁⟩ := exists_isInsertion hR (π := (1, 0, 0))
    (p := B.low.face (gridFace 2 ![1, 2] ![0, 1] ![1, 1])) (q := c₂) (q' := d₁)
    (.of_face_eq B.low_row (gridFace 1 ![0, 1] ![0, 1] ![0, 0]) (.refl _ _)) (.refl _ _)
  obtain ⟨G₂, g₂⟩ := exists_isInsertion hR (π := (0, 0, 1))
    (p := B.low.face (gridFace 1 ![1, 1] ![0, 1] ![0, 1, 1])) (q := d₁) (q' := q₂)
    (.of_face (.refl _ _)) (.trans .face_face a₂)
  obtain ⟨G₃, g₃⟩ := exists_isInsertion hR (π := (1, 0, 0))
    (p := B.row.face (gridFace 2 ![1, 2] ![1, 1] ![0, 0])) (q := c₁) (q' := d₂)
    (.of_face_eq B.row_points (gridFace 1 ![0, 1] ![0, 0] ![0, 0]) (.refl _ _)) (.refl _ _)
  obtain ⟨G₄, g₄⟩ := exists_isInsertion hR (π := (0, 1, 0))
    (p := B.row.face (gridFace 1 ![1, 1] ![0, 1, 1, 2] ![0, 0])) (q := d₂) (q' := d₁)
    (.of_face (.refl _ _))
    (.of_face_eq B.low_row.symm (gridFace 1 ![1, 1] ![0, 1] ![0, 0]) (.refl _ _))
  obtain ⟨G₅, g₅⟩ := exists_isInsertion hR (π := (0, 0, 0))
    (p := B.points.face (gridFace 2 ![1, 2, 2] ![0, 0] ![0, 0])) (q := c₀) (q' := d₂)
    (.of_face (.refl _ _))
    (.of_face_eq B.row_points.symm (gridFace 1 ![1, 1] ![0, 0] ![0, 0]) (.refl _ _))
  obtain ⟨L₁, l₁⟩ := exists_isInsertion hR (π := (0, 0, 0))
    (p := B.total.face (gridFace 1 ![1] ![0, 1] ![1, 1, 2])) (q := d₁) (q' := d₃)
    (.of_face_eq B.total_low (gridFace 1 ![1] ![0, 1] ![1, 1]) (.refl _ _)) (.refl _ _)
  obtain ⟨L₂, l₂⟩ := exists_isInsertion hR (π := (0, 0, 1)) (p := B.total) (q := d₃) (q' := q₃)
    (.symm (.trans .face_face (.refl _ _))) (.symm (.trans (.symm b₃) .face_face))
  obtain ⟨G₆, g₆⟩ := exists_isInsertion hR (π := (0, 0, 0))
    (p := B.middle.face (gridFace 1 ![1] ![1, 1] ![0, 0, 1])) (q := d₂) (q' := d₄)
    (.of_face_eq B.middle_row (gridFace 1 ![1] ![1, 1] ![0, 0]) (.refl _ _)) (.refl _ _)
  obtain ⟨G₇, g₇⟩ := exists_isInsertion hR (π := (0, 1, 0))
    (p := B.middle.face (gridFace 1 ![1] ![0, 1, 1, 2] ![0, 1])) (q := d₄) (q' := d₃)
    (.of_face (.refl _ _))
    (.of_face_eq B.total_middle.symm (gridFace 1 ![1] ![0, 1] ![0, 1]) (.refl _ _))
  -- the falling side of the dent and what lies beside it
  let v₀ := (B.edge.face (gridFace 1 ![1, 0] ![0, 0] ![0, 1, 1])).face (cellAt (0, 0, 1))
  let v₁ := (B.edge.face (gridFace 1 ![1, 0] ![0, 0] ![0, 0, 1])).face (wholeCell 1 1 2)
  let u₀ := (B.edge.face (gridFace 2 ![1, 2] ![0, 0] ![1, 1])).face (wholeCell 2 1 1)
  let w₀ := (B.middle.face (gridFace 1 ![1] ![0, 1, 1, 2] ![1, 1])).face (wholeCell 1 3 1)
  obtain ⟨E₁, e₁⟩ := exists_isInsertion hR (π := (0, 0, 0))
    (p := B.edge.face (gridFace 1 ![1, 0] ![0, 0] ![0, 0, 1])) (q := c₀) (q' := v₁)
    (.of_face_eq B.edge_points (gridFace 1 ![1, 0] ![0, 0] ![0, 0]) (.refl _ _)) (.refl _ _)
  obtain ⟨G₈, g₈⟩ := exists_isInsertion hR (π := (0, 0, 0))
    (p := B.edge.face (gridFace 2 ![1, 2] ![0, 0] ![0, 1])) (q := v₁) (q' := d₄)
    (.of_face (.refl _ _))
    (.of_face_eq B.middle_edge.symm (gridFace 1 ![1] ![0, 0] ![0, 1]) (.refl _ _))
  obtain ⟨E₂, e₂⟩ := exists_isInsertion hR (π := (0, 0, 1))
    (p := B.edge.face (gridFace 1 ![1, 0] ![0, 0] ![0, 1, 1])) (q := v₀) (q' := v₁)
    (.refl _ _) (.of_face (.refl _ _))
  obtain ⟨M₁, m₁⟩ := exists_isInsertion hR (π := (0, 0, 0))
    (p := B.edge.face (gridFace 2 ![1, 2] ![0, 0] ![1, 1])) (q := v₀) (q' := u₀)
    (.of_face (.refl _ _)) (.refl _ _)
  obtain ⟨M₂, m₂⟩ := exists_isInsertion hR (π := (0, 0, 1))
    (p := B.edge.face (gridFace 1 ![1, 1] ![0, 0] ![0, 1, 1])) (q := u₀) (q' := d₄)
    (.of_face (.refl _ _))
    (.of_face_eq B.middle_edge.symm (gridFace 1 ![1] ![0, 0] ![0, 1]) (.refl _ _))
  obtain ⟨M₃, m₃⟩ := exists_isInsertion hR (π := (0, 1, 0))
    (p := B.middle.face (gridFace 1 ![1] ![0, 1, 1, 2] ![1, 1])) (q := u₀) (q' := w₀)
    (.of_face_eq B.middle_edge (gridFace 1 ![1] ![0, 0] ![1, 1]) (.refl _ _)) (.refl _ _)
  obtain ⟨L₃, l₃⟩ := exists_isInsertion hR (π := (0, 0, 1))
    (p := B.middle.face (gridFace 1 ![1] ![0, 2] ![0, 1, 1])) (q := w₀) (q' := d₃)
    (.of_face (.refl _ _))
    (.of_face_eq B.total_middle.symm (gridFace 1 ![1] ![0, 1] ![0, 1]) (.refl _ _))
  obtain ⟨E₆, e₆⟩ := exists_isInsertion hR (π := (0, 0, 1))
    (p := B.total.face (gridFace 1 ![1] ![0, 1] ![0, 2, 2, 3])) (q := w₀) (q' := q₃)
    (.of_face_eq B.total_middle (gridFace 1 ![1] ![0, 1] ![1, 1]) (.refl _ _)) (.of_face b₃)
  -- the stages on the upper level
  let x₀ := (B.upper.face (gridFace 1 ![1] ![1, 2, 2] ![0, 0])).face (wholeCell 1 2 1)
  let y₀ := (B.arc.face (gridFace 1 ![1, 0] ![0, 1, 1] ![0, 0])).face (wholeCell 1 2 1)
  let z₀ := (B.arc.face (gridFace 1 ![1, 0] ![0, 0, 1] ![0, 0])).face (cellAt (0, 0, 0))
  obtain ⟨H₁, i₁⟩ := exists_isInsertion hR (π := (0, 1, 0))
    (p := B.upper.face (gridFace 1 ![1] ![1, 2, 2] ![0, 0])) (q := u₀) (q' := x₀)
    (.of_face_eq B.middle_upper.symm (gridFace 1 ![1] ![1, 1] ![0, 0])
      (s' := gridFace 1 ![1] ![1, 1] ![1, 1]) (t' := 𝟙 _)
      (.of_face_eq B.middle_edge (gridFace 1 ![1] ![0, 0] ![1, 1]) (.refl _ _))) (.refl _ _)
  obtain ⟨H₂, i₂⟩ := exists_isInsertion hR (π := (0, 1, 0))
    (p := B.upper.face (gridFace 1 ![1] ![0, 1, 2, 3] ![0, 0])) (q := x₀) (q' := w₀)
    (.of_face (.refl _ _))
    (.of_face_eq B.middle_upper.symm (gridFace 1 ![1] ![0, 2] ![0, 0]) (.refl _ _))
  obtain ⟨E₃, e₃⟩ := exists_isInsertion hR (π := (0, 1, 0))
    (p := B.arc.face (gridFace 1 ![1, 0] ![0, 1, 1] ![0, 0])) (q := v₀) (q' := y₀)
    (.of_face_eq B.edge_arc.symm (gridFace 1 ![1, 0] ![0, 0] ![0, 0]) (.refl _ _)) (.refl _ _)
  obtain ⟨H₃, i₃⟩ := exists_isInsertion hR (π := (0, 0, 0))
    (p := B.arc.face (gridFace 2 ![1, 2] ![0, 1] ![0, 0])) (q := y₀) (q' := x₀)
    (.of_face (.refl _ _))
    (.of_face_eq B.upper_arc.symm (gridFace 1 ![1] ![0, 1] ![0, 0]) (.refl _ _))
  obtain ⟨E₄, e₄⟩ := exists_isInsertion hR (π := (0, 0, 0))
    (p := B.arc.face (gridFace 1 ![1, 0] ![0, 0, 1] ![0, 0])) (q := z₀) (q' := y₀)
    (.refl _ _) (.of_face (.refl _ _))
  have hy : B.upper.face (gridFace 1 ![1] ![1, 1] ![0, 0]) =
      B.arc.face (gridFace 1 ![1, 1] ![0, 0] ![0, 0]) :=
    Cell.face_congr B.upper_arc (gridFace 1 ![1] ![0, 0] ![0, 0])
  have hy' : B.arc.face (gridFace 1 ![1, 1] ![0, 0] ![0, 0]) =
      B.arc.face (gridFace 1 ![1, 0] ![0, 0] ![0, 0]) :=
    Cell.face_congr B.arc_side (gridFace 1 ![1, 1] ![0, 0] ![0, 0])
  have hz : AgreeOff 0 (B.upper.face (gridFace 1 ![1] ![1, 1] ![0, 0])) z₀ :=
    .trans (.of_eq (hy.trans hy')) (.symm .face_face)
  obtain ⟨H₄, i₄⟩ := exists_isInsertion hR (π := (0, 0, 0))
    (p := B.upper.face (gridFace 1 ![1] ![1, 1, 2] ![0, 0])) (q := z₀) (q' := x₀)
    (.trans .face_face hz) (.of_face (.refl _ _))
  obtain ⟨E₅, e₅⟩ := exists_isInsertion hR (π := (0, 1, 0))
    (p := B.upper.face (gridFace 1 ![1] ![0, 1, 1, 3] ![0, 0])) (q := z₀) (q' := w₀)
    (.trans .face_face hz)
    (.of_face_eq B.middle_upper.symm (gridFace 1 ![1] ![0, 2] ![0, 0]) (.refl _ _))
  -- each of the large cells can be composed in two ways
  obtain ⟨j₁⟩ : Nonempty (K₃ ⋙ F₁ ≅ G₁ ⋙ G₂) := IsInsertion.iso hR (π := (1, 0, 1))
    (p := B.low.face (gridFace 2 ![1, 2] ![0, 1] ![0, 1, 1]))
    (k₃.comp h₁ (s₁ := gridFace 1 ![0, 1] ![0, 1] ![0, 1, 2])
      (s₂ := gridFace 2 ![1, 2] ![0, 1] ![0, 2]) .face_face .face_face_self)
    (g₁.comp g₂ (s₁ := gridFace 2 ![1, 2] ![0, 1] ![1, 2])
      (s₂ := gridFace 1 ![1, 1] ![0, 1] ![0, 1, 2]) .face_face .face_face)
  obtain ⟨j₂⟩ : Nonempty (K₂ ⋙ G₁ ≅ G₃ ⋙ G₄) := IsInsertion.iso hR (π := (1, 1, 0))
    (p := B.row.face (gridFace 2 ![1, 2] ![0, 1, 1, 2] ![0, 0]))
    (k₂.comp g₁ (s₁ := gridFace 1 ![0, 1] ![0, 1, 2, 3] ![0, 1])
      (s₂ := gridFace 2 ![1, 2] ![0, 3] ![0, 1]) .face_face
      (.face_face_of_eq B.low_row.symm (gridFace 2 ![1, 2] ![0, 1] ![0, 0])))
    (g₃.comp g₄ (s₁ := gridFace 2 ![1, 2] ![1, 2] ![0, 1])
      (s₂ := gridFace 1 ![1, 1] ![0, 1, 2, 3] ![0, 1]) .face_face .face_face)
  obtain ⟨j₃⟩ : Nonempty (K₁ ⋙ G₃ ≅ G₅) := IsInsertion.iso hR (π := (0, 0, 0))
    (p := B.points.face (gridFace 3 ![1, 2, 3] ![0, 0] ![0, 0]))
    (k₁.comp g₃ (s₁ := gridFace 2 ![1, 2, 0] ![0, 1] ![0, 1])
      (s₂ := gridFace 2 ![2, 2, 1] ![0, 1] ![0, 1]) .face_face
      (.face_face_of_eq B.row_points.symm (gridFace 2 ![1, 2] ![0, 0] ![0, 0])))
    (g₅.of_face (s := gridFace 2 ![1, 2, 2] ![0, 1] ![0, 1]) .face_face)
  obtain ⟨j₄⟩ : Nonempty (G₂ ⋙ F₂ ≅ L₁ ⋙ L₂) := IsInsertion.iso hR (π := (0, 0, 1))
    (p := B.total.face (gridFace 1 ![1] ![0, 1] ![0, 1, 1, 2, 3]))
    (g₂.comp h₂ (s₁ := gridFace 1 ![1] ![0, 1] ![0, 1, 2])
      (s₂ := gridFace 1 ![1] ![0, 1] ![0, 2, 4])
      (.face_face_of_eq B.total_low (gridFace 1 ![1] ![0, 1] ![0, 1, 1])) .face_face)
    (l₁.comp l₂ (s₁ := gridFace 1 ![1] ![0, 1] ![1, 2, 3])
      (s₂ := gridFace 1 ![1] ![0, 1] ![0, 1, 3, 4]) .face_face .face_face_self)
  obtain ⟨j₅⟩ : Nonempty (G₄ ⋙ L₁ ≅ G₆ ⋙ G₇) := IsInsertion.iso hR (π := (0, 1, 0))
    (p := B.middle.face (gridFace 1 ![1] ![0, 1, 1, 2] ![0, 0, 1]))
    (g₄.comp l₁ (s₁ := gridFace 1 ![1] ![0, 1, 2, 3] ![0, 1])
      (s₂ := gridFace 1 ![1] ![0, 3] ![0, 1, 2])
      (.face_face_of_eq B.middle_row (gridFace 1 ![1] ![0, 1, 1, 2] ![0, 0]))
      (.face_face_of_eq B.total_middle.symm (gridFace 1 ![1] ![0, 1] ![0, 0, 1])))
    (g₆.comp g₇ (s₁ := gridFace 1 ![1] ![1, 2] ![0, 1, 2])
      (s₂ := gridFace 1 ![1] ![0, 1, 2, 3] ![0, 2]) .face_face .face_face)
  obtain ⟨j₆⟩ : Nonempty (G₅ ⋙ G₆ ≅ E₁ ⋙ G₈) := IsInsertion.iso hR (π := (0, 0, 0))
    (p := B.edge.face (gridFace 2 ![1, 2] ![0, 0] ![0, 0, 1]))
    (g₅.comp g₆ (s₁ := gridFace 2 ![1, 2] ![0, 1] ![0, 1])
      (s₂ := gridFace 1 ![1, 1] ![0, 1] ![0, 1, 2])
      (.face_face_of_eq B.edge_points (gridFace 2 ![1, 2] ![0, 0] ![0, 0]))
      (.face_face_of_eq B.middle_edge.symm (gridFace 1 ![1] ![0, 0] ![0, 0, 1])))
    (e₁.comp g₈ (s₁ := gridFace 1 ![1, 0] ![0, 1] ![0, 1, 2])
      (s₂ := gridFace 2 ![1, 2] ![0, 1] ![0, 2]) .face_face .face_face)
  obtain ⟨j₇⟩ : Nonempty (E₂ ⋙ G₈ ≅ M₁ ⋙ M₂) := IsInsertion.iso hR (π := (0, 0, 1))
    (p := B.edge.face (gridFace 2 ![1, 2] ![0, 0] ![0, 1, 1]))
    (e₂.comp g₈ (s₁ := gridFace 1 ![1, 0] ![0, 1] ![0, 1, 2])
      (s₂ := gridFace 2 ![1, 2] ![0, 1] ![0, 2]) .face_face .face_face)
    (m₁.comp m₂ (s₁ := gridFace 2 ![1, 2] ![0, 1] ![1, 2])
      (s₂ := gridFace 1 ![1, 1] ![0, 1] ![0, 1, 2]) .face_face .face_face)
  obtain ⟨j₈⟩ : Nonempty (M₂ ⋙ G₇ ≅ M₃ ⋙ L₃) := IsInsertion.iso hR (π := (0, 1, 1))
    (p := B.middle.face (gridFace 1 ![1] ![0, 1, 1, 2] ![0, 1, 1]))
    (m₂.comp g₇ (s₁ := gridFace 1 ![1] ![1, 2] ![0, 1, 2])
      (s₂ := gridFace 1 ![1] ![0, 1, 2, 3] ![0, 2])
      (.face_face_of_eq B.middle_edge (gridFace 1 ![1] ![0, 0] ![0, 1, 1])) .face_face)
    (m₃.comp l₃ (s₁ := gridFace 1 ![1] ![0, 1, 2, 3] ![1, 2])
      (s₂ := gridFace 1 ![1] ![0, 3] ![0, 1, 2]) .face_face .face_face)
  obtain ⟨j₉⟩ : Nonempty (L₃ ⋙ L₂ ≅ E₆) := IsInsertion.iso hR (π := (0, 0, 2))
    (p := B.total.face (gridFace 1 ![1] ![0, 1] ![0, 1, 2, 2, 3]))
    (l₃.comp l₂ (s₁ := gridFace 1 ![1] ![0, 1] ![1, 2, 3])
      (s₂ := gridFace 1 ![1] ![0, 1] ![0, 1, 3, 4])
      (.face_face_of_eq B.total_middle (gridFace 1 ![1] ![0, 1] ![0, 1, 1])) .face_face_self)
    (e₆.of_face (s := gridFace 1 ![1] ![0, 1] ![0, 2, 3, 4]) .face_face)
  obtain ⟨j₁₀⟩ : Nonempty (M₃ ≅ H₁ ⋙ H₂) := IsInsertion.iso hR (π := (0, 2, 0))
    (p := B.upper.face (gridFace 1 ![1] ![0, 1, 2, 2, 3] ![0, 0]))
    (m₃.of_face (s := gridFace 1 ![1] ![0, 2, 3, 4] ![0, 1])
      (.face_face_of_eq B.middle_upper.symm (gridFace 1 ![1] ![0, 1, 1, 2] ![0, 0])))
    (i₁.comp i₂ (s₁ := gridFace 1 ![1] ![1, 2, 3] ![0, 1])
      (s₂ := gridFace 1 ![1] ![0, 1, 3, 4] ![0, 1]) .face_face .face_face)
  obtain ⟨j₁₁⟩ : Nonempty (M₁ ⋙ H₁ ≅ E₃ ⋙ H₃) := IsInsertion.iso hR (π := (0, 1, 0))
    (p := B.arc.face (gridFace 2 ![1, 2] ![0, 1, 1] ![0, 0]))
    (m₁.comp i₁ (s₁ := gridFace 2 ![1, 2] ![1, 2] ![0, 1])
      (s₂ := gridFace 1 ![1, 1] ![0, 1, 2] ![0, 1])
      (.face_face_of_eq B.edge_arc.symm (gridFace 2 ![1, 2] ![0, 0] ![0, 0]))
      (.face_face_of_eq B.upper_arc.symm (gridFace 1 ![1] ![0, 1, 1] ![0, 0])))
    (e₃.comp i₃ (s₁ := gridFace 1 ![1, 0] ![0, 1, 2] ![0, 1])
      (s₂ := gridFace 2 ![1, 2] ![0, 2] ![0, 1]) .face_face .face_face)
  obtain ⟨j₁₂⟩ : Nonempty (E₄ ⋙ H₃ ≅ 𝟭 _ ⋙ H₄) := IsInsertion.iso hR (π := (0, 0, 0))
    (p := B.arc.face (gridFace 2 ![1, 2] ![0, 0, 1] ![0, 0]))
    (e₄.comp i₃ (s₁ := gridFace 1 ![1, 0] ![0, 1, 2] ![0, 1])
      (s₂ := gridFace 2 ![1, 2] ![0, 2] ![0, 1]) .face_face .face_face)
    ((IsInsertion.id hR (π := (0, 0, 0)) (p := B.arc.face (gridFace 2 ![1, 2] ![0, 0] ![0, 0]))
      (.refl 0 z₀) (t := gridFace 2 ![1, 0] ![0, 0] ![0, 0])
      (.of_eq (Cell.face_congr B.arc_side (gridFace 2 ![1, 2] ![0, 0] ![0, 0])))
      (gridFace 2 ![1] ![0, 1] ![0, 1])).comp i₄
        (s₁ := gridFace 2 ![1, 2] ![0, 1] ![0, 1]) (s₂ := gridFace 1 ![1, 1] ![0, 1, 2] ![0, 1])
        .face_face (.face_face_of_eq B.upper_arc.symm (gridFace 1 ![1] ![0, 0, 1] ![0, 0])))
  obtain ⟨j₁₃⟩ : Nonempty (H₄ ⋙ H₂ ≅ E₅) := IsInsertion.iso hR (π := (0, 1, 0))
    (p := B.upper.face (gridFace 1 ![1] ![0, 1, 1, 2, 3] ![0, 0]))
    (i₄.comp i₂ (s₁ := gridFace 1 ![1] ![1, 2, 3] ![0, 1])
      (s₂ := gridFace 1 ![1] ![0, 1, 3, 4] ![0, 1]) .face_face .face_face)
    (e₅.of_face (s := gridFace 1 ![1] ![0, 1, 2, 4] ![0, 1]) .face_face)
  -- what is transparent
  have := t₁.isEquivalence hR e₁
  have := t₂.isEquivalence hR e₂
  have := t₃.isEquivalence hR e₃
  have := t₄.isEquivalence hR e₄
  have := t₅.isEquivalence hR e₅
  have := t₆.isEquivalence hR e₆
  have : (H₃ ⋙ H₂).IsEquivalence := by
    have := Functor.isEquivalence_of_iso ((triangleIso (j₁₂ ≪≫ H₄.leftUnitor) H₂ ≪≫ j₁₃).symm)
    exact Functor.isEquivalence_of_comp_left E₄ _
  have : (M₁ ⋙ M₃).IsEquivalence :=
    Functor.isEquivalence_of_iso ((squareIso j₁₁ H₂).symm ≪≫ M₁.isoWhiskerLeft j₁₀.symm)
  have : (G₈ ⋙ G₇ ⋙ L₂).IsEquivalence := by
    have := Functor.isEquivalence_of_iso ((M₁.associator M₃ E₆) ≪≫
      M₁.isoWhiskerLeft (M₃.isoWhiskerLeft j₉.symm ≪≫ (squareIso j₈ L₂).symm) ≪≫
        (squareIso j₇ (G₇ ⋙ L₂)).symm)
    exact Functor.isEquivalence_of_comp_left E₂ _
  refine ⟨c₀, K₁ ⋙ K₂ ⋙ K₃, ?_⟩
  exact Functor.isEquivalence_of_iso ((squareIso j₆ (G₇ ⋙ L₂)).symm ≪≫
    G₅.isoWhiskerLeft ((squareIso j₅ L₂).symm ≪≫ G₄.isoWhiskerLeft j₄.symm) ≪≫
      (triangleIso j₃ _).symm ≪≫ K₁.isoWhiskerLeft ((squareIso j₂ _).symm ≪≫
        K₂.isoWhiskerLeft (squareIso j₁ _).symm))

end AdditionalLemmas.CircleCore

end
