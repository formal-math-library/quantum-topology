/-
What is put into the disc beside a bowl can be seen from outside.
-/
import Canon.Lemmas.CircleCore.Insertion.Bowl
import Canon.Lemmas.CircleCore.States.Insertion

/-!
# A bowl that takes up a disc

The falling side of a bowl passes a disc, and so takes up what is put into the disc. The rest of the
bowl is a functor from the falling side to what one sees from outside. If something is put into the
core of the disc, then what comes out is what the whole bowl makes of it, with the core first.

## Main results

* `AdditionalLemmas.CircleCore.BowlCells.exists_iso`
-/

open CategoryTheory HigherCat

noncomputable section

namespace AdditionalLemmas.CircleCore

section Functors

variable {D₁ D₂ D₂' D₃ D₄ : Type*} [Category* D₁] [Category* D₂] [Category* D₂'] [Category* D₃]
  [Category* D₄] {F : D₁ ⥤ D₂} {G : D₂ ⥤ D₃}

/-- A triangle of functors, followed by a functor. -/
def triangleIso {H : D₁ ⥤ D₃} (i : F ⋙ G ≅ H) (K : D₃ ⥤ D₄) : F ⋙ G ⋙ K ≅ H ⋙ K :=
  (F.associator G K).symm ≪≫ Functor.isoWhiskerRight i K

/-- A square of functors, followed by a functor. -/
def squareIso {F' : D₁ ⥤ D₂'} {G' : D₂' ⥤ D₃} (i : F ⋙ G ≅ F' ⋙ G') (K : D₃ ⥤ D₄) :
    F ⋙ G ⋙ K ≅ F' ⋙ G' ⋙ K :=
  triangleIso i K ≪≫ F'.associator G' K

end Functors

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

section Faces

variable {m a b m' a' b' m₁ a₁ b₁ m₂ a₂ b₂ m₃ a₃ b₃ : ℕ} {p : Cell R m a b} {p' : Cell R m' a' b'}
    {s : gridObj m a b ⟶ gridObj m₁ a₁ b₁} {t : gridObj m₁ a₁ b₁ ⟶ gridObj 1 1 1}
    {t' : gridObj m₂ a₂ b₂ ⟶ gridObj 1 1 1} {q : Cell R 1 1 1}

/-- The faces of a cell have common faces. -/
theorem AgreeOff.of_face {s' : gridObj m a b ⟶ gridObj m₂ a₂ b₂}
    (h : AgreeOff 0 ((p.face s').face t') q)
    (e : s ≫ t = s' ≫ t' := by exact gridObj_hom_ext) : AgreeOff 0 ((p.face s).face t) q := by
  rwa [Cell.face_face, e, ← Cell.face_face]

/-- The faces of two cells with a common face have common faces. -/
theorem AgreeOff.of_face_eq {u : gridObj m a b ⟶ gridObj m₃ a₃ b₃}
    {u' : gridObj m' a' b' ⟶ gridObj m₃ a₃ b₃} (h : p.face u = p'.face u')
    (v : gridObj m₃ a₃ b₃ ⟶ gridObj 1 1 1) {s' : gridObj m' a' b' ⟶ gridObj m₂ a₂ b₂}
    (hq : AgreeOff 0 ((p'.face s').face t') q)
    (e : s ≫ t = u ≫ v := by exact gridObj_hom_ext)
    (e' : u' ≫ v = s' ≫ t' := by exact gridObj_hom_ext) : AgreeOff 0 ((p.face s).face t) q := by
  rwa [Cell.face_face, e, ← Cell.face_face, h, Cell.face_face, e', ← Cell.face_face]

end Faces

variable (hR : IsStrictTarget R) {q₀ q₁ q₂ q₃ q₄ : Cell R 1 1 1}

include hR in
/-- **What is put into the core can be seen from outside.** First put something into the core, so
that it comes into the disc, then into the falling side. There is a functor of the falling side that
gives from this the same as the whole bowl. -/
theorem BowlCells.exists_iso (B : BowlCells R) {C : hoCat (placed 0 q₀) ⥤ hoCat (placed 0 q₁)}
    {F₁ : hoCat (placed 0 q₁) ⥤ hoCat (placed 0 q₂)}
    {F₂ : hoCat (placed 0 q₂) ⥤ hoCat (placed 0 q₃)}
    {G : hoCat (placed 0 q₀) ⥤ hoCat (placed 0 q₄)}
    (hC : IsInsertion (0, 0, 0) (B.deep.face (gridFace 1 ![0, 1] ![0, 1] ![0, 1, 2])) C)
    (h₁ : IsInsertion (1, 0, 0) (B.pieces.face (gridFace 2 ![1, 0, 2] ![0, 1] ![0, 1])) F₁)
    (h₂ : IsInsertion (0, 0, 0) (B.sides.face (gridFace 1 ![1, 0] ![0, 1] ![0, 1, 2])) F₂)
    (hG : IsInsertion (0, 0, 0) (B.top.face (gridFace 1 ![1] ![0, 1] ![0, 1, 4])) G) :
    ∃ K : hoCat (placed 0 q₃) ⥤ hoCat (placed 0 q₄), Nonempty (C ⋙ F₁ ⋙ F₂ ⋙ K ≅ G) := by
  obtain ⟨a₀, -⟩ := id hC
  obtain ⟨b₁, -⟩ := id h₁
  obtain ⟨c₂, c₃, -⟩ := id h₂
  obtain ⟨-, d₄, -⟩ := id hG
  -- the stages between the falling side and the outside
  let q₅ := (B.sides.face (gridFace 2 ![1, 2] ![0, 1] ![0, 2])).face (wholeCell 2 1 1)
  let q₆ := (B.whole.face (gridFace 1 ![1] ![0, 1, 2, 3] ![0, 2])).face (wholeCell 1 3 1)
  let q₇ := (B.outer.face (gridFace 1 ![1] ![0, 1] ![0, 1, 3])).face (wholeCell 1 1 2)
  obtain ⟨F₃, h₃⟩ := exists_isInsertion hR (π := (0, 0, 0))
    (p := B.sides.face (gridFace 2 ![1, 2] ![0, 1] ![0, 2])) (q := q₃) (q' := q₅)
    (.of_face c₃) (.refl _ _)
  obtain ⟨F₄, h₄⟩ := exists_isInsertion hR (π := (0, 1, 0))
    (p := B.whole.face (gridFace 1 ![1] ![0, 1, 2, 3] ![0, 2])) (q := q₅) (q' := q₆)
    (.of_face_eq B.whole_sides (gridFace 1 ![1] ![0, 1] ![0, 2]) (.refl _ _)) (.refl _ _)
  obtain ⟨F₅, h₅⟩ := exists_isInsertion hR (π := (0, 0, 1))
    (p := B.outer.face (gridFace 1 ![1] ![0, 1] ![0, 1, 3])) (q := q₆) (q' := q₇)
    (.of_face_eq B.outer_whole (gridFace 1 ![1] ![0, 1] ![0, 2]) (.refl _ _)) (.refl _ _)
  obtain ⟨F₆, h₆⟩ := exists_isInsertion hR (π := (0, 0, 0))
    (p := B.top.face (gridFace 1 ![1] ![0, 1] ![0, 3, 4])) (q := q₇) (q' := q₄)
    (.of_face ((B.top_outer.map (shows_wholeCell _)).trans (.of_face (.refl _ _)))) (.of_face d₄)
  -- the stages in which the disc is still beside the bowl
  let q₈ := (B.sides.face (gridFace 2 ![1, 2] ![0, 1] ![0, 1])).face (wholeCell 2 1 1)
  let q₉ := (B.whole.face (gridFace 1 ![1] ![0, 1, 2, 3] ![0, 1])).face (wholeCell 1 3 1)
  let q₁₀ := (B.outer.face (gridFace 1 ![1] ![0, 1] ![0, 1, 2])).face (wholeCell 1 1 2)
  obtain ⟨G₁, g₁⟩ := exists_isInsertion hR (π := (1, 0, 0))
    (p := B.pieces.face (gridFace 2 ![1, 1, 2] ![0, 1] ![0, 1])) (q := q₁) (q' := q₈)
    (.of_face b₁) (.of_face_eq B.sides_eq.symm (gridFace 1 ![1, 1] ![0, 1] ![0, 1]) (.refl _ _))
  obtain ⟨G₂, g₂⟩ := exists_isInsertion hR (π := (0, 0, 0))
    (p := B.sides.face (gridFace 2 ![1, 2] ![0, 1] ![0, 1])) (q := q₂) (q' := q₈)
    (.of_face c₂) (.refl _ _)
  obtain ⟨G₃, g₃⟩ := exists_isInsertion hR (π := (0, 0, 0))
    (p := B.sides.face (gridFace 1 ![1, 1] ![0, 1] ![0, 1, 2])) (q := q₈) (q' := q₅)
    (.of_face (.refl _ _)) (.of_face (.refl _ _))
  obtain ⟨G₄, g₄⟩ := exists_isInsertion hR (π := (0, 1, 0))
    (p := B.whole.face (gridFace 1 ![1] ![0, 1, 2, 3] ![0, 1])) (q := q₈) (q' := q₉)
    (.of_face_eq B.whole_sides (gridFace 1 ![1] ![0, 1] ![0, 1]) (.refl _ _)) (.refl _ _)
  obtain ⟨G₅, g₅⟩ := exists_isInsertion hR (π := (0, 0, 0))
    (p := B.whole.face (gridFace 1 ![1] ![0, 3] ![0, 1, 2])) (q := q₉) (q' := q₆)
    (.of_face (.refl _ _)) (.of_face (.refl _ _))
  obtain ⟨G₆, g₆⟩ := exists_isInsertion hR (π := (1, 0, 0))
    (p := B.bowl.face (gridFace 2 ![1, 2] ![0, 3] ![0, 1])) (q := q₁) (q' := q₉)
    (.of_face_eq B.bowl_disc (gridFace 1 ![1] ![0, 3] ![0, 1]) b₁)
    (.of_face_eq B.whole_bowl.symm (gridFace 1 ![1] ![0, 3] ![0, 1]) (.refl _ _))
  obtain ⟨G₇, g₇⟩ := exists_isInsertion hR (π := (0, 0, 1))
    (p := B.outer.face (gridFace 1 ![1] ![0, 1] ![0, 1, 2])) (q := q₉) (q' := q₁₀)
    (.of_face_eq B.outer_whole (gridFace 1 ![1] ![0, 1] ![0, 1]) (.refl _ _)) (.refl _ _)
  obtain ⟨G₈, g₈⟩ := exists_isInsertion hR (π := (0, 0, 0))
    (p := B.outer.face (gridFace 1 ![1] ![0, 1] ![0, 2, 3])) (q := q₁₀) (q' := q₇)
    (.of_face (.refl _ _)) (.of_face (.refl _ _))
  obtain ⟨G₉, g₉⟩ := exists_isInsertion hR (π := (1, 0, 0))
    (p := B.birth.face (gridFace 2 ![1, 2] ![0, 1] ![0, 2])) (q := q₁) (q' := q₁₀)
    (.of_face ((B.birth_disc.map (shows_wholeCell _)).trans (.of_face b₁)))
    (.of_face_eq B.outer_birth.symm (gridFace 1 ![1] ![0, 1] ![0, 2]) (.refl _ _))
  obtain ⟨G₁₀, g₁₀⟩ := exists_isInsertion hR (π := (0, 0, 0))
    (p := B.deep.face (gridFace 1 ![1, 1] ![0, 1] ![0, 1, 2])) (q := q₀) (q' := q₁₀)
    (.of_face_eq B.deep_core (gridFace 1 ![1, 1] ![0, 1] ![0, 1]) a₀)
    (.of_face ((B.deep_birth.map (shows_wholeCell _)).trans
      (.of_face_eq B.outer_birth.symm (gridFace 1 ![1] ![0, 1] ![0, 2]) (.refl _ _))))
  -- each of the large cells can be composed in two ways
  obtain ⟨i₁⟩ : Nonempty (F₂ ⋙ F₃ ≅ G₂ ⋙ G₃) := IsInsertion.iso hR (π := (0, 0, 0)) (p := B.sides)
    (h₂.comp h₃ (.refl _ _) (.refl _ _)) (g₂.comp g₃ (.refl _ _) (.refl _ _))
  obtain ⟨i₂⟩ : Nonempty (F₁ ⋙ G₂ ≅ G₁) := IsInsertion.iso hR (π := (2, 0, 0)) (p := B.pieces)
    (h₁.comp g₂ (.refl _ _) (.of_eq B.sides_eq.symm)) (g₁.of_face (.refl _ _))
  obtain ⟨i₃⟩ : Nonempty (G₃ ⋙ F₄ ≅ G₄ ⋙ G₅) := IsInsertion.iso hR (π := (0, 1, 0)) (p := B.whole)
    (g₃.comp h₄ (.of_eq B.whole_sides) (.refl _ _)) (g₄.comp g₅ (.refl _ _) (.refl _ _))
  obtain ⟨i₄⟩ : Nonempty (G₁ ⋙ G₄ ≅ 𝟭 _ ⋙ G₆) := IsInsertion.iso hR (π := (1, 1, 0)) (p := B.bowl)
    (g₁.comp g₄ (.of_eq B.bowl_eq) (.of_eq B.whole_bowl.symm))
    ((IsInsertion.id hR (π := (0, 1, 0)) b₁ (.of_eq B.bowl_disc)
      (gridFace 1 ![1] ![0, 0, 1, 1] ![0, 1])).comp g₆ (.refl _ _) (.refl _ _))
  obtain ⟨i₅⟩ : Nonempty (G₅ ⋙ F₅ ≅ G₇ ⋙ G₈) := IsInsertion.iso hR (π := (0, 0, 1)) (p := B.outer)
    (g₅.comp h₅ (.of_eq B.outer_whole) (.refl _ _)) (g₇.comp g₈ (.refl _ _) (.refl _ _))
  obtain ⟨i₆⟩ : Nonempty (G₆ ⋙ G₇ ≅ 𝟭 _ ⋙ G₉) := IsInsertion.iso hR (π := (1, 0, 1)) (p := B.birth)
    (g₆.comp g₇ (.of_eq B.birth_bowl) (.of_eq B.outer_birth.symm))
    ((IsInsertion.id hR (π := (0, 0, 1)) b₁ B.birth_disc
      (gridFace 1 ![1] ![0, 1] ![0, 0, 1])).comp g₉ (.refl _ _) (.refl _ _))
  obtain ⟨i₇⟩ : Nonempty (C ⋙ G₉ ≅ 𝟭 _ ⋙ G₁₀) := IsInsertion.iso hR (π := (1, 0, 0)) (p := B.deep)
    (hC.comp g₉ (.refl _ _) B.deep_birth)
    ((IsInsertion.id hR (π := (1, 0, 0)) a₀ (.of_eq B.deep_core)
      (gridFace 2 ![2] ![0, 1] ![0, 1])).comp g₁₀ (.refl _ _) (.refl _ _))
  have h₈ : IsInsertion (0, 0, 0) (B.top.face (gridFace 1 ![1] ![0, 1] ![0, 1, 2, 3])) (G₁₀ ⋙ G₈) :=
    g₁₀.comp g₈ (s₁ := gridFace 1 ![1] ![0, 1] ![0, 1, 2])
      (s₂ := gridFace 1 ![1] ![0, 1] ![0, 2, 3])
      (.of_eq ((Cell.face_face _ _ _).trans
        ((congrArg B.top.face gridObj_hom_ext).trans B.top_deep)))
      (.trans (.of_eq ((Cell.face_face _ _ _).trans (congrArg B.top.face gridObj_hom_ext)))
        B.top_outer)
  obtain ⟨i₈⟩ : Nonempty ((G₁₀ ⋙ G₈) ⋙ F₆ ≅ G) := IsInsertion.iso hR (π := (0, 0, 0)) (p := B.top)
    (h₈.comp h₆ (.refl _ _) (.refl _ _)) (hG.of_face (.refl _ _))
  exact ⟨F₃ ⋙ F₄ ⋙ F₅ ⋙ F₆, ⟨C.isoWhiskerLeft
    (F₁.isoWhiskerLeft (squareIso i₁ _) ≪≫ triangleIso i₂ _ ≪≫ G₁.isoWhiskerLeft (squareIso i₃ _) ≪≫
      triangleIso (i₄ ≪≫ G₆.leftUnitor) _ ≪≫ G₆.isoWhiskerLeft (squareIso i₅ _) ≪≫
        triangleIso (i₆ ≪≫ G₉.leftUnitor) _) ≪≫ triangleIso (i₇ ≪≫ G₁₀.leftUnitor) _ ≪≫
          (Functor.associator _ _ _).symm ≪≫ i₈⟩⟩

end AdditionalLemmas.CircleCore

end
