/-
Tests of the tensor product of the category of coloured ribbon diagrams over the square (Cooke,
Excision of skein categories and factorisation homology, Remark 1.7).
-/
import Canon.FurtherNotions.RibbonSquare.Monoidal
import Canon.Lemmas.RibbonGraph.Cylinder.SquareLink
import Canon.Lemmas.RibbonGraph.RigidStructure
import Canon.Lemmas.RibbonGraph.StructureUnique
import Canon.Lemmas.FurtherNotions.RibbonSquare.Scalars
import Canon.RibbonGraph.Monoidal.Sanity
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Tests of the tensor product of ribbon diagrams over the square

The tests compute the points of a tensor product of objects and the unit object, and show that the
tensor product of two diagrams is the class of every diagram in which the first stands in the half
`y < 1 / 2` and the second in the half `y > 1 / 2`, that the tensor product is bilinear, and that
the associator and the unitors are the classes of all diagrams of straight slides. The tensor
product is neither commutative nor strict on objects, and its two factors are not exchanged on
morphisms: the scalar of the evaluation functor tells a full turn of the first factor from one of
the second. Every object has a dual for this tensor product, with the directions reversed. The last
part compares the structure with the two conditions of the library on a monoidal structure, the one
for the square, which it alone satisfies, and the one for the cylinder over a 1-manifold.
-/

namespace FurtherNotions.RibbonSquare.MonoidalSanity

open CategoryTheory MonoidalCategory Set _root_.RibbonGraphB

universe w v u

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

/-! ### Objects -/

/-- The points of a tensor product: the points of the first object moved into the half `y < 1 / 2`
and the points of the second object moved into the half `y > 1 / 2`. -/
theorem mem_pts_tensorObj (A B : RibbonCat k C) (z : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) :
    z ∈ Boundary.pts (A ⊗ B : RibbonCat k C) ↔
      (∃ a ∈ Boundary.pts A, z = ((a.1.1, a.1.2 / 2), (a.2.1.1, a.2.1.2 / 2), a.2.2)) ∨
        ∃ b ∈ Boundary.pts B, z = ((b.1.1, (1 + b.1.2) / 2), (b.2.1.1, b.2.1.2 / 2), b.2.2) :=
  Boundary.mem_tensor_pts_iff A B z

/-- The unit object is the empty set of points. -/
theorem pts_tensorUnit : Boundary.pts (𝟙_ (RibbonCat k C)) = ∅ :=
  rfl

/-- A value: the tensor product of two objects with one point each at the centre of the square has
its points at `(1 / 2, 1 / 4)`, with the colour and the direction of the first, and at
`(1 / 2, 3 / 4)`, with those of the second. -/
theorem pts_dot_tensorObj (a b c d : ℤ) :
    Boundary.pts (dot a b ⊗ dot c d : RibbonCat ℚ Degrees) =
      {((1 / 2, 1 / 4), (1, 0), ⟨(a, b)⟩, true), ((1 / 2, 3 / 4), (1, 0), ⟨(c, d)⟩, true)} := by
  ext z
  rw [mem_pts_tensorObj]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · have e : x = ((1 / 2, 1 / 2), (1, 0), ⟨(a, b)⟩, true) := hx
      subst e
      left
      norm_num
    · have e : x = ((1 / 2, 1 / 2), (1, 0), ⟨(c, d)⟩, true) := hx
      subst e
      right
      rw [mem_singleton_iff]
      norm_num
  · rintro (rfl | rfl)
    · refine Or.inl ⟨((1 / 2, 1 / 2), (1, 0), ⟨(a, b)⟩, true), rfl, ?_⟩
      norm_num
    · refine Or.inr ⟨((1 / 2, 1 / 2), (1, 0), ⟨(c, d)⟩, true), rfl, ?_⟩
      norm_num

/-- The tensor product of objects is not commutative. -/
theorem tensorObj_ne_swap :
    (dot 1 0 ⊗ dot 0 1 : RibbonCat ℚ Degrees) ≠ (dot 0 1 ⊗ dot 1 0 : RibbonCat ℚ Degrees) := by
  intro h
  have h1 := congrArg Boundary.pts h
  rw [pts_dot_tensorObj, pts_dot_tensorObj] at h1
  have h2 : (((1 / 2, 1 / 4), (1, 0), ⟨(1, 0)⟩, true) : (ℝ × ℝ) × (ℝ × ℝ) × Degrees × Bool) ∈
      ({((1 / 2, 1 / 4), (1, 0), ⟨(0, 1)⟩, true), ((1 / 2, 3 / 4), (1, 0), ⟨(1, 0)⟩, true)} :
        Set ((ℝ × ℝ) × (ℝ × ℝ) × Degrees × Bool)) := h1 ▸ Or.inl rfl
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at h2
  norm_num at h2

/-- The tensor product of objects is not strict: the first of three points is moved to
`(1 / 2, 1 / 8)` in one bracketing and to `(1 / 2, 1 / 4)` in the other. -/
theorem tensorObj_assoc_ne (a b c d e f : ℤ) :
    ((dot a b ⊗ dot c d) ⊗ dot e f : RibbonCat ℚ Degrees) ≠ dot a b ⊗ dot c d ⊗ dot e f := by
  intro h
  have h1 : (((1 / 2, 1 / 8), (1, 0), ⟨(a, b)⟩, true) : (ℝ × ℝ) × (ℝ × ℝ) × Degrees × Bool) ∈
      Boundary.pts ((dot a b ⊗ dot c d) ⊗ dot e f : RibbonCat ℚ Degrees) := by
    refine (mem_pts_tensorObj ℚ _ _ _).2
      (Or.inl ⟨((1 / 2, 1 / 4), (1, 0), ⟨(a, b)⟩, true), ?_, ?_⟩)
    · rw [pts_dot_tensorObj]
      exact Or.inl rfl
    · norm_num
  rw [h, mem_pts_tensorObj] at h1
  rcases h1 with ⟨x, hx, he⟩ | ⟨x, hx, he⟩
  · have e : x = ((1 / 2, 1 / 2), (1, 0), ⟨(a, b)⟩, true) := hx
    subst e
    norm_num at he
  · rw [pts_dot_tensorObj] at hx
    rcases hx with rfl | rfl <;> norm_num at he

/-! ### Morphisms -/

/-- The tensor product of two diagrams is the class of every diagram that consists of the first,
retracted into the half `y < 1 / 2` of the cube, and of the second, retracted into the half
`y > 1 / 2`. -/
theorem hom_tensorHom_hom {A B A' B' : RibbonCat k C} (F : Diagram A B) (G : Diagram A' B')
    (H : Diagram (Boundary.tensor A A') (Boundary.tensor B B'))
    (hH : H.figure = F.figure.map (Block.tube fun _ => Block.lHalf) ⊔
      G.figure.map (Block.tube fun _ => Block.rHalf)) :
    ((F.hom k : A ⟶ B) ⊗ₘ (G.hom k : A' ⟶ B') : A ⊗ A' ⟶ B ⊗ B') = H.hom k :=
  RibbonCat.tensorHom_toHom k hH

/-- The tensor product of morphisms is `k`-bilinear. -/
theorem monoidalLinear :
    ∃ _ : MonoidalPreadditive (RibbonCat k C), MonoidalLinear k (RibbonCat k C) := by
  have h : MonoidalPreadditive (RibbonCat k C) :=
    { whiskerLeft_zero := (RibbonCat.tensorHom k (RibbonCat.idHom k _)).map_zero
      zero_whiskerRight := LinearMap.map_zero₂ (RibbonCat.tensorHom k) _
      whiskerLeft_add := fun _ _ => (RibbonCat.tensorHom k (RibbonCat.idHom k _)).map_add _ _
      add_whiskerRight := fun _ _ => LinearMap.map_add₂ (RibbonCat.tensorHom k) _ _ _ }
  exact ⟨h, { whiskerLeft_smul := fun _ _ _ _ _ =>
                (RibbonCat.tensorHom k (RibbonCat.idHom k _)).map_smul _ _
              smul_whiskerRight := fun _ _ _ _ _ =>
                LinearMap.map_smul₂ (RibbonCat.tensorHom k) _ _ _ }⟩

/-- The two factors are not exchanged on morphisms: for two points of the degrees `(1, 1)` and
`(1, 0)` a full turn of the first has the scalar `2`, and a full turn of the second the scalar
`1`. -/
theorem scalar_fullTurn_tensorHom :
    scalar ((RibbonCat.twistHom ℚ (dot 1 1) : dot 1 1 ⟶ dot 1 1) ⊗ₘ 𝟙 (dot 1 0)) = 2 ∧
      scalar (𝟙 (dot 1 1) ⊗ₘ (RibbonCat.twistHom ℚ (dot 1 0) : dot 1 0 ⟶ dot 1 0)) = 1 := by
  constructor <;> refine (scalar_tensorHom _ _).trans ?_ <;> rw [scalar_twistHom, scalar_id] <;>
    norm_num

/-- The associator is the class of every diagram in which the three factors slide along straight
paths from their places in `(A ⊗ B) ⊗ D` to their places in `A ⊗ (B ⊗ D)`. -/
theorem associator_hom_eq (A B D : RibbonCat k C)
    (E : Diagram (Boundary.tensor (Boundary.tensor A B) D)
      (Boundary.tensor A (Boundary.tensor B D)))
    (hE : E.figure = Boundary.assocFigure A B D) : (α_ A B D).hom = E.hom k :=
  RibbonCat.assocHom_eq k A B D hE

/-- The left unitor is the class of every diagram in which the object slides from the half
`y > 1 / 2` of the square to the whole square. -/
theorem leftUnitor_hom_eq (A : RibbonCat k C) (E : Diagram (Boundary.tensor Boundary.empty A) A)
    (hE : E.figure = Boundary.tubeFigure A (Block.slide Block.rHalf Block.one)) :
    (λ_ A).hom = E.hom k :=
  RibbonCat.leftUnitorHom_eq k A hE

/-- The right unitor is the class of every diagram in which the object slides from the half
`y < 1 / 2` of the square to the whole square. -/
theorem rightUnitor_hom_eq (A : RibbonCat k C) (E : Diagram (Boundary.tensor A Boundary.empty) A)
    (hE : E.figure = Boundary.tubeFigure A (Block.slide Block.lHalf Block.one)) :
    (ρ_ A).hom = E.hom k :=
  RibbonCat.rightUnitorHom_eq k A hE

/-! ### Duals -/

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of the dual of an object are its points with the opposite directions. -/
private theorem mem_pts_dual (A : Boundary C) (p v : ℝ × ℝ) (X : C) (d : Bool) :
    (p, v, X, d) ∈ A.dual.pts ↔ (p, v, X, !d) ∈ A.pts := by
  constructor
  · rintro ⟨⟨q, w, Y, b⟩, ha, e⟩
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    simpa using ha
  · exact fun h => ⟨(p, v, X, !d), h, by simp⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
private theorem dual_dual (A : Boundary C) : A.dual.dual = A :=
  Boundary.eq_of_pts_eq (by
    ext ⟨p, v, X, d⟩
    rw [mem_pts_dual, mem_pts_dual, Bool.not_not])

/-- The source's statement on duals. For this tensor product every object has a dual on both sides:
the object with the same framed and coloured points and the opposite directions. -/
theorem exists_exactPairing (A : RibbonCat k C) : ∃ B : RibbonCat k C,
    (∀ (p v : ℝ × ℝ) (X : C) (d : Bool),
      (p, v, X, d) ∈ Boundary.pts B ↔ (p, v, X, !d) ∈ Boundary.pts A) ∧
      Nonempty (ExactPairing A B) ∧ Nonempty (ExactPairing B A) := by
  have h (P : RibbonCat k C) : Nonempty (ExactPairing P (Boundary.dual P : RibbonCat k C)) :=
    ⟨{ coevaluation' := RibbonCat.capHom k P
       evaluation' := RibbonCat.cupHom k P
       coevaluation_evaluation' := RibbonCat.stackHom_capHom_cupHom' k P
       evaluation_coevaluation' := RibbonCat.stackHom_capHom_cupHom k P }⟩
  let B : RibbonCat k C := Boundary.dual A
  exact ⟨B, mem_pts_dual A, h A, Eq.subst (motive := fun P : RibbonCat k C =>
    Nonempty (ExactPairing B P)) (dual_dual A) (h B)⟩

/-! ### The conditions of the library -/

/-- The tensor product satisfies the condition of the library for the square. -/
theorem isJuxtaposition : RibbonCat.IsCrossingTwist.IsJuxtaposition
    (monoidalCategory : MonoidalCategory (RibbonCat k C)) :=
  RibbonCat.isJuxtaposition_monoidalCategory k C

/-- No other monoidal structure satisfies the condition. -/
theorem eq_of_isJuxtaposition (M : MonoidalCategory (RibbonCat k C))
    (h : RibbonCat.IsCrossingTwist.IsJuxtaposition M) : M = monoidalCategory :=
  RibbonCat.isJuxtaposition_eq h (isJuxtaposition k)

/-- The square among the cylinders of the source: a tensor product of juxtaposition over the cylinder
over the open unit interval, in the sense that is defined for every 1-manifold, takes the morphisms of
two diagrams to the morphism of the diagram which is their tensor product over the square. -/
theorem exists_diagram_of_isCylinderJuxtaposition
    [N : MonoidalCategory (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C)]
    (h : SurfaceRibbonCat.IsCylinderJuxtaposition unitIntervalOpens N) {A B A' B' : Boundary C}
    (F : Diagram A B) (G : Diagram A' B') :
    ∃ H : Diagram (A.tensor A') (B.tensor B'),
      Arrow.mk (F.hom k ⊗ₘ G.hom k) = Arrow.mk (H.hom k) ∧
        Arrow.mk (F.cylinderHom k ⊗ₘ G.cylinderHom k) = Arrow.mk (H.cylinderHom k) :=
  (RibbonCat.exists_diagram_of_isJuxtaposition (isJuxtaposition k) h).2.2.1 F G

end FurtherNotions.RibbonSquare.MonoidalSanity
