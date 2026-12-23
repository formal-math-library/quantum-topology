/-
The quotient of the category of topological cobordisms in the cylinder by the local relations.
-/
import Canon.BarNatan.Bracket.DiskCob3
import Canon.Lemmas.CategoryTheory.IdealQuotient
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The category `Cob³/l(B)` with topological cobordisms

Bar-Natan's category `Cob³/l(B)` is the quotient of `Cob³(B)`, made preadditive by formal
`ℤ`-linear combinations of cobordisms, by three local relations.

* `S`: a cobordism that has a closed sphere among its connected components is zero.
* `T`: a closed torus among the connected components of a cobordism may be dropped, if the
  cobordism is multiplied by `2`.
* `4Tu`: let a ball meet a cobordism in four discs, and let `Cᵢⱼ` be the cobordism in which the
  discs `i` and `j` are replaced by a tube with the same boundary.  Then
  `C₁₂ + C₃₄ = C₁₃ + C₂₄`.

## Main definitions

* `BarNatan.DiskCob3l B`: the category `Cob³/l(B)`.
* `BarNatan.DiskCob3.IsSphereRelation`, `BarNatan.DiskCob3.IsTorusRelation`,
  `BarNatan.DiskCob3.IsFourTubeRelation`: the relations `S`, `T` and `4Tu`, and
  `BarNatan.DiskCob3.LocalRelation B`: one of the three.
* `BarNatan.DiskCob3l.proj B`: the functor from `Cob³(B)` that takes a cobordism to its class, and
  `BarNatan.DiskCob3l.homMk C hC`: the class of the cobordism `C`.

## Main results

* `BarNatan.DiskCob3l.homMk_eq_zero`, `BarNatan.DiskCob3l.homMk_eq_two_nsmul`,
  `BarNatan.DiskCob3l.homMk_add_homMk`: the relations `S`, `T` and `4Tu`.

## Implementation notes

The four discs and the tubes of the relation `4Tu` are those of one standard picture, which is put
into the cylinder by coordinates of a ball.  In the picture the discs are the boundary of four
solid blocks, and a tube arises when two of the blocks are joined by a box.  The surfaces in which
two discs are replaced by a tube always are cobordisms: this is
`DiskCob3.isCobordism_replaceInBall` in `Canon.Lemmas.BarNatan.DiskCob3.FourTube`.
-/

open Set Metric Topology CategoryTheory

noncomputable section

namespace BarNatan

variable {B : Set ℂ}

namespace DiskCob3

/-- A smoothing as an object of the category of formal `ℤ`-linear combinations of cobordisms. -/
def freeOf (S : DiskCob3 B) : Free ℤ (DiskCob3 B) :=
  (Free.embedding ℤ (DiskCob3 B)).obj S

/-- The cobordism `C` from `S` to `S'` as a formal `ℤ`-linear combination of cobordisms. -/
def freeMk {S S' : DiskCob3 B} (C : Set (ℂ × ℝ)) (hC : IsCobordism S S' C) :
    freeOf S ⟶ freeOf S' :=
  (Free.embedding ℤ (DiskCob3 B)).map (homMk C hC)

/-- The blocks of the standard picture: a column that comes from above and ends at the height `2`,
a column that comes from below and ends at the height `-2`, and all that lies on the left and on the
right of two vertical walls, at the distance `2` from the axis of the columns.  In the closed ball
of radius `4` of `ℂ × ℝ` their boundary consists of four disjoint discs: the discs `1` and `2` bound
the upper and the lower column, and the discs `3` and `4` are the left and the right wall. -/
def blocks : Set (ℂ × ℝ) :=
  (Icc (-1) 1 ×ℂ Icc (-1) 1) ×ˢ Ici 2 ∪ (Icc (-1) 1 ×ℂ Icc (-1) 1) ×ˢ Iic (-2) ∪
    ((Iic (-2) ×ℂ univ) ×ˢ univ ∪ (Ici 2 ×ℂ univ) ×ˢ univ)

/-- The box that joins the two columns. -/
def box₁₂ : Set (ℂ × ℝ) := (Icc (-1) 1 ×ℂ Icc (-1) 1) ×ˢ Icc (-3) 3

/-- The box that joins the left wall and the right wall.  It passes behind the columns and the box
between them. -/
def box₃₄ : Set (ℂ × ℝ) := (Icc (-3) 3 ×ℂ Icc (3 / 2) 2) ×ˢ Icc (-1) 1

/-- The box that joins the upper column and the left wall. -/
def box₁₃ : Set (ℂ × ℝ) := (Icc (-3) 0 ×ℂ Icc (-1) 1) ×ˢ Icc 2 3

/-- The box that joins the lower column and the right wall. -/
def box₂₄ : Set (ℂ × ℝ) := (Icc 0 3 ×ℂ Icc (-1) 1) ×ˢ Icc (-3) (-2)

/-- The surface `C` with its part in the closed ball with the coordinates `e` replaced by the part
of the boundary of `W` in the ball.  If this part of `C` is the boundary of the blocks, and `W` is
the union of the blocks and of a box that joins two of them, then the two discs that bound these
blocks are replaced by a tube with the same boundary. -/
def replaceInBall (e : ℂ × ℝ → ℂ × ℝ) (W C : Set (ℂ × ℝ)) : Set (ℂ × ℝ) :=
  C \ e '' closedBall 0 4 ∪ e '' (closedBall 0 4 ∩ frontier W)

variable {S S' : DiskCob3 B}

/-- The relation `S`: the formal combination `x` of cobordisms is a single cobordism `C`, and `C`
consists of another cobordism `C'` and of one more connected component, a closed sphere. -/
def IsSphereRelation (x : freeOf S ⟶ freeOf S') : Prop :=
  ∃ (C C' : Set (ℂ × ℝ)) (hC : IsCobordism S S' C) (_ : IsCobordism S S' C'), C' ⊆ C ∧
    Nonempty (↥(C \ C') ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧ x = freeMk C hC

/-- The relation `T`: the formal combination `x` of cobordisms is `C - 2 C'`, and `C` consists of
the cobordism `C'` and of one more connected component, a closed torus. -/
def IsTorusRelation (x : freeOf S ⟶ freeOf S') : Prop :=
  ∃ (C C' : Set (ℂ × ℝ)) (hC : IsCobordism S S' C) (hC' : IsCobordism S S' C'), C' ⊆ C ∧
    Nonempty (↥(C \ C') ≃ₜ Circle × Circle) ∧ x = freeMk C hC - 2 • freeMk C' hC'

/-- The relation `4Tu`: a closed ball inside the cylinder, with coordinates `e`, meets a cobordism
`C` in four discs, and the formal combination `x` of cobordisms is `C₁₂ + C₃₄ - (C₁₃ + C₂₄)`, where
`Cᵢⱼ` is `C` with the discs `i` and `j` replaced by a tube with the same boundary. -/
def IsFourTubeRelation (x : freeOf S ⟶ freeOf S') : Prop :=
  ∃ (C : Set (ℂ × ℝ)) (e : ℂ × ℝ → ℂ × ℝ), IsCobordism S S' C ∧ IsOpenEmbedding e ∧
    e '' closedBall 0 4 ⊆ interior CylinderCobordism.solidCylinder ∧
    C ∩ e '' closedBall 0 4 = e '' (closedBall 0 4 ∩ frontier blocks) ∧
    ∃ (h₁₂ : IsCobordism S S' (replaceInBall e (blocks ∪ box₁₂) C))
      (h₃₄ : IsCobordism S S' (replaceInBall e (blocks ∪ box₃₄) C))
      (h₁₃ : IsCobordism S S' (replaceInBall e (blocks ∪ box₁₃) C))
      (h₂₄ : IsCobordism S S' (replaceInBall e (blocks ∪ box₂₄) C)),
      x = freeMk _ h₁₂ + freeMk _ h₃₄ - (freeMk _ h₁₃ + freeMk _ h₂₄)

/-- The **local relations** `S`, `T` and `4Tu`: the formal combinations of cobordisms that are set
to zero. -/
def LocalRelation (B : Set ℂ) ⦃X Y : Free ℤ (DiskCob3 B)⦄ (x : X ⟶ Y) : Prop :=
  IsSphereRelation (S := X) (S' := Y) x ∨ IsTorusRelation (S := X) (S' := Y) x ∨
    IsFourTubeRelation (S := X) (S' := Y) x

variable {C C' : Set (ℂ × ℝ)}

theorem LocalRelation.sphere (hC : IsCobordism S S' C) (hC' : IsCobordism S S' C') (h : C' ⊆ C)
    (f : ↥(C \ C') ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    LocalRelation B (freeMk C hC) :=
  Or.inl ⟨C, C', hC, hC', h, ⟨f⟩, rfl⟩

theorem LocalRelation.torus (hC : IsCobordism S S' C) (hC' : IsCobordism S S' C') (h : C' ⊆ C)
    (f : ↥(C \ C') ≃ₜ Circle × Circle) : LocalRelation B (freeMk C hC - 2 • freeMk C' hC') :=
  Or.inr (Or.inl ⟨C, C', hC, hC', h, ⟨f⟩, rfl⟩)

theorem LocalRelation.fourTube (hC : IsCobordism S S' C) {e : ℂ × ℝ → ℂ × ℝ}
    (he : IsOpenEmbedding e)
    (hball : e '' closedBall 0 4 ⊆ interior CylinderCobordism.solidCylinder)
    (hdiscs : C ∩ e '' closedBall 0 4 = e '' (closedBall 0 4 ∩ frontier blocks))
    (h₁₂ : IsCobordism S S' (replaceInBall e (blocks ∪ box₁₂) C))
    (h₃₄ : IsCobordism S S' (replaceInBall e (blocks ∪ box₃₄) C))
    (h₁₃ : IsCobordism S S' (replaceInBall e (blocks ∪ box₁₃) C))
    (h₂₄ : IsCobordism S S' (replaceInBall e (blocks ∪ box₂₄) C)) :
    LocalRelation B (freeMk _ h₁₂ + freeMk _ h₃₄ - (freeMk _ h₁₃ + freeMk _ h₂₄)) :=
  Or.inr (Or.inr ⟨C, e, hC, he, hball, hdiscs, h₁₂, h₃₄, h₁₃, h₂₄, rfl⟩)

end DiskCob3

/-- The category **`Cob³/l(B)`** of Bar-Natan, for a finite set `B` of points of the unit circle:
the morphisms of `Cob³(B)`, extended to formal `ℤ`-linear combinations of cobordisms, modulo the
local relations `S`, `T` and `4Tu`.

* `S`: a cobordism that has a closed sphere among its connected components is zero.
* `T`: a closed torus among the connected components of a cobordism may be dropped and replaced by
  the factor `2`.
* `4Tu`: if a closed ball inside the cylinder meets a cobordism in four discs, then
  `C₁₂ + C₃₄ = C₁₃ + C₂₄`, where `Cᵢⱼ` is the cobordism in which the discs `i` and `j` are replaced
  by a tube with the same boundary.

See more: bar-natan-tangles-cobordisms p.13
See more: bar-natan-tangles-cobordisms p.14
Convention: the cobordisms are the topological ones of `DiskCob3 B`; the four discs and the tubes are those of a standard picture in coordinates of the ball, in which the tubes `12`, `24`, `43`, `31` are the sides of a quadrilateral, as in the source. -/
def DiskCob3l (B : Set ℂ) : Type :=
  CategoryTheory.Quotient (Preadditive.idealRel (DiskCob3.LocalRelation B))
deriving Category, Preadditive

namespace DiskCob3l

open DiskCob3

/-- The functor from `Cob³(B)` to `Cob³/l(B)` that takes a cobordism to its class modulo the local
relations. -/
def proj (B : Set ℂ) : DiskCob3 B ⥤ DiskCob3l B :=
  Free.embedding ℤ (DiskCob3 B) ⋙
    CategoryTheory.Quotient.functor (Preadditive.idealRel (LocalRelation B))

/-- The smoothing that an object of `Cob³/l(B)` stands for. -/
def smoothing (X : DiskCob3l B) : DiskCob3 B := X.as

theorem proj_obj_smoothing (X : DiskCob3l B) : (proj B).obj X.smoothing = X := rfl

/-- The class of the cobordism `C` from `S` to `S'` modulo the local relations. -/
def homMk {S S' : DiskCob3 B} (C : Set (ℂ × ℝ)) (hC : IsCobordism S S' C) :
    (proj B).obj S ⟶ (proj B).obj S' :=
  (proj B).map (DiskCob3.homMk C hC)

variable {S S' : DiskCob3 B} {C C' : Set (ℂ × ℝ)}

/-- The formal combinations of cobordisms that the local relations set to zero are zero in
`Cob³/l(B)`. -/
theorem map_eq_zero {X Y : Free ℤ (DiskCob3 B)} {x : X ⟶ Y} (hx : LocalRelation B x) :
    (CategoryTheory.Quotient.functor (Preadditive.idealRel (LocalRelation B))).map x = 0 :=
  (CategoryTheory.Quotient.sound _ (Preadditive.idealRel_zero hx)).trans (Functor.map_zero _ _ _)

/-- The relation `S`. -/
theorem homMk_eq_zero (hC : IsCobordism S S' C) (hC' : IsCobordism S S' C') (h : C' ⊆ C)
    (f : ↥(C \ C') ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : homMk C hC = 0 :=
  map_eq_zero (LocalRelation.sphere hC hC' h f)

/-- The relation `T`. -/
theorem homMk_eq_two_nsmul (hC : IsCobordism S S' C) (hC' : IsCobordism S S' C') (h : C' ⊆ C)
    (f : ↥(C \ C') ≃ₜ Circle × Circle) : homMk C hC = 2 • homMk C' hC' := by
  have := map_eq_zero (LocalRelation.torus hC hC' h f)
  rw [Functor.map_sub, Functor.map_nsmul, sub_eq_zero] at this
  exact this

/-- The relation `4Tu`. -/
theorem homMk_add_homMk (hC : IsCobordism S S' C) {e : ℂ × ℝ → ℂ × ℝ} (he : IsOpenEmbedding e)
    (hball : e '' closedBall 0 4 ⊆ interior CylinderCobordism.solidCylinder)
    (hdiscs : C ∩ e '' closedBall 0 4 = e '' (closedBall 0 4 ∩ frontier blocks))
    (h₁₂ : IsCobordism S S' (replaceInBall e (blocks ∪ box₁₂) C))
    (h₃₄ : IsCobordism S S' (replaceInBall e (blocks ∪ box₃₄) C))
    (h₁₃ : IsCobordism S S' (replaceInBall e (blocks ∪ box₁₃) C))
    (h₂₄ : IsCobordism S S' (replaceInBall e (blocks ∪ box₂₄) C)) :
    homMk _ h₁₂ + homMk _ h₃₄ = homMk _ h₁₃ + homMk _ h₂₄ := by
  have := map_eq_zero (LocalRelation.fourTube hC he hball hdiscs h₁₂ h₃₄ h₁₃ h₂₄)
  rw [Functor.map_sub, Functor.map_add, Functor.map_add, sub_eq_zero] at this
  exact this

end DiskCob3l

end BarNatan
