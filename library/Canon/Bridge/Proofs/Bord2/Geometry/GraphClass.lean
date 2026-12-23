/-
Graph cells as mapping cylinders.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.GlueVertical
import Canon.Bridge.Proofs.Bord2.Geometry.MarkedSlab
import Canon.Other.Proofs.TQFT.Extended.GraphCell

/-!
# The classes of graph cells

The class of a 2-cell is functorial for vertical composition, so a graph cell, which is made of
cylinders and of the cell of a relabelling, goes to a mapping cylinder; as its target is a marked
bordism, it goes to the class of the mapping cylinder of every isomorphism of the two slabs.  All
structure cells of the bordism bicategory between marked bordisms are covered by this.

## Main results

* `Bridge.Bord2.squareClass_comp`, `Bridge.Bord2.orientedSquareClass_comp`: functoriality.
* `Bridge.Bord2.squareClass_eq_of_isGraphCell`,
  `Bridge.Bord2.orientedSquareClass_eq_of_isGraphCell`.
-/

open Set Filter Topology Manifold CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2

open Canon SignedSubmanifold MooreBordism

variable {ε : Type} [InvolutiveNeg ε] {X Y : BordismPoints ε}

/-- The class of a composite of 2-cells is the composite of their classes. -/
theorem squareClass_comp {M N P : MooreBordism X Y} (x : M ⟶ N) (y : N ⟶ P) :
    squareClass (x ≫ y) =
      Unoriented.BordismB.TwoBordism.Class.vcomp (squareClass x) (squareClass y) := by
  obtain ⟨k₁, k₂, h⟩ := isVComp_squareClass x y
  exact h.eq_vcomp

/-- The oriented class of a composite of 2-cells is the composite of their classes. -/
theorem orientedSquareClass_comp {X Y : BordismPoints ℤˣ} {M N P : MooreBordism X Y} (x : M ⟶ N)
    (y : N ⟶ P) : orientedSquareClass (x ≫ y) =
      BordismB.TwoBordism.Class.vcomp (orientedSquareClass x) (orientedSquareClass y) :=
  (isVComp_orientedSquareClass x y).eq_vcomp

/-- A graph cell goes to a mapping cylinder. -/
theorem exists_squareClass_isGraphCell {K : X ⟶ Y} {K' : X ⟶ Y} (η : K ⟶ K')
    [h : TwoCell.IsGraphCell η] :
    ∃ ψ : Unoriented.BordismB.CollarDiffeo (slab K) (slab K'),
      squareClass η = Unoriented.BordismB.TwoBordism.Class.ofDiffeo ψ := by
  obtain ⟨μ, μ', he, -⟩ := h.exists_corresponds
  let := μ
  let := μ'
  rw [TwoCell.eq_of_isGraphCell η (TwoCell.graphIso he).hom]
  simp only [TwoCell.graphIso, TwoCell.shapeIso, Iso.trans_hom]
  obtain ⟨ψ₁, -, h₁⟩ := exists_squareClass_ofShapeEq (M := K)
    (N := withLength K (max K.length K'.length) (le_max_left _ _)) rfl
  obtain ⟨r, E, hE, ψ₂, -, -, -, h₂⟩ := exists_squareClass_ofRelabelling
    (TwoCell.graphRelabelling K K') (TwoCell.graphRelabelling_source K K')
    (TwoCell.graphRelabelling_target he)
  obtain ⟨ψ₃, -, h₃⟩ := exists_squareClass_ofShapeEq
    (M := withLength K' (max K'.length K.length) (le_max_left _ _)) (N := K') rfl
  refine ⟨ψ₁.trans (ψ₂.trans ψ₃), ?_⟩
  rw [squareClass_comp, squareClass_comp, h₁, h₂, h₃,
    Unoriented.BordismB.TwoBordism.Class.vcomp_ofDiffeo,
    Unoriented.BordismB.TwoBordism.Class.vcomp_ofDiffeo]

/-- A graph cell goes to the mapping cylinder of every isomorphism of the slabs. -/
theorem squareClass_eq_of_isGraphCell {K : X ⟶ Y} {K' : X ⟶ Y} (η : K ⟶ K')
    [h : TwoCell.IsGraphCell η] (p : Unoriented.BordismB.CollarDiffeo (slab K) (slab K')) :
    squareClass η = Unoriented.BordismB.TwoBordism.Class.ofDiffeo p := by
  obtain ⟨ψ, hψ⟩ := exists_squareClass_isGraphCell η
  obtain ⟨-, μ', -, -⟩ := h.exists_corresponds
  let := μ'
  exact hψ.trans (ofDiffeo_eq_of_marking ψ p)

/-- A graph cell of signed points goes to an oriented mapping cylinder. -/
theorem exists_orientedSquareClass_isGraphCell {X Y : BordismPoints ℤˣ} {K : X ⟶ Y} {K' : X ⟶ Y}
    (η : K ⟶ K') [h : TwoCell.IsGraphCell η] :
    ∃ ψ : BordismB.CollarDiffeo (orientedSlab K) (orientedSlab K'),
      orientedSquareClass η = BordismB.TwoBordism.Class.ofDiffeo ψ := by
  obtain ⟨μ, μ', he, -⟩ := h.exists_corresponds
  let := μ
  let := μ'
  rw [TwoCell.eq_of_isGraphCell η (TwoCell.graphIso he).hom]
  simp only [TwoCell.graphIso, TwoCell.shapeIso, Iso.trans_hom]
  obtain ⟨ψ₁, -, h₁⟩ := exists_orientedSquareClass_ofShapeEq (M := K)
    (N := withLength K (max K.length K'.length) (le_max_left _ _)) rfl
  obtain ⟨r, E, hE, ψ₂, -, -, -, h₂⟩ := exists_orientedSquareClass_ofRelabelling
    (TwoCell.graphRelabelling K K') (TwoCell.graphRelabelling_source K K')
    (TwoCell.graphRelabelling_target he)
  obtain ⟨ψ₃, -, h₃⟩ := exists_orientedSquareClass_ofShapeEq
    (M := withLength K' (max K'.length K.length) (le_max_left _ _)) (N := K') rfl
  refine ⟨ψ₁.trans (ψ₂.trans ψ₃), ?_⟩
  rw [orientedSquareClass_comp, orientedSquareClass_comp, h₁, h₂, h₃,
    BordismB.TwoBordism.Class.vcomp_ofDiffeo, BordismB.TwoBordism.Class.vcomp_ofDiffeo]

/-- A graph cell of signed points goes to the mapping cylinder of every isomorphism of the oriented
slabs. -/
theorem orientedSquareClass_eq_of_isGraphCell {X Y : BordismPoints ℤˣ} {K : X ⟶ Y} {K' : X ⟶ Y}
    (η : K ⟶ K') [h : TwoCell.IsGraphCell η]
    (p : BordismB.CollarDiffeo (orientedSlab K) (orientedSlab K')) :
    orientedSquareClass η = BordismB.TwoBordism.Class.ofDiffeo p := by
  obtain ⟨ψ, hψ⟩ := exists_orientedSquareClass_isGraphCell η
  obtain ⟨-, μ', -, -⟩ := h.exists_corresponds
  let := μ'
  exact hψ.trans (ofDiffeo_eq_of_marking_oriented ψ p)

end Bridge.Bord2
