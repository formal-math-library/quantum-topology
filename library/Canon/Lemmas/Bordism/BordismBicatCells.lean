/-
The cells of the oriented bordism bicategory.
-/
import Canon.Bordism.SquareCell
import Canon.Lemmas.Bordism.ProductLines

/-!
# The cells of the oriented bordism bicategory

In `Oriented.CobBicat m` every cell is its own manifold, bordism or class, so the identity maps are
a strict homomorphism to the bordism bicategory.  Its unitors push a cylinder into a collar along
the collar lines, and the bordism of a diffeomorphism is a product over it.

## Main results

* `Oriented.CobBicat.bicategoryCells m`: the strict homomorphism.
* `Oriented.CobBicat.exists_leftUnitor_lines`, `Oriented.CobBicat.exists_rightUnitor_lines`: the
  diffeomorphisms of the unitors.
* `Oriented.CobBicat.isProductOver_companion`, `Oriented.CobBicat.isProduct_cylinder_sum`: the
  bordism of a diffeomorphism and the disjoint union of two cylinders are products.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory BordismB

noncomputable section

namespace Oriented.CobBicat

variable {m : ℕ} {X Y : CobBicat m}

/-- The class of the mapping cylinder of an isomorphism of bordisms is the class of the mapping
cylinder of its map. -/
theorem isMappingCylinder_ofDiffeo {M N : ClosedOrientedManifold m} {S T : BordismB M N}
    (p : CollarDiffeo S T) : (TwoBordism.Class.ofDiffeo p).IsMappingCylinder p :=
  ⟨p.toDiffeomorph, p.preserves, p.inCollar, p.outCollar, fun _ => rfl, rfl⟩

/-- The left unitor of a bordism `f` is the class of the mapping cylinder of a diffeomorphism
which is the inverse of the inclusion of `f` away from the collar of its incoming end and which
carries the collar lines of the cylinder and of `f` over a point into the collar line of `f`
over it. -/
theorem exists_leftUnitor_lines (f : X ⟶ Y) :
    ∃ Θ : (glue (M := X.as) (N := X.as) (P := Y.as) (cylinder X.as) f).carrier →
        BordismB.carrier (M := X.as) (N := Y.as) f,
      TwoBordism.Class.IsMappingCylinder (M := X.as) (N := Y.as) (λ_ f).hom Θ ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : BordismB.carrier (M := X.as) (N := Y.as) f,
        p ∉ BordismB.inCollar (M := X.as) (N := Y.as) f '' {q | q.1.1 0 < ε} →
          Θ (glueR (cylinder X.as) f p) = p) ∧
      ∀ (t : EuclideanHalfSpace 1) (x : X.as.carrier),
        (∃ t', Θ (glueL (cylinder X.as) f ((cylinder X.as).inCollar (t, x))) =
          BordismB.inCollar (M := X.as) (N := Y.as) f (t', x)) ∧
        (∃ t', Θ (glueL (cylinder X.as) f ((cylinder X.as).outCollar (t, x))) =
          BordismB.inCollar (M := X.as) (N := Y.as) f (t', x)) ∧
        ∃ t', Θ (glueR (cylinder X.as) f (BordismB.inCollar (M := X.as) (N := Y.as) f (t, x))) =
          BordismB.inCollar (M := X.as) (N := Y.as) f (t', x) := by
  obtain ⟨σ, β, h₁, h₂, h₃⟩ := exists_leftUnitDiffeo_form (M := X.as) (N := Y.as) f one_pos
  refine ⟨leftUnitDiffeo (M := X.as) (N := Y.as) f 1 one_pos,
    isMappingCylinder_ofDiffeo _, ⟨1, one_pos, h₃⟩, fun t x => ⟨?_, ?_, σ t, h₂ t x⟩⟩
  · exact ⟨β (cylinderDiffeomorph X.as ((cylinder X.as).inCollar (t, x))).1, h₁ _⟩
  · exact ⟨β (cylinderDiffeomorph X.as ((cylinder X.as).outCollar (t, x))).1, h₁ _⟩

/-- The right unitor of a bordism `f` is the class of the mapping cylinder of a diffeomorphism
which is the inverse of the inclusion of `f` away from the collar of its outgoing end and which
carries the collar lines of `f` and of the cylinder over a point into the collar line of `f`
over it. -/
theorem exists_rightUnitor_lines (f : X ⟶ Y) :
    ∃ Θ : (glue (M := X.as) (N := Y.as) (P := Y.as) f (cylinder Y.as)).carrier →
        BordismB.carrier (M := X.as) (N := Y.as) f,
      TwoBordism.Class.IsMappingCylinder (M := X.as) (N := Y.as) (ρ_ f).hom Θ ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : BordismB.carrier (M := X.as) (N := Y.as) f,
        p ∉ BordismB.outCollar (M := X.as) (N := Y.as) f '' {q | q.1.1 0 < ε} →
          Θ (glueL f (cylinder Y.as) p) = p) ∧
      ∀ (t : EuclideanHalfSpace 1) (y : Y.as.carrier),
        (∃ t', Θ (glueL f (cylinder Y.as)
            (BordismB.outCollar (M := X.as) (N := Y.as) f (t, y))) =
          BordismB.outCollar (M := X.as) (N := Y.as) f (t', y)) ∧
        (∃ t', Θ (glueR f (cylinder Y.as) ((cylinder Y.as).inCollar (t, y))) =
          BordismB.outCollar (M := X.as) (N := Y.as) f (t', y)) ∧
        ∃ t', Θ (glueR f (cylinder Y.as) ((cylinder Y.as).outCollar (t, y))) =
          BordismB.outCollar (M := X.as) (N := Y.as) f (t', y) := by
  obtain ⟨σ, β, h₁, h₂, h₃⟩ := exists_rightUnitDiffeo_form (M := X.as) (N := Y.as) f one_pos
  refine ⟨rightUnitDiffeo (M := X.as) (N := Y.as) f 1 one_pos,
    isMappingCylinder_ofDiffeo _, ⟨1, one_pos, h₃⟩, fun t y => ⟨⟨σ t, h₂ t y⟩, ?_, ?_⟩⟩
  · exact ⟨β (cylinderDiffeomorph Y.as ((cylinder Y.as).inCollar (t, y))).1, h₁ _⟩
  · exact ⟨β (cylinderDiffeomorph Y.as ((cylinder Y.as).outCollar (t, y))).1, h₁ _⟩

/-- In `Oriented.CobBicat m` each cell is its own manifold, bordism or class, so the identity maps
are a strict homomorphism to the bordism bicategory. -/
theorem bicategoryCells (m : ℕ) :
    BicategoryCells m (CobBicat m) (fun X => X.as) (fun f => f) (fun η => η) :=
  ⟨.id _, rfl⟩

/-- The bordism of a diffeomorphism `φ` is a product over the map of `φ`. -/
theorem isProductOver_companion (φ : Tight X Y) :
    IsProductOver (companion φ) (φ.1 : X.as.carrier → Y.as.carrier) :=
  ⟨_, _, HEq.rfl, isProduct_ofDiffeoChart φ.1 φ.2⟩

/-- The disjoint union of two cylinders is a product over the identity, with the chart of the
cylinder over the disjoint union. -/
theorem isProduct_cylinder_sum (M M' : ClosedOrientedManifold m) :
    IsProduct ((cylinder M).sum (cylinder M')) id
      ((cylinderDiffeomorph (M.sum M')).symm.trans
        (cylinderSumIso M M').toDiffeomorph.symm) := by
  have h := isProduct_cylinderChart (M.sum M')
  refine ⟨h.1.diffeomorph_trans (cylinderSumIso M M').symm.preserves, fun t x u hu => ?_,
    fun t x u hu => ?_⟩
  · refine ((cylinderSumIso M M').toDiffeomorph.symm_apply_apply _).symm.trans ?_
    refine congrArg (cylinderSumIso M M').toDiffeomorph.symm (Eq.trans ?_ (h.2.1 t x u hu))
    rcases x with x | x <;> rfl
  · refine ((cylinderSumIso M M').toDiffeomorph.symm_apply_apply _).symm.trans ?_
    refine congrArg (cylinderSumIso M M').toDiffeomorph.symm (Eq.trans ?_ (h.2.2 t x u hu))
    rcases x with x | x <;> rfl

end Oriented.CobBicat
