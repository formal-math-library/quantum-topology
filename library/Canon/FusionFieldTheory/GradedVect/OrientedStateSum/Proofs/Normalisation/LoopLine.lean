/-
The value of the loop over the two-sphere, for values with a line at the sphere and its reverse.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.SphereCircle
import Canon.Lemmas.Bordism.OutgoingRegion.Closed
import Canon.Lemmas.CGP.UnitBall.Ball
import Canon.Lemmas.CGP.UnitBall.Halves
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The loop over an object with a line of values

Let values be given to the endomorphisms of the unit of a braided monoidal category and let them
be, on composites through `X ⊗ Y` with `Y` dual to `X`, products of a value of the first and a
value of the second arrow, as they are when the space of `X ⊗ Y` is a line.  Then four such
composites relate the value of the loop over `X` to the value `v` of a composite through `X` and
to `v * v`, so the loop has value `1` if `v` is not zero.  No product of spaces and no functor are
needed.  For bordisms the loop over the sphere is the product of the circle and the sphere, and
the sphere of dimension three is a composite through the sphere.

## Main results

* `FusionFieldTheory.exists_transposes`: the four composites.
* `FusionFieldTheory.mk_toBordism_sum`: a disjoint union of closed manifolds in the bordism
  category.
* `FusionFieldTheory.exists_connected_value_eq_partitionFunction`: one connected manifold with
  the value of the gauge theory.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace FusionFieldTheory

section Braided

variable {B : Type*} [Category B] [MonoidalCategory B]

/-- The two transposes of a vector and a covector of an object compose to their composite. -/
theorem transpose_comp_transpose {X Y : B} [ExactPairing X Y] (b : 𝟙_ B ⟶ X) (c : X ⟶ 𝟙_ B) :
    (η_ X Y ≫ c ▷ Y ≫ (λ_ Y).hom) ≫ ((ρ_ Y).inv ≫ Y ◁ b ≫ ε_ X Y) = b ≫ c := by
  calc (η_ X Y ≫ c ▷ Y ≫ (λ_ Y).hom) ≫ ((ρ_ Y).inv ≫ Y ◁ b ≫ ε_ X Y)
      = η_ X Y ≫ (c ▷ Y ≫ 𝟙_ B ◁ ((ρ_ Y).inv ≫ Y ◁ b)) ≫ (λ_ (Y ⊗ X)).hom ≫ ε_ X Y := by monoidal
    _ = η_ X Y ≫ (X ◁ ((ρ_ Y).inv ≫ Y ◁ b) ≫ c ▷ (Y ⊗ X)) ≫ (λ_ (Y ⊗ X)).hom ≫ ε_ X Y := by
      rw [whisker_exchange]
    _ = (ρ_ (𝟙_ B)).inv ≫ (η_ X Y ▷ 𝟙_ B ≫ (X ⊗ Y) ◁ b) ≫ (α_ X Y X).hom ≫
          (c ▷ (Y ⊗ X) ≫ 𝟙_ B ◁ ε_ X Y) ≫ (λ_ (𝟙_ B)).hom := by monoidal
    _ = (ρ_ (𝟙_ B)).inv ≫ (𝟙_ B ◁ b ≫ η_ X Y ▷ X) ≫ (α_ X Y X).hom ≫
          (X ◁ ε_ X Y ≫ c ▷ 𝟙_ B) ≫ (λ_ (𝟙_ B)).hom := by
      rw [whisker_exchange, whisker_exchange]
    _ = (ρ_ (𝟙_ B)).inv ≫ 𝟙_ B ◁ b ≫ ((λ_ X).hom ≫ (ρ_ X).inv) ≫ c ▷ 𝟙_ B ≫
          (λ_ (𝟙_ B)).hom := by
      simp only [Category.assoc, ExactPairing.evaluation_coevaluation_assoc]
    _ = b ≫ c := by monoidal

/-- **The four composites.**  For a vector and a covector of `X` there are an arrow into and an
arrow out of `X ⊗ Y` that compose with the two halves of the loop over `X` to the composite of
the vector and the covector, and with one another to its square. -/
theorem exists_transposes [BraidedCategory B] {X Y : B} [ExactPairing X Y] (b : 𝟙_ B ⟶ X)
    (c : X ⟶ 𝟙_ B) :
    ∃ (u : 𝟙_ B ⟶ X ⊗ Y) (w : X ⊗ Y ⟶ 𝟙_ B),
      η_ X Y ≫ w = b ≫ c ∧ u ≫ (β_ X Y).hom ≫ ε_ X Y = b ≫ c ∧
        u ≫ w = (λ_ (𝟙_ B)).inv ≫ ((b ≫ c) ⊗ₘ (b ≫ c)) ≫ (λ_ (𝟙_ B)).hom := by
  let b' := η_ X Y ≫ c ▷ Y ≫ (λ_ Y).hom
  let c' := (ρ_ Y).inv ≫ Y ◁ b ≫ ε_ X Y
  have hbc : b' ≫ c' = b ≫ c := transpose_comp_transpose b c
  refine ⟨(λ_ (𝟙_ B)).inv ≫ (b ⊗ₘ b'), (c ⊗ₘ c') ≫ (λ_ (𝟙_ B)).hom, ?_, ?_, ?_⟩
  · rw [← hbc]
    simp only [b', MonoidalCategory.tensorHom_def]
    monoidal
  · rw [← hbc]
    simp only [c', Category.assoc, BraidedCategory.braiding_naturality_assoc]
    simp only [braiding_tensorUnit_left, MonoidalCategory.tensorHom_def, Category.assoc]
    monoidal
  · conv_rhs => arg 2; arg 1; arg 2; rw [← hbc]
    simp only [Category.assoc, tensorHom_comp_tensorHom_assoc]

end Braided

open BordismB
open scoped Manifold ContDiff

/-- A disjoint union of closed manifolds is, in the bordism category, their monoidal product. -/
theorem mk_toBordism_sum {m : ℕ} (M N : ClosedOrientedManifold (m + 1)) :
    (Hom.mk (M.sum N).toBordism : ClosedOrientedManifold.empty m ⟶ _) =
      (λ_ (𝟙_ (ClosedOrientedManifold m))).inv ≫
        ((Hom.mk M.toBordism : ClosedOrientedManifold.empty m ⟶ _) ⊗ₘ
            (Hom.mk N.toBordism : ClosedOrientedManifold.empty m ⟶ _)) ≫
          (λ_ (𝟙_ (ClosedOrientedManifold m))).hom := by
  let dM := Manifold.OverHalfSpace.diffeomorph (m + 1) M.carrier ∞
  let dN := Manifold.OverHalfSpace.diffeomorph (m + 1) N.carrier ∞
  let d := Manifold.OverHalfSpace.diffeomorph (m + 1) (M.sum N).carrier ∞
  refine (Iso.eq_inv_comp (λ_ (𝟙_ (ClosedOrientedManifold m)))).2 (Eq.symm ?_)
  refine (Hom.mk_comp_ofDiffeo_eq (W := M.toBordism.sum N.toBordism)
    (W' := (M.sum N).toBordism) (BordismB.Equiv.of_forall
      ((Diffeomorph.sumCongrModel dM.symm dN.symm).trans d) ?_
      ?_ ?_))
  · have h₁ : (M.toBordism.orientation.sum N.toBordism.orientation).Preserves
        (M.orientation.sum N.orientation) (Sum.map dM.symm dN.symm) :=
      (Manifold.ModelChange.preserves_equiv_symm _ _ M.orientation).sumMap
        (Manifold.ModelChange.preserves_equiv_symm _ _ N.orientation)
    have h₂ : (M.sum N).orientation.Preserves (M.sum N).toBordism.orientation d :=
      Manifold.ModelChange.preserves_equiv _ _ _
    exact fun p => (h₂ _).comp (h₁ p) (d.mdifferentiable (by simp) _)
      ((Diffeomorph.sumCongrModel dM.symm dN.symm).mdifferentiable (by simp) p)
  all_goals rintro ⟨t, y | y⟩ <;> exact isEmptyElim y

/-- **One manifold with the value of the gauge theory.**  Let values of closed three-manifolds be
multiplicative on the disjoint union of two three-spheres, be, on composites through the
two-sphere and its reverse, products of a value of the first and a value of the second arrow,
and be non-zero on the three-sphere.  Then a connected manifold has as value that of the gauge
theory of every finite group. -/
theorem exists_connected_value_eq_partitionFunction {k : Type*} [Field k]
    (G : Type) [Group G] [Finite G] (value : ClosedOrientedManifold 3 → k)
    (hmul : value ((ClosedOrientedManifold.sphere 3).sum (ClosedOrientedManifold.sphere 3)) =
      value (ClosedOrientedManifold.sphere 3) * value (ClosedOrientedManifold.sphere 3))
    (h : (𝟙_ (ClosedOrientedManifold 2) ⟶
      ClosedOrientedManifold.sphere 2 ⊗ (ClosedOrientedManifold.sphere 2).reverse) → k)
    (e : (ClosedOrientedManifold.sphere 2 ⊗ (ClosedOrientedManifold.sphere 2).reverse ⟶
      𝟙_ (ClosedOrientedManifold 2)) → k)
    (hword : ∀ (M : ClosedOrientedManifold 3) f g,
      CategoryStruct.comp f g = (Hom.mk M.toBordism : 𝟙_ (ClosedOrientedManifold 2) ⟶ _) → value M = h f * e g)
    (hne : value (ClosedOrientedManifold.sphere 3) ≠ 0) :
    ∃ M₀ : ClosedOrientedManifold 3, ConnectedSpace M₀.carrier ∧
      value M₀ = (FiniteGauge.partitionFunction G M₀.carrier : k) := by
  obtain ⟨M₀, hconn, hZ, hloop⟩ := exists_circleSphere
  refine ⟨M₀, hconn, ?_⟩
  rw [hZ G, Rat.cast_one]
  obtain ⟨D, hβ, hg, -, ha⟩ := CGP.UnitBall.exists_ballCut
  obtain ⟨-, j₁, -, -, -, -, hglue, -⟩ := CGP.UnitBall.exists_isGluing_ballCut D hβ hg ha
  let S := ClosedOrientedManifold.sphere 3
  let b : 𝟙_ (ClosedOrientedManifold 2) ⟶ ClosedOrientedManifold.sphere 2 :=
    Hom.mk D.bordism.reverse
  let c : ClosedOrientedManifold.sphere 2 ⟶ 𝟙_ (ClosedOrientedManifold 2) := Hom.mk D.bordism
  have hbc : b ≫ c = Hom.mk S.toBordism := Hom.mk_comp_mk_eq_of_isGluing hglue
  obtain ⟨u, w, hin, hout, hboth⟩ :=
    exists_transposes (Y := (ClosedOrientedManifold.sphere 2).reverse) b c
  have h₁ := hword S _ w (hin.trans hbc)
  have h₂ := hword S u _ (hout.trans hbc)
  have h₃ := hword (S.sum S) u w (by
    rw [hboth, hbc]
    exact (mk_toBordism_sum S S).symm)
  rw [hmul] at h₃
  rw [hword M₀ _ _ hloop.symm]
  have hu : h u ≠ 0 := fun h0 => hne (h₂.trans (by rw [h0, zero_mul]))
  have hw : e w ≠ 0 := fun h0 => hne (h₁.trans (by rw [h0, mul_zero]))
  apply mul_right_cancel₀ (mul_ne_zero hu hw)
  rw [one_mul]
  linear_combination h₃ - (h (η_ (ClosedOrientedManifold.sphere 2)
    (ClosedOrientedManifold.sphere 2).reverse) * e w) * h₂ - value S * h₁

end FusionFieldTheory
