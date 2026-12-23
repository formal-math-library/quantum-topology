/-
Figures of drawings given by their curves, and sheared fillings and closings on the sphere.
-/
import Canon.Homfly.GraphBasis.Proofs.Closing.Glued
import Canon.Homfly.GraphBasis.Proofs.Pairing.ClosingChart
import Canon.Homfly.GraphBasis.Proofs.Pairing.SheetChart

/-!
# Gluing of sheared fillings and closings

A drawing read through a chart is given by curves and normals in space.  A filling and a closing
by sheared drawings with the same marks glue on the three-sphere to a cobordism whose weight
depends on the surface alone, with the graph of any drawing of space having their figures.

## Main definitions

* `SkeinStructure.GraphBasis.Pairing.curveFigure`: the strands given by curves and normals.

## Main results

* `SkeinStructure.GraphBasis.Pairing.image_strands_eq_curveFigure`: the strands of a drawing.
* `SkeinStructure.GraphBasis.Pairing.exists_weight_isGluing`: the gluing.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB Set Function DGGPR
open DGGPR.StateSpace.SphereGluing (near far turnInv)

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis.Pairing

variable {C : Type u} {R : Type*}

/-- The coloured points with tangent and framing directions of curves with normals. -/
def curveFigure (γ ν : R → ℝ → ℝ × ℝ × ℝ) (dir : R → Bool) (col : R → C) (S : R → Set ℝ) :
    Set (Σ x : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × C) :=
  {z | ∃ r, ∃ s ∈ S r, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = ⟨γ r s, ((a * outward (dir r)) • deriv (γ r) s : ℝ × ℝ × ℝ),
      (b • ν r s + c • deriv (γ r) s : ℝ × ℝ × ℝ), col r⟩}

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The strands of a drawing read through a chart** are those of its curves and normals. -/
theorem image_strands_eq_curveFigure {A B : Boundary C} (D : Diagram A B)
    {α : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hα : Differentiable ℝ α)
    {γ ν : Fin D.graph.ribbons → ℝ → ℝ × ℝ × ℝ} (hγ : ∀ r s, α (D.strand r s) = γ r s)
    (hν : ∀ r s, ∃ κ > (0 : ℝ), fderiv ℝ α (D.strand r s) (D.framing r s) = κ • ν r s)
    (P : Set (ℝ × ℝ × ℝ))
    {S : Fin D.graph.ribbons → Set ℝ} (hS : ∀ r s, s ∈ Icc (0 : ℝ) 1 ∧ D.strand r s ∈ P ↔ s ∈ S r)
    (F : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow C)) :
    (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) α ({z | z ∈ D.figure.1 ∧ z.1 ∈ P}, F)).1 =
      curveFigure γ ν D.graph.dir D.colouring.ribbon S := by
  have hd : ∀ r s, deriv (γ r) s = fderiv ℝ α (D.strand r s) (deriv (D.strand r) s) := fun r s => by
    rw [← show α ∘ D.strand r = γ r from funext (hγ r)]
    exact fderiv_comp_deriv s (hα _)
      (((D.strand_contDiff r).differentiable (by simp)) s)
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨⟨r, s, hs, a, ha, b, hb, c, rfl⟩, hP⟩, rfl⟩
    obtain ⟨κ, hκ, hk⟩ := hν r s
    refine ⟨r, s, (hS r s).1 ⟨hs, hP⟩, a, ha, b * κ, mul_pos hb hκ, c, ?_⟩
    simp only [mfderiv_eq_fderiv, hd]
    rw [mul_smul b κ, ← hk]
    exact Sigma.ext (hγ r s) (heq_of_eq (Prod.ext (map_smul _ _ _)
      (Prod.ext ((map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _)))
        rfl)))
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    obtain ⟨hs', hP⟩ := (hS r s).2 hs
    obtain ⟨κ, hκ, hk⟩ := hν r s
    refine ⟨_, ⟨⟨r, s, hs', a, ha, b / κ, div_pos hb hκ, c, rfl⟩, hP⟩, ?_⟩
    rw [show b • ν r s = (b / κ) • fderiv ℝ α (D.strand r s) (D.framing r s) by
      rw [hk, smul_smul, div_mul_cancel₀ _ hκ.ne']]
    simp only [mfderiv_eq_fderiv, hd]
    exact Sigma.ext (hγ r s) (heq_of_eq (Prod.ext (map_smul _ _ _)
      (Prod.ext ((map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _)))
        rfl)))

variable {G n : ℕ} {place : Fin n → {q : ℝ × ℝ // q ∈ Model.flat G}}
  {v : {v : ℝ × ℝ // v ≠ 0}} {row : Fin n → C × Bool}

/-- **A filling and a closing by sheared drawings glue on the sphere.**  The weight depends on
the marked surface alone. -/
theorem exists_weight_isGluing (l : Model.Lagrangian G) (hplace : Function.Injective place) :
    ∃ w : ℤ, ∀ {BA : Boundary C} {DA : Diagram Boundary.empty BA} {o a : ℝ × ℝ} {c : ℝ}
      {lift : ℝ × ℝ → ℝ} (hA : Model.IsFillingShear G place v row o a c lift DA)
      {AB : Boundary C} {DB : Diagram AB Boundary.empty} {o' a' : ℝ × ℝ} {c' : ℝ}
      {lift' : ℝ × ℝ → ℝ} (hB : IsClosingShear place v row o' a' c' lift' DB)
      (_ : (DA.support ∩ openCube).Nonempty) (_ : (DB.support ∩ openCube).Nonempty)
      (T : InManifold C (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation))
      (_ : T.support = Model.shearMap G o a c lift '' DA.support ∪
        closingShear G o' a' c' lift' '' DB.support)
      (_ : {z ∈ T.strands | z.1 ∉ range (Model.toSpace G ∘ (Model.bordism G).outEnd)} =
        (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) (Model.shearMap G o a c lift)
            ({z ∈ DA.figure.1 | z.1 ∈ openCube}, DA.figure.2)).1 ∪
          (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) (closingShear G o' a' c' lift')
            ({z ∈ DB.figure.1 | z.1 ∈ openCube}, DB.figure.2)).1)
      (_ : T.coupons =
        (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) (Model.shearMap G o a c lift)
            ({z ∈ DA.figure.1 | z.1 ∈ openCube}, DA.figure.2)).2 ∪
          (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) (closingShear G o' a' c' lift')
            ({z ∈ DB.figure.1 | z.1 ∈ openCube}, DB.figure.2)).2),
      ∃ X : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
          (S' := (DecoratedSurface.empty : DecoratedSurface C)) (BordismB.sphere 2),
        (Model.fillingCobordism l hplace hA).IsGluing (closingCobordism l hplace hB)
            ⟨BordismB.sphere 2, X, w⟩ ∧
          X.figure = ManifoldFigure.map (𝓡∂ (2 + 1)) near T.figure := by
  let S : DecoratedSurface C := Model.markedSurface G l place hplace v row
  obtain ⟨β, hβ, -⟩ := S.isLagrangian
  refine ⟨-β.maslovIndexB
    ((Model.bordism G).pushLagrangian (DecoratedSurface.empty : DecoratedSurface C).lagrangian)
    S.lagrangian
    ((Model.Outside.bordism G).pullLagrangian
      (DecoratedSurface.empty : DecoratedSurface C).lagrangian),
    fun {BA DA o a c lift} hA {AB DB o' a' c' lift'} hB hneA hneB T hsupp hfst hsnd => ?_⟩
  obtain ⟨p, hp⟩ := hneA
  obtain ⟨q, hq⟩ := hneB
  have hA' : (Model.fillingNhd G o a c lift).Nonempty := ⟨p, hp.2, hA.mem_openSolid p hp⟩
  have hB' : (closingNhd G o' a' c' lift').Nonempty := ⟨q, hq.2, hB.notMem_solid q hq⟩
  obtain ⟨T', X, m, hgl, hcl, hT'⟩ := exists_isGluing_of_reading
    (A := Model.fillingCobordism l hplace hA) (B := closingCobordism l hplace hB)
    (Model.Outside.isGluing_sphere G) (Model.contMDiff_toSpace G)
    (Model.Outside.contMDiff_toSpace G) (fun x hx => toSpace_ne_zero_of_mem_support hB hx) T
    (hsupp.trans (congrArg₂ (· ∪ ·) (Model.image_support_fillingGraph hA).symm
      (image_support_closingGraph hB).symm))
    (hfst.trans (congrArg₂ (fun F F' => F.1 ∪ F'.1) (Model.map_figure_fillingGraph hA hA').symm
      (map_figure_closingGraph hB hB').symm))
    (hsnd.trans (congrArg₂ (fun F F' => F.2 ∪ F'.2) (Model.map_figure_fillingGraph hA hA').symm
      (map_figure_closingGraph hB hB').symm))
  obtain ⟨j₁, j₂, hj, hs, hf, hc, -⟩ := hgl
  refine ⟨X, ⟨j₁, j₂, hj, hs, hf, hc, β, hβ, ?_⟩, hcl.symm.trans hT'⟩
  show -_ = (0 : ℤ) + 0 - _
  rw [zero_add, zero_sub]
  rfl

end SkeinStructure.GraphBasis.Pairing

end
