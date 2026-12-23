import Canon.Lemmas.BorderedFloer.DiagonalDiagram
import Canon.Lemmas.BorderedFloer.SolidTorusDiagram.Torus
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.Loops

/-!
# The diagonal diagram in the solid torus

The diagonal diagram of the holomorphic theory is drawn on the torus of two angles.  This torus is
the surface in the solid torus, and the curves are those of the bordered diagram there.

## Main definitions

* `BorderedFloer.BorderedDiagramTest.toSurface`: the surface.
* `BorderedFloer.BorderedDiagramTest.diagonalLoop`: the arcs as loops.

## Main results

* `BorderedFloer.BorderedDiagramTest.toSurface_diagonalLoop`: the loops agree.
* `BorderedFloer.BorderedDiagramTest.mem_range_diagonal`: the β-circles agree.
* `BorderedFloer.BorderedDiagramTest.toSurface_crossing`: the crossings agree.
* `BorderedFloer.BorderedDiagramTest.isLoopPair_diagonalLoop`: the loops run along the arcs.
-/

namespace BorderedFloer.BorderedDiagramTest

noncomputable section

open HeegaardFloer SolidTorus AnalyticDiagramTest FloerTheory.BorderedUniqueness
open Set Topology

/-- The angle of a point of the surface round the core. -/
def angle (p : surface) : Circle :=
  ⟨(p.1.1 : ℂ), mem_sphere_zero_iff_norm.2 (le_antisymm p.2.2 p.2.1)⟩

/-- The torus of two angles as the surface in the solid torus. -/
def toSurface : AngleTorus ≃ₜ surface where
  toFun q := ⟨polar ⟨1, zero_le_one, one_le_two⟩ q.2⁻¹ (q.1⁻¹ * q.2),
    by simp [surface, collar, core, norm_polar]⟩
  invFun p := AngleTorus.mk (angle p * p.1.2)⁻¹ (angle p)⁻¹
  left_inv q := by
    have h : angle ⟨polar ⟨1, zero_le_one, one_le_two⟩ q.2⁻¹ (q.1⁻¹ * q.2),
        by simp [surface, collar, core, norm_polar]⟩ = q.2⁻¹ :=
      Circle.ext (by simp [polar, angle])
    refine Prod.ext ((congrArg (fun u => (u * (q.1⁻¹ * q.2))⁻¹) h).trans ?_)
      ((congrArg (·⁻¹) h).trans (inv_inv _))
    simp
  right_inv p := by
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
    · show ((1 : ℝ) : ℂ) * (((angle p)⁻¹)⁻¹ : Circle) = p.1.1
      rw [inv_inv, Complex.ofReal_one, one_mul]
      rfl
    · show ((angle p * p.1.2)⁻¹)⁻¹ * (angle p)⁻¹ = p.1.2
      rw [inv_inv, mul_comm (angle p), mul_inv_cancel_right]
  continuous_toFun := Continuous.subtype_mk (continuous_polar continuous_const
    AngleTorus.continuous_snd.inv (AngleTorus.continuous_fst.inv.mul AngleTorus.continuous_snd))
    fun q => by simp [surface, collar, core, norm_polar]
  continuous_invFun := by
    have h : Continuous angle := Continuous.subtype_mk (by fun_prop) _
    exact AngleTorus.continuous_mk (by fun_prop) (by fun_prop)

/-- The arcs of the diagram as loops. -/
def diagonalLoop (s : Fin 2) (u : Circle) : AngleTorus :=
  if s = 0 then AngleTorus.mk u⁻¹ 1 else AngleTorus.mk 1 u⁻¹

/-- They are the loops in the solid torus. -/
theorem toSurface_diagonalLoop (s : Fin 2) (u : Circle) :
    (toSurface (diagonalLoop s u) : Space) = solidLoop s u := by
  have h1 : radius 0 = ⟨1, zero_le_one, one_le_two⟩ := Subtype.ext (by simp [radius])
  fin_cases s
  · show polar _ (1 : Circle)⁻¹ ((u⁻¹)⁻¹ * 1) = polar (radius 0) 1 u
    rw [h1, inv_one, inv_inv, mul_one]
  · show polar _ (u⁻¹)⁻¹ ((1 : Circle)⁻¹ * u⁻¹) = polar (radius 0) u u⁻¹
    rw [h1, inv_one, inv_inv, one_mul]

/-- The β-circles agree. -/
theorem mem_range_diagonal (q : AngleTorus) :
    q ∈ range diagonal ↔ (toSurface q : Space) ∈ range (solidBeta 0) := by
  have hpi : (-1 : Circle) = Circle.exp Real.pi :=
    Circle.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])
  rw [range_diagonal]
  constructor
  · intro h
    refine ⟨q.2⁻¹, ?_⟩
    show polar _ _ (-1) = polar _ _ (q.1⁻¹ * q.2)
    rw [show q.2 = q.1 * Circle.exp Real.pi from h, inv_mul_cancel_left, hpi]
  · rintro ⟨u, h⟩
    have h1 := (polar_eq_iff (r := ⟨1, zero_le_one, one_le_two⟩) one_pos).1 h
    show q.2 = q.1 * Circle.exp Real.pi
    rw [← hpi, h1.2.2, mul_inv_cancel_left]

/-- The crossings of the β-circle with the two arcs. -/
theorem toSurface_crossing :
    (toSurface (AngleTorus.mk (Circle.exp Real.pi) 1) : Space) = crossing 2 ∧
      (toSurface (AngleTorus.mk 1 (Circle.exp Real.pi)) : Space) = crossing 1 := by
  have hpi : (Circle.exp Real.pi)⁻¹ = Circle.exp Real.pi :=
    Circle.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])
  have h : (2 * Real.pi * (1 / 2) : ℝ) = Real.pi := by ring
  constructor <;> refine congrArg₂ (polar _) ?_ ?_
  · show (1 : Circle)⁻¹ = Circle.exp (2 * Real.pi * 0)
    simp
  · show (Circle.exp Real.pi)⁻¹ * 1 = Circle.exp (2 * Real.pi * (1 / 2 - 0))
    rw [hpi, mul_one, sub_zero, h]
  · show (Circle.exp Real.pi)⁻¹ = Circle.exp (2 * Real.pi * (1 / 2))
    rw [hpi, h]
  · show (1 : Circle)⁻¹ * Circle.exp Real.pi = Circle.exp (2 * Real.pi * (0 - 1 / 2))
    rw [inv_one, one_mul, zero_sub, mul_neg, h, Circle.exp_neg, hpi]

/-- The loops run along the arcs and leave backwards by their back ends. -/
theorem isLoopPair_diagonalLoop : IsLoopPair diagonalTorus diagonalLoop := by
  have hemb : ∀ {f : Circle → AngleTorus}, IsEmbedding f → IsEmbedding (fun u => f u⁻¹) ∧
      range (fun u => f u⁻¹) = range f := fun h =>
    ⟨h.comp (Homeomorph.inv Circle).isEmbedding, (Homeomorph.inv Circle).surjective.range_comp _⟩
  have hray : ∀ (q : Fin 4) (r : ℝ), Gluing.chartPolar diagonalTorus r (diagonalTorus.angle q) =
      AngleTorus.proj (r * (![1, -Complex.I, -1, Complex.I] : Fin 4 → ℂ) q) := fun q r => by
    have h : rotation.symm ((r : ℂ) * Complex.exp ((directions q : ℂ) * Complex.I)) =
        r * (![1, -Complex.I, -1, Complex.I] : Fin 4 → ℂ) q := by
      rw [turned_direction, rotation.symm_apply_eq]
      exact mul_left_comm _ _ _
    refine (congrArg (AngleTorus.chart (AngleTorus.mk 1 1)).symm h).trans ?_
    rw [AngleTorus.chart_symm_apply]
    exact congrArg₂ AngleTorus.mk (one_mul _) (one_mul _)
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), 2 * Real.pi * t ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (2 * Real.pi) by positivity)] with t ht
    have h := (lt_div_iff₀' Real.two_pi_pos).1 ht.2
    exact ⟨by have := ht.1; positivity, h⟩
  intro s
  fin_cases s
  · refine ⟨(hemb (isSmoothEmbedding_circles 1).1.isEmbedding).1,
      (hemb (isSmoothEmbedding_circles 1).1.isEmbedding).2,
      congrArg (AngleTorus.mk · 1) inv_one, hsmall.mono fun t ht => ⟨_, ht, ?_⟩⟩
    refine Eq.trans ?_ (hray 0 _).symm
    refine congrArg₂ AngleTorus.mk ?_ ?_ <;> simp [Circle.exp_neg]
  · refine ⟨(hemb (isSmoothEmbedding_circles 1).2.isEmbedding).1,
      (hemb (isSmoothEmbedding_circles 1).2.isEmbedding).2,
      congrArg (AngleTorus.mk 1) inv_one, hsmall.mono fun t ht => ⟨_, ht, ?_⟩⟩
    refine Eq.trans ?_ (hray 3 _).symm
    refine congrArg₂ AngleTorus.mk ?_ ?_ <;> simp [Circle.exp_neg]

end

end BorderedFloer.BorderedDiagramTest
