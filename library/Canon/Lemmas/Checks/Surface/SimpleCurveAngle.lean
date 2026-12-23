/-
The holonomy angle of a flat connection along a simple closed curve.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.Topology.AnnulusCore
import Canon.Surface.Curve
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The holonomy angle along a simple closed curve

Charles and Marché (p. 10) attach to an embedded circle `C` of a surface a function on the flat
connections with group `SU(2)`, the angle `arccos (tr g / 2)` of the holonomy `g` along `C`, and
remark that neither the base point nor the orientation of `C` matters.  So the subset `C` must
determine a free loop up to reversal.  This is shown here for `Surface.IsSimpleClosedCurve`; it
would fail for images of closed curves that are not embedded, such as a figure eight.

## Main results

* `Checks.SimpleCurve.homotopic_or_homotopic_inv`: two parametrisations of a simple closed curve
  are freely homotopic, possibly after reversing one of them.
* `Checks.SimpleCurve.existsUnique_angle`: the angle is well defined.
-/

open Set Topology

noncomputable section

namespace Checks.SimpleCurve

open FundamentalGroup

variable {X : Type*} [TopologicalSpace X]

/-- **Parametrisations of a simple closed curve** are freely homotopic up to reversal. -/
theorem homotopic_or_homotopic_inv {γ γ' : C(Circle, X)} (hγ : IsEmbedding γ)
    (hγ' : IsEmbedding γ') (h : range γ = range γ') :
    γ.Homotopic γ' ∨ (γ.comp Circle.invMap).Homotopic γ' := by
  let s : Circle ≃ₜ Circle :=
    hγ'.toHomeomorph.trans ((Homeomorph.setCongr h.symm).trans hγ.toHomeomorph.symm)
  have hs : γ.comp (s : C(Circle, Circle)) = γ' := ContinuousMap.ext fun z => by
    have h1 : hγ.toHomeomorph (s z) = ⟨γ' z, h ▸ mem_range_self z⟩ :=
      hγ.toHomeomorph.apply_symm_apply _
    exact congrArg Subtype.val h1
  have hinv : Circle.degree Circle.invMap = -1 := by
    rw [← Circle.degree_zpow (-1)]
    exact congrArg Circle.degree (ContinuousMap.ext fun z => (zpow_neg_one z).symm)
  rcases Circle.degree_homeomorph s with hd | hd
  · have h1 : (ContinuousMap.id Circle).Homotopic (s : C(Circle, Circle)) :=
      Circle.homotopic_of_degree_eq (Circle.degree_id.trans hd.symm)
    have h2 := (ContinuousMap.Homotopic.refl γ).comp h1
    rw [hs] at h2
    exact .inl h2
  · have h1 : Circle.invMap.Homotopic (s : C(Circle, Circle)) :=
      Circle.homotopic_of_degree_eq (hinv.trans hd.symm)
    have h2 := (ContinuousMap.Homotopic.refl γ).comp h1
    rw [hs] at h2
    exact .inr h2

/-- The angle of an element of `SU(2)` with the eigenvalues `exp (± i a)`, `0 ≤ a ≤ π`. -/
def angle (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) : ℝ :=
  Real.arccos ((g : Matrix (Fin 2) (Fin 2) ℂ).trace.re / 2)

/-- Conjugate elements have the same angle. -/
theorem angle_eq_of_isConj {g g' : Matrix.specialUnitaryGroup (Fin 2) ℂ} (h : IsConj g g') :
    angle g = angle g' := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 h
  have h1 : ((c * g * c⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ).trace = (g : Matrix (Fin 2) (Fin 2) ℂ).trace := by
    have h2 : ((c⁻¹ * (c * g) : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) = g := by rw [inv_mul_cancel_left]
    rw [← h2]
    exact Matrix.trace_mul_comm _ _
  rw [angle, angle, h1]

/-- An element and its inverse have the same angle. -/
theorem angle_inv (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) : angle g⁻¹ = angle g := by
  have h1 : ((g⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).trace =
      star (g : Matrix (Fin 2) (Fin 2) ℂ).trace :=
    Matrix.trace_conjTranspose _
  rw [angle, angle, h1]
  simp

/-- **The angle along a simple closed curve.**  For a flat connection, given by its holonomy
representation, all the elements of the fundamental group that run once around the curve, in
either direction and from any base point, have one angle. -/
theorem existsUnique_angle [PathConnectedSpace X] {C : Set X} (hC : Surface.IsSimpleClosedCurve C)
    {x : X} (ρ : FundamentalGroup X x →* Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ∃! a : ℝ, ∀ γ : C(Circle, X), IsEmbedding γ → range γ = C →
      ∀ g : FundamentalGroup X x, RepresentsLoop g γ → angle (ρ g) = a := by
  obtain ⟨γ, hγ, hγC⟩ := hC
  let γ₀ : C(Circle, X) := ⟨γ, hγ.continuous⟩
  obtain ⟨g₀, hg₀⟩ := exists_representsLoop x γ₀
  refine ⟨angle (ρ g₀), fun γ' hγ' hγ'C g hg => ?_, fun a ha => (ha γ₀ hγ hγC g₀ hg₀).symm⟩
  rcases homotopic_or_homotopic_inv (γ := γ₀) hγ hγ' (hγC.trans hγ'C.symm) with h | h
  · exact angle_eq_of_isConj (ρ.map_isConj (hg.isConj (hg₀.of_homotopic h)))
  · have h1 : RepresentsLoop g₀⁻¹ γ' :=
      (hg₀.inv (γ' := γ₀.comp Circle.invMap) fun z => rfl).of_homotopic h
    rw [angle_eq_of_isConj (ρ.map_isConj (hg.isConj h1)), map_inv, angle_inv]

end Checks.SimpleCurve
