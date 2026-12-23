/-
Two p₁-structures differ by a map to the matrices of positive determinant.
-/
import Canon.Lemmas.Bordism.P1.MatrixHomotopy
import Canon.Lemmas.Bordism.P1.LinearFamily

/-!
# Maps to matrices act on the p₁-structures

The maps of a manifold to the matrices of positive determinant act on its p₁-structures, and any two
p₁-structures differ by such a map.

## Main definitions

* `Manifold.P1Lift.twistMap`: a p₁-structure turned by a map to the matrices of positive
  determinant.

## Main results

* `Manifold.P1Lift.homotopic_twistMap`: homotopic maps give homotopic p₁-structures.
* `Manifold.P1Lift.exists_eq_twistMap`: any two p₁-structures differ by a map.
-/

open scoped Manifold ContDiff
open Set Manifold.P1Lift.Smoothing

noncomputable section

namespace Manifold.P1Lift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section

variable [IsManifold I 1 M] {o : Orientation I M} {k : ℕ}

/-- A p₁-structure turned by a continuous map to the matrices of positive determinant. -/
def twistMap (φ : P1Lift o k) (g : C(M, PosDet)) : P1Lift o k :=
  φ.twist (fun x => g x) (continuous_subtype_val.comp g.continuous) fun x => (g x).2

/-- The values of a turned p₁-structure. -/
theorem twistMap_toFun (φ : P1Lift o k) (g : C(M, PosDet)) (x : M)
    (p : (Fin k → ℝ) × TangentSpace I x) :
    (φ.twistMap g).toFun x p = (g x : Matrix (Fin 3) (Fin 3) ℂ).mulVec (φ.toFun x p) := rfl

/-- On a manifold without boundary homotopic maps give homotopic p₁-structures. -/
theorem homotopic_twistMap [BoundarylessManifold I M] (φ : P1Lift o k) {g g' : C(M, PosDet)}
    (h : g.Homotopic g') : (φ.twistMap g).Homotopic (φ.twistMap g') := by
  obtain ⟨F⟩ := h
  refine ⟨fun t => φ.twistMap (F.curry t), congrArg φ.twistMap ?_, congrArg φ.twistMap ?_, ?_,
    fun t x hx => absurd
      (ModelWithCorners.Boundaryless.boundary_eq_empty (I := I) (M := M) ▸ hx) (notMem_empty x)⟩
  · ext1 x
    exact F.map_zero_left x
  · ext1 x
    exact F.map_one_left x
  · have h1 : Continuous fun q : unitInterval × (Fin k → ℝ) × TangentBundle I M =>
        (F (q.1, q.2.2.proj) : Matrix (Fin 3) (Fin 3) ℂ) :=
      continuous_subtype_val.comp (F.continuous.comp (continuous_fst.prodMk
        ((FiberBundle.continuous_proj E (TangentSpace I)).comp
          (continuous_snd.comp continuous_snd))))
    exact h1.matrix_mulVec (φ.continuous_toFun.comp continuous_snd)

end

/-- **Any two p₁-structures differ by a map** to the matrices of positive determinant. -/
theorem exists_eq_twistMap [IsManifold I ∞ M] {o : Orientation I M} {k : ℕ}
    (α β : P1Lift o k) : ∃ g : C(M, PosDet), β = α.twistMap g := by
  let F (_ : Unit) : P1Lift o k := α
  have ht : ∀ φ : P1Lift o k, Continuous (total fun _ : Unit => φ.toFun) := fun φ =>
    φ.continuous_toFun.comp continuous_snd
  have hc : Continuous fun x => ratio F (fun _ => β.toFun) ((), x) :=
    continuous_iff_continuousAt.2 fun x =>
      (continuousAt_ratio (F := F) (ht α) fun v _ => (ht β).continuousAt).comp
        (continuousAt_const.prodMk continuousAt_id)
  exact ⟨⟨fun x => ⟨_, hasPosDet_ratio (F := F) (fun _ => β) ((), x)⟩, hc.subtype_mk _⟩,
    ext_toFun (funext fun x => LinearMap.ext fun v =>
      ratio_mulVec (F := F) (B := fun _ => β.toFun) ((), x) v)⟩

end Manifold.P1Lift
