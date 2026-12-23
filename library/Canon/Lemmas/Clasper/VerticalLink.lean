/-
Vertical arcs over interior points of a manifold with boundary.
-/
import Canon.Lemmas.Clasper.SweptLink
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# The link of vertical arcs over interior points

Let `S` be a Hausdorff smooth manifold of finite dimension, possibly with boundary, and
`x 0, …, x (n - 1)` distinct points of its interior.  The constant paths at these points sweep a
link in the thickened manifold `S × [0, 1]`, the link of the vertical arcs `{x i} × [0, 1]`.  The
arcs are not tangent to the boundary of the thickened manifold because a bump function at `x i`
with support in the interior of `S` vanishes on the boundary of `S` and not at `x i`.

For a manifold without boundary this is `Clasper.trivialStringLink`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}

/-- At an interior point of a Hausdorff smooth manifold of finite dimension there is a smooth
function which vanishes on the boundary and not at the point: a bump function at the point whose
support lies in the interior, which is open. -/
theorem exists_boundary_function_of_mem_interior [FiniteDimensional ℝ E] [T2Space S]
    [IsManifold I ∞ S] {y : S} (hy : y ∈ I.interior S) :
    ∃ ρ : S → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧ (∀ z ∈ I.boundary S, ρ z = 0) ∧ ρ y ≠ 0 ∧ ρ y ≠ 0 := by
  have hopen : IsOpen (I.interior S) := I.isOpen_interior (n := ∞) (by simp)
  obtain ⟨f, hf, -⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := I) (hopen.mem_nhds hy)).mem_iff.1
      (hopen.mem_nhds hy)
  have h1 : f y ≠ 0 := by
    rw [f.eq_one]
    exact one_ne_zero
  refine ⟨f, f.contMDiff, fun z hz => ?_, h1, h1⟩
  by_contra hne
  have hzi : z ∈ I.interior S := hf (subset_closure hne)
  rw [← ModelWithCorners.compl_interior] at hz
  exact hz hzi

/-- The link of vertical arcs over distinct interior points `x 0, …, x (n - 1)` of a Hausdorff
smooth manifold of finite dimension, possibly with boundary: the `i`-th arc is `{x i} × [0, 1]`,
run upwards. -/
def verticalLink [FiniteDimensional ℝ E] [T2Space S] [IsManifold I ∞ S] (x : Fin n → S)
    (hx : Function.Injective x) (hint : ∀ i, x i ∈ I.interior S) :
    Link (I.prod (𝓡∂ 1)) (S × unitInterval)
      (fun e : Fin n × Bool => (x e.1, if e.2 then (1 : unitInterval) else 0)) 0 :=
  ofPaths (fun i _ => x i) (fun _ => contMDiff_const) (fun _ _ _ h => hx h) (fun i _ => hint i)
    (fun i => exists_boundary_function_of_mem_interior (hint i))

/-- The `i`-th arc of the link of vertical arcs is `t ↦ (x i, t)`. -/
theorem verticalLink_arc [FiniteDimensional ℝ E] [T2Space S] [IsManifold I ∞ S] (x : Fin n → S)
    (hx : Function.Injective x) (hint : ∀ i, x i ∈ I.interior S) (i : Fin n) (t : unitInterval) :
    (verticalLink x hx hint).arc i t = (x i, t) := rfl

end Clasper
