/-
Signs of borders with one column for operators over the triangle.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.DeterminantSigns
import Canon.Lemmas.FloerApplications.Signs.ColumnBorder
import Canon.Lemmas.FloerApplications.Signs.Triangle.OperatorLinear

/-!
# Signs of borders with one column

An operator over the triangle is bordered by a column and one equation in the unknown and the
multiple of the column.  Two equations have the signs of their values on a common solution: those of
one sign are positive on the same solutions.

## Main results

* `FarFloer.Signs.columnBorder_transport`: another frame.
* `FarFloer.Signs.sign_columnBorder_eq_mul`: the quotient of two signs.
* `FarFloer.Signs.pos_of_sign_columnBorder_eq`: equations of one sign.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton FloerAnalysis
open FarFloer.ContactIndependence

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*}

/-- A border by a column and the value of a form at a point, read in another frame. -/
theorem columnBorder_transport (r r' : StripRep d X) (e : ℝ × ℝ → Fin d → ℂ) (p₀ : ℝ × ℝ)
    (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) (α : ℝ) :
    (columnBorder e (fun w => ℓ (w p₀)) α : StripBorder d).transport (r.reframe r' 0)
        (r'.reframe r 0) =
      columnBorder (r.reframe r' 0 e)
        (fun w => ℓ.comp ((r.coframe p₀).comp (r'.frame p₀)) (w p₀)) α := by
  have e₂ : ∀ ξ : ℝ × ℝ → Fin d → ℂ, ℓ (r'.reframe r 0 ξ p₀) =
      ℓ.comp ((r.coframe p₀).comp (r'.frame p₀)) (ξ p₀) := fun ξ => by simp [StripRep.reframe]
  simp only [columnBorder, Border.transport, e₂]
  rfl

variable [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {Tα Tβ Tγ : Set X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}
  (o : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦)
  {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)}
  {ψ : TriangleClass Tα Tβ Tγ (x : X) y v} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {r : StripRep d X} (hK : K ∈ 𝒦) (hr : IsOverTriangle r K ψ) {e : ℝ × ℝ → Fin d → ℂ}
  {q q' : (ℝ × ℝ → Fin d → ℂ) → ℝ} {α α' : ℝ}
  (hf : (columnBorder e q α : StripBorder d).IsFraming (triangleOperator r K) (triangleSections d)
    (triangleTargets d) (triangleForms d))
  (hg : (columnBorder e q' α' : StripBorder d).IsFraming (triangleOperator r K)
    (triangleSections d) (triangleTargets d) (triangleForms d))
  {u : ℝ × ℝ → Fin d → ℂ} (hu : u ∈ triangleSections d) {c : ℝ}
  (hk : triangleOperator r K u + c • e = 0)
include hK hr hf hg hu hk

/-- **Two equations with one column** have signs that differ by that of the quotient of their values
on a solution. -/
theorem sign_columnBorder_eq_mul (hne : q' u + α' * c ≠ 0) :
    o.sign ψ K r (columnBorder e q' α') = o.sign ψ K r (columnBorder e q α) *
      (SignType.sign ((q' u + α' * c)⁻¹ * (q u + α * c)) : ℤ) := by
  rw [o.sign_mul_relSign ψ K r _ _ hK hr hf hg]
  congr 1
  exact relSign_columnBorder (U0 := triangleSectionSubmodule d) (T0 := triangleTargetSubmodule d)
    (isLinearMap_triangleOperator r K) hf hg hu hk hne

/-- **Equations of one sign** are positive on the same solutions. -/
theorem pos_of_sign_columnBorder_eq
    (he : o.sign ψ K r (columnBorder e q' α') = o.sign ψ K r (columnBorder e q α))
    (hpos : 0 < q u + α * c) : 0 < q' u + α' * c := by
  have hz : ∀ {k : (ℝ × ℝ → Fin d → ℂ) → ℝ} {β : ℝ},
      (columnBorder e k β : StripBorder d).IsFraming (triangleOperator r K) (triangleSections d)
        (triangleTargets d) (triangleForms d) → k 0 = 0 := fun {k β} h => by
    have h1 : k ((0 : ℝ) • (0 : ℝ × ℝ → Fin d → ℂ)) = 0 * k 0 :=
      congrFun (h.2.2.2.1 0 0 (triangleSectionSubmodule d).zero_mem) (0 : Fin 1)
    simpa using h1
  have hne : q' u + α' * c ≠ 0 := fun h0 => by
    obtain ⟨_, -, huniq⟩ := hg.2.2.2.2 0 (triangleTargetSubmodule d).zero_mem (0 : Fin 1 → ℝ)
    have h1 := huniq (u, fun _ => c) ⟨hu, (extend_columnBorder _).trans
      (Prod.ext hk (funext fun _ => h0))⟩
    have h3 : triangleOperator r K 0 = 0 := (isLinearMap_triangleOperator r K).map_zero
    have h2 := huniq (0, fun _ => 0) ⟨(triangleSectionSubmodule d).zero_mem,
      (extend_columnBorder _).trans (Prod.ext (by simp [h3]) (funext fun _ => by simp [hz hg]))⟩
    obtain ⟨rfl, hc⟩ := Prod.mk.inj (h1.trans h2.symm)
    obtain rfl : c = 0 := congrFun hc (0 : Fin 1)
    simp [hz hf] at hpos
  have h := sign_columnBorder_eq_mul o hK hr hf hg hu hk hne
  rw [he] at h
  rcases o.sign_eq_one_or ψ K r _ hK hr hf with e' | e' <;> rw [e'] at h <;>
    rcases lt_or_gt_of_ne hne with hneg | hp <;>
    first
    | exact hp
    | (rw [sign_neg (mul_neg_of_neg_of_pos (inv_lt_zero.2 hneg) hpos)] at h
       simp at h)

end FarFloer.Signs
