/-
The signs that a system for triangles gives to framings with no unknown and one equation.
-/
import Canon.FloerApplications.ContactIndependence.TriangleOrientation
import Canon.Lemmas.FloerApplications.ContactIndependence.DeterminantSigns
import Canon.Lemmas.FloerApplications.Signs.KernelSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.OperatorLinear

/-!
# One-equation framings on the triangle

A regular triangle of index one has a kernel of dimension one, and a form that does not vanish on
it frames the operator.  Two such forms with one sign in a system of orientations have values of
one sign on the kernel; the opposite form has the opposite sign.  So the forms of sign one orient
the kernel.

## Main results

* `FarFloer.Signs.pos_of_triangleSign_eq`: forms of one sign have values of one sign.
* `FarFloer.Signs.sign_evalBorder_neg`: the opposite form.
* `FarFloer.Signs.exists_evalBorder_sign_eq_one`: some multiple of a framing form has sign one.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton FloerAnalysis
open FarFloer.ContactIndependence

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {oab : CoherentOrientation 𝒥ab Tα Tβ} {obc : CoherentOrientation 𝒥bc Tβ Tγ}
  {oac : CoherentOrientation 𝒥ac Tα Tγ} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Tα ∩ Tβ)}
  {o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G}
  {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)}
  {ψ : TriangleClass Tα Tβ Tγ (x : X) y v} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {r : StripRep d X} {b b' : StripBorder d} {η : ℝ × ℝ → Fin d → ℂ}

variable (hK : K ∈ 𝒦) (hr : IsOverTriangle r K ψ)
  (hb : b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
    (triangleForms d))
  (hbm : b.m = 0) (hbn : b.n = 1) (hη : η ∈ triangleSections d)
  (hDη : triangleOperator r K η = 0)
include hK hr hb hbm hbn hη hDη

/-- **Forms of one sign have values of one sign** on the kernel. -/
theorem pos_of_triangleSign_eq
    (hb' : b'.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hbm' : b'.m = 0) (hbn' : b'.n = 1) (he : o.sign ψ K r b' = o.sign ψ K r b)
    {i : Fin b.n} (hpos : 0 < b.Q η i) (j : Fin b'.n) : 0 < b'.Q η j := by
  have hlin := isLinearMap_triangleOperator r K
  have hne : b'.Q η j ≠ 0 := fun h0 => by
    have : η = 0 := eq_zero_of_Q_eq_zero (U0 := triangleSectionSubmodule d)
      (T0 := triangleTargetSubmodule d) hlin hb' hbm' hη hDη (funext fun k => by
        rw [Fin.ext (by omega : (k : ℕ) = j)]; exact h0)
    subst this
    have h1 := hb.2.2.2.1 0 0 (triangleSectionSubmodule d).zero_mem
    simp only [zero_smul] at h1
    exact hpos.ne' (congrFun h1 i)
  have h := o.sign_mul_relSign ψ K r b b' hK hr hb hb'
  have hs : relSign (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d) b b' = (SignType.sign ((b'.Q η j)⁻¹ * b.Q η i) : ℤ) :=
    relSign_eq_sign_of_kernel (U0 := triangleSectionSubmodule d)
      (T0 := triangleTargetSubmodule d) hlin hb hb' hbm hbn hbm' hbn' hη hDη i j hne
  rw [hs, he] at h
  rcases o.sign_eq_one_or ψ K r b hK hr hb with e | e <;> rw [e] at h <;>
    rcases lt_or_gt_of_ne hne with hneg | hp <;>
    first
    | exact hp
    | (have hm : (b'.Q η j)⁻¹ * b.Q η i < 0 := mul_neg_of_neg_of_pos (inv_lt_zero.2 hneg) hpos
       rw [sign_neg hm] at h
       simp at h)

omit hbm hbn in
/-- The form with the opposite values has the opposite sign. -/
theorem sign_evalBorder_neg {p₀ : ℝ × ℝ} {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hbe : b = Continuation.evalBorder p₀ ℓ)
    (hb' : (Continuation.evalBorder p₀ (-ℓ)).IsFraming (triangleOperator r K) (triangleSections d)
      (triangleTargets d) (triangleForms d)) (hne : ℓ (η p₀) ≠ 0) :
    o.sign ψ K r (Continuation.evalBorder p₀ (-ℓ)) =
      -o.sign ψ K r (Continuation.evalBorder p₀ ℓ) := by
  subst hbe
  have hs : relSign (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d) (Continuation.evalBorder p₀ ℓ) (Continuation.evalBorder p₀ (-ℓ)) =
        (SignType.sign (((-ℓ) (η p₀))⁻¹ * ℓ (η p₀)) : ℤ) :=
    relSign_eq_sign_of_kernel (U0 := triangleSectionSubmodule d) (T0 := triangleTargetSubmodule d)
      (isLinearMap_triangleOperator r K) hb hb' rfl rfl rfl rfl hη hDη (0 : Fin 1) (0 : Fin 1)
      (show (-ℓ) (η p₀) ≠ 0 by simpa using hne)
  rw [o.sign_mul_relSign ψ K r _ _ hK hr hb hb', hs, neg_apply, inv_neg, neg_mul,
    inv_mul_cancel₀ hne]
  simp

omit hbm hbn in
/-- Of a framing form and the opposite one, one has the sign one. -/
theorem exists_evalBorder_sign_eq_one {p₀ : ℝ × ℝ} {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hbe : b = Continuation.evalBorder p₀ ℓ)
    (hb' : (Continuation.evalBorder p₀ (-ℓ)).IsFraming (triangleOperator r K) (triangleSections d)
      (triangleTargets d) (triangleForms d)) (hne : ℓ (η p₀) ≠ 0) :
    o.sign ψ K r (Continuation.evalBorder p₀ ℓ) = 1 ∨
      o.sign ψ K r (Continuation.evalBorder p₀ (-ℓ)) = 1 := by
  have hneg := sign_evalBorder_neg (o := o) (ψ := ψ) hK hr hb hη hDη hbe hb' hne
  rcases o.sign_eq_one_or ψ K r _ hK hr hb with e | e
  · exact Or.inl (hbe ▸ e)
  · exact Or.inr (hneg.trans (by rw [← hbe, e]; rfl))

end FarFloer.Signs
