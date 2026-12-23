/-
Lemmas only: an evaluation read on the triangle at the middle corner.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.DeterminantSigns
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberFraming
import Canon.Lemmas.FloerApplications.Signs.GluedCutSign

/-!
# The evaluation at the middle corner

The border of an evaluation at a point of a disc, read on the triangle at the middle corner and
followed by the empty border, is the evaluation at the corner point of that point moved down.  So
splicing there gives that evaluation the sign of the disc times that of the triangle, turned by
the degree of the first corner.

## Main results

* `FarFloer.Signs.cornerBorder_evalBorder_append_noBorder`: the border.
* `FarFloer.Signs.exists_sign_glueCorner_eval`: the sign of the evaluation.
-/

open scoped Manifold ContDiff Topology
open HeegaardFloer FloerAnalysis
open FloerAnalysis.Continuation (evalBorder)
open FloerAnalysis.Orientation (noBorder)
open FarFloer.ContactIndependence (TriangleOrientation IsOverTriangle IsTriangleStatic
  triangleOperator triangleSections triangleTargets triangleForms cornerPoint cornerRep)
open FarFloer.ContactIndependence.TriangleOrientation (glueCorner cornerBorder)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The evaluation of a disc at the middle corner followed by the empty border of a triangle is
the evaluation at the moved corner point. -/
theorem cornerBorder_evalBorder_append_noBorder (r' : StripRep d X)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (p₀ : ℝ × ℝ) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) (T : ℝ) :
    (cornerBorder r' J (evalBorder p₀ ℓ) T).append (noBorder d) =
      evalBorder (cornerPoint (p₀.1, p₀.2 - 2 * T)) ℓ := by
  show (⟨0, 1, _, fun u => Fin.append
      (fun _ : Fin 1 => ℓ (u (cornerPoint (p₀.1, p₀.2 - 2 * T)))) Fin.elim0, _⟩ : StripBorder d) =
    ⟨0, 1, Fin.elim0, fun u _ => ℓ (u (cornerPoint (p₀.1, p₀.2 - 2 * T))), 0⟩
  refine border_ext (funext fun u => funext fun i => ?_)
  obtain rfl : i = Fin.castAdd 0 (0 : Fin 1) := Fin.ext (by have := i.isLt; simp)
  rw [Fin.append_left]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {oab : CoherentOrientation 𝒥ab Tα Tβ} {obc : CoherentOrientation 𝒥bc Tβ Tγ}
  {oac : CoherentOrientation 𝒥ac Tα Tγ} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Tα ∩ Tβ)}
  {x : ↥(Tα ∩ Tβ)} {y' y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)}

/-- **Splicing an evaluation at the middle corner.**  Late in the neck the moved evaluation has
the sign of the disc times that of the triangle, turned by the degree of the first corner. -/
theorem exists_sign_glueCorner_eval
    (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
    {ψ : TriangleClass Tα Tβ Tγ (x : X) y v} {φ : WhitneyClass Tβ Tγ (y' : X) y}
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {r r' : StripRep d X} {p₀ : ℝ × ℝ}
    {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} {R : ℝ} (hJ : Jbc ∈ 𝒥bc) (hK : K ∈ 𝒦)
    (hr : IsOverTriangle r K ψ) (hr' : r'.IsOver φ) (hst : IsTriangleStatic r K Jab Jbc Jac R)
    (hst' : r'.IsStaticBeyond R)
    (hseam : ∀ s ∈ Set.Icc (0 : ℝ) 1, r'.frame (s, R) = (cornerRep r K).frame (s, -R))
    (hb : (noBorder d).IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hb' : (evalBorder p₀ ℓ).IsFraming (r'.operator Jbc) (stripSections d) (stripTargets d)
      (stripForms d)) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ χ : TriangleClass Tα Tβ Tγ (x : X) y' v,
      IsOverTriangle (glueCorner r r' Jbc T) K χ →
        o.sign χ K (glueCorner r r' Jbc T) (evalBorder (cornerPoint (p₀.1, p₀.2 - 2 * T)) ℓ) =
          (-1) ^ (o.degree x).val *
            (obc.sign φ Jbc r' (evalBorder p₀ ℓ) * o.sign ψ K r (noBorder d)) := by
  obtain ⟨T₀, hT₀⟩ := o.hasCornerLaw x ψ φ K r r' (noBorder d) (evalBorder p₀ ℓ) R hJ hK hr hr'
    hst hst' hseam hb hb'
  refine ⟨T₀, fun T hT χ hχ => ?_⟩
  have h := hT₀ T hT χ hχ
  rw [cornerBorder_evalBorder_append_noBorder] at h
  refine h.trans ?_
  simp [TriangleOrientation.toTriangleDeterminantOrientation, StripRep.gluingSign,
    show (noBorder d).m = 0 from rfl, show (noBorder d).n = 0 from rfl,
    show (evalBorder p₀ ℓ).m = 0 from rfl, show (evalBorder p₀ ℓ).n = 1 from rfl]

end FarFloer.Signs

end
