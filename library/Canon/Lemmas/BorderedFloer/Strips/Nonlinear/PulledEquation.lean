/-
A first order equation pulled back by a family of fibre coordinates.
-/
import Canon.Lemmas.FloerAnalysis.TR.StripEquation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Pulled back equations

In coordinates `U = P (x, η)` along a piece of the strip the equation `∂U/∂s + j ∂U/∂t = 0`, with
`j` depending on the point, a parameter and the value, becomes
`∂η/∂s + a ∂η/∂t + b = 0`, with `a` the conjugate of `j` by the fibre derivative of `P` and `b`
the equation of the members `x ↦ P (x, η)` read back by it.

## Main definitions

* `BorderedFloer.Strips.pullLead`, `BorderedFloer.Strips.pullZero`: the coefficients.

## Main results

* `BorderedFloer.Strips.pulled_equation`: the change of the equation.
* `BorderedFloer.Strips.contDiffOn_pullLead`, `BorderedFloer.Strips.contDiffOn_pullZero`:
  smoothness.
* `BorderedFloer.Strips.pullLead_sq`: complex structures are pulled back.
-/

open scoped ContDiff Topology
open Set FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips

variable {d : ℕ} {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The leading coefficient in the coordinates `P`. -/
def pullLead (P : ℝ × ℝ → (Fin d → ℂ) → (Fin d → ℂ)) (j : TR.LeadCoeff d Q) :
    TR.LeadCoeff d Q := fun x z =>
  (fderiv ℝ (P x) z.2).inverse.comp ((j x (z.1, P x z.2)).comp (fderiv ℝ (P x) z.2))

/-- The term of order zero in the coordinates `P`, the partial derivatives taken within `S`. -/
def pullZero (S : Set (ℝ × ℝ)) (P : ℝ × ℝ → (Fin d → ℂ) → (Fin d → ℂ)) (j : TR.LeadCoeff d Q) :
    TR.ZeroCoeff d Q := fun x z =>
  (fderiv ℝ (P x) z.2).inverse (fderivWithin ℝ (fun y => P y z.2) S x (1, 0) +
    j x (z.1, P x z.2) (fderivWithin ℝ (fun y => P y z.2) S x (0, 1)))

variable {S : Set (ℝ × ℝ)} {B : Set (Fin d → ℂ)} {P : ℝ × ℝ → (Fin d → ℂ) → (Fin d → ℂ)}
  {j : TR.LeadCoeff d Q}

/-- The fibre derivative and the derivative along the strip of smooth coordinates are parts of
their derivative. -/
theorem fibre_deriv_eq (hS : UniqueDiffOn ℝ S) (hB : IsOpen B)
    (hP : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin d → ℂ) =>
      P q.1 q.2) (S ×ˢ B)) {x : ℝ × ℝ} (hx : x ∈ S)
    {v : (Fin d → ℂ)} (hv : v ∈ B) :
    HasFDerivAt (P x) ((fderivWithin ℝ (fun q : (ℝ × ℝ) × (Fin d → ℂ) =>
      P q.1 q.2) (S ×ˢ B) (x, v)).comp
        (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ))) v ∧
      fderivWithin ℝ (fun y => P y v) S x =
        (fderivWithin ℝ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => P q.1 q.2) (S ×ˢ B) (x, v)).comp
          (ContinuousLinearMap.inl ℝ (ℝ × ℝ) (Fin d → ℂ)) := by
  have h := ((hP (x, v) ⟨hx, hv⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  refine ⟨(h.comp v (hasFDerivAt_prodMk_right x v).hasFDerivWithinAt
    fun w (hw : w ∈ B) => (⟨hx, hw⟩ : (x, w) ∈ S ×ˢ B)).hasFDerivAt (hB.mem_nhds hv), ?_⟩
  exact (h.comp x (hasFDerivAt_prodMk_left x v).hasFDerivWithinAt
    fun y (hy : y ∈ S) => (⟨hy, hv⟩ : (y, v) ∈ S ×ˢ B)).fderivWithin (hS x hx)

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
/-- **The pulled back equation.**  The equation of `P (·, η)` is the fibre derivative of `P`
applied to the pulled back equation of `η`. -/
theorem pulled_equation (hS : UniqueDiffOn ℝ S) (hB : IsOpen B)
    (hP : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => P q.1 q.2) (S ×ˢ B))
    (hinv : ∀ x ∈ S, ∀ v ∈ B, (fderiv ℝ (P x) v).IsInvertible) {η : ℝ × ℝ → (Fin d → ℂ)} {x : ℝ × ℝ}
    (hx : x ∈ S) (hη : MapsTo η S B) (hd : DifferentiableWithinAt ℝ η S x) (c : Q) :
    fderivWithin ℝ (fun y => P y (η y)) S x (1, 0) +
        j x (c, P x (η x)) (fderivWithin ℝ (fun y => P y (η y)) S x (0, 1)) =
      fderiv ℝ (P x) (η x) (TR.jetExpr (pullLead P j) (pullZero S P j) x
        (c, η x, fderivWithin ℝ η S x (1, 0), fderivWithin ℝ η S x (0, 1))) := by
  set D := fderivWithin ℝ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => P q.1 q.2) (S ×ˢ B) (x, η x)
  obtain ⟨h2, h1⟩ := fibre_deriv_eq hS hB hP hx (hη hx)
  have hc : ∀ w, fderivWithin ℝ (fun y => P y (η y)) S x w =
      fderivWithin ℝ (fun y => P y (η x)) S x w + fderiv ℝ (P x) (η x) (fderivWithin ℝ η S x w) :=
    fun w => by
    have h : HasFDerivWithinAt (fun y => P y (η y))
        (D.comp ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod (fderivWithin ℝ η S x))) S x :=
      ((hP (x, η x) ⟨hx, hη hx⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp
        (f := fun y => (y, η y)) x
        ((hasFDerivWithinAt_id x S).prodMk hd.hasFDerivWithinAt) fun y (hy : y ∈ S) =>
          (⟨hy, hη hy⟩ : (y, η y) ∈ S ×ˢ B)
    rw [h.fderivWithin (hS x hx), h1, h2.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, ← map_add]
    congr 1
    simp
  rw [hc, hc]
  simp only [TR.jetExpr, pullLead, pullZero, map_add, ContinuousLinearMap.comp_apply,
    (hinv x hx _ (hη hx)).self_apply_inverse]
  abel

/-- The fibre derivative, its inverse and the value depend smoothly on the point. -/
theorem contDiffOn_fibre (hS : UniqueDiffOn ℝ S) (hB : IsOpen B)
    (hP : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => P q.1 q.2) (S ×ˢ B))
    (hinv : ∀ x ∈ S, ∀ v ∈ B, (fderiv ℝ (P x) v).IsInvertible) {U : Set Q} :
    ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × Q × (Fin d → ℂ) => fderiv ℝ (P q.1) q.2.2) (S ×ˢ U ×ˢ B) ∧
      ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × Q × (Fin d → ℂ) => (fderiv ℝ (P q.1) q.2.2).inverse)
        (S ×ˢ U ×ˢ B) ∧
      ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × Q × (Fin d → ℂ) => P q.1 q.2.2) (S ×ˢ U ×ˢ B) := by
  have hσ : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × Q × (Fin d → ℂ) => (q.1, q.2.2)) (S ×ˢ U ×ˢ B) :=
    (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn
  have hm : MapsTo (fun q : (ℝ × ℝ) × Q × (Fin d → ℂ) => (q.1, q.2.2)) (S ×ˢ U ×ˢ B) (S ×ˢ B) :=
    fun q hq => ⟨hq.1, hq.2.2⟩
  have hd := (((hP.fderivWithin (hS.prod hB.uniqueDiffOn) (by simp)).comp hσ hm).clm_comp
    (contDiffOn_const (c := ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ)))).congr fun q hq =>
      (fibre_deriv_eq hS hB hP hq.1 hq.2.2).1.fderiv
  exact ⟨hd, fun q hq => ((hinv _ hq.1 _ hq.2.2).contDiffAt_map_inverse
    (n := ∞)).comp_contDiffWithinAt
    (f := fun q : (ℝ × ℝ) × Q × (Fin d → ℂ) => fderiv ℝ (P q.1) q.2.2) q (hd q hq), hP.comp hσ hm⟩

/-- The pulled back leading coefficient is smooth. -/
theorem contDiffOn_pullLead (hS : UniqueDiffOn ℝ S) (hB : IsOpen B)
    (hP : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => P q.1 q.2) (S ×ˢ B))
    (hinv : ∀ x ∈ S, ∀ v ∈ B, (fderiv ℝ (P x) v).IsInvertible) {U : Set Q} {T : Set (Fin d → ℂ)}
    (hPT : ∀ x ∈ S, ∀ v ∈ B, P x v ∈ T)
    (hj : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × Q × (Fin d → ℂ) => j q.1 q.2) (S ×ˢ U ×ˢ T)) :
    ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × Q × (Fin d → ℂ) => pullLead P j q.1 q.2) (S ×ˢ U ×ˢ B) := by
  obtain ⟨hd, hi, hv⟩ := contDiffOn_fibre hS hB hP hinv (U := U)
  exact hi.clm_comp ((hj.comp (contDiffOn_fst.prodMk
    ((contDiff_fst.comp contDiff_snd).contDiffOn.prodMk hv))
    fun q hq => ⟨hq.1, hq.2.1, hPT _ hq.1 _ hq.2.2⟩).clm_comp hd)

/-- The pulled back term of order zero is smooth. -/
theorem contDiffOn_pullZero (hS : UniqueDiffOn ℝ S) (hB : IsOpen B)
    (hP : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => P q.1 q.2) (S ×ˢ B))
    (hinv : ∀ x ∈ S, ∀ v ∈ B, (fderiv ℝ (P x) v).IsInvertible) {U : Set Q} {T : Set (Fin d → ℂ)}
    (hPT : ∀ x ∈ S, ∀ v ∈ B, P x v ∈ T)
    (hj : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × Q × (Fin d → ℂ) => j q.1 q.2) (S ×ˢ U ×ˢ T)) :
    ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × Q × (Fin d → ℂ) => pullZero S P j q.1 q.2) (S ×ˢ U ×ˢ B) := by
  obtain ⟨-, hi, hv⟩ := contDiffOn_fibre hS hB hP hinv (U := U)
  have hD : ∀ w : ℝ × ℝ, ContDiffOn ℝ ∞
      (fun q : (ℝ × ℝ) × Q × (Fin d → ℂ) => fderivWithin ℝ (fun y => P y q.2.2) S q.1 w)
      (S ×ˢ U ×ˢ B) := fun w =>
    ((((hP.fderivWithin (hS.prod hB.uniqueDiffOn) (by simp)).comp
      (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn
      fun q hq => ⟨hq.1, hq.2.2⟩).clm_comp contDiffOn_const).congr
        fun q hq => (fibre_deriv_eq hS hB hP hq.1 hq.2.2).2).clm_apply contDiffOn_const
  exact hi.clm_apply ((hD _).add
    ((hj.comp (contDiffOn_fst.prodMk ((contDiff_fst.comp contDiff_snd).contDiffOn.prodMk hv))
      fun q hq => ⟨hq.1, hq.2.1, hPT _ hq.1 _ hq.2.2⟩).clm_apply (hD _)))

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
/-- Where `j` squares to minus one, so does the pulled back coefficient. -/
theorem pullLead_sq {x : ℝ × ℝ} {z : Q × (Fin d → ℂ)} (hi : (fderiv ℝ (P x) z.2).IsInvertible)
    (hj : ∀ w, j x (z.1, P x z.2) (j x (z.1, P x z.2) w) = -w) (w : (Fin d → ℂ)) :
    pullLead P j x z (pullLead P j x z w) = -w := by
  simp only [pullLead, ContinuousLinearMap.comp_apply, hi.self_apply_inverse, hj, map_neg,
    hi.inverse_apply_self]

end BorderedFloer.Strips
