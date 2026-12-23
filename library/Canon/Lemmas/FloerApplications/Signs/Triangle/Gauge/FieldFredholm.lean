/-
A realised Fredholm map is the only one, and the map of two fields on the triangle is it.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.FieldMap
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.Transported

/-!
# The map of a realised operator

A bordered extension that is bijective carries a set dense in the right-hand sides back into the
good unknowns, so these are dense: a bounded map is given by its values on them.  Hence the map
of two coefficient fields is the Fredholm map that realises their operator.

## Main results

* `FarFloer.Signs.eq_of_realises`: uniqueness of the map.
* `FarFloer.Signs.IsTriangleFredholmFamily.isFredholm_triangleFieldMap`: the map of two fields.
-/

open Set FloerAnalysis.Orientation HeegaardFloer SingularInstanton
open ContinuousLinearMap (IsFredholm)
open FarFloer.ContactIndependence (triangleStrip)

noncomputable section

namespace FarFloer.Signs

/-- **Uniqueness.**  A bounded map that agrees on the good unknowns with a realised Fredholm map
is that map. -/
theorem eq_of_realises {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
    {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {W E : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace W] [CompleteSpace E] {R : Realisation U0 T0 Q0 W E} {D : U → T}
    {L L' : W →L[ℝ] E} (hR : R.Realises D L) (hL : IsFredholm L)
    (h : ∀ u : U0, L' (R.emb u) = L (R.emb u)) : L' = L := by
  obtain ⟨b, hb⟩ := R.exists_framing hR hL
  obtain ⟨ℓ, hℓ⟩ := R.exists_borderForms hb.2.1
  have hbij := (R.isFraming_iff hR hL b hb.1 hb.2.1 ℓ hℓ).1 hb
  set B := bordered L (fun j => R.tgt ⟨b.ψ j, hb.1 j⟩) ℓ b.M
  let e := ContinuousLinearEquiv.ofBijective B (LinearMap.ker_eq_bot.2 hbij.1)
    (LinearMap.range_eq_top.2 hbij.2)
  have hdense : DenseRange fun a : T0 × (Fin b.n → ℝ) => e.symm (R.tgt a.1, a.2) :=
    e.symm.surjective.denseRange.comp
      (R.denseRange_tgt.prodMap Function.surjective_id.denseRange) e.symm.continuous
  have hgood : ∀ a : T0 × (Fin b.n → ℝ),
      L' (e.symm (R.tgt a.1, a.2)).1 = L (e.symm (R.tgt a.1, a.2)).1 := by
    intro a
    obtain ⟨⟨u, p⟩, ⟨hu, hx⟩, -⟩ := hb.2.2.2.2 a.1 a.1.2 a.2
    have hB : B (R.emb ⟨u, hu⟩, p) = (R.tgt a.1, a.2) := by
      simp only [B, bordered_apply]
      refine Prod.ext ?_ (funext fun i => ?_)
      · rw [hR.comm]
        simp only [← map_smul, ← map_sum, ← map_add]
        exact congrArg R.tgt (Subtype.ext (by simpa [Border.extend] using
          (congrArg Prod.fst hx :)))
      · have := congrFun (congrArg Prod.snd hx :) i
        simp only [Border.extend, Pi.add_apply] at this ⊢
        rw [← hℓ i ⟨u, hu⟩]
        exact this
    have he : e.symm (R.tgt a.1, a.2) = (R.emb ⟨u, hu⟩, p) := by
      rw [ContinuousLinearEquiv.symm_apply_eq]
      exact hB.symm
    rw [he]
    exact h _
  refine ContinuousLinearMap.ext fun w => ?_
  exact congrFun (hdense.equalizer (L'.continuous.comp continuous_fst)
    (L.continuous.comp continuous_fst) (funext hgood)) (w, 0)

variable {d : ℕ} {Z : Type*} [TopologicalSpace Z] {P : Set Z}
  {A B : Z → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- **The map of two fields** whose operators form a Fredholm family is Fredholm. -/
theorem IsTriangleFredholmFamily.isFredholm_triangleFieldMap
    (h : IsTriangleFredholmFamily (fun z => triangleFieldOperator (A z) (B z)) P) {z : Z}
    (hz : z ∈ P) (hf : IsTriangleField (A z) (B z)) :
    (triangleFieldMap d (A z) (B z)).IsFredholm := by
  obtain ⟨L, -, hL⟩ := h
  obtain ⟨hR, hF⟩ := hL z hz
  have e : triangleFieldMap d (A z) (B z) = L z :=
    eq_of_realises hR hF fun u => (apply_triangleSectionEmb two_lt_four four_ne_top hf
      (fun η => hf.coeFn_triangleFieldMap η) u).trans (hR.comm u).symm
  rw [e]
  exact hF

end FarFloer.Signs
