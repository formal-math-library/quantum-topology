import Canon.CobordismSingularities.Proofs.Excision.Product.Equation
import Canon.CobordismSingularities.Proofs.Excision.Product.NormalDefect

/-!
# Normal defects of images

Normal defects follow the linear changes of the fibre space which keep the form.

## Main results

* `CobordismSingularities.Product.IsNormalDefect.comp_equiv`
-/

open Set HigherBord Canon.Bordism

namespace CobordismSingularities.Product

variable {E E' V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup V]

/-- A linear map which carries one member into another carries its tangent vectors into tangent
vectors. -/
theorem map_mem_span_tangentConeAt (L : E →L[ℝ] E') {M : Set E} {M' : Set E'}
    (hL : MapsTo L M M') {x v : E} (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ M x)) :
    L v ∈ Submodule.span ℝ (tangentConeAt ℝ M' (L x)) := by
  have h : Submodule.span ℝ (tangentConeAt ℝ M x) ≤
      (Submodule.span ℝ (tangentConeAt ℝ M' (L x))).comap L.toLinearMap :=
    Submodule.span_le.2 fun w hw ↦ Submodule.subset_span
      (tangentConeAt_mono hL.image_subset (L.hasFDerivWithinAt.mapsTo_tangent_cone hw))
  exact h hv

variable {β : E →L[ℝ] E →L[ℝ] ℝ} {S W : Set (E × V)} {g : E × V → E}

/-- Normal defects follow a linear change of the fibre space which keeps the form. -/
theorem IsNormalDefect.comp_equiv (h : IsNormalDefect β S g W) (L : E' ≃L[ℝ] E)
    {β' : E' →L[ℝ] E' →L[ℝ] ℝ} (hβ : ∀ x y, β' x y = β (L x) (L y)) :
    IsNormalDefect β' {q : E' × V | (L q.1, q.2) ∈ S} (fun q ↦ L.symm (g (L q.1, q.2)))
      {q : E' × V | (L q.1, q.2) ∈ W} := by
  have hs : IsSmoothAlongFibres (fun q : E' × V ↦ g ((L : E' →L[ℝ] E) q.1, q.2))
      {q : E' × V | ((L : E' →L[ℝ] E) q.1, q.2) ∈ W} :=
    h.isSmoothAlongFibres.comp_right h.isOpen (L : E' →L[ℝ] E)
  refine ⟨h.isOpen.preimage ((L.continuous.comp continuous_fst).prodMk continuous_snd),
    fun q hq ↦ h.subset hq, hs.comp_left (L.symm : E →L[ℝ] E'),
    fun q hq ↦ (congrArg L.symm (h.eq_zero _ hq)).trans (map_zero _), fun q hq ↦ ?_,
    fun q hq v hv ↦ ?_⟩
  · show (L (q.1 - L.symm (g (L q.1, q.2))), q.2) ∈ S
    rw [map_sub, L.apply_symm_apply]
    exact h.foot_mem _ hq
  · rw [hβ, L.apply_symm_apply]
    refine h.isNormalAt _ hq _ ?_
    have hmaps : MapsTo (L : E' →L[ℝ] E) {e | (e, q.2) ∈ {q : E' × V | (L q.1, q.2) ∈ S}}
        {e | (e, q.2) ∈ S} := fun _ he ↦ he
    have := map_mem_span_tangentConeAt (L : E' →L[ℝ] E) hmaps hv
    simp only [ContinuousLinearEquiv.coe_coe, map_sub, L.apply_symm_apply] at this
    exact this

end CobordismSingularities.Product
