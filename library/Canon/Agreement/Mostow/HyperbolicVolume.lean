import Canon.Agreement.Mostow.HalfSpace
import Canon.Geometry.Hyperbolic.IdealTetrahedron
import Canon.Hyperbolic.Basic

/-!
# The coordinates in which the library gives hyperbolic volume

* `RefAgreement.Mostow.halfSpaceCoordinates n`: a point of hyperbolic space of dimension `n + 1`
  read in the type `UpperHalfSpace n`, with the same coordinates.
* `RefAgreement.Mostow.halfSpaceComplexCoordinates`: in dimension three, the coordinates
  `(x₀, x₁, x₂)` read as `(x₀ + i x₁, x₂)`.
-/

noncomputable section

namespace RefAgreement.Mostow

/-- A point of the half-space model of dimension `n + 1` as a point of the library's
`UpperHalfSpace n`: the same vector `(x₀, …, xₙ)` with positive last coordinate.

See more: standard textbooks -/
def halfSpaceCoordinates (n : ℕ) : HalfSpace (n + 1) ≃ₜ UpperHalfSpace n :=
  let h : Hyperbolic.HalfSpaceModel n ≃ₜ UpperHalfSpace n :=
  { toFun := fun x => ⟨x.1, x.2⟩
    invFun := fun p => ⟨p.coe, p.last_pos⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := continuous_induced_rng.2 continuous_subtype_val
    continuous_invFun := continuous_induced_rng.2 continuous_induced_dom }
  h

/-- In dimension three, a point `(x₀, x₁, x₂)` of the half-space model as the point
`(x₀ + i x₁, x₂)` of the half-space `t > 0` of `ℂ × ℝ`, which is the underlying space of the
library's `Hyperbolic.UpperHalfSpace`.

See more: standard textbooks
Convention: the first two coordinates are the real and the imaginary part, the third is the height. -/
def halfSpaceComplexCoordinates : HalfSpace 3 ≃ₜ {p : ℂ × ℝ // 0 < p.2} :=
  let h : Hyperbolic.HalfSpaceModel 2 ≃ₜ Hyperbolic.UpperHalfSpace :=
  { toFun := fun x => ⟨(⟨x.1 0, x.1 1⟩, x.1 2), x.2⟩
    invFun := fun p => ⟨!₂[p.1.1.re, p.1.1.im, p.1.2], p.2⟩
    left_inv := fun x => Subtype.ext (by ext i; fin_cases i <;> rfl)
    right_inv := fun p => Subtype.ext rfl
    continuous_toFun := by
      refine continuous_induced_rng.2 (Continuous.prodMk ?_ ?_)
      · exact Complex.equivRealProdCLM.symm.continuous.comp
          (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp continuous_subtype_val).prodMk
            ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp continuous_subtype_val))
      · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_subtype_val
    continuous_invFun := by
      refine continuous_induced_rng.2 ((PiLp.continuous_toLp 2 _).comp ?_)
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact Complex.continuous_re.comp (continuous_fst.comp continuous_subtype_val)
      · exact Complex.continuous_im.comp (continuous_fst.comp continuous_subtype_val)
      · exact continuous_snd.comp continuous_subtype_val }
  h

end RefAgreement.Mostow

end
