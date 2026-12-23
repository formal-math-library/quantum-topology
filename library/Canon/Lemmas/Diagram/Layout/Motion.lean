/-
Moving layouts by isotopies of the plane.
-/
import Canon.Lemmas.Analysis.CompactFamilyIsotopy
import Canon.Lemmas.Diagram.Layout.Arcs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Determinant

/-!
# Moving layouts

A layout lifts to a link, and a compactly supported isotopy of the plane carries a layout through
layouts with the same heights, so that the lifted links are isotopic.

## Main results

* `Diagram.Layout.IsLayout.isSpatial`, `Diagram.Layout.IsLayout.mono`.
* `Diagram.Layout.IsProjection.comp_isotopy`, `Diagram.Layout.IsLayout.comp_isotopy`.
* `Diagram.Layout.IsLayout.spatiallyJoined_comp_isotopy`.
-/

open scoped ContDiff

noncomputable section

namespace Diagram.Layout

variable {k : ℕ} {F : Frame k} {η η' : ℝ} {rank : F.Arc → ℕ}
  {p : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)} {z : Fin k → ℝ → ℝ}
  {C : Set (EuclideanSpace ℝ (Fin 2))}
  {φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}

/-- A linear map of the plane multiplies areas by its determinant. -/
theorem planeDet_clm (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (u v : EuclideanSpace ℝ (Fin 2)) : planeDet (A u) (A v) = A.det * planeDet u v := by
  have hA : ∀ w : EuclideanSpace ℝ (Fin 2), A w =
      w 0 • A (EuclideanSpace.single 0 1) + w 1 • A (EuclideanSpace.single 1 1) := fun w => by
    conv_lhs => rw [show w = w 0 • EuclideanSpace.single 0 (1 : ℝ) +
      w 1 • EuclideanSpace.single 1 (1 : ℝ) by ext i; fin_cases i <;> simp]
    rw [map_add, map_smul, map_smul]
  rw [hA u, hA v, ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe, planeDet, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

/-- A layout lifts to a link. -/
theorem IsLayout.isSpatial (h : IsLayout F η rank p z) : IsSpatial p z where
  contDiff_proj := h.contDiff
  contDiff_height := h.contDiff_height
  periodic_proj := h.periodic
  periodic_height := h.periodic_height
  immersed i t e := absurd e (h.immersed_all i t)
  injective x y e e' := by
    have key : ∀ x y : CirclePoint k, F.Prohibited η x → p x.1 x.2 = p y.1 y.2 →
        z x.1 x.2 = z y.1 y.2 → SamePoint x y := by
      intro x y hx e e'
      refine (h.unique x y hx e).resolve_right ?_
      rintro ⟨c, h1⟩
      have h0 := h.over_higher c
      rcases h1 with ⟨hx', hy'⟩ | ⟨hx', hy'⟩ <;>
        rw [hx'.apply_eq h.periodic_height, hy'.apply_eq h.periodic_height] at e' <;> linarith
    by_cases hx : F.Prohibited η x
    · exact key x y hx e e'
    by_cases hy : F.Prohibited η y
    · exact (key y x hy e.symm e'.symm).symm
    obtain ⟨a, ha⟩ := (Frame.exists_inArc_or_isNode x).resolve_right fun hn =>
      hx (hn.prohibited h.margin.1.le)
    obtain ⟨b, hb⟩ := (Frame.exists_inArc_or_isNode y).resolve_right fun hn =>
      hy (hn.prohibited h.margin.1.le)
    by_cases hab : a = b
    · subst hab
      exact h.embedded a x y ha hb e
    · rcases h.stacked a b x y (fun ht => hx (ha.prohibited ht)) (fun ht => hy (hb.prohibited ht))
        ha hb e hab with ⟨-, hz⟩ | ⟨-, hz⟩ <;> linarith

/-- The margin of a layout may be made smaller. -/
theorem IsLayout.mono (h : IsLayout F η rank p z) (h0 : 0 < η') (hle : η' ≤ η) :
    IsLayout F η' rank p z :=
  { h with toIsProjection := h.toIsProjection.mono h0 hle }

/-- The velocity of a moved curve is the image of its velocity under the derivative. -/
theorem deriv_comp_isotopy (hφ : CompactFamily.IsIsotopy C φ) {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiff ℝ ∞ f) (s t : ℝ) :
    deriv (fun t => φ s (f t)) t = fderiv ℝ (φ s) (f t) (deriv f t) :=
  (((hφ.contDiff_apply s).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (hf.differentiable (by simp) t).hasDerivAt).deriv

/-- A moved immersed curve is immersed. -/
theorem deriv_comp_isotopy_ne_zero (hφ : CompactFamily.IsIsotopy C φ)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} (hf : ContDiff ℝ ∞ f) (s : ℝ) {t : ℝ}
    (h : deriv f t ≠ 0) : deriv (fun t => φ s (f t)) t ≠ 0 := by
  rw [deriv_comp_isotopy hφ hf]
  intro h0
  have h1 := ((fderiv ℝ (φ s) (f t)).toContinuousLinearEquivOfDetNeZero
    (hφ.det_pos s (f t)).ne').injective (a₁ := deriv f t) (a₂ := 0)
  exact h (h1 (by simpa using h0))

/-- An isotopy of the plane carries a projection to a projection. -/
theorem IsProjection.comp_isotopy (h : IsProjection F η p) (hφ : CompactFamily.IsIsotopy C φ)
    (s : ℝ) : IsProjection F η fun i t => φ s (p i t) where
  margin := h.margin
  contDiff i := (hφ.contDiff_apply s).comp (h.contDiff i)
  periodic i t := congrArg (φ s) (h.periodic i t)
  meet c := congrArg (φ s) (h.meet c)
  sign c := by
    obtain ⟨h1, h2⟩ := h.sign c
    rw [deriv_comp_isotopy hφ (h.contDiff _), deriv_comp_isotopy hφ (h.contDiff _), ← h.meet c,
      planeDet_clm]
    have hd := hφ.det_pos s (p (F.over c).1 (F.over c).2)
    exact ⟨mul_ne_zero hd.ne' h1, h2.trans (mul_pos_iff_of_pos_left hd).symm⟩
  immersed x hx := deriv_comp_isotopy_ne_zero hφ (h.contDiff _) s (h.immersed x hx)
  unique x y hx e := h.unique x y hx ((hφ.bijective s).1 e)

/-- An isotopy of the plane carries a layout to a layout with the same heights. -/
theorem IsLayout.comp_isotopy (h : IsLayout F η rank p z) (hφ : CompactFamily.IsIsotopy C φ)
    (s : ℝ) : IsLayout F η rank (fun i t => φ s (p i t)) z where
  toIsProjection := h.toIsProjection.comp_isotopy hφ s
  contDiff_height := h.contDiff_height
  periodic_height := h.periodic_height
  over_higher := h.over_higher
  immersed_all i t := deriv_comp_isotopy_ne_zero hφ (h.contDiff _) s (h.immersed_all i t)
  embedded a x y hx hy e := h.embedded a x y hx hy ((hφ.bijective s).1 e)
  stacked a b x y ha hb hx hy e := h.stacked a b x y ha hb hx hy ((hφ.bijective s).1 e)

/-- The links over a layout and over its image under the end of an isotopy are isotopic. -/
theorem IsLayout.spatiallyJoined_comp_isotopy (h : IsLayout F η rank p z)
    (hφ : CompactFamily.IsIsotopy C φ) : SpatiallyJoined p z (fun i t => φ 1 (p i t)) z :=
  spatiallyJoined_of_family (P := fun s i t => φ s (p i t)) (Z := fun _ => z)
    (fun i => hφ.contDiff.comp (contDiff_fst.prodMk ((h.contDiff i).comp contDiff_snd)))
    (fun i => (h.contDiff_height i).comp contDiff_snd)
    (fun s => (h.comp_isotopy hφ s).isSpatial)
    ⟨funext fun i => funext fun t => hφ.zero (p i t), rfl⟩ ⟨rfl, rfl⟩

end Diagram.Layout
