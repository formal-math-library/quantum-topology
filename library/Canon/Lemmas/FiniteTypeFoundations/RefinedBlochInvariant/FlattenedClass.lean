/-
The flattened class of maps of degree one.
-/
import Canon.Hyperbolic.RefinedBlochInvariant
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.LocalDegreeOne

/-!
# The flattened class of maps of degree one

A small tetrahedron inside an open tetrahedron of a triangulation of the compactification, away
from the ends, embeds in the compactification. Two maps of degree one therefore have one class at
an interior point of it, and so any two strong flattenings of their idealizations have one class.
The homeomorphism of admissible data has degree one.

## Main results

* `Hyperbolic.AdmissibleData.hasDegreeOne`
* `Hyperbolic.HasDegreeOne.flatteningClass_eq`
-/

noncomputable section

open Set Topology TopManifold AlgebraicTopology FiniteTypeFoundations.LocalDegree CuspChains
  SingularSubdivision Finsupp
open scoped MatrixGroups

namespace Hyperbolic

open CompleteStructure CompleteStructure.IsCuspCoordinates

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- The point half way from `x` to `y`. -/
def midSimplex (x y : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  ⟨fun i => (x i + y i) / 2, fun i => div_nonneg (add_nonneg (x.2.1 i) (y.2.1 i)) two_pos.le, by
    show ∑ i, (x.1 i + y.1 i) / 2 = 1
    rw [← Finset.sum_div, Finset.sum_add_distrib, x.2.2, y.2.2]; norm_num⟩

/-- **A tetrahedron that embeds away from the ends.** -/
theorem AdmissibleData.exists_simplex (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (D : AdmissibleData S.Γ) :
    letI := cuspAction hΓ
    ∃ (s : C(stdSimplex ℝ (Fin 4), UpperHalfSpace)) (v : stdSimplex ℝ (Fin 4)) (p : UpperHalfSpace),
      Function.Injective (projectedSimplex S.Γ s) ∧ (∀ i, 0 < v.1 i) ∧
      S.proj p ∉ (h.ballSystem hΓ).ends (projMap S) ∧
      CuspCompactification.mk (CuspidalHalfSpace.ofPoint p) = projectedSimplex S.Γ s v := by
  let _ := cuspAction hΓ
  obtain ⟨p, hpe, hp, -⟩ := h.exists_point hΓ D D
  obtain ⟨t, u, hu, hup⟩ := mem_iUnion.1 hp
  set b := simplexRetract u
  have hb : ∀ i, 0 < b i := simplexRetract_pos hu
  have hmid : ∀ x i, 0 < midSimplex b x i := fun x i => by
    show 0 < (b i + x i) / 2
    have h₁ : 0 ≤ x i := x.2.1 i
    have h₂ := hb i
    positivity
  have hcor : ∀ x i, midSimplex b x ≠ stdSimplex.vertex i := fun x =>
    stdSimplex.ne_vertex_of_ne_zero (show (0 : Fin 4) ≠ 1 by decide) (hmid x 0).ne' (hmid x 1).ne'
  let s : C(stdSimplex ℝ (Fin 4), UpperHalfSpace) :=
    ⟨fun x => D.idealization.lift t (midSimplex b x),
      (D.idealization.continuousOn_lift t).comp_continuous (Continuous.subtype_mk
        (continuous_pi fun i => (continuous_const.add
          ((continuous_apply i).comp continuous_subtype_val)).div_const 2) _) hcor⟩
  have hs : ∀ x, projectedSimplex S.Γ s x = D.homeo (D.gluing.toSpace t (midSimplex b x)) :=
    fun x => D.idealization.lift_spec _ _ (hcor x)
  refine ⟨s, b, p, fun x y e => ?_, hb, hpe, ?_⟩
  · rw [hs, hs] at e
    have e' := (OrderedGluing.eq_of_toSpace_eq_of_pos (hmid x) (D.homeo.injective e)).2
    refine Subtype.ext (funext fun i => ?_)
    have : (b i + y i) / 2 = (b i + x i) / 2 :=
      congrArg (fun z : stdSimplex ℝ (Fin 4) => z i) e'
    show x i = y i
    linarith
  · rw [hs, show midSimplex b b = b from Subtype.ext (funext fun i => by
      show (b i + b i) / 2 = b i
      ring)]
    exact hup.symm

/-- **The homeomorphism of admissible data has degree one.** -/
theorem AdmissibleData.hasDegreeOne (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (D : AdmissibleData S.Γ) :
    HasDegreeOne D.gluing D.sign ⟨D.homeo, D.homeo.continuous⟩ :=
  ⟨D.idealization.regime, D.isOrientation_sign, fun s v hs hv =>
    D.localClass_sign_eq hΓ h s _ (fun _ => rfl) hs v hv⟩

variable {K K' : OrderedGluing} {ε : Fin K.numTet → ℤ} {ε' : Fin K'.numTet → ℤ}
  {φ : C(K.Space, CuspCompactification S.Γ)} {φ' : C(K'.Space, CuspCompactification S.Γ)}

/-- **The flattened class is the same for all maps of degree one**, with any idealizations and
strong flattenings. -/
theorem HasDegreeOne.flatteningClass_eq (hφ : HasDegreeOne K ε φ) (hφ' : HasDegreeOne K' ε' φ')
    (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) (D : AdmissibleData S.Γ)
    (I : IdealizationData S.Γ K φ) (I' : IdealizationData S.Γ K' φ')
    {F : Fin K.numTet → FlattenedBloch.Flattening} {F' : Fin K'.numTet → FlattenedBloch.Flattening}
    (hF : ∀ t, (F t).z = I.shape t) (hF' : ∀ t, (F' t).z = I'.shape t)
    (hs : FlattenedBloch.IsStrongFlattening K ε F)
    (hs' : FlattenedBloch.IsStrongFlattening K' ε' F') :
    FlattenedBloch.flatteningClass ε F = FlattenedBloch.flatteningClass ε' F' := by
  obtain ⟨s, v, p, hinj, hv, hpe, hp⟩ := D.exists_simplex hΓ h
  refine h.flatteningClass_eq_of_relativeClass_eq hΓ φ.continuous φ'.continuous I I'
    hφ.isOrientation hφ'.isOrientation hF hF' hs hs' hpe ?_
  rw [hp]
  exact (K.localClass_eq_relativeClass_imageChain ε φ _).symm.trans
    ((hφ.localClass_eq s v hinj hv).trans ((hφ'.localClass_eq s v hinj hv).symm.trans
      (K'.localClass_eq_relativeClass_imageChain ε' φ' _)))

end Hyperbolic

end
