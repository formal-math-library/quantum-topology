import Canon.ClassicalLanglands.Picard.Degree
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.RootLineDegree
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleLine

/-!
# Degrees of lines from two frames

A line on a curve with a frame away from a closed point `y` and one near `y` has the degree of
their quotient at `y`.

## Main results

* `ClassicalLanglands.CurveBridge.hasLineDegree_det_one`.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicSet AlgebraicGeometry

namespace ClassicalLanglands.CurveBridge

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
  (f : X ⟶ Spec (.of k)) [IsSmoothProjectiveCurve f] [IsLocallyNoetherian X]

/-- A line with frames away from `y` and near `y`, differing by `c`, has a determinant of degree
the order of `c` at `y`. -/
theorem hasLineDegree_det_one {L : X.Modules} {V₀ V : X.Opens} [Nonempty V₀] [Nonempty V]
    (y : closedPoints X) (hy : (y : X) ∈ V) (hV₀ : ∀ x, x ≠ (y : X) → x ∈ V₀) {e₀ : Γ(L, V₀)}
    {e₁ : Γ(L, V)} (he₀ : L.IsTrivializingSection e₀) (he₁ : L.IsTrivializingSection e₁)
    {c : X.functionField} (hc : c ≠ 0) (h : toFibre L V₀ e₀ = c • toFibre L V e₁) :
    Scheme.Modules.IsLocallyFreeOfRank 1 L ∧
      (Scheme.Modules.det L 1).HasLineDegree f (Scheme.ord c (y : X)) := by
  have hf₀ := isFrame_single_of_isTrivializingSection he₀
  have hf₁ := isFrame_single_of_isTrivializingSection he₁
  have hcov : ∀ x : X, x ∈ V₀ ∨ x ∈ V := fun x ↦
    (em (x = (y : X))).symm.imp (hV₀ x) fun (h : x = (y : X)) ↦ (show x ∈ V from h.symm ▸ hy)
  refine ⟨Scheme.Modules.isLocallyFreeOfRank_of_frames fun x ↦ (hcov x).elim
    (fun hx ↦ ⟨V₀, _, hx, hf₀⟩) fun hx ↦ ⟨V, _, hx, hf₁⟩, ?_⟩
  have ht₀ := hf₀.det.isTrivializingSection_single
  have ht₁ := hf₁.det.isTrivializingSection_single
  have hsup : V₀ ⊔ V = ⊤ := eq_top_iff.2 fun x _ ↦ hcov x
  have hfr := hasFrames_of_isTrivializingSection hsup ht₀ ht₁
  refine ⟨‹_›, ‹_›, Scheme.Modules.isInvertible_of_frames fun x ↦ (hcov x).elim
    (fun hx ↦ ⟨V₀, hx, _, hf₀.det⟩) fun hx ↦ ⟨V, hx, _, hf₁.det⟩, fun U s hs ↦ ?_⟩
  rw [sectionDegree_eq_of_frames f hsup ht₀ ht₁ s hs]
  have hdet : hf₁.fibreBasis.det hf₀.fibreBasis = c := by
    rw [Module.Basis.det_apply, Matrix.det_fin_one, Module.Basis.toMatrix_apply,
      IsFrame.fibreBasis_apply, h, ← hf₁.fibreBasis_apply (0 : Fin 1), _root_.map_smul,
      Module.Basis.repr_self]
    simp
  rw [Scheme.Modules.sectionDegree, finsum_eq_single _ (y : X)]
  · rw [residueDegree_eq_one, Nat.cast_one, mul_one,
      orderAt_eq_ord hfr ht₁ hy hc ((toFibre_wedge_frame hf₁ hf₀).trans (by rw [hdet]))]
  · intro x hx
    rw [orderAt_eq_ord hfr ht₀ (hV₀ x hx) one_ne_zero (one_smul _ _).symm, ← map_one
      (X.germToFunctionField V₀).hom, Scheme.ord_of_isUnit isUnit_one (hV₀ x hx), zero_mul]

end ClassicalLanglands.CurveBridge
