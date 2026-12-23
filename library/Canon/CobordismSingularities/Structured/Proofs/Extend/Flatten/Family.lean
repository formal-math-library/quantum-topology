import Canon.CobordismSingularities.Reduction.Proofs.Move
import Canon.CobordismSingularities.Structured.Proofs.Extend.PushCoord
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SmoothFamilies

/-!
# Smooth families read in more coordinates and corrected by smooth maps

## Main results

* `CobordismSingularities.Extend.exists_family_ge`: a smooth family in more coordinates.
* `CobordismSingularities.Extend.isSmoothFamily_pre_post`: smooth maps before and after.
* `CobordismSingularities.Extend.contDiff_pushInv_sq`: the inverse push at a square depth.
-/

open Set HigherBord Canon.Bordism
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

/-- A smooth family read in more coordinates. -/
theorem exists_family_ge {A : Type} [TopologicalSpace A] {r r' R R' : ℕ} {U : Set A}
    {Ψ : A → (Fin r → ℝ) → (Fin r' → ℝ)} (h : IsSmoothFamily U Ψ) (hr : r ≤ R) (hr' : r' ≤ R') :
    ∃ Φ : A → (Fin R → ℝ) → (Fin R' → ℝ), IsSmoothFamily U Φ ∧
      ∀ a ∈ U, ∀ e u : Fin r → ℝ, ∃ e₁ u₁ : Fin R → ℝ,
        (extendZero r e, extendZero r u) = (extendZero R e₁, extendZero R u₁) ∧
        (extendZero r' (Ψ a e), extendZero r' (fderiv ℝ (Ψ a) e u)) =
          (extendZero R' (Φ a e₁), extendZero R' (fderiv ℝ (Φ a) e₁ u₁)) := by
  refine ⟨fun a e => Reduction.pad r' R' (Ψ a (Reduction.pad R r e)),
    ((h.comp (IsSmoothFamily.of_contDiff (Reduction.pad R r).contDiff))).comp_left _,
    fun a ha e u => ⟨Reduction.pad r R e, Reduction.pad r R u, ?_, ?_⟩⟩
  · simp only [Reduction.extendZero_pad hr]
  · have hres : ∀ v, Reduction.pad R r (Reduction.pad r R v) = v := fun v => funext fun b => by
      simp [Reduction.pad, b.isLt.trans_le hr]
    have hd : fderiv ℝ (fun e => Reduction.pad r' R' (Ψ a (Reduction.pad R r e)))
        (Reduction.pad r R e) = (Reduction.pad r' R').comp
          ((fderiv ℝ (Ψ a) e).comp (Reduction.pad R r)) := by
      refine ((Reduction.pad r' R').hasFDerivAt.comp _ ?_).fderiv
      refine HasFDerivAt.comp (g := Ψ a) _ ?_ (Reduction.pad R r).hasFDerivAt
      rw [hres]
      exact ((h.1 a ha).differentiable (by simp) e).hasFDerivAt
    simp only [hd, ContinuousLinearMap.comp_apply, hres, Reduction.extendZero_pad hr']

/-- A smooth family between smooth maps depending on a continuous function of the parameter. -/
theorem isSmoothFamily_pre_post {A : Type} [TopologicalSpace A] {r r' R R' : ℕ} {U : Set A}
    {Ψ : A → (Fin r → ℝ) → (Fin r' → ℝ)} (h : IsSmoothFamily U Ψ) {a : A → ℝ}
    (ha : ContinuousOn a U) {G : (Fin R → ℝ) × ℝ → (Fin r → ℝ)} (hG : ContDiff ℝ ∞ G)
    {F : ((Fin R → ℝ) × (Fin r' → ℝ)) × ℝ → (Fin R' → ℝ)} (hF : ContDiff ℝ ∞ F) :
    IsSmoothFamily U fun s e => F ((e, Ψ s (G (e, a s))), a s) := by
  have hφ : Continuous fun s : U => a s := continuousOn_iff_continuous_domRestrict.1 ha
  have h1 := (isSmoothFamily_iff_subtype.1 h).comp
    (IsSmoothAlongFibres.of_contDiff_param hG hφ univ) isOpen_univ isOpen_univ (mapsTo_univ _ _)
  have h2 : IsSmoothAlongFibres (fun q : (Fin R → ℝ) × U => (q.1, Ψ q.2 (G (q.1, a q.2)))) univ :=
    isSmoothAlongFibres_iff_forall.2 fun k =>
      ((IsSmoothAlongFibres.of_contDiff contDiff_id).contDiffAlongFibres k).prodMk
        (h1.contDiffAlongFibres k)
  exact isSmoothFamily_iff_subtype.2 ((IsSmoothAlongFibres.of_contDiff_param hF hφ univ).comp h2
    isOpen_univ isOpen_univ (mapsTo_univ _ _))

/-- At a square depth the inverse push is smooth. -/
theorem contDiff_pushInv_sq {W : ℝ} (hW : 0 < W) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => pushInv W (q.1 ^ 2) q.2 :=
  contDiff_pushInv hW (contDiff_id.pow 2) fun e => sq_nonneg e

end CobordismSingularities.Extend
