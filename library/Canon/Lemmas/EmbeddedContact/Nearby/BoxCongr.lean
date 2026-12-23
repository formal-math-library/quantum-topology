/-
Boxes that agree.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Thick
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Boxes that agree

A map which agrees with a box on an open set is a box there.
-/

universe u

open FarFloer.Taubes Manifold Set
open scoped Topology

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {Φ P : ℂ × ℂ → ℝ × M} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
  {W : Set (ℂ × ℂ)} {p : ℂ × ℂ}

theorem boxDeriv_congr (h : P =ᶠ[𝓝 p] Φ) : boxDeriv P p = boxDeriv Φ p := by
  have h1 := (h.fun_comp Prod.fst).fderiv_eq (𝕜 := ℝ)
  have h2 := (h.fun_comp Prod.snd).mfderiv_eq (I := 𝓘(ℝ, ℂ × ℂ)) (I' := 𝓡 3)
  exact ContinuousLinearMap.ext fun v => Prod.ext (DFunLike.congr_fun h1 v)
    (DFunLike.congr_fun h2 v)

theorem IsBox.congr (h : IsBox X W Φ J) (hW : IsOpen W) (hP : EqOn P Φ W) : IsBox X W P J := by
  have h1 (p : ℂ × ℂ) (hp : p ∈ W) : boxDeriv P p = boxDeriv Φ p :=
    boxDeriv_congr (hP.eventuallyEq_of_mem (hW.mem_nhds hp))
  exact {
    contMDiffOn := h.contMDiffOn.congr hP
    injOn := h.injOn.congr hP.symm
    injective_boxDeriv := fun p hp => h1 p hp ▸ h.injective_boxDeriv p hp
    contDiffOn := h.contDiffOn
    boxDeriv_apply := fun p hp u => by rw [h1 p hp, hP hp, h.boxDeriv_apply p hp] }

end EmbeddedContact
