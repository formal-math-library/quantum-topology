/-
The split path on the diagram of a one-handle.
-/
import Canon.Lemmas.FloerAnalysis.OneHandle.Turn
import Canon.Lemmas.FloerAnalysis.Stab.ModelSplit
import Canon.Lemmas.FloerAnalysis.Stab.SplitPathDiscs

/-!
# The split path on the diagram of a one-handle

When the point of the connected sum is in the region of a basepoint and the cut-off is one on the
band of the new circles, a diagram and its connected sum with `S¹ × S²` are split along two
curves with two crossings by the split path.

## Main results

* `FloerAnalysis.OneHandle.isTwoPointPair_oneHandle`: the pair.
-/

open Set Metric Topology SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.OneHandle

open Stab

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
  (hreg : ∃ m, c.point 0 ∈
    connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m))
  {K₀ : Set D.Surface} {K₁ : Set (ModelSurface c)}
  {V : Set (SymmetricProductSpace D.Surface D.d)} {χ : ModelSurface c → ℝ}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun p : D.Surface => TangentSpace 𝓘(ℝ, ℂ) p}
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}

include hreg in
/-- **A split path makes a diagram and the diagram of the one-handle a pair with two crossings.** -/
theorem isTwoPointPair_oneHandle
    (hK₀ : IsCompact K₀) (hK₀f : K₀ ⊆ (oldPiece c).source) (hK₁ : IsCompact K₁)
    (hK₁W : K₁ ⊆ torusBand c)
    (hV : SymmetricProductSpace.mk '' {p : Fin D.d → D.Surface | ¬ Function.Injective p} ⊆ V)
    (hVo : IsOpen V) (hVK : ∀ x, (∃ p ∈ points x, p ∉ K₀) → x ∈ V)
    (hVw : ∀ m x, D.w m ∈ points x → x ∈ V)
    (hg : ∀ (p : D.Surface) (v w : ℂ),
      g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J)
    (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ) (hχI : ∀ p, χ p ∈ Icc (0 : ℝ) 1)
    (hχ0 : ∀ p ∉ K₁, χ p = 0) (hχC : ∀ q ∈ summandCore c, χ q = 1) :
    IsTwoPointPair (oldPiece c) (torusBand c) (range (newMap c ∘ torusLower))
      (range (newMap c ∘ handleUpper)) (summandCore c) (summandTop c) (summandBottom c)
      (range ∘ D.lower) (range ∘ D.upper) D.w J
      (range ∘ (oneHandleDiagram D c hc hdis).lower)
      (range ∘ (oneHandleDiagram D c hc hdis).upper) (oneHandleDiagram D c hc hdis).w
      (splitPath (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c) χ J) := by
  obtain ⟨hls, hus, hws⟩ := mem_oldPiece_source_of_circles (hc := hc) (hdis := hdis)
  have hsub := summandCircles_subset c
  have hband := summandCore_subset_torusBand c hc
  refine
    { toIsSplitAlong := isSplitAlong_splitPath (contMDiffOn_oldPiece c).1 (contMDiffOn_oldPiece c).2
        hK₀ hK₀f hK₁ hK₁W hV hVo hVK hVw hg hJ hχ hχI hχ0 hχC (hsub.1.trans hband)
        (hsub.2.trans hband) (inter_subset_left.trans hsub.1)
        (fun p _ q _ f hf hw hol => ⟨(summandDisc c hc hf hw hol).1,
          (summandDisc c hc hf hw hol).2.1⟩)
        hls hus (torus_modelCircles D.lower torusLower) (torus_modelCircles D.upper handleUpper)
        (fun i => (D.isClosed_circles i).1) (fun i => (D.isClosed_circles i).2)
        (fun i => ((oneHandleDiagram D c hc hdis).isClosed_circles i).1)
        (fun i => ((oneHandleDiagram D c hc hdis).isClosed_circles i).2)
        (fun m j => D.w_notMem_circle m j)
        (fun m j => (oneHandleDiagram D c hc hdis).w_notMem_circle m j) hws (fun m => rfl)
        (fun p hp => exists_mem_component_old (hc := hc) (hdis := hdis) hreg hp)
        (fun p hp => exists_mem_component_neck (hc := hc) (hdis := hdis) hreg
          isCompact_handleCore.isClosed.isOpen_compl isPreconnected_compl_handleCore
          (fun _ hy h => notMem_torusCoord_source_of_mem_core h hy)
          (disjoint_compl_left.mono_right circles_subset_handleCore) hp)
      inter_eq := summand_inter c hc
      ne := summandTop_ne_summandBottom c hc
      no_disc := fun f hf hw hol => ?_ }
  exact summandTop_ne_summandBottom c hc
    ((summandDisc c hc hf hw hol).2.2 (summandTop_ne_summandBottom c hc).symm).1.symm

end FloerAnalysis.OneHandle
