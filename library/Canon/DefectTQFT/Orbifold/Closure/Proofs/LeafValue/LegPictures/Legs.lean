/-
The legs of the picture of two layers, read from an upright separated position.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.LegPictures.Times
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.UprightLegs

/-!
# The legs of the picture

The legs of the picture are those of a separated position in the ray frame, the ones towards the
ends slowed down.  A figure that contains their ribbons in a frame equal to the ray frame near them
shows them, framed to the viewer, after a change of the parameter too.

## Main definitions

* `FurtherProofs.Orbifold.LayerSeparation.picLeg`: a leg of the picture.

## Main results

* `FurtherProofs.Orbifold.showsPath_comp`: a path shown in another parameter.
* `FurtherProofs.Orbifold.frame_eventuallyEq`: the frame of a figure near a point of a leg.
-/

open Set Filter Function Topology DefectTQFT RibbonGraphB FieldTheoryResults.Orbifold
open DefectTQFT.DualModel (openTetrahedron)
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

open CategoryTheory MonoidalCategory in
/-- **A path is shown in another parameter** by the ribbon of the changed velocity. -/
theorem showsPath_comp {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {F : Figure C} {X : C} {d : Bool} {φ : ℝ → ℝ} {η : ℝ → ℝ × ℝ × ℝ} {t : ℝ}
    {ν : ℝ × ℝ × ℝ} (hη : ContDiffAt ℝ ∞ η (φ t)) (hφ : ContDiffAt ℝ ∞ φ t)
    (hd : deriv φ t ≠ 0) (hτ : (deriv η (φ t)).2 ≠ 0) (hν : IsToViewer (deriv η (φ t)) ν)
    (hmem : (η (φ t), outward d • (deriv φ t • deriv η (φ t)), ν, X) ∈ F.1) :
    ContDiffAt ℝ ∞ (η ∘ φ) t ∧ (deriv (η ∘ φ) t).2 ≠ 0 ∧
      ∃ ν, IsToViewer (deriv (η ∘ φ) t) ν ∧
        ((η ∘ φ) t, outward d • deriv (η ∘ φ) t, ν, X) ∈ F.1 := by
  have e : deriv (η ∘ φ) t = deriv φ t • deriv η (φ t) :=
    deriv.scomp t (hη.differentiableAt (by simp)) (hφ.differentiableAt (by simp))
  have hs := IsSeen.smul_add (⟨hτ, hν⟩ : IsSeen _ _) hd one_pos 0
  rw [one_smul, zero_smul, add_zero] at hs
  refine ⟨hη.comp t hφ, by rw [e]; exact hs.1, ν, by rw [e]; exact hs.2, ?_⟩
  rw [e]
  exact hmem

variable {g N : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {hδ : IsRegionPattern g δ} {hK : IsRegionChart (reference_le g) δ (referenceChart g N)}
  {μ : ℝ} {cl : ℝ → ℝ}

/-- The page places are the frame of the identity of the plane: it is smooth below the end. -/
theorem contMDiffAt_frameRead_id (hK : IsRegionChart (reference_le g) δ (referenceChart g N))
    (hc : IsBandLevel g μ cl) {z : (BordismB.cylinder (atomSurface g).surface).carrier}
    (hz : ((BordismB.cylinderDiffeomorph (atomSurface g).surface z).1 : ℝ) < 1) :
    ContMDiffAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (frameRead N id hc) z :=
  contMDiffAt_frameRead_of_contDiffAt hK (fun _ _ => contDiffAt_id) hc hz

/-- **A frame of the page places equal to a frame of the plane near a point** reads near it as
that frame. -/
theorem frame_eventuallyEq (hK : IsRegionChart (reference_le g) δ (referenceChart g N))
    (hc : IsBandLevel g μ cl) {R : ℝ × ℝ → ℝ × ℝ} {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {X : Type*}
    [TopologicalSpace X] {f : X → (BordismB.cylinder (atomSurface g).surface).carrier} {u : X}
    (hf : ContinuousAt f u)
    (hz : ((BordismB.cylinderDiffeomorph (atomSurface g).surface (f u)).1 : ℝ) < 1)
    (hΦ : ∀ᶠ y in 𝓝 (frameRead N id hc (f u)),
      Φ y = ((R (y.1, y.2.1)).1, (R (y.1, y.2.1)).2, y.2.2)) :
    (fun s => Φ (frameRead N id hc (f s))) =ᶠ[𝓝 u] fun s => frameRead N R hc (f s) :=
  (((contMDiffAt_frameRead_id hK hc hz).continuousAt.comp hf).eventually hΦ).mono fun _ h => h

variable {A : RegionCollar hδ hK} {Ks ε η r₀ : ℝ}

/-- Along the legs the position is smooth in the chart of their tetrahedron. -/
theorem LayerPosition.contMDiffAt_chart (P : LayerPosition A N Ks ε η r₀)
    (a : Fin (doubleCollar hδ hK).card × Fin 4) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞
      (fun p => P.map ((doubleCollar hδ hK).chart a.1 p)) (DualModel.leg a.2 t) := by
  refine ((P.regular.chart_regular a.1 _
    (.inr (mem_iUnion.2 ⟨a.2, mem_image_of_mem _ ht⟩))).1.contMDiffAt).congr_of_eventuallyEq ?_
  exact .of_forall fun p => (TetraSystem.chart_map ..).symm

variable {d w₁ w₂ σ : ℝ} {P : LayerPosition A N Ks ε η r₀}

namespace LayerSeparation

variable (S : LayerSeparation P d w₁ w₂ σ)

/-- **A leg of the picture**: the separated leg in the ray frame, slowed down by `φ` towards the
ends. -/
def picLeg (R : ℝ × ℝ → ℝ × ℝ) (hc : IsBandLevel g μ cl) (φ : ℝ → ℝ) (x : RegionIndex g)
    (c : Bool) (j : Fin 4) : ℝ → ℝ × ℝ × ℝ :=
  S.legView R hc (layerTetrahedron hδ hK x c, j) ∘ if j = freshLeg x then φ else id

theorem picLeg_of_ne {R : ℝ × ℝ → ℝ × ℝ} (hc : IsBandLevel g μ cl) (φ : ℝ → ℝ)
    {x : RegionIndex g} (c : Bool) {j : Fin 4} (hj : j ≠ freshLeg x) :
    S.picLeg R hc φ x c j = S.legView R hc (layerTetrahedron hδ hK x c, j) := by
  rw [picLeg, if_neg hj, comp_id]

theorem picLeg_fresh {R : ℝ × ℝ → ℝ × ℝ} (hc : IsBandLevel g μ cl) (φ : ℝ → ℝ)
    (x : RegionIndex g) (c : Bool) :
    S.picLeg R hc φ x c (freshLeg x) =
      S.legView R hc (layerTetrahedron hδ hK x c, freshLeg x) ∘ φ := by
  rw [picLeg, if_pos rfl]

/-- A separated leg is smooth in the ray frame below the end. -/
theorem contDiffAt_legView {R : ℝ → ℝ × ℝ → ℝ × ℝ} (hR : IsPlanePath fanDomain R)
    (hc : IsBandLevel g μ cl) {a : Fin (doubleCollar hδ hK).card × Fin 4} {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1 ∨ t ∈ Icc (0 : ℝ) 2 ∧ ∃ b, (doubleCollar hδ hK).mate a = some b)
    (hh : S.legHeight a t < 1) : ContDiffAt ℝ ∞ (S.legView (R 1) hc a) t := by
  have hP : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ (P.legPlace a) t := by
    rcases ht with ht | ⟨ht, b, hb⟩
    exacts [P.contMDiffAt_legPlace_of_lt a ht, P.contMDiffAt_legPlace hb ht]
  exact ((contMDiffAt_frameRead hK hR hc hh).comp t
    (S.move.contMDiff.contMDiffAt.comp t hP)).contDiffAt

end LayerSeparation

end FurtherProofs.Orbifold

end
