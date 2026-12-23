/-
The ribbons of a figure along the separated legs, in the ray frame.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.LegPictures.Legs

/-!
# A figure that reads the layers

A figure reads the layers in a frame of the page places when it has their ribbons in this frame
above height one half, in every scaling, and the frame is the ray frame near them in a band of
times.  Then it has the ribbons of the legs in the ray frame there.

## Main definitions

* `FurtherProofs.Orbifold.LayerSeparation.ReadsLayers`: such a figure.

## Main results

* `FurtherProofs.Orbifold.LayerSeparation.ReadsLayers.ribbon_mem`, `crossing_mem`: the
  ribbons in the ray frame.
-/

open Set Filter Function Topology DefectTQFT RibbonGraphB FieldTheoryResults.Orbifold
open CategoryTheory
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {g N : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {hδ : IsRegionPattern g δ} {hK : IsRegionChart (reference_le g) δ (referenceChart g N)}
  {μ : ℝ} {cl : ℝ → ℝ} {A : RegionCollar hδ hK} {Ks ε η r₀ d w₁ w₂ σ : ℝ}
  {P : LayerPosition A N Ks ε η r₀}

namespace LayerSeparation

variable (S : LayerSeparation P d w₁ w₂ σ) {C : Type u} [Category.{v} C]

/-- **A figure reads the layers** in the frame `Φ` of the page places, which is that of `R` near
them at the times up to `fin` from the middle. -/
structure ReadsLayers (R : ℝ × ℝ → ℝ × ℝ) (hc : IsBandLevel g μ cl)
    (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (F : Figure C) (T : C) (fin : ℝ) : Prop where
  germ : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ S.legHeight a t → S.legHeight a t < 1 →
    |(S.legView R hc a t).2.2 - 1 / 2| ≤ fin →
    ∀ᶠ y in 𝓝 (frameRead N id hc (S.move (P.legPlace a t))),
      Φ y = ((R (y.1, y.2.1)).1, (R (y.1, y.2.1)).2, y.2.2)
  mem : ∀ a, ∀ t ∈ Ico (0 : ℝ) 1, 1 / 2 ≤ S.legHeight a t → S.legHeight a t < 1 →
    ∀ α > (0 : ℝ), ∀ β > (0 : ℝ), ∀ m : ℝ,
      let γ := fun s => Φ (frameRead N id hc (S.move (P.legPlace a s)))
      (γ t, (α * outward ((doubleCollar hδ hK).positive a.1 == DualModel.isUpper a.2)) • deriv γ t,
        β • fderiv ℝ
          (fun p => Φ (frameRead N id hc (S.move (P.map ((doubleCollar hδ hK).chart a.1 p)))))
            (DualModel.leg a.2 t) (DualModel.legFraming a.2 t) + m • deriv γ t, T) ∈ F.1
  cross : ∀ a b, (doubleCollar hδ hK).mate a = some b → (doubleCollar hδ hK).outgoing a = true →
    1 / 2 ≤ S.legHeight a 1 → S.legHeight a 1 < 1 → ∀ α > (0 : ℝ), ∀ β > (0 : ℝ), ∀ m : ℝ,
      let γ := fun s => Φ (frameRead N id hc (S.move (P.legPlace a s)))
      (γ 1, α • deriv γ 1,
        β • fderiv ℝ
          (fun w => Φ (frameRead N id hc (S.move (P.map ((doubleCollar hδ hK).sew a b w)))))
            0 (1, 0, 0) + m • deriv γ 1, T) ∈ F.1

namespace ReadsLayers

variable {S} {R : ℝ → ℝ × ℝ → ℝ × ℝ} {hc : IsBandLevel g μ cl} {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {F : Figure C} {T : C} {fin : ℝ}

/-- **The ribbons of the legs in the ray frame**: in every velocity of the direction and every
framing of the side. -/
theorem ribbon_mem (h : S.ReadsLayers (R 1) hc Φ F T fin)
    {a : Fin (doubleCollar hδ hK).card × Fin 4} {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (hlo : 1 / 2 ≤ S.legHeight a t) (hhi : S.legHeight a t < 1)
    (hfin : |(S.legView (R 1) hc a t).2.2 - 1 / 2| ≤ fin) {e : Bool} {s : ℝ}
    (hs : 0 < outward e * s *
      outward ((doubleCollar hδ hK).positive a.1 == DualModel.isUpper a.2))
    {k : ℝ} (hk : 0 < k) (m : ℝ) :
    (S.legView (R 1) hc a t, outward e • (s • deriv (S.legView (R 1) hc a) t),
      k • fderiv ℝ
        (fun p => frameRead N (R 1) hc (S.move (P.map ((doubleCollar hδ hK).chart a.1 p))))
          (DualModel.leg a.2 t) (DualModel.legFraming a.2 t) +
        m • deriv (S.legView (R 1) hc a) t, T) ∈ F.1 := by
  have hgerm := h.germ a t (Ico_subset_Icc_self ht) hlo hhi hfin
  have hz : P.map ((doubleCollar hδ hK).chart a.1 (DualModel.leg a.2 t)) = P.legPlace a t := by
    rw [P.legPlace_of_le a ht.2.le]
    rfl
  have e₁ : (fun r => Φ (frameRead N id hc (S.move (P.legPlace a r)))) =ᶠ[𝓝 t]
      S.legView (R 1) hc a :=
    frame_eventuallyEq hK hc
      (S.move.continuous.continuousAt.comp (P.contMDiffAt_legPlace_of_lt a ht).continuousAt) hhi
      hgerm
  have e₂ : (fun p => Φ (frameRead N id hc
      (S.move (P.map ((doubleCollar hδ hK).chart a.1 p))))) =ᶠ[𝓝 (DualModel.leg a.2 t)]
      fun p => frameRead N (R 1) hc (S.move (P.map ((doubleCollar hδ hK).chart a.1 p))) := by
    refine frame_eventuallyEq hK hc
      (S.move.continuous.continuousAt.comp (P.contMDiffAt_chart a ht).continuousAt) ?_ ?_
    · show ((BordismB.cylinderDiffeomorph (atomSurface g).surface
        (S.move (P.map ((doubleCollar hδ hK).chart a.1 (DualModel.leg a.2 t))))).1 : ℝ) < 1
      rw [hz]
      exact hhi
    · show ∀ᶠ y in 𝓝 (frameRead N id hc
        (S.move (P.map ((doubleCollar hδ hK).chart a.1 (DualModel.leg a.2 t))))), _
      rw [hz]
      exact hgerm
  set o := outward ((doubleCollar hδ hK).positive a.1 == DualModel.isUpper a.2)
  have ho : o * o = 1 := by simp only [o, outward]; split_ifs <;> norm_num
  have hm := h.mem a t ht hlo hhi (outward e * s * o) hs k hk m
  simp only [e₁.deriv_eq, e₂.fderiv_eq, e₁.eq_of_nhds] at hm
  rw [smul_smul]
  rwa [mul_assoc _ o o, ho, mul_one] at hm

/-- **The ribbon at a face in the ray frame.** -/
theorem crossing_mem (h : S.ReadsLayers (R 1) hc Φ F T fin)
    {a b : Fin (doubleCollar hδ hK).card × Fin 4} (hab : (doubleCollar hδ hK).mate a = some b)
    (ha : (doubleCollar hδ hK).outgoing a = true) (hlo : 1 / 2 ≤ S.legHeight a 1)
    (hhi : S.legHeight a 1 < 1) (hfin : |(S.legView (R 1) hc a 1).2.2 - 1 / 2| ≤ fin)
    {e : Bool} {s : ℝ} (hs : 0 < outward e * s) {k : ℝ} (hk : 0 < k) (m : ℝ) :
    (S.legView (R 1) hc a 1, outward e • (s • deriv (S.legView (R 1) hc a) 1),
      k • S.sewFraming (R 1) hc a b 1 + m • deriv (S.legView (R 1) hc a) 1, T) ∈ F.1 := by
  have hgerm := h.germ a 1 (right_mem_Icc.2 zero_le_one) hlo hhi hfin
  have hz : P.map ((doubleCollar hδ hK).sew a b 0) = P.legPlace a 1 := by
    rw [P.legPlace_eq_sew hab (by norm_num) (by norm_num), sub_self, mul_zero]
    rfl
  have e₁ : (fun r => Φ (frameRead N id hc (S.move (P.legPlace a r)))) =ᶠ[𝓝 1]
      S.legView (R 1) hc a :=
    frame_eventuallyEq hK hc (S.move.continuous.continuousAt.comp
      (P.contMDiffAt_legPlace hab (by norm_num)).continuousAt) hhi hgerm
  have hsew : ContinuousAt (fun w => P.map ((doubleCollar hδ hK).sew a b w)) 0 :=
    P.map.continuous.continuousAt.comp
      (((doubleCollar hδ hK).continuousOn_sew hab).continuousAt
        (Metric.ball_mem_nhds _ (by norm_num)))
  have e₂ : (fun w => Φ (frameRead N id hc
      (S.move (P.map ((doubleCollar hδ hK).sew a b w))))) =ᶠ[𝓝 0]
      fun w => frameRead N (R 1) hc (S.move (P.map ((doubleCollar hδ hK).sew a b w))) := by
    refine frame_eventuallyEq hK hc (S.move.continuous.continuousAt.comp hsew) ?_ ?_
    · show ((BordismB.cylinderDiffeomorph (atomSurface g).surface
        (S.move (P.map ((doubleCollar hδ hK).sew a b 0)))).1 : ℝ) < 1
      rw [hz]
      exact hhi
    · show ∀ᶠ y in 𝓝 (frameRead N id hc (S.move (P.map ((doubleCollar hδ hK).sew a b 0)))), _
      rw [hz]
      exact hgerm
  have hm := h.cross a b hab ha hlo hhi _ hs k hk m
  simp only [e₁.deriv_eq, e₂.fderiv_eq, e₁.eq_of_nhds] at hm
  rw [smul_smul, sewFraming, sub_self, mul_zero]
  exact hm

end ReadsLayers

end LayerSeparation

end FurtherProofs.Orbifold

end
