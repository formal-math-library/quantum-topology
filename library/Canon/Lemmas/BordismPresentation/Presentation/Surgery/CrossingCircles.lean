/-
The belt circles on the two sides of a change of order of two critical points.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.AboveValue
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.PartLevels
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.SlabPiece
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.UpperUnique

/-!
# Circles at a change of order

Let `F` and `G` be close to `f`, with the point `p` below a level `c` for `F` and above a level
`c'` for `G`, and let `f` have a radial disc at `p`.  The circle of the disc at the level `c` of
`F` is the circle of `p` in that level, the circle at a fixed level of `f`, moved to the top, is
the circle of `p` in the outgoing end for `G`, and the two are homotopic above `c`.

## Main results

* `BordismPresentation.IsPart.isUpperCircle_of_rimCircle`: circles of parts which are upper
  circles.
* `BordismPresentation.Surgery.exists_crossingCircles`: the circles at a change of order.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter BordismB

noncomputable section

namespace BordismPresentation

open Surgery

variable {M N A B : ClosedOrientedManifold 2} {W : BordismB M N} {F : W.carrier → ℝ}
  {c d : ℝ} {V : BordismB A B} {j : V.carrier → W.carrier} {v : V.carrier}
  {U : Set W.carrier} {δ : EuclideanSpace ℝ (Fin 2) → W.carrier} {R : ℝ}

namespace IsPart

/-- A circle of a part which, between the levels and above the value at the centre, is the same
as a circle of a radial disc is an upper circle of the restricted function. -/
theorem isUpperCircle_of_rimCircle (h : IsPart W F c d V j) (hv : F (j v) ∈ Ioo c d)
    (D : IsRadialDisc (𝓡∂ (2 + 1)) F (j v) U δ R) {ρ : C(Circle, ℝ)}
    (hρ : ∀ u, ρ u ∈ Icc 0 R) (hpos : ∀ u, 0 < ρ u) (hd : ∀ u, F (D.rimCircle ρ hρ u) ≤ d)
    {σ : C(Circle, V.carrier)}
    (hσ : SameCircleOn {x | F (j v) < F x ∧ F x ∈ Icc c d} (D.rimCircle ρ hρ) (h.map.comp σ)) :
    IsUpperCircle (𝓡∂ (2 + 1)) (F ∘ j) v σ := by
  have hvb : v ∉ (𝓡∂ (2 + 1)).boundary V.carrier := fun hb => by
    rcases (h.mem_boundary_iff v).1 hb with e | e
    · exact hv.1.ne' e
    · exact hv.2.ne e
  have hl := h.isLocalDiffeomorphAt v hvb
  have hsrc : j v ∈ hl.localInverse.source := hl.localInverse_mem_source
  have hinv : hl.localInverse (j v) = v := hl.localInverse_left_inv hl.localInverse_mem_target
  have hright : ∀ᶠ x in 𝓝 (j v), j (hl.localInverse x) = x := hl.localInverse_eventuallyEq_right
  have D' : IsUpDisc (𝓡∂ (2 + 1)) (F ∘ j) v (hl.localInverse ∘ δ) := by
    have h1 : IsUpDisc (𝓡∂ (2 + 1)) ((F ∘ j) ∘ hl.localInverse) (j v) δ :=
      D.isUpDisc.congr (hright.mono fun x hx => congrArg F hx)
    have h2 := h1.comp (hl.localInverse_contMDiffAt.mdifferentiableAt (by simp))
      (eventually_of_mem (hl.localInverse_open_source.mem_nhds hsrc) fun x hx =>
        hl.localInverse.contMDiffOn_toFun.continuousOn.continuousAt
          (hl.localInverse_open_source.mem_nhds hx))
    rwa [hinv] at h2
  have hδ : ∀ᶠ z in 𝓝 0, j (hl.localInverse (δ z)) = δ z := D.isUpDisc.tendsto.eventually hright
  obtain ⟨R', hR', hball⟩ := Metric.eventually_nhds_iff_ball.1 hδ
  refine ⟨_, D', ?_⟩
  filter_upwards [D.eventually_sameCircleOn hρ hpos, D'.eventually_exists_circle univ_mem,
    Ioo_mem_nhdsGT hR'] with r h₁' h₂' hr
  obtain ⟨a, ha, ha'⟩ := h₁'
  obtain ⟨a', ha₁, -⟩ := h₂'
  have hcomp : h.map.comp a' = a := ContinuousMap.ext fun u => by
    show j (a' u) = a u
    rw [ha₁, ha, comp_apply]
    refine hball _ (mem_ball_zero_iff.2 ?_)
    rw [norm_smul, norm_discBoundary, mul_one, Real.norm_of_nonneg hr.1.le]
    exact hr.2
  have h3 : SameCircleOn {x | F (j v) < F x ∧ F x ∈ Icc c d} a (h.map.comp σ) :=
    (ha'.mono fun x hx => by
      obtain ⟨-, u, h1, h2⟩ := hx
      exact ⟨h1, hv.1.le.trans h1.le, h2.trans (hd u)⟩).trans hσ
  rw [← hcomp] at h3
  exact ⟨a', ha₁, (h.sameCircleOn (fun x hx => hx.2) h3).mono fun x hx => hx.1⟩

end IsPart

namespace Surgery

variable {G f : W.carrier → ℝ} {A₂ B₂ A₃ : ClosedOrientedManifold 2}
  {V₂ : BordismB B B₂} {j₂ : V₂.carrier → W.carrier} {V₃ : BordismB A₃ B₂}
  {j₃ : V₃.carrier → W.carrier} {v₃ : V₃.carrier} {a a' b c' η κ : ℝ} {e : C(B₂.carrier, W.carrier)}

/-- **The circles at a change of order.**  The point `p`, at which `f` has a radial disc, is
below the level `c` for `F` and above `c'` for `G`, both within `κ` of `f` and differing from it
by constants on the disc.  Then the circle `σ` of the disc at the level `c` of `F` is the circle
`γ` of `p` in that level, the circle of the disc at the level `f p + η`, moved to the outgoing
end as `T`, is the circle `γ'` of `p` for `G`, and `γ` and `γ'` are homotopic above `c`. -/
theorem exists_crossingCircles
    (D : IsRadialDisc (𝓡∂ (2 + 1)) f (j v) U δ R) {s s' : ℝ}
    (hFU : ∀ x ∈ U, F x = f x + s) (hGU : ∀ x ∈ U, G x = f x + s')
    (hF : ∀ x, |F x - f x| ≤ κ) (hG : ∀ x, |G x - f x| ≤ κ)
    (hFb : ∀ x, F x ≤ b) (hGb : ∀ x, G x ≤ b)
    (h₁ : IsPart W F a c V j) (h₂ : IsPart W F c b V₂ j₂) (h₃ : IsPart W G c' b V₃ j₃)
    (hmid : ∀ y, j (V.outEnd y) = j₂ (V₂.inEnd y))
    (he₂ : ∀ y, j₂ (V₂.outEnd y) = e y) (he₃ : ∀ y, j₃ (V₃.outEnd y) = e y)
    (hM₁ : IsMorseFunctionOn V (F ∘ j) a c)
    (hC₁ : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (F ∘ j) x} = {v})
    (hM₃ : IsMorseFunctionOn V₃ (G ∘ j₃) c' b)
    (hC₃ : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (G ∘ j₃) x} = {v₃})
    (hv₃ : j₃ v₃ = j v) (hcη : c ≤ f (j v) + η - κ) (hGη : G (j v) < f (j v) + η - κ)
    {ρ : C(Circle, ℝ)} (hρ : ∀ u, ρ u ∈ Icc 0 R) (hρ₀ : ∀ u, 0 < ρ u)
    (hρc : ∀ u, F (D.rimCircle ρ hρ u) = c)
    {ρ' : C(Circle, ℝ)} (hρ' : ∀ u, ρ' u ∈ Icc 0 R) (hρ'₀ : ∀ u, 0 < ρ' u)
    (hρ'c : ∀ u, f (D.rimCircle ρ' hρ' u) = f (j v) + η)
    {T : C(Circle, B₂.carrier)}
    (hT : SameCircleOn {x | f (j v) + η ≤ f x} (D.rimCircle ρ' hρ') (e.comp T))
    {γ : C(Circle, B.carrier)} (hind : HasIndexAt (𝓡∂ (2 + 1)) (F ∘ j) v 1 2)
    (hγ : IsUpperCircle (𝓡∂ (2 + 1)) (F ∘ j) v (V.outEnd.comp γ))
    {γ' : C(Circle, B₂.carrier)} (hind' : HasIndexAt (𝓡∂ (2 + 1)) (G ∘ j₃) v₃ 1 2)
    (hγ' : IsUpperCircle (𝓡∂ (2 + 1)) (G ∘ j₃) v₃ (V₃.outEnd.comp γ')) :
    ∃ σ : C(Circle, B.carrier), (h₁.map.comp V.outEnd).comp σ = D.rimCircle ρ hρ ∧
      SameCircle γ σ ∧ SameCircle γ' T ∧
        SameCircle (V₂.inEnd.comp γ) (V₂.outEnd.comp γ') := by
  have hp : F (j v) ∈ Ioo a c := hM₁.apply_mem_Ioo_of_isCriticalPoint (hC₁.ge (mem_singleton v))
  have hp₃ : G (j v) ∈ Ioo c' b :=
    hv₃ ▸ hM₃.apply_mem_Ioo_of_isCriticalPoint (hC₃.ge (mem_singleton v₃))
  have DF := D.congr_add_const hFU
  have DG := D.congr_add_const hGU
  obtain ⟨σ, hσ⟩ := h₁.exists_outCircle _ hρc
  have hσ' : SameCircle γ σ := by
    refine sameCircle_of_isUpperCircle hM₁ hC₁ hind hγ
      (h₁.isUpperCircle_of_rimCircle hp DF hρ hρ₀ (fun u => (hρc u).le) ?_)
    rw [show h₁.map.comp (V.outEnd.comp σ) = DF.rimCircle ρ hρ from hσ]
    exact SameCircleOn.refl fun u => by
      show F (j v) < F (D.rimCircle ρ hρ u) ∧ F (D.rimCircle ρ hρ u) ∈ Icc a c
      rw [hρc u]
      exact ⟨hp.2, h₁.lt.le, le_rfl⟩
  have heT : h₃.map.comp (V₃.outEnd.comp T) = e.comp T :=
    ContinuousMap.ext fun u => he₃ (T u)
  have hT' : SameCircle γ' T := by
    refine sameCircle_of_isUpperCircle hM₃ hC₃ hind' hγ' ?_
    refine h₃.isUpperCircle_of_rimCircle (v := v₃) (hv₃.symm ▸ hp₃) (hv₃.symm ▸ DG) hρ' hρ'₀
      (fun u => hGb _) ?_
    rw [heT]
    refine SameCircleOn.mono (S := {x | f (j v) + η ≤ f x}) ?_ fun x (hx : f (j v) + η ≤ f x) => ?_
    · exact hT
    · have h1 := (abs_le.1 (hG x)).1
      refine ⟨?_, ?_, hGb x⟩ <;> rw [← hv₃] at * <;> linarith [hp₃.1]
  refine ⟨σ, hσ, hσ', hT', ?_⟩
  have hseg : SameCircleOn {x | F x ∈ Icc c b} (D.rimCircle ρ hρ) (e.comp T) := by
    refine SameCircleOn.trans (D.sameCircleOn_rimCircle hρ hρ' fun u t ht => ?_)
      (hT.mono fun x (hx : f (j v) + η ≤ f x) => ⟨by linarith [(abs_le.1 (hF x)).1], hFb x⟩)
    refine ⟨?_, hFb _⟩
    have hmem := DF.apply_mem_uIcc (norm_discBoundary u) (hρ u) (hρ' u) ht
    refine (le_inf ?_ ?_).trans hmem.1
    · exact (hρc u).ge
    · show c ≤ F (D.rimCircle ρ' hρ' u)
      linarith [(abs_le.1 (hF (D.rimCircle ρ' hρ' u))).1, hρ'c u]
  have h1 : SameCircle (V₂.inEnd.comp σ) (V₂.outEnd.comp T) := by
    refine h₂.sameCircle (S := {x | F x ∈ Icc c b}) (fun x hx => hx) ?_
    rwa [show h₂.map.comp (V₂.inEnd.comp σ) = D.rimCircle ρ hρ from
      (ContinuousMap.ext fun u => (hmid (σ u)).symm).trans hσ,
      show h₂.map.comp (V₂.outEnd.comp T) = e.comp T from ContinuousMap.ext fun u => he₂ (T u)]
  exact ((hσ'.map V₂.inEnd).trans h1).trans (hT'.map V₂.outEnd).symm

end Surgery

end BordismPresentation
