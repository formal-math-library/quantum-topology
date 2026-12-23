/-
The link diagram of a marked diagram is unique.
-/
import Canon.Lemmas.Diagram.MarkedImage
import Canon.Lemmas.Skein.Fibred.CrossingChart

/-!
# Uniqueness of the link diagram of a marked diagram

`Diagram.MarkedDiagram.exists_surfaceDiagram` gives a link diagram in the sense of
`Skein.SurfaceDiagram` with the curves, the vertices and the marked corners of a marked diagram.
Here we show that these three properties determine the link diagram.

## Main results

* `Diagram.MarkedDiagram.germ_mul_pos_eq_of_axes`: two systems of plane coordinates in which the
  same two curves are the coordinate axes have the same pair of opposite quadrants.
* `Diagram.MarkedDiagram.eq_of_surfaceDiagram`: two link diagrams with the curves, the vertices
  and the marked corners of one marked diagram are equal.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Diagram

namespace MarkedDiagram

open Skein.SurfaceDiagram

variable {F : Type*} [TopologicalSpace F]

/-- **Coordinates with the same axes have the same quadrants.**  Let `α` and `β` be curves
through the point `p` of a space `F`, and let `e` and `e'` be two systems of plane coordinates
near `p` in each of which `α` is the first coordinate axis and `β` the second one, each with its
parameter as coordinate.  Then the pairs of opposite quadrants on which the product of the two
coordinates is positive have the same germ at `p`. -/
theorem germ_mul_pos_eq_of_axes {p : F} {α β : ℝ → F}
    {e e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (hα : ContinuousAt α 0)
    (hβ : ContinuousAt β 0) (hαp : α 0 = p) (hβp : β 0 = p) (hp : p ∈ e.source)
    (hp' : p ∈ e'.source)
    (he : ∀ᶠ τ in 𝓝 (0 : ℝ), e (α τ) = !₂[τ, 0] ∧ e (β τ) = !₂[0, τ])
    (he' : ∀ᶠ τ in 𝓝 (0 : ℝ), e' (α τ) = !₂[τ, 0] ∧ e' (β τ) = !₂[0, τ]) :
    ((fun q => 0 < e q 0 * e q 1 : F → Prop) : Filter.Germ (𝓝 p) Prop) =
      ((fun q => 0 < e' q 0 * e' q 1 : F → Prop) : Filter.Germ (𝓝 p) Prop) := by
  have hz : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by
    ext k
    fin_cases k <;> simp
  have h0 : e p = 0 := by rw [← hαp, he.self_of_nhds.1, hz]
  -- the two curves stay in both domains
  have hsrc : e.source ∩ e'.source ∈ 𝓝 p :=
    inter_mem (e.open_source.mem_nhds hp) (e'.open_source.mem_nhds hp')
  have hαs : ∀ᶠ τ in 𝓝 (0 : ℝ), α τ ∈ e.source ∩ e'.source :=
    hα.eventually (by rw [hαp]; exact hsrc)
  have hβs : ∀ᶠ τ in 𝓝 (0 : ℝ), β τ ∈ e.source ∩ e'.source :=
    hβ.eventually (by rw [hβp]; exact hsrc)
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff.1 (he.and (he'.and (hαs.and hβs)))
  have hτ : ∀ τ : ℝ, |τ| < r₁ → (e (α τ) = !₂[τ, 0] ∧ e (β τ) = !₂[0, τ]) ∧
      (e' (α τ) = !₂[τ, 0] ∧ e' (β τ) = !₂[0, τ]) ∧ α τ ∈ e.source ∩ e'.source ∧
      β τ ∈ e.source ∩ e'.source := fun τ h => hball (by simpa using h)
  -- a square on which the change of coordinates is defined
  have hW : e.target ∩ e.symm ⁻¹' e'.source ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 2)) := by
    have ht : e p ∈ e.target := e.map_source hp
    rw [← h0]
    refine inter_mem (e.open_target.mem_nhds ht) ((e.continuousAt_symm ht).preimage_mem_nhds ?_)
    rw [e.left_inv hp]
    exact e'.open_source.mem_nhds hp'
  obtain ⟨r₂, hr₂, hbox⟩ := Skein.Fibred.exists_plane_box_subset hW
  have hr : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  have hsub : {x : EuclideanSpace ℝ (Fin 2) | |x 0| < min r₁ r₂ ∧ |x 1| < min r₁ r₂} ⊆
      e.target ∩ e.symm ⁻¹' e'.source := fun x hx =>
    hbox x (hx.1.trans_le (min_le_right _ _)) (hx.2.trans_le (min_le_right _ _))
  have hcont : ContinuousOn (fun x => e' (e.symm x))
      {x : EuclideanSpace ℝ (Fin 2) | |x 0| < min r₁ r₂ ∧ |x 1| < min r₁ r₂} :=
    e'.continuousOn.comp (e.continuousOn_symm.mono fun x hx => (hsub hx).1)
      fun x hx => (hsub hx).2
  have hinj : InjOn (fun x => e' (e.symm x))
      {x : EuclideanSpace ℝ (Fin 2) | |x 0| < min r₁ r₂ ∧ |x 1| < min r₁ r₂} := by
    intro x hx y hy hxy
    have h1 : e.symm x = e.symm y := e'.injOn (hsub hx).2 (hsub hy).2 hxy
    exact e.symm.injOn (hsub hx).1 (hsub hy).1 h1
  have hfix : ∀ x : EuclideanSpace ℝ (Fin 2), |x 0| < min r₁ r₂ → |x 1| < min r₁ r₂ →
      (x 0 = 0 ∨ x 1 = 0) → e' (e.symm x) = x := by
    intro x hx0 hx1 hx
    rcases hx with hx | hx
    · obtain ⟨h1, h2, -, h3⟩ := hτ (x 1) (hx1.trans_le (min_le_left _ _))
      have hxe : x = e (β (x 1)) := by
        rw [h1.2]
        ext k
        fin_cases k <;> simp [hx]
      rw [(congrArg e.symm hxe).trans (e.left_inv h3.1), h2.2, ← h1.2]
      exact hxe.symm
    · obtain ⟨h1, h2, h3, -⟩ := hτ (x 0) (hx0.trans_le (min_le_left _ _))
      have hxe : x = e (α (x 0)) := by
        rw [h1.1]
        ext k
        fin_cases k <;> simp [hx]
      rw [(congrArg e.symm hxe).trans (e.left_inv h3.1), h2.1, ← h1.1]
      exact hxe.symm
  obtain ⟨r', hr', hsign⟩ := Skein.Fibred.exists_forall_sign_apply_eq hr hcont hinj hfix
  refine Filter.Germ.coe_eq.2 ?_
  have hpre : e ⁻¹' {x : EuclideanSpace ℝ (Fin 2) | |x 0| < r' ∧ |x 1| < r'} ∈ 𝓝 p :=
    (e.continuousAt hp).preimage_mem_nhds (by
      rw [h0]
      exact Skein.Fibred.plane_box_mem_nhds hr')
  filter_upwards [e.open_source.mem_nhds hp, hpre] with q hq hqb
  have hs := hsign (e q) hqb.1 hqb.2
  rw [e.left_inv hq] at hs
  refine propext ?_
  rw [← sign_eq_one_iff, ← sign_eq_one_iff, sign_mul, sign_mul, hs 0, hs 1]

variable [ChartedSpace (EuclideanHalfSpace 2) F] {n : ℕ}

/-- **The link diagram of a marked diagram is unique.**  Two link diagrams on the same curves
whose crossings are the vertices of the marked diagram `D` and whose marked pairs of corners are
given by the marked corners of `D`, as in `Diagram.MarkedDiagram.exists_surfaceDiagram`, are
equal. -/
theorem eq_of_surfaceDiagram [IsManifold (𝓡∂ 2) ∞ F] (D : MarkedDiagram (𝓡∂ 2) F n) {B : Set F}
    {S S' : Skein.SurfaceDiagram B} (hc : S.carrier = S'.carrier)
    (hx : S.crossings = {x | ∃ i j s t, D i s = x ∧ D j t = x ∧ ¬ SameParam i j s t})
    (hx' : S'.crossings = {x | ∃ i j s t, D i s = x ∧ D j t = x ∧ ¬ SameParam i j s t})
    (hm : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
      ∃ e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)),
        IsSmoothChart (𝓡 2) e ∧ D i s ∈ e.source ∧
        S.mark (D i s) =
          ((fun q => 0 < e q 0 * e q 1 : F → Prop) : Filter.Germ (𝓝 (D i s)) Prop) ∧
        ∀ᶠ τ in 𝓝 (0 : ℝ), e (D i (s + D.aheadSign i s * τ)) = !₂[τ, 0] ∧
          e (D j (t + D.aheadSign j t * τ)) = !₂[0, τ])
    (hm' : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
      ∃ e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)),
        IsSmoothChart (𝓡 2) e ∧ D i s ∈ e.source ∧
        S'.mark (D i s) =
          ((fun q => 0 < e q 0 * e q 1 : F → Prop) : Filter.Germ (𝓝 (D i s)) Prop) ∧
        ∀ᶠ τ in 𝓝 (0 : ℝ), e (D i (s + D.aheadSign i s * τ)) = !₂[τ, 0] ∧
          e (D j (t + D.aheadSign j t * τ)) = !₂[0, τ]) :
    S = S' := by
  refine Skein.SurfaceDiagram.ext' hc (funext fun p => ?_)
  by_cases hp : ∃ i j s t, D i s = p ∧ D j t = p ∧ ¬ SameParam i j s t
  · obtain ⟨i, j, s, t, rfl, hj, hne⟩ := hp
    obtain ⟨e, -, hmem, hmk, hev⟩ := hm i j s t hj.symm hne
    obtain ⟨e', -, hmem', hmk', hev'⟩ := hm' i j s t hj.symm hne
    rw [hmk, hmk']
    have hcont : ∀ (k : Fin n) (u c : ℝ), ContinuousAt (fun τ : ℝ => D k (u + c * τ)) 0 :=
      fun k u c => ((D.contMDiff k).continuous.comp (by fun_prop)).continuousAt
    exact germ_mul_pos_eq_of_axes (α := fun τ => D i (s + D.aheadSign i s * τ))
      (β := fun τ => D j (t + D.aheadSign j t * τ)) (hcont i s _) (hcont j t _)
      (by simp) (by simp [hj]) hmem hmem' hev hev'
  · have h1 : p ∉ S.crossings := by
      rw [hx]
      exact hp
    have h2 : p ∉ S'.crossings := by
      rw [hx']
      exact hp
    rw [S.mark_eq_false_of_notMem h1, S'.mark_eq_false_of_notMem h2]

end MarkedDiagram

end Diagram
