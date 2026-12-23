/-
The product over an arc of values over which a map to the circle turns forward.
-/
import Canon.Lemmas.CircleFibration.RegularFibre
import Canon.Lemmas.Topology.MappingTorus.Bundle

/-!
# The product over a forward arc

A smooth map to the circle of a compact manifold with boundary that turns forward, along a field
tangent to the boundary, at all points over a closed arc shorter than the circle is a product over
that arc: the flow of the normalised field runs through the arc at unit speed.

## Main results

* `Circle.exists_homeomorph_prod_of_forward_arc`
-/

open scoped Topology Manifold ContDiff Real
open Set Filter MappingTorusB

namespace Circle

variable {n : ℕ} [NeZero n] {W : Type*} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace n) W] [IsManifold (𝓡∂ n) ∞ W]

/-- **The product over a forward arc.**  A map that turns forward along a field tangent to the
boundary over the arc `[a, b]`, in turns, is a product of the arc and the fibre over `a` there. -/
theorem exists_homeomorph_prod_of_forward_arc {g : W → Circle}
    (hg : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ))
    {v : (x : W) → TangentSpace (𝓡∂ n) x}
    (hv : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ n) W)))
    (htan : ∀ x, (𝓡∂ n).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin n)) (v x) 0 = 0)
    {a b : ℝ} (hab : a ≤ b) (hb : b < a + 1)
    (hpos : ∀ x, g x ∈ (fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b →
      0 < angularSpeed (𝓡∂ n) g x (v x)) :
    ∃ h : ↥(g ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) ≃ₜ
        ↥((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b) × ↥(g ⁻¹' {Circle.exp (2 * π * a)}),
      ∀ x, ((h x).1 : Circle) = g x := by
  set e : ℝ → Circle := fun t => Circle.exp (2 * π * t) with he
  have hec : Continuous e := by fun_prop
  have hgc : Continuous g := continuous_induced_rng.2 hg.continuous
  set U : Set Circle := e '' Icc a b with hU
  have hUc : IsCompact U := isCompact_Icc.image hec
  have hA : IsClosed (g ⁻¹' U) := hUc.isClosed.preimage hgc
  -- the flow of a field that turns the map at unit speed near the preimage of the arc
  obtain ⟨w, O, hw, hwtan, hO, hAO, hw1⟩ :=
    exists_field_angularSpeed_eq_one_of_pos hg hv htan hA hpos
  obtain ⟨Θ, hΘc, hΘ0, hΘ, hΘadd⟩ := Manifold.exists_continuous_flow_of_tangent hw hwtan
  have hΘc' : Continuous fun p : ℝ × W => Θ p.1 p.2 := hΘc
  -- inside the arc the flow runs at unit speed
  have hrun : ∀ (x : W) (r : ℝ), r ∈ Icc a b → g x = e r → ∀ u ∈ Icc (a - r) (b - r),
      g (Θ (2 * π * u) x) = e (r + u) := by
    intro x r hr hx
    have : PreconnectedSpace ↥(Icc (a - r) (b - r)) :=
      Subtype.preconnectedSpace isPreconnected_Icc
    let G : ↥(Icc (a - r) (b - r)) → Prop := fun u => g (Θ (2 * π * u) x) = e (r + u)
    suffices h : {u | G u} = univ from fun u hu => h.ge (mem_univ (⟨u, hu⟩ : ↥(Icc _ _)))
    refine IsClopen.eq_univ ⟨isClosed_eq (by fun_prop) (by fun_prop), ?_⟩
      ⟨⟨0, by linarith [hr.1], by linarith [hr.2]⟩, by simp [G, hΘ0, hx]⟩
    refine isOpen_iff_mem_nhds.2 fun u₀ hu₀ => ?_
    set y := Θ (2 * π * u₀) x with hy
    have hyO : y ∈ O := hAO (show g y ∈ U from
      ⟨r + u₀, ⟨by linarith [u₀.2.1], by linarith [u₀.2.2]⟩,
        (show g y = e (r + u₀) from hu₀).symm⟩)
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1
      ((hΘc'.comp (continuous_id.prodMk continuous_const)).continuousAt (x := (0 : ℝ))
        |>.preimage_mem_nhds (show O ∈ 𝓝 (Θ 0 y) from by
          rw [hΘ0]; exact hO.mem_nhds hyO))
    have hshift : Continuous fun u : ↥(Icc (a - r) (b - r)) => 2 * π * ((u : ℝ) - u₀) := by
      fun_prop
    filter_upwards [hshift.continuousAt.preimage_mem_nhds
      (show Metric.ball (0 : ℝ) η ∈ 𝓝 (2 * π * ((u₀ : ℝ) - u₀)) from by
        rw [sub_self, mul_zero]; exact Metric.ball_mem_nhds 0 hη)] with u hu
    have h := apply_eq_exp_mul_of_angularSpeed_eq_one_on (hg.of_le (by simp)) (hΘ y)
      Metric.isOpen_ball (convex_ball (0 : ℝ) η).isPreconnected (fun t ht => hw1 _ (hball ht))
      (Metric.mem_ball_self hη) hu
    rw [hΘ0, hy, ← hΘadd, show g (Θ (2 * π * u₀) x) = e (r + u₀) from hu₀] at h
    show g (Θ (2 * π * u) x) = e (r + u)
    rw [show 2 * π * ((u : ℝ) - u₀) + 2 * π * u₀ = 2 * π * u by ring] at h
    rw [h]
    simp only [he, ← Circle.exp_add]
    ring_nf
  -- the turn in the arc
  set s₀ : ℝ := (b + (a + 1)) / 2 - 1 with hs₀
  have hturn : ∀ {t : ℝ}, t ∈ Icc a b → circleTurn s₀ (e t) = t := fun {t} ht =>
    circleTurn_exp ⟨by rw [hs₀]; linarith [ht.1], by rw [hs₀]; linarith [ht.2]⟩
  have hmem : ∀ z ∈ U, circleTurn s₀ z ∈ Icc a b := by
    rintro z ⟨t, ht, rfl⟩
    rwa [hturn ht]
  have hexp : ∀ z : Circle, e (circleTurn s₀ z) = z := exp_circleTurn s₀
  have hcont : Continuous fun z : ↥U => circleTurn s₀ z := continuous_iff_continuousAt.2 fun z => by
    refine (continuousAt_circleTurn fun hz => ?_).comp continuous_subtype_val.continuousAt
    have h : circleTurn s₀ z ∈ Icc a b := hmem _ z.2
    rw [hz, circleTurn_exp ⟨le_rfl, by linarith⟩] at h
    have : s₀ < a := by rw [hs₀]; linarith
    linarith [h.1]
  have : CompactSpace ↥U := isCompact_iff_compactSpace.1 hUc
  have : CompactSpace ↥(g ⁻¹' {e a}) :=
    isCompact_iff_compactSpace.1 (isClosed_singleton.preimage hgc).isCompact
  have hup : ∀ p : ↥U × ↥(g ⁻¹' {e a}),
      g (Θ (2 * π * (circleTurn s₀ p.1 - a)) p.2) = p.1 := fun p => by
    rw [hrun p.2 a ⟨le_rfl, hab⟩ p.2.2 _ ⟨by linarith [(hmem _ p.1.2).1],
      by linarith [(hmem _ p.1.2).2]⟩, add_sub_cancel, hexp]
  have hdown : ∀ y : ↥(g ⁻¹' U), Θ (2 * π * (a - circleTurn s₀ (g y))) y ∈ g ⁻¹' {e a} := fun y => by
    rw [mem_preimage, mem_singleton_iff, hrun y _ (hmem _ y.2) (hexp _).symm _
      ⟨le_rfl, by linarith [(hmem _ y.2).1]⟩, add_sub_cancel]
  let k : ↥U × ↥(g ⁻¹' {e a}) ≃ ↥(g ⁻¹' U) :=
    { toFun := fun p => ⟨Θ (2 * π * (circleTurn s₀ p.1 - a)) p.2,
        show g _ ∈ U from (hup p).symm ▸ p.1.2⟩
      invFun := fun y => (⟨g y, y.2⟩, ⟨_, hdown y⟩)
      left_inv := fun p => Prod.ext (Subtype.ext (hup p)) (Subtype.ext (by
        show Θ (2 * π * (a - circleTurn s₀ (g _))) (Θ _ _) = _
        rw [hup, ← hΘadd, show 2 * π * (a - circleTurn s₀ p.1) +
          2 * π * (circleTurn s₀ p.1 - a) = 0 by ring, hΘ0]))
      right_inv := fun y => Subtype.ext (by
        show Θ (2 * π * (circleTurn s₀ (g y) - a)) (Θ _ _) = _
        rw [← hΘadd, show 2 * π * (circleTurn s₀ (g y) - a) +
          2 * π * (a - circleTurn s₀ (g y)) = 0 by ring, hΘ0]) }
  have hk : Continuous k :=
    (hΘc'.comp (((continuous_const.mul ((hcont.comp continuous_fst).sub continuous_const))).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  exact ⟨(hk.homeoOfEquivCompactToT2).symm, fun _ => rfl⟩

end Circle
