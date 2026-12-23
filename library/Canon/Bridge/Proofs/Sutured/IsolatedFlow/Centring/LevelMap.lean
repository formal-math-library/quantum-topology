/-
A map to the circle on the diagram of a completed flow from one on the complement of the knot.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Centring.FootTurn
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.Topology.CircleDegree

/-!
# The map that gives the levels

A map to the circle of the complement of the knot, read at the times when the orbits over the
circles of the diagram cross the level zero of the side flow, gives a map of the surface without
the two basepoints.  It turns once round the second basepoint, and on the circles it takes the
values of the given map on the two kinds of discs, so that the points over one kind of fibre are
counted by a half of the circle.

## Main results

* `Canon.Sutured.FilledFlow.Reading.exists_levelMap`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff Real

namespace Canon.Sutured.FilledFlow.Reading

open FloerAnalysis (curveUnion offCurves coordCircle curvePath)

variable {M : ClosedOrientedManifold 3} {K : Knot.Link (𝓡 3) M.carrier 1} {h s : M.carrier → ℝ}
  {F : SideFlow (Manifold.Orientation.ofOther M.orientation) h s} {G : FilledFlow K F}
  {D : FloerAnalysis.PointedDiagram} {z : Fin D.k → D.Surface} (R : G.Reading D z)
include R

/-- The two basepoints differ and the second lies off the curves. -/
theorem w_ne_z (m : Fin D.k) :
    D.w m ≠ z m ∧ z m ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := by
  refine ⟨fun e => G.middle.upperFoot_ne_lowerFoot G.carries ?_, ?_⟩
  · rw [← R.w_eq m, e, R.z_eq m]
  have hy : R.foot (z m) = G.middle.upperFoot (K.toCircle 0) ∨
      R.foot (z m) = G.middle.lowerFoot (K.toCircle 0) := Or.inr (R.z_eq m)
  simp only [offCurves, curveUnion, comp_apply, mem_compl_iff, mem_union, mem_iUnion, not_or,
    not_exists]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · exact G.middle.notMem_comingFrom_of_eq_foot G.carries hy (G.mem_zeros_one_iff.2 ⟨_, rfl⟩)
      ((R.lower_eq a).le ⟨_, ha, rfl⟩)
  · refine G.middle.notMem_reverse_comingFrom_of_eq_foot G.carries hy ?_
      ((R.upper_eq b).le ⟨_, hb, rfl⟩)
    rw [show G.flow.reverse.zeros 1 = G.flow.zeros 2 from
      G.flow.toLinearZeroFlow.reverse_zeros (show 1 ≤ 3 by omega)]
    exact G.mem_zeros_two_iff.2 ⟨_, rfl⟩

/-- **The map that gives the levels.**  Let a map to the circle of the complement of the knot be,
in a positive tube, a function of the meridian angle that loses one turn along the meridian, and on
the level zero of the open side let it take `-i` on no disc out of a zero of index one, `i` on no
disc into a zero of index two, and a value of negative real part exactly on the connecting orbits
of the kind `P`.  Then the surface without the two basepoints has a map which turns once round the
second, takes `-i` on no lower and `i` on no upper circle, and has negative real part exactly at
the crossings of the kind `P`.  Along the points below a loop off the knot it turns as often as the
given map along the loop. -/
theorem exists_levelMap (hh : Continuous h) {T : Knot.Tube K}
    (hT : T.PreservesOrientation (Manifold.Orientation.ofOther M.orientation)) {r : ℝ} (hr : 0 < r)
    (Φ : C(↥(range (K.toCircle 0))ᶜ, Circle)) {g : ℝ → ℝ} (hg : Continuous g)
    (hg₂ : ∀ a, g (a + 2 * π) = g a - 2 * π)
    (hΦ : ∀ (t : ℝ) (w : ℂ), ‖w‖ < r → ∀ (hm : T 0 (t, w) ∈ (range (K.toCircle 0))ᶜ) (a : ℝ),
      w = (‖w‖ : ℂ) * Complex.exp (a * Complex.I) → Φ ⟨_, hm⟩ = Circle.exp (g a))
    (hlow : ∀ i x (hx : x ∈ (range (K.toCircle 0))ᶜ), F.height x = 0 →
      x ∈ unstableIn h F.field (F.low i) → (Φ ⟨x, hx⟩ : ℂ) ≠ -Complex.I)
    (hhigh : ∀ j x (hx : x ∈ (range (K.toCircle 0))ᶜ), F.height x = 0 →
      x ∈ stableIn h F.field (F.high j) → (Φ ⟨x, hx⟩ : ℂ) ≠ Complex.I)
    (P : Fin F.size → Fin F.size → Prop)
    (hP : ∀ i j x (hx : x ∈ (range (K.toCircle 0))ᶜ), F.height x = 0 →
      x ∈ F.connection i j → ((Φ ⟨x, hx⟩ : ℂ).re < 0 ↔ P i j))
    (m : Fin D.k) :
    ∃ (U : TopologicalSpace.Opens D.Surface) (u : C(U, Circle)),
      (U : Set D.Surface) = {D.w m, z m}ᶜ ∧
      (∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (h : ∀ ζ, coordCircle (z m) ε ζ ∈ U)
        (hc : Continuous fun ζ => (⟨coordCircle (z m) ε ζ, h ζ⟩ : U)),
        Circle.displacement u
          (curvePath (fun ζ => (⟨coordCircle (z m) ε ζ, h ζ⟩ : U)) hc 0 (2 * π)) = 1) ∧
      (∀ k ζ (h : D.lower k ζ ∈ U), (u ⟨D.lower k ζ, h⟩ : ℂ) ≠ -Complex.I) ∧
      (∀ k ζ (h : D.upper k ζ ∈ U), (u ⟨D.upper k ζ, h⟩ : ℂ) ≠ Complex.I) ∧
      (∀ a b α β (h : D.upper b β ∈ U), D.lower a α = D.upper b β →
        ((u ⟨D.upper b β, h⟩ : ℂ).re < 0 ↔ P (R.lowIndex a) (R.highIndex b))) ∧
      ∀ (γ : C(Circle, ↥(range (K.toCircle 0))ᶜ)) (δ : C(Circle, U)),
        (∀ ζ, (γ ζ).1 ∈ range G.middle.collar ∧ (δ ζ : D.Surface) = R.back (γ ζ).1) →
        Circle.degree (u.comp δ) = Circle.degree (Φ.comp γ) := by
  -- the feet of the circles, and a neighbourhood of the lower foot apart from them
  set S : Set G.middle.surface.carrier :=
    R.foot '' (curveUnion (range ∘ D.lower) ∪ curveUnion (range ∘ D.upper)) with hS
  have hSc : IsClosed S := by
    refine (IsCompact.image ?_ R.foot.continuous).isClosed
    exact (isCompact_iUnion fun k => isCompact_range (D.isCurveFamily_lower.continuous k)).union
      (isCompact_iUnion fun k => isCompact_range (D.isCurveFamily_upper.continuous k))
  have hzS : R.foot (z m) ∉ S := fun ⟨p, hp, e⟩ =>
    (R.w_ne_z m).2 (R.foot.injective e ▸ hp)
  obtain ⟨Z, hZn, hZc, hZS⟩ := exists_mem_nhds_isClosed_subset (hSc.isOpen_compl.mem_nhds hzS)
  have hlim : ∀ q ∈ S, ∃ t, 0 < h (G.middle.collar (q, t)) := by
    rintro _ ⟨p, hp | hp, rfl⟩ <;> obtain ⟨k, hk⟩ := mem_iUnion.1 hp
    · have hq : R.foot p ∈ G.middle.comingFrom (F.low (R.lowIndex k)) :=
        (R.lower_eq k).le ⟨p, hk, rfl⟩
      exact (((hh.tendsto _).comp hq).eventually
        (eventually_gt_nhds (F.low_zero (R.lowIndex k)).1)).exists
    · have hq : R.foot p ∈ G.middle.reverse.comingFrom (F.high (R.highIndex k)) :=
        (R.upper_eq k).le ⟨p, hk, rfl⟩
      obtain ⟨t, ht⟩ := (((hh.tendsto _).comp hq).eventually
        (eventually_gt_nhds (F.high_zero (R.highIndex k)).1)).exists
      exact ⟨-t, by rwa [comp_apply, G.middle.reverse_collar] at ht⟩
  obtain ⟨τ, hτ, hτZ⟩ := G.exists_time hh hSc hZc
    (disjoint_right.2 fun q hq hqS => hZS hq hqS) hlim
  -- the map
  let U : TopologicalSpace.Opens D.Surface :=
    ⟨{D.w m, z m}ᶜ, ((finite_singleton _).insert _).isClosed.isOpen_compl⟩
  have hoff : ∀ (p : U) (t : ℝ), G.middle.collar (R.foot p, t) ∈ (range (K.toCircle 0))ᶜ := by
    rintro ⟨p, hp⟩ t hK
    rcases (G.middle.collar_mem_range_iff G.carries _ _).1 hK with e | e
    · exact hp (Or.inl (R.foot.injective (e.trans (R.w_eq m).symm)))
    · exact hp (Or.inr (R.foot.injective (e.trans (R.z_eq m).symm)))
  have hmem : ∀ p : U, G.middle.collar (R.foot p, τ (R.foot p)) ∈ (range (K.toCircle 0))ᶜ :=
    fun p => hoff p _
  have hC : Continuous fun p : D.Surface => G.middle.collar (R.foot p, τ (R.foot p)) :=
    G.middle.isLocalDiffeomorph.contMDiff.continuous.comp
      (R.foot.continuous.prodMk (τ.continuous.comp R.foot.continuous))
  let u : C(U, Circle) :=
    ⟨fun p => Φ ⟨_, hmem p⟩, Φ.continuous.comp ((hC.comp continuous_subtype_val).subtype_mk _)⟩
  have hside : ∀ p ∈ (curveUnion (range ∘ D.lower) ∪ curveUnion (range ∘ D.upper)),
      0 < h (G.middle.collar (R.foot p, τ (R.foot p))) ∧
        F.height (G.middle.collar (R.foot p, τ (R.foot p))) = 0 :=
    fun p hp => hτ _ ⟨p, hp, rfl⟩
  have hcomes : ∀ k ζ, G.middle.collar (R.foot (D.lower k ζ), τ (R.foot (D.lower k ζ))) ∈
      unstableIn h F.field (F.low (R.lowIndex k)) := fun k ζ =>
    (G.mem_unstableIn_iff hh (F.low_zero _).1).2
      ⟨(hside _ (Or.inl (mem_iUnion.2 ⟨k, mem_range_self ζ⟩))).1,
        (R.back_mem_lower_iff (mem_range_self _) k).1 (by rw [R.back_collar]; exact ⟨ζ, rfl⟩)⟩
  have hgoes : ∀ k ζ, G.middle.collar (R.foot (D.upper k ζ), τ (R.foot (D.upper k ζ))) ∈
      stableIn h F.field (F.high (R.highIndex k)) := fun k ζ =>
    (G.mem_stableIn_iff hh (F.high_zero _).1).2
      ⟨(hside _ (Or.inr (mem_iUnion.2 ⟨k, mem_range_self ζ⟩))).1,
        (R.back_mem_upper_iff (mem_range_self _) k).1 (by rw [R.back_collar]; exact ⟨ζ, rfl⟩)⟩
  refine ⟨U, u, rfl, R.eventually_displacement_eq_one hT hr Φ hg hg₂ hΦ m u ?_,
    fun k ζ hU => hlow _ _ _ (hside _ (Or.inl (mem_iUnion.2 ⟨k, mem_range_self ζ⟩))).2
      (hcomes k ζ),
    fun k ζ hU => hhigh _ _ _ (hside _ (Or.inr (mem_iUnion.2 ⟨k, mem_range_self ζ⟩))).2
      (hgoes k ζ),
    fun a b α β hU e => hP _ _ _ _ (hside _ (Or.inr (mem_iUnion.2 ⟨b, mem_range_self β⟩))).2
      ⟨by simpa only [e] using hcomes a α, hgoes b β⟩, fun γ δ hγ => ?_⟩
  rotate_left
  · -- slide each point along its orbit
    have hcoord : Continuous fun ζ => (G.middle.coords (γ ζ).1).2 := continuous_iff_continuousAt.2
      fun ζ => ((G.middle.contMDiffAt_coords (hγ ζ).1).continuousAt.snd).comp (x := ζ)
        (f := fun ζ => ((γ ζ : M.carrier))) (continuous_subtype_val.comp γ.continuous).continuousAt
    let H : C(unitInterval × Circle, ↥(range (K.toCircle 0))ᶜ) :=
      ⟨fun q => ⟨_, hoff (δ q.2) ((1 - (q.1 : ℝ)) * τ (R.foot (δ q.2)) +
        q.1 * (G.middle.coords (γ q.2).1).2)⟩, by
        have hδ : Continuous fun q : unitInterval × Circle => R.foot (δ q.2 : D.Surface) :=
          R.foot.continuous.comp
            (continuous_subtype_val.comp (δ.continuous.comp continuous_snd))
        exact (G.middle.isLocalDiffeomorph.contMDiff.continuous.comp (hδ.prodMk
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            (τ.continuous.comp hδ)).add ((continuous_subtype_val.comp continuous_fst).mul
              (hcoord.comp continuous_snd))))).subtype_mk _⟩
    refine Circle.degree_eq_of_homotopic ⟨⟨Φ.comp H, fun ζ => ?_, fun ζ => ?_⟩⟩
    · exact congrArg Φ (Subtype.ext (by simp [H]))
    · refine congrArg Φ (Subtype.ext ?_)
      simpa [H, (hγ ζ).2] using R.collar_back (hγ ζ).1
  filter_upwards [R.foot.continuous.continuousAt.preimage_mem_nhds hZn] with p hp hpU
  have e : τ (R.foot p) = 0 := hτZ _ hp
  have hm := hmem ⟨p, hpU⟩
  simp only [e] at hm
  exact ⟨hm, congrArg Φ (Subtype.ext (by simp [e]))⟩

end Canon.Sutured.FilledFlow.Reading

end
