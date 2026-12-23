/-
Green's function on the sheet of its pole, and on the others.
-/
import Canon.Lemmas.BareCurves.Sheets.GreenBound

/-!
# Green's function on the sheets

## Main results

* `BareCurves.Sheets.IsGreen.eq_one`: Green's function is `1` on the sheets without the pole.
* `BareCurves.Sheets.IsGreen.one_lt`: it is larger than `1` on the sheet of the pole.
-/

open BorderedRiemannSurface EuclideanHalfSpace Filter Metric Set TopologicalSpace Topology
open scoped Manifold ContDiff

noncomputable section

namespace BareCurves.Sheets

/-- The points of an open set close to a component of it lie in the component. -/
theorem mem_connectedComponentIn_of_mem_closure {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] {N : Set X} (hN : IsOpen N) {p y : X} (hy : y ∈ N)
    (h : y ∈ closure (connectedComponentIn N p)) : y ∈ connectedComponentIn N p := by
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 h _ hN.connectedComponentIn (mem_connectedComponentIn hy)
  rw [connectedComponentIn_eq hz', ← connectedComponentIn_eq hz]
  exact mem_connectedComponentIn hy

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {A V : S → ℝ} {p q : S}

/-- The inverse of Green's function is continuous, also at the pole. -/
theorem IsGreen.continuous_inv (hV : IsGreen A q V) (hq : q ∈ (𝓡∂ 2).interior S) :
    Continuous fun p => (V p)⁻¹ := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  rcases eq_or_ne p q with rfl | hp
  · obtain ⟨γ, hγ, hγp⟩ := exists_isDisc hq
    obtain ⟨c, hc⟩ := hV.pole γ hγ hγp
    have h1 : Tendsto (fun z => V (γ z)) (𝓝[≠] 0) atTop := by
      refine tendsto_atTop_mono' _ (hc.mono fun z hz => ?_)
        (tendsto_atTop_add_const_right _ (-c) (tendsto_neg_atBot_atTop.comp
          (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero)))
      simp only [Function.comp_apply]
      linarith [(abs_le.1 hz).1]
    rw [ContinuousAt, ← hγp, ← hγ.eventually.self_of_nhds.2, tendsto_map'_iff]
    refine continuousAt_iff_punctured_nhds.2 ?_
    simp only [Function.comp_apply, hγp, hV.self, inv_zero]
    exact tendsto_inv_atTop_zero.comp h1
  · exact (hV.off p hp).continuousAt.inv₀ (by linarith [(hV.off p hp).one_le])

variable [CompactSpace S]

/-- Off the sheet of the pole Green's function is bounded by its values off the sheets. -/
theorem IsGreen.le_of_notMem (hV : IsGreen A q V) (hA : IsWindow A) {a M : ℝ} (hM : 1 ≤ M)
    (hle : ∀ y ≠ q, a ≤ A y → V y ≤ M) (hq : A q < a)
    (h : p ∉ connectedComponentIn {x | A x < a} q) : V p ≤ M := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  have hN : IsOpen {x | A x < a} := isOpen_lt hA.continuous continuous_const
  set N := {x | A x < a}
  have hqN : q ∈ N := hq
  by_cases hp : p ∈ N
  · have hcl : q ∉ closure (connectedComponentIn N p) := fun h1 => h (connectedComponentIn_eq
      (mem_connectedComponentIn_of_mem_closure hN hqN h1) ▸ mem_connectedComponentIn hp)
    refine hV.le_of_frontier hA hN.connectedComponentIn hcl hM (fun y hy => ?_)
      (subset_closure (mem_connectedComponentIn hp))
    refine hle y (fun h => hcl (h ▸ hy.1)) (not_lt.1 fun h => ?_)
    exact hy.2 (hN.connectedComponentIn.interior_eq.symm ▸
      mem_connectedComponentIn_of_mem_closure hN h hy.1)
  · exact hle p (fun h => hp (h ▸ hqN)) (not_lt.1 hp)

/-- **Green's function is `1` on the other sheets.** -/
theorem IsGreen.eq_one (hV : IsGreen A q V) (hA : IsWindow A) (hq : A q < 1)
    (h : p ∉ connectedComponentIn {x | A x < 1} q) : V p = 1 := by
  refine le_antisymm (hV.le_of_notMem hA le_rfl (fun y hy hy' => (hV.off y hy).le_one hy') hq h) ?_
  refine (hV.off p ?_).one_le
  rintro rfl
  exact h (mem_connectedComponentIn hq)

omit [CompactSpace S] in
/-- **Green's function is larger than `1` on the sheet of the pole.** -/
theorem IsGreen.one_lt (hV : IsGreen A q V) (hA : IsWindow A) (hpq : p ≠ q)
    (h : p ∈ connectedComponentIn {x | A x < 0} q) : 1 < V p := by
  have hq : q ∈ {x | A x < 0} := connectedComponentIn_nonempty_iff.1 ⟨_, h⟩
  refine (hV.off p hpq).one_le.lt_of_ne' fun h1 => ?_
  have h0 {x : S} (hx : A x < 0) : x ∈ (𝓡∂ 2).interior S := hA.mem_interior (hx.trans (by norm_num))
  have h2 {x : S} (hx : x ∈ connectedComponentIn {x | A x < 0} q) (hx1 : V x = 1) :
      x ∈ interior {x | V x = 1} := by
    have hxA : A x < 0 := connectedComponentIn_subset {x | A x < 0} q hx
    have hxq : x ≠ q := by
      rintro rfl
      exact zero_ne_one (hV.self.symm.trans hx1)
    have h3 := (hV.off x hxq).isSubAt_neg (by rw [hx1]; linarith)
    have h4 := h3.2.eventually_eq (h0 hxA) h3.1 ((eventually_ne_nhds hxq).mono fun y hy => by
      linarith [(hV.off y hy).one_le])
    exact mem_interior_iff_mem_nhds.2 (h4.mono fun y hy => by linarith : ∀ᶠ y in 𝓝 x, V y = 1)
  have h5 : interior {x | V x = 1} ⊆ {x | V x = 1} := interior_subset
  have h3 := isPreconnected_connectedComponentIn.subset_left_of_subset_union _root_.isOpen_interior
    (isOpen_ne.preimage (hV.continuous_inv (h0 hq)) : IsOpen {x | (V x)⁻¹ ≠ 1})
    (disjoint_left.2 fun x hx hx' => hx' (inv_eq_one.2 (h5 hx)))
    (fun x hx => (em (V x = 1)).imp (h2 hx) fun h4 h5 => h4 (inv_eq_one.1 h5)) ⟨p, h, h2 h h1⟩
  exact zero_ne_one (hV.self.symm.trans (h5 (h3 (mem_connectedComponentIn hq))))

end BareCurves.Sheets
