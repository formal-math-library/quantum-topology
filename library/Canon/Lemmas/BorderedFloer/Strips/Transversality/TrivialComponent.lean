/-
The components on which the surface projection of a simple curve is constant.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Tautological
import Canon.Lemmas.BorderedFloer.Strips.Transversality.Continuation
import Canon.Lemmas.RiemannSurface.StripChart.Basic

/-!
# Trivial components

If the surface projection of a simple curve is constant near a puncture at `-∞` it is constant on
its component, which then has one puncture at each end and none at east infinity and is carried
one to one onto the closed strip by the projection to the strip.

## Main results

* `BorderedFloer.Strips.IsSimpleCurve.trivial_component`: these components are strips.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer StripCover DiscBranchedCover

noncomputable section

namespace BorderedFloer.Strips.IsSimpleCurve

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {V : Set H.Surface}
  {J : H.StructureFamily} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X] [CompactSpace X]
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
  {u : X → H.Surface} {v : X → ℂ}

/-- **Trivial components.**  A component on which the surface projection is constant near the
puncture at `-∞` is a strip over the strip. -/
theorem trivial_component
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {q₀ : X} (hq₀ : q₀ ∈ Pm)
    (hev : ∀ᶠ p in 𝓝 q₀, u p = u q₀) :
    EqOn u (fun _ => u q₀) (connectedComponent q₀) ∧ connectedComponent q₀ ∩ Pm = {q₀} ∧
      (∃ q₁, connectedComponent q₀ ∩ Pp = {q₁}) ∧ Disjoint (connectedComponent q₀) E ∧
      BijOn v (connectedComponent q₀ \ (Pm ∪ Pp)) closedStrip := by
  set C := connectedComponent q₀
  have hu : EqOn u (fun _ => u q₀) C :=
    h.eqOn_component_of_eventually_eq hJ mem_connectedComponent hev
  have hm : C ∩ Pm = {q₀} := eq_singleton_iff_unique_mem.2
    ⟨⟨mem_connectedComponent, hq₀⟩, fun q hq => h.asymptotic.1.1 hq.2 hq₀ (hu hq.1)⟩
  have hE : Disjoint C E := disjoint_left.2 fun q hqC hqE =>
    disjoint_left.1 h.punctures.2.2.2 (Or.inl hq₀)
      ((h.eq_puncture_iff q₀).1 ((hu hqC).symm.trans ((h.eq_puncture_iff q).2 hqE)))
  have hv := h.isStripMap
  have hC : IsClopen C :=
    ⟨isClosed_connectedComponent, BorderedRiemannSurface.isOpen_connectedComponent q₀⟩
  set f := completion v Pm Pp
  have hf := hv.isDiscMap
  have hnc := hv.isNowhereConstant
  obtain ⟨d, hd⟩ := hf.exists_degree_on hnc hC
  have hcirc : ∀ c : ℂ, ‖c‖ = 1 → (f ⁻¹' {c} ∩ C).ncard = d := fun c hc =>
    (hd c hc.le).2 fun q _ hq =>
      hf.isSimplePoint_of_mem_boundary hnc (hf.mem_boundary_of_norm_eq_one hnc (by rw [hq, hc]))
  have hd1 : d = 1 := by
    rw [← hcirc 1 norm_one, show f ⁻¹' {1} ∩ C = C ∩ Pm from Set.ext fun q => by
      simp [f, hv.completion_eq_one_iff, and_comm], hm, ncard_singleton]
  subst hd1
  have hp : ∃ q₁, C ∩ Pp = {q₁} := ncard_eq_one.1 (by
    rw [← hcirc (-1) (by simp)]
    exact congrArg Set.ncard (Set.ext fun q => by
      simp [f, hv.completion_eq_neg_one_iff, and_comm]))
  have hfin : ∀ w, (f ⁻¹' {w} ∩ C).Finite := fun w => (hf.finite_fibre hnc w).inter_of_left C
  have hfib : ∀ {q}, q ∈ C \ (Pm ∪ Pp) → f q = toDisc (v q) := fun hq =>
    IsStripMap.completion_of_notMem hq.2
  refine ⟨hu, hm, hp, hE, fun q hq => h.strip q hq.2, fun a ha b hb hab => ?_, fun w hw => ?_⟩
  · exact (ncard_le_one (hfin (f a))).1 (hd _ (hf.norm_le a)).1 a ⟨rfl, ha.1⟩ b
      ⟨(hfib hb).trans ((congrArg toDisc hab.symm).trans (hfib ha).symm), hb.1⟩
  -- all values are taken, as all but finitely many are
  have hK : IsClosed (f '' C) := (hC.isClosed.isCompact.image hf.continuous).isClosed
  set B := f '' {q | ¬ IsSimplePoint f q}
  have hBf : B.Finite := (hf.finite_not_isSimplePoint hnc).image f
  obtain ⟨q, hqC, hqw⟩ : toDisc w ∈ f '' C := by
    by_contra hcon
    obtain ⟨c, hc, hc1, hc2⟩ := IsDiscMap.exists_ne_of_eventually (norm_toDisc_le hw)
      ((eventually_mem_set.2 (hK.isOpen_compl.mem_nhds hcon)).and (eventually_mem_set.2
        ((hBf.sdiff (t := {toDisc w})).isClosed.isOpen_compl.mem_nhds
          fun hh => hh.2 rfl)))
    obtain ⟨q, hq⟩ := nonempty_of_ncard_ne_zero (((hd c hc1).2 fun q _ hq =>
      by_contra fun hns => hc.2 ⟨⟨q, hns, hq⟩, hc2⟩).trans_ne one_ne_zero)
    exact hc.1 ⟨q, hq.2, hq.1⟩
  obtain ⟨hne1, hne2⟩ := toDisc_ne hw
  have hqP : q ∉ Pm ∪ Pp := fun hh => hh.elim
    (fun hh => hne1 (hqw ▸ hv.completion_eq_one_iff.2 hh))
    fun hh => hne2 (hqw ▸ hv.completion_eq_neg_one_iff.2 hh)
  exact ⟨q, ⟨hqC, hqP⟩, toDisc_inj (h.strip q hqP) hw
    ((IsStripMap.completion_of_notMem hqP).symm.trans hqw)⟩

end BorderedFloer.Strips.IsSimpleCurve
