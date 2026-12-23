/-
The arcs of a link diagram pair the two kinds of basepoints on each component.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.PeriodicHomology
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Manifold3.LinkDiagram

/-!
# Partners along the arcs

In a handlebody of a diagram of a link every arc runs between two basepoints in one piece of the
surface off the circles of that side.  A piece holds one point of each kind, so these are a point
`w` and a point `z`, and they are on one component of the link.  So a function constant on the
pieces has the same sum over the points `w` of a component as over its points `z`.

## Main results

* `FloerAnalysis.Link.exists_partner_of_arcs`: the other end of the arc at a basepoint.
* `FloerAnalysis.Link.sum_comp_eq_of_arcs`: the two sums.
-/

open Set Function Topology Metric
open scoped Manifold

noncomputable section

namespace FloerAnalysis.Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  {k l : ℕ} {L : Knot.Link I M l} {P P' A : Set M} {w z : Fin k → M} {comp : Fin k → Fin l}
  {D : Fin k → closedBall (0 : ℂ) 1 → M}

/-- A preconnected subset of the link that meets a component lies in it. -/
theorem subset_range_of_isPreconnected {T : Set M} (hT : IsPreconnected T) (hTL : T ⊆ L.carrier)
    {c : Fin l} (hc : (T ∩ range (L c)).Nonempty) : T ⊆ range (L c) := by
  set R : Set M := ⋃ c' ∈ {c' | c' ≠ c}, range (L c')
  have hR : IsClosed R :=
    (Set.toFinite _).isClosed_biUnion fun c' _ => (L.isCompact_range c').isClosed
  have hdis : Disjoint (range (L c)) R :=
    disjoint_iUnion₂_right.2 fun c' hc' => L.pairwise_disjoint_range (Ne.symm hc')
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hT _ R (L.isCompact_range c).isClosed hR
    (fun x hx => ?_) (by rw [disjoint_iff_inter_eq_empty.1 hdis, inter_empty])).resolve_right
    fun h => ?_
  · obtain ⟨c', hc'⟩ := mem_iUnion.1 (hTL hx)
    rcases eq_or_ne c' c with rfl | e
    · exact Or.inl hc'
    · exact Or.inr (mem_iUnion₂.2 ⟨c', e, hc'⟩)
  · obtain ⟨x, hxT, hxc⟩ := hc
    exact disjoint_left.1 hdis hxc (h hxT)

/-- **The other end of the arc** at a point `w i` is a point `z` in its piece and on its
component. -/
theorem exists_partner_of_arcs (hD : ∀ i, IsEmbedding (D i) ∧ range (D i) ⊆ P \ A)
    (hD' : ∀ i x, D i x ∈ P' ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im)
    (hDL : ∀ i x, D i x ∈ L.carrier ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0)
    (hcov : L.carrier ∩ P ⊆ ⋃ i, range (D i)) (hcar : L.carrier ∩ (P ∩ P') = range w ∪ range z)
    (hwA : ∀ i, w i ∈ (P ∩ P') \ A)
    (huniq : ∀ q ∈ (P ∩ P') \ A, ∃! i, w i ∈ connectedComponentIn ((P ∩ P') \ A) q)
    (hcomp : ∀ i, w i ∈ range (L (comp i)) ∧ z i ∈ range (L (comp i))) (i : Fin k) :
    ∃ i', z i' ∈ connectedComponentIn ((P ∩ P') \ A) (w i) ∧ comp i' = comp i := by
  have hwK : w i ∈ L.carrier ∩ (P ∩ P') := hcar.symm ▸ Or.inl (mem_range_self i)
  obtain ⟨m, x, hx⟩ := mem_iUnion.1 (hcov ⟨hwK.1, hwK.2.1⟩)
  obtain ⟨hx1, hx2⟩ := (hD' m x).1 (hx ▸ hwK.2.2)
  obtain ⟨-, hx3⟩ := (hDL m x).1 (hx ▸ hwK.1)
  have him : (x : ℂ).im = 0 := le_antisymm hx3 hx2
  let y : closedBall (0 : ℂ) 1 := ⟨-(x : ℂ), by simp [hx1]⟩
  have hyn : ‖(y : ℂ)‖ = 1 := by simp [y, hx1]
  have hyim : (y : ℂ).im = 0 := by simp [y, him]
  have hyx : y ≠ x := fun e => by
    have h : (x : ℂ) = 0 := neg_eq_self.1 (congrArg Subtype.val e)
    simp [h] at hx1
  -- the surface arc and the arc of the link
  set Ts := D m '' {v | ‖(v : ℂ)‖ = 1 ∧ 0 ≤ 1 * (v : ℂ).im}
  set Tl := D m '' {v | ‖(v : ℂ)‖ = 1 ∧ 0 ≤ -1 * (v : ℂ).im}
  have hTs : IsPreconnected Ts :=
    (Diag.isPreconnected_halfCircle (Or.inl rfl)).image _ (hD m).1.continuous.continuousOn
  have hTl : IsPreconnected Tl :=
    (Diag.isPreconnected_halfCircle (Or.inr rfl)).image _ (hD m).1.continuous.continuousOn
  have hTsub : Ts ⊆ (P ∩ P') \ A := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨⟨((hD m).2 (mem_range_self v)).1, (hD' m v).2 ⟨hv.1, one_mul (v : ℂ).im ▸ hv.2⟩⟩,
      ((hD m).2 (mem_range_self v)).2⟩
  have hTlL : Tl ⊆ L.carrier := by
    rintro _ ⟨v, hv, rfl⟩
    exact (hDL m v).2 ⟨hv.1, by linarith [hv.2]⟩
  have hxs : w i ∈ Ts := ⟨x, ⟨hx1, by simp [him]⟩, hx⟩
  have hys : D m y ∈ Ts := ⟨y, ⟨hyn, by simp [hyim]⟩, rfl⟩
  have hxl : w i ∈ Tl := ⟨x, ⟨hx1, by simp [him]⟩, hx⟩
  have hyl : D m y ∈ Tl := ⟨y, ⟨hyn, by simp [hyim]⟩, rfl⟩
  have hpiece := hTs.subset_connectedComponentIn hxs hTsub hys
  have hlink := subset_range_of_isPreconnected hTl hTlL ⟨_, hxl, (hcomp i).1⟩ hyl
  rcases hcar.subset ⟨hTlL hyl, (hTsub hys).1⟩ with ⟨i', hi'⟩ | ⟨i', hi'⟩
  · obtain rfl : i' = i := (huniq _ (hwA i)).unique (by rw [hi']; exact hpiece)
      (mem_connectedComponentIn (hwA i))
    exact absurd ((hD m).1.injective (hi'.symm.trans hx.symm)) hyx
  · refine ⟨i', hi'.symm ▸ hpiece, by_contra fun hne => ?_⟩
    exact disjoint_left.1 (L.pairwise_disjoint_range hne) (hcomp i').2 (by rw [hi']; exact hlink)

/-- A function constant on the preconnected sets off the circles of one side has equal sums over
the points `w` and the points `z` of every component of the link. -/
theorem sum_comp_eq_of_arcs (hD : ∀ i, IsEmbedding (D i) ∧ range (D i) ⊆ P \ A)
    (hD' : ∀ i x, D i x ∈ P' ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im)
    (hDL : ∀ i x, D i x ∈ L.carrier ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0)
    (hcov : L.carrier ∩ P ⊆ ⋃ i, range (D i)) (hcar : L.carrier ∩ (P ∩ P') = range w ∪ range z)
    (hwA : ∀ i, w i ∈ (P ∩ P') \ A)
    (huniq : ∀ q ∈ (P ∩ P') \ A, ∃! i, w i ∈ connectedComponentIn ((P ∩ P') \ A) q)
    (hcomp : ∀ i, w i ∈ range (L (comp i)) ∧ z i ∈ range (L (comp i))) {a : M → ℝ}
    (ha : ∀ T : Set M, IsPreconnected T → T ⊆ (P ∩ P') \ A → ∀ p ∈ T, ∀ q ∈ T, a p = a q)
    (j : Fin l) :
    ∑ i ∈ Finset.univ.filter (fun i => comp i = j), a (w i) =
      ∑ i ∈ Finset.univ.filter (fun i => comp i = j), a (z i) := by
  choose π hπ hπc using exists_partner_of_arcs hD hD' hDL hcov hcar hwA huniq hcomp
  have hinj : Injective π := fun i i' h => by
    refine (huniq _ (connectedComponentIn_subset _ _ (hπ i))).unique ?_ ?_
    · rw [← connectedComponentIn_eq (hπ i)]
      exact mem_connectedComponentIn (hwA i)
    · rw [h, ← connectedComponentIn_eq (hπ i')]
      exact mem_connectedComponentIn (hwA i')
  refine Finset.sum_equiv (Equiv.ofBijective π (Finite.injective_iff_bijective.1 hinj))
    (fun i => by simp [hπc]) fun i _ => ?_
  exact ha _ isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) _
    (mem_connectedComponentIn (hwA i)) _ (hπ i)

end FloerAnalysis.Link
