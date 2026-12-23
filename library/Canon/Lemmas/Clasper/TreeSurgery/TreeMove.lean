/-
Surgery on a strict tree clasper of degree `k` changes the class of a link within the `k`-th term
of the Vassiliev–Goussarov filtration.
-/
import Canon.Clasper.CMove
import Canon.Lemmas.Clasper.SurgeryEquivalent
import Canon.Lemmas.Clasper.TreeSurgery.AtlasPlaces
import Canon.Lemmas.Clasper.TreeSurgery.Growing

/-!
# Moves of tree claspers and the filtration

A link meets the neighbourhood of a strict tree clasper only along vertical lines near the centres
of the disk-leaves, so surgery along the tree of its places lowers it, and every result of surgery
through the same solid tori is an equivalent link.

## Main results

* `Clasper.Link.IsSurgery.sub_mem`: surgery on a strict tree clasper with `n` nodes changes a
  link within `J_{n+1}`.
* `Clasper.Link.IsCMove.sub_mem`: a `C_k`-move changes it within `J_k`.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

namespace TreeSurgery.PlaceSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {ι V : Type*} (S : PlaceSystem o ι V)

/-- A set that meets the chart of a free place only along vertical lines near the centre, and the
charts of the other places not at all, avoids what curves are to avoid. -/
theorem notMem_forb {γ : Set M}
    (h : ∀ x, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧ (S.IsFree univ x ∨ F = ∅) ∧
      ∀ p ∈ diskLeafDomain, S.chart x p ∈ γ ↔ p.2 ∈ F)
    {p : M} (hp : p ∈ γ) : p ∉ S.forb univ := by
  intro hm
  obtain ⟨x, -, q, hq, rfl⟩ := mem_iUnion₂.1 hm
  obtain ⟨F, hF, hfree, hiff⟩ := h x
  have hqF := (hiff q (endCylinder_subset_diskLeafDomain (S.forbAt_subset univ x hq))).1 hp
  rcases hfree with hx | rfl
  · rw [forbAt, if_pos hx] at hq
    have hn := hF _ hqF
    rcases hq with hq | hq
    · linarith [(le_abs_self _).trans (Complex.abs_re_le_norm q.2),
        re_of_mem_flip_endCylinder hq.2]
    · have h2 : ‖q.2 - 1‖ ≤ ‖q.2‖ + 1 := by simpa using norm_sub_le q.2 1
      linarith [(tubeRegion_bounds hq).2.1]
  · exact absurd hqF (Finset.notMem_empty _)

end TreeSurgery.PlaceSystem

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {a c k : ℕ} {Pt : Fin a × Bool → M}
  {o : Manifold.Orientation I M} {γ γ' : Link I M Pt c}

open TreeSurgery in
/-- **Surgery on a strict tree clasper with `n` nodes changes a link within `J_{n+1}`.** -/
theorem IsSurgery.sub_mem {T : GraphClasper o γ.carrier} (h : γ.IsSurgery T γ') (hT : T.IsTree)
    (hS : T.IsStrict) :
    FreeAbelianGroup.of (Quot.mk _ γ) - FreeAbelianGroup.of (Quot.mk _ γ') ∈
      vassilievFiltration o γ (T.numNodes + 1) := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨f, ⟨N, κ, ν, hκ, ⟨K, hK, hKN, hfK⟩, hreg⟩, ha, hc⟩ := h
  obtain ⟨ι, V, -, S, ends, hC, htube, hN, hF⟩ := T.exists_placeSystem hT hS hκ
  obtain ⟨ν', g, D, hex, hD, hlow⟩ := PlaceSystem.exists_lowers γ hC
  have hforb : ∀ y, γ.curves y ∉ S.forb univ := fun y => S.notMem_forb hF (by
    rcases y with ⟨i, t⟩ | ⟨j, s⟩
    · exact γ.arc_mem_carrier i t
    · exact γ.circle_mem_carrier j s)
  have hgN : IsTubeExchange o κ (fun z => ν' ((ends.symm.trans (Equiv.Set.univ ι).symm) z)) g :=
    (IsTubeExchange.reindex (ends.symm.trans (Equiv.Set.univ ι).symm) hex.exchange).congr_tube
      fun x t w hw => by
        conv_lhs => rw [← ends.apply_symm_apply x]
        exact htube _ t w hw.le
  have hDN : D ⊆ N := hN ▸ hD
  have hint : ∀ p ∈ I.boundary M, p ∉ D := fun p hp hpD => by
    obtain ⟨x, q, hq, rfl⟩ := mem_iUnion.1 (hD hpD)
    exact (ModelWithCorners.disjoint_interior_boundary (I := I) (M := M)).le_bot
      ⟨S.chart_mem_interior x q hq, hp⟩
  obtain ⟨γ₂, hγ₂⟩ := exists_link_comp γ hex.isClosed_cores.isOpen_compl hex.exchange.1
    hex.exchange.2.1
    (fun p hp => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hex.exchange.2.2.1 p hp))
    (fun p _ hpb => Filter.eventually_of_mem
      (hex.isCompact.isClosed.isOpen_compl.mem_nhds (hint p hpb))
      fun q hq => hex.apply_of_notMem q hq)
    fun y hy => hforb y (S.tubeCores_subset_forb univ hy)
  have heq : γ'.Equivalent γ₂ :=
    equivalent_of_isTubeRegluing hκ hreg.2 hgN hK hKN hfK hex.isCompact hDN hex.apply_of_notMem
      ha hc (fun i t => congrFun hγ₂ (Sum.inl (i, t))) fun j s => congrFun hγ₂ (Sum.inr (j, s))
  have hmem := hlow.mem 0 _ _ _ (isUnfolding_const o γ)
    (CurveHomotopic.refl γ.continuous_curves fun _ _ => γ.curves_eq_of_sameParam)
    (fun _ y => hforb y)
    ⟨∅, isClosed_empty, disjoint_bot_left, fun _ _ hne => absurd rfl hne⟩
  rw [zero_add] at hmem
  have e : cornerSum (jump I Pt g) (fun _ : Fin 0 → ℝ => γ.curves) =
      FreeAbelianGroup.of (Quot.mk _ γ') - FreeAbelianGroup.of (Quot.mk _ γ) := by
    have e1 : cornerSum (jump I Pt g) (fun _ : Fin 0 → ℝ => γ.curves) = jump I Pt g γ.curves := by
      simp [cornerSum, cornerSign]
    rw [e1, jump, ← hγ₂, classOfCurves_curves, classOfCurves_curves, Quot.sound heq]
  rw [e] at hmem
  rw [← neg_sub]
  exact neg_mem hmem

/-- **A `C_k`-move changes a link within `J_k`.** -/
theorem IsCMove.sub_mem (h : γ.IsCMove o k γ') :
    FreeAbelianGroup.of (Quot.mk _ γ) - FreeAbelianGroup.of (Quot.mk _ γ') ∈
      vassilievFiltration o γ k := by
  obtain ⟨T, γ₁, hT, hS, hd, hs, he⟩ := h
  rw [← Quot.sound he, ← hd]
  exact hs.sub_mem hT hS

end Link

end Clasper
