/-
An arc of a middle disc across a square joins two different edges.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.EdgeArcs
import Canon.Knot.StateSurfaceGuts.Proofs.Model.NoMonogonGaps
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalGaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# Arcs across squares

An arc of a middle disc across a square with both ends on one edge slides into that edge, so a
vertical side of the square is homotopic, keeping its ends, into `P`.  The homotopy is a disc
which meets a parabolic annulus in one arc across it, and a pared manifold has none.

## Main results

* `SkeinStructure.Guts.IsPared.not_homotopic_of_forall_mem`: arcs across the annuli are not
  homotopic into `P`.
* `SkeinStructure.Guts.IsBandFamily.square_edges_ne`: the arcs across a square join different
  edges.
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P : Set X}

/-- In a pared manifold an arc of the parabolic part with only its ends in `P`, which are not
joined beside their annulus, is not homotopic into `P`. -/
theorem IsPared.not_homotopic_of_forall_mem (hX : IsPared P) {x y : X} (f : Path x y)
    (hf : Function.Injective f) (hfpar : ∀ t, f t ∈ parabolic P)
    (hfP : ∀ t, f t ∈ P ↔ t = 0 ∨ t = 1) (hn : ¬ JoinedIn (P ∩ parabolic P) x y)
    (g : Path x y) (hg : ∀ t, g t ∈ P) : ¬ f.Homotopic g := by
  intro hom
  obtain ⟨k, A, hA, hd, hcov, hP, -, hno⟩ := hX.exists_annuli
  obtain ⟨i, u, hu, hrange⟩ := exists_isSpanningArc_of_not_joinedIn (f := f.toContinuousMap) hA hd
    hcov hP hf hfpar hfP (by simpa using hn)
  change range (A i ∘ u) = range f at hrange
  have hfA : range f ⊆ range (A i) := hrange ▸ range_comp_subset_range u (A i)
  have hend : ∀ e : I, (e = 0 ∨ e = 1) → A i (u e) = x ∨ A i (u e) = y := fun e he => by
    obtain ⟨t, ht⟩ := hrange.subset ⟨e, rfl⟩
    have hPe : A i (u e) ∈ P := (hP i _).2 <|
      he.imp (fun h => (hu.zero_iff _).2 h) (fun h => (hu.one_iff _).2 h)
    change f t = A i (u e) at ht
    rcases (hfP t).1 (ht ▸ hPe) with rfl | rfl
    exacts [Or.inl (ht.symm.trans f.source), Or.inr (ht.symm.trans f.target)]
  have hne : A i (u 0) ≠ A i (u 1) :=
    (hA i).injective.ne (hu.isEmbedding.injective.ne zero_ne_one)
  have hp0 : ((u 0).1, 0) = u 0 := Prod.ext rfl ((hu.zero_iff _).2 rfl).symm
  have hp1 : ((u 1).1, 1) = u 1 := Prod.ext rfl ((hu.one_iff _).2 rfl).symm
  refine hno i ?_
  rcases hend 0 (Or.inl rfl) with h0 | h0 <;> rcases hend 1 (Or.inr rfl) with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · obtain ⟨d, hu', hl, e₀, e₁⟩ := exists_disc_of_homotopic hom
    exact ⟨d, (u 0).1, (u 1).1, hu'.trans (range_subset_iff.2 hg), hl.trans hfA,
      ⟨_, rfl, e₀.trans (by rw [hp0, h0])⟩, ⟨_, rfl, e₁.trans (by rw [hp1, h1])⟩⟩
  · obtain ⟨d, hu', hl, e₀, e₁⟩ := exists_disc_of_homotopic hom.symm₂
    refine ⟨d, (u 0).1, (u 1).1, hu'.trans ?_, hl.trans ?_,
      ⟨_, rfl, e₀.trans (by rw [hp0, h0])⟩, ⟨_, rfl, e₁.trans (by rw [hp1, h1])⟩⟩
    · rw [Path.symm_range]; exact range_subset_iff.2 hg
    · rw [Path.symm_range]; exact hfA
  · exact absurd (h0.trans h1.symm) hne

variable {m : ℕ} {D : DiscSystem P m} {k l : ℕ} {a : Fin k → C(Circle × I, X)}
  {q : Fin l → C(I × I, X)}

/-- An arc of a middle disc across a square, from its lower to its upper side, does not return to
the edge it starts from. -/
private theorem square_edge_notMem (hX : IsPared P) (H : IsBandFamily P a q) (j : Fin l)
    (hqA : ¬ JoinedIn (P ∩ parabolic P) (q j (0, 0)) (q j (0, 1))) {i : Fin m}
    (hk : D.sides i ≠ 0) (α : C(I, closedBall (0 : ℂ) 1)) (v : C(I, I × I))
    (hv : ∀ s, q j (v s) = D.slab i (α s, 0)) (h0 : (v 0).2 = 0) (h1 : (v 1).2 = 1) :
    α 1 ∉ connectedComponentIn (D.edges i) (α 0) := by
  intro h
  obtain ⟨j', ⟨θ, hθ, -⟩, hcc, -⟩ := D.exists_face_side_eq_edgeFace
    (connectedComponentIn_nonempty_iff.1 ⟨_, h⟩) hk
  have hpc : IsPathConnected (D.edgeArc i j') :=
    ((convex_Icc _ _).isPathConnected ⟨θ, hθ⟩).image DiscSystem.continuous_rimPoint
  have hJ : JoinedIn (D.edgeArc i j') (α 0) (α 1) := hpc.joinedIn _
    (hcc.subset (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, h⟩))) _
    (hcc.subset h)
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  let S : C(closedBall (0 : ℂ) 1, X) := ⟨fun z => D.slab i (z, 0),
    (D.isOpenEmbedding_slab i).continuous.comp (continuous_id.prodMk continuous_const)⟩
  let side : Path ((0, 0) : I × I) (0, 1) := ⟨⟨fun t => (0, t), by fun_prop⟩, rfl, rfl⟩
  let low : Path ((0, 0) : I × I) (v 0) :=
    (((PathConnectedSpace.joined (0 : I) (v 0).1).somePath).prod (Path.refl 0)).cast rfl
      (Prod.ext rfl h0)
  let top : Path (v 1) ((0, 1) : I × I) :=
    (((PathConnectedSpace.joined (v 1).1 (0 : I)).somePath).prod (Path.refl 1)).cast
      (Prod.ext rfl h1) rfl
  let mid : Path (v 0) (v 1) := ⟨v, rfl, rfl⟩
  let arc : Path (α 0) (α 1) := ⟨α, rfl, rfl⟩
  have hom₁ : (side.map (q j).continuous).Homotopic
      ((low.trans (mid.trans top)).map (q j).continuous) :=
    (SimplyConnectedSpace.paths_homotopic _ _).map (q j)
  have hom₂ : (mid.map (q j).continuous).Homotopic
      ((hJ.somePath.map S.continuous).cast (hv 0) (hv 1)) := by
    have := ((SimplyConnectedSpace.paths_homotopic arc hJ.somePath).map S).pathCast (hv 0) (hv 1)
    convert this using 1
    exact Path.ext (funext hv)
  have hom : (side.map (q j).continuous).Homotopic ((low.map (q j).continuous).trans
      (((hJ.somePath.map S.continuous).cast (hv 0) (hv 1)).trans
        (top.map (q j).continuous))) := by
    refine hom₁.trans ?_
    rw [Path.map_trans, Path.map_trans]
    exact (Path.Homotopic.refl _).hcomp (hom₂.hcomp (Path.Homotopic.refl _))
  refine hX.not_homotopic_of_forall_mem (side.map (q j).continuous) (fun t t' e => ?_)
    (fun t => H.vertical_mem_parabolic j (Or.inl rfl)) (fun t => (H.square j).2.2 (0, t)) hqA _
    (fun t => ?_) hom
  · exact congrArg Prod.snd ((H.square j).1.injective e)
  · refine range_subset_iff.1 ?_ t
    simp only [Path.trans_range, union_subset_iff, range_subset_iff]
    refine ⟨fun t => ((H.square j).2.2 _).2 (Or.inl rfl), fun t => ?_,
      fun t => ((H.square j).2.2 _).2 (Or.inr rfl)⟩
    exact (D.slab_mem_iff i _).2 (DiscSystem.edgeArc_subset_edges i j' (hJ.somePath_mem t))

/-- An arc of a middle disc across a square whose vertical sides run across the annuli joins two
different edges. -/
theorem IsBandFamily.square_edges_ne (hX : IsPared P) (H : IsBandFamily P a q) (j : Fin l)
    (hqA : ¬ JoinedIn (P ∩ parabolic P) (q j (0, 0)) (q j (0, 1))) {i : Fin m}
    (hk : D.sides i ≠ 0) (α : C(I, closedBall (0 : ℂ) 1)) (v : C(I, I × I))
    (hv : ∀ s, q j (v s) = D.slab i (α s, 0))
    (hends : (v 0).2 = 0 ∧ (v 1).2 = 1 ∨ (v 0).2 = 1 ∧ (v 1).2 = 0) :
    α 1 ∉ connectedComponentIn (D.edges i) (α 0) := by
  rcases hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact square_edge_notMem hX H j hqA hk α v hv h0 h1
  · intro h
    refine square_edge_notMem hX H j hqA hk
      (α.comp (unitInterval.symmHomeomorph : C(I, I)))
      (v.comp (unitInterval.symmHomeomorph : C(I, I))) (fun s => hv _)
      (by simpa using h1) (by simpa using h0) ?_
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_coe,
      unitInterval.symmHomeomorph_apply, unitInterval.symm_zero, unitInterval.symm_one]
    rw [← connectedComponentIn_eq h]
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, h⟩)

end SkeinStructure.Guts

end
