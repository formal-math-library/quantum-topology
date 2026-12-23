/-
The abstract cobordism that underlies a family of discs.
-/
import Canon.Lemmas.BarNatan.DiskCob3.Underlying
import Canon.Lemmas.BarNatan.MarkedComponent.Disks
import Canon.Lemmas.BarNatan.Proofs.Discs

/-!
# The abstract cobordism that underlies discs

A family of discs in the cylinder is described by the abstract cobordism that consists of disks.
For a smoothing without circles this includes the birth and the death of a circle.

## Main results

* `BarNatan.DiskCob3.IsDiscs.underlying_eq`: the abstract cobordism that underlies discs.
* `BarNatan.DiskCob3.AddsDisc.birth_eq_discs`, `BarNatan.DiskCob3.AddsDisc.death_eq_discs`: births
  and deaths as discs.
* `BarNatan.DiskCob3.AddsDisc.isReading`: the type of a smoothing with one more circle.
-/

open CategoryTheory Set Metric FurtherNotions AlgebraicTopology

noncomputable section

namespace BarNatan.DiskCob3

variable {k : ℕ} {S S' T : DiskCob3 (circlePoints k)} {O O' : BarNatan.Smoothing k}
  {c : O.Loop → Set ℂ} {c' : O'.Loop → Set ℂ} {C C' : Set (ℂ × ℝ)} {D : Set ℂ}

/-- **A family of discs** is described by the cobordism that consists of disks. -/
theorem IsDiscs.underlying_eq (h : IsDiscs C) (hS : S.IsReading O c) (hS' : S'.IsReading O' c')
    (hC : IsCobordism S S' C) : underlying hS hS' hC = Cobordism.gather ∅ 0 := by
  have hX := isUnderlying_underlying hS hS' hC
  have h1 : ∀ P ∈ pieces C, eulerCharacteristic P = 1 := fun P hP => by
    obtain ⟨e⟩ := h P hP
    have := (convex_closedBall (0 : ℂ) 1).contractibleSpace (nonempty_closedBall.2 zero_le_one)
    rw [eulerCharacteristic_eq_of_homeomorph e,
      Geometry.SimplicialComplex.eulerCharacteristic_eq_one_of_contractibleSpace]
  refine Cobordism.eq_gather_empty (Multiset.eq_zero_of_forall_notMem fun g hg => ?_) fun x => ?_
  · rw [← Multiset.count_pos, hX.count_closed] at hg
    obtain ⟨P, hP, hg⟩ := nonempty_of_ncard_ne_zero hg.ne'
    have := h1 P hP.1
    omega
  · have h2 := hX.euler_eq x
    rw [h1 _ (Reading.component_edge_mem_pieces hS hS' hC.isSurface x)] at h2
    omega

/-- The cobordisms that underlie two cobordisms that cancel. -/
theorem underlying_comp_eq_id (hS : S.IsReading O c) (hT : T.IsReading O' c')
    {hC : IsCobordism S T C} {hC' : IsCobordism T S C'} (e : homMk C hC ≫ homMk C' hC' = 𝟙 S) :
    (underlying hS hT hC).comp (underlying hT hS hC') = Cobordism.id O := by
  rw [← underlying_stack hS hT hS, ← underlying_curtain hS]
  rw [homMk_comp_homMk, id_eq_homMk] at e
  exact underlying_congr hS hS _ _ (homMk_eq_homMk.1 e)

/-- The type of a smoothing without circles has no loops. -/
theorem Smoothing.IsCircleFree.isEmpty_loop {S : Smoothing (circlePoints k)} (hS : S.IsCircleFree)
    (hO : S.IsReading O c) : IsEmpty O.Loop := by
  refine ⟨fun a => ?_⟩
  obtain ⟨𝒜, -, -, hc, hA⟩ := hS
  obtain ⟨⟨z, hz, hza⟩, h1⟩ := hO.loop_mem a
  obtain ⟨A, hA', hzA⟩ := hc ▸ hz
  obtain ⟨p, q, hp, hp1, -⟩ := hA A hA'
  refine disjoint_left.1 h1 ?_ (mem_sphere_zero_iff_norm.2 hp1)
  rw [← hza]
  exact hp.isPreconnected.subset_connectedComponentIn hzA (hc ▸ subset_sUnion_of_mem hA')
    hp.left_mem

section

variable {hB : (circlePoints k).Finite} (h : AddsDisc S T D) (hS : S.IsCircleFree)

include hS

/-- Beside a smoothing without circles the birth of a circle is a family of discs. -/
theorem AddsDisc.birth_eq_discs : h.birth = discs hB S T := by
  rw [← discs_comp_birth hB h, ← id_eq_discs hB hS, Category.id_comp]

/-- Beside a smoothing without circles the death of a circle is a family of discs. -/
theorem AddsDisc.death_eq_discs : h.death = discs hB T S := by
  rw [← h.reverse_birth, h.birth_eq_discs (hB := hB) hS, reverse_discs]

end

/-- **The type of a smoothing with one more circle** has one more loop. -/
theorem AddsDisc.isReading (h : AddsDisc S T D) (hS : S.IsReading O c) :
    T.IsReading (O.addLoops 1) fun l => Sum.elim c (fun _ => frontier D) (O.splitLoop l) := by
  have hc : IsConnected (frontier D) := by
    obtain ⟨g, hg⟩ := h.isDisc
    rw [← hg, ← g.image_frontier, frontier_closedBall _ one_ne_zero]
    exact (isConnected_sphere (by simp) 0 zero_le_one).image g g.continuous.continuousOn
  have hSD : Disjoint S.curve (frontier D) := h.disjoint.mono_right h.frontier_subset
  have hp : pieces T.curve = pieces S.curve ∪ {frontier D} := by
    rw [h.curve_eq, pieces_union S.isCompact.isClosed isClosed_frontier hSD,
      pieces_of_isConnected hc]
  have hD1 : Disjoint (frontier D) (sphere 0 1) := disjoint_left.2 fun z hz hz1 =>
    (mem_ball_zero_iff.1 (h.subset (h.frontier_subset hz))).ne (mem_sphere_zero_iff_norm.1 hz1)
  have hne : ∀ a, c a ≠ frontier D := fun a ha => hc.nonempty.ne_empty <| disjoint_self.1 <|
    hSD.mono_left (ha ▸ subset_of_mem_pieces (hS.loop_mem a).1)
  refine ⟨isCurve T, fun i => connectedComponentIn_mono _ (h.curve_eq ▸ subset_union_left)
    (hS.pair_mem i), ?_, ?_⟩
  · intro l l' e
    rcases O.addLoops_cases l with ⟨l, rfl⟩ | ⟨j, rfl⟩ <;>
      rcases O.addLoops_cases l' with ⟨l', rfl⟩ | ⟨j', rfl⟩
    · exact congrArg _ (hS.injective_loop e)
    · exact absurd e (hne l)
    · exact absurd e.symm (hne l')
    · exact congrArg _ (Subsingleton.elim j j')
  · ext K
    constructor
    · rintro ⟨l, rfl⟩
      rcases O.addLoops_cases l with ⟨l, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨hp ▸ Or.inl (hS.loop_mem l).1, (hS.loop_mem l).2⟩
      · exact ⟨hp ▸ Or.inr rfl, hD1⟩
    · rintro ⟨hK, hK1⟩
      rw [hp] at hK
      rcases hK with hK | rfl
      · obtain ⟨l, rfl⟩ := hS.range_loop.symm.subset ⟨hK, hK1⟩
        exact ⟨O.oldLoop 1 l, rfl⟩
      · exact ⟨O.newLoop 0, rfl⟩

end BarNatan.DiskCob3

end
