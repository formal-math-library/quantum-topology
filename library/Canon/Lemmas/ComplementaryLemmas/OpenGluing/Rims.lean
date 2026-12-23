/-
Components, nodes and special points of matching stages in the gluing of nodal surfaces.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Presented

/-!
# Components of matching stages

Matching stages have the same components and the same discs with just the two branches of one node.
The special points of the surface that a stage presents are those of the stage, except for the nodes
on such discs.

## Main results

* `Matching.mem_component_iff`, `Matching.mem_loops_iff`: components of matching stages.
* `Presentation.mem_range_specialPoints_iff`: the special points of the presented surface.
-/

open Filter Function Set Topology
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas.GluingStage

open BorderedNodalSurface (specialPoints)

variable {Λ : Type*} {α β γ : OpenClosedBoundary Λ} {S S' : BorderedNodalSurface α β}
  {T T' : BorderedNodalSurface β γ} {A : GluingStage S T} {B : GluingStage S' T'}
  {U V : BorderedNodalSurface α γ}

/-- The boundary circles of the disjoint union in the charts at the holes. -/
theorem rim_eq_symm (i : Fin S.holes ⊕ Fin T.holes) (ζ : Circle) :
    rim S T i ζ = (holeChart S T i).symm (ζ : ℂ)⁻¹ := (holeChart_symm_inv i ζ).symm

theorem rim_mem_component (i : Fin S.holes ⊕ Fin T.holes) (ζ : Circle) :
    rim S T i ζ ∈ connectedComponent (centre S T i) := by
  have := symm_mem_connectedComponent (closedBall_subset_target (S := S) (T := T) i)
    (inv_mem_closedBall ζ) (Metric.mem_closedBall_self zero_le_one)
  rwa [← rim_eq_symm, ← holeChart_centre i, (holeChart S T i).left_inv (centre_mem_source i)]
    at this

/-- Different boundary circles are disjoint. -/
theorem eq_of_rim_eq {i j : Fin S.holes ⊕ Fin T.holes} {ζ η : Circle}
    (h : rim S T i ζ = rim S T j η) : i = j := by
  by_contra hij
  rw [rim_eq_symm, rim_eq_symm] at h
  exact disjoint_left.1 (disjoint_holeChart hij) ⟨_, inv_mem_closedBall ζ, rfl⟩
    ⟨_, inv_mem_closedBall η, h.symm⟩

/-- The boundary circles of a component belong to its part. -/
theorem rim_mem_part {i k : Fin S.holes ⊕ Fin T.holes}
    (h : centre S T k ∈ connectedComponent (centre S T i)) (ζ : Circle) :
    rim S T k ζ ∈ part S T i := by
  rw [mem_part_iff]
  refine ⟨connectedComponent_eq h ▸ rim_mem_component k ζ, ?_⟩
  rintro j ⟨z, hz, hj⟩
  have hz' := Metric.ball_subset_closedBall hz
  rw [rim_eq_symm] at hj
  by_cases hjk : j = k
  · subst hjk
    have := (holeChart S T j).symm.injOn (closedBall_subset_target j hz')
      (closedBall_subset_target j (inv_mem_closedBall ζ)) hj
    rw [this, mem_ball_zero_iff, norm_inv, Circle.norm_coe, inv_one] at hz
    exact lt_irrefl _ hz
  · exact disjoint_left.1 (disjoint_holeChart hjk) ⟨z, hz', hj⟩ ⟨_, inv_mem_closedBall ζ, rfl⟩

/-- The boundary points of a part lie on boundary circles. -/
theorem exists_rim_of_notMem_interior {i : Fin S.holes ⊕ Fin T.holes} {x : S.carrier ⊕ T.carrier}
    (hx : x ∈ part S T i) (hx' : x ∉ interior (part S T i)) :
    ∃ l ζ, centre S T l ∈ connectedComponent (centre S T i) ∧ rim S T l ζ = x := by
  have := ChartedSpace.locallyConnectedSpace ℂ (S.carrier ⊕ T.carrier)
  obtain ⟨l, z, hz, rfl⟩ : ∃ l, x ∈ (holeChart S T l).symm '' Metric.closedBall 0 1 := by
    by_contra! h
    refine hx' (mem_interior.2 ⟨connectedComponent (centre S T i) ∩
      ⋂ l, ((holeChart S T l).symm '' Metric.closedBall 0 1)ᶜ, fun y hy => ?_,
      isOpen_connectedComponent.inter (isOpen_iInter_of_finite fun l => ?_), hx.1, mem_iInter.2 h⟩)
    · exact mem_part_iff.2 ⟨hy.1, fun j hj =>
        mem_iInter.1 hy.2 j (image_mono Metric.ball_subset_closedBall hj)⟩
    · exact ((isCompact_closedBall _ _).image_of_continuousOn
        ((holeChart S T l).continuousOn_symm.mono
          (closedBall_subset_target l))).isClosed.isOpen_compl
  have hn : ‖z‖ = 1 := (mem_closedBall_zero_iff.1 hz).eq_of_not_lt fun h =>
    (mem_part_iff.1 hx).2 l ⟨z, mem_ball_zero_iff.2 h, rfl⟩
  obtain ⟨ζ, rfl⟩ : ∃ ζ : Circle, (ζ : ℂ)⁻¹ = z :=
    ⟨⟨z⁻¹, mem_sphere_zero_iff_norm.2 (by rw [norm_inv, hn, inv_one])⟩, inv_inv z⟩
  refine ⟨l, ζ, ?_, rim_eq_symm l ζ⟩
  have h1 := rim_mem_component (S := S) (T := T) l ζ
  rw [rim_eq_symm] at h1
  exact (connectedComponent_eq hx.1).trans (connectedComponent_eq h1).symm ▸ mem_connectedComponent

/-- The points of boundary circles are boundary points. -/
theorem rim_notMem_interior (i k : Fin S.holes ⊕ Fin T.holes) (ζ : Circle) :
    rim S T k ζ ∉ interior (part S T i) := by
  rw [rim_eq_symm]
  exact symm_notMem_interior (closedBall_subset_target k)
    (disjoint_left.2 fun x hx => (mem_part_iff.1 hx).2 k) (inv_mem_closedBall ζ)

/-- **Matching stages have the same components.** -/
theorem Matching.mem_component_iff (M : Matching A B) (hA : ∀ i ∈ A.contracted, IsDisc S T i)
    {i j : Fin S.holes ⊕ Fin T.holes} (hi : i ∉ A.contracted) (hj : j ∉ A.contracted) :
    centre S' T' (M.σ j) ∈ connectedComponent (centre S' T' (M.σ i)) ↔
      centre S T j ∈ connectedComponent (centre S T i) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨Φ, Ψ, hm, hΦ⟩ := M.exists_map j hj
    have hp : rim S' T' (M.σ i) 1 ∈ part S' T' (M.σ j) :=
      rim_mem_part (connectedComponent_eq h ▸ mem_connectedComponent) 1
    have hx := hm.bijOn_symm.mapsTo hp
    obtain ⟨l, ζ, hl, hlx⟩ := exists_rim_of_notMem_interior hx fun hx' => by
      have := hm.mapsTo_interior hx'
      rw [hm.invOn.2 hp] at this
      exact rim_notMem_interior _ _ _ this
    have h1 := (hΦ l hl).2 ζ
    rw [hlx, hm.invOn.2 hp] at h1
    have hl' : l ∉ A.contracted := fun h' =>
      hj ((hA l h').2 j (connectedComponent_eq hl ▸ mem_connectedComponent) ▸ h')
    obtain rfl := M.bijOn.injOn hi hl' (eq_of_rim_eq h1)
    exact connectedComponent_eq hl ▸ mem_connectedComponent
  · obtain ⟨Φ, Ψ, -, hΦ⟩ := M.exists_map i hi
    exact (hΦ j h).1

/-- Matching stages have the same discs with just the two branches of one node. -/
theorem Matching.mem_loops_iff (M : Matching A B) (L : Listing A) {i : Fin S.holes ⊕ Fin T.holes}
    (hi : i ∉ A.contracted) : M.σ i ∈ B.loops ↔ i ∈ A.loops := by
  have hsub : A.special i ⊆ {p | p.1 ∉ A.contracted} := fun p hp h => hi (hp.1 ▸ h)
  constructor
  · rintro ⟨h1, q', r', hqr, hs⟩
    rw [M.node] at hqr
    obtain ⟨z, hz, hz'⟩ := hqr
    induction z with
    | _ q r =>
      refine ⟨(M.isDisc_iff i hi).1 h1, q, r, hz, ?_⟩
      have hq := L.notMem_contracted_of_mem_node hz (Sym2.mem_mk_left q r)
      have hr := L.notMem_contracted_of_mem_node hz (Sym2.mem_mk_right q r)
      have h2 : ({q', r'} : Set _) = M.toFun '' {q, r} := by
        rw [image_pair]
        rcases Sym2.eq_iff.1 hz' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [rfl, pair_comm _ _]
      rw [M.special_eq L hi, h2] at hs
      refine (M.injOn_toFun.image_eq_image_iff hsub ?_).1 hs
      rintro _ (rfl | rfl)
      exacts [hq, hr]
  · rintro ⟨h1, q, r, hqr, hs⟩
    refine ⟨(M.isDisc_iff i hi).2 h1, M.toFun q, M.toFun r, M.node ▸ ⟨_, hqr, rfl⟩, ?_⟩
    rw [M.special_eq L hi, hs, image_pair]

/-- The open marked points do not lie on a disc with just the two branches of one node. -/
theorem Listing.notMem_loops_inl (L : Listing A) (u) : (L.point (.inl u)).1 ∉ A.loops := fun h => by
  obtain ⟨n, hn⟩ := L.exists_loop h
  obtain ⟨b, hb⟩ := (hn _).1 rfl
  exact Sum.inl_ne_inr hb

/-- Either both branches of a node lie on one disc without other special points, or none does. -/
theorem Listing.notMem_loops_inr (L : Listing A) {n : L.Node} {b b' : Bool}
    (h : (L.point (.inr (n, b))).1 ∉ A.loops) : (L.point (.inr (n, b'))).1 ∉ A.loops := fun h' => by
  obtain ⟨m, hm⟩ := L.exists_loop h'
  obtain ⟨d, hd⟩ := (hm _).1 rfl
  obtain ⟨rfl, -⟩ := Prod.ext_iff.1 (Sum.inr_injective hd)
  exact h ((hm (.inr (n, b))).2 ⟨b, rfl⟩ ▸ h')

/-- A closed boundary circle does not lie on a disc with a node. -/
theorem Listing.closedOut_notMem_loops (L : Listing A) (c : Fin γ.numClosed) :
    .inr (T.closedOut c) ∉ A.loops := fun h => by
  obtain ⟨n, hn⟩ := L.exists_loop h
  exact L.ne_closedOut _ c ((hn (.inr (n, false))).2 ⟨false, rfl⟩)

namespace Presentation

variable {e : U.carrier → S.carrier ⊕ T.carrier} {σ : Fin S.holes ⊕ Fin T.holes → Fin U.holes}
  (P : Presentation A U e σ) (L : Listing A)

include P

/-- The special points of the presented surface. -/
theorem mem_range_specialPoints_iff {p : Fin U.holes × Circle} :
    p ∈ range (specialPoints U.openIn U.openOut U.node) ↔
      ∃ u, (L.point u).1 ∉ A.loops ∧ p = (σ (L.point u).1, (L.point u).2) := by
  rw [mem_range_specialPoints]
  have hk : (∃ k, p = (U.node k).1 ∨ p = (U.node k).2) ↔
      ∃ z ∈ A.node, (∀ p ∈ z, p.1 ∉ A.loops) ∧ ∃ x ∈ z, p = (σ x.1, x.2) := by
    have h1 : (∃ k, p = (U.node k).1 ∨ p = (U.node k).2) ↔
        ∃ z ∈ range (fun k => s((U.node k).1, (U.node k).2)), p ∈ z := by
      simp only [exists_range_iff, Sym2.mem_iff]
    rw [h1, P.node_eq]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, hp⟩
      obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.1 hp
      exact ⟨z, hz.1, hz.2, x, hx, rfl⟩
    · rintro ⟨z, hz, hz', x, hx, rfl⟩
      exact ⟨_, ⟨z, ⟨hz, hz'⟩, rfl⟩, Sym2.mem_map.2 ⟨x, hx, rfl⟩⟩
  rw [hk]
  constructor
  · rintro (⟨o, rfl⟩ | ⟨o, rfl⟩ | ⟨z, hz, hz', x, hx, rfl⟩)
    · exact ⟨.inl (.inl o), L.notMem_loops_inl _, congrFun L.openIn_eq o ▸ P.openIn_eq o⟩
    · exact ⟨.inl (.inr o), L.notMem_loops_inl _, congrFun L.openOut_eq o ▸ P.openOut_eq o⟩
    · obtain ⟨-, u, rfl⟩ := (L.mem_special_iff x.1 x).1 (mem_special_of_mem_node hz hx)
      exact ⟨u, hz' _ hx, rfl⟩
  · rintro ⟨(o | o) | ⟨n, b⟩, hu, rfl⟩
    · exact .inl ⟨o, congrFun L.openIn_eq o ▸ P.openIn_eq o⟩
    · exact .inr (.inl ⟨o, congrFun L.openOut_eq o ▸ P.openOut_eq o⟩)
    · refine .inr (.inr ⟨s(L.point (.inr (n, false)), L.point (.inr (n, true))),
        L.node_eq ▸ ⟨n, rfl⟩, fun x hx => ?_, L.point (.inr (n, b)), ?_, rfl⟩)
      · rcases Sym2.mem_iff.1 hx with rfl | rfl <;> exact L.notMem_loops_inr hu
      · cases b
        exacts [Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _]

include L in
/-- The special points of the presented surface on a circle of the stage. -/
theorem mem_special_iff {i : Fin S.holes ⊕ Fin T.holes} (hi : i ∉ A.contracted) (hi' : i ∉ A.loops)
    (ζ : Circle) : (σ i, ζ) ∈ range (specialPoints U.openIn U.openOut U.node) ↔
      (i, ζ) ∈ A.special i := by
  rw [P.mem_range_specialPoints_iff L, L.mem_special_iff]
  constructor
  · rintro ⟨u, -, h⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact ⟨rfl, u, Prod.ext (P.injOn (L.notMem_contracted u) hi h1.symm) h2.symm⟩
  · rintro ⟨-, u, hu⟩
    exact ⟨u, hu ▸ hi', hu ▸ rfl⟩

end Presentation

end ComplementaryLemmas.GluingStage
