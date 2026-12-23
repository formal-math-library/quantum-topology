/-
The shadow of a network which is placed on a triangulation.
-/
import Canon.Lemmas.DefectTQFT.FRS.Triangulation.Faces
import Canon.Lemmas.DefectTQFT.FRS.Triangulation.Ribbons

/-!
# Placed networks have cell decompositions

The shadow of a network which is placed on a triangulation is a decomposition of the world sheet
with the edges on the boundary pushed inwards: it becomes the triangulation when the coupons are
shrunk.

## Main results

* `DefectTQFT.FRS.DualTriangulation.Placement.isShiftedBoundary`
* `DefectTQFT.FRS.DualTriangulation.Placement.hasDiscFaces`
* `DefectTQFT.FRS.DualTriangulation.Placement.hasCellDecomposition`
-/

open CategoryTheory MonoidalCategory Set
open RibbonGraphB (level unitSquare)
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {T : DualTriangulation X}

namespace DualTriangulation

/-- The interior of an inner edge lies inside the surface. -/
theorem notMem_boundary_of_inner (e : T.Inner) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    T.edge (.inl e) s ∉ (𝓡∂ 2).boundary X.carrier := by
  rw [T.boundary_eq]
  intro h
  obtain ⟨e', s', hs', h1⟩ := mem_iUnion.1 h
  exact Sum.inl_ne_inr (T.edge_injective _ _ s hs s' hs' h1.symm).1

/-- A vertex at which three inner edges end lies inside the surface. -/
theorem notMem_boundary_of_vertex {h₁ h₂ h₃ : T.Inner × Bool} (hne : [h₁, h₂, h₃].Nodup)
    {x : X.carrier} (hx : ∀ h ∈ [h₁, h₂, h₃], T.innerEnd h = x) :
    x ∉ (𝓡∂ 2).boundary X.carrier := by
  have := T.finite_inner
  have := T.finite_outer
  rw [T.boundary_eq]
  intro h
  obtain ⟨e, s, hs, h1⟩ := mem_iUnion.1 h
  obtain ⟨i, rfl⟩ : ∃ i, s = level i := by
    rcases hs.1.eq_or_lt with h0 | h0
    · exact ⟨false, h0.symm⟩
    · rcases hs.2.eq_or_lt with h2 | h2
      · exact ⟨true, h2⟩
      · refine absurd (T.edge_injective _ (.inl h₁.1) s ⟨h0, h2⟩ (level h₁.2) ?_
          (h1.trans (hx h₁ (by simp)).symm)).1 Sum.inr_ne_inl
        cases h₁.2 <;> simp [level]
  let l := (.inr e, i) :: [h₁, h₂, h₃].map fun h => (Sum.inl (β := T.Outer) h.1, h.2)
  have hl : l.Nodup := List.nodup_cons.2 ⟨by simp, hne.map fun h h' h2 =>
    Prod.ext (Sum.inl_injective (Prod.mk.inj h2).1) (Prod.mk.inj h2).2⟩
  have h2 : ∀ h ∈ l, T.edge h.1 (level h.2) = x := 
    List.forall_mem_cons.2 ⟨h1, List.forall_mem_map.2 hx⟩
  have h3 : 4 ≤ Nat.card {h : (T.Inner ⊕ T.Outer) × Bool // T.edge h.1 (level h.2) = x} := by
    simpa [l] using Nat.card_le_card_of_injective
      (fun j => ⟨l.get j, h2 _ (l.get_mem j)⟩ : Fin l.length → {h // T.edge h.1 (level h.2) = x})
      fun j j' h3 => hl.injective_get (Subtype.mk.inj h3)
  by_cases h4 : x ∈ range X.bulkPt ∪ range X.bdryPt
  · have := T.card_of_mark x h4
    omega
  · have := T.card_of_not_mark (.inr e, i) (h1 ▸ h4)
    rw [h1] at this
    omega

end DualTriangulation

variable [RightRigidCategory C] {N : Network X} {D : Double X}

namespace Network

/-- A leg of a coupon ends on it. -/
theorem strand_mem_plaque (N : Network X) {c : Fin N.graph.coupons} {top : Bool}
    {r : Fin N.graph.ribbons} {i : Bool} (h : (r, i) ∈ N.graph.legs c top) :
    (N.strand r (level i)).1 ∈ N.plaque c '' unitSquare := by
  obtain ⟨xs, -, hxs, hl⟩ := N.legs_attached c top
  obtain ⟨j, hj, h1⟩ := List.getElem_of_mem h
  have h2 := hl.get hj (hl.length_eq ▸ hj)
  rw [List.get_eq_getElem, h1] at h2
  have h3 := hxs _ (List.getElem_mem (hl.length_eq ▸ hj))
  exact ⟨_, ⟨Ioo_subset_Icc_self h3, by cases top <;> simp [level]⟩, (congrArg Prod.fst h2.1).symm⟩

/-- The shadow of a network is closed. -/
theorem isClosed_shadow (N : Network X) : IsClosed N.shadow :=
  (isClosed_iUnion_of_finite fun c => ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    (N.plaque_contMDiffOn c).continuousOn).isClosed).union
      (isClosed_iUnion_of_finite fun r => isClosed_iUnion_of_finite fun _ =>
        (isCompact_Icc.image_of_continuousOn (N.strand_contMDiffOn r).continuousOn.fst).isClosed)

end Network

namespace DualTriangulation.Placement

variable (P : T.Placement N D) {c : Fin N.graph.coupons} {x : X.carrier}

include P

theorem continuous_depth : Continuous P.depth :=
  P.isCollar.1.contMDiff.continuous

/-- Points at the depth `1` go to the boundary. -/
theorem mem_boundary (hx : P.depth x = 1) : P.deform 1 x ∈ (𝓡∂ 2).boundary X.carrier :=
  P.isShrinking.boundary ▸ mem_image_of_mem _ hx

/-- The coupons away from the boundary lie beyond the depth `1`. -/
theorem one_lt_depth (hc : x ∈ N.plaque c '' unitSquare)
    (hk : ¬ ((∃ y, N.kind c = .boundaryVertex y) ∨ ∃ b, N.kind c = .boundaryField b)) :
    1 < P.depth x := by
  by_contra hx
  obtain ⟨S, bot, top, hF, -, x', hx', hd, hS⟩ := P.fragment c
  have h1 : IsPreconnected (N.plaque c '' unitSquare) :=
    (isPreconnected_Icc.prod isPreconnected_Icc).image _ (N.plaque_contMDiffOn c).continuousOn
  obtain ⟨y, hy, hy1⟩ := h1.intermediate_value hc hx' P.continuous_depth.continuousOn
    ⟨not_lt.1 hx, hd⟩
  have h2 : P.deform 1 x' ∈ (𝓡∂ 2).boundary X.carrier := by
    rw [← (P.isShrinking.eq_iff y x' hy1.ge hd).2 (.inr ⟨c, hy, hx'⟩)]
    exact P.mem_boundary hy1
  generalize N.kind c = κ at hF hk
  cases hF with
  | vertex h₁ h₂ h₃ hne z hz => exact notMem_boundary_of_vertex hne hz (hS ▸ h2)
  | edge e i =>
    obtain ⟨s, hs, h3⟩ := hS
    exact T.notMem_boundary_of_inner e hs (h3 ▸ h2)
  | boundaryVertex z => exact hk (.inl ⟨z, rfl⟩)
  | boundaryField b => exact hk (.inr ⟨b, rfl⟩)
  | pair b =>
    obtain ⟨s, hs, h3⟩ := hS
    exact T.notMem_boundary_of_inner _ hs (h3 ▸ h2)
  | bulkField b =>
    exact disjoint_left.1 ModelWithCorners.disjoint_interior_boundary (X.bulkPt_interior b)
      (hS ▸ h2)

/-- The coupons up to the depth `1` are those on the boundary line. -/
theorem isOnBoundaryLine_of_plaque (hc : x ∈ N.plaque c '' unitSquare) (hx : P.depth x ≤ 1) :
    N.IsOnBoundaryLine x :=
  .inr ⟨c, not_not.1 fun hk => not_lt.2 hx (P.one_lt_depth hc hk), hc⟩

/-- The part of the shadow up to the depth `1`. -/
theorem cases_of_mem_shadow (hx : x ∈ N.shadow) (hd : P.depth x ≤ 1) : N.IsOnBoundaryLine x ∨
    ∃ b r, N.IsBoundaryLeg b r ∧ x ∈ (fun s => (N.strand r s).1) '' Icc 0 1 := by
  rcases hx with hx | hx
  · obtain ⟨c, hc⟩ := mem_iUnion.1 hx
    exact .inl (P.isOnBoundaryLine_of_plaque hc hd)
  obtain ⟨r, hr, s, hs, rfl⟩ := mem_iUnion₂.1 hx
  obtain ⟨y, rfl⟩ := P.ribbon.surjective r
  have key (e : T.Inner) (he : y.edge = some (.inl e))
      (hfree : ∀ i, ¬ N.graph.IsFree (P.ribbon y, i)) :
      N.IsOnBoundaryLine (N.strand (P.ribbon y) s).1 := by
    rcases hs.1.eq_or_lt with rfl | h1
    · obtain ⟨c, top, hc⟩ := N.exists_mem_legs (hfree false)
      exact P.isOnBoundaryLine_of_plaque (N.strand_mem_plaque hc) hd
    rcases hs.2.eq_or_lt with rfl | h2
    · obtain ⟨c, top, hc⟩ := N.exists_mem_legs (hfree true)
      exact P.isOnBoundaryLine_of_plaque (N.strand_mem_plaque hc) hd
    · obtain ⟨-, h3, h4⟩ := P.along y _ he s ⟨h1, h2⟩
      exact absurd (h4.1 (hd.antisymm h3)) (by simp)
  cases y with
  | half e i => exact .inl (key e rfl (by simp [P.free]))
  | module e => exact .inl (.inl ⟨_, P.endsAsModule_iff.2 ⟨e, rfl⟩, s, hs, rfl⟩)
  | link b => exact .inl (key _ rfl (by simp [P.free]))
  | column b above => exact absurd (P.isVertical_iff.2 rfl) (hr b above)
  | leg b => exact .inr ⟨b, _, P.isBoundaryLeg_iff.2 rfl, s, hs, rfl⟩

/-- The line of depth `1` is covered. -/
theorem isOnBoundaryLine (hx : P.depth x = 1) : N.IsOnBoundaryLine x := by
  have h1 := P.mem_boundary hx
  rw [T.boundary_eq] at h1
  obtain ⟨e, he⟩ := mem_iUnion.1 h1
  rcases P.cases_of_mem_shadow ((P.carrier x hx.ge).1 (mem_iUnion.2 ⟨.inr e, he⟩)) hx.le with
    h2 | ⟨b, r, hr, s, hs, rfl⟩
  · exact h2
  · obtain ⟨y, rfl⟩ := P.ribbon.surjective r
    obtain rfl := P.isBoundaryLeg_iff.1 hr
    exact absurd hx ((P.leg b).1 s hs).ne

/-- The ribbons of modules lie at the depth `1`. -/
theorem depth_eq_one {r : Fin N.graph.ribbons} (hr : N.EndsAsModule r) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : P.depth (N.strand r s).1 = 1 := by
  obtain ⟨y, rfl⟩ := P.ribbon.surjective r
  obtain ⟨e, rfl⟩ := P.endsAsModule_iff.1 hr
  exact EqOn.of_subset_closure (fun s hs => (P.along _ _ rfl s hs).2.2.2 rfl)
    (P.continuous_depth.comp_continuousOn (N.strand_contMDiffOn _).continuousOn.fst)
    continuousOn_const Ioo_subset_Icc_self (closure_Ioo zero_ne_one).ge hs

/-- **The shifted boundary** of a placed network. -/
theorem isShiftedBoundary : N.IsShiftedBoundary P.depth P.proj := by
  refine ⟨fun x => P.isOnBoundaryLine, fun r hr s => P.depth_eq_one hr, fun c hc => ?_,
    fun b x hx => ?_, fun x hx => P.cases_of_mem_shadow hx.1 hx.2⟩
  · obtain ⟨x₀, hx₀, hcross⟩ := P.crosses c hc
    refine ⟨x₀, hx₀, hcross, fun y hy => ?_⟩
    obtain ⟨S, bot, top, hF, -, hS⟩ := P.fragment c
    rw [hy] at hF
    cases hF
    obtain ⟨-, ⟨q, hq, rfl⟩, hd, hq'⟩ := P.bdryTrack c y.1 y.2.1 hS
    have h1 := (hq' 0 (left_mem_Icc.2 zero_le_one)).2
    rw [P.isShrinking.start _ hd.ge] at h1
    obtain rfl := ((hcross q hq).1).1 hd
    exact ⟨q.2, hq.2, h1⟩
  · exact ((P.leg b).2 x hx).imp_left fun h => ⟨_, P.isBoundaryLeg_iff.2 rfl, h⟩

/-- **The faces** of the shadow of a placed network are open discs. -/
theorem hasDiscFaces : HasDiscFaces P.depth N.shadow := by
  intro x hx hd
  have hY : IsClosed {x | 1 ≤ P.depth x} := isClosed_le continuous_const P.continuous_depth
  have hinj : InjOn (P.deform 1) ({x | 1 ≤ P.depth x} \ N.shadow) := by
    rintro y ⟨hy, hyS⟩ z ⟨hz, -⟩ h1
    rcases (P.isShrinking.eq_iff y z hy hz).1 h1 with h2 | ⟨c, hc, -⟩
    · exact h2
    · exact absurd (.inl (mem_iUnion.2 ⟨c, hc⟩)) hyS
  have ho : {x | 1 ≤ P.depth x} \ N.shadow = {x | 1 < P.depth x} \ N.shadow := by
    ext y
    simp only [mem_sdiff, mem_ofPred_eq]
    refine and_congr_left fun hy => ⟨fun h1 => h1.lt_of_ne fun h2 => hy ?_, fun h1 => h1.le⟩
    have h3 := P.mem_boundary h2.symm
    rw [T.boundary_eq] at h3
    obtain ⟨e, he⟩ := mem_iUnion.1 h3
    exact (P.carrier y h1).1 (mem_iUnion.2 ⟨.inr e, he⟩)
  obtain ⟨e⟩ := nonempty_homeomorph_connectedComponentIn (r := P.deform 1) hY.isCompact
    (P.isShrinking.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun y hy => ⟨right_mem_Icc.2 zero_le_one, hy⟩) P.isShrinking.surjOn P.carrier hinj
    (ho ▸ (isOpen_lt continuous_const P.continuous_depth).sdiff N.isClosed_shadow)
    (hY.isOpen_compl.sdiff N.isClosed_shadow) ⟨hd.le, hx⟩
  obtain ⟨e'⟩ := T.faces (P.deform 1 x) fun h1 => hx ((P.carrier x hd.le).1 h1)
  exact ⟨e.trans e'⟩

/-- **The cell decomposition** of a placed network. -/
theorem hasCellDecomposition : N.HasCellDecomposition :=
  ⟨P.depth, P.proj, P.isCollar, P.isShiftedBoundary, P.hasDiscFaces⟩

end DualTriangulation.Placement

end DefectTQFT.FRS
