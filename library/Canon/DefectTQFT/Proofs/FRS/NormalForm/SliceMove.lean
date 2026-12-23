/-
Settled networks moved by isotopies of the world sheet.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.ShrinkMotion
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Settled
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Crossing.Basic

/-!
# Settled networks moved by isotopies of the world sheet

An isotopy of the world sheet, supported beyond depth `1 / 2` and away from the discs of the
insertions, which keeps the two sides of the line of the module ribbons, the named points and the
collar lines of the boundary fields, moves a settled network to a settled one with the same
vectors and the same figures next to the boundary and in the discs.

## Main definitions

* `DefectTQFT.FRS.Network.IsSliceMove N depth proj W ψ`: these isotopies.

## Main results

* `DefectTQFT.FRS.Network.IsSliceMove.isSettled`: the moved network is settled.
* `DefectTQFT.FRS.Network.IsSliceMove.exists_height`: cut-off heights exist.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter DGGPR
open RibbonGraphB (level unitSquare)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {depth : X.carrier → ℝ} {proj : X.carrier → X.carrier} {W : X.Bulk → Net.Disc X.carrier}

/-- The isotopy `ψ` moves the network in the slice beyond depth `1 / 2`, away from the discs of
the insertions, keeping the sides of the line of depth `1`, the named points over their
boundary points and the collar lines of the boundary fields. -/
structure IsSliceMove (N : Network X) (depth : X.carrier → ℝ) (proj : X.carrier → X.carrier)
    (W : X.Bulk → Net.Disc X.carrier) (ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier) :
    Prop where
  deep : ∀ x ∈ ψ.support, 1 / 2 < depth x
  apart : ∀ b, Disjoint ψ.support (W b).carrier
  coupon : ∀ c, Disjoint ψ.support (N.plaque c '' unitSquare) ∨
    ∀ q ∈ unitSquare, 1 / 2 < depth (N.plaque c q) ∧ ∀ b, N.plaque c q ∉ (W b).carrier
  depth_lt : ∀ x, depth (ψ.toFun 1 x) < 1 ↔ depth x < 1
  depth_eq : ∀ x, depth (ψ.toFun 1 x) = 1 ↔ depth x = 1
  named : ∀ c y, N.kind c = .boundaryVertex y → ∃ x ∈ N.plaque c '' unitSquare,
    depth x = 1 ∧ proj (ψ.toFun 1 x) = y.1
  leg : ∀ b r, N.IsBoundaryLeg b r → ∀ s ∈ Icc (0 : ℝ) 1,
    proj (ψ.toFun 1 (N.strand r s).1) = X.bdryPt b
  line : ∀ b, ∀ x ∈ collarLine depth proj (X.bdryPt b),
    (∃ r, N.IsBoundaryLeg b r ∧ ψ.invFun 1 x ∈ (fun s => (N.strand r s).1) '' Icc 0 1) ∨
      ∃ c, N.kind c = .boundaryField b ∧ ψ.invFun 1 x ∈ N.plaque c '' unitSquare

/-- A ribbon off the slice is a column. -/
theorem IsSettled.exists_vertical {N : Network X} (hN : N.IsSettled D depth proj W)
    {r : Fin N.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hz : (N.strand r s).2 ≠ 0) :
    ∃ b above, N.IsVertical b above r := by
  by_contra h
  exact hz (hN.slice r (fun b above hv => h ⟨b, above, hv⟩) s hs)

/-- An end at a base of a coupon is vertically framed. -/
theorem framing_of_mem_legs (N : Network X) {c : Fin N.graph.coupons} {top : Bool}
    {b : Fin N.graph.ribbons × Bool} (hb : b ∈ N.graph.legs c top) :
    N.framing b.1 (level b.2) = (0, 1) := by
  obtain ⟨xs, -, -, hF⟩ := N.legs_attached c top
  obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hb
  obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.1 hF
  have h := hget i hi (hlen ▸ hi)
  simp only [List.get_eq_getElem, hie] at h
  exact h.2.2

/-- Beyond depth `1 / 2` and away from the discs of the insertions a settled network with
straight legs is vertically framed. -/
theorem IsSettled.framing_eq {N : Network X} (hN : N.IsSettled D depth proj W)
    (hlegs : N.HasStraightLegs depth proj) {r : Fin N.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hd : 1 / 2 ≤ depth (N.strand r s).1)
    (hW : ∀ b, (N.strand r s).1 ∉ (W b).carrier) :
    (N.strand r s).2 = 0 ∧ N.framing r s = (0, 1) := by
  have hp : N.IsPlanar r := fun b above hv =>
    hW b ((W b).openPart_subset_carrier (hN.column b r above hv s hs))
  refine ⟨hN.slice r hp s hs, ?_⟩
  by_cases hl : ∃ b, N.IsBoundaryLeg b r
  · obtain ⟨b, hb⟩ := hl
    exact hlegs.vertical b r hb s hs hd
  have hl' := not_exists.1 hl
  rcases eq_or_lt_of_le hs.1 with e | h0
  · subst e
    by_cases hf : N.graph.IsFree (r, false)
    · rcases ((hN.free r false).1 hf).2 with ⟨b, above, hv⟩ | ⟨b, hb⟩
      exacts [absurd hv (hp b above), absurd hb (hl' b)]
    · obtain ⟨c, top, hm⟩ : ∃ c top, (r, false) ∈ N.graph.legs c top := by
        by_contra hno
        exact hf ⟨N.annular_eq r, fun c top hm => hno ⟨c, top, hm⟩⟩
      simpa [level] using N.framing_of_mem_legs hm
  rcases eq_or_lt_of_le hs.2 with e | h1
  · subst e
    by_cases hf : N.graph.IsFree (r, true)
    · exact absurd ((hN.free r true).1 hf).1 (by simp)
    · obtain ⟨c, top, hm⟩ : ∃ c top, (r, true) ∈ N.graph.legs c top := by
        by_contra hno
        exact hf ⟨N.annular_eq r, fun c top hm => hno ⟨c, top, hm⟩⟩
      simpa [level] using N.framing_of_mem_legs hm
  exact hN.framing r hp (fun b hb => absurd hb (hl' b)) s ⟨h0, h1⟩

namespace IsSliceMove

variable {N : Network X} {ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier} {a b : ℝ}
  {ha : 0 < a} {hab : a < b}

omit [RightRigidCategory C] in
/-- Cut-off heights below the double exist. -/
theorem exists_height (D : Double X) (ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ x ∈ ψ.support, b ^ 2 < D.height x := by
  rcases ψ.support.eq_empty_or_nonempty with he | hne
  · exact ⟨1, 2, one_pos, one_lt_two, by simp [he]⟩
  obtain ⟨y, hy, hmin⟩ := ψ.isCompact_support.exists_isMinOn hne
    D.isBoundaryDefining.contMDiff.continuous.continuousOn
  have hm : 0 < D.height y := (D.isBoundaryDefining.nonneg y).lt_of_ne' fun e =>
    disjoint_left.1 ModelWithCorners.disjoint_interior_boundary (ψ.support_subset_interior hy)
      ((D.isBoundaryDefining.eq_zero_iff y).1 e)
  obtain ⟨b, hb0, hb⟩ := exists_between (Real.sqrt_pos.2 hm)
  exact ⟨b / 2, b, by linarith, by linarith, fun x hx =>
    ((Real.lt_sqrt hb0.le).1 hb).trans_le (hmin hx)⟩

variable (h : N.IsSliceMove depth proj W ψ) (hN : N.IsSettled D depth proj W)
include h hN

/-- A point of the moved ribbons. -/
theorem moved_strand (r : Fin N.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (N.slabMotion ψ ha hab).moved.strand r s =
      (ψ.toFun 1 (N.strand r s).1, (N.strand r s).2) := by
  rw [N.slabMotion_strand]
  by_cases hz : (N.strand r s).2 = 0
  · rw [hz, heightCutoff_of_abs_le ha.le hab (by simpa using ha.le)]
  · obtain ⟨b, above, hv⟩ := hN.exists_vertical hs hz
    have hx : (N.strand r s).1 ∉ ψ.support := disjoint_right.1 (h.apart b)
      ((W b).openPart_subset_carrier (hN.column b r above hv s hs))
    rw [ψ.fixed _ _ hx, ψ.fixed _ _ hx]

/-- The ribbons away from the support stay, with their framings and velocities. -/
theorem moved_of_notMem (r : Fin N.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hx : (N.strand r s).1 ∉ ψ.support) :
    (N.slabMotion ψ ha hab).moved.strand r s = N.strand r s ∧
      (N.slabMotion ψ ha hab).moved.framing r s = N.framing r s ∧
      curveVelocity ((N.slabMotion ψ ha hab).moved.strand r) s = curveVelocity (N.strand r) s := by
  set F := N.slabMotion ψ ha hab
  have hev : (F.toDiffeomorph : X.carrier × ℝ → X.carrier × ℝ) =ᶠ[𝓝 (N.strand r s)] id := by
    filter_upwards [(ψ.isCompact_support.isClosed.isOpen_compl.preimage continuous_fst).mem_nhds
      (show N.strand r s ∈ Prod.fst ⁻¹' ψ.supportᶜ from hx)] with p hp
    exact slabLift_eq_self ψ _ (contDiff_heightCutoff a b) 1 (Or.inl hp)
  have hid : ∀ v : EuclideanSpace ℝ (Fin 2) × ℝ,
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) F.toDiffeomorph (N.strand r s) v :
        EuclideanSpace ℝ (Fin 2) × ℝ) = v := fun v => by
    rw [hev.mfderiv_eq, mfderiv_id]
    rfl
  refine ⟨?_, hid _, ?_⟩
  · rw [h.moved_strand hN r hs, ψ.fixed _ _ hx]
  · exact (curveVelocity_diffeomorph F.toDiffeomorph (N.strand_contMDiffOn r) hs).trans (hid _)

/-- The vertical framings are kept. -/
theorem moved_framing (hlegs : N.HasStraightLegs depth proj) (r : Fin N.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hv : N.framing r s = (0, 1)) :
    (N.slabMotion ψ ha hab).moved.framing r s = (0, 1) := by
  by_cases hx : (N.strand r s).1 ∈ ψ.support
  · have hz := (hN.framing_eq hlegs hs (h.deep _ hx).le fun b => disjoint_left.1 (h.apart b) hx).1
    show (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (slabLift ψ _ (contDiff_heightCutoff a b) 1) (N.strand r s) (N.framing r s) :
        EuclideanSpace ℝ (Fin 2) × ℝ) = _
    rw [mfderiv_slabLift_one ψ (contDiff_heightCutoff a b)
      (heightCutoff_eventuallyEq ha.le hab (by rw [hz]; simpa using ha)), hv]
    exact Prod.ext (ContinuousLinearMap.map_zero _) rfl
  · rw [(h.moved_of_notMem hN r hs hx).2.1, hv]

/-- The points of the moved network are the moved points. -/
theorem trace_moved : (N.slabMotion ψ ha hab).moved.trace = ψ.toFun 1 '' N.trace := by
  have e : ∀ r, (fun s => ((N.slabMotion ψ ha hab).moved.strand r s).1) '' Icc 0 1 =
      ψ.toFun 1 '' ((fun s => (N.strand r s).1) '' Icc 0 1) := fun r => by
    rw [image_image]
    exact image_congr fun s hs => congrArg Prod.fst (h.moved_strand hN r hs)
  have e' : ∀ c, (N.slabMotion ψ ha hab).moved.plaque c '' unitSquare =
      ψ.toFun 1 '' (N.plaque c '' unitSquare) := fun c => by
    rw [image_image]
    rfl
  simp only [Network.trace, image_union, image_iUnion]
  exact congrArg₂ (· ∪ ·) (iUnion_congr e') (iUnion_congr e)

/-- In the discs of the insertions the points are the same. -/
theorem mem_trace_iff {x : X.carrier} (hx : x ∉ ψ.support) :
    x ∈ (N.slabMotion ψ ha hab).moved.trace ↔ x ∈ N.trace := by
  rw [h.trace_moved hN]
  refine ⟨?_, fun hT => ⟨x, hT, ψ.fixed 1 x hx⟩⟩
  rintro ⟨y, hy, rfl⟩
  have : y ∉ ψ.support := fun hs => hx (ψ.mapsTo_support 1 hs)
  rwa [ψ.fixed 1 y this]

/-- The coned moved network is the moved coned network. -/
theorem coned_moved :
    (N.slabMotion ψ ha hab).moved.coned W = ψ.toFun 1 '' N.coned W := by
  have hfix : ∀ {b : X.Bulk} {x}, x ∈ (W b).carrier → ψ.toFun 1 x = x := fun {b x} hx =>
    ψ.fixed 1 x (disjoint_right.1 (h.apart b) hx)
  have hinv : ∀ x b, ψ.toFun 1 x ∈ (W b).carrier → x ∈ (W b).carrier := fun x b hx => by
    by_cases hs : x ∈ ψ.support
    · exact absurd hx (disjoint_left.1 (h.apart b) (ψ.mapsTo_support 1 hs))
    · rwa [ψ.fixed 1 x hs] at hx
  have hcone : ∀ b, (W b).cone (N.slabMotion ψ ha hab).moved.trace = (W b).cone N.trace := by
    intro b
    refine Set.ext fun x => and_congr_right fun hx => exists_congr fun p => ?_
    refine and_congr_left fun _ => and_congr_left fun hp => h.mem_trace_iff hN ?_
    exact disjoint_right.1 (h.apart b) ((W b).rim_subset_carrier hp)
  have hU : ∀ x, ψ.toFun 1 x ∈ ⋃ b, (W b).openPart ↔ x ∈ ⋃ b, (W b).openPart := fun x => by
    refine ⟨fun hx => ?_, fun hx => ?_⟩ <;> obtain ⟨b, hb⟩ := mem_iUnion.1 hx
    · have := hinv x b ((W b).openPart_subset_carrier hb)
      exact mem_iUnion.2 ⟨b, hfix this ▸ hb⟩
    · exact mem_iUnion.2 ⟨b, (hfix ((W b).openPart_subset_carrier hb)).symm ▸ hb⟩
  simp only [Network.coned, hcone]
  simp only [h.trace_moved hN, image_union, image_iUnion]
  refine congrArg₂ (· ∪ ·) (Set.ext fun x => ?_) (iUnion_congr fun b => ?_)
  · constructor
    · rintro ⟨⟨y, hy, rfl⟩, hxU⟩
      exact ⟨y, ⟨hy, fun hy' => hxU ((hU y).2 hy')⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hyU⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hy, fun hx => hyU ((hU y).1 hx)⟩
  · refine ((image_congr fun x (hx : x ∈ (W b).cone N.trace) => ?_).trans (image_id _)).symm
    exact hfix hx.1

/-- The faces stay discs. -/
theorem hasDiscFaces : HasDiscFaces depth ((N.slabMotion ψ ha hab).moved.coned W) := by
  rw [h.coned_moved hN]
  intro x hx hd
  let e : X.carrier ≃ₜ X.carrier := (ψ.diffeo 1).toHomeomorph
  have hxe : ψ.toFun 1 (ψ.invFun 1 x) = x := ψ.right_inv 1 x
  have hy : ψ.invFun 1 x ∉ N.coned W := fun hy => hx ⟨_, hy, hxe⟩
  have hdy : 1 < depth (ψ.invFun 1 x) := by
    refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) fun he => ?_
    · exact lt_asymm hd (hxe ▸ (h.depth_lt _).2 hlt)
    · exact hd.ne' (hxe ▸ (h.depth_eq _).2 he.symm)
  obtain ⟨f⟩ := hN.faces _ hy hdy
  have him : e '' connectedComponentIn (N.coned W)ᶜ (ψ.invFun 1 x) =
      connectedComponentIn (ψ.toFun 1 '' N.coned W)ᶜ x := by
    rw [e.image_connectedComponentIn hy, image_compl_eq e.bijective]
    exact congrArg (connectedComponentIn _) hxe
  exact ⟨(Homeomorph.setCongr him.symm).trans ((e.image _).symm.trans f)⟩

/-- The moved boundary is shifted. -/
theorem shifted : (N.slabMotion ψ ha hab).moved.IsShiftedBoundary depth proj := by
  obtain ⟨hcov, hmod, hcross, -, hcol⟩ := hN.shifted
  have hinv : ∀ x, ψ.toFun 1 (ψ.invFun 1 x) = x := ψ.right_inv 1
  have hpl : ∀ c {x}, ψ.invFun 1 x ∈ N.plaque c '' unitSquare →
      x ∈ (N.slabMotion ψ ha hab).moved.plaque c '' unitSquare := fun c x hx => by
    obtain ⟨q, hq, e⟩ := hx
    exact ⟨q, hq, show ψ.toFun 1 (N.plaque c q) = x by rw [e, hinv]⟩
  have hst : ∀ r {x}, ψ.invFun 1 x ∈ (fun s => (N.strand r s).1) '' Icc 0 1 →
      x ∈ (fun s => ((N.slabMotion ψ ha hab).moved.strand r s).1) '' Icc 0 1 := fun r x hx => by
    obtain ⟨s, hs, e⟩ := hx
    refine ⟨s, hs, ?_⟩
    show ((N.slabMotion ψ ha hab).moved.strand r s).1 = x
    rw [congrArg Prod.fst (h.moved_strand hN r hs)]
    exact (congrArg (ψ.toFun 1) e).trans (hinv x)
  have honl : ∀ {x}, N.IsOnBoundaryLine (ψ.invFun 1 x) →
      (N.slabMotion ψ ha hab).moved.IsOnBoundaryLine x := fun {x} hx =>
    hx.imp (fun ⟨r, hr, hm⟩ => ⟨r, hr, hst r hm⟩) fun ⟨c, hc, hm⟩ => ⟨c, hc, hpl c hm⟩
  refine ⟨fun x hx => honl (hcov _ ((h.depth_eq _).1 ((hinv x).symm ▸ hx))),
    fun r hr s hs => ?_, fun c hc => ?_, fun d x hx => ?_, fun x hx => ?_⟩
  · show depth ((N.slabMotion ψ ha hab).moved.strand r s).1 = 1
    rw [congrArg Prod.fst (h.moved_strand hN r hs)]
    exact (h.depth_eq _).2 (hmod r hr s hs)
  · obtain ⟨x₀, hx₀, hc₀, -⟩ := hcross c hc
    refine ⟨x₀, hx₀, fun q hq => ?_, fun y hy => ?_⟩
    · exact ⟨(h.depth_eq _).trans (hc₀ q hq).1, (h.depth_lt _).trans (hc₀ q hq).2⟩
    · obtain ⟨_, ⟨⟨u, t⟩, hq, rfl⟩, hd, hp⟩ := h.named c y hy
      obtain rfl : u = x₀ := (hc₀ _ hq).1.1 hd
      exact ⟨t, hq.2, hp⟩
  · exact (h.line d x hx).imp (fun ⟨r, hr, hm⟩ => ⟨r, hr, hst r hm⟩)
      fun ⟨c, hc, hm⟩ => ⟨c, hc, hpl c hm⟩
  · obtain ⟨hS, hd⟩ := hx
    have hd' : depth (ψ.invFun 1 x) ≤ 1 := by
      rcases hd.lt_or_eq with hlt | he
      · exact ((h.depth_lt _).1 ((hinv x).symm ▸ hlt)).le
      · exact ((h.depth_eq _).1 ((hinv x).symm ▸ he)).le
    have hS' : ψ.invFun 1 x ∈ N.shadow := by
      rcases hS with hS | hS
      · obtain ⟨c, q, hq, e⟩ := mem_iUnion.1 hS
        refine Or.inl (mem_iUnion.2 ⟨c, q, hq, ?_⟩)
        rw [← e]
        exact (ψ.left_inv 1 _).symm
      · obtain ⟨r, hr, s, hs, e⟩ := mem_iUnion₂.1 hS
        refine Or.inr (mem_iUnion₂.2 ⟨r, hr, s, hs, ?_⟩)
        show (N.strand r s).1 = _
        change ((N.slabMotion ψ ha hab).moved.strand r s).1 = x at e
        rw [congrArg Prod.fst (h.moved_strand hN r hs)] at e
        rw [← e]
        exact (ψ.left_inv 1 _).symm
    refine (hcol _ ⟨hS', hd'⟩).imp honl ?_
    exact fun ⟨d, r, hr, hm⟩ => ⟨d, r, hr, hst r hm⟩

/-- **The moved network is settled**, if the cut-off is below the double over the support. -/
theorem isSettled (hlegs : N.HasStraightLegs depth proj)
    (hb : ∀ x ∈ ψ.support, b ^ 2 < D.height x) :
    (N.slabMotion ψ ha hab).moved.IsSettled D depth proj W := by
  set F := N.slabMotion ψ ha hab
  have hfixW : ∀ {d : X.Bulk} {x}, x ∈ (W d).carrier → ψ.toFun 1 x = x := fun {d x} hx =>
    ψ.fixed 1 x (disjoint_right.1 (h.apart d) hx)
  have hfixS : ∀ c (T : Set X.carrier) (d : X.Bulk), T ⊆ (W d).carrier →
      N.plaque c '' unitSquare ⊆ T → F.moved.plaque c '' unitSquare ⊆ T := by
    rintro c T d hT hc _ ⟨q, hq, rfl⟩
    show ψ.toFun 1 (N.plaque c q) ∈ T
    rw [hfixW (hT (hc (mem_image_of_mem _ hq)))]
    exact hc (mem_image_of_mem _ hq)
  have hdisj : ∀ c d, Disjoint (N.plaque c '' unitSquare) (W d).carrier →
      Disjoint (F.moved.plaque c '' unitSquare) (W d).carrier := fun c d hcd => by
    refine disjoint_left.2 ?_
    rintro _ ⟨q, hq, rfl⟩ (hin : ψ.toFun 1 (N.plaque c q) ∈ (W d).carrier)
    by_cases hs : N.plaque c q ∈ ψ.support
    · exact disjoint_left.1 (h.apart d) (ψ.mapsTo_support 1 hs) hin
    · rw [ψ.fixed 1 _ hs] at hin
      exact disjoint_left.1 hcd (mem_image_of_mem _ hq) hin
  have hvert : ∀ d r above, N.IsVertical d above r → ∀ s ∈ Icc (0 : ℝ) 1,
      F.moved.strand r s = N.strand r s := fun d r above hv s hs =>
    (h.moved_of_notMem hN r hs (disjoint_right.1 (h.apart d)
      ((W d).openPart_subset_carrier (hN.column d r above hv s hs)))).1
  have hleg0 : ∀ d r, N.IsBoundaryLeg d r → (N.strand r 0).1 ∉ ψ.support := fun d r hr hs => by
    rw [(hN.leg d r hr).1] at hs
    exact disjoint_left.1 ModelWithCorners.disjoint_interior_boundary
      (ψ.support_subset_interior hs) (X.bdryPt_boundary d)
  refine
    { isCollar := hN.isCollar
      shifted := h.shifted hN
      faces := h.hasDiscFaces hN
      fragment := fun d => ?_
      boundaryField := hN.boundaryField
      boundary := fun c hc => ⟨(hN.boundary c hc).1, fun d => hdisj c d ((hN.boundary c hc).2 d)⟩
      vertex := hN.vertex
      edge := hN.edge
      apart := fun c hc d => (hN.apart c hc d).imp (hdisj c d)
        (hfixS c _ d (W d).openPart_subset_carrier)
      target := hN.target
      free := hN.free
      slice := fun r hr s hs => ?_
      inside := fun r hr s hs => ?_
      framing := fun r hr hpos s hs => ?_
      leg := fun d r hr => ?_
      disc_deep := hN.disc_deep
      region := ?_
      column := fun d r above hv s hs => ?_
      slab := fun d r above hv s hs => ?_
      exits := fun d => ?_ }
  · obtain ⟨h1, h2, h3⟩ := hN.fragment d
    exact ⟨h1, h2, fun c hc => ⟨(h3 c hc).1,
      hfixS c _ d (W d).openPart_subset_carrier (h3 c hc).2⟩⟩
  · exact (congrArg Prod.snd (h.moved_strand hN r hs)).trans (hN.slice r hr s hs)
  · rw [congrArg Prod.fst (h.moved_strand hN r (Ioc_subset_Icc_self hs))]
    have hi := hN.inside r hr s hs
    by_cases hS : (N.strand r s).1 ∈ ψ.support
    · exact ψ.support_subset_interior (ψ.mapsTo_support 1 hS)
    · rwa [ψ.fixed 1 _ hS]
  · exact h.moved_framing hN hlegs r (Ioo_subset_Icc_self hs) (hN.framing r hr hpos s hs)
  · obtain ⟨h0, hneg⟩ := hN.leg d r hr
    refine ⟨(h.moved_of_notMem hN r (by simp) (hleg0 d r hr)).1.trans h0, fun hn s hs => ?_⟩
    have hsI := Ioo_subset_Icc_self hs
    by_cases hS : (N.strand r s).1 ∈ ψ.support
    · refine Or.inl (congrArg Prod.fst (h.moved_framing hN hlegs r hsI ?_))
      exact hlegs.vertical d r hr s hsI (h.deep _ hS).le
    · obtain ⟨e1, e2, e3⟩ := h.moved_of_notMem hN (ha := ha) (hab := hab) r hsI hS
      rw [e1, e2, e3]
      exact hneg hn s hs
  · refine ⟨fun r s hs => ?_, fun e he => ?_⟩
    · have hsI := Ioo_subset_Icc_self hs
      rw [h.moved_strand hN r hsI]
      by_cases hS : (N.strand r s).1 ∈ ψ.support
      · have hz := (hN.framing_eq hlegs hsI (h.deep _ hS).le
          fun d => disjoint_left.1 (h.apart d) hS).1
        show (N.strand r s).2 ^ 2 < D.height (ψ.toFun 1 (N.strand r s).1)
        rw [hz, zero_pow two_ne_zero]
        exact lt_of_le_of_lt (sq_nonneg b) (hb _ (ψ.mapsTo_support 1 hS))
      · show (N.strand r s).2 ^ 2 < D.height (ψ.toFun 1 (N.strand r s).1)
        rw [ψ.fixed 1 _ hS]
        exact hN.region.inner r s hs
    · obtain ⟨hef, hcase⟩ := (hN.free e.1 e.2).1 he
      have hs : level e.2 ∈ Icc (0 : ℝ) 1 := by cases e.2 <;> simp [level]
      have hns : (N.strand e.1 (level e.2)).1 ∉ ψ.support := by
        rcases hcase with ⟨d, above, hv⟩ | ⟨d, hr⟩
        · exact disjoint_right.1 (h.apart d)
            ((W d).openPart_subset_carrier (hN.column d e.1 above hv _ hs))
        · rw [hef, show level false = 0 from rfl]
          exact hleg0 d e.1 hr
      rw [(h.moved_of_notMem hN e.1 hs hns).1]
      exact hN.region.free_end e he
  · rw [hvert d r above hv s hs]
    exact hN.column d r above hv s hs
  · rw [hvert d r above hv s hs]
    exact hN.slab d r above hv s hs
  · obtain ⟨R, t, h0, h1, h2, h3, h4, h5⟩ := hN.exits d
    have hback : ∀ x : X.carrier, ψ.toFun 1 x ∈ (W d).carrier → ψ.toFun 1 x = x := fun x hx => by
      by_cases hs : x ∈ ψ.support
      · exact absurd hx (disjoint_left.1 (h.apart d) (ψ.mapsTo_support 1 hs))
      · exact ψ.fixed 1 x hs
    refine ⟨R, t, h0, h1, h2, fun x hx hR => ?_, fun c q hq hin => ?_, fun ρ hρ i s hs hin => ?_⟩
    · rw [h.mem_trace_iff hN (disjoint_right.1 (h.apart d) hx)]
      exact h3 x hx hR
    · change dist ((W d).coord (ψ.toFun 1 (N.plaque c q))) _ < R
      rw [hback _ hin]
      exact h4 c q hq (hback _ hin ▸ hin)
    · have e : (F.moved.strand i s).1 = ψ.toFun 1 (N.strand i s).1 :=
        congrArg Prod.fst (h.moved_strand hN i hs)
      rw [e] at hin ⊢
      have ef := hback _ hin
      rw [ef] at hin ⊢
      intro hle s' hs' hss
      obtain ⟨hin', hle'⟩ := h5 ρ hρ i s hs hin hle s' hs' hss
      have e' : (F.moved.strand i s').1 = ψ.toFun 1 (N.strand i s').1 :=
        congrArg Prod.fst (h.moved_strand hN i hs')
      rw [e', hfixW hin']
      exact ⟨hin', hle'⟩

/-- The moved legs are straight. -/
theorem hasStraightLegs (hlegs : N.HasStraightLegs depth proj) :
    (N.slabMotion ψ ha hab).moved.HasStraightLegs depth proj := by
  set F := N.slabMotion ψ ha hab
  have hstr : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (F.moved.strand r s).1 = ψ.toFun 1 (N.strand r s).1 :=
    fun r s hs => congrArg Prod.fst (h.moved_strand hN r hs)
  refine ⟨fun d r hr => ?_, fun d r hr s hs hd => ?_⟩
  · obtain ⟨hmono, hline⟩ := hlegs.line d r hr
    have hlt : ∀ s ∈ Icc (0 : ℝ) 1, depth (F.moved.strand r s).1 < 1 ∧
        proj (F.moved.strand r s).1 = X.bdryPt d := fun s hs => by
      rw [hstr r s hs]
      exact ⟨(h.depth_lt _).2 (hline s hs).1, h.leg d r hr s hs⟩
    refine ⟨?_, hlt⟩
    have hinj : InjOn (fun s => depth (F.moved.strand r s).1) (Icc 0 1) := by
      intro s hs t ht e
      have he : (F.moved.strand r s).1 = (F.moved.strand r t).1 :=
        hN.isCollar.2.2.2.2.injOn (hlt s hs).1.le (hlt t ht).1.le
          (Prod.ext ((hlt s hs).2.trans (hlt t ht).2.symm) e)
      rw [hstr r s hs, hstr r t ht] at he
      exact hmono.injOn hs ht (congrArg depth ((ψ.diffeo 1).injective he))
    have hcont : ContinuousOn (fun s => depth (F.moved.strand r s).1) (Icc 0 1) :=
      hN.isCollar.1.contMDiff.continuous.comp_continuousOn
        (continuous_fst.comp_continuousOn (F.moved.strand_contMDiffOn r).continuousOn)
    refine hcont.strictMonoOn_of_injOn_Icc zero_le_one ?_ hinj
    show depth (F.moved.strand r 0).1 ≤ depth (F.moved.strand r 1).1
    have h0 : (N.strand r 0).1 = X.bdryPt d := by rw [(hN.leg d r hr).1]
    have hd0 : depth (N.strand r 0).1 = 0 :=
      h0 ▸ (hN.isCollar.1.eq_zero_iff _).2 (X.bdryPt_boundary d)
    rw [hstr r 0 (by simp), ψ.fixed 1 (N.strand r 0).1 fun hs => by linarith [h.deep _ hs], hd0]
    exact hN.isCollar.1.nonneg _
  · refine h.moved_framing hN hlegs r hs (hlegs.vertical d r hr s hs ?_)
    by_cases hS : (N.strand r s).1 ∈ ψ.support
    · exact (h.deep _ hS).le
    · change 1 / 2 ≤ depth (F.moved.strand r s).1 at hd
      rwa [hstr r s hs, ψ.fixed 1 _ hS] at hd

omit hN in
/-- **The figures agree** next to the boundary and in the discs of the insertions. -/
theorem agreeOn (hb : ∀ x ∈ ψ.support, b ^ 2 < D.height x) :
    Network.AgreeOn D.height (N.slabMotion ψ ha hab).moved N
      ({x | depth x < 1 / 2} ∪ ⋃ d, (W d).openPart) := by
  set Φ := slabLift ψ (heightCutoff a b) (contDiff_heightCutoff a b) 1
  set S := {x | depth x < 1 / 2} ∪ ⋃ d, (W d).openPart
  have hS : ∀ x ∈ S, x ∉ ψ.support := by
    rintro x (hx | hx) hs
    · exact lt_asymm (h.deep x hs) hx
    · obtain ⟨d, hd⟩ := mem_iUnion.1 hx
      exact disjoint_left.1 (h.apart d) hs ((W d).openPart_subset_carrier hd)
  have hfix : ∀ p : X.carrier × ℝ, p.1 ∈ S ∨ (Φ p).1 ∈ S → p.1 ∉ ψ.support := by
    rintro p (hp | hp) hs
    · exact hS _ hp hs
    · exact hS _ hp (ψ.mapsTo_support _ hs)
  have hopen : ∀ p, (Φ p).2 ^ 2 < D.height (Φ p).1 ↔ p.2 ^ 2 < D.height p.1 := fun p => by
    by_cases hp : p.1 ∈ ψ.support ∧ |p.2| < b
    · have hlt : p.2 ^ 2 < b ^ 2 := by nlinarith [sq_abs p.2, abs_nonneg p.2]
      rw [slabLift_apply]
      exact iff_of_true (hlt.trans (hb _ (ψ.mapsTo_support _ hp.1))) (hlt.trans (hb _ hp.1))
    · rw [slabLift_eq_self]
      rcases not_and_or.1 hp with h' | h'
      exacts [Or.inl h', Or.inr (heightCutoff_of_le_abs ha.le hab (not_lt.1 h'))]
  refine ⟨?_, ?_⟩
  · rw [(N.slabMotion ψ ha hab).strandFigure_moved hopen]
    have key : ∀ z ∈ N.strandFigure D.height,
        z.1.1 ∈ S ∨ (movePoint Φ z).1.1 ∈ S → movePoint Φ z = z := fun z _ hz => by
      have hev : (Φ : X.carrier × ℝ → X.carrier × ℝ) =ᶠ[𝓝 z.1] id := by
        filter_upwards [(ψ.isCompact_support.isClosed.isOpen_compl.preimage
          continuous_fst).mem_nhds (show z.1 ∈ Prod.fst ⁻¹' ψ.supportᶜ from hfix _ hz)] with p hp
        exact slabLift_eq_self ψ _ (contDiff_heightCutoff a b) 1 (Or.inl hp)
      have hid : ∀ v : EuclideanSpace ℝ (Fin 2) × ℝ,
          (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ z.1 v :
            EuclideanSpace ℝ (Fin 2) × ℝ) = v := fun v => by
        rw [hev.mfderiv_eq, mfderiv_id]
        rfl
      exact figurePoint_ext hev.self_of_nhds (hid _) (hid _)
    refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨⟨y, hy, rfl⟩, hz⟩
      exact ⟨(key y hy (Or.inr hz)).symm ▸ hy, hz⟩
    · rintro ⟨hy, hz⟩
      exact ⟨⟨z, hy, key z hy (Or.inl hz)⟩, hz⟩
  · rw [(N.slabMotion ψ ha hab).couponFigure_moved]
    have key : ∀ w ∈ N.couponFigure,
        ((∃ q, (w.1 q).1 ∈ S) ∨ ∃ q, (Φ (w.1 q)).1 ∈ S) → Φ ∘ w.1 = w.1 := by
      rintro w ⟨c, -, ρ, hρ, -⟩ hw
      have hdj : Disjoint ψ.support (N.plaque c '' unitSquare) := by
        refine (h.coupon c).resolve_right fun hout => ?_
        obtain ⟨q, hq⟩ : ∃ q, (w.1 q).1 ∈ S := by
          refine hw.elim id fun ⟨q, hq⟩ => ⟨q, ?_⟩
          have hns := hfix _ (Or.inr hq)
          rwa [show Φ (w.1 q) = w.1 q from
            slabLift_eq_self ψ _ (contDiff_heightCutoff a b) 1 (Or.inl hns)] at hq
        rw [hρ q] at hq
        obtain ⟨h1, h2⟩ := hout _ (ρ q).2
        rcases hq with hq | hq
        · exact lt_asymm h1 hq
        · obtain ⟨d, hd⟩ := mem_iUnion.1 hq
          exact h2 d ((W d).openPart_subset_carrier hd)
      funext q
      refine slabLift_eq_self ψ _ (contDiff_heightCutoff a b) 1 (Or.inl ?_)
      rw [hρ q]
      exact disjoint_right.1 hdj (mem_image_of_mem _ (ρ q).2)
    refine Set.ext fun w => ⟨?_, ?_⟩
    · rintro ⟨⟨y, hy, rfl⟩, q, hq⟩
      have e := key y hy (Or.inr ⟨q, hq⟩)
      change (Φ ∘ y.1, y.2) ∈ {w ∈ N.couponFigure | _}
      rw [e]
      exact ⟨hy, q, show (y.1 q).1 ∈ S from congrFun e q ▸ hq⟩
    · rintro ⟨hy, q, hq⟩
      exact ⟨⟨w, hy, Prod.ext (key w hy (Or.inl ⟨q, hq⟩)) rfl⟩, q, hq⟩

/-- A single exit is kept. -/
theorem hasSingleExit {r : X.Bulk → ℝ} (hr : N.HasSingleExit W r) :
    (N.slabMotion ψ ha hab).moved.HasSingleExit W r := by
  set F := N.slabMotion ψ ha hab
  have hsub : ∀ d, ((W d).shrink (r d) (hr.bound d).1 (hr.bound d).2.le).carrier ⊆ (W d).carrier :=
    fun d => (W d).carrier_shrink_subset _ _
  have hback : ∀ (d : X.Bulk) (x : X.carrier), ψ.toFun 1 x ∈ (W d).carrier → ψ.toFun 1 x = x :=
    fun d x hx => by
      by_cases hs : x ∈ ψ.support
      · exact absurd hx (disjoint_left.1 (h.apart d) (ψ.mapsTo_support 1 hs))
      · exact ψ.fixed 1 x hs
  have heq : ∀ (d : X.Bulk) {T : Set X.carrier}, T ⊆ (W d).carrier →
      F.moved.trace ∩ T = N.trace ∩ T := fun d T hT => Set.ext fun x =>
    and_congr_left fun hx => h.mem_trace_iff hN (disjoint_right.1 (h.apart d) (hT hx))
  refine ⟨hr.bound, fun d => ⟨?_, ?_⟩, fun d => ?_, fun d => ?_, fun d c hc => ?_,
    fun d i above hv s hs => ?_, fun d => ?_⟩
  · rw [heq d ((Net.Disc.rim_subset_carrier _).trans (hsub d))]
    exact (hr.rim d).1
  · refine (hr.rim d).2.congr ψ.isCompact_support.isClosed.isOpen_compl
      (fun x hx => disjoint_right.1 (h.apart d) (hsub d (Net.Disc.rim_subset_carrier _ hx)))
      (Set.ext fun x => ?_)
    exact and_congr_left fun hx => (h.mem_trace_iff hN hx).symm
  · rw [heq d sdiff_subset]
    exact hr.connected d
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hr.planar d
    set T := (W d).carrier \ ((W d).shrink (r d) (hr.bound d).1 (hr.bound d).2.le).openPart
    have hc : ∀ c, ∀ q ∈ unitSquare, F.moved.plaque c q ∈ T →
        N.plaque c q ∈ T ∧ N.plaque c '' unitSquare ⊆ T := fun c q hq hin => by
      have e : ψ.toFun 1 (N.plaque c q) = N.plaque c q := hback d _ hin.1
      have : N.plaque c q ∈ T := e ▸ hin
      exact ⟨this, h1 c q hq this⟩
    have hs' : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (F.moved.strand i s).1 ∈ T →
        F.moved.strand i s = N.strand i s ∧ F.moved.framing i s = N.framing i s :=
      fun i s hs hin => by
      rw [congrArg Prod.fst (h.moved_strand hN i hs)] at hin
      have e := hback d _ hin.1
      rw [e] at hin
      exact ⟨(h.moved_of_notMem hN i hs (disjoint_right.1 (h.apart d) hin.1)).1,
        (h.moved_of_notMem hN i hs (disjoint_right.1 (h.apart d) hin.1)).2.1⟩
    refine ⟨fun c q hq hin => ?_, fun c q hq hin => h2 c q hq (hc c q hq hin).1,
      fun i s hs hin => ?_, fun i s hs hin => ?_, fun i s hs hin => ?_⟩
    · rintro _ ⟨q', hq', rfl⟩
      have hm := (hc c q hq hin).2 (mem_image_of_mem _ hq')
      show ψ.toFun 1 (N.plaque c q') ∈ T
      rwa [ψ.fixed 1 _ (disjoint_right.1 (h.apart d) hm.1)]
    all_goals obtain ⟨e1, e2⟩ := hs' i s hs hin
    · rw [e1] at hin ⊢; exact h3 i s hs hin
    · rw [e1] at hin; rw [e2]; exact h4 i s hs hin
    · rw [e1] at hin; exact h5 i s hs hin
  · rintro _ ⟨q, hq, rfl⟩
    have hm := hr.inner d c hc (mem_image_of_mem _ hq)
    show ψ.toFun 1 (N.plaque c q) ∈ _
    rwa [ψ.fixed 1 _ (disjoint_right.1 (h.apart d)
      (hsub d (Net.Disc.openPart_subset_carrier _ hm)))]
  · have hm := hr.column d i above hv s hs
    rwa [congrArg Prod.fst (h.moved_strand hN i hs), ψ.fixed 1 _ (disjoint_right.1 (h.apart d)
      (hsub d (Net.Disc.openPart_subset_carrier _ hm)))]
  · obtain ⟨t, ht⟩ := hr.gap d
    refine ⟨t, fun ρ hρ hT => ht ρ hρ ((h.mem_trace_iff hN ?_).1 hT)⟩
    refine disjoint_right.1 (h.apart d) ?_
    have hz : Net.polar (W d).centre ρ t ∈ Metric.closedBall (W d).centre (W d).radius := by
      rw [Metric.mem_closedBall, Net.dist_polar, abs_of_nonneg ((hr.bound d).1.le.trans hρ.1)]
      exact hρ.2
    have hup : Net.polar (W d).centre ρ t ∈ Net.upper := by
      rcases (W d).centred with h0 | h0
      · have hbd := (hN.isCollar.1.eq_zero_iff _).2 ((W d).isBoundaryPoint_centrePt_iff.2 h0)
        linarith [hN.disc_deep d _ ((W d).openPart_subset_carrier (W d).centrePt_mem_openPart)]
      · have h2 := PiLp.dist_apply_le (p := 2) (Net.polar (W d).centre ρ t) (W d).centre 0
        rw [Real.dist_eq] at h2
        show 0 ≤ Net.polar (W d).centre ρ t 0
        linarith [(abs_le.1 h2).1, Metric.mem_closedBall.1 hz]
    refine ⟨(W d).coord_source ▸ (W d).coord.map_target ((W d).mem_target hz hup), ?_⟩
    rw [mem_preimage, (W d).coord.right_inv ((W d).mem_target hz hup)]
    exact hz

end IsSliceMove

end DefectTQFT.FRS.Network

end
