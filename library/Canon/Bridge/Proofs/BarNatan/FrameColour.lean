/-
The colours of the regions of a record and the windings of a frame that shows it.
-/
import Canon.BarNatan.PlaneRecord
import Canon.Bridge.Proofs.BarNatan.RecordColour
import Canon.Bridge.Proofs.Export.LinkHom.WindingColours
import Canon.Lemmas.Jordan.Eilenberg

/-!
# A record of a frame has the colours of the frame

If a record shows the plane diagram of a frame, then the checkerboard colour of each of its
regions is the parity of the winding of the diagram about the points of the region.  So the colour
on the left in the record is the colour on the left in the frame.

## Main results

* `BarNatan.OrientedTangleDiagram.IsPlaneRecord.leftColour_eq`.
-/

noncomputable section

open Set Filter Real
open scoped Topology
open Diagram (coordPairL)

namespace BarNatan.OrientedTangleDiagram

variable {X : OrientedTangleDiagram []} {F : Knot.Frame X.toCode}

/-- The parity of the winding of the diagram of a frame about a point. -/
private def parityAt (F : Knot.Frame X.toCode) (q : EuclideanSpace ℝ (Fin 2)) : Bool :=
  F.link.toPeriodOne.windingOdd (coordPairL q)

/-- The parity is constant on connected sets off the diagram. -/
private theorem parityAt_eq_of_isPreconnected {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsPreconnected S) (hoff : S ⊆ (⋃ i, range (F.diagram i))ᶜ) {p q}
    (hp : p ∈ S) (hq : q ∈ S) : parityAt F q = parityAt F p := by
  refine Canon.Link.windingOdd_eq_of_isPreconnected (hS.image _ coordPairL.continuous.continuousOn)
    ?_ (mem_image_of_mem _ hp) (mem_image_of_mem _ hq)
  rintro _ ⟨y, hy, rfl⟩ i
  exact (Export.forall_shadow_ne_iff F i y).2 fun t e => hoff hy (mem_iUnion.2 ⟨i, t, e⟩)

/-- The point beside the diagram at a parameter, read in the shadow. -/
private theorem coordPairL_beside (i : Fin F.n) (t h : ℝ) :
    coordPairL (F.diagram i t + h • Knot.Frame.leftOf (deriv (F.diagram i) t)) =
      F.link.toPeriodOne.shadow i (t / (2 * π)) + (h / (2 * π)) •
        Canon.Link.turnLeft (deriv (F.link.toPeriodOne.shadow i) (t / (2 * π))) := by
  rw [Export.shadow_add_turnLeft, mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0),
    mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0)]
  rfl

/-- A little to the left of a simple point the parity is the one on the left, and a little to the
right it is the other one. -/
private theorem eventually_parityAt_beside (i : Fin F.n) (t : ℝ)
    (hs : ¬F.link.toPeriodOne.IsDoublePoint (i, t / (2 * π))) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      parityAt F (F.diagram i t + h • Knot.Frame.leftOf (deriv (F.diagram i) t)) =
          F.link.toPeriodOne.leftOdd i (t / (2 * π)) ∧
        parityAt F (F.diagram i t + (-h) • Knot.Frame.leftOf (deriv (F.diagram i) t)) =
          !F.link.toPeriodOne.leftOdd i (t / (2 * π)) := by
  have hgen := F.toDrawing.generic
  have h := Canon.Link.eventually_windingOdd_of_crosses hgen hs
    (c := fun h => F.link.toPeriodOne.shadow i (t / (2 * π)) +
      h • Canon.Link.turnLeft (deriv (F.link.toPeriodOne.shadow i) (t / (2 * π))))
    (c₀ := Canon.Link.turnLeft (deriv (F.link.toPeriodOne.shadow i) (t / (2 * π))))
    (by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add
        (F.link.toPeriodOne.shadow i (t / (2 * π))))
    (by simp) (Canon.Link.planeCross_turnLeft_pos (hgen.immersed i _))
  filter_upwards [Export.tendsto_div_two_pi.eventually h] with a ha
  simp only [parityAt, coordPairL_beside, neg_div]
  exact ⟨ha.1.2, ha.2.2⟩

/-- Near a point of a closed curve without crossings the points off the diagram that have the
parity of the left lie in the component of the points just to the left. -/
private theorem eventually_mem_component_left (i : Fin F.n) (t : ℝ)
    (hs : ¬F.link.toPeriodOne.IsDoublePoint (i, t / (2 * π))) :
    ∀ᶠ y in 𝓝 (F.diagram i t), y ∈ (⋃ j, range (F.diagram j))ᶜ →
      parityAt F y = F.link.toPeriodOne.leftOdd i (t / (2 * π)) →
      ∀ᶠ h in 𝓝[>] (0 : ℝ), F.diagram i t + h • Knot.Frame.leftOf (deriv (F.diagram i) t) ∈
        connectedComponentIn (⋃ j, range (F.diagram j))ᶜ y := by
  set L := F.link.toPeriodOne
  set u := t / (2 * π) with hu
  have hgen := F.toDrawing.generic
  obtain ⟨φ, hφ, hnear⟩ := Canon.Link.exists_windingOdd_near hgen hs
  obtain ⟨ρ, ⟨hsrc, hval⟩, hρ⟩ := (hnear.and self_mem_nhdsWithin).exists
  set Q := L.normalFrame i u (hgen.immersed i u) with hQ
  have hρ' : 0 < ρ := hρ
  have hmem : ∀ h : ℝ, |h| < ρ → (u, h) ∈ Q.square ρ := fun h hh => by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [Q, Canon.Link.normalFrame] <;>
      linarith [abs_lt.1 hh]
  have hpt : ∀ h : ℝ, φ (u, h) = L.shadow i u + h • Canon.Link.turnLeft (deriv (L.shadow i) u) :=
    fun h => by simp [hφ, Q, L, Canon.Link.normalFrame, Canon.PlaneFrame.map]
  have hopen : φ '' Q.square ρ ∈ 𝓝 (L.shadow i u) := by
    have h0 := hmem 0 (by simpa using hρ')
    have := φ.image_mem_nhds (hsrc h0) ((Q.isOpen_square ρ).mem_nhds h0)
    rwa [hpt, zero_smul, add_zero] at this
  have hp : coordPairL (F.diagram i t) = L.shadow i u := by
    rw [F.shadow_eq, hu, mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0)]
  filter_upwards [coordPairL.continuous.continuousAt.preimage_mem_nhds (hp ▸ hopen)]
    with y ⟨x, hx, hxy⟩ hoff hpar
  have hne : x.2 ≠ 0 := fun h0 => by
    refine hoff (mem_iUnion.2 ⟨i, 2 * π * x.1, Diagram.coordPairL_injective ?_⟩)
    rw [← hxy, ← F.shadow_eq, hφ]
    simp [Q, L, Canon.Link.normalFrame, Canon.PlaneFrame.map, h0]
  have hpos : 0 < x.2 := by
    refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) (Ne.symm hne)
    have h := ((hval x hx).2 hlt).2
    rw [hxy] at h
    exact absurd (h.symm.trans hpar) (by simp)
  have hconv : Convex ℝ (Q.square ρ ∩ {z | 0 < z.2}) :=
    ((convex_Ioo _ _).prod (convex_Ioo _ _)).inter
      (convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear 0)
  let inv : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p => !₂[p.1, p.2]
  have hinv : ∀ p, coordPairL (inv p) = p := fun p => by simp [inv, Diagram.coordPairL_apply]
  have hinv' : ∀ y, inv (coordPairL y) = y := fun y => Diagram.coordPairL_injective (hinv _)
  have hS : IsPreconnected (inv '' (φ '' (Q.square ρ ∩ {z | 0 < z.2}))) :=
    (hconv.isPreconnected.image φ (φ.continuousOn.mono fun z hz => hsrc hz.1)).image _
      (show Continuous inv by fun_prop).continuousOn
  have hsub : inv '' (φ '' (Q.square ρ ∩ {z | 0 < z.2})) ⊆ (⋃ j, range (F.diagram j))ᶜ := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ hmem'
    obtain ⟨j, s, hs'⟩ := mem_iUnion.1 hmem'
    exact (Export.forall_shadow_ne_iff F j _).1
      (fun s => by rw [hinv]; exact ((hval z hz.1).1 hz.2).1 j s)
      s hs'
  have hy : y ∈ inv '' (φ '' (Q.square ρ ∩ {z | 0 < z.2})) :=
    ⟨_, ⟨x, ⟨hx, hpos⟩, hxy⟩, hinv' y⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 * π * ρ by positivity)] with h hh
  refine hS.subset_connectedComponentIn hy hsub
    ⟨coordPairL (F.diagram i t + h • Knot.Frame.leftOf (deriv (F.diagram i) t)),
      ⟨(u, h / (2 * π)), ⟨hmem _ ?_, ?_⟩, (hpt _).trans (coordPairL_beside i t h).symm⟩, hinv' _⟩
  · rw [abs_of_pos (by have := hh.1; positivity), div_lt_iff₀ (by positivity)]
    linarith [hh.2]
  · exact div_pos hh.1 (by positivity)

/-- **A record that shows the plane diagram of a frame has the colours of the frame on the left**
of its strands. -/
theorem IsPlaneRecord.leftColour_eq (h : X.IsPlaneRecord F) : X.leftColour = F.leftColour := by
  obtain ⟨C, hinj, hcomp, -, hbase, hside, hloop⟩ := h
  choose q hq hC using hcomp
  let f : Fin X.regions → Bool := fun r => parityAt F (q r)
  have hf : ∀ r y, y ∈ C r → parityAt F y = f r := fun r y hy => by
    rw [hC] at hy
    exact parityAt_eq_of_isPreconnected isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) (mem_connectedComponentIn (hq r)) hy
  let col : X.toCode.1.Dart → Bool := fun d =>
    F.leftColour ((X.toCode.1.codeDartPoint X.toCode.2).symm (Sum.inl d))
  -- at a dart
  have hdart : ∀ (c : Fin X.numCrossings) (p : Fin 4),
      f (X.region (Sum.inr ⟨c, p⟩)) = (col (c, p) ^^ X.start (Sum.inr ⟨c, p⟩)) := by
    intro c p
    set d : X.toCode.1.Dart := (c, p)
    set t₀ := F.par d / (2 * π) with ht₀
    have hout : X.toCode.2.out d = X.start (Sum.inr ⟨c, p⟩) := rfl
    obtain ⟨v, hv⟩ := Canon.Link.exists_eventually_leftOdd_eq (L := F.link.toPeriodOne)
      F.toDrawing.generic (F.comp d) t₀ (X.toCode.2.out d)
    have hcol : col d = v := Export.leftColour_dart_eq F d hv
    have hne : ∀ᶠ a in 𝓝[>] (0 : ℝ), ¬F.link.toPeriodOne.IsDoublePoint
        (F.comp d, if X.toCode.2.out d then t₀ + a else t₀ - a) := by
      refine (show Tendsto (fun a : ℝ => if X.toCode.2.out d then t₀ + a else t₀ - a) (𝓝[>] 0)
        (𝓝[≠] t₀) from tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩).eventually
          (F.toDrawing.eventually_not_isDoublePoint (F.comp d) t₀)
      · have : Continuous fun a : ℝ => if X.toCode.2.out d then t₀ + a else t₀ - a := by
          cases X.toCode.2.out d <;> simp <;> fun_prop
        exact (this.tendsto' 0 t₀ (by simp)).mono_left nhdsWithin_le_nhds
      · refine eventually_mem_nhdsWithin.mono fun a (ha : 0 < a) => ?_
        cases X.toCode.2.out d <;> simp <;> linarith
    obtain ⟨θ, ⟨hva, hna⟩, hθ⟩ :=
      ((Export.tendsto_div_two_pi.eventually (hv.and hne)).and (hside c p)).exists
    rw [← hout, hcol]
    cases ho : X.toCode.2.out d
    · simp only [ho, Bool.false_eq_true, if_false] at hva hna hθ ⊢
      rw [ht₀, ← sub_div] at hva hna
      obtain ⟨ε, hε, hε'⟩ := ((eventually_parityAt_beside _ _ hna).and hθ).exists
      refine ((hf _ _ hε').symm.trans ?_).trans ((hε.1.trans hva).trans (by cases v <;> rfl))
      congr 1
      ext j
      fin_cases j <;> simp [Knot.Frame.leftOf, d, ho] <;> ring_nf
    · simp only [ho, if_true] at hva hna hθ ⊢
      rw [ht₀, ← add_div] at hva hna
      obtain ⟨ε, hε, hε'⟩ := ((eventually_parityAt_beside _ _ hna).and hθ).exists
      refine ((hf _ _ hε').symm.trans ?_).trans
        ((hε.2.trans (congrArg (!·) hva)).trans (by cases v <;> rfl))
      congr 1
      ext j
      fin_cases j <;> simp [Knot.Frame.leftOf, d, ho]
      all_goals ring_nf
  -- the ends of an arc
  have hpair : ∀ x, f (X.region (X.arcs.pair x)) = !f (X.region x) := by
    have hall : ∀ x, f (X.region x) = (col (dartOf x) ^^ X.start x) := fun x => by
      rcases x with z | ⟨c, p⟩
      · exact z.elim0
      · exact hdart c p
    intro x
    obtain ⟨y, hy⟩ := (X.toCode.1.slotDart X.toCode.2).surjective (dartOf x)
    have hedge : col (dartOf (X.arcs.pair x)) = col (dartOf x) := by
      have h := F.isLeftColouring_leftColour.edge y
      have hy' : ∀ z, col ((X.toCode.1.slotDart X.toCode.2) z) = F.leftColour (Sum.inl z) :=
        fun z => congrArg F.leftColour
          (congrArg Sum.inl ((X.toCode.1.slotDart X.toCode.2).symm_apply_apply z))
      refine Eq.trans ?_ ((h.trans (hy' y).symm).trans (congrArg col hy))
      refine Eq.trans ?_ (hy' _)
      refine congrArg col ?_
      erw [Diagram.PD.slotDart_toLinkDiagram_edge]
      rw [hy]
      exact congrArg (fun z => dartOf (X.arcs.pair z)) (inr_dartOf x).symm
    rw [hall, hall, X.start_pair]
    erw [hedge]
    generalize col (dartOf x) = a
    cases a <;> cases X.start x <;> rfl
  -- closed curves without crossings
  have hfree : ∀ l t, ¬F.link.toPeriodOne.IsDoublePoint ((F.loop l).1, t) :=
    fun l t => F.toDrawing.not_isDoublePoint_free l t
  have hleft : ∀ l t, f (X.left l) = F.link.toPeriodOne.leftOdd (F.loop l).1 (t / (2 * π)) :=
    fun l t => by
    obtain ⟨ε, hε, hε'⟩ :=
      ((eventually_parityAt_beside _ t (hfree l _)).and (hloop l t).1).exists
    rw [← hε.1, hf _ _ hε']
  have hsides : ∀ l, ¬((X.sides l).map f).IsDiag := fun l => by
    obtain ⟨r, hr, hs, hcl⟩ := (hloop l 0).2
    rw [hs, Sym2.map_mk, Sym2.mk_isDiag_iff]
    intro he
    obtain ⟨y, hy, hyC⟩ := mem_closure_iff_nhds.1 hcl _
      (eventually_mem_component_left _ 0 (hfree l _))
    have hyoff : y ∈ (⋃ j, range (F.diagram j))ᶜ := by
      rw [hC] at hyC
      exact connectedComponentIn_subset _ _ hyC
    have hyp := hy hyoff (by rw [hf r y hyC, ← he, hleft l 0])
    obtain ⟨ε, e₁, e₂⟩ := (hyp.and (hloop l 0).1).exists
    have h₁ : C r = connectedComponentIn (⋃ j, range (F.diagram j))ᶜ y := by
      rw [hC r] at hyC ⊢
      exact connectedComponentIn_eq hyC
    have h₂ : C (X.left l) = connectedComponentIn (⋃ j, range (F.diagram j))ᶜ y := by
      have e₂' := e₂
      rw [hC] at e₂' ⊢
      exact (connectedComponentIn_eq e₂').trans (connectedComponentIn_eq e₁).symm
    exact hr (hinj (h₁.trans h₂.symm))
  -- the outer region
  have hzero : f (X.base none) = false := by
    obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ i t, ‖F.diagram i t‖ ≤ R := by
      have := fun i => (IsCompact.image (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π))
        (F.diagram.contDiff i).continuous).isBounded.subset_closedBall
          (0 : EuclideanSpace ℝ (Fin 2))
      choose R hR using this
      refine ⟨∑ i, |R i|, fun i t => ?_⟩
      have hper : F.diagram i t ∈ F.diagram i '' Icc 0 (2 * π) := by
        have hp := (F.diagram.periodic i).image_Icc (by positivity : (0 : ℝ) < 2 * π) 0
        rw [zero_add] at hp
        exact hp ▸ mem_range_self t
      exact ((mem_closedBall_zero_iff.1 (hR i hper)).trans (le_abs_self _)).trans
        (Finset.single_le_sum (fun j _ => abs_nonneg (R j)) (Finset.mem_univ i))
    set S := (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (max R 0))ᶜ with hSdef
    have hSc : IsPreconnected S := by
      let e : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
      have h := (Jordan.isPreconnected_compl_closedBall 0 (max R 0)).image e
        e.continuous.continuousOn
      rwa [Set.image_compl_eq e.bijective, LinearIsometryEquiv.image_closedBall, map_zero] at h
    have hSoff : S ⊆ (⋃ j, range (F.diagram j))ᶜ := fun y hy hyd => by
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hyd
      exact hy (mem_closedBall_zero_iff.2 ((hR i t).trans (le_max_left _ _)))
    obtain ⟨y, hyC, hyS⟩ : ∃ y ∈ C (X.base none), y ∈ S := by
      by_contra! hcon
      exact hbase (Metric.isBounded_closedBall.subset fun y hy => not_not.1 (hcon y hy))
    let z : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (max R 0 + 1)
    have hzS : z ∈ S := by
      simp only [hSdef, mem_compl_iff, mem_closedBall_zero_iff, not_le, z, PiLp.norm_single,
        Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity)]
      linarith
    rw [← hf _ _ hyC, parityAt_eq_of_isPreconnected hSc hSoff hzS hyS]
    refine Canon.Link.windingOdd_eq_false_of_lt fun i t => ?_
    erw [F.shadow_eq]
    simp only [Diagram.coordPairL_apply, z]
    refine (le_abs_self _).trans_lt ?_
    have h₀ := PiLp.norm_apply_le (F.diagram i (2 * π * t)) 0
    rw [Real.norm_eq_abs] at h₀
    simp
    linarith [hR i (2 * π * t), le_max_left R 0]
  have hcolour := X.eq_regionColour hzero hpair hsides
  funext x
  rcases x with x | l
  · erw [X.leftColour_inl]
    rw [pointLeftColour, ← hcolour]
    refine (congrArg (· ^^ _) (hdart _ _)).trans ?_
    refine ((Bool.bne_assoc _ _ _).trans (by rw [bne_self_eq_false, Bool.bne_false])).trans ?_
    exact congrArg F.leftColour
      (congrArg Sum.inl ((X.toCode.1.slotDart X.toCode.2).symm_apply_apply x))
  · erw [X.leftColour_inr]
    rw [← hcolour]
    refine (hleft l (0 : ℝ)).trans ?_
    exact (Export.leftColour_loop_eq F l _).symm

end BarNatan.OrientedTangleDiagram

end
