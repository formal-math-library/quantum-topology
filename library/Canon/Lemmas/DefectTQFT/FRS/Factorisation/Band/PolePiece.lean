/-
The piece of a network at a pole of a cut sheet.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.BoxSquare
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.PoleCoupon
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.PolePart

/-!
# Pieces at the poles

At a pole of a cut sheet, in a collar bent in the half-discs, the piece is the rectangle of the
field, crossed by the two moved halves of the boundary, and the line of the collar over the pole
as its leg.  The insertions at the poles are positive, so the leg needs no twist.

## Main results

* `DefectTQFT.FRS.IntervalCut.CapCollar.exists_polePiece`: the pieces.
-/

open CategoryTheory MonoidalCategory Set Filter
open RibbonGraphB (level outward unitSquare)
open scoped Manifold ContDiff Topology Real

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane Disc lineAngles)

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier}
  {ε : ℝ} {M N : Mod C A} {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}

namespace IntervalCut.CapCollar

variable {Y : IntervalCut X f ε M N U U' ψ ψ'} {r : ℝ → ℝ} {δ κ : ℝ} (K : Y.CapCollar r δ κ)

omit [RightRigidCategory C] in
/-- A point of the band over the pole is one of its collar line. -/
theorem capDraw_legPoint (hδ : 0 < δ) (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Y.capDraw b !₂[((K.band b).legPoint t).1, ((K.band b).legPoint t).2] =
      K.collar.point t (K.bottom b (π / 2)) := by
  rw [K.point_eq b t ⟨ht.1, by linarith [ht.2]⟩ _
    (half_turn_subset hδ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
    (Or.inr (Or.inr rfl))]
  rfl

omit [RightRigidCategory C] in
theorem point_pole_eq (hδ : 0 < δ) (b : Bool) :
    K.collar.point 0 (K.bottom b (π / 2)) = Y.sheet.bdryPt (Y.bdryEquiv (Sum.inr b)) := by
  rw [K.point_zero_eq hδ b ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    (Y.bdry_new b).1]
  simp [IntervalCut.capPolarMap, capPolar]

/-- The points of the part at a pole. -/
theorem image_poleLocalPart (hε : 0 < ε) (hr : IsLineRadius r) (hδ : 0 < δ) (b : Bool) :
    (Y.poleLocalPart hε hr (K.band b)).image = (Y.capDraw b ∘ poleSquare b) '' unitSquare ∪
      (fun t => K.collar.point t (K.bottom b (π / 2))) '' Icc 0 (legTime b) := by
  have hT := (CapBand.legTime_mem b).1
  have hcore : ∀ s ∈ Icc (0 : ℝ) 1, Y.capDraw b ((K.band b).legCurve s) =
      K.collar.point (s * legTime b) (K.bottom b (π / 2)) := fun s hs =>
    K.capDraw_legPoint hδ b (CapBand.mul_legTime_mem (b := b) hs).2
  rw [IntervalCut.poleLocalPart, PlanePart.image_toLocalPart]
  rw [PlanePart.image, image_union]
  change Y.capDraw b '' (⋃ _ : Unit, poleSquare b '' unitSquare) ∪
    Y.capDraw b '' (⋃ _ : Unit, (K.band b).legCurve '' Icc 0 1) = _
  rw [iUnion_const, iUnion_const, ← image_comp, ← image_comp]
  congr 1
  ext y
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s * legTime b, (CapBand.mul_legTime_mem (b := b) hs).1, (hcore s hs).symm⟩
  · rintro ⟨t, ht, rfl⟩
    have hs : t / legTime b ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1 (by linarith), (div_le_one (by linarith)).2 ht.2⟩
    exact ⟨t / legTime b, hs, (hcore _ hs).trans
      (by rw [div_mul_cancel₀ _ (show legTime b ≠ 0 by linarith)])⟩

/-- **The piece at a pole.** -/
theorem exists_polePiece (hr : IsLineRadius r) (hδ : 0 < δ) (hf : IsIntervalCollar X f ε M N)
    (b : Bool) {G : Set Y.sheet.carrier} (hG : (𝓡∂ 2).boundary Y.sheet.carrier ⊆ G)
    (hGcap : G ∩ Y.capRegion 0 b ⊆ (𝓡∂ 2).boundary Y.sheet.carrier) :
    ∃ (W : Disc Y.sheet.carrier)
      (P : Piece K.collar G (Y.capRegion 0 b) ∅ (Y.sheet.bdryPt (Y.bdryEquiv (Sum.inr b))) W
        lineAngles),
      W.centrePt = Y.sheet.bdryPt (Y.bdryEquiv (Sum.inr b)) ∧ W.carrier ⊆ Y.capRegion 0 b ∧
      Net.IsStar G W lineAngles ∧
      (∀ j, W.rayCurve lineAngles j (P.a j) ∈ (𝓡∂ 2).boundary Y.sheet.carrier) ∧
      P.part.HasTwists ∧
      (∀ d, P.part.kind d = .boundaryField (Y.bdryEquiv (Sum.inr b))) ∧
      (∀ d, P.part.plaque d = Y.capDraw b ∘ poleSquare b) ∧
      (∀ e, ∀ s ∈ Icc (0 : ℝ) 1,
        P.part.core e s = K.collar.point (s * legTime b) (K.bottom b (π / 2))) ∧
      P.part.image = (Y.capDraw b ∘ poleSquare b) '' unitSquare ∪
        (fun t => K.collar.point t (K.bottom b (π / 2))) '' Icc 0 (legTime b) := by
  classical
  have hε := hf.width.1
  have hπ := Real.two_le_pi
  set β := Y.bdryEquiv (Sum.inr b) with hβ
  set B := K.band b with hB
  have hside : side b * side b = 1 := by cases b <;> simp [side]
  -- the disc and the star
  obtain ⟨W, hWc, hWR, hWsub, hWcen, -, hWcoord⟩ := Y.exists_poleDisc hf.width b
  have hqpt : Y.sheet.bdryPt β = Y.cap b (0, side b) := (Y.bdry_new b).1
  have hcen : W.centrePt = Y.sheet.bdryPt β := hWcen.trans hqpt.symm
  have hS₀ := Net.exists_star_boundary W (by simp [hWc])
  have hGW : G ∩ W.carrier = (𝓡∂ 2).boundary Y.sheet.carrier ∩ W.carrier :=
    Subset.antisymm (fun y hy => ⟨hGcap ⟨hy.1, hWsub hy.2⟩, hy.2⟩)
      (inter_subset_inter_left _ hG)
  have hS : Net.IsStar G W lineAngles :=
    ⟨hS₀.pos, hS₀.continuous, hS₀.smooth, hS₀.separated, by rw [hGW]; exact hS₀.image_eq⟩
  set R := W.radius with hRdef
  -- the angles along the boundary
  set χ : Fin 2 → ℝ → ℝ := fun j ρ => π / 2 + poleSide j * ρ with hχ
  have hχmem : ∀ j, ∀ ρ ∈ Icc 0 R, χ j ρ ∈ Icc 0 π := fun j ρ hρ => by
    have hρ2 : ρ ≤ π / 2 - 1 / 200 := hWR ▸ hρ.2
    rcases poleSide_eq j with h | h <;> simp only [hχ, h] <;> constructor <;> linarith [hρ.1]
  have hray : ∀ j, ∀ ρ ∈ Icc 0 R, W.rayCurve lineAngles j ρ = Y.capPolarMap b (0, χ j ρ) := by
    intro j ρ hρ
    have hz : Net.polar W.centre ρ (lineAngles j ρ) = !₂[0, χ j ρ] := by
      rw [hWc]
      ext i
      fin_cases j <;> fin_cases i <;> simp [Net.polar, lineAngles, hχ, poleSide]
    show W.coord.symm (Net.polar W.centre ρ (lineAngles j ρ)) = _
    rw [hWcoord _ ⟨?_, ?_⟩, hz]
    · simp
    · rw [Metric.mem_closedBall, Net.dist_polar, abs_of_nonneg hρ.1]
      exact hρ.2
    · show (0 : ℝ) ≤ Net.polar W.centre ρ (lineAngles j ρ) 0
      rw [hz]
      simp
  -- the slots
  obtain ⟨a, ha', hang, hPa', hcov, hconv⟩ := B.exists_slots hr
  have ha : ∀ j, a j ∈ Ioo 0 R := fun j => by rw [hWR]; exact ha' j
  set out : Fin 2 → Bool := turnBase b with hout
  set col : Fin 2 → C := poleColour M N with hcol
  set jT : Fin 2 := poleTopSlot b with hjT
  set jB : Fin 2 := poleBottomSlot b with hjB
  have htwo : ∀ j, j = jT ∨ j = jB := eq_poleTopSlot_or b
  have houtT : out jT = true := turnBase_top b
  set z : Fin 2 → Plane := fun j => poleSquare b (poleSlot b, level (out j)) with hz
  have hPa : ∀ j, B.poleRay j (a j) = z j := hPa'
  have hpushray : ∀ j, ∀ ρ ∈ Icc 0 R,
      K.collar.push (W.rayCurve lineAngles j ρ) = Y.capDraw b (B.poleRay j ρ) := fun j ρ hρ => by
    rw [hray j ρ hρ, K.push_capPolarMap hδ b (hχmem j ρ hρ)]
    simp [CapBand.poleRay, IntervalCut.capDraw, hB, hχ]
  have hslot : ∀ j, (poleSlot b, level (out j)) ∈ unitSquare := fun j => by
    refine ⟨?_, ?_⟩
    · cases b <;> norm_num [poleSlot]
    · cases out j <;> simp [level]
  have hUn : ∀ q ∈ unitSquare, capPlane ε b ∈ 𝓝 (poleSquare b q) := fun q hq => by
    obtain ⟨h1, h2⟩ := poleSquare_inside b hq
    exact capPlane_mem_nhds h1 (lt_trans (by linarith) h2)
  have hUsq : MapsTo (poleSquare b) unitSquare (capPlane ε b) := fun q hq =>
    mem_of_mem_nhds (hUn q hq)
  have hdraw := Y.isDrawingMap_capDraw hε b
  have hbd : ∀ j, W.rayCurve lineAngles j (a j) ∈ (𝓡∂ 2).boundary Y.sheet.carrier := fun j => by
    have hj := hχmem j _ (Ioo_subset_Icc_self (ha j))
    rw [hray j _ (Ioo_subset_Icc_self (ha j))]
    exact (Y.capPolarMap_mem_boundary_iff hε b
      ⟨⟨le_rfl, one_pos⟩, by linarith [hj.1], by linarith [hj.2]⟩).2 rfl
  -- the part
  set T := legTime b with hTdef
  have hT := CapBand.legTime_mem b
  set part := Y.poleLocalPart hε hr B with hpart
  have hLeg : ∀ e : part.Inner, part.IsLeg β e := fun _ => ⟨(), rfl, rfl⟩
  have himage := K.image_poleLocalPart hε hr hδ b
  have hqφ := K.point_pole_eq hδ b
  have hcore : ∀ s ∈ Icc (0 : ℝ) 1, Y.capDraw b (B.legCurve s) =
      K.collar.point (s * T) (K.bottom b (π / 2)) := fun s hs =>
    K.capDraw_legPoint hδ b (CapBand.mul_legTime_mem (b := b) hs).2
  have hdepth : ∀ t ∈ Icc (0 : ℝ) T,
      K.collar.depth (K.collar.point t (K.bottom b (π / 2))) = t ∧
        K.collar.proj (K.collar.point t (K.bottom b (π / 2))) = Y.sheet.bdryPt β := fun t ht =>
    ⟨K.collar.depth_point ht.1 (by linarith [ht.2, hT.2]) _,
      (K.collar.proj_point _ _).trans hqφ⟩
  have hmod := Y.pole_modules b
  refine ⟨W, {
    a := a
    pt := fun j => Y.capDraw b (z j)
    vec := fun j => drawDeriv (Y.capDraw b) (capPlane ε b) (z j) !₂[0, side b * poleSide j]
    out := out
    col := col
    part := part
    a_mem := ha
    pt_eq := fun j => ((hpushray j _ (Ioo_subset_Icc_self (ha j))).trans
      (congrArg _ (hPa j))).symm
    vec_eq := ?_
    col_interior := fun j hj => absurd (hbd j) hj
    col_boundary := ?_
    out_boundary := ?_
    image_subset := ?_
    meet := ?_
    covered := ?_
    shapes := fun d => ⟨?_, ?_, rfl⟩
    top_slot := ?_
    top_inner := ?_
    bottom_slot := ?_
    line_bottom := fun d _ => ⟨jB, rfl, hbd jB⟩
    free := ?_
    inner := fun e => Or.inr (Or.inl ⟨β, hLeg e, ?_, fun s hs => ?_⟩)
    crosses := fun d _ => ⟨poleSlot b, by cases b <;> norm_num [poleSlot],
      K.crosses_poleSquare hr hδ b, fun y hy => absurd hy (by simp [part, IntervalCut.poleLocalPart,
        IntervalCut.polePart, PlanePart.toLocalPart])⟩
    deeper := fun d hd => absurd (Or.inr ⟨β, rfl⟩) hd
    collar := ?_
    bulk_at := fun b' d h => by rcases h with h | h <;> exact absurd h (by
      simp [part, IntervalCut.poleLocalPart, IntervalCut.polePart, PlanePart.toLocalPart])
    bulkField := fun b' hb => hb.elim
    pair := fun b' hb => hb.elim
    boundaryField_at := fun b' d h => by
      obtain rfl : β = b' := CouponKind.boundaryField.inj h
      rfl
    boundaryField := fun b' hb => by
      obtain rfl := Y.sheet.bdryPt_injective hb
      exact ⟨(), rfl, fun _ _ => rfl⟩
    fills := fun d => K.fills_poleSquare hr hδ b hε hG hGcap }, hcen, hWsub, hS, hbd, ?_,
    fun _ => rfl, fun _ => rfl, fun _ s hs => hcore s hs, himage⟩
  · -- the velocities of the moved rays
    intro j
    obtain ⟨w, hw, hd⟩ := B.exists_velocity hr j (hang j)
    refine ⟨w, hw, (hdraw.mfderivWithin_eq_of_eventually (ha j)
      (B.contDiff_poleRay hr j).contDiffOn ((hPa j).symm ▸ hUn _ (hslot j))
      (mem_of_superset (Icc_mem_nhds (ha j).1 (ha j).2) fun ρ hρ => hpushray j ρ hρ)).trans ?_⟩
    rw [hPa j, hd.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc W.radius_pos _ (Ioo_subset_Icc_self (ha j))), map_smul]
  · -- the modules
    intro j y hy
    rw [hray j _ (Ioo_subset_Icc_self (ha j))] at hy
    obtain ⟨hN, hM⟩ := Y.segmentLabel_capPolarMap hf b
      (hχmem j _ (Ioo_subset_Icc_self (ha j))) y hy
    rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
    · rw [hM (by simp [hχ, poleSide]; linarith [(ha 0).1])]
      simp [hcol, poleColour]
    · rw [hN (by simp [hχ, poleSide]; linarith [(ha 1).1])]
      simp [hcol, poleColour]
  · -- the directions along the boundary
    intro j _ v hv
    rw [← map_smul, show ((if out j then (1 : ℝ) else -1) • (!₂[0, side b * poleSide j] : Plane)) =
      !₂[0, -1] by
        cases b <;> fin_cases j <;> ext i <;> fin_cases i <;> simp [poleSide, hout, turnBase, side]]
    exact K.positive_of_depth_neg hr hδ b hε (hslot j).2 v hv
  · -- the region
    rw [himage]
    rintro _ (⟨q, hq, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact K.poleSquare_subset hr hδ b hq
    · refine Or.inr ⟨(hdepth t ht).1.trans_lt (ht.2.trans_lt hT.2), ?_⟩
      rw [(hdepth t ht).2, ← hcen]
      exact hWsub (W.openPart_subset_carrier W.centrePt_mem_openPart)
  · -- where the moved set meets the piece
    intro y hy hyi
    rw [himage] at hyi
    rcases hyi with ⟨q, hq, he⟩ | ⟨t, ht, he⟩
    swap
    · have h1 : 1 ≤ K.collar.depth (K.collar.push y) :=
        K.collar.range_push.le (mem_range_self y)
      rw [← he, (hdepth t ht).1] at h1
      linarith [ht.2, hT.2]
    obtain ⟨φ, hφ, hyφ, hmem⟩ := K.exists_of_push_mem_poleSquare hr hδ b hε hGcap hy hq he
    obtain ⟨hφ1, hφ0⟩ := hconv φ hφ hmem
    rcases lt_trichotomy φ (π / 2) with hlt | rfl | hlt
    · refine Or.inr ⟨1, π / 2 - φ, ⟨by linarith, by linarith⟩, ?_⟩
      rw [hray 1 _ ⟨by linarith, by linarith [(ha 1).2]⟩, hyφ]
      simp [hχ, poleSide]
    · refine Or.inl ?_
      rw [hyφ, hqpt]
      simp [IntervalCut.capPolarMap, capPolar]
    · refine Or.inr ⟨0, φ - π / 2, ⟨by linarith, by linarith⟩, ?_⟩
      rw [hray 0 _ ⟨by linarith, by linarith [(ha 0).2]⟩, hyφ]
      simp [hχ, poleSide]
  · -- the rays are covered
    intro j ρ hρ
    obtain ⟨p, hp, he⟩ := hcov j ρ hρ
    exact Or.inl ⟨(), p, hp, (congrArg (Y.capDraw b) he).trans
      (hpushray j ρ ⟨hρ.1, hρ.2.trans (ha j).2.le⟩).symm⟩
  · cases b <;> simp [hcol, hmod.1, part, IntervalCut.poleLocalPart, IntervalCut.polePart,
      poleColour, poleBottomSlot, PlanePart.toLocalPart, CouponKind.bottom]
  · cases b <;> simp [hcol, hmod.2, part, IntervalCut.poleLocalPart, IntervalCut.polePart,
      poleColour, poleTopSlot, PlanePart.toLocalPart, CouponKind.top]
  · intro d i j hi
    change ([Sum.inr jT] : List (Unit ⊕ Fin 2))[i]? = some (Sum.inr j) at hi
    rcases i with _ | i <;> simp at hi
    rw [← hi]
    exact ⟨⟨fun h => h.elim, fun h => absurd (hbd jT) h⟩, by
      simp [part, IntervalCut.poleLocalPart, IntervalCut.polePart, PlanePart.toLocalPart]⟩
  · intro d i e hi
    change ([Sum.inr jT] : List (Unit ⊕ Fin 2))[i]? = some (Sum.inl e) at hi
    rcases i with _ | i
    · exact nomatch Option.some.inj hi
    · simp at hi
  · intro j hj
    have hjB' : j = jB := (htwo j).resolve_left fun h => by
      rw [h, houtT] at hj
      exact Bool.noConfusion hj
    rw [hjB']
    exact ⟨(), fun _ => ⟨Or.inr ⟨_, rfl⟩, rfl⟩, fun h => absurd (hbd jB) h⟩
  · intro e f'
    cases f'
    · exact iff_of_true (fun d h => nomatch List.mem_singleton.1 h)
        ⟨rfl, Or.inr ⟨β, hLeg e⟩⟩
    · exact iff_of_false (fun h => h () (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
        fun h => by simp at h
  · show Y.capDraw b (B.legCurve 0) = _
    rw [hcore 0 ⟨le_rfl, zero_le_one⟩, zero_mul, hqφ]
  · show K.collar.depth (Y.capDraw b (B.legCurve s)) < 1 ∧
      K.collar.proj (Y.capDraw b (B.legCurve s)) = _ ∧ (0 < s → Y.capDraw b (B.legCurve s) ∈ _)
    rw [hcore s hs]
    have hI := (CapBand.mul_legTime_mem (b := b) hs).1
    refine ⟨(hdepth _ hI).1.trans_lt (hI.2.trans_lt hT.2), (hdepth _ hI).2, fun hs0 => ?_⟩
    rw [← ModelWithCorners.compl_boundary]
    intro hb
    have h0 := (K.collar.isCollar.1.eq_zero_iff _).2 hb
    rw [(hdepth _ hI).1] at h0
    exact (mul_pos hs0 (show 0 < T by linarith [hT.1])).ne' h0
  · -- the line of the collar over the pole
    intro b' hb' x hx
    obtain rfl := Y.sheet.bdryPt_injective hb'
    obtain ⟨t, ht, m, rfl⟩ := K.collar.exists_point_eq one_lt_two hx.1
    have hm : m = K.bottom b (π / 2) := by
      have := hx.2
      rw [K.collar.proj_point, ← hqφ] at this
      exact (K.collar.point_injective le_rfl le_rfl this).2
    subst hm
    by_cases h : t ≤ T
    · have hs : t / T ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 (by linarith [hT.1]),
        (div_le_one (by linarith [hT.1])).2 h⟩
      exact Or.inl ⟨(), hLeg _, t / T, hs,
        (hcore _ hs).trans (by rw [div_mul_cancel₀ _ (show T ≠ 0 by linarith [hT.1])])⟩
    · refine Or.inr ⟨(), rfl, ?_⟩
      obtain ⟨p, hp, he⟩ := B.legPoint_tail hr (t := t) ⟨(not_le.1 h).le, ht.2⟩
      exact ⟨p, hp, (congrArg (Y.capDraw b) he).trans (K.capDraw_legPoint hδ b ⟨ht.1, ht.2⟩)⟩
  · intro b' e he hneg
    obtain ⟨d, hd, -⟩ := he
    obtain rfl : β = b' := CouponKind.boundaryField.inj hd
    exact absurd (Y.bdry_new b).2 hneg

end IntervalCut.CapCollar

end DefectTQFT.FRS

end
