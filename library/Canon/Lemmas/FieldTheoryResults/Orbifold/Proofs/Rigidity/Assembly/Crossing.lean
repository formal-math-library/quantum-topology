/-
A ribbon of a graph of dual shape leaves the tetrahedron of a coupon once.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Assembly.Legs
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Germs.Column

/-!
# Crossings of the ribbons of a graph of dual shape

From a coupon the coordinate opposite to the face of a leg falls along the ribbon while the ribbon
is in the tetrahedron, so the ribbon is there for one interval of the parameter.  At a free face
this is all of the ribbon; otherwise the ribbon leaves through the face at one parameter into the
tetrahedron on the other side and stays in it.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.exists_eq_Icc_of_deriv_neg`: one interval.
* `FieldTheoryResults.Orbifold.Rigidity.exists_crossing`: the crossing of a face between two tetrahedra.
* `FieldTheoryResults.Orbifold.Rigidity.freeLeg_mem`: the ribbon to a free face.
-/

open Set Function Filter CategoryTheory MonoidalCategory
open scoped Manifold Topology
open BordismB DGGPR DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SpecialOrbifoldDatum RibbonGraphB
  FieldTheoryResults.Orbifold.Germs AbstractSimplicialComplex

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold.Rigidity

/-- A closed set of parameters from `0` on which a nonnegative function has negative derivative
and which is a neighbourhood of its points at which the function is positive is one interval. -/
theorem exists_eq_Icc_of_deriv_neg {A : Set ℝ} {l : ℝ → ℝ} {b : ℝ} (hA : IsClosed A)
    (hsub : A ⊆ Icc 0 b) (h0 : 0 ∈ A) (hnn : ∀ v ∈ A, 0 ≤ l v)
    (hd : ∀ v ∈ A, ∃ D < 0, HasDerivWithinAt l D A v) (hacc : ∀ v ∈ A, l v = 0 → AccPt v (𝓟 A))
    (hin : ∀ v ∈ A, 0 < l v → A ∈ 𝓝[Icc 0 b] v) :
    ∃ v ∈ Icc 0 b, A = Icc 0 v ∧ StrictAntiOn l A ∧ (v < b → l v = 0) := by
  -- at a zero the set lies on the left
  have hleft : ∀ z ∈ A, l z = 0 → ∀ᶠ x in 𝓝 z, x ∈ A → x ≤ z := by
    intro z hz hlz
    obtain ⟨D, hD, hzd⟩ := hd z hz
    have hs := (hasDerivWithinAt_iff_tendsto_slope.1 hzd).eventually_lt_const hD
    filter_upwards [eventually_nhdsWithin_iff.1 hs] with x hx hxA
    by_contra hlt
    rw [not_le] at hlt
    have h1 : slope l z x < 0 := hx ⟨hxA, hlt.ne'⟩
    rw [slope_def_field, hlz, sub_zero] at h1
    have h2 : l x / (x - z) * (x - z) = l x := div_mul_cancel₀ _ (sub_pos.2 hlt).ne'
    nlinarith [hnn x hxA, mul_neg_of_neg_of_pos h1 (sub_pos.2 hlt)]
  have hfill : ∀ c ∈ A, Icc 0 c ⊆ A := by
    intro c hc x hx
    by_contra hxA
    obtain ⟨a, ⟨haA, hxa, hac⟩, hmin⟩ := (isCompact_Icc.inter_left hA).exists_isLeast
      (⟨c, hc, hx.2, le_rfl⟩ : (A ∩ Icc x c).Nonempty)
    have hlt : x < a := lt_of_le_of_ne hxa fun e => hxA (e ▸ haA)
    have hgap : ∀ y ∈ A, x ≤ y → a ≤ y := fun y hy hxy => by
      rcases le_total y c with h | h
      exacts [hmin ⟨hy, hxy, h⟩, hac.trans h]
    rcases (hnn a haA).lt_or_eq with hpos | hzero
    · obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhdsWithin_iff.1 (hin a haA hpos)
      have hy : max x (a - ε / 2) < a := max_lt hlt (by linarith)
      refine (hgap _ (hεA ⟨?_, ?_⟩) (le_max_left _ _)).not_gt hy
      · rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith)]
        linarith [le_max_right x (a - ε / 2)]
      · exact ⟨hx.1.trans (le_max_left _ _), hy.le.trans (hsub haA).2⟩
    · obtain ⟨y, ⟨⟨hy1, hy2⟩, hyA⟩, hne⟩ :=
        accPt_iff_nhds.1 (hacc a haA hzero.symm) _
          (inter_mem (hleft a haA hzero.symm) (Ioi_mem_nhds hlt))
      exact hne (le_antisymm (hy1 hyA) (hgap y hyA (le_of_lt hy2)))
  have hbdd : BddAbove A := ⟨b, fun x hx => (hsub hx).2⟩
  have hsup := hA.csSup_mem ⟨0, h0⟩ hbdd
  have hI : A = Icc 0 (sSup A) :=
    Subset.antisymm (fun x hx => ⟨(hsub hx).1, le_csSup hbdd hx⟩) (hfill _ hsup)
  refine ⟨_, hsub hsup, hI, ?_, fun hlt => ?_⟩
  · choose! D hD hDd using hd
    rw [hI]
    refine strictAntiOn_of_hasDerivWithinAt_neg (f' := D) (convex_Icc _ _)
      (fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_
    · rw [← hI] at hx ⊢
      exact (hDd x hx).continuousWithinAt
    · exact (hI ▸ hDd x (hI ▸ interior_subset hx)).mono interior_subset
    · exact hD x (hI ▸ interior_subset hx)
  · by_contra hne
    have hpos : 0 < l (sSup A) := lt_of_le_of_ne (hnn _ hsup) (Ne.symm hne)
    obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhdsWithin_iff.1 (hin _ hsup hpos)
    have hy : sSup A < min b (sSup A + ε / 2) := lt_min hlt (by linarith)
    refine (le_csSup hbdd (hεA ⟨?_, ?_⟩)).not_gt hy
    · rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith [min_le_right b (sSup A + ε / 2)]
    · exact ⟨(hsub hsup).1.trans hy.le, min_le_left _ _⟩

variable {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W}
  {ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
  {couponAt : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}

/-- The point at the distance `v` from an end of a ribbon. -/
def legPos (G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W)
    (b : Fin G.diagram.graph.ribbons × Bool) (v : ℝ) : ℝ × ℝ × ℝ :=
  G.diagram.strand b.1 (before b.2 v)

/-- The distances from an end at which a ribbon is in a tetrahedron. -/
def legTimes (t : BordismTriangulation W τ τ')
    (G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W) (h : G.nhd.Nonempty)
    (b : Fin G.diagram.graph.ribbons × Bool) (s : t.toTriangulation.Simplex 3) : Set ℝ :=
  {v | v ∈ Icc (0 : ℝ) 1 ∧ legPos G b v ∈ openCube ∧
    G.chart h (legPos G b v) ∈ t.toTriangulation.simplex s.1}

omit [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- The distance from an end is its own inverse. -/
theorem before_not (e : Bool) (v : ℝ) : before (!e) (1 - v) = before e v := by
  cases e <;> simp [before_eq, level, outward]

/-- The point moves continuously with the distance. -/
theorem continuous_legPos (b : Fin G.diagram.graph.ribbons × Bool) : Continuous (legPos G b) :=
  (G.diagram.strand_contDiff b.1).continuous.comp
    (continuous_iff_continuousAt.2 fun v => (hasDerivAt_before b.2 v).continuousAt)

/-- At a coupon the end of a leg is a point of the coupon. -/
theorem legPos_zero_mem {c : Fin G.diagram.graph.coupons} {top : Bool}
    {b : Fin G.diagram.graph.ribbons × Bool} (hb : b ∈ G.diagram.graph.legs c top) :
    ∃ q ∈ unitSquare, legPos G b 0 = G.diagram.plaque c q := by
  obtain ⟨xs, -, hxs, hF⟩ := G.diagram.legs_attached c top
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hb
  have hn' : n < xs.length := hF.length_eq ▸ hn
  have hl := hF.get hn hn'
  refine ⟨(xs[n], level top), ⟨Ioo_subset_Icc_self (hxs _ (List.getElem_mem hn')), ?_⟩, ?_⟩
  · cases top <;> simp [level]
  · rw [legPos, before_zero]
    exact hl.1

/-- The points of a ribbon between coupons or short of a free end are in the open cube. -/
theorem legPos_mem_openCube {c : Fin G.diagram.graph.coupons} {top : Bool}
    {b : Fin G.diagram.graph.ribbons × Bool} (hb : b ∈ G.diagram.graph.legs c top) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) (h1 : v = 1 → ¬G.diagram.graph.IsFree (b.1, !b.2)) :
    legPos G b v ∈ openCube := by
  refine G.diagram.strand_mem_openCube _ _ (before_mem hv) fun e he heq => ?_
  by_cases hee : e = b.2
  · exact (hee ▸ he).2 c top hb
  · obtain rfl : e = !b.2 := Bool.eq_not.2 hee
    refine h1 ?_ he
    rw [before_eq] at heq
    revert heq
    cases b.2 <;> simp [level, outward]
    intro heq
    linarith

/-- The signs of a leg at a base of a coupon: that of the tetrahedron at the face of the leg and
that of the direction of the leg. -/
theorem outward_base {s : t.toTriangulation.Simplex 3} (hG : IsDualShape t G ribbonAt couponAt)
    {c : Fin G.diagram.graph.coupons} (hc : couponAt c = s) {top : Bool}
    {b : Fin G.diagram.graph.ribbons × Bool} (hb : b ∈ G.diagram.graph.legs c top) {i : Fin 4}
    (hi : s.face i = ribbonAt b.1) :
    ((t.sign s : ℤ) : ℝ) * (-1) ^ (i : ℕ) = -outward top ∧
      outward (G.diagram.graph.dir b.1) * outward top = -outward b.2 := by
  obtain ⟨hm, hu⟩ := hG.legs c top
  refine ⟨?_, ?_⟩
  · have hmem := List.mem_map_of_mem (f := fun b => ribbonAt b.1) hb
    rw [hm, List.mem_map] at hmem
    obtain ⟨j, hj, hji⟩ := hmem
    obtain rfl : j = i := s.face_injective (by rw [hi, ← hc]; exact hji)
    rw [hc] at hj
    rcases Int.units_eq_one_or (t.sign s) with hs | hs <;> cases top <;>
      simp [legFaces, hs] at hj <;> rcases hj with rfl | rfl <;> norm_num [hs, outward]
  · have := outward_sense G.diagram.graph b top
    rw [hu b hb] at this
    revert this
    cases b.2 <;> cases top <;> cases G.diagram.graph.dir b.1 <;> norm_num [outward]

section Times

variable (hG : IsDualShape t G ribbonAt couponAt) (h : G.nhd.Nonempty)
  {c : Fin G.diagram.graph.coupons} {top : Bool} {b : Fin G.diagram.graph.ribbons × Bool}
  (hb : b ∈ G.diagram.graph.legs c top) {i : Fin 4} (hi : (couponAt c).face i = ribbonAt b.1)
include hG hb hi

/-- Along a leg the coordinate opposite to its face falls, and the parameters in the tetrahedron
accumulate at each of them. -/
theorem exists_deriv_legTimes {v : ℝ} (hv : v ∈ legTimes t G h b (couponAt c)) :
    (∃ d < 0, HasDerivWithinAt (fun v => D.localCoord t G h (couponAt c) i (legPos G b v)) d
      (legTimes t G h b (couponAt c)) v) ∧
    AccPt v (𝓟 (legTimes t G h b (couponAt c))) := by
  obtain ⟨hv01, hvc, hvs⟩ := hv
  have hu := before_mem (e := b.2) hv01
  have hd := hasDerivWithinAt_localCoord h b.1 (couponAt c) i hu hvc hvs
  have ht := (hG.strand h b.1 (couponAt c) i hi _ ⟨hu, hvc, hvs⟩).1.2.2
  have hacc := accPt_parameters_of_deriv hG h b.1 hi hu hvc hvs
  rw [(hd.mono fun w hw => hw.2.2).derivWithin (uniqueDiffWithinAt_iff_accPt.2 hacc)] at ht
  refine ⟨⟨_, ?_, hd.comp v (hasDerivAt_before b.2 v).hasDerivWithinAt fun w hw => hw.2.2⟩, ?_⟩
  · obtain ⟨e₁, e₂⟩ := outward_base hG rfl hb hi
    rw [e₁] at ht
    have e3 : -outward top * outward (G.diagram.graph.dir b.1) = outward b.2 := by linarith
    rw [← mul_assoc, e3] at ht
    linarith
  · rw [accPt_iff_nhds] at hacc ⊢
    intro V hV
    have hc' : Continuous fun u => -toEnd b.2 u := by
      unfold toEnd; fun_prop
    have hinv : ∀ w, -toEnd b.2 (before b.2 w) = w := fun w => by
      rw [before, toEnd_fromEnd, neg_neg]
    have hV' : (fun u => -toEnd b.2 u) ⁻¹' V ∈ 𝓝 (before b.2 v) :=
      hc'.continuousAt.preimage_mem_nhds (by simpa only [hinv] using hV)
    obtain ⟨u, ⟨huV, hu01, huc, hus⟩, hne⟩ := hacc _ hV'
    refine ⟨-toEnd b.2 u, ⟨huV, ?_, ?_, ?_⟩, fun e => hne ?_⟩
    · revert hu01
      simp only [mem_Icc, toEnd]
      cases b.2 <;> simp [level, outward]
      intro h1 h2
      exact ⟨by linarith, by linarith⟩
    · rw [legPos, before_toEnd]
      exact huc
    · rw [legPos, before_toEnd]
      exact hus
    · rw [← e, before_toEnd]

omit hb in
/-- Where all coordinates of the tetrahedron are positive on a leg, the parameters in it form a
neighbourhood. -/
theorem legTimes_mem_nhdsWithin {v : ℝ} (hv : v ∈ legTimes t G h b (couponAt c))
    (hpos : 0 < D.localCoord t G h (couponAt c) i (legPos G b v)) :
    legTimes t G h b (couponAt c) ∈ 𝓝[Icc 0 1] v := by
  obtain ⟨hv01, hvc, hvs⟩ := hv
  have hu := before_mem (e := b.2) hv01
  have hall : ∀ a ∈ (couponAt c).1,
      0 < coordinates t.toTriangulation (G.chart h (legPos G b v)) a := by
    intro a ha
    by_cases hai : a = (couponAt c).vertex i
    · exact hai ▸ hpos
    · refine (hG.inStar h b.1 _ hu hvc).1 a ?_
      rw [← hi]
      exact Finset.mem_erase.2 ⟨hai, ha⟩
  have hnb := simplex_mem_nhds (I := 𝓡∂ (2 + 1)) t.isOfClass (couponAt c).2.1
    (by rw [(couponAt c).2.2]; simp) hvs hall
  have hc1 : ContinuousAt (legPos G b) v := (continuous_legPos b).continuousAt
  have hc2 : ContinuousAt (fun w => G.chart h (legPos G b w)) v :=
    (G.mdifferentiableAt_chart h (strand_mem_nhd G b.1 hu hvc)).continuousAt.comp_of_eq hc1 rfl
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hc1.preimage_mem_nhds (isOpen_openCube.mem_nhds hvc)),
    mem_nhdsWithin_of_mem_nhds (hc2.preimage_mem_nhds hnb)] with w h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- Up to a parameter before which the leg is in the open cube the parameters in the tetrahedron
are one interval from the coupon. -/
theorem exists_legTimes_eq {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1)
    (hcube : ∀ v ∈ Icc 0 r, legPos G b v ∈ openCube) :
    ∃ v ∈ Ioc 0 r, legTimes t G h b (couponAt c) ∩ Icc 0 r = Icc 0 v ∧
      StrictAntiOn (fun w => D.localCoord t G h (couponAt c) i (legPos G b w)) (Icc 0 v) ∧
      (v < r → D.localCoord t G h (couponAt c) i (legPos G b v) = 0) ∧
      (∀ w ∈ Icc 0 v, 0 ≤ D.localCoord t G h (couponAt c) i (legPos G b w)) := by
  have hsub : Icc 0 r ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hr.2
  have hcont : ContinuousOn (fun w => G.chart h (legPos G b w)) (Icc 0 r) := fun w hw => by
    have h1 := (G.mdifferentiableAt_chart h
      (strand_mem_nhd G b.1 (before_mem (hsub hw)) (hcube w hw))).continuousAt
    exact (ContinuousAt.comp_of_eq h1 (continuous_legPos b).continuousAt rfl :
      ContinuousAt (fun w => G.chart h (legPos G b w)) w).continuousWithinAt
  have hA : IsClosed (legTimes t G h b (couponAt c) ∩ Icc 0 r) := by
    have e : legTimes t G h b (couponAt c) ∩ Icc 0 r =
        Icc 0 r ∩ (fun w => G.chart h (legPos G b w)) ⁻¹'
          t.toTriangulation.simplex (couponAt c).1 :=
      Set.ext fun w => ⟨fun hw => ⟨hw.2, hw.1.2.2⟩, fun hw =>
        ⟨⟨hsub hw.1, hcube w hw.1, hw.2⟩, hw.1⟩⟩
    rw [e]
    refine hcont.preimage_isClosed_of_isClosed isClosed_Icc ?_
    rw [show t.toTriangulation.simplex (couponAt c).1 = coordinates t.toTriangulation ⁻¹'
      closedFace (couponAt c).1 from Set.ext fun _ => mem_simplex_iff]
    exact (isClosed_closedFace _).preimage continuous_coordinates
  obtain ⟨q, hq, hq0⟩ := legPos_zero_mem hb
  have hac := hG.across h c q hq
  have hcm : 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ r := ⟨le_rfl, hr.1.le⟩
  have hstar := (hG.inStar h b.1 _ (before_mem (e := b.2) ⟨le_rfl, zero_le_one⟩)
    (hcube 0 hcm))
  have h00 : (0 : ℝ) ∈ legTimes t G h b (couponAt c) := by
    refine ⟨⟨le_rfl, zero_le_one⟩, hcube 0 hcm, ?_⟩
    obtain ⟨s', hs', hx'⟩ := hstar.2
    have hall : ∀ a ∈ (couponAt c).1,
        0 < coordinates t.toTriangulation (G.chart h (legPos G b 0)) a := fun a ha => by
      obtain ⟨j, rfl⟩ : ∃ j, (couponAt c).vertex j = a := by
        simpa [← Set.mem_range, TriangulationB.Simplex.vertex] using ha
      rw [hq0]
      exact hac.1 j
    rwa [show (couponAt c).1 = s'.1 from Finset.eq_of_subset_of_card_le
      (fun a ha => by
        by_contra has
        exact (hall a ha).ne' ((mem_simplex_iff.1 hx').2 a has))
      (by rw [(couponAt c).2.2, s'.2.2])]
  obtain ⟨v, hv, hI, hanti, hzero⟩ := exists_eq_Icc_of_deriv_neg
    (l := fun w => D.localCoord t G h (couponAt c) i (legPos G b w)) hA
    inter_subset_right ⟨h00, hcm⟩
    (fun w hw => ((mem_simplex_iff.1 hw.1.2.2).1.1 _))
    (fun w hw => by
      obtain ⟨d, hd, hd'⟩ := (exists_deriv_legTimes hG h hb hi hw.1).1
      exact ⟨d, hd, hd'.mono inter_subset_left⟩)
    (fun w hw hl => by
      -- at a zero the parameters lie on the left
      obtain ⟨⟨d, hd, hd'⟩, key⟩ := exists_deriv_legTimes hG h hb hi hw.1
      rw [accPt_iff_nhds] at key ⊢
      intro V hV
      have hs := (hasDerivWithinAt_iff_tendsto_slope.1 hd').eventually_lt_const hd
      obtain ⟨y, ⟨⟨hy1, hy2⟩, hy3⟩, hne⟩ :=
        key _ (inter_mem hV (eventually_nhdsWithin_iff.1 hs))
      refine ⟨y, ⟨hy1, hy3, hy3.1.1, le_trans (le_of_not_gt fun hlt => ?_) hw.2.2⟩, hne⟩
      have h1 : slope (fun w => D.localCoord t G h (couponAt c) i (legPos G b w)) w y < 0 :=
        hy2 ⟨hy3, hne⟩
      rw [slope_def_field] at h1
      simp only [hl, sub_zero] at h1
      have h2 := mul_neg_of_neg_of_pos h1 (sub_pos.2 hlt)
      rw [div_mul_cancel₀ _ (sub_pos.2 hlt).ne'] at h2
      exact h2.not_ge ((mem_simplex_iff.1 hy3.2.2).1.1 _))
    (fun w hw hl => by
      have := nhdsWithin_mono w hsub (legTimes_mem_nhdsWithin hG h hi hw.1 hl)
      exact inter_mem this self_mem_nhdsWithin)
  refine ⟨v, ⟨?_, hv.2⟩, hI, hI ▸ hanti, hzero, fun w hw => ?_⟩
  · refine lt_of_le_of_ne hv.1 fun e => ?_
    have := hzero (e ▸ hr.1)
    rw [← e] at this
    simp only [hq0] at this
    exact (hac.1 i).ne' this
  · rw [← hI] at hw
    exact (mem_simplex_iff.1 hw.1.2.2).1.1 _

end Times

/-- A tetrahedron through the triangle of a face is that of the face or of its mate. -/
theorem eq_or_eq_of_subset (a : Fin (orbifoldSystem t).card × Fin 4)
    {s : t.toTriangulation.Simplex 3} (hs : (triangleAt a).1 ⊆ s.1) :
    s = orbifoldTet t a.1 ∨ ∃ b, (orbifoldSystem t).mate a = some b ∧ s = orbifoldTet t b.1 := by
  obtain ⟨i, hi⟩ := TriangulationB.Simplex.exists_face_eq hs
  have e : triangleAt a = triangleAt ((orbifoldTet t).symm s, i.rev) := by
    simp [triangleAt] at hi ⊢
    exact hi.symm
  rcases (triangle_eq_iff _ _).1 e with h | h
  · left
    rw [h]
    simp
  · exact Or.inr ⟨_, h, by simp⟩

/-- A point of the tetrahedron of a face lies in that of its mate when its coordinate opposite to
the face is zero, and only then. -/
theorem mem_mate_iff {a a' : Fin (orbifoldSystem t).card × Fin 4}
    (ha : (orbifoldSystem t).mate a = some a') {x : W.carrier}
    (hx : x ∈ t.toTriangulation.simplex (orbifoldTet t a.1).1) :
    x ∈ t.toTriangulation.simplex (orbifoldTet t a'.1).1 ↔
      coordinates t.toTriangulation x ((orbifoldTet t a.1).vertex a.2.rev) = 0 := by
  obtain ⟨hne, heq⟩ := (mate_orbifoldSystem t a a').1 ha
  have hx' := mem_simplex_iff.1 hx
  constructor
  · intro h'
    refine (mem_simplex_iff.1 h').2 _ fun hmem => hne (Subtype.ext ?_)
    refine (Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_).symm
    · by_cases hz' : z = (orbifoldTet t a.1).vertex a.2.rev
      · exact hz' ▸ hmem
      · have hm : z ∈ ((orbifoldTet t a.1).face a.2.rev).1 := Finset.mem_erase.2 ⟨hz', hz⟩
        rw [← heq] at hm
        exact Finset.mem_of_mem_erase hm
    · rw [(orbifoldTet t a.1).2.2, (orbifoldTet t a'.1).2.2]
  · refine fun h0 => mem_simplex_iff.2 ⟨hx'.1, fun z hz => ?_⟩
    by_cases hza : z ∈ (orbifoldTet t a.1).1
    · by_cases hz' : z = (orbifoldTet t a.1).vertex a.2.rev
      · exact hz' ▸ h0
      · have hm : z ∈ ((orbifoldTet t a.1).face a.2.rev).1 := Finset.mem_erase.2 ⟨hz', hza⟩
        rw [← heq] at hm
        exact absurd (Finset.mem_of_mem_erase hm) hz
    · exact hx'.2 z hza

/-- **The crossing.**  The ribbon from the coupon of a face to that of its mate is in the first
tetrahedron up to one parameter and in the second one from it on, and there it is in the face. -/
theorem exists_crossing (hG : IsDualShape t G ribbonAt couponAt) (h : G.nhd.Nonempty)
    {a a' : Fin (orbifoldSystem t).card × Fin 4} (ha : (orbifoldSystem t).mate a = some a')
    {c c' : Fin G.diagram.graph.coupons} (hc : couponAt c = orbifoldTet t a.1)
    (hc' : couponAt c' = orbifoldTet t a'.1) :
    let b := (ribbonAt.symm (triangleAt a),
      G.diagram.graph.dir (ribbonAt.symm (triangleAt a)) == !(orbifoldSystem t).outgoing a)
    let l := fun v => D.localCoord t G h (orbifoldTet t a.1) a.2.rev (legPos G b v)
    (b.1, !b.2) ∈ G.diagram.graph.legs c' ((orbifoldSystem t).outgoing a') ∧
    ∃ v₀ ∈ Ioo (0 : ℝ) 1, (∀ v ∈ Icc (0 : ℝ) 1, legPos G b v ∈ openCube ∧
      (G.chart h (legPos G b v) ∈ t.toTriangulation.simplex (orbifoldTet t a.1).1 ↔ v ≤ v₀) ∧
      (G.chart h (legPos G b v) ∈ t.toTriangulation.simplex (orbifoldTet t a'.1).1 ↔ v₀ ≤ v)) ∧
      StrictAntiOn l (Icc 0 v₀) ∧ l v₀ = 0 := by
  intro b l
  obtain ⟨hne, -⟩ := (mate_orbifoldSystem t a a').1 ha
  have htri : triangleAt a = triangleAt a' := (triangle_eq_iff a a').2 (Or.inr ha)
  have hb : b ∈ G.diagram.graph.legs c ((orbifoldSystem t).outgoing a) :=
    mem_legs_of_face hG.hasDualLegs hc
  have hb' : (ribbonAt.symm (triangleAt a'),
      G.diagram.graph.dir (ribbonAt.symm (triangleAt a')) == !(orbifoldSystem t).outgoing a') ∈
        G.diagram.graph.legs c' ((orbifoldSystem t).outgoing a') :=
    mem_legs_of_face hG.hasDualLegs hc'
  rw [← htri] at hb'
  have hcc : c ≠ c' := fun e => hne (by rw [← hc', ← e, hc])
  have hend : (G.diagram.graph.dir b.1 == !(orbifoldSystem t).outgoing a') = !b.2 := by
    refine Bool.eq_not.2 fun e => ?_
    refine G.diagram.graph.legs_disjoint c _ c' ((orbifoldSystem t).outgoing a')
      (fun e' => hcc (congrArg Prod.fst e')) hb ?_
    convert hb' using 1
    exact Prod.ext rfl e.symm
  have hfar : (b.1, !b.2) ∈ G.diagram.graph.legs c' ((orbifoldSystem t).outgoing a') := by
    rw [← hend]
    exact hb'
  refine ⟨hfar, ?_⟩
  have hfree : ¬G.diagram.graph.IsFree (b.1, !b.2) := fun hf => hf.2 _ _ hfar
  have hcube : ∀ v ∈ Icc (0 : ℝ) 1, legPos G b v ∈ openCube := fun v hv =>
    legPos_mem_openCube hb hv fun _ => hfree
  have hi : (couponAt c).face a.2.rev = ribbonAt b.1 := by
    rw [hc]
    exact (ribbonAt.apply_symm_apply _).symm
  obtain ⟨v₀, hv₀, hI, hanti, hzero, hnn⟩ :=
    exists_legTimes_eq hG h hb hi ⟨zero_lt_one, le_rfl⟩ hcube
  rw [hc] at hI hanti hzero hnn
  have hmem : ∀ v ∈ Icc (0 : ℝ) 1,
      (G.chart h (legPos G b v) ∈ t.toTriangulation.simplex (orbifoldTet t a.1).1 ↔ v ≤ v₀) :=
    fun v hv => ⟨fun hs => ((Set.ext_iff.1 hI v).1 ⟨⟨hv, hcube v hv, hs⟩, hv⟩).2,
      fun hle => ((Set.ext_iff.1 hI v).2 ⟨hv.1, hle⟩).1.2.2⟩
  -- the far end is in the other tetrahedron alone
  have h1 : v₀ < 1 := by
    refine lt_of_le_of_ne hv₀.2 fun e => ?_
    obtain ⟨q, hq, hq0⟩ := legPos_zero_mem hfar
    have hq1 : legPos G b 1 = G.diagram.plaque c' q := by
      rw [← hq0, legPos, legPos, ← before_not, sub_self]
    have hs := (hmem 1 ⟨zero_le_one, le_rfl⟩).2 e.ge
    have hac := (hG.across h c' q hq).1
    refine hne (Subtype.ext (Finset.eq_of_subset_of_card_le (fun z hz => ?_)
      (by rw [(orbifoldTet t a.1).2.2, (orbifoldTet t a'.1).2.2])))
    obtain ⟨j, rfl⟩ : ∃ j, (orbifoldTet t a'.1).vertex j = z := by
      simpa [← Set.mem_range, TriangulationB.Simplex.vertex] using hz
    by_contra hza
    have := (mem_simplex_iff.1 hs).2 _ hza
    rw [hq1] at this
    exact ((hc' ▸ hac) j).ne' this
  have hl0 : l v₀ = 0 := hzero h1
  refine ⟨v₀, ⟨hv₀.1, h1⟩, fun v hv => ⟨hcube v hv, hmem v hv, ?_, fun hle => ?_⟩, hanti, hl0⟩
  · intro hs'
    by_contra hlt
    rw [not_le] at hlt
    have hsa := (hmem v hv).2 hlt.le
    have h3 := (mem_mate_iff ha hsa).1 hs'
    have h4 := hanti ⟨hv.1, hlt.le⟩ (right_mem_Icc.2 hv₀.1.le) hlt
    change l v₀ < l v at h4
    rw [hl0] at h4
    exact h4.ne' h3
  · rcases hle.lt_or_eq with hlt | rfl
    · obtain ⟨s, hs, hxs⟩ := (hG.inStar h b.1 _ (before_mem hv) (hcube v hv)).2
      rw [Equiv.apply_symm_apply] at hs
      rcases eq_or_eq_of_subset a hs with rfl | ⟨a'', ha'', rfl⟩
      · exact absurd ((hmem v hv).1 hxs) hlt.not_ge
      · rw [ha, Option.some_inj] at ha''
        exact ha'' ▸ hxs
    · exact (mem_mate_iff ha ((hmem v₀ hv).2 le_rfl)).2 hl0

/-- **The ribbon to a free face** stays in the tetrahedron of the face short of its free end and
approaches the face strictly. -/
theorem freeLeg_mem (hG : IsDualShape t G ribbonAt couponAt) (h : G.nhd.Nonempty)
    {a : Fin (orbifoldSystem t).card × Fin 4} (ha : (orbifoldSystem t).mate a = none)
    {c : Fin G.diagram.graph.coupons} (hc : couponAt c = orbifoldTet t a.1) :
    let b := (ribbonAt.symm (triangleAt a),
      G.diagram.graph.dir (ribbonAt.symm (triangleAt a)) == !(orbifoldSystem t).outgoing a)
    let l := fun v => D.localCoord t G h (orbifoldTet t a.1) a.2.rev (legPos G b v)
    ∀ v ∈ Ico (0 : ℝ) 1, legPos G b v ∈ openCube ∧
      G.chart h (legPos G b v) ∈ t.toTriangulation.simplex (orbifoldTet t a.1).1 ∧ 0 < l v ∧
      StrictAntiOn l (Icc 0 v) := by
  intro b l v hv
  have hb : b ∈ G.diagram.graph.legs c ((orbifoldSystem t).outgoing a) :=
    mem_legs_of_face hG.hasDualLegs hc
  obtain ⟨r, hvr, hr1⟩ := exists_between hv.2
  have hr : r ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_lt hv.1 hvr, hr1.le⟩
  have hcube : ∀ w ∈ Icc 0 r, legPos G b w ∈ openCube := fun w hw =>
    legPos_mem_openCube hb ⟨hw.1, hw.2.trans hr.2⟩ fun e => by linarith [hw.2]
  have hi : (couponAt c).face a.2.rev = ribbonAt b.1 := by
    rw [hc]
    exact (ribbonAt.apply_symm_apply _).symm
  obtain ⟨v₀, hv₀, hI, hanti, -, hnn⟩ := exists_legTimes_eq hG h hb hi hr hcube
  rw [hc] at hI hanti hnn
  have hall : ∀ w ∈ Icc 0 r, w ∈ Icc 0 v₀ := fun w hw => by
    refine (Set.ext_iff.1 hI w).1 ⟨⟨⟨hw.1, hw.2.trans hr.2⟩, hcube w hw, ?_⟩, hw⟩
    obtain ⟨s, hs, hxs⟩ :=
      (hG.inStar h b.1 _ (before_mem ⟨hw.1, hw.2.trans hr.2⟩) (hcube w hw)).2
    rw [Equiv.apply_symm_apply] at hs
    rcases eq_or_eq_of_subset a hs with rfl | ⟨a', ha', -⟩
    · exact hxs
    · simp [ha] at ha'
  have hvI := hall v ⟨hv.1, hvr.le⟩
  have hrI := hall r ⟨hr.1.le, le_rfl⟩
  refine ⟨hcube v ⟨hv.1, hvr.le⟩, ((Set.ext_iff.1 hI v).2 hvI).1.2.2, ?_,
    hanti.mono (Icc_subset_Icc_right hvI.2)⟩
  exact lt_of_le_of_lt (hnn r hrI) (hanti hvI hrI hvr)

end FieldTheoryResults.Orbifold.Rigidity

end
