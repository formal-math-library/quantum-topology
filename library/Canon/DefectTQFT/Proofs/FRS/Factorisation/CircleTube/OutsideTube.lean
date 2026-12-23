/-
What the carried filling of the sheet leaves in the new tube outside its ball.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleColumn.Outside
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.BentArc
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CircleFrames
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedSurgerySublink

/-!
# The new tube outside its ball

Outside the ball of radius one the new tube holds of a carried filling of the sheet only the two
axes of the poles, with the lines of the band on them, and next to the axis of the upper pole
the edge at the height `-1/2` of the band.

## Main results

* `DefectTQFT.FRS.carriedOutside_mem_axis`: the figure in the new tube outside the ball.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Real Filter DGGPR BordismB
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {f : ℝ × ℝ × ℝ → X.carrier} {ε : ℝ} {hf : IsCircleCollar X f ε} {D : Double X}

namespace BandLayout

variable (B : BandLayout hf D)

omit [RightRigidCategory C] in
/-- The collar does not push into the band. -/
theorem push_eq_self_of_mem_band {x : X.carrier}
    (h : B.collar.push x ∈ bandSet f B.width (13 / 16)) : B.collar.push x = x := by
  by_cases hx : x ∈ range B.collar.map
  · obtain ⟨p, rfl⟩ := hx
    rw [BoundaryCollar.push, Manifold.collarTwist_apply B.collar.injective] at h
    exact absurd h (disjoint_left.1 B.collar_free (mem_range_self _))
  · rw [BoundaryCollar.push, Manifold.collarTwist_of_notMem_range hx]

omit [RightRigidCategory C] in
/-- What is less deep than the collar twist is off the band. -/
theorem notMem_band_of_depth_lt {x : X.carrier} (hx : B.collar.depth x < 1) :
    x ∉ bandSet f B.width (13 / 16) := fun h => by
  by_cases hr : x ∈ range B.collar.map
  · exact disjoint_left.1 B.collar_free hr h
  · rw [B.collar.depth_of_notMem_range hr] at hx
    norm_num at hx

omit [RightRigidCategory C] in
/-- The old pieces avoid the free band. -/
theorem image_notMem_band (i : B.layout.Site) {x : X.carrier}
    (hx : x ∈ (B.layout.piece i).part.image) : x ∉ bandSet f B.width (13 / 16) := fun hb => by
  rcases (B.layout.piece i).image_subset hx with ⟨u, hu, rfl⟩ | ⟨hd, -⟩
  · exact disjoint_left.1 (B.free i).2.2 hu (B.push_eq_self_of_mem_band hb ▸ hb)
  · exact B.notMem_band_of_depth_lt hd hb

omit [RightRigidCategory C] in
/-- Two places of the band are one. -/
theorem eq_of_bandMap_eq {q q' : ℝ × ℝ} (hq : |q.2| ≤ 3) (hq' : |q'.2| ≤ 3)
    (h : bandMap f B.width q = bandMap f B.width q') :
    q.2 = q'.2 ∧ cos q.1 = cos q'.1 ∧ sin q.1 = sin q'.1 :=
  (hf.bandMap_eq_iff B.width_pos (IsCircleCollar.mul_abs_lt B.width_pos B.width_mul hq)
    (IsCircleCollar.mul_abs_lt B.width_pos B.width_mul hq')).1 h

omit [RightRigidCategory C] in
/-- Where the edge meets the set of the layout it is on the arc. -/
theorem angle_of_mem_carrier {θ a : ℝ} (ha : |a| ≤ 13 / 16)
    (h : bandMap f B.width (θ, a) ∈ B.layout.carrier) :
    cos θ = cos (crossingAngle a) ∧ sin θ = sin (crossingAngle a) := by
  have ha1 : |a| < 1 := ha.trans_lt (by norm_num)
  obtain ⟨a', ha', e⟩ := ((B.band (θ, a) ha1.le).1 h).resolve_left ha1.ne
  obtain ⟨h1, h2, h3⟩ := B.eq_of_bandMap_eq (q := (crossingAngle a', a'))
    ((abs_le.2 ha').trans (by norm_num)) (q' := (θ, a)) (ha1.le.trans (by norm_num)) e
  obtain rfl : a' = a := h1
  exact ⟨h2.symm, h3.symm⟩

/-- **The figure outside the band, over the free band**: it is in the slice and on the arc. -/
theorem outerStrands_band {g : ∀ s, (B.layout.piece s).part.Inner → ℝ → X.carrier × ℝ}
    {ν : ∀ s, (B.layout.piece s).part.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    (h : ∀ s, (B.layout.piece s).part.IsDrawn D B.chart B.domain (g s) (ν s)) {z}
    (hz : z ∈ B.outerStrands g ν) {θ a : ℝ} (ha : |a| ≤ 13 / 16)
    (hpt : z.1.1 = bandMap f B.width (θ, a)) :
    z.1.2 = 0 ∧ cos θ = cos (crossingAngle a) ∧ sin θ = sin (crossingAngle a) := by
  have hband : z.1.1 ∈ bandSet f B.width (13 / 16) :=
    hpt ▸ bandMap_mem_bandSet f B.width (q := (θ, a)) ha
  rcases hz with ((hz | hz) | hz) | hz
  · obtain ⟨i, ρ, s, hs, -, α, -, β, -, c, rfl⟩ := mem_iUnion₂.1 hz
    refine absurd (show (g i ρ s).1 ∈ bandSet f B.width (13 / 16) from hband) ?_
    by_cases hv : ∃ p above, (B.layout.piece i).part.IsVertical p above ρ
    · obtain ⟨p, above, hp⟩ := hv
      exact disjoint_left.1 (B.chart_free p) (((h i).column p above ρ hp).2.2.1 s hs)
    · simp only [not_exists] at hv
      rw [(h i).planar ρ hv]
      exact B.image_notMem_band i ((B.layout.piece i).part.core_mem_image ρ hs)
  · obtain ⟨σ, s, hs, -, α, -, β, -, c, rfl⟩ := mem_iUnion.1 hz
    exact absurd (B.push_eq_self_of_mem_band hband ▸ hband) (B.curve_notMem σ.2 hs)
  · obtain ⟨r, s, hs, -, α, -, β, -, c, rfl⟩ := mem_iUnion.1 hz
    rcases B.edge.piece.inner r with ⟨⟨p, above, hv⟩, -⟩ | ⟨b, -, -, hb⟩ | ⟨-, -, hin⟩
    · obtain ⟨d, hd, -⟩ := hv
      exact absurd (B.edge.piece.bulk_at p d (.inl hd)) (notMem_empty p)
    · exact absurd hband (B.notMem_band_of_depth_lt (hb s hs).1)
    · obtain ⟨⟨x, hx, e⟩, -⟩ := hin s hs
      have hpush : B.collar.push x ∈ bandSet f B.width (13 / 16) := e.symm ▸ hband
      refine ⟨rfl, B.angle_of_mem_carrier ha ?_⟩
      have hx' : B.edge.piece.part.core r s = x := e.symm.trans (B.push_eq_self_of_mem_band hpush)
      exact hpt ▸ (hx'.symm ▸ hx : B.edge.piece.part.core r s ∈ B.layout.carrier)
  · obtain ⟨o, a', ha', -, α, -, β, -, c, rfl⟩ := mem_iUnion.1 hz
    have e : B.arc a' = bandMap f B.width (θ, a) :=
      (B.push_eq_self_of_mem_band hband).symm.trans hpt
    obtain ⟨h1, h2, h3⟩ := B.eq_of_bandMap_eq (q := (crossingAngle a', a'))
      (B.abs_of_mem_lineHeights ha').2.2 (q' := (θ, a)) (ha.trans (by norm_num)) e
    obtain rfl : a' = a := h1
    exact ⟨rfl, h2.symm, h3.symm⟩

/-- **The coupons outside the band, over the free band**: they are near the edge at the height
`-1/2`. -/
theorem outerCoupons_band {w} (hw : w ∈ B.outerCoupons) (q : unitSquare) {θ a : ℝ}
    (ha : |a| ≤ 13 / 16) (hpt : (w.1 q).1 = bandMap f B.width (θ, a)) :
    a < 0 ∧ ∃ δ, |δ| ≤ 1 / 8 ∧ cos θ = cos (π + δ) ∧ sin θ = sin (π + δ) := by
  have hband : (w.1 q).1 ∈ bandSet f B.width (13 / 16) :=
    hpt ▸ bandMap_mem_bandSet f B.width (q := (θ, a)) ha
  rcases hw with ⟨i, d, -, hs⟩ | ⟨d, -, hs⟩ <;>
    obtain ⟨q', hq'⟩ := hs.range_eq.subset (mem_range_self q) <;>
    rw [← hq'] at hband hpt
  · exact absurd hband (B.image_notMem_band i ((B.layout.piece i).part.plaque_mem_image d q'.2))
  · rcases B.edge.piece.image_subset (B.edge.piece.part.plaque_mem_image d q'.2) with
      ⟨u, hu, e⟩ | ⟨hd, -⟩
    · dsimp only at hband hpt
      rw [← e] at hband hpt
      rw [B.push_eq_self_of_mem_band hband] at hpt
      obtain ⟨⟨φ, a'⟩, ⟨hφ, ha'⟩, rfl⟩ :=
        B.edge.carrier_subset (B.edge.disc.openPart_subset_carrier hu)
      obtain ⟨h1, h2, h3⟩ := B.eq_of_bandMap_eq (q := (φ, a')) (q' := (θ, a))
        (abs_le.2 (by constructor <;> linarith [(abs_le.1 ha').1, (abs_le.1 ha').2]))
        (ha.trans (by norm_num)) hpt
      obtain rfl : a' = a := h1
      refine ⟨by linarith [(abs_le.1 ha').2], φ - π, hφ, ?_⟩
      rw [add_sub_cancel]
      exact ⟨h2.symm, h3.symm⟩
    · exact absurd hband (B.notMem_band_of_depth_lt hd)

end BandLayout

section Tube

variable {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
  {e : W.carrier → X.carrier × ℝ} {τ : Circle × ℂ → W.carrier} {r : ℝ}

omit [RightRigidCategory C] in
/-- A point off the core carried into the new tube outside the ball comes from the band; in the
slice it comes from a real number of absolute value more than one, of the sign of its height. -/
theorem exists_bandPoint_of_carry (hf : IsCircleCollar X f r)
    (hτ : ∀ p, e (τ p) = circlePoint f r D.height p) (Sg : RT.TubeSurgery W τ) {p : W.carrier}
    (hoff : p ∉ Canon.coreCircle τ) (hmem : Sg.carry p ∈ range Sg.newTube)
    (hball : Sg.carry p ∉ tubeBall Sg 1) :
    ∃ θ a t : ℝ, |a| < 1 / 2 ∧ e p = (bandMap f r (θ, a), t) ∧ (t = 0 → ∃ x : ℝ, 1 < |x| ∧
      (0 < a → 0 < x) ∧ (a < 0 → x < 0) ∧
      Sg.carry p = Sg.newTube (Canon.exchangeCircles (Circle.exp θ, (x : ℂ)))) := by
  obtain ⟨⟨c', v⟩, hv⟩ := hmem
  have hnorm : 1 < ‖v‖ := by
    rw [← hv, newTube_mem_tubeBall_iff] at hball
    exact not_le.1 hball
  have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (zero_lt_one.trans hnorm).ne'
  have hne : ((‖v‖ : ℝ) : ℂ) * c' ≠ 0 := by simp [hv0]
  have hinj : Function.Injective τ := fun x y hxy => circlePoint_injective (D := D) hf (by
    rw [← hτ, ← hτ, hxy])
  have hp : p = τ (Canon.exchangeCircles (c', v)) := by
    refine Sg.injOn_carry hoff ?_ ?_
    · rintro ⟨z, hz⟩
      exact hne (congrArg Prod.snd (hinj hz)).symm
    · show _ = Sg.carry (τ (Circle.exp v.arg, ((‖v‖ : ℝ) : ℂ) * (c' : ℂ)))
      rw [← hv, Sg.carry_tube _ _ hne]
      exact congrArg Sg.newTube (Canon.exchangeCircles_exchangeCircles (p := (c', v)) hv0).symm
  obtain ⟨θ, hθ⟩ : ∃ θ, Circle.exp θ = Circle.exp v.arg := ⟨v.arg, rfl⟩
  set w := ((‖v‖ : ℝ) : ℂ) * (c' : ℂ) with hw
  set d := discPoint w.re w.im
  refine ⟨θ, d.1, d.2 * √(D.height (f (bandPoint r (Circle.exp v.arg) d.1))),
    (abs_discPoint_lt w.re w.im).1, ?_, fun ht => ?_⟩
  · rw [hp, hτ]
    refine Prod.ext ?_ rfl
    show f (bandPoint r (Circle.exp v.arg) d.1) = f (annulusPoint θ (r / 2 * d.1))
    rw [← hθ, bandPoint, annulusPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
  have hpos := circlePoint_mem (D := D) hf (Circle.exp v.arg, w)
  have hsqrt : 0 < √(D.height (f (bandPoint r (Circle.exp v.arg) d.1))) :=
    Real.sqrt_pos.2 ((sq_nonneg _).trans_lt hpos)
  have him : w.im = 0 := by
    have h2 : d.2 = 0 := (mul_eq_zero.1 ht).resolve_right hsqrt.ne'
    exact ((div_eq_zero_iff.1 h2).resolve_right (by positivity))
  have hre : w = (w.re : ℂ) := Complex.ext rfl (by simpa using him)
  refine ⟨w.re, ?_, fun ha => ?_, fun ha => ?_, ?_⟩
  · have : ‖w‖ = ‖v‖ := by
      rw [hw, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_norm, Circle.norm_coe,
        _root_.mul_one]
    rw [hre, Complex.norm_real, Real.norm_eq_abs] at this
    rwa [this]
  · exact (div_pos_iff_of_pos_right (by positivity)).1 ha
  · exact neg_of_div_neg_left ha (by positivity)
  · rw [← hre, hθ, ← hv]
    exact congrArg Sg.newTube (Canon.exchangeCircles_exchangeCircles (p := (c', v)) hv0).symm

variable {Sg : RT.TubeSurgery W τ}

omit [RightRigidCategory C] in
/-- The places on the axes: a real number changed for its angle. -/
theorem exchangeCircles_real {θ x : ℝ} {b : Bool} (hb : b = decide (x < 0)) :
    Canon.exchangeCircles (Circle.exp θ, (x : ℂ)) =
      (Circle.exp (capAngle b), ((|x| : ℝ) : ℂ) * Circle.exp θ) := by
  subst hb
  refine Prod.ext ?_ ?_
  · show Circle.exp (x : ℂ).arg = _
    by_cases hx : x < 0
    · rw [Complex.arg_ofReal_of_neg hx, decide_eq_true hx]
      rfl
    · rw [Complex.arg_ofReal_of_nonneg (not_lt.1 hx), decide_eq_false hx]
      rfl
  · show ((‖(x : ℂ)‖ : ℝ) : ℂ) * _ = _
    rw [Complex.norm_real, Real.norm_eq_abs]

end Tube

section Outside

variable (B : BandLayout hf D) {M : DecoratedCobordism DecoratedSurface.empty D.surface}
  {e : M.toBordismB.carrier → X.carrier × ℝ} {τ : Circle × ℂ → M.toBordismB.carrier}
  {g : ∀ s, (B.layout.piece s).part.Inner → ℝ → X.carrier × ℝ}
  {ν : ∀ s, (B.layout.piece s).part.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
  (h : ∀ s, (B.layout.piece s).part.IsDrawn D B.chart B.domain (g s) (ν s))

/-- **Outside the ball the carried figure meets the new tube on the axes of the poles.**  Ribbons
are on the axes, coupons next to that of the upper pole. -/
theorem carriedOutside_mem_axis (he : D.IsConnectingManifold M.toBordismB e)
    (hτ : ∀ p, e (τ p) = circlePoint f B.width D.height p)
    {hc : range B.collar.map ⊆ B.outsidePart.toPart.source} (F : BandFill B B.outsidePart hc)
    (T : F.splice.NewDrawing D)
    (hM : HasFigureOf M e (F.splice.splicedNetwork (SheetPart.matches_ofOpen _ _ _ _ D)
      B.chart_apart B.isFieldChart B.chart_mapsTo_outsidePart (fun s _ => h s) T))
    (hMc : (fun w => (e ∘ w.1, w.2)) '' M.graph.figure.2 = (F.splice.splicedNetwork
      (SheetPart.matches_ofOpen _ _ _ _ D) B.chart_apart B.isFieldChart B.chart_mapsTo_outsidePart
      (fun s _ => h s) T).couponFigure)
    (hplanar : ∀ n r, ∀ s ∈ Icc (0 : ℝ) 1, (T.curve n r s).2 = 0)
    (Sg : RT.TubeSurgery M.toBordismB τ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hoffc : ∀ w ∈ M.graph.figure.2, ∀ q, w.1 q ∉ τ '' (univ ×ˢ Metric.closedBall 0 ρ)) :
    let Out := (BordismFigure.map Sg.carry ({z ∈ M.graph.figure.1 |
      z.1 ∉ τ '' (univ ×ˢ Metric.closedBall 0 ρ)}, M.graph.figure.2)).part (tubeBall Sg 1)ᶜ
    (∀ z ∈ Out.1, z.1 ∈ range Sg.newTube →
      ∃ b a, 1 < |a| ∧ z.1 = tubePlace Sg (capAngle b, a, 0)) ∧
    ∀ w ∈ Out.2, ∀ q, w.1 q ∈ range Sg.newTube →
      ∃ a b, |b| + 1 / 2 ≤ |a| ∧ w.1 q = tubePlace Sg (π, a, b) := by
  intro Out
  obtain ⟨hw3, hwε⟩ := And.intro B.width_mul hf.width.2
  have hf' : IsCircleCollar X f B.width :=
    hf.narrow B.width_pos (by linarith [B.width_pos])
  have hcore : ∀ {p}, p ∉ τ '' (univ ×ˢ Metric.closedBall 0 ρ) → p ∉ Canon.coreCircle τ := by
    rintro p hp ⟨z, rfl⟩
    exact hp ⟨(z, 0), ⟨mem_univ _, Metric.mem_closedBall_self hρ⟩, rfl⟩
  -- the band at the level zero is carried into the ball
  have hinner : ∀ {p}, p ∉ Canon.coreCircle τ → (e p).1 ∉ B.outsidePart.toPart.target →
      (e p).2 = 0 → Sg.carry p ∈ tubeBall Sg 1 := fun {p} hp hx h0 => by
    rw [B.target_outsidePart] at hx
    obtain ⟨q, hq, hz, hfq⟩ := B.exists_of_notMem_outside hx
    exact CircleColumn.carry_mem_tubeBall_of_level_zero he hτ B.width_pos hf'.width.2.le hq hz
      (Prod.ext hfq.symm h0) hp
  refine ⟨?_, ?_⟩
  · rintro _ ⟨⟨z, ⟨hz, hzρ⟩, rfl⟩, hout⟩ hmem
    obtain ⟨θ, a, t, ha, hep, hslice⟩ :=
      exists_bandPoint_of_carry hf' hτ Sg (hcore hzρ) hmem hout
    have hfig := (show _ = _ from hM).subset (mem_image_of_mem _ hz)
    rcases F.strandFigure_cases h (SheetPart.matches_ofOpen _ _ _ _ D) B.chart_mapsTo_outsidePart T
        hfig with ⟨z₀, hz₀, hz₀e⟩ | ⟨hnt, hlev⟩
    · have hpt : z₀.1 = e z.1 := congrArg Sigma.fst hz₀e
      obtain ⟨h0, hc0, hs0⟩ := B.outerStrands_band h hz₀ (a := a) (θ := θ)
        (ha.le.trans (by norm_num)) (by rw [hpt, hep])
      obtain ⟨x, hx, hpos, hneg, hcarry⟩ := hslice (by rw [hpt, hep] at h0; exact h0)
      have hout' : 1 / 4 < |a| := by
        have hmemo := (B.outerStrands_mem g ν h hz₀).1
        rw [hpt, hep] at hmemo
        exact not_le.1 fun hle => hmemo (bandMap_mem_bandSet f B.width (q := (θ, a)) hle)
      refine ⟨decide (x < 0), x, hx, ?_⟩
      show Sg.carry z.1 = _
      rw [hcarry, exchangeCircles_real rfl, tubePlace]
      refine congrArg (fun v => Sg.newTube (_, v)) (Complex.ext ?_ ?_)
      all_goals rw [Circle.coe_exp]
      all_goals simp only [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, hc0, hs0]
      all_goals rcases lt_abs.1 hout' with hpa | hna
      · rw [crossingAngle_of_ge (by linarith), abs_of_pos (hpos (by linarith))]
        simp
      · rw [crossingAngle_of_le (by linarith), abs_of_neg (hneg (by linarith))]
        simp
      · rw [crossingAngle_of_ge (by linarith)]
        simp
      · rw [crossingAngle_of_le (by linarith)]
        simp
    · refine absurd (hinner (hcore hzρ) hnt ?_) hout
      rcases hlev with h0 | ⟨n, r, s, hs, hcur⟩
      exacts [h0, (congrArg Prod.snd hcur).symm.trans (hplanar n r s hs)]
  · rintro _ ⟨⟨w, hw, rfl⟩, hout⟩ q hmem
    have hoffq := hcore (hoffc w hw q)
    obtain ⟨θ, a, t, ha, hep, hslice⟩ := exists_bandPoint_of_carry hf' hτ Sg hoffq hmem (hout q)
    have hfig := hMc.subset (mem_image_of_mem _ hw)
    rcases F.couponFigure_cases h (SheetPart.matches_ofOpen _ _ _ _ D) B.chart_mapsTo_outsidePart T
        hfig with ⟨w₀, hw₀, hw₀e⟩ | hall
    · have hpt : w₀.1 q = e (w.1 q) := congrFun (congrArg Prod.fst hw₀e) q
      obtain ⟨hneg, δ, hδ, hc0, hs0⟩ := B.outerCoupons_band hw₀ q (a := a) (θ := θ)
        (ha.le.trans (by norm_num)) (by rw [hpt, hep])
      have h0 := (B.outerCoupons_mem hw₀ q).2
      rw [hpt, hep] at h0
      obtain ⟨x, hx, -, hxneg, hcarry⟩ := hslice h0
      have hx0 : x < 0 := hxneg hneg
      refine ⟨x * cos δ, x * sin δ, ?_, ?_⟩
      · have hcos : 99 / 100 ≤ cos δ := by
          nlinarith [one_sub_sq_div_two_le_cos (x := δ), sq_abs δ, abs_nonneg δ]
        have hsin : |sin δ| ≤ 1 / 8 := abs_sin_le_abs.trans hδ
        rw [abs_mul, abs_mul, abs_of_nonneg (le_trans (by norm_num) hcos)]
        nlinarith [abs_nonneg (sin δ)]
      · show Sg.carry (w.1 q) = _
        rw [hcarry, exchangeCircles_real (decide_eq_true hx0).symm, tubePlace]
        refine congrArg (fun v => Sg.newTube (_, v)) (Complex.ext ?_ ?_)
        all_goals rw [Circle.coe_exp]
        all_goals simp only [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, hc0, hs0,
          abs_of_neg hx0, add_comm π δ, cos_add_pi, sin_add_pi]
        all_goals ring
    · exact absurd (hinner hoffq (hall q).1 (hall q).2) (hout q)

end Outside

end DefectTQFT.FRS

end
