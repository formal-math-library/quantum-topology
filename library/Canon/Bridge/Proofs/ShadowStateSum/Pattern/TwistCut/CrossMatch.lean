/-
The twist of a cross undone up to one map of the nodes.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.EdgeMatch.Orientation
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.TwistCut.CrossReversal
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.TwistCut.Untwist
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.TwistCut.Winding

/-!
# The match of nodes at a cross

With three slots in use the twist of a cross follows the reversal of the circle of the node by a
symmetry that keeps the three slots and half turns each.  This symmetry preserves orientation in
the slots, so it is the end of an isotopy from the identity, here one turning the circles rigidly.
How far it turns them is read off the ratio of a point to two centres, along the gaps between
the slots: of the exchange in the plane only the passing of the pair counts, so both slots of the
pair make half a turn one way and the third half a turn the other way.

## Main definitions

* `Canon.CraneYetter.CrossMatch`: a map of the nodes and the isotopy.

## Main results

* `Canon.CraneYetter.turns_add`: what two slots are turned together;
* `Canon.CraneYetter.nonempty_crossMatch`: every cross has a match of nodes.
-/

open Set Function Metric OnePoint Complex
open unitInterval
open Geometry.SimplicialComplex.ShadowPicture Canon.ShadowRow
open scoped Real

noncomputable section

namespace Canon.CraneYetter

private abbrev Shell : Type := ↥(coneBoundaryModel false)

private abbrev Circ : Type := sphere (0 : ℂ) 1

/-- The twist of a cross at the slots `S` undone up to one map of the plane that exchanges the
sides, with the turns of the circles. -/
structure CrossMatch (S : Finset (Fin 4)) (p : Fin 3) where
  /-- The map of the plane, relative to the finger. -/
  plane : ℝ × ℝ → ℝ × ℝ
  /-- The isotopy. -/
  isotopy : ℝ → ℂ × ℝ → ℂ × ℝ
  /-- Its inverses. -/
  isotopyInv : ℝ → ℂ × ℝ → ℂ × ℝ
  continuousOn_plane : ContinuousOn plane (nodePatch S)
  bijOn_plane : BijOn plane (nodePatch S) (nodePatch S)
  isSlotSymmetry : ∀ t, IsSlotSymmetry S (isotopy t) (isotopyInv t)
  continuousOn_isotopy : ContinuousOn (fun q : ℝ × ℂ × ℝ => isotopy q.1 q.2)
    (univ ×ˢ coneBoundaryModel false)
  continuousOn_isotopyInv : ContinuousOn (fun q : ℝ × ℂ × ℝ => isotopyInv q.1 q.2)
    (univ ×ˢ coneBoundaryModel false)
  isotopy_zero : ∀ x ∈ coneBoundaryModel false, isotopy 0 x = x
  coord : ∀ b, ∀ q ∈ nodePatch S,
    isotopyInv 1 (crossTwist p (usedNodeCoord S b q)) = usedNodeCoord S (!b) (plane q)
  isotopy_point : ∀ m ∈ S, ∀ e : ℂ, ‖e‖ ≤ 1 →
    isotopy 1 (slotPoint m e, -1) = (slotPoint m (-e), -1)
  plane_foot : ∀ m ∈ S, ∀ a : ℝ, |a| ≤ 1 → plane (nodeFoot S m a) =
    nodeFoot S (Equiv.swap p.castSucc p.succ m) (-a)
  /-- The angle of a point of each circle along the isotopy. -/
  angle : Fin 4 → ℝ → ℝ
  continuous_angle : ∀ m ∈ S, Continuous (angle m)
  angle_zero : ∀ m ∈ S, angle m 0 = 0
  angle_one : ∀ m ∈ S, angle m 1 = if Equiv.swap p.castSucc p.succ m = m then -π else π
  isotopy_angle : ∀ m ∈ S, ∀ t ∈ Icc (0 : ℝ) 1,
    isotopy t (slotPoint m 1, -1) = (slotPoint m (Complex.exp (angle m t * Complex.I)), -1)

/-- The centres of the discs along the exchange at a cross. -/
def crossCentre (p : Fin 3) (t : I) (m : Fin 4) : ℂ :=
  exchangeCentre p (pairLayer p) (unitClamp (2 * t)) m

theorem continuous_crossCentre (p : Fin 3) (m : Fin 4) :
    Continuous fun t => crossCentre p t m := by
  have hu : Continuous fun t : I => unitClamp (2 * (t : ℝ)) :=
    continuous_unitClamp.comp (by fun_prop)
  have h : ∀ a b : ℝ, Continuous fun t : I => unitClamp (a * unitClamp (2 * (t : ℝ)) + b) :=
    fun a b => continuous_unitClamp.comp ((continuous_const.mul hu).add continuous_const)
  have h0 := h 3 0
  have h1 := h 3 (-1)
  have h2 := h 3 (-2)
  simp only [add_zero, ← sub_eq_add_neg] at h0 h1 h2
  have e : (fun t => crossCentre p t m) = fun t : I =>
      ((1000 * (exchangePlace p (pairLayer p) m (unitClamp (2 * t))).1 : ℝ) : ℂ) +
        ((1000 * (exchangePlace p (pairLayer p) m (unitClamp (2 * t))).2 : ℝ) : ℂ) * Complex.I := by
    funext t; apply Complex.ext <;> simp [crossCentre, exchangeCentre]
  rw [e]
  simp only [exchangePlace]
  fun_prop

theorem exists_crossFamily (p : Fin 3) :
    ∃ K : I → Shell ≃ₜ Shell, (Continuous fun q : I × Shell => K q.1 q.2) ∧ K 0 = 1 ∧
      (∀ x : Shell, (K 1 x : ℂ × ℝ) = crossTwist p x) ∧
      ∀ t m (e : ℂ), ‖e‖ ≤ 4 →
        K t (planeShell (slotCentre m + e)) = planeShell (crossCentre p t m + e) := by
  have := compactSpace_shell
  have hb := bijOn_crossTwist p
  let f : Shell → Shell := fun x => ⟨crossTwist p x, hb.mapsTo x.2⟩
  have hf : Bijective f := ⟨fun x y e => Subtype.ext (hb.injOn x.2 y.2 (congrArg Subtype.val e)),
    fun y => (hb.surjOn y.2).elim fun x hx => ⟨⟨x, hx.1⟩, Subtype.ext hx.2⟩⟩
  set T : Shell ≃ₜ Shell := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    ((continuous_crossTwist p).comp continuous_subtype_val |>.subtype_mk _)
  have hT : ∀ x : Shell, (T x : ℂ × ℝ) = crossTwist p x := fun _ => rfl
  obtain ⟨F, hF, hF1⟩ := exists_bottomMotion (isSplitPair_pairLayer p)
  have hbot : ∀ x : Shell, (x : ℂ × ℝ).2 = -1 → ((planeLift (F 1))⁻¹ * T) x = x := by
    intro x hx
    have hn : ‖(x : ℂ × ℝ).1‖ ≤ 1 / 2 := by
      have h := x.2
      simp only [coneBoundaryModel, sideSign, cond_false, mem_ofPred_eq, hx] at h
      linarith [h.1]
    have hu : x = planeShell (75 * (x : ℂ × ℝ).1) := by
      refine Subtype.ext ?_
      rw [planeShell_val, planeCone_of_le (by rw [norm_mul]; simp; linarith)]
      exact Prod.ext (by simp) hx
    have hb' : crossTwist p (x : ℂ × ℝ) = (F 1 (75 * (x : ℂ × ℝ).1) / 75, -1) := by
      refine fingerPoint_injective 1 ?_
      rw [show crossTwist p = pairTwist (isSplitPair_pairLayer p) from rfl, fingerPoint_pairTwist,
        show (x : ℂ × ℝ) = ((x : ℂ × ℝ).1, -1) from Prod.ext rfl hx, fingerPoint_bottom,
        fingerPoint_bottom, mul_div_cancel₀ _ (by norm_num : (75 : ℂ) ≠ 0)]
      exact hF1 _
    rw [Homeomorph.mul_apply]
    refine (planeLift (F 1)).symm_apply_eq.2 (Subtype.ext ?_)
    have hm : ‖F 1 (75 * (x : ℂ × ℝ).1)‖ ≤ 75 / 2 := by
      have hm := hb.mapsTo x.2
      rw [hb'] at hm
      simp only [coneBoundaryModel, sideSign, cond_false, mem_ofPred_eq, norm_div] at hm
      norm_num at hm
      linarith [hm]
    rw [hT, hb', show planeLift (F 1) x = planeLift (F 1) (planeShell _) from congrArg _ hu,
      planeLift_planeShell, planeShell_val, planeCone_of_le hm]
  obtain ⟨Ψ, hΨc, hΨ0, hΨ1, hΨ⟩ := exists_bottomFixed_family _ hbot
  have hbound : ∀ (t : I) w, ‖w‖ ≤ ‖F t w‖ + 20000 := fun t w => by
    rcases le_total 20000 ‖w‖ with h | h
    · rw [hF.outside t w h]; linarith
    · linarith [norm_nonneg (F t w)]
  refine ⟨fun t => planeLift (F t) * Ψ t, continuous_family_mul (F := fun t => planeLift (F t))
    (G := Ψ) (continuous_planeLift hF.continuous hbound) hΨc, ?_, fun x => ?_, fun t m e he => ?_⟩
  · show planeLift (F 0) * Ψ 0 = 1
    rw [hF.zero, planeLift_one, hΨ0, mul_one]
  · dsimp only
    rw [hΨ1, mul_inv_cancel_left]
    rfl
  · rw [Homeomorph.mul_apply, hΨ t _ (slot_bottom m he), planeLift_planeShell, crossCentre,
      ← hF.disc t m e he, exchangeCentre_start]

theorem coneSphere_symm_planeShell (w : ℂ) :
    coneSphere.symm (planeShell w) = (w : OnePoint ℂ) :=
  coneSphere.symm_apply_apply _

theorem planeShell_centre_notMem {m : Fin 4} {S : Finset (Fin 4)} (hm : m ∈ S) :
    (planeShell (slotCentre m) : ℂ × ℝ) ∉ slotHoles S := fun h => by
  have e := planeShell_slot m (e := 0) (by simp)
  rw [mul_zero, add_zero] at e
  exact h.2 m hm (mem_slotOpenDisc_iff.2 ⟨0, by simp, e⟩)

theorem abs_re_slotCentre_sub {m n : Fin 4} (h : m ≠ n) :
    13 ≤ |(slotCentre m - slotCentre n).re| := by
  obtain ⟨e0, e1, e2, e3⟩ := slotAt_eq
  rw [sub_re, slotCentre_re, slotCentre_re, le_abs]
  fin_cases m <;> fin_cases n <;> simp [e0, e1, e2, e3] at h ⊢ <;> norm_num

variable {S : Finset (Fin 4)} {p : Fin 3} {R : Shell ≃ₜ Shell} {K : I → Shell ≃ₜ Shell}
  {H H' : ℝ → ℂ × ℝ → ℂ × ℝ} {θ : Fin 4 → ℝ → ℝ}

/-- **What two slots are turned together.**  A path in a gap from one to the other, exchanged by
the reversal, gives minus twice the half turns that the exchange makes in passing. -/
theorem turns_add {π' : Fin 4 → Fin 4} (hH : ∀ t, IsSlotSymmetry S (H t) (H' t))
    (hHc : ContinuousOn (fun q : ℝ × ℂ × ℝ => H q.1 q.2) (univ ×ˢ coneBoundaryModel false))
    (hH0 : ∀ x ∈ coneBoundaryModel false, H 0 x = x)
    (hH1 : ∀ x : Shell, H 1 (R x) = (K 1 x : ℂ × ℝ))
    (hθ : ∀ j ∈ S, Continuous (θ j) ∧ θ j 0 = 0 ∧ Complex.exp (θ j 1 * Complex.I) = -1 ∧
      ∀ t, ∀ e : ℂ, ‖e‖ = 1 →
        H t (slotPoint j e, -1) = (slotPoint j (Complex.exp (θ j t * Complex.I) * e), -1))
    (hKc : Continuous fun q : I × Shell => K q.1 q.2) (hK0 : K 0 = 1)
    (hK : ∀ t m (e : ℂ), ‖e‖ ≤ 4 →
      K t (planeShell (slotCentre m + e)) = planeShell (crossCentre p t m + e))
    (hK1 : ∀ m, crossCentre p 1 m = slotCentre (π' m))
    {m n : Fin 4} (hm : m ∈ S) (hn : n ∈ S) (hm' : π' m ∈ S) (hn' : π' n ∈ S)
    (hne : π' m ≠ π' n) {x y : ℝ} (hx : |x| = 4) (hy : |y| = 4)
    (hRm : ∀ e : ℂ, ‖e‖ ≤ 1 →
      (R (planeShell (slotCentre m + 4 * e)) : ℂ × ℝ) = (slotPoint (π' m) (-e), -1))
    (hRn : ∀ e : ℂ, ‖e‖ ≤ 1 →
      (R (planeShell (slotCentre n + 4 * e)) : ℂ × ℝ) = (slotPoint (π' n) (-e), -1))
    {α : I → Shell} (hα : Continuous α) (hαS : ∀ s, (α s : ℂ × ℝ) ∈ slotHoles S)
    (hRS : ∀ s, (R (α s) : ℂ × ℝ) ∈ slotHoles S)
    (hα0 : α 0 = planeShell (slotCentre m + x)) (hα1 : α 1 = planeShell (slotCentre n + y))
    {k k' : ℝ}
    (hk : ∀ s, (∀ w, α s = planeShell w →
        0 < k * ((w - slotCentre m).re * (w - slotCentre n).re)) ∧
      ((α s : ℂ × ℝ) = coneTip → 0 < k))
    (hk' : ∀ s, (∀ w, R (α s) = planeShell w →
        0 < k' * ((w - slotCentre (π' m)).re * (w - slotCentre (π' n)).re)) ∧
      ((R (α s) : ℂ × ℝ) = coneTip → 0 < k'))
    {corr : ℝ} (hmove : ∀ e : ℝ, |e| = 4 →
      (logChange fun t => crossCentre p t m - crossCentre p t n + e).im =
        lineAngle (slotCentre (π' m) - slotCentre (π' n) + e) -
          lineAngle (slotCentre m - slotCentre n + e) + corr) :
    θ (π' m) 1 + θ (π' n) 1 = -(2 * corr) := by
  set a := slotCentre (π' m) with ha
  set b := slotCentre (π' n) with hb
  have hdab : 13 ≤ |(a - b).re| := abs_re_slotCentre_sub hne
  have h4 : ∀ z : ℝ, |z| = 4 → ‖(z : ℂ) / 4‖ = 1 := fun z hz => by
    rw [norm_div, norm_real, Real.norm_eq_abs, hz]; simp
  have hend : ∀ j, ∀ z : ℝ, |z| = 4 →
      (planeShell (slotCentre j + z) : ℂ × ℝ) = (slotPoint j (z / 4), -1) := fun j z hz => by
    rw [← planeShell_slot j (h4 z hz).le, mul_div_cancel₀ _ (by norm_num : (4 : ℂ) ≠ 0)]
  have hγ0 : R (α 0) = planeShell (a + ((-x : ℝ) : ℂ)) := Subtype.ext <| by
    have h := hRm _ (h4 x hx).le
    rw [mul_div_cancel₀ _ (by norm_num : (4 : ℂ) ≠ 0), ← hα0] at h
    rw [h, hend _ (-x) (by rwa [abs_neg]), ofReal_neg, neg_div]
  have hγ1 : R (α 1) = planeShell (b + ((-y : ℝ) : ℂ)) := Subtype.ext <| by
    have h := hRn _ (h4 y hy).le
    rw [mul_div_cancel₀ _ (by norm_num : (4 : ℂ) ≠ 0), ← hα1] at h
    rw [h, hend _ (-y) (by rwa [abs_neg]), ofReal_neg, neg_div]
  -- the path moved by the isotopy, and by the exchange
  let X : I × I → OnePoint ℂ := fun q =>
    coneSphere.symm ⟨H (q.1 : ℝ) (R (α q.2)), (hH q.1).mapsTo (R (α q.2)).2⟩
  let Y : I × I → OnePoint ℂ := fun q => coneSphere.symm (K q.1 (α q.2))
  have hXc : Continuous X := by
    refine coneSphere.symm.continuous.comp (Continuous.subtype_mk ?_ _)
    exact hHc.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp (R.continuous.comp (hα.comp continuous_snd))))
      fun q => ⟨trivial, (R (α q.2)).2⟩
  have hYc : Continuous Y := coneSphere.symm.continuous.comp
    (hKc.comp (continuous_fst.prodMk (hα.comp continuous_snd)))
  have hXne : ∀ j ∈ S, ∀ q, X q ≠ slotCentre j := fun j hj q e => by
    refine planeShell_centre_notMem hj ?_
    have h := congrArg coneSphere e
    simp only [X, coneSphere.apply_symm_apply] at h
    rw [planeShell, ← h]
    exact (hH q.1).mapsTo_holes (hRS q.2)
  have hYne : ∀ j ∈ S, ∀ q : I × I, Y q ≠ crossCentre p q.1 j := fun j hj q e => by
    refine planeShell_centre_notMem hj ?_
    have h : K q.1 (α q.2) = planeShell (crossCentre p q.1 j) := by
      rw [planeShell, ← e]; exact (coneSphere.apply_symm_apply _).symm
    have h' := hK q.1 j 0 (by simp)
    rw [add_zero, add_zero, ← h] at h'
    rw [(K q.1).injective h']
    exact hαS q.2
  -- the ends of the two squares
  set u : Fin 4 → ℝ → I → ℂ := fun j z t => (z : ℂ) * Complex.exp (θ j t * Complex.I)
  have hXend : ∀ j ∈ S, ∀ z : ℝ, |z| = 4 → ∀ (t : I) (q : Shell),
      q = planeShell (slotCentre j + z) → ∀ hq,
        coneSphere.symm ⟨H (t : ℝ) q, hq⟩ = ↑(slotCentre j + u j z t) :=
    fun j hj z hz t q hq0 hq => by
    refine coneSphere.symm_apply_eq.2 (Subtype.ext ?_)
    show H t q = (planeShell (slotCentre j + u j z t) : ℂ × ℝ)
    rw [hq0, hend j z hz, (hθ j hj).2.2.2 t _ (h4 z hz), ← planeShell_slot j (e :=
      Complex.exp (θ j t * Complex.I) * (z / 4)) (by
        rw [norm_mul, norm_exp_ofReal_mul_I, one_mul, h4 z hz])]
    congr 3
    simp only [u]
    ring
  have hu : ∀ j ∈ S, ∀ z : ℝ, |z| = 4 → Continuous (u j z) ∧ u j z 0 = z ∧ u j z 1 = -z ∧
      (logChange (u j z)).im = θ j 1 ∧ ∀ t, ‖u j z t‖ = 4 := fun j hj z hz => by
    obtain ⟨hc, h0, h1, -⟩ := hθ j hj
    have hc' : Continuous fun t : I => ((θ j t : ℝ) : ℂ) * Complex.I :=
      (continuous_ofReal.comp (hc.comp continuous_subtype_val)).mul continuous_const
    refine ⟨continuous_const.mul hc'.cexp, by simp [u, h0], by simp [u, h1], ?_, fun t => by
      simp [u, norm_exp_ofReal_mul_I, hz]⟩
    rw [show u j z = fun t : I => (z : ℂ) * Complex.exp ((θ j (t : ℝ) : ℂ) * Complex.I) from rfl,
      logChange_const_mul (ofReal_ne_zero.2 fun e => by simp [e] at hz) hc'.cexp
        (fun _ => exp_ne_zero _), logChange_exp hc']
    simp [h0]
  obtain ⟨hua, hua0, hua1, hua', huan⟩ := hu _ hm' (-x) (by rwa [abs_neg])
  obtain ⟨hub, hub0, hub1, hub', hubn⟩ := hu _ hn' (-y) (by rwa [abs_neg])
  have hX := centreRatio_square (a := fun _ => a) (b := fun _ => b) (ea := u (π' m) (-x))
    (eb := u (π' n) (-y)) continuous_const continuous_const hua hub hXc (hXne _ hm') (hXne _ hn')
    (fun t => hXend _ hm' _ (by rwa [abs_neg]) t _ hγ0 _)
    (fun t => hXend _ hn' _ (by rwa [abs_neg]) t _ hγ1 _)
  have hY := centreRatio_square (a := fun t => crossCentre p t m)
    (b := fun t => crossCentre p t n) (ea := fun _ => (x : ℂ)) (eb := fun _ => (y : ℂ))
    (continuous_crossCentre p m) (continuous_crossCentre p n) continuous_const continuous_const
    hYc (hYne m hm) (hYne n hn)
    (fun t => by
      show coneSphere.symm (K t (α 0)) = _
      rw [hα0, hK t m x (by simp [hx]), coneSphere_symm_planeShell])
    (fun t => by
      show coneSphere.symm (K t (α 1)) = _
      rw [hα1, hK t n y (by simp [hy]), coneSphere_symm_planeShell])
  have hc0 : ∀ j, crossCentre p 0 j = slotCentre j := fun j => exchangeCentre_start _ _ _
  have htop : (fun s => centreRatio a b (X (1, s))) =
      fun s => centreRatio (crossCentre p 1 m) (crossCentre p 1 n) (Y (1, s)) := funext fun s => by
    rw [hK1, hK1]
    congr 2
    exact congrArg coneSphere.symm (Subtype.ext (hH1 (α s)))
  have hX0 : ∀ s, X (0, s) = coneSphere.symm (R (α s)) := fun s =>
    congrArg coneSphere.symm (Subtype.ext (hH0 _ (R (α s)).2))
  have hY0 : ∀ s, Y (0, s) = coneSphere.symm (α s) := fun s => by
    simp [Y, hK0]
  have hgap : ∀ {k : ℝ} {q : Shell} {c d : ℂ},
      ((∀ w, q = planeShell w → 0 < k * ((w - c).re * (w - d).re)) ∧
        ((q : ℂ × ℝ) = coneTip → 0 < k)) →
      (∀ w : ℂ, coneSphere.symm q = w → 0 < k * ((w - c).re * (w - d).re)) ∧
        (coneSphere.symm q = ∞ → 0 < k) := fun h => by
    refine ⟨fun w hw => h.1 w ?_, fun hw => h.2 ?_⟩
    · rw [planeShell, ← hw, coneSphere.apply_symm_apply]
    · rw [← coneSphere_infty, ← hw, coneSphere.apply_symm_apply]
  have hLY := im_logChange_centreRatio (X := fun s => coneSphere.symm (α s))
    (coneSphere.symm.continuous.comp hα) (fun s => (hgap (hk s)).1) (fun s => (hgap (hk s)).2)
    (x := (x : ℂ)) (y := (y : ℂ)) (by rw [hα0, coneSphere_symm_planeShell])
    (by rw [hα1, coneSphere_symm_planeShell]) (ofReal_im _) (ofReal_im _)
  have hLX := im_logChange_centreRatio (X := fun s => coneSphere.symm (R (α s)))
    (coneSphere.symm.continuous.comp (R.continuous.comp hα)) (fun s => (hgap (hk' s)).1)
    (fun s => (hgap (hk' s)).2) (x := ((-x : ℝ) : ℂ)) (y := ((-y : ℝ) : ℂ))
    (by rw [hγ0, coneSphere_symm_planeShell])
    (by rw [hγ1, coneSphere_symm_planeShell]) (ofReal_im _) (ofReal_im _)
  have hne4 : ∀ e : ℂ, ‖e‖ = 4 →
      (a - b + e).re ≠ 0 ∧ (b - a + e).re ≠ 0 := fun e he => by
    have := Complex.abs_re_le_norm e
    simp only [add_re, sub_re] at hdab ⊢
    constructor <;> intro h0 <;> rw [abs_le] at this <;>
      cases abs_cases (a.re - b.re) <;> linarith
  have hs1 : (logChange fun t => a - b + u (π' m) (-x) t).im =
      lineAngle (a - b + (x : ℝ)) - lineAngle (a - b + ((-x : ℝ) : ℂ)) := by
    rw [im_logChange_of_re_ne (γ := fun t => a - b + u (π' m) (-x) t) (continuous_const.add hua)
      fun t => (hne4 _ (huan t)).1, hua0, hua1]
    simp
  have hs2 : (logChange fun t => b - a + u (π' n) (-y) t).im =
      lineAngle (b - a + (y : ℝ)) - lineAngle (b - a + ((-y : ℝ) : ℂ)) := by
    rw [im_logChange_of_re_ne (γ := fun t => b - a + u (π' n) (-y) t) (continuous_const.add hub)
      fun t => (hne4 _ (hubn t)).2, hub0, hub1]
    simp
  have hm2 : (logChange fun t => crossCentre p t n - crossCentre p t m + (y : ℂ)).im =
      lineAngle (b - a + (y : ℝ)) - lineAngle (slotCentre n - slotCentre m + (y : ℝ)) + corr := by
    have hne' : ∀ t : I, crossCentre p t m - crossCentre p t n + ((-y : ℝ) : ℂ) ≠ 0 := fun t e => by
      refine hYne m hm (t, 1) ?_
      show coneSphere.symm (K t (α 1)) = _
      rw [hα1, hK t n y (by simp [hy]), coneSphere_symm_planeShell]
      push_cast at e
      rw [show crossCentre p (t, (1 : I)).1 m = crossCentre p t n + y by linear_combination e]
    have e := logChange_const_mul (c := -1) (by norm_num)
      (((continuous_crossCentre p m).sub (continuous_crossCentre p n)).add continuous_const) hne'
    change logChange (fun t => -1 * (crossCentre p t m - crossCentre p t n + ((-y : ℝ) : ℂ))) =
      logChange fun t => crossCentre p t m - crossCentre p t n + ((-y : ℝ) : ℂ) at e
    rw [show (fun t => crossCentre p t n - crossCentre p t m + (y : ℂ)) =
      fun t => -1 * (crossCentre p t m - crossCentre p t n + ((-y : ℝ) : ℂ)) by
        funext t; push_cast; ring, e, show (logChange fun t =>
          crossCentre p t m - crossCentre p t n + ((-y : ℝ) : ℂ)).im = _ from
            hmove (-y) (by rwa [abs_neg]), ← lineAngle_neg (b - a + _),
      ← lineAngle_neg (slotCentre n - slotCentre m + _)]
    push_cast
    ring_nf
  have hm1 := hmove x hx
  have hz : ∀ z : ℂ, z ≠ 0 → (logChange fun _ : I => z).im = 0 := fun z hz => by
    simp [logChange_const hz]
  have e1 := congrArg Complex.im hX
  have e2 := congrArg Complex.im hY
  simp only [Complex.add_im] at e1 e2
  rw [htop] at e1
  rw [hz x (ofReal_ne_zero.2 fun e => by simp [e] at hx),
    hz y (ofReal_ne_zero.2 fun e => by simp [e] at hy)] at e2
  simp only [hX0, hLX, hua', hub', hs1, hs2] at e1
  simp only [hY0, hc0, hLY, hm1, hm2] at e2
  linarith

/-- Two slots that keep their order along the exchange. -/
theorem im_logChange_apart {p : Fin 3} {m n : Fin 4}
    (h : ∀ t, 4 < |(crossCentre p t m - crossCentre p t n).re|) (e : ℝ) (he : |e| = 4) :
    (logChange fun t => crossCentre p t m - crossCentre p t n + e).im =
      lineAngle (slotCentre (Equiv.swap p.castSucc p.succ m) -
          slotCentre (Equiv.swap p.castSucc p.succ n) + e) -
        lineAngle (slotCentre m - slotCentre n + e) + 0 := by
  rw [im_logChange_of_re_ne (γ := fun t => crossCentre p t m - crossCentre p t n + (e : ℂ))
    (((continuous_crossCentre p m).sub (continuous_crossCentre p n)).add continuous_const)
    fun t h0 => ?_, add_zero]
  · simp only [crossCentre, exchangeCentre_one, exchangeCentre_start]
  · have ht := h t
    rw [add_re, ofReal_re] at h0
    rw [show (crossCentre p t m - crossCentre p t n).re = -e by linarith, abs_neg, he] at ht
    exact lt_irrefl _ ht

/-- The two slots of the pair pass each other, the first above. -/
theorem im_logChange_pair (p : Fin 3) (e : ℝ) (he : |e| = 4) :
    (logChange fun t => crossCentre p t p.castSucc - crossCentre p t p.succ + e).im =
      lineAngle (slotCentre p.succ - slotCentre p.castSucc + e) -
        lineAngle (slotCentre p.castSucc - slotCentre p.succ + e) + -π := by
  have hne : p.castSucc ≠ p.succ := by revert p; decide
  have hlt : (slotCentre p.castSucc - slotCentre p.succ).re ≤ -13 := by
    have h := abs_re_slotCentre_sub hne
    obtain ⟨e0, e1, e2, e3⟩ := slotAt_eq
    fin_cases p <;> simp [slotCentre_re, e0, e1, e2, e3] at h ⊢ <;> linarith
  obtain ⟨e1, e2⟩ := abs_le.1 he.le
  rw [im_logChange_passing (γ := fun t => crossCentre p t p.castSucc - crossCentre p t p.succ + e)
    (((continuous_crossCentre p _).sub (continuous_crossCentre p _)).add continuous_const)]
  · simp only [crossCentre, exchangeCentre_one, exchangeCentre_start, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    ring
  · simp only [crossCentre, exchangeCentre_start, add_re, ofReal_re]
    linarith
  · simp only [crossCentre, exchangeCentre_one, Equiv.swap_apply_left, Equiv.swap_apply_right,
      add_re, sub_re, ofReal_re] at hlt ⊢
    linarith
  intro t
  set τ := unitClamp (2 * (t : ℝ))
  obtain ⟨u0, u1⟩ := unitClamp_mem (3 * τ - 1)
  by_cases hmid : unitClamp (3 * τ - 1) = 0 ∨ unitClamp (3 * τ - 1) = 1
  · left
    simp only [sub_re, slotCentre] at hlt
    simp only [crossCentre, exchangeCentre, exchangePlace, add_re, sub_re, ofReal_re,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    rcases hmid with h | h <;> rw [show unitClamp (2 * (t : ℝ)) = τ from rfl, h] <;>
      intro h0 <;> linarith
  · right
    rw [not_or] at hmid
    have h1 : unitClamp (3 * τ) = 1 := unitClamp_of_one_le (by
      by_contra! h; exact hmid.1 (unitClamp_of_nonpos (by linarith)))
    have h2 : unitClamp (3 * τ - 2) = 0 := unitClamp_of_nonpos (by
      by_contra! h; exact hmid.2 (unitClamp_of_one_le (by linarith)))
    simp only [crossCentre, exchangeCentre, exchangePlace, add_im, sub_im, ofReal_im,
      pairLayer, hne.symm, if_true, if_false]
    rw [show unitClamp (2 * (t : ℝ)) = τ from rfl, h1, h2]
    norm_num

/-- The third slot keeps its side of each of the pair. -/
theorem apart_third {p : Fin 3} {r n : Fin 4} (hr : r ≠ p.castSucc ∧ r ≠ p.succ)
    (hn : n = p.castSucc ∨ n = p.succ) (t : I) :
    4 < |(crossCentre p t r - crossCentre p t n).re| := by
  obtain ⟨u0, u1⟩ := unitClamp_mem (3 * unitClamp (2 * (t : ℝ)) - 1)
  simp only [crossCentre, exchangeCentre, exchangePlace, sub_re,
    Equiv.swap_apply_of_ne_of_ne hr.1 hr.2, lt_abs]
  rcases hn with rfl | rfl <;>
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] <;>
    fin_cases p <;> fin_cases r <;>
    simp [show strandPlace 0 = (-1 / 50, -3 / 200) from rfl,
      show strandPlace 1 = (-7 / 1000, -3 / 125) from rfl,
      show strandPlace 2 = (7 / 1000, -3 / 125) from rfl,
      show strandPlace 3 = (1 / 50, -3 / 200) from rfl] at hr ⊢ <;>
    first | (left; linarith) | (right; linarith)

/-- A symmetry at the end of which the slots are half turned, by a motion turning them rigidly. -/
theorem exists_halfTurnedIsotopy (hS : S.card = 2 ∨ S.card = 3) {g g' : ℂ × ℝ → ℂ × ℝ}
    (hg : IsSlotSymmetry S g g')
    (hhalf : ∀ m ∈ S, ∀ e : ℂ, ‖e‖ ≤ 1 → g (slotPoint m e, -1) = (slotPoint m (-e), -1)) :
    ∃ (G G' : ℝ → ℂ × ℝ → ℂ × ℝ) (θ : Fin 4 → ℝ → ℝ), (∀ t, IsSlotSymmetry S (G t) (G' t)) ∧
      ContinuousOn (fun q : ℝ × ℂ × ℝ => G q.1 q.2) (univ ×ˢ coneBoundaryModel false) ∧
      ContinuousOn (fun q : ℝ × ℂ × ℝ => G' q.1 q.2) (univ ×ˢ coneBoundaryModel false) ∧
      (∀ x ∈ coneBoundaryModel false, G 0 x = x) ∧ EqOn (G 1) g (coneBoundaryModel false) ∧
      ∀ j ∈ S, Continuous (θ j) ∧ θ j 0 = 0 ∧ Complex.exp (θ j 1 * Complex.I) = -1 ∧
        ∀ t, ∀ e : ℂ, ‖e‖ = 1 →
          G t (slotPoint j e, -1) = (slotPoint j (Complex.exp (θ j t * Complex.I) * e), -1) := by
  obtain ⟨m, hm⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  have hor : _root_.IsOrientationPreservingAt (slotTurn g m false) 0 := by
    refine (isOrientationPreservingAt_of_hasDerivAt (g := fun e : ℂ => -e) (c := -1)
      (hasDerivAt_id (0 : ℂ)).neg (by norm_num)
      (Filter.Eventually.of_forall fun e => continuous_neg.continuousAt)).congr ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with e he
    rw [slotTurn_false, hhalf m hm e (mem_ball_zero_iff.1 he).le, slotCoord_slotPoint]
  obtain ⟨H, H', hH, hc, hc', h0, h1⟩ :=
    exists_slotIsotopy_of_orientation hS hg hm (mem_ball_self one_pos) hor
  have hend : ∀ n ∈ S, ∀ e : ℂ, ‖e‖ ≤ 1 → H 1 (slotPoint n e, -1) = (slotPoint n (-e), -1) :=
    fun n hn e he => (h1 (slotPoint_mem n he).2).trans (hhalf n hn e he)
  have hend' : ∀ n ∈ S, ∀ e : ℂ, ‖e‖ = 1 →
      H' 1 (slotPoint n e, -1) = (slotPoint n (-1 * e), -1) := fun n hn e he => by
    have h := (hH 1).leftInvOn (slotPoint_mem n (e := -e) (by rw [norm_neg, he])).2
    rw [hend n hn _ (by rw [norm_neg, he]), neg_neg] at h
    rw [h, neg_one_mul]
  choose L a hLc hL0 _ _ _ _ _ hL _ _ using fun n (hn : n ∈ S) =>
    exists_slotShift (fun t => ((hH t).keeps n hn).symm) (fun t => (hH t).rightInvOn) hc'
      (fun x hx => by
        conv_lhs => rw [← h0 x hx]
        exact (hH 0).leftInvOn hx) (hend' n hn)
  let angle : Fin 4 → ℝ → ℝ := fun n t => if hn : n ∈ S then 2 * π * L n hn t 0 else 0
  have hangle : ∀ n (hn : n ∈ S), angle n = fun t => 2 * π * L n hn t 0 := fun n hn => by
    funext t; simp [angle, hn]
  obtain ⟨G, G', g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := exists_rigidIsotopy (S := S)
    (w := -1) (fun t => (hH t).mapsTo) (fun t => (hH t).mapsTo_inv) (fun t => (hH t).leftInvOn)
    (fun t => (hH t).rightInvOn) hc hc' h0 (fun n hn t => (hH t).keeps n hn)
    (fun n hn e he => by rw [hend n hn e he.le, neg_one_mul]) (angle := angle)
    (fun n hn => by
      rw [hangle n hn]
      exact continuous_const.mul ((hLc n hn).comp (continuous_id.prodMk continuous_const)))
    (fun n hn => by simp [hangle n hn, hL0])
    (fun n hn t _ => by
      have e := hL n hn t 0
      rw [mul_zero, Circle.exp_zero] at e
      have h := (hH t).rightInvOn (slotPoint_mem n (e := ((1 : Circle) : ℂ)) (by simp)).2
      rw [e] at h
      rw [hangle n hn]
      simpa using h)
  choose φ hφc hφ0 _ hφ using g10
  have hsym : ∀ t, IsSlotSymmetry S (G t) (G' t) := fun t =>
    ⟨g1 t, g2 t, g3 t, g4 t, g5.comp (continuousOn_const.prodMk continuousOn_id)
      fun x hx => ⟨trivial, hx⟩, g6.comp (continuousOn_const.prodMk continuousOn_id)
      fun x hx => ⟨trivial, hx⟩, fun n hn => g9 n hn t⟩
  let θ : Fin 4 → ℝ → ℝ := fun n t => if hn : n ∈ S then φ n hn t else 0
  have hθ : ∀ n (hn : n ∈ S), θ n = φ n hn := fun n hn => by funext t; simp [θ, hn]
  have hrig : ∀ n (hn : n ∈ S) t, ∀ e : ℂ, ‖e‖ = 1 →
      G t (slotPoint n e, -1) = (slotPoint n (Complex.exp (φ n hn t * Complex.I) * e), -1) :=
    fun n hn t e he => by
    have h := ((g9 n hn t).1.apply_slotTurn false he.le).1
    simp only [slotFlip, cond_false] at h
    rw [h, hφ n hn t e he]
  refine ⟨G, G', θ, hsym, g5, g6, g7, fun x hx => (g8 x hx).trans (h1 hx), fun n hn => ?_⟩
  rw [hθ n hn]
  refine ⟨hφc n hn, hφ0 n hn, ?_, hrig n hn⟩
  have h := hrig n hn 1 1 (by simp)
  rw [g8 _ (slotPoint_mem n (e := 1) (by simp)).2, hend n hn 1 (by simp), mul_one] at h
  exact (slotPoint_injective n (Prod.ext_iff.1 h).1).symm

theorem slotAt_pair (p : Fin 3) : slotAt p.castSucc + 16 ≤ slotAt p.succ := by
  obtain ⟨e0, e1, e2, e3⟩ := slotAt_eq
  fin_cases p <;> simp [e0, e1, e2, e3] <;> norm_num

theorem crossTwist_slotPoint (p : Fin 3) (m : Fin 4) {e : ℂ} (he : ‖e‖ ≤ 1) :
    crossTwist p (slotPoint m e, -1) =
      (slotPoint (Equiv.swap p.castSucc p.succ m) e, -1) := by
  simpa [slotPoint] using crossTwist_slot p m he

/-- **Every cross has a match of nodes.** -/
theorem nonempty_crossMatch (high d : Bool) :
    Nonempty (CrossMatch (threeSlots d) (crossColumn high d)) := by
  obtain ⟨r, t₀, k, k', hrS, hrfix, hpS, hqS, hall, ht, hA, hB, hg1, hg2, hg3⟩ :=
    exists_crossGaps high d
  set p := crossColumn high d
  set S := threeSlots d
  set sw := Equiv.swap p.castSucc p.succ
  have hpq : p.castSucc ≠ p.succ := fun e => by
    have := congrArg Fin.val e; simp at this
  have hr : r ≠ p.castSucc ∧ r ≠ p.succ := by
    constructor <;> rintro rfl
    · exact hpq.symm (by simpa [sw] using hrfix)
    · exact hpq (by simpa [sw] using hrfix)
  have hswS : ∀ m ∈ S, sw m ∈ S := fun m hm => by
    rcases hall m hm with rfl | rfl | rfl
    · rwa [hrfix]
    · simpa [sw] using hqS
    · simpa [sw] using hpS
  have hc : slotAt r ∈ Icc (0 : ℝ) 150 :=
    ⟨by linarith [(slotAt_mem r).1], by linarith [(slotAt_mem r).2]⟩
  set c := slotAt r
  set A := slotAt p.castSucc - 8 + t₀
  set B := slotAt p.succ + 8 + t₀
  have hpq' := slotAt_pair p
  have hAB : A < B := by simp only [A, B]; linarith
  obtain ⟨G, hG, hGf⟩ := exists_rimReversal hc hA hAB hB
  obtain ⟨s1, s2, s3, s4, s5⟩ :
      (∀ {u}, u ≤ c + 8 → rimSwap c A B u = 2 * c + 300 - u) ∧
      (∀ {u}, u ∈ Icc A B → rimSwap c A B u = A + B - u) ∧
      (∀ {u}, c + 292 ≤ u → rimSwap c A B u = 2 * c + 300 - u) ∧
      (∀ {u}, u ∈ Icc (c + 8) A → rimSwap c A B u ∈ Icc B (c + 292)) ∧
      (∀ {u}, u ∈ Icc B (c + 292) → rimSwap c A B u ∈ Icc (c + 8) A) :=
    ⟨fun {u} => (rimSwap_eq hA hAB hB).1, fun {u} => (rimSwap_eq hA hAB hB).2.1,
      fun {u} => (rimSwap_eq hA hAB hB).2.2.1, fun {u} => (rimSwap_eq hA hAB hB).2.2.2.1,
      fun {u} => (rimSwap_eq hA hAB hB).2.2.2.2⟩
  have hloop : ∀ m (a : ℝ), |a| ≤ 1 →
      rimLoop (slotAt m + 8 * a + t₀) = rimLoop (slotAt m + 8 * a) := fun m a ha => by
    obtain ⟨a1, a2⟩ := abs_le.1 ha
    rcases ht with h | h <;> rw [h]
    · rw [add_zero]
    · exact rimLoop_add (by linarith [(slotAt_mem m).1]) (by linarith [(slotAt_mem m).2])
  have hfoot : ∀ m ∈ S, ∀ a : ℝ, |a| ≤ 1 →
      G (rimLoop (slotAt m + 8 * a)) = rimLoop (slotAt (sw m) + 8 * -a) := fun m hm a ha => by
    obtain ⟨a1, a2⟩ := abs_le.1 ha
    rcases hall m hm with rfl | rfl | rfl
    · rw [hrfix]
      rcases le_total 0 a with h | h
      · rw [hGf _ ⟨by linarith, by linarith⟩, s1 (by linarith),
          show 2 * c + 300 - (c + 8 * a) = c + 8 * -a + 300 by ring]
        exact rimLoop_add (by linarith [(slotAt_mem m).1]) (by linarith [(slotAt_mem m).2])
      · rw [← rimLoop_add (u := c + 8 * a) (by linarith [(slotAt_mem m).1])
            (by linarith [(slotAt_mem m).2]), hGf _ ⟨by linarith, by linarith⟩,
          s3 (by linarith), show 2 * c + 300 - (c + 8 * a + 300) = c + 8 * -a by ring]
    · rw [← hloop _ a ha, hGf _ ⟨by linarith, by linarith⟩, s2 ⟨by linarith, by linarith⟩,
        show A + B - (slotAt p.castSucc + 8 * a + t₀) = slotAt p.succ + 8 * -a + t₀ by
          simp only [A, B]; ring, hloop _ _ (by rwa [abs_neg])]
      simp [sw]
    · rw [← hloop _ a ha, hGf _ ⟨by linarith, by linarith⟩, s2 ⟨by linarith, by linarith⟩,
        show A + B - (slotAt p.succ + 8 * a + t₀) = slotAt p.castSucc + 8 * -a + t₀ by
          simp only [A, B]; ring, hloop _ _ (by rwa [abs_neg])]
      simp [sw]
  obtain ⟨plane, R, hplc, hplb, hRc, hRs, hplf, hplr⟩ :=
    exists_reversedNode hswS (fun m => Equiv.swap_apply_self _ _ m) G hG hfoot
  obtain ⟨K, hKc, hK0, hK1, hK⟩ := exists_crossFamily p
  have hK1' : ∀ m, crossCentre p 1 m = slotCentre (sw m) := fun m => exchangeCentre_one _ _ _
  -- the symmetry after the reversal
  set g : Shell ≃ₜ Shell := K 1 * R⁻¹
  have hgs : ∀ m ∈ S, ∀ e : ℂ, ‖e‖ ≤ 1 →
      shellExtend g (slotPoint m e, -1) = (slotPoint m (-e), -1) := fun m hm e he => by
    have hn : ‖-e‖ ≤ 1 := by rwa [norm_neg]
    have h : R ⟨_, (slotPoint_mem (sw m) hn).2⟩ = ⟨_, (slotPoint_mem m he).2⟩ := by
      refine Subtype.ext ?_
      rw [← shellExtend_of_mem R, hRs _ (hswS m hm) _ hn, neg_neg, Equiv.swap_apply_self]
    rw [shellExtend_of_mem _ (slotPoint_mem m he).2, Homeomorph.mul_apply,
      show R⁻¹ _ = ⟨_, (slotPoint_mem (sw m) hn).2⟩ from R.symm_apply_eq.2 h.symm, hK1,
      crossTwist_slotPoint p _ hn, Equiv.swap_apply_self]
  have hgs' : ∀ m ∈ S, ∀ e : ℂ, ‖e‖ ≤ 1 →
      shellExtend g⁻¹ (slotPoint m e, -1) = (slotPoint m (-e), -1) := fun m hm e he => by
    have hn : ‖-e‖ ≤ 1 := by rwa [norm_neg]
    have h := hgs m hm _ hn
    rw [neg_neg] at h
    rw [← h, leftInvOn_shellExtend g (slotPoint_mem m hn).2]
  have hsym : IsSlotSymmetry S (shellExtend g) (shellExtend g⁻¹) :=
    ⟨mapsTo_shellExtend _, mapsTo_shellExtend _, leftInvOn_shellExtend _,
      by simpa using leftInvOn_shellExtend g⁻¹, continuousOn_shellExtend _,
      continuousOn_shellExtend _, fun m hm =>
        ⟨fun e he => ⟨-e, by rwa [norm_neg], fun h => by rwa [norm_neg], hgs m hm e he⟩,
          fun e he => ⟨-e, by rwa [norm_neg], fun h => by rwa [norm_neg], hgs' m hm e he⟩⟩⟩
  have hcard : S.card = 3 := by simp only [S]; cases d <;> rfl
  obtain ⟨H, H', θ, hH, hHc, hHc', hH0, hH1, hθ⟩ :=
    exists_halfTurnedIsotopy (.inr hcard) hsym hgs
  have hH1' : ∀ x : Shell, H 1 (R x) = (K 1 x : ℂ × ℝ) := fun x => by
    rw [hH1 (R x).2, shellExtend_of_mem _ (R x).2, Homeomorph.mul_apply,
      show R⁻¹ _ = x from R.symm_apply_apply x]
  have hRm : ∀ m ∈ S, ∀ e : ℂ, ‖e‖ ≤ 1 →
      (R (planeShell (slotCentre m + 4 * e)) : ℂ × ℝ) = (slotPoint (sw m) (-e), -1) :=
    fun m hm e he => by
    rw [← hRs m hm e he, ← planeShell_slot m he, shellExtend_of_mem _ (planeShell _).2]
  -- what two slots are turned together, along a stretch of the circle
  have hrel : ∀ (m n : Fin 4), m ∈ S → n ∈ S → m ≠ n → ∀ (l l' x y : ℝ), |x| = 4 → |y| = 4 →
      rimLoop l = rimLoop (slotAt m + 2 * x) → rimLoop l' = rimLoop (slotAt n + 2 * y) →
      ∀ (lo hi k k' lo' hi' : ℝ), InGap k m n lo hi → InGap k' (sw m) (sw n) lo' hi' →
      l ∈ Icc lo hi → l' ∈ Icc lo hi → (∀ u ∈ Icc lo hi, u ∈ Icc c (c + 300) ∧
        rimSwap c A B u ∈ Icc lo' hi') →
      ∀ corr : ℝ, (∀ e : ℝ, |e| = 4 →
        (logChange fun t => crossCentre p t m - crossCentre p t n + e).im =
          lineAngle (slotCentre (sw m) - slotCentre (sw n) + e) -
            lineAngle (slotCentre m - slotCentre n + e) + corr) →
        θ (sw m) 1 + θ (sw n) 1 = -(2 * corr) := by
    intro m n hm hn hmn l l' x y hx hy hl hl' lo hi k k' lo' hi' hgap hgap' hlm hl'm hswap corr
      hmove
    set u : I → ℝ := fun s => l + (s : ℝ) * (l' - l)
    have hu : ∀ s, u s ∈ Icc lo hi := fun s => by
      obtain ⟨s0, s1⟩ := s.2
      exact ⟨by simp only [u]; nlinarith [hlm.1, hl'm.1],
        by simp only [u]; nlinarith [hlm.2, hl'm.2]⟩
    set α : I → Shell := fun s => ⟨nodeShellPoint S true (rimLoop (u s) : ℂ), coneHalf_subset _
      ((sideHoles_eq_inter _ _).subset (nodeShellPoint_mem true (rimBall (rimLoop (u s))))).1⟩
    have hR : ∀ s, (R (α s) : ℂ × ℝ) =
        nodeShellPoint S false (rimLoop (rimSwap c A B (u s)) : ℂ) := fun s => by
      rw [← shellExtend_of_mem R (α s).2]
      show shellExtend R (usedNodeCoord S true _) = _
      rw [hRc true _ ((bijOn_nodeChart S).mapsTo (mem_closedBall_zero_iff.2
        (mem_sphere_zero_iff_norm.1 (rimLoop (u s)).2).le)), hplr, hGf _ (hswap _ (hu s)).1]
      rfl
    have hfootPt : ∀ j ∈ S, ∀ z : ℝ, |z| = 4 → nodeShellPoint S true
        (rimLoop (slotAt j + 2 * z) : ℂ) = planeShell (slotCentre j + z) := fun j hj z hz => by
      have hz' : |z / 4| = 1 := by rw [abs_div, hz]; norm_num
      rw [show slotAt j + 2 * z = slotAt j + 8 * (z / 4) by ring,
        nodeShellPoint_rimLoop hj hz'.le]
      have e : ((slotPoint j ⟨z / 4, sideSign true * √(1 - (z / 4) ^ 2)⟩, -1) : ℂ × ℝ) =
          (slotPoint j ((z : ℂ) / 4), -1) := by
        rw [← sq_abs (z / 4), hz']
        congr 2
        apply Complex.ext <;> simp
      rw [e, ← planeShell_slot j (e := (z : ℂ) / 4) (by
        rw [norm_div, norm_real, Real.norm_eq_abs, hz]; simp),
        mul_div_cancel₀ _ (by norm_num : (4 : ℂ) ≠ 0)]
    refine turns_add (π' := sw) (R := R) (K := K) hH hHc hH0 hH1' hθ hKc hK0 hK hK1' hm hn
      (hswS m hm) (hswS n hn) (sw.injective.ne hmn) hx hy (hRm m hm) (hRm n hn) (α := α)
      ?_ (fun s => (nodeShellPoint_mem true (rimBall (rimLoop (u s)))).1)
      (fun s => by rw [hR]; exact (nodeShellPoint_mem false (rimBall (rimLoop _))).1) ?_ ?_
      (k := k) (k' := k') (fun s => ?_) (fun s => ?_) hmove
    · exact (((continuous_usedNodeCoord S true).comp (continuous_nodeChart S)).comp
        (continuous_subtype_val.comp (continuous_rimLoop.comp (by fun_prop)))).subtype_mk _
    · refine Subtype.ext ?_
      simp only [α, u, Icc.coe_zero, zero_mul, add_zero, hl]
      exact hfootPt m hm x hx
    · refine Subtype.ext ?_
      simp only [α, u, Icc.coe_one, one_mul, add_sub_cancel, hl']
      exact hfootPt n hn y hy
    · obtain ⟨h1, h2⟩ := hgap.signs (hu s) S true
      exact ⟨fun w hw => h1 w (congrArg Subtype.val hw).symm, h2⟩
    · obtain ⟨h1, h2⟩ := hgap'.signs (hswap _ (hu s)).2 S false
      exact ⟨fun w hw => h1 w ((congrArg Subtype.val hw).symm.trans (hR s)),
        fun hw => h2 ((hR s).symm.trans hw)⟩
  have hlo : ∀ m, rimLoop (slotAt m - 8 + t₀) = rimLoop (slotAt m + 2 * -4) ∧
      rimLoop (slotAt m + 8 + t₀) = rimLoop (slotAt m + 2 * 4) := fun m => by
    have h1 := hloop m (-1) (by simp)
    have h2 := hloop m 1 (by simp)
    constructor <;> ring_nf at h1 h2 ⊢ <;> assumption
  have hsr : sw r = r := hrfix
  have hsp : sw p.castSucc = p.succ := Equiv.swap_apply_left _ _
  have hsq : sw p.succ = p.castSucc := Equiv.swap_apply_right _ _
  have r1 := hrel r p.castSucc hrS hpS hr.1 (c + 8) A 4 (-4) (by norm_num) (by norm_num)
    (by norm_num [c]) (hlo _).1 (c + 8) A k k' B (c + 292) hg1 (by rwa [hsr, hsp])
    ⟨le_rfl, hA.le⟩ ⟨hA.le, le_rfl⟩
    (fun u hu => ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, s4 hu⟩) 0
    (im_logChange_apart (apart_third hr (.inl rfl)))
  have r2 := hrel r p.succ hrS hqS hr.2 (c + 292) B (-4) 4 (by norm_num) (by norm_num)
    (by
      rw [show c + 292 = c - 8 + 300 by ring,
        rimLoop_add (by linarith [(slotAt_mem r).1]) (by linarith [(slotAt_mem r).2])]
      simp only [c]; ring_nf)
    (hlo _).2 B (c + 292) k' k (c + 8) A hg2 (by rwa [hsr, hsq])
    ⟨hB.le, le_rfl⟩ ⟨le_rfl, hB.le⟩
    (fun u hu => ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, s5 hu⟩) 0
    (im_logChange_apart (apart_third hr (.inr rfl)))
  have hg3' : InGap (-1) p.succ p.castSucc (slotAt p.castSucc + 8 + t₀)
      (slotAt p.succ - 8 + t₀) := by
    obtain ⟨g1, g2, g3⟩ := hg3
    refine ⟨g1, g2, fun u hu => ?_⟩
    obtain ⟨a1, a2, a3⟩ := g3 u hu
    exact ⟨fun h => by rw [mul_comm (u - slotAt p.succ)]; exact a1 h,
      fun h => by rw [mul_comm (u - 300 - slotAt p.succ)]; exact a2 h, a3⟩
  have r3 := hrel p.castSucc p.succ hpS hqS hpq (slotAt p.castSucc + 8 + t₀)
    (slotAt p.succ - 8 + t₀) 4 (-4) (by norm_num) (by norm_num) (hlo _).2 (hlo _).1
    (slotAt p.castSucc + 8 + t₀) (slotAt p.succ - 8 + t₀) (-1) (-1)
    (slotAt p.castSucc + 8 + t₀) (slotAt p.succ - 8 + t₀) hg3 (by rwa [hsp, hsq])
    ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    (fun u hu => by
      have hm : u ∈ Icc A B := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      refine ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
      rw [s2 hm]
      exact ⟨by linarith [hu.2], by linarith [hu.1]⟩) (-π)
    (fun e he => by rw [hsp, hsq]; exact im_logChange_pair p e he)
  rw [hsr, hsp] at r1
  rw [hsr, hsq] at r2
  rw [hsp, hsq] at r3
  refine ⟨{
    plane := plane, isotopy := H, isotopyInv := H', continuousOn_plane := hplc,
    bijOn_plane := hplb, isSlotSymmetry := hH, continuousOn_isotopy := hHc,
    continuousOn_isotopyInv := hHc', isotopy_zero := hH0,
    coord := fun b q hq => ?_,
    isotopy_point := fun m hm e he =>
      (hH1 (slotPoint_mem m he).2).trans (hgs m hm e he),
    plane_foot := hplf, angle := θ, continuous_angle := fun m hm => (hθ m hm).1,
    angle_zero := fun m hm => (hθ m hm).2.1, angle_one := fun m hm => ?_,
    isotopy_angle := fun m hm t _ => by
      simpa using (hθ m hm).2.2.2 t 1 (by simp) }⟩
  · have hx : usedNodeCoord S b q ∈ coneBoundaryModel false := coneHalf_subset b
      ((sideHoles_eq_inter _ _).subset ((bijOn_usedNodeCoord S b).mapsTo hq)).1
    have h := hH1' ⟨_, hx⟩
    rw [hK1] at h
    rw [← h, (hH 1).leftInvOn (R ⟨_, hx⟩).2, ← hRc b q hq, shellExtend_of_mem _ hx]
  · rcases hall m hm with rfl | rfl | rfl
    · rw [if_pos hrfix]; linarith
    · rw [if_neg (by rw [Equiv.swap_apply_left]; exact hpq.symm)]; linarith
    · rw [if_neg (by rw [Equiv.swap_apply_right]; exact hpq)]; linarith

end Canon.CraneYetter

end
