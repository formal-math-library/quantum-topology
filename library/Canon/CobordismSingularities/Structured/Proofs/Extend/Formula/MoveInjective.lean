import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.BandSources
import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Diffeo
import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.MovedCorner

/-!
# The moved points and vectors determine the sources

Over one vector of the stratum and at one radial coordinate of the band, the isotopy with its
witness determines the free part, as does the interpolation without witness: at its end the new
link vectors at full time are bijections, and where it runs without witness nothing is to move.

## Main results

* `CobordismSingularities.Extend.IsStage.freePart_eq_of_movedPoint_eq`: the moved points.
* `CobordismSingularities.Extend.IsStage.freePart_eq_zero_of_curveVector`: the moved vectors.
-/

open Filter HigherBord Set Topology
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ} {X : SingularityShape n k} {i : Fin k}
  {R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x}
  {W : ℝ} {τ A C : (Fin (l + 1) → ℝ) → ℝ}
  {G : Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ}
  {p : X.toStructured.Tuple m K l} {j : Fin ((i : ℕ) + 1)} {β : Fin m}
  {q q' : FamilyVector n l × PointVector} {zS : X.toStructured.Graph i.succ l} {a b : ℝ}
  (h : IsStage X i R W τ A C G p) (hX : ∀ i x, X.IsLink i x) (hk : k ≤ n)
  (hq : q ∈ wallSource p i j β) (hS : zS ∈ p.strata i.succ β) (hzS : zS.1 = q.1)

include h in
/-- The time of a stage may be replaced by full time. -/
theorem IsStage.timeOne : IsStage X i R W (fun _ => 1) A C G p :=
  { h with
    contDiff := ⟨contDiff_const, h.contDiff.2.1, h.contDiff.2.2⟩
    mem_Icc := fun s => ⟨⟨zero_le_one, le_rfl⟩, (h.mem_Icc s).2.1, (h.mem_Icc s).2.2⟩ }

include h in
/-- At full time and on the wall the new link curve is the retracted value of the approximation
along the vector. -/
theorem IsStage.reCurve_timeOne (x : (X.toStructured.bundle i.succ).Base)
    (q : FamilyVector n l × PointVector) (t : ℝ) :
    reCurve X i R W (fun _ => 1) G x j β (bandVector p i j β q 0 0) q.2 t =
      linkProj k i (retract X i R x j
        (approxValue i W G j β (lineMap (bandVector p i j β q 0 0) t))) := by
  have h0 : bandProfile W ((lineMap (bandVector p i j β q 0 0) t).1 (radialCoord k i)) = 1 :=
    bandProfile_eq_one h.pos (by
      simp only [lineMap_bandVector, Function.update_self, mul_zero, add_zero, abs_zero]
      linarith [h.pos])
  simp only [reCurve, reSegment, h0, mul_one, sub_self, zero_smul, zero_add, one_smul]

include h hq hS hzS in
/-- The point of the new link vector at full time. -/
theorem IsStage.reLink_timeOne_fst :
    (reLink X i R W (fun _ => 1) G p j β (bandVector p i j β q 0 0)).1 =
      linkProj k i (retract X i R zS.2.proj j (sourceApprox i W G p j β q)) := by
  rw [reLink_bandVector hq hS hzS]
  show reCurve X i R W _ G zS.2.proj j β _ q.2 0 = _
  rw [h.reCurve_timeOne, lineMap_zero, approxValue_bandVector hq]

include h hX hk hq hS hzS in
/-- Where a bump vanishes the target keeps the coordinates outside the slots. -/
theorem IsStage.retract_sourceApprox_eq_of_small {μ : ℕ} (hμ : μ < i)
    (hsmall : |freePart k i (wallFun p i j β q).1 (radialCoord k μ)| ≤ W / 8 / 2) {c : ℕ}
    (hc : c ∉ linkSlots k i μ) :
    retract X i R zS.2.proj j (sourceApprox i W G p j β q) c =
      freePart k i (wallFun p i j β q).1 c := by
  have hW := h.pos
  by_cases hj : (j : ℕ) ≤ μ
  · obtain ⟨-, -, -, hoff, -⟩ := h.retract_sourceApprox_band hX hk hq hS hzS (m' := ⟨μ, hμ⟩) hj (by
      rw [← freePart_radialCoord (i := i) ⟨μ, hμ⟩ (wallFun p i j β q).1]
      linarith [le_abs_self (freePart k i (wallFun p i j β q).1 (radialCoord k μ))])
    exact hoff c hc
  have hout : c ∉ range (linkCoord k i) ∨ c ∉ stratumCoords k (j : ℕ) := by
    by_contra hn
    push Not at hn
    exact hc ((mem_linkSlots_iff_of_range hn.1).2 (stratumCoords_anti (by omega) hn.2))
  rw [retract_eq_zero hX (h.sourceApprox_mem hq hS hzS) hout, freePart_eq_indicator i.isLt.le]
  by_cases hr : c ∈ range (linkCoord k i)
  · rw [indicator_of_mem hr]
    obtain ⟨z, hz, hzq⟩ :=
      bandVector_mem h.flat (isRegularLink_toStructured hk hX i j) hq le_rfl hW 0
    have h0 := (p.2.2.1 _ β z hz c (hout.resolve_left fun h => h hr)).1
    rw [hzq, bandVector_zero hq] at h0
    exact h0.symm
  · rw [indicator_of_notMem hr]

include h in
/-- The witness comes with full spreading. -/
theorem IsStage.spreadWeight_of_witnessAmount {s : ExtSimplex l} {σ : ℝ}
    (hc : witnessAmount (C s.1) σ ≠ 0) :
    witnessAmount (C s.1) σ ≠ 0 ∧ spreadWeight (A s.1) σ = 1 := by
  refine ⟨hc, (spreadWeight_eq hc).trans (h.spread_of_witness s fun hC => hc ?_)⟩
  simp [witnessAmount, hC]

include h in
/-- While the interpolation runs without witness nothing is to move. -/
theorem IsStage.still_of_witnessAmount_eq_zero {s : ExtSimplex l} {σ : ℝ}
    (hc : witnessAmount (C s.1) σ = 0) (h0 : stepWeight σ ≠ 0) (h1 : stepWeight σ ≠ 1) :
    (∀ j β (a : ℕ → ℝ) (b : TotalInf n l), b.2.2 = s → G j β a b = a) ∧
      ∀ j β, ∀ q ∈ wallSource p i j β, q.1.1.2.2 = s →
        freePart k i (wallFun p i j β q).1 = linkEmb k i q.2.1 ∧
          freePart k i (wallFun p i j β q).2 = linkEmb k i q.2.2 :=
  h.still s (by rw [← witnessAmount_eq (C := C s.1) h0 h1, hc]; exact zero_ne_one)

include h hX hq hS hzS in
/-- The moved free part of a point in the band is the isotopy. -/
theorem IsStage.freePart_movedPoint_bandVector :
    freePart k i (movedPoint X i R W τ A C G zS.2.proj j β (bandVector p i j β q a b).1) =
      isotopy k i (W / 8) (spreadWeight (A q.1.1.2.2.1) (τ q.1.1.2.2.1 * bandProfile (W / 4) a))
        (witnessAmount (C q.1.1.2.2.1) (τ q.1.1.2.2.1 * bandProfile (W / 4) a))
        (stepWeight (τ q.1.1.2.2.1 * bandProfile (W / 4) a))
        (freePart k i (wallFun p i j β q).1)
        (retract X i R zS.2.proj j (sourceApprox i W G p j β q)) := by
  have hval := approxValue_bandVector (G := G) (W := W) hq a b
  set σ := τ q.1.1.2.2.1 * bandProfile (W / 4) a
  set I := isotopy k i (W / 8) (spreadWeight (A q.1.1.2.2.1) σ) (witnessAmount (C q.1.1.2.2.1) σ)
    (stepWeight σ) (freePart k i (wallFun p i j β q).1)
    (retract X i R zS.2.proj j (sourceApprox i W G p j β q))
  have hI : ∀ c ∉ range (linkCoord k i), I c = 0 := fun c hc => by
    have hb : ∀ b, blockCoord k i b ≠ c := fun b hb => hc (by
      rw [← hb]
      exact (blockCoord_mem_coords (i := i) (Nat.le_of_lt_succ j.isLt) b).1)
    simp only [I]
    rw [isotopy_of_forall_ne _ _ _ _ _ _ hb,
      retract_eq_zero hX (h.sourceApprox_mem hq hS hzS) (Or.inl hc),
      freePart_eq_indicator i.isLt.le, indicator_of_notMem hc]
    ring
  have hm : movedPoint X i R W τ A C G zS.2.proj j β (bandVector p i j β q a b).1 =
      (bandVector p i j β q a b).1.1 - freePart k i (bandVector p i j β q a b).1.1 + I := by
    simp only [movedPoint, hval, (freePart_bandVector q a b).1, (bandVector_radial q a b).1]
    rfl
  rw [hm, freePart_eq_indicator i.isLt.le, indicator_add', indicator_sub',
    freePart_eq_indicator i.isLt.le, indicator_indicator, inter_self, sub_self, zero_add]
  exact indicator_eq_self.2 fun c hc => by_contra fun hn => hc (hI c hn)

include h hX hk hq hS hzS in
/-- **The moved point determines the free part.** -/
theorem IsStage.freePart_eq_of_movedPoint_eq (hq' : q' ∈ wallSource p i j β) (h1 : q.1 = q'.1)
    (h0 : q.1.2 = 0)
    (heq : freePart k i (movedPoint X i R W τ A C G zS.2.proj j β (bandVector p i j β q a 0).1) =
      freePart k i (movedPoint X i R W τ A C G zS.2.proj j β (bandVector p i j β q' a 0).1)) :
    freePart k i (wallFun p i j β q).1 = freePart k i (wallFun p i j β q').1 := by
  have hW := h.pos
  have hzS' : zS.1 = q'.1 := hzS.trans h1
  rw [h.freePart_movedPoint_bandVector hX hq hS hzS,
    h.freePart_movedPoint_bandVector hX hq' hS hzS', ← h1] at heq
  set σ := τ q.1.1.2.2.1 * bandProfile (W / 4) a
  refine eq_of_isotopy_eq i.isLt (show 0 < W / 8 by linarith)
    (fun μ hμ hs c hc => h.retract_sourceApprox_eq_of_small hX hk hq hS hzS hμ hs hc)
    (fun μ hμ hs c hc => h.retract_sourceApprox_eq_of_small hX hk hq' hS hzS' hμ hs hc) ?_ heq
  by_cases hc : witnessAmount (C q.1.1.2.2.1) σ = 0
  swap
  · exact Or.inl (h.spreadWeight_of_witnessAmount hc)
  refine Or.inr ⟨hc, fun hx => ?_⟩
  by_cases ht0 : stepWeight σ = 0
  · simpa [ht0] using hx
  by_cases ht1 : stepWeight σ = 1
  · simp only [ht1, sub_self, zero_smul, one_smul, zero_add] at hx
    have hreg := isRegularLink_toStructured hk hX i j
    have hz := zero_mem_wallSource hreg hq
    have hz' := zero_mem_wallSource hreg hq'
    have hinj := (h.timeOne.bijOn_reLink hX hk j β q.1 0 0).injOn
    have key : ∀ q ∈ wallSource p i j β, q.1.2 = 0 → ∀ hzS : zS.1 = q.1,
        (q.1, (q.2.1, 0)) ∈ wallSource p i j β ∧
        reLink X i R W (fun _ => 1) G p j β (bandVector p i j β (q.1, (q.2.1, 0)) 0 0) =
          (linkProj k i (retract X i R zS.2.proj j (sourceApprox i W G p j β q)), 0) := by
      intro q hq hq0 hzS
      have hz : (q.1, (q.2.1, 0)) ∈ wallSource p i j β := by
        have := zero_mem_wallSource hreg hq
        rwa [← hq0] at this
      refine ⟨hz, Prod.ext ?_ ?_⟩
      · rw [← h.reLink_timeOne_fst hq hS hzS]
        exact reLink_fst_eq hz hq rfl rfl 0 0 0
      · have := h.timeOne.reLink_smul_add hX hk hz hz rfl rfl 0 0 0 0 0
        rw [show q.1 = (q.1.1, 0) from Prod.ext rfl hq0]
        simpa using this
    obtain ⟨ha, ha'⟩ := key q hq h0 hzS
    obtain ⟨hb, hb'⟩ := key q' hq' (h1 ▸ h0) hzS'
    rw [← h1] at hb hb'
    have := hinj (show (q.2.1, 0) ∈ {e | (q.1, e) ∈ wallSource p i j β} from ha)
      (show (q'.2.1, 0) ∈ {e | (q.1, e) ∈ wallSource p i j β} from hb)
      (ha'.trans ((congrArg (fun v => (linkProj k i v, (0 : ℕ → ℝ))) hx).trans hb'.symm))
    rw [wallFun_fst_eq hq hq' (congrArg Prod.fst h1) (congrArg Prod.fst this :)]
  obtain ⟨hG, hp⟩ := h.still_of_witnessAmount_eq_zero hc ht0 ht1
  have key : ∀ q₁ ∈ wallSource p i j β, zS.1 = q₁.1 →
      retract X i R zS.2.proj j (sourceApprox i W G p j β q₁) =
        freePart k i (wallFun p i j β q₁).1 := fun q₁ hq₁ hz₁ => by
    have hs : q₁.1.1.2.2 = q.1.1.2.2 := by rw [← hz₁, hzS]
    rw [sourceApprox, hG j β _ (squashPoint k i W q₁.1.1) hs, (hp j β q₁ hq₁ hs).1]
    exact retract_linkEmb hX hk (mem_linkVectors_of_mem_wallSource hq₁ hS hz₁)
  rw [key q hq hzS, key q' hq' hzS'] at hx
  simpa [← add_smul] using hx

include h hX hk hq hS hzS in
/-- **The moved vector determines the free part of a vector.** -/
theorem IsStage.freePart_eq_zero_of_curveVector (h0 : q.1.2 = 0)
    (heq : ∀ c ∈ range (linkCoord k i), (curveVector fun t => movedPoint X i R W τ A C G zS.2.proj
      j β (lineMap (bandVector p i j β q a 0) t)).2 c = 0) :
    freePart k i (wallFun p i j β q).2 = 0 := by
  classical
  have hW := h.pos
  set x := zS.2.proj
  set s := q.1.1.2.2
  set σ := τ s.1 * bandProfile (W / 4) a
  set z := bandVector p i j β q a 0
  set qf := freePart k i (wallFun p i j β q).1
  set vf := freePart k i (wallFun p i j β q).2
  obtain ⟨hz1, hz2⟩ : freePart k i z.1.1 = qf ∧ freePart k i z.2.1 = vf := freePart_bandVector q a 0
  let e : ℝ → ℕ → ℝ := fun t => retract X i R x j (approxValue i W G j β (lineMap z t))
  let u : ℕ → ℝ := fun c => deriv (fun t => e t c) 0
  have hfree : ∀ t, freePart k i (lineMap z t).1 = qf + t • vf := fun t => by
    rw [show (lineMap z t).1 = z.1.1 + t • z.2.1 from rfl, freePart_add i.isLt.le,
      freePart_smul i.isLt.le, hz1, hz2]
  have hrad : ∀ t, (lineMap z t).1 (radialCoord k i) = a := fun t => by
    simp [lineMap, z, bandVector_radial]
  obtain ⟨he0, -, hev⟩ := h.retract_curve hX hk (a := a) (b := (0 : ℝ)) hq hS hzS
  have hd : ∀ c, HasDerivAt (fun t => e t c) (u c) 0 := fun c =>
    (differentiableAt_retract (fun d => h.differentiableAt_approxValue hX hk hq a 0 d)
      hev.self_of_nhds c).hasDerivAt
  have he0' : e 0 = retract X i R x j (sourceApprox i W G p j β q) := by
    simp only [e, z, lineMap_zero, approxValue_bandVector hq]
  have huout : ∀ c, c ∉ range (linkCoord k i) ∨ c ∉ stratumCoords k (j : ℕ) → u c = 0 :=
    fun c hc => by
      have h1 : (fun t => e t c) =ᶠ[𝓝 0] fun _ => (0 : ℝ) :=
        hev.mono fun t ht => retract_eq_zero hX ht hc
      exact h1.deriv_eq.trans (deriv_const 0 0)
  -- the velocity is the rate of the isotopy
  have hrate : ∀ c, HasDerivAt (fun t => isotopy k i (W / 8) (spreadWeight (A s.1) σ)
      (witnessAmount (C s.1) σ) (stepWeight σ) (qf + t • vf) (e t) c)
      (isotopyRate k i (W / 8) (spreadWeight (A s.1) σ) (witnessAmount (C s.1) σ) (stepWeight σ)
        qf vf u c) 0 := fun c => by
    have hsub := hasDerivAt_isotopy_sub (k := k) (i := (i : ℕ)) (W / 8)
      (a := fun _ => spreadWeight (A s.1) σ) (c := fun _ => witnessAmount (C s.1) σ)
      (t := fun _ => stepWeight σ) (q := fun t => qf + t • vf) (e := e)
      (e' := fun t => e 0 + t • u) continuousAt_const continuousAt_const
      (by simp) (fun p => by
        have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (u p)).const_add (e 0 p)
        simpa using (hd p).fun_sub h1) c
    have := (hasDerivAt_isotopy (k := k) (i := (i : ℕ)) (W / 8) (spreadWeight (A s.1) σ)
      (witnessAmount (C s.1) σ) (stepWeight σ) qf vf (e 0) u c).fun_add hsub
    simp only [add_zero, add_sub_cancel] at this
    exact this
  have hmoved : ∀ t c, movedPoint X i R W τ A C G x j β (lineMap z t) c =
      ((lineMap z t).1 c - (qf + t • vf) c) + isotopy k i (W / 8) (spreadWeight (A s.1) σ)
        (witnessAmount (C s.1) σ) (stepWeight σ) (qf + t • vf) (e t) c := fun t c => by
    simp only [movedPoint, hfree, hrad]
    rfl
  have hzero : isotopyRate k i (W / 8) (spreadWeight (A s.1) σ) (witnessAmount (C s.1) σ)
      (stepWeight σ) qf vf u = 0 := by
    funext c
    by_cases hc : c ∈ range (linkCoord k i)
    · refine Eq.trans ?_ (heq c hc)
      show _ = deriv (fun t => movedPoint X i R W τ A C G x j β (lineMap z t) c) 0
      refine ((hrate c).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).deriv.symm
      have hl := congrFun (hfree t) c
      rw [freePart_eq_indicator i.isLt.le, indicator_of_mem hc] at hl
      simp [hmoved, hl]
    · have hb : ∀ b, blockCoord k i b ≠ c := fun b hb => hc (by
        rw [← hb]
        exact (blockCoord_mem_coords (i := i) (Nat.le_of_lt_succ j.isLt) b).1)
      have hv0 : vf c = 0 := by
        simp only [vf, freePart_eq_indicator i.isLt.le, indicator_of_notMem hc]
      simp [isotopyRate, spread_of_forall_ne _ _ hb, witnessRate_of_forall_ne _ _ _ hb, hv0,
        huout c (Or.inl hc)]
  -- at full time the velocity of the target is the new link vector
  set κ := reLink X i R W (fun _ => 1) G p j β (bandVector p i j β q 0 0)
  have hu : u = linkEmb k i κ.2 := by
    funext c
    by_cases hc : c ∈ range (linkCoord k i)
    · obtain ⟨d, rfl⟩ := hc
      rw [linkEmb_apply_linkCoord i.isLt.le]
      simp only [κ]
      rw [reLink_bandVector hq hS hzS]
      refine congrArg (fun f : ℝ → ℝ => deriv f 0) (funext fun t => ?_)
      rw [h.reCurve_timeOne]
      simp only [e, z, linkProj, lineMap_bandVector, approxValue_update]
      rfl
    · rw [huout c (Or.inl hc), linkEmb_eq_zero fun d hd => hc ⟨d, hd⟩]
  have hsmall : ∀ μ < (i : ℕ), |qf (radialCoord k μ)| ≤ W / 8 / 2 →
      ∀ c ∉ linkSlots k i μ, u c = vf c := by
    intro μ hμ hs c hc
    by_cases hj : (j : ℕ) ≤ μ
    · have hlt : (wallFun p i j β q).1 (radialCoord k μ) < W / 2 := by
        have := freePart_radialCoord (i := i) ⟨μ, hμ⟩ (wallFun p i j β q).1
        rw [← this]
        linarith [le_abs_self (qf (radialCoord k μ))]
      let m' : Fin (i : ℕ) := ⟨μ, hμ⟩
      obtain ⟨eS, hqS, -, hE2, hκ⟩ := h.timeOne.exists_reLink_band hX hk hq (m' := m') hj hlt 0 0
      obtain ⟨eS', hqS', ⟨-, hi2⟩, ⟨-, hd2⟩, -⟩ :=
        exists_band_source h.flat hW h.straight hX hk m' hj hq (by linarith)
      have g1 := congrFun hE2 c
      have g2 := congrFun (indicator_linkSlots_of_mem_linkVectors hX
        (mem_linkVectors_of_mem_wallSource hqS' hS hzS)).2 c
      have g3 := congrFun hi2 c
      have g4 := congrFun hd2 c
      have g5 := congrFun (indicator_linkSlots_of_mem_linkVectors hX
        (mem_linkVectors_of_mem_wallSource
          (h.timeOne.reLink_mem hX hk hqS 0 0) hS hzS)).2 c
      have hc' : c ∉ linkSlots k i m' := hc
      simp only [indicator_of_notMem hc'] at g1 g2 g3 g5
      simp only [Pi.sub_apply, ← g2, ← g3, sub_zero] at g4
      have e1 : u c = linkEmb k i q.2.2 c - linkEmb k i eS.2 c +
          linkEmb k i (reLink X i R W (fun _ => 1) G p m'.succ β
            (bandVector p i m'.succ β (q.1, eS) 0 0)).2 c := by
        rw [hu, show κ = _ from hκ]
        simp only [Prod.snd_add, Prod.snd_sub, linkEmb_add i.isLt.le, linkEmb_sub i.isLt.le,
          Pi.add_apply, Pi.sub_apply]
      rw [e1, ← g1, ← g5]
      change _ = freePart k i (wallFun p i j β q).2 c
      linarith [g4]
    · have hout : c ∉ range (linkCoord k i) ∨ c ∉ stratumCoords k (j : ℕ) := by
        by_contra hn
        push Not at hn
        exact hc ((mem_linkSlots_iff_of_range hn.1).2 (stratumCoords_anti (by omega) hn.2))
      rw [huout c hout]
      by_cases hr : c ∈ range (linkCoord k i)
      · obtain ⟨w, hw, hwq⟩ :=
          bandVector_mem h.flat (isRegularLink_toStructured hk hX i j) hq le_rfl hW 0
        have h2 := (p.2.2.1 _ β w hw c (hout.resolve_left fun h => h hr)).2
        rw [hwq, bandVector_zero hq] at h2
        simp only [vf, freePart_eq_indicator i.isLt.le, indicator_of_mem hr]
        exact h2.symm
      · simp only [vf, freePart_eq_indicator i.isLt.le, indicator_of_notMem hr]
  refine eq_zero_of_isotopyRate_eq_zero i.isLt (show 0 < W / 8 by linarith) hsmall ?_ hzero
  by_cases hc : witnessAmount (C s.1) σ = 0
  swap
  · exact Or.inl (h.spreadWeight_of_witnessAmount hc)
  refine Or.inr ⟨hc, fun hx => ?_⟩
  by_cases ht0 : stepWeight σ = 0
  · simpa [ht0] using hx
  by_cases ht1 : stepWeight σ = 1
  · simp only [ht1, sub_self, zero_smul, one_smul, zero_add] at hx
    have hκ2 : κ.2 = 0 := funext fun d => by
      have := congrFun (hu.symm.trans hx) (linkCoord k i d)
      rwa [linkEmb_apply_linkCoord i.isLt.le] at this
    have hreg := isRegularLink_toStructured hk hX i j
    have hz : (q.1, (q.2.1, 0)) ∈ wallSource p i j β := by
      have := zero_mem_wallSource hreg hq
      rwa [← h0] at this
    have hκ0 : (reLink X i R W (fun _ => 1) G p j β
        (bandVector p i j β (q.1, (q.2.1, 0)) 0 0)).2 = 0 := by
      have := h.timeOne.reLink_smul_add hX hk hz hz rfl rfl 0 0 0 0 0
      rw [show q.1 = (q.1.1, 0) from Prod.ext rfl h0]
      simpa using this
    have hinj := (h.timeOne.bijOn_reLink hX hk j β q.1 0 0).injOn
      (show q.2 ∈ {e | (q.1, e) ∈ wallSource p i j β} from hq)
      (show (q.2.1, 0) ∈ {e | (q.1, e) ∈ wallSource p i j β} from hz)
      (Prod.ext (reLink_fst_eq hq hz rfl rfl 0 0 0) (hκ2.trans hκ0.symm))
    have hv := congrArg Prod.snd (wallFun_smul_add hreg hq hq rfl rfl 0 0).2
    have hq0 : q = ((q.1.1, 0), (q.2.1, 0)) :=
      Prod.ext (Prod.ext rfl h0) hinj
    simp only [zero_smul, add_zero] at hv
    rw [← hq0] at hv
    show freePart k i (wallFun p i j β q).2 = 0
    rw [hv, freePart_eq_indicator i.isLt.le]
    exact indicator_zero' _
  obtain ⟨hG, hp⟩ := h.still_of_witnessAmount_eq_zero hc ht0 ht1
  obtain ⟨h2, h3⟩ := hp j β q hq rfl
  have huv : u = vf := funext fun c => by
    have hline : ∀ t : ℝ, approxValue i W G j β (lineMap z t) =
        linkEmb k i (q.2.1 + t • q.2.2) := fun t => by
      rw [approxValue, hG j β _ (squashPoint k i W (stratumPoint k i (lineMap z t))) rfl, hfree,
        linkEmb_add i.isLt.le, linkEmb_smul i.isLt.le,
        show qf = _ from h2, show vf = _ from h3]
    simp only [u, e, hline]
    rw [(hasDerivAt_retract_linkEmb hX hk (mem_linkVectors_of_mem_wallSource hq hS hzS) c).deriv]
    exact (congrFun h3 c).symm
  rw [huv, ← add_smul, sub_add_cancel, one_smul] at hx
  exact hx

end CobordismSingularities.Extend
