import Canon.Lemmas.BranchedCover.ThreeFold.ArcShape
import Canon.Lemmas.CassonGordon.SliceExterior.BoundaryCoordinates
import Mathlib.Topology.Order.IntermediateValue

/-!
# Pushing the boundary of the exterior onto the sphere

Off the core of its solid torus the boundary of the root cover of the exterior of a disc is
pushed, inside the cover of the punctured ball, onto the cover of the sphere off the knot: along
the rays outside the flat part, and inside it along the rays of the disc while the fibre
coordinate shrinks in proportion to the radius.

## Main results

* `Knot.ConicalTube.CutFunction.exists_boundaryPush`: the pushing.
-/

open Set Metric Function Filter Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Knot.ConicalTube.CutFunction

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {E : ConicalTube K}
  (G : CutFunction E) {n : ℕ}

/-- Outside the flat part the pushing is radial. -/
def outerPush (t : ℝ) (q : EuclideanSpace ℝ (Fin 4) × ℂ) : EuclideanSpace ℝ (Fin 4) × ℂ :=
  ((1 - t + t / ‖q.1‖) • q.1, q.2)

variable (E) in
/-- On the flat part the pushing follows the rays of the disc. -/
def innerPush (n : ℕ) (t : ℝ) (z : ℂ) (v : Circle) : EuclideanSpace ℝ (Fin 4) × ℂ :=
  (E.toFun (((1 - t) * shellRadius E + t / ‖z‖) • z,
      ((((1 - t) + t * ‖z‖) * levelRadius : ℝ) : ℂ) * (v : ℂ) ^ n),
    ((((1 - t) + t * ‖z‖) ^ (n⁻¹ : ℝ) * rootRadius n : ℝ) : ℂ) * v)

theorem outerPush_mem {t : I} {q : EuclideanSpace ℝ (Fin 4) × ℂ}
    (hq : q ∈ G.rootExteriorBoundary n) (hq0 : q.2 ≠ 0) (hy : shellRadius E ≤ ‖q.1‖) :
    outerPush t q ∈ G.rootPunctured n := by
  have h0 : 0 < ‖q.1‖ := (shellRadius_pos E).trans_le hy
  have h1 : ‖q.1‖ < 1 := G.norm_lt_one_of_mem_exterior hq.1.ge
  have hc1 : 1 ≤ 1 / ‖q.1‖ := (one_le_div h0).2 h1.le
  have hc : 1 ≤ 1 - (t : ℝ) + t / ‖q.1‖ := by
    have := mul_le_mul_of_nonneg_left hc1 t.2.1
    rw [mul_one_div, mul_one] at this
    linarith
  have hnorm : ‖(1 - (t : ℝ) + t / ‖q.1‖) • q.1‖ = (1 - t) * ‖q.1‖ + t := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), add_mul, div_mul_cancel₀ _ h0.ne']
  refine ⟨⟨?_, ?_⟩, hq0⟩
  · dsimp only [outerPush]
    rw [hnorm]
    nlinarith [t.2.1, t.2.2]
  · dsimp only [outerPush]
    rw [G.toFun_smul (by linarith) hy (hy.trans (le_mul_of_one_le_left h0.le hc))]
    exact hq.2

theorem innerFactor_mem {t : I} {z : ℂ} (hz : z ≠ 0) (hz1 : ‖z‖ ≤ 1) :
    (1 - (t : ℝ)) + t * ‖z‖ ∈ Ioc (0 : ℝ) 1 := by
  have h0 := norm_pos_iff.2 hz
  refine ⟨?_, by nlinarith [t.2.1]⟩
  rcases t.2.2.eq_or_lt with h | h
  · rw [h]; simpa using hz
  · nlinarith [t.2.1]

theorem innerPush_mem (hn : n ≠ 0) {t : I} {z : ℂ} (hz : z ≠ 0) (hz1 : ‖z‖ ≤ 1) (v : Circle) :
    innerPush E n t z v ∈ G.rootPunctured n := by
  obtain ⟨hμ0, hμ1⟩ := innerFactor_mem (t := t) hz hz1
  set μ := (1 - (t : ℝ)) + t * ‖z‖
  have h0 := norm_pos_iff.2 hz
  have hw : ‖((μ * levelRadius : ℝ) : ℂ) * (v : ℂ) ^ n‖ < 1 / 2 := by
    rw [norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hμ0.le levelRadius_pos.le)]
    nlinarith [levelRadius_lt, levelRadius_pos]
  refine ⟨⟨?_, ?_⟩, mul_ne_zero (Complex.ofReal_ne_zero.2
    (mul_ne_zero (Real.rpow_pos_of_pos hμ0 _).ne' rootRadius_pos.ne')) (Circle.coe_ne_zero v)⟩
  · refine (norm_toFun_le E (hw.trans (by norm_num))).trans
      (max_le ?_ (by linarith [E.δ_pos]))
    rw [norm_smul, Real.norm_of_nonneg (add_nonneg (mul_nonneg (sub_nonneg.2 t.2.2)
      (shellRadius_pos E).le) (div_nonneg t.2.1 h0.le)), add_mul, div_mul_cancel₀ _ h0.ne']
    have h2 : shellRadius E * ‖z‖ ≤ 1 :=
      mul_le_one₀ (shellRadius_lt_one E).le h0.le hz1
    nlinarith [t.2.1, t.2.2]
  · dsimp only [innerPush]
    rw [G.apply_tube _ _ hw, mul_pow, ← Complex.ofReal_pow, mul_pow,
      Real.rpow_inv_natCast_pow hμ0.le hn, rootRadius_pow hn]

/-- On the rim the two pushings agree. -/
theorem innerPush_eq_outerPush (hn : n ≠ 0) (t : I) {q : closedBall (0 : ℂ) 1 × Circle}
    (hq : ‖(q.1 : ℂ)‖ = 1) :
    innerPush E n t q.1 q.2 = outerPush t (G.boundaryDisc hn q).1 := by
  have hw : ‖(levelRadius : ℂ) * (q.2 : ℂ) ^ n‖ < 1 := by
    rw [norm_levelRadius_mul]; linarith [levelRadius_lt]
  have hs := shellRadius_pos E
  have hδs : 1 - E.δ ≤ shellRadius E := by simp only [shellRadius]; linarith [E.δ_pos]
  have hrad : ∀ c : ℝ, shellRadius E ≤ c → E.toFun (c • (q.1 : ℂ), levelRadius * (q.2 : ℂ) ^ n) =
      c • E.toFun ((q.1 : ℂ), levelRadius * (q.2 : ℂ) ^ n) := fun c hc => by
    have hn' : ‖c • (q.1 : ℂ)‖ = c := by
      rw [norm_smul, hq, mul_one, Real.norm_of_nonneg (hs.le.trans hc)]
    rw [E.radial _ _ (by rw [hn']; exact hδs.trans hc) hw, hn', inv_smul_smul₀ (hs.trans_le hc).ne']
  have hnorm : ‖E.toFun (shellRadius E • (q.1 : ℂ), levelRadius * (q.2 : ℂ) ^ n)‖ =
      shellRadius E := by
    rw [E.norm_apply (by rw [norm_smul, hq, mul_one, Real.norm_of_nonneg hs.le]; exact hδs) hw,
      norm_smul, hq, mul_one, Real.norm_of_nonneg hs.le]
  have hc : shellRadius E ≤ (1 - (t : ℝ)) * shellRadius E + t / 1 := by
    nlinarith [t.2.1, shellRadius_lt_one E]
  refine Prod.ext ?_ (by simp [innerPush, outerPush, hq, boundaryDisc])
  change E.toFun (_, _) = (1 - (t : ℝ) + t / ‖(G.boundaryDisc hn q).1.1‖) • _
  simp only [hq, mul_one, sub_add_cancel, one_mul]
  rw [hrad _ hc]
  change _ = (1 - (t : ℝ) + t / ‖E.toFun (shellRadius E • (q.1 : ℂ), _)‖) •
    E.toFun (shellRadius E • (q.1 : ℂ), _)
  rw [hnorm, hrad _ le_rfl, smul_smul]
  congr 1
  rw [add_mul, div_mul_cancel₀ _ hs.ne', div_one]

/-- **The pushing.** -/
theorem exists_boundaryPush (hn : n ≠ 0) :
    ∃ Φ : C(I × ↥(CassonGordon.tubeCore (G.boundaryTube hn))ᶜ, ↥(G.rootPunctured n)),
      (∀ x, (Φ (0, x)).1 = x.1.1) ∧ (∀ x, ‖(Φ (1, x)).1.1‖ = 1) ∧
      Injective (fun x => Φ (1, x)) ∧
      (∀ q ∈ G.rootPunctured n, ‖q.1‖ = 1 → ∃ x, (Φ (1, x)).1 = q) ∧
      ∀ (s : I) (u v : Circle), 0 < (s : ℝ) → ∀ x : ↥(CassonGordon.tubeCore (G.boundaryTube hn))ᶜ,
        (x : ↥(G.rootExteriorBoundary n)) = G.boundaryTube hn ((s : ℝ) • (u : ℂ), v) →
          (Φ (1, x)).1 = (E.toFun ((u : ℂ), ((squeeze s * levelRadius : ℝ) : ℂ) * (v : ℂ) ^ n),
            (((squeeze s) ^ (n⁻¹ : ℝ) * rootRadius n : ℝ) : ℂ) * v) := by
  classical
  set S := (CassonGordon.tubeCore (G.boundaryTube hn))ᶜ with hS
  let e := (G.isClosedEmbedding_boundaryDisc hn).isEmbedding.toHomeomorph
  have hne : ∀ (x : S) (h : (x : ↥(G.rootExteriorBoundary n)) ∈ range (G.boundaryDisc hn)),
      ((e.symm ⟨_, h⟩).1 : ℂ) ≠ 0 := fun x h h0 => x.2 (by
    have h1 := (G.mem_tubeCore_iff hn (e.symm ⟨_, h⟩)).2 h0
    rwa [show G.boundaryDisc hn (e.symm ⟨_, h⟩) = x from
      congrArg Subtype.val (e.apply_symm_apply ⟨_, h⟩)] at h1)
  have hout : ∀ x : ↥(G.rootExteriorBoundary n), x ∉ range (G.boundaryDisc hn) →
      shellRadius E < ‖x.1.1‖ := fun x hx =>
    lt_of_not_ge fun h => hx (G.exists_boundaryDisc_eq hn h)
  have hroot : ∀ x : ↥(G.rootExteriorBoundary n), x.1.2 ≠ 0 := fun x =>
    (G.rootExterior_subset_punctured n hn (G.rootExteriorBoundary_subset n x.2)).2
  let raw : I × S → EuclideanSpace ℝ (Fin 4) × ℂ := fun p =>
    if h : (p.2 : ↥(G.rootExteriorBoundary n)) ∈ range (G.boundaryDisc hn) then
      innerPush E n p.1 (e.symm ⟨_, h⟩).1 (e.symm ⟨_, h⟩).2
    else outerPush p.1 p.2.1.1
  have hmem : ∀ p, raw p ∈ G.rootPunctured n := fun p => by
    by_cases h : (p.2 : ↥(G.rootExteriorBoundary n)) ∈ range (G.boundaryDisc hn)
    · simp only [raw, dif_pos h]
      exact G.innerPush_mem hn (hne _ h) (mem_closedBall_zero_iff.1 (e.symm ⟨_, h⟩).1.2) _
    · simp only [raw, dif_neg h]
      exact G.outerPush_mem p.2.1.2 (hroot _) (hout _ h).le
  have hin : ∀ (t : I) (x : S) q, G.boundaryDisc hn q = x →
      raw (t, x) = innerPush E n t q.1 q.2 := fun t x q hq => by
    have h : (x : ↥(G.rootExteriorBoundary n)) ∈ range (G.boundaryDisc hn) := ⟨q, hq⟩
    simp only [raw, dif_pos h]
    rw [show e.symm ⟨_, h⟩ = q from
      (Homeomorph.symm_apply_eq e).2 (Subtype.ext hq.symm)]
  have houter : ∀ (t : I) (x : S), shellRadius E ≤ ‖x.1.1.1‖ → raw (t, x) = outerPush t x.1.1 := by
    intro t x hx
    by_cases h : (x : ↥(G.rootExteriorBoundary n)) ∈ range (G.boundaryDisc hn)
    · obtain ⟨q, hq⟩ := h
      rw [hin t x q hq, ← hq]
      exact G.innerPush_eq_outerPush hn t
        (G.norm_eq_one_of_shellRadius_le hn (by rw [hq]; exact hx))
    · exact dif_neg h
  have hcont : Continuous raw := by
    rw [← continuousOn_univ, show (univ : Set (I × S)) =
      {p | (p.2 : ↥(G.rootExteriorBoundary n)) ∈ range (G.boundaryDisc hn)} ∪
        {p | shellRadius E ≤ ‖p.2.1.1.1‖} from (eq_univ_of_forall fun p => by
        by_cases h : (p.2 : ↥(G.rootExteriorBoundary n)) ∈ range (G.boundaryDisc hn)
        · exact Or.inl h
        · exact Or.inr (hout _ h).le).symm]
    have hy : Continuous fun p : I × S => p.2.1.1.1 := by fun_prop
    refine ContinuousOn.union_of_isClosed ?_ ?_
      ((G.isClosedEmbedding_boundaryDisc hn).isClosed_range.preimage (by fun_prop))
      (isClosed_le continuous_const hy.norm)
    · rw [continuousOn_iff_continuous_domRestrict]
      let D := {p : I × S | (p.2 : ↥(G.rootExteriorBoundary n)) ∈ range (G.boundaryDisc hn)}
      let co : D → closedBall (0 : ℂ) 1 × Circle := fun p => e.symm ⟨p.1.2, p.2⟩
      have hco : Continuous co := e.symm.continuous.comp
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
      have hco0 : ∀ p : D, ((co p).1 : ℂ) ≠ 0 := fun p => hne p.1.2 p.2
      have hz : Continuous fun p : D => ((co p).1 : ℂ) := continuous_subtype_val.comp hco.fst
      have hv : Continuous fun p : D => ((co p).2 : ℂ) := continuous_subtype_val.comp hco.snd
      have ht : Continuous fun p : D => (p.1.1 : ℝ) := by fun_prop
      have hμ : Continuous fun p : D => (1 - (p.1.1 : ℝ)) + p.1.1 * ‖((co p).1 : ℂ)‖ :=
        (continuous_const.sub ht).add (ht.mul hz.norm)
      refine Continuous.congr (Continuous.prodMk ?_ ?_) fun p =>
        (hin p.1.1 p.1.2 (co p) (congrArg Subtype.val (e.apply_symm_apply ⟨p.1.2, p.2⟩))).symm
      · refine E.contDiffOn.continuousOn.comp_continuous (Continuous.prodMk
          ((((continuous_const.sub ht).mul continuous_const).add
            (ht.div₀ hz.norm fun p => norm_ne_zero_iff.2 (hco0 p))).smul hz)
          ((Complex.continuous_ofReal.comp (hμ.mul continuous_const)).mul (hv.pow n)))
          fun p => ⟨mem_univ _, mem_ball_zero_iff.2 ?_⟩
        obtain ⟨h0, h1⟩ := innerFactor_mem (t := p.1.1) (hco0 p)
          (mem_closedBall_zero_iff.1 (co p).1.2)
        simp only
        rw [norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg h0.le levelRadius_pos.le)]
        nlinarith [levelRadius_lt, levelRadius_pos]
      · exact (Complex.continuous_ofReal.comp
          (((Real.continuous_rpow_const (by positivity)).comp hμ).mul continuous_const)).mul hv
    · refine ContinuousOn.congr (f := fun p : I × S => outerPush p.1 p.2.1.1) ?_
        fun p hp => houter p.1 p.2 hp
      have hd : ContinuousOn (fun p : I × S => (p.1 : ℝ) / ‖p.2.1.1.1‖)
          {p | shellRadius E ≤ ‖p.2.1.1.1‖} :=
        (by fun_prop : Continuous fun p : I × S => (p.1 : ℝ)).continuousOn.div
          hy.norm.continuousOn fun p hp => ((shellRadius_pos E).trans_le hp).ne'
      exact (((by fun_prop : Continuous fun p : I × S => 1 - (p.1 : ℝ)).continuousOn.add hd).smul
        hy.continuousOn).prodMk (by fun_prop)
  refine ⟨⟨fun p => ⟨raw p, hmem p⟩, hcont.subtype_mk _⟩, fun x => ?_, fun x => ?_, ?_, ?_, ?_⟩
  · change raw (0, x) = _
    by_cases h : (x : ↥(G.rootExteriorBoundary n)) ∈ range (G.boundaryDisc hn)
    · obtain ⟨q, hq⟩ := h
      rw [hin 0 x q hq, ← hq]
      simp [innerPush, boundaryDisc]
    · rw [houter 0 x (hout _ h).le]
      simp [outerPush]
  · change ‖(raw (1, x)).1‖ = 1
    by_cases h : (x : ↥(G.rootExteriorBoundary n)) ∈ range (G.boundaryDisc hn)
    · obtain ⟨q, hq⟩ := h
      have hz0 : (q.1 : ℂ) ≠ 0 := fun h0 =>
        x.2 (hq ▸ (G.mem_tubeCore_iff hn q).2 h0)
      have hz1 := mem_closedBall_zero_iff.1 q.1.2
      rw [hin 1 x q hq]
      simp only [innerPush, Icc.coe_one, sub_self, zero_mul, zero_add, one_mul, one_div]
      have hu : ‖‖(q.1 : ℂ)‖⁻¹ • (q.1 : ℂ)‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz0)]
      rw [E.norm_apply (by rw [hu]; linarith [E.δ_pos]) ?_, hu]
      rw [norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) levelRadius_pos.le)]
      nlinarith [levelRadius_lt, levelRadius_pos, norm_nonneg (q.1 : ℂ)]
    · rw [houter 1 x (hout _ h).le]
      simp only [outerPush, Icc.coe_one, sub_self, zero_add, one_div, norm_smul, norm_inv,
        norm_norm]
      exact inv_mul_cancel₀ ((shellRadius_pos E).trans (hout _ h)).ne'
  · intro x x' hxx
    replace hxx : raw (1, x) = raw (1, x') := congrArg Subtype.val hxx
    -- the inner points are those of small cut function
    have hcase : ∀ y : S, shellRadius E ≤ ‖y.1.1.1‖ ∨ ∃ q, G.boundaryDisc hn q = y ∧
        (q.1 : ℂ) ≠ 0 ∧ ‖G.toFun (raw (1, y)).1‖ < levelRadius := by
      intro y
      by_cases h : shellRadius E ≤ ‖y.1.1.1‖
      · exact Or.inl h
      · obtain ⟨q, hq⟩ := G.exists_boundaryDisc_eq hn (not_le.1 h).le
        have hz0 : (q.1 : ℂ) ≠ 0 := fun h0 => y.2 (hq ▸ (G.mem_tubeCore_iff hn q).2 h0)
        have hz1 : ‖(q.1 : ℂ)‖ < 1 := by
          refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 q.1.2) fun h1 => h ?_
          rw [← hq]
          change shellRadius E ≤ ‖E.toFun (shellRadius E • (q.1 : ℂ), _)‖
          have h3 : ‖shellRadius E • (q.1 : ℂ)‖ = shellRadius E := by
            rw [norm_smul, h1, mul_one, Real.norm_of_nonneg (shellRadius_pos E).le]
          rw [E.norm_apply (by rw [h3]; simp only [shellRadius]; linarith [E.δ_pos])
            (by rw [norm_levelRadius_mul]; linarith [levelRadius_lt]), h3]
        refine Or.inr ⟨q, hq, hz0, ?_⟩
        rw [hin 1 y q hq]
        simp only [innerPush, Icc.coe_one, sub_self, zero_mul, zero_add, one_mul, one_div]
        have hw : ‖((‖(q.1 : ℂ)‖ * levelRadius : ℝ) : ℂ) * (q.2 : ℂ) ^ n‖ =
            ‖(q.1 : ℂ)‖ * levelRadius := by
          rw [norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) levelRadius_pos.le)]
        rw [G.apply_tube _ _ (by rw [hw]; nlinarith [levelRadius_lt, levelRadius_pos]), hw]
        exact mul_lt_of_lt_one_left levelRadius_pos hz1
    have hG : ∀ y : S, shellRadius E ≤ ‖y.1.1.1‖ →
        G.toFun (raw (1, y)).1 = G.toFun y.1.1.1 := fun y hy => by
      rw [houter 1 y hy]
      simp only [outerPush, Icc.coe_one, sub_self, zero_add, one_div]
      exact G.radial _ hy
    rcases hcase x with hx | ⟨q, hq, hz0, hx⟩ <;> rcases hcase x' with hx' | ⟨q', hq', hz0', hx'⟩
    · rw [houter 1 x hx, houter 1 x' hx'] at hxx
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxx
      simp only [outerPush, Icc.coe_one, sub_self, zero_add, one_div] at h1 h2
      obtain ⟨hl, hp⟩ := x.1.2
      obtain ⟨hl', hp'⟩ := x'.1.2
      have hGe : G.toFun x.1.1.1 = G.toFun x'.1.1.1 := by rw [← hp, ← hp', h2]
      have hd : E.depth x.1.1.1 = E.depth x'.1.1.1 := by
        have h := hl.trans hl'.symm
        rw [level, level, hGe] at h
        refine mul_right_cancel₀ (fun h0 => ?_) h
        rw [level, h0, mul_zero] at hl'
        norm_num at hl'
      have hin1 : ∀ y : S, shellRadius E ≤ ‖y.1.1.1‖ →
          (1 - ‖y.1.1.1‖ ^ 2) / (1 - (1 - E.δ / 2) ^ 2) ∈ Icc (0 : ℝ) 1 := fun y hy => by
        have h1 := G.norm_lt_one_of_mem_exterior y.1.2.1.ge
        refine ⟨div_nonneg (by nlinarith [norm_nonneg y.1.1.1]) E.depthDen_pos.le,
          (div_le_one E.depthDen_pos).2 ?_⟩
        nlinarith [shellRadius_pos E, show shellRadius E = 1 - E.δ / 2 from rfl]
      have hsq := BranchedCover.strictMonoOn_smoothTransition.injOn (hin1 x hx) (hin1 x' hx') hd
      rw [div_left_inj' E.depthDen_pos.ne', sub_right_inj] at hsq
      have hnn := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq
      rw [hnn] at h1
      exact Subtype.ext (Subtype.ext (Prod.ext
        (smul_right_injective _ (inv_ne_zero ((shellRadius_pos E).trans_le hx').ne') h1) h2))
    · rw [← hxx, hG x hx] at hx'
      exact absurd hx' (not_lt.2 (G.levelRadius_le_norm x.1.2.1))
    · rw [hxx, hG x' hx'] at hx
      exact absurd hx (not_lt.2 (G.levelRadius_le_norm x'.1.2.1))
    · rw [hin 1 x q hq, hin 1 x' q' hq'] at hxx
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxx
      simp only [innerPush, Icc.coe_one, sub_self, zero_mul, zero_add, one_mul, one_div] at h1 h2
      have hz := mem_closedBall_zero_iff.1 q.1.2
      have hz' := mem_closedBall_zero_iff.1 q'.1.2
      have hnn : ‖(q.1 : ℂ)‖ = ‖(q'.1 : ℂ)‖ := by
        have h := congrArg norm h2
        simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (rootRadius_pos (n := n)),
          abs_of_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 hz0) _),
          abs_of_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 hz0') _)] at h
        exact Real.rpow_left_injOn (inv_ne_zero (Nat.cast_ne_zero.2 hn)) (norm_nonneg _)
          (norm_nonneg _) (mul_right_cancel₀ rootRadius_pos.ne' h)
      rw [hnn] at h1 h2
      have hv : q.2 = q'.2 := Circle.coe_injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.2
        (mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 hz0') _) rootRadius_pos).ne') h2)
      have hw : ∀ a : ℂ, (a, ((‖(q'.1 : ℂ)‖ * levelRadius : ℝ) : ℂ) * (q'.2 : ℂ) ^ n) ∈
          (univ : Set ℂ) ×ˢ ball (0 : ℂ) 1 := fun a => ⟨mem_univ _, mem_ball_zero_iff.2 (by
        rw [norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) levelRadius_pos.le)]
        nlinarith [levelRadius_lt, levelRadius_pos, norm_nonneg (q'.1 : ℂ)])⟩
      rw [hv] at h1
      have hzz := smul_right_injective ℂ (inv_ne_zero (norm_ne_zero_iff.2 hz0'))
        (Prod.ext_iff.1 (E.injOn (hw _) (hw _) h1)).1
      exact Subtype.ext (hq.symm.trans
        ((congrArg (G.boundaryDisc hn) (Prod.ext (Subtype.ext hzz) hv)).trans hq'))
  · rintro ⟨Y, ξ⟩ ⟨⟨-, hpow⟩, hξ0⟩ hY
    dsimp only at hpow hY hξ0
    rcases lt_or_ge ‖G.toFun Y‖ levelRadius with hlt | hge
    · obtain ⟨z₀, w, hw, rfl⟩ := G.mem_tube Y (hlt.trans levelRadius_lt)
      rw [G.apply_tube z₀ w (by linarith)] at hlt hpow
      have hz₀ : ‖z₀‖ = 1 := by
        rw [← norm_eq_of_shellRadius_le E (w := w) (by linarith)
          (hY ▸ (shellRadius_lt_one E).le), hY]
      set μ := ‖w‖ / levelRadius
      have hw0 : w ≠ 0 := fun h => hξ0 ((pow_eq_zero_iff hn).1 (by rw [hpow, h]))
      have hμ : μ ∈ Ioc (0 : ℝ) 1 := ⟨div_pos (norm_pos_iff.2 hw0) levelRadius_pos,
        (div_le_one levelRadius_pos).2 hlt.le⟩
      have hn1 : ‖μ • z₀‖ = μ := by rw [norm_smul, hz₀, mul_one, Real.norm_of_nonneg hμ.1.le]
      let q : closedBall (0 : ℂ) 1 × Circle :=
        (⟨μ • z₀, mem_closedBall_zero_iff.2 (hn1.trans_le hμ.2)⟩, Complex.circleArg ξ)
      have hq : G.boundaryDisc hn q ∈ S := fun h =>
        smul_ne_zero hμ.1.ne' (fun h0 => by simp [h0] at hz₀) ((G.mem_tubeCore_iff hn q).1 h)
      refine ⟨⟨_, hq⟩, (hin 1 ⟨_, hq⟩ q rfl).trans ?_⟩
      simp only [q, innerPush, Icc.coe_one, sub_self, zero_mul, zero_add, one_mul, one_div, hn1]
      have hξn : ‖ξ‖ = μ ^ (n⁻¹ : ℝ) * rootRadius n := by
        refine (pow_left_inj₀ (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg hμ.1.le _)
          rootRadius_pos.le) hn).1 ?_
        rw [← norm_pow, hpow, mul_pow, Real.rpow_inv_natCast_pow hμ.1.le hn, rootRadius_pow hn,
          div_mul_cancel₀ _ levelRadius_pos.ne']
      rw [← hξn, Complex.norm_mul_circleArg, inv_smul_smul₀ hμ.1.ne']
      refine Prod.ext (congrArg (fun b => E.toFun (z₀, b)) ?_) rfl
      have hμr : ((μ * levelRadius : ℝ) : ℂ) = (‖ξ‖ : ℂ) ^ n := by
        rw [← Complex.ofReal_pow, hξn, mul_pow, Real.rpow_inv_natCast_pow hμ.1.le hn,
          rootRadius_pow hn]
      rw [hμr, ← mul_pow, Complex.norm_mul_circleArg, hpow]
    · have hY0 : Y ≠ 0 := fun h => by simp [h] at hY
      let F : ℝ → ℝ := fun s => E.depthProfile s * Real.smoothTransition (64 * ‖G.toFun Y‖ ^ 2)
      have hD : Continuous E.depthProfile :=
        Real.smoothTransition.continuous.comp
          ((continuous_const.sub (continuous_pow 2)).div_const _)
      obtain ⟨s, hs, hFs⟩ : ∃ s ∈ Icc (shellRadius E) 1, F s = 1 / 2 := by
        refine intermediate_value_Icc' (shellRadius_lt_one E).le
          (hD.mul continuous_const).continuousOn ⟨?_, ?_⟩
        · change E.depthProfile 1 * _ ≤ (1 / 2 : ℝ)
          rw [E.depthProfile_of_one_le le_rfl, zero_mul]
          norm_num
        · change (1 / 2 : ℝ) ≤ E.depthProfile (shellRadius E) * _
          rw [E.depthProfile_of_le (shellRadius_pos E).le le_rfl, one_mul]
          refine ((smoothTransition_eq_half_iff levelRadius_pos.le).2 rfl).symm.trans_le
            (Real.smoothTransition.monotone ?_)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ levelRadius_pos.le hge 2) (by norm_num)
      have hs0 : 0 < s := (shellRadius_pos E).trans_le hs.1
      have hns : ‖s • Y‖ = s := by rw [norm_smul, hY, mul_one, Real.norm_of_nonneg hs0.le]
      have hGs : G.toFun (s • Y) = G.toFun Y :=
        G.toFun_smul hs0 (hY ▸ (shellRadius_lt_one E).le) (by rw [hY, mul_one]; exact hs.1)
      let x : ↥(G.rootExteriorBoundary n) := ⟨(s • Y, ξ), by
        refine ⟨?_, by rw [hGs]; exact hpow⟩
        rw [level, depth, hns, hGs]
        exact hFs⟩
      have hx : x ∈ S := by
        rintro ⟨v, hv⟩
        let q₀ : closedBall (0 : ℂ) 1 × Circle :=
          (⟨OpenPartialHomeomorph.univUnitBall (0 : ℂ), ball_subset_closedBall
            (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ _))⟩, v)
        have hv' : G.boundaryDisc hn q₀ = x := hv
        have h := G.norm_eq_one_of_shellRadius_le hn (q := q₀)
          (le_of_le_of_eq (hs.1.trans_eq hns.symm)
            (congrArg (fun y : ↥(G.rootExteriorBoundary n) => ‖y.1.1‖) hv'.symm :))
        simp [q₀] at h
      refine ⟨⟨x, hx⟩, (houter 1 ⟨x, hx⟩ (hs.1.trans_eq hns.symm)).trans ?_⟩
      simp only [outerPush, x, Icc.coe_one, sub_self, zero_add, one_div, hns,
        inv_smul_smul₀ hs0.ne']
  · intro s u v hs x hx
    have hσ : 0 < squeeze s := mul_pos hs (by positivity)
    let q : closedBall (0 : ℂ) 1 × Circle :=
      (⟨OpenPartialHomeomorph.univUnitBall ((s : ℝ) • (u : ℂ)), ball_subset_closedBall
        (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ _))⟩, v)
    refine (hin 1 x q hx.symm).trans ?_
    have hq : (q.1 : ℂ) = squeeze s • (u : ℂ) := by
      change OpenPartialHomeomorph.univUnitBall ((s : ℝ) • (u : ℂ)) = _
      rw [OpenPartialHomeomorph.univUnitBall_apply, squeeze, norm_smul, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg s.2.1, smul_smul, mul_comm]
    simp only [innerPush, Icc.coe_one, sub_self, zero_mul, zero_add, one_mul, one_div, hq,
      norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hσ.le, inv_smul_smul₀ hσ.ne']
    rfl

end Knot.ConicalTube.CutFunction
