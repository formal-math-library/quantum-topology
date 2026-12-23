/-
Tubes around a framed tangle in the cube fill a bottom-top tangle.
-/
import Canon.Lemmas.FiniteTypeFoundations.Examples.CubeCobordism
import Canon.Lemmas.FiniteTypeFoundations.Topology.Filling.Exchange
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurgeryExists

/-!
# Fillings exist

The cube reglued along the tubes of the circles of a framed tangle, with the images of the tubes
of its arcs, is a bottom-top tangle filled by these tubes.  So every framed tangle with tubes is
a surgery presentation; nothing is asked of its linking numbers.

## Main results

* `FiniteTypeFoundations.AreTubesOf.exists_isFilledBy`.
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

variable {g f k : ℕ} {S : FramedTangleB (g + f) k} {K : ArcIndex g f → ℝ × ℂ → Space}
  {J : Fin k → ℝ × ℂ → Space}

/-- **Every system of tubes fills a bottom-top tangle.** -/
theorem AreTubesOf.exists_isFilledBy (hT : AreTubesOf S K J) :
    ∃ B : BottomTopTangle g f, IsFilledBy K J B := by
  classical
  have h2π : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  have htwo : ∀ {v : ℂ}, ‖v‖ < 1 → ‖(2 : ℂ) * v‖ ≤ 2 := fun hv => by
    rw [norm_mul]; norm_num; linarith
  have hcube : ∀ j t {w : ℂ}, ‖w‖ ≤ 2 → J j (t, w) ∈ standardCube := fun j t w hw =>
    openCube_subset_standardCube (hT.2.2.2.2.1 j t w hw).1
  have hJeq : ∀ {j j' t t'} {w w' : ℂ}, ‖w‖ ≤ 2 → ‖w'‖ ≤ 2 → J j (t, w) = J j' (t', w') →
      j = j' ∧ Int.fract t = Int.fract t' ∧ w = w' := fun {j j' t t' w w'} hw hw' h => by
    rw [← hT.periodic j hw t, ← hT.periodic j' hw' t'] at h
    simpa [Prod.ext_iff] using hT.2.2.2.2.2.2.1 (x₁ := (j, Int.fract t, w))
      ⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, hw⟩ (x₂ := (j', Int.fract t', w'))
      ⟨⟨Int.fract_nonneg t', Int.fract_lt_one t'⟩, hw'⟩ h
  let κ : Fin k → ℝ × ℂ → standardCube := fun j p =>
    if h : ‖p.2‖ < 1 then ⟨J j (p.1 / (2 * Real.pi), 2 * p.2), hcube j _ (htwo h)⟩
    else ⟨0, by simp [standardCube]⟩
  have hκ : ∀ j t {v : ℂ}, ‖v‖ < 1 → (κ j (t, v) : Space) = J j (t / (2 * Real.pi), 2 * v) :=
    fun j t v hv => by simp [κ, hv]
  have hκc : ∀ j, ContinuousOn (κ j) (univ ×ˢ ball (0 : ℂ) 1) := fun j => by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.congr ((hT.2.1 j).1.continuous.comp
      ((continuous_fst.div_const _).prodMk (continuous_const.mul continuous_snd))).continuousOn
      fun p hp => hκ j p.1 (mem_ball_zero_iff.1 hp.2)
  have hκi : ∀ x x', ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1,
      ∀ q' ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, κ x q = κ x' q' ↔ x = x' ∧ q.2 = q'.2 ∧
        Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I) := by
    rintro j j' ⟨t, v⟩ ⟨-, hv⟩ ⟨t', v'⟩ ⟨-, hv'⟩
    rw [mem_ball_zero_iff] at hv hv'
    rw [Subtype.ext_iff, hκ j t hv, hκ j' t' hv', ← Circle.coe_exp, ← Circle.coe_exp,
      Circle.coe_inj, Circle.exp_eq_exp]
    constructor
    · intro h
      obtain ⟨rfl, h1, h2⟩ := hJeq (htwo hv) (htwo hv') h
      obtain ⟨m, hm⟩ := Int.fract_eq_fract.1 h1
      refine ⟨rfl, mul_left_cancel₀ two_ne_zero h2, m, ?_⟩
      field_simp at hm
      linarith
    · rintro ⟨rfl, e : v = v', m, hm : t = t' + m * (2 * Real.pi)⟩
      subst e
      rw [← hT.periodic j (htwo hv) (t / (2 * Real.pi)),
        ← hT.periodic j (htwo hv) (t' / (2 * Real.pi))]
      congr 2
      rw [Int.fract_eq_fract]
      exact ⟨m, by rw [hm]; field_simp; ring⟩
  obtain ⟨N, -, -, φ, ν, ⟨hφ, ⟨hνc, hνi⟩, hνcore, hNall, hglue⟩, hparam⟩ :=
    cubeCobordism.exists_isSurgeryRelBoundary κ hκc hκi
  -- the exterior avoids the cores
  have hoff : ∀ q : cubeExterior J,
      (⟨q, q.2.1⟩ : standardCube) ∈ (Clasper.GraphClasper.tubeCores κ)ᶜ := fun q hm => by
    obtain ⟨j, t, e⟩ := by simpa [Clasper.GraphClasper.tubeCores] using hm
    refine q.2.2 (mem_iUnion.2 ⟨j, (t / (2 * Real.pi), 2 * (0 : ℂ)), by simp, ?_⟩)
    rw [← hκ j t (v := 0) (by simp)]
    exact congrArg Subtype.val e
  let h : C(cubeExterior J, N.carrier) :=
    ⟨fun q => φ ⟨q, q.2.1⟩, hφ.continuous.comp
      (f := fun q : cubeExterior J => (⟨⟨q, q.2.1⟩, hoff q⟩ :
        ↥(Clasper.GraphClasper.tubeCores κ)ᶜ)) (by fun_prop)⟩
  have hh : Function.Injective h := fun q q' e => Subtype.ext
    (congrArg Subtype.val (congrArg Subtype.val
      (hφ.injective (a₁ := ⟨⟨q, q.2.1⟩, hoff q⟩) (a₂ := ⟨⟨q', q'.2.1⟩, hoff q'⟩) e)) :)
  -- the closed tori at half radius
  have hhalf : ∀ {d : ℂ}, ‖d‖ ≤ 1 → d / 2 ∈ ball (0 : ℂ) 1 := fun hd => by
    rw [mem_ball_zero_iff, norm_div]
    norm_num
    linarith
  have hνmod : ∀ {s s' : ℝ} {d : ℂ}, ‖d‖ ≤ 1 → Circle.exp s = Circle.exp s' → ∀ j,
      ν j (s, d / 2) = ν j (s', d / 2) := fun {s s' d} hd e j =>
    (hνi j j _ ⟨trivial, hhalf hd⟩ _ ⟨trivial, hhalf hd⟩).2
      ⟨rfl, rfl, by rw [← Circle.coe_exp, ← Circle.coe_exp, e]⟩
  let μ : Fin k → C(Circle × closedBall (0 : ℂ) 1, N.carrier) := fun j =>
    ⟨fun p => ν j (-(p.1 : ℂ).arg, (p.2 : ℂ) / 2), by
      have hq : IsQuotientMap (Prod.map Circle.exp (id : closedBall (0 : ℂ) 1 → _)) :=
        (Circle.isCoveringMap_exp.isOpenMap.prodMap IsOpenMap.id).isQuotientMap
          (Circle.exp.continuous.prodMap continuous_id)
          ((Function.LeftInverse.surjective Circle.exp_arg).prodMap Function.surjective_id)
      refine hq.continuous_iff.2 (((hνc j).1.comp_continuous
        (f := fun p : ℝ × closedBall (0 : ℂ) 1 => (-p.1, (p.2 : ℂ) / 2)) (by fun_prop)
        fun p => ⟨trivial, hhalf (mem_closedBall_zero_iff.1 p.2.2)⟩).congr fun p => ?_)
      refine hνmod (mem_closedBall_zero_iff.1 p.2.2) ?_ j
      rw [Circle.exp_neg, Circle.exp_neg]
      exact congrArg (·⁻¹) (Circle.exp_arg (Circle.exp p.1)).symm⟩
  have hμe : ∀ j θ (d : closedBall (0 : ℂ) 1),
      μ j (Circle.exp θ, d) = ν j (-θ, (d : ℂ) / 2) := fun j θ d => by
    refine hνmod (mem_closedBall_zero_iff.1 d.2) ?_ j
    rw [Circle.exp_neg, Circle.exp_neg, Circle.exp_arg]
  -- the gluing read with the period one
  have hglue' : ∀ j (t θ r : ℝ), r ∈ Ioo (0 : ℝ) 2 → ∀ hm,
      φ ⟨J j (t, (r : ℂ) * Circle.exp θ), hm⟩ =
        ν j (-θ, ((r / 2 : ℝ) : ℂ) * Circle.exp (2 * Real.pi * t)) := fun j t θ r hr hm => by
    have hr' : r / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have h1 := hglue j (2 * Real.pi * t) θ (r / 2) hr'
    rw [← Circle.coe_exp, ← Circle.coe_exp] at h1
    rw [← h1]
    refine congrArg φ (Subtype.ext (Eq.trans ?_ (hκ j _ ?_).symm))
    · rw [mul_div_cancel_left₀ t h2π,
        show (2 : ℂ) * (((r / 2 : ℝ) : ℂ) * Circle.exp θ) = (r : ℂ) * Circle.exp θ by
          push_cast; ring]
    · rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr'.1.le]
      exact hr'.2
  have hcircle : ∀ j p, ‖((p : Circle × closedBall (0 : ℂ) 1).2 : ℂ)‖ ≤ 1 → (p.2 : ℂ) ≠ 0 →
      ∃ t θ, ∃ hm, μ j p = φ ⟨J j (t, (‖(p.2 : ℂ)‖ : ℂ) * Circle.exp θ), hm⟩ := fun j p hp h0 => by
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective p.1
    refine ⟨(p.2 : ℂ).arg / (2 * Real.pi), θ, hcube j _ ?_, ?_⟩
    · rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm]
      linarith
    rw [hglue' j _ θ _ ⟨norm_pos_iff.2 h0, by linarith⟩]
    rw [show μ j p = ν j (-θ, (p.2 : ℂ) / 2) by
      rw [show p = (Circle.exp θ, p.2) from Prod.ext hθ.symm rfl, hμe]]
    congr 2
    rw [mul_div_cancel₀ _ h2π, Circle.coe_exp]
    push_cast
    rw [div_mul_eq_mul_div, Complex.norm_mul_exp_arg_mul_I]
  let arcPoint : ArcIndex g f → TubeDomain → cubeExterior J := fun a p =>
    ⟨K a ((p.1 : ℝ), (p.2 : ℂ)), by
      have hw : ‖(p.2 : ℂ)‖ ≤ 2 := mem_closedBall_zero_iff.1 p.2.2
      obtain ⟨h0, h1, h2⟩ := hT.point_mem (p := (Sum.inl a, (p.1 : ℝ), (p.2 : ℂ))) ⟨hw, p.1.2⟩
      refine ⟨h0.le, h1.le, ?_⟩
      rcases h2 with h2 | ⟨b, -, -, h2⟩
      · exact h2.le
      · rw [show K a ((p.1 : ℝ), (p.2 : ℂ)) 2 = _ from h2]
        cases ArcIndex.isTop b <;> simp [faceHeight], fun hm => by
      obtain ⟨j, ⟨t', w'⟩, hw', e'⟩ := mem_iUnion.1 hm
      exact hT.2.2.2.2.2.2.2 a j _ _ t' w' p.1.2 (mem_closedBall_zero_iff.1 p.2.2)
        ((show ‖w'‖ < 1 from hw').le.trans one_le_two) e'.symm⟩
  have : T2Space N.carrier := N.isTopologicalManifold.2.1
  have hend : ∀ a w (q : modelSurface 0 0), (q : Space) = (arcPoint a w : Space) →
      h (arcPoint a w) = N.param q := fun a w q e => by
    rw [← hparam q]
    exact congrArg φ (Subtype.ext e.symm)
  let B : BottomTopTangle g f :=
    { toCobordism := N
      tube := fun a => h.comp ⟨arcPoint a, ((hT.1 a).1.continuous.comp (by fun_prop)).subtype_mk _⟩
      isEmbedding_tube := by
        refine (Continuous.isClosedEmbedding (continuous_prod_of_discrete_left.2 fun a => ?_)
          fun x y e => ?_).isEmbedding
        · exact h.continuous.comp (((hT.1 a).1.continuous.comp (by fun_prop)).subtype_mk _)
        · obtain ⟨a, p⟩ := x
          obtain ⟨a', p'⟩ := y
          have := hT.2.2.2.2.2.1 (x₁ := (a, (p.1 : ℝ), (p.2 : ℂ)))
            ⟨p.1.2, mem_closedBall_zero_iff.1 p.2.2⟩ (x₂ := (a', (p'.1 : ℝ), (p'.2 : ℂ)))
            ⟨p'.1.2, mem_closedBall_zero_iff.1 p'.2.2⟩ (congrArg Subtype.val (hh e))
          simp only [Prod.mk.injEq] at this
          exact Prod.ext this.1 (Prod.ext (Subtype.ext this.2.1) (Subtype.ext this.2.2))
      tube_zero := fun a w => hend a _ _ (hT.2.2.1 a w (mem_closedBall_zero_iff.1 w.2)).1.symm
      tube_one := fun a w => hend a _ _ (hT.2.2.1 a w (mem_closedBall_zero_iff.1 w.2)).2.symm
      tube_notMem := fun a t w h0 h1 hb => by
        rw [← N.range_param] at hb
        obtain ⟨q, hq⟩ := hb
        obtain ⟨hq1, hq2⟩ := mem_modelSurface_zero.1 q.2
        let x : cubeExterior J := ⟨q, hT.boundary_mem_cubeExterior hq1 hq2⟩
        have hx : h x = h (arcPoint a (t, w)) := (hparam q).trans hq
        have hx' := congrArg Subtype.val (hh hx)
        refine hq2 ?_
        rw [show (q : Space) = _ from hx']
        exact hT.2.2.2.1 a t ⟨t.2.1.lt_of_ne fun e => h0 (Subtype.ext e.symm),
          t.2.2.lt_of_ne fun e => h1 (Subtype.ext e)⟩ w (mem_closedBall_zero_iff.1 w.2) }
  refine ⟨B, h, μ, hh, fun x y e => ?_, eq_univ_of_forall fun y => ?_, fun q j p e => ?_,
    fun q q' e => ?_, fun q a p e => congrArg h (Subtype.ext e), fun q j t θ e => ?_⟩
  · obtain ⟨j, c, d⟩ := x
    obtain ⟨j', c', d'⟩ := y
    obtain ⟨s, rfl⟩ := Circle.exp_surjective c
    obtain ⟨s', rfl⟩ := Circle.exp_surjective c'
    obtain ⟨rfl, h2, h3⟩ := (hνi j j' (-s, (d : ℂ) / 2) ⟨trivial, hhalf
      (mem_closedBall_zero_iff.1 d.2)⟩ (-s', (d' : ℂ) / 2) ⟨trivial, hhalf
      (mem_closedBall_zero_iff.1 d'.2)⟩).1 ((hμe j s d).symm.trans (e.trans (hμe j' s' d')))
    rw [← Circle.coe_exp, ← Circle.coe_exp, Circle.coe_inj, Circle.exp_neg, Circle.exp_neg,
      inv_inj] at h3
    exact Prod.ext rfl (Prod.ext h3 (Subtype.ext ((div_left_inj' two_ne_zero).1 h2)))
  · rcases hNall.ge (mem_univ y) with ⟨x, hx, rfl⟩ | hy
    · change standardCube at x
      by_cases hm : (x : Space) ∈ cubeExterior J
      · exact Or.inl ⟨⟨x, hm⟩, rfl⟩
      · obtain ⟨j, ⟨t, w⟩, hw, e⟩ := mem_iUnion.1 (not_not.1 fun hn => hm ⟨x.2, hn⟩)
        replace hw : ‖w‖ < 1 := hw
        have hw0 : w ≠ 0 := fun h0 => hx (mem_iUnion.2 ⟨j, 2 * Real.pi * t, Subtype.ext (by
          rw [hκ j _ (by simp), mul_div_cancel_left₀ t h2π, ← e, h0, mul_zero])⟩)
        refine Or.inr (mem_iUnion.2 ⟨j, (Circle.exp w.arg,
          ⟨(‖w‖ : ℂ) * Circle.exp (2 * Real.pi * t),
          by rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
            norm_norm]; exact hw.le⟩), ?_⟩)
        have hwe : (‖w‖ : ℂ) * Circle.exp w.arg = w := by
          rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
        rw [hμe]
        refine Eq.trans ?_ ((hglue' j t w.arg ‖w‖ ⟨norm_pos_iff.2 hw0, by linarith⟩
          (by rw [hwe, e]; exact x.2)).symm.trans (congrArg φ (Subtype.ext
            (show J j (t, _) = (x : Space) from (congrArg (fun v => J j (t, v)) hwe).trans e))))
        congr 2
        push_cast
        ring
    · obtain ⟨j, ⟨s, v⟩, hv, rfl⟩ := mem_iUnion.1 hy
      have hv : ‖v‖ < 1 := mem_ball_zero_iff.1 hv.2
      by_cases hs : ‖v‖ ≤ 1 / 2
      · refine Or.inr (mem_iUnion.2 ⟨j, (Circle.exp (-s), ⟨2 * v, ?_⟩), ?_⟩)
        · rw [mem_closedBall_zero_iff, norm_mul]
          norm_num
          linarith
        · rw [hμe, neg_neg, mul_div_cancel_left₀ v two_ne_zero]
      · set p : Space := J j (v.arg / (2 * Real.pi), ((2 * ‖v‖ : ℝ) : ℂ) * Circle.exp (-s))
        have hn : ‖((2 * ‖v‖ : ℝ) : ℂ) * Circle.exp (-s)‖ = 2 * ‖v‖ := by
          simp
        have hm : p ∈ cubeExterior J := ⟨hcube j _ (by linarith), fun hm => by
          obtain ⟨j', ⟨t', w'⟩, hw', e⟩ := mem_iUnion.1 hm
          replace hw' : ‖w'‖ < 1 := hw'
          obtain ⟨-, -, h3⟩ := hJeq (by linarith) (by linarith) e
          rw [h3, hn] at hw'
          linarith⟩
        refine Or.inl ⟨⟨p, hm⟩, ?_⟩
        show φ _ = _
        rw [hglue' j _ _ _ ⟨by linarith, by linarith⟩ hm.1, neg_neg]
        congr 2
        rw [mul_div_cancel_left₀ ‖v‖ two_ne_zero, mul_div_cancel₀ _ h2π, Circle.coe_exp,
          Complex.norm_mul_exp_arg_mul_I]
  · by_contra hne
    have hp : ‖(p.2 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 p.2.2
    by_cases h0 : (p.2 : ℂ) = 0
    · obtain ⟨c, d⟩ := p
      obtain ⟨s, rfl⟩ := Circle.exp_surjective c
      rw [hμe, show (d : ℂ) = 0 from h0, zero_div] at e
      exact hνcore j (-s) (e ▸ mem_image_of_mem φ (hoff q))
    · obtain ⟨t, θ, hm, e'⟩ := hcircle j p hp h0
      rw [e'] at e
      have hw : ‖(‖(p.2 : ℂ)‖ : ℂ) * Circle.exp θ‖ < 1 := by
        simpa [Circle.norm_coe] using hp.lt_of_ne hne
      have hx : (⟨_, hm⟩ : standardCube) ∈ (Clasper.GraphClasper.tubeCores κ)ᶜ := fun hc => by
        obtain ⟨j', t', e''⟩ := by simpa [Clasper.GraphClasper.tubeCores] using hc
        rw [Subtype.ext_iff, hκ j' t' (v := 0) (by simp)] at e''
        obtain ⟨-, -, h3⟩ := hJeq (by simp) (hw.le.trans one_le_two) e''
        simp [h0] at h3
      refine q.2.2 (mem_iUnion.2 ⟨j, (t, _), hw, ?_⟩)
      exact congrArg Subtype.val (congrArg Subtype.val
        (hφ.injective (a₁ := ⟨_, hx⟩) (a₂ := ⟨⟨q, q.2.1⟩, hoff q⟩) e.symm))
  · rw [← show φ _ = N.param q' from hparam q']
    exact congrArg φ (Subtype.ext e)
  · rw [hμe]
    show φ _ = _
    have hm : J j (t, ((1 : ℝ) : ℂ) * Circle.exp θ) ∈ standardCube := by
      rw [Complex.ofReal_one, one_mul, ← e]; exact q.2.1
    refine Eq.trans (congrArg φ (Subtype.ext (by simpa using e)))
      ((hglue' j t θ 1 ⟨one_pos, one_lt_two⟩ hm).trans ?_)
    congr 2
    push_cast
    ring

end FiniteTypeFoundations

end
