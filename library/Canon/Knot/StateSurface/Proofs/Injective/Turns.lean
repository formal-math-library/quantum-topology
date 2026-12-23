import Canon.Knot.StateSurface.Proofs.Injective.Edges
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Contractible

/-!
# Values of the circles round an axis

Let a map of `ℂ × ℝ` in space meet the link in the axis only and see from above all points off
the half plane of negative imaginary numbers.  Then a circle run `k` times round the axis has as
value the `k`-th power of the value of the short arc round the bottom of the unit circle.

## Main results

* `SkeinStructure.StateSurface.Drawing.IsPathValue.value_turns`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold Real
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → cls

namespace SkeinStructure.StateSurface.Drawing

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {C : Canon.LinkDiagram} {V : C.Visits L.toPeriodOne}
  {d : Drawing L F V} {G : Type} [Group G] {R : Fin C.numCrossings × Fin 4 → G}
  {φ : ℝ × ℝ → G} {Φ : ∀ {a b : L.toPeriodOne.complement}, Quotient a b → G}

/-- The circles round the axis of a map take the powers of the value of an arc round the bottom. -/
theorem IsPathValue.value_turns (h : d.IsPathValue R φ Φ) {e : ℂ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hec : Continuous e) (heK : ∀ p, e p ∈ L.carrier ↔ p.1 = 0)
    (hup : ∀ p : ℂ × ℝ, p.1.re ≠ 0 ∨ 0 < p.1.im → e p ∈ upper (L := L)) {ε : ℝ}
    (hε : ε ∈ Ioo 0 π) {M : G}
    (hbot : ∀ (x y : L.toPeriodOne.complement) (P : Path x y),
      x.1 = e (Complex.exp ((3 * π / 2 - ε : ℝ) * Complex.I), 0) →
      y.1 = e (Complex.exp ((3 * π / 2 + ε : ℝ) * Complex.I), 0) →
      (∀ t, ∃ θ ∈ Icc (3 * π / 2 - ε) (3 * π / 2 + ε),
        (P t).1 = e (Complex.exp ((θ : ℂ) * Complex.I), 0)) → Φ (cls P) = M)
    {p : ℂ × ℝ} (hp : p.1.re ≠ 0 ∨ 0 < p.1.im) {k : ℤ} {y : L.toPeriodOne.complement}
    (μ : Path y y) (hμ : ∀ t, (μ t).1 = e (p.1 * Circle.exp (2 * π * k * t), p.2)) :
    Φ (cls μ) = M ^ k := by
  let Q : C(ℂ × ℝ, L.toPeriodOne.complement) :=
    ⟨fun q => ⟨e (Complex.exp q.1, q.2), fun hK => Complex.exp_ne_zero q.1
      ((heK _).1 ((Knot.Link.image_toPeriodOne L).subset hK))⟩,
      (hec.comp (by fun_prop)).subtype_mk _⟩
  have hcast : ∀ {a a' b b' : L.toPeriodOne.complement} (P : Path a b) (ha : a' = a)
      (hb : b' = b), Φ (cls (P.cast ha hb)) = Φ (cls P) := by
    rintro a a' b b' P rfl rfl
    rfl
  let val : ℂ × ℝ → ℂ × ℝ → G := fun q q' => Φ (cls ((Path.segment q q').map Q.continuous))
  have hadd : ∀ q q' q'', val q q'' = val q' q'' * val q q' := fun q q' q'' => by
    simp only [val]
    rw [← h.mul, ← Path.Homotopic.Quotient.mk_trans, ← Path.map_trans]
    exact congrArg _ (Path.Homotopic.Quotient.eq.2
      ((SimplyConnectedSpace.paths_homotopic (Path.segment q q'')
        ((Path.segment q q').trans (Path.segment q' q''))).map Q))
  -- the sheet over the points seen from above
  let S : Set (ℂ × ℝ) := {q | q.1.im ∈ Ioo (-(π / 2)) (3 * π / 2)}
  have hS : Convex ℝ S :=
    (convex_Ioo _ _).linear_preimage (Complex.imLm.comp (LinearMap.fst ℝ ℂ ℝ))
  have hSup : ∀ q ∈ S, (Q q).1 ∈ upper (L := L) := fun q ⟨h1, h2⟩ => by
    refine hup _ ?_
    simp only [Complex.exp_re, Complex.exp_im]
    rcases eq_or_ne q.1.im (π / 2) with hq | hq
    · exact Or.inr (by rw [hq, Real.sin_pi_div_two]; simpa using Real.exp_pos _)
    refine Or.inl (mul_ne_zero (Real.exp_pos _).ne' ?_)
    rcases lt_or_gt_of_ne hq with hlt | hgt
    · exact (Real.cos_pos_of_mem_Ioo ⟨h1, hlt⟩).ne'
    · exact (Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith)).ne
  have hone : ∀ q ∈ S, ∀ q' ∈ S, val q q' = 1 := fun q hq q' hq' =>
    h.upper_eq _ (range_subset_iff.2 fun t => hSup _ (hS.segment_subset hq hq'
      (by rw [← Path.range_segment]; exact mem_range_self t)))
  let T : ℤ → ℂ × ℝ := fun m => ((m : ℂ) * (2 * π * Complex.I), 0)
  have hQT : ∀ q m, Q (q + T m) = Q q := fun q m => Subtype.ext (by
    show e _ = e _
    simp [T, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I])
  have hshift : ∀ q q' m, val (q + T m) (q' + T m) = val q q' := fun q q' m => by
    simp only [val]
    rw [← hcast ((Path.segment (q + T m) (q' + T m)).map Q.continuous) (hQT q m).symm
      (hQT q' m).symm]
    refine congrArg Φ (congrArg cls (Path.ext (funext fun t => ?_)))
    show Q (Path.segment (q + T m) (q' + T m) t) = Q (Path.segment q q' t)
    rw [← hQT (Path.segment q q' t) m]
    simp only [Path.segment_apply, AffineMap.lineMap_apply_module]
    congr 1
    module
  have hturn : ∀ q ∈ S, val q (q + T 1) = M := fun q hq => by
    let qm : ℂ × ℝ := (((3 * π / 2 - ε : ℝ) : ℂ) * Complex.I, 0)
    let qp : ℂ × ℝ := (((3 * π / 2 + ε : ℝ) : ℂ) * Complex.I, 0)
    let r : ℂ × ℝ := (((-(π / 2) + ε : ℝ) : ℂ) * Complex.I, 0)
    have hm : qm ∈ S := by
      simp only [S, qm, mem_ofPred_eq, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        Complex.ofReal_im, Complex.I_re, mul_zero, mul_one, add_zero]
      constructor <;> linarith [hε.1, hε.2, Real.pi_pos]
    have hr : r ∈ S := by
      simp only [S, r, mem_ofPred_eq, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        Complex.ofReal_im, Complex.I_re, mul_zero, mul_one, add_zero]
      constructor <;> linarith [hε.1, hε.2, Real.pi_pos]
    have hqp : qp = r + T 1 := by
      simp only [qp, r, T]
      ext1 <;> simp
      ring
    rw [hadd q qp, hadd q qm qp, hone q hq _ hm, mul_one, hqp, hshift, hone r hr q hq, one_mul]
    rw [← hqp]
    refine hbot _ _ _ rfl rfl fun t => ?_
    refine ⟨(1 - (t : ℝ)) * (3 * π / 2 - ε) + t * (3 * π / 2 + ε), ⟨?_, ?_⟩, ?_⟩
    · nlinarith [t.2.1, hε.1]
    · nlinarith [t.2.2, hε.1]
    show e _ = e _
    simp only [Path.segment_apply, AffineMap.lineMap_apply_module, qm, qp, Prod.smul_mk,
      Prod.mk_add_mk, smul_zero, add_zero, Complex.real_smul]
    congr 2
    push_cast
    ring_nf
  have hturns : ∀ q ∈ S, ∀ m : ℤ, val q (q + T m) = M ^ m := by
    intro q hq m
    have hstep : ∀ j : ℤ, val q (q + T (j + 1)) = M * val q (q + T j) := fun j => by
      rw [hadd q (q + T j), ← hturn q hq, ← hshift q (q + T 1) j]
      congr 2
      simp only [T, add_assoc, Prod.mk_add_mk, add_zero]
      congr 2
      push_cast
      ring
    induction m using Int.induction_on with
    | zero => simpa [T, Prod.mk_zero_zero] using hone q hq q hq
    | succ j ih => rw [hstep, ih, ← zpow_one_add, add_comm]
    | pred j ih =>
      have := hstep (-(j : ℤ) - 1)
      rw [sub_add_cancel, ih] at this
      rw [← inv_mul_cancel_left M (val q _), ← this, ← zpow_neg_one, ← zpow_add, sub_eq_neg_add]
  -- a point of the sheet over the start of the circle
  obtain ⟨q, hqS, hq⟩ : ∃ q ∈ S, Complex.exp q.1 = p.1 ∧ q.2 = p.2 := by
    have hp0 : p.1 ≠ 0 := fun h0 => by simp [h0] at hp
    have ha : p.1.arg ≠ -(π / 2) := fun ha => by
      obtain ⟨h1, h2⟩ := Complex.arg_eq_neg_pi_div_two_iff.1 ha
      exact hp.elim (· h1) fun h => lt_asymm h h2
    have hI := Complex.arg_mem_Ioc p.1
    rcases lt_or_gt_of_ne ha with hlt | hgt
    · refine ⟨(Complex.log p.1 + (1 : ℤ) * (2 * π * Complex.I), p.2), ?_, ?_, rfl⟩
      · simp only [S, mem_ofPred_eq, Complex.add_im, Complex.log_im]
        simp
        constructor <;> linarith [hI.1]
      · rw [Complex.exp_add, Complex.exp_log hp0, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · exact ⟨(Complex.log p.1, p.2),
        ⟨by simpa [Complex.log_im] using hgt, by simp [Complex.log_im]; linarith [hI.2]⟩,
        Complex.exp_log hp0, rfl⟩
  have hy : y = Q q := Subtype.ext (by
    rw [← μ.source, hμ]
    simp [Q, hq])
  rw [← hturns q hqS k]
  simp only [val]
  rw [← hcast ((Path.segment q (q + T k)).map Q.continuous) hy (hy.trans (hQT q k).symm)]
  refine congrArg Φ (congrArg cls (Path.ext (funext fun t => Subtype.ext ?_)))
  rw [hμ]
  show _ = e _
  simp only [Path.segment_apply, AffineMap.lineMap_apply_module, T]
  rw [Circle.coe_exp]
  congr 1
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, Complex.real_smul]
    rw [← hq.1, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, ← hq.2]
    ring

end SkeinStructure.StateSurface.Drawing
