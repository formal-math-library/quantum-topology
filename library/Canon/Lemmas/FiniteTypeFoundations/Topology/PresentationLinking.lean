/-
The linking integrals of the closed components of a presentation with the parallels and meridians.
-/
import Canon.Lemmas.Analysis.GaussLinking.CubeLinking
import Canon.Lemmas.Analysis.GaussLinking.FlatMeridian
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.BoxLinking
import Canon.Lemmas.FiniteTypeFoundations.GaussLinking.PushBand
import Canon.Lemmas.FiniteTypeFoundations.QTangle.WritheParity
import Canon.Lemmas.FiniteTypeFoundations.Topology.PresentationTubes
import Canon.Lemmas.FiniteTypeFoundations.Topology.Presentation.StandardArcs
import Canon.Lemmas.Tangle.FramingClass

/-!
# Parallels and meridians of a presentation

The components of a surgery presentation, closed by tents, link the closed parallels as the writhe
of a diagram of it says, and the meridian of an arc links the tent of this arc once and no other
component.

## Main results

* `FiniteTypeFoundations.AreTubesOf.gaussLinking_closedCurve_parallelLoop`
* `FiniteTypeFoundations.AreTubesOf.gaussLinking_closedCurve_circleTube`
* `FiniteTypeFoundations.AreTubesOf.gaussLinking_closedCurve_meridian`
-/

open Set GaussLinking Function TangleB
open scoped ContDiff Topology

noncomputable section

namespace FiniteTypeFoundations

variable {g f k : ℕ} {S : FramedTangleB (g + f) k} {K : ArcIndex g f → ℝ × ℂ → Space}
  {J : Fin k → ℝ × ℂ → Space}

/-- The real point `u` of the disc. -/
theorem norm_ofReal_le_two {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : ‖(u : ℂ)‖ ≤ 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu.1]
  linarith [hu.2]

/-- Two curves which agree on the unit interval have the same velocities there. -/
theorem deriv_eq_of_eqOn_Icc {c c' : ℝ → ℝ × ℝ × ℝ} (hc : Differentiable ℝ c)
    (hc' : Differentiable ℝ c') (h : EqOn c c' (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    deriv c t = deriv c' t := by
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t := uniqueDiffOn_Icc zero_lt_one t ht
  exact hu.eq_deriv _ (hc t).hasDerivAt.hasDerivWithinAt
    ((hc' t).hasDerivAt.hasDerivWithinAt.congr h (h ht))

/-- Independence is kept by a positive multiple and a tangent summand. -/
theorem linearIndependent_pair_smul_add {v w : ℝ × ℝ × ℝ} (h : LinearIndependent ℝ ![v, w])
    {p : ℝ} (hp : p ≠ 0) (q : ℝ) : LinearIndependent ℝ ![v, p • w + q • v] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro x y hxy
  have := h (x + y * q) (y * p) (by
    rw [← hxy]
    module)
  have hy : y = 0 := (mul_eq_zero.1 this.2).resolve_right hp
  subst hy
  simpa using this.1

namespace AreTubesOf

variable (hT : AreTubesOf S K J)

include hT

omit hT in
/-- A component closed towards the back reaches behind the diagram only between the levels of the
box. -/
theorem sideCurve_three_spec (S : FramedTangleB (g + f) k) (κ : Fin (g + f) ⊕ Fin k) (t : ℝ) :
    -1 < (S.toTangleB.sideCurve 3 κ t).2.1 ∧
      ((S.toTangleB.sideCurve 3 κ t).2.1 < 0 →
        (S.toTangleB.sideCurve 3 κ t).2.2 ∈ Ioo (0 : ℝ) S.height) := by
  rcases κ with i | d
  · simp only [TangleB.sideCurve, Sum.elim_inl, closeUp_snd_fst, closeUp_snd_snd]
    have hp := closeParam_mem_Icc t
    have h := abs_lt.1 (S.toTangleB.abs_arc_snd_fst_lt i hp)
    have ho := (closeOffset_mem_Icc t).1
    refine ⟨by linarith, fun hneg => ?_⟩
    rcases eq_zero_or_eq_one_or_mem_Ioo hp with e | e | e
    · rw [e, S.toTangleB.arc_end_snd_fst i (Or.inl rfl)] at hneg; linarith
    · rw [e, S.toTangleB.arc_end_snd_fst i (Or.inr rfl)] at hneg; linarith
    · exact ⟨(S.arc_mem_openBox i _ e).2.2.2.2.1, (S.arc_mem_openBox i _ e).2.2.2.2.2⟩
  · obtain ⟨-, -, h, -, hz⟩ := S.circle_mem_openBox d t
    exact ⟨h, fun _ => hz⟩

/-- A tube off the core misses the components closed towards the back. -/
theorem boxArcTube_ne_sideCurve (b : ArcIndex g f) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) {κ : Fin (g + f) ⊕ Fin k}
    (hne : u ≠ 0 ∨ κ ≠ Sum.inl (finSumFinEquiv b)) (s : ℝ) :
    boxArcTube S K b (p, u) ≠ S.toTangleB.sideCurve 3 κ s := by
  have hw := norm_ofReal_le_two hu
  intro e
  rcases κ with i | d
  · obtain ⟨b', rfl⟩ := finSumFinEquiv.surjective i
    simp only [TangleB.sideCurve, Sum.elim_inl] at e
    have hq := closeParam_mem_Icc s
    have e2 := congrArg (fun r : ℝ × ℝ × ℝ => r.2.1) e
    have e3 := congrArg (fun r : ℝ × ℝ × ℝ => r.2.2) e
    simp only [closeUp_snd_fst, closeUp_snd_snd] at e2 e3
    have hy := abs_lt.1 (hT.abs_boxArcTube_snd_fst_lt b hp hw)
    have hy' := abs_lt.1 (S.toTangleB.abs_arc_snd_fst_lt (finSumFinEquiv b') hq)
    have ho := closeOffset_mem_Icc s
    have hs : closeOffset s = 0 := by
      have hn : ∀ x : ℝ, x = 0 ∨ x = 1 → closeParam s = x → closeOffset s = 0 := by
        intro x hx hsx
        rw [hsx] at e2 e3
        rw [S.toTangleB.arc_end_snd_fst _ hx] at e2
        rcases hT.eq_zero_or_eq_one_of_boxArcTube_face b hp hw (by
          rw [e3]
          rcases S.toTangleB.arc_end_snd_snd (finSumFinEquiv b') hx with h | h <;> rw [h] <;>
            simp) with rfl | rfl
        · rw [(hT.boxArcTube_end b (Or.inl rfl) hw).1, Complex.ofReal_re] at e2
          linarith [hu.1, ho.1]
        · rw [(hT.boxArcTube_end b (Or.inr rfl) hw).1, Complex.ofReal_re] at e2
          linarith [hu.1, ho.1]
      rcases closeOffset_or_closeParam s with h | h | h | h
      · exact h
      · rw [h] at e2; linarith
      · exact hn 0 (Or.inl rfl) h
      · exact hn 1 (Or.inr rfl) h
    obtain ⟨hb, -, hu0⟩ := hT.boxArcTube_inj hp hw hq (by simp)
      (show boxArcTube S K b (p, u) = boxArcTube S K b' (closeParam s, 0) by
        rw [e, hT.boxArcTube_core b' hq]
        simp [closeUp, hs, Prod.mk_zero_zero])
    rcases hne with h | h
    · exact h (by exact_mod_cast hu0)
    · exact h (by rw [hb])
  · exact hT.boxArcTube_ne_circleTube hp hw (by simp)
      (e.trans (hT.circleTube_core d s).symm)

/-- A tube closed towards the viewer misses the components closed towards the back. -/
theorem closeUp_boxArcTube_ne_sideCurve (b : ArcIndex g f) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    {κ : Fin (g + f) ⊕ Fin k} (hne : u ≠ 0 ∨ κ ≠ Sum.inl (finSumFinEquiv b)) (v s : ℝ) :
    closeUp (-3) (fun t => boxArcTube S K b (t, u)) v ≠ S.toTangleB.sideCurve 3 κ s := by
  have hw := norm_ofReal_le_two hu
  intro e
  have hp := closeParam_mem_Icc v
  have e2 := congrArg (fun r : ℝ × ℝ × ℝ => r.2.1) e
  have e3 := congrArg (fun r : ℝ × ℝ × ℝ => r.2.2) e
  simp only [closeUp_snd_fst, closeUp_snd_snd] at e2 e3
  obtain ⟨hy, hneg⟩ := sideCurve_three_spec S κ s
  have hyb := abs_lt.1 (hT.abs_boxArcTube_snd_fst_lt b hp hw)
  have ho := closeOffset_mem_Icc v
  have hv : closeOffset v = 0 := by
    have hn : ∀ x : ℝ, x = 0 ∨ x = 1 → closeParam v = x → closeOffset v = 0 := by
      intro x hx hvx
      rw [hvx, (hT.boxArcTube_end b hx hw).1, Complex.ofReal_re] at e2
      rw [hvx, (hT.boxArcTube_end b hx hw).2] at e3
      by_contra h
      have := hneg (by linarith [lt_of_le_of_ne ho.1 (Ne.symm h), hu.1])
      rw [← e3] at this
      rcases S.toTangleB.arc_end_snd_snd (finSumFinEquiv b) hx with h | h <;>
        linarith [this.1, this.2]
    rcases closeOffset_or_closeParam v with h | h | h | h
    · exact h
    · rw [h] at e2; linarith
    · exact hn 0 (Or.inl rfl) h
    · exact hn 1 (Or.inr rfl) h
  exact hT.boxArcTube_ne_sideCurve b hp hu hne s (by
    simpa [closeUp, hv, Prod.mk_zero_zero] using e)

/-- A tent misses the closed-up parallels. -/
theorem tent_ne_parallelLoop (b' b : ArcIndex g f) (τ t : ℝ) :
    S.toTangleB.tent (finSumFinEquiv b') τ ≠ parallelLoop S K b t := by
  intro e
  have hz : (parallelLoop S K b t).2.2 ∈ Icc (0 : ℝ) S.height := by
    rcases hT.parallelLoop_cases b t with ⟨p, hp, h⟩ | ⟨-, h⟩
    · rw [h]
      exact ⟨(hT.boxArcTube_mem_openBox b hp (by norm_num)).2.2.2.2.1.le,
        (hT.boxArcTube_mem_openBox b hp (by norm_num)).2.2.2.2.2.le⟩
    · rw [h]
      rcases (S.arc_zero_mem (finSumFinEquiv b)).2.2.2 with h | h <;> rw [h] <;>
        simp [S.height_pos.le]
  obtain ⟨p', hp', e'⟩ := hT.tent_eq_boxArcTube_zero b' (τ := τ) (e ▸ hz)
  rw [e'] at e
  rcases hT.parallelLoop_cases b t with ⟨p, hp, h⟩ | ⟨hy, hf⟩
  · rw [h] at e
    exact absurd (hT.boxArcTube_inj hp' (by simp) (Ioo_subset_Icc_self hp) (by norm_num) e).2.2
      (by norm_num)
  · rcases hT.eq_zero_or_eq_one_of_boxArcTube_face b' hp' (w := 0) (by simp) (by
      rw [e, hf]
      rcases (S.arc_zero_mem (finSumFinEquiv b)).2.2.2 with h | h <;> rw [h] <;> simp)
      with rfl | rfl
    · have h1 := (hT.boxArcTube_end b' (Or.inl rfl) (w := 0) (by simp)).1
      rw [e, hy] at h1
      norm_num at h1
    · have h1 := (hT.boxArcTube_end b' (Or.inr rfl) (w := 0) (by simp)).1
      rw [e, hy] at h1
      norm_num at h1

/-- The closed-up parallel misses the components closed towards the back. -/
theorem parallelLoop_ne_sideCurve (b : ArcIndex g f) (κ : Fin (g + f) ⊕ Fin k) (t s : ℝ) :
    parallelLoop S K b t ≠ S.toTangleB.sideCurve 3 κ s := by
  intro e
  rcases hT.parallelLoop_cases b t with ⟨p, hp, h⟩ | ⟨hy, hf⟩
  · exact hT.boxArcTube_ne_sideCurve b (Ioo_subset_Icc_self hp) (u := 1) (by simp)
      (Or.inl one_ne_zero) s (by rw [Complex.ofReal_one, ← h, e])
  · have := (sideCurve_three_spec S κ s).2 (by rw [← e, hy]; norm_num)
    rw [← e, hf] at this
    rcases (S.arc_zero_mem (finSumFinEquiv b)).2.2.2 with h | h <;>
      linarith [this.1, this.2]

/-- The closed parallel links a closed component as the parallel closed towards the viewer links
the component closed towards the back. -/
theorem gaussLinking_parallelLoop_eq_closeUp (b : ArcIndex g f) (κ : Fin (g + f) ⊕ Fin k) :
    gaussLinking 1 (S.toTangleB.closedCurve κ) (parallelLoop S K b) =
      gaussLinking 1 (closeUp (-3) fun t => boxArcTube S K b (t, 1))
        (S.toTangleB.sideCurve 3 κ) := by
  set β := parallelLoop S K b
  have hβ : ContDiff ℝ 2 β := hT.contDiff_parallelLoop b
  have hβp : Periodic β 1 := parallelLoop_periodic b
  have h1 : ‖(1 : ℂ)‖ ≤ 2 := by norm_num
  have step1 : gaussLinking 1 (S.toTangleB.closedCurve κ) β =
      gaussLinking 1 (S.toTangleB.sideCurve 3 κ) β := by
    rcases κ with i | d
    · obtain ⟨b', rfl⟩ := finSumFinEquiv.surjective i
      have key := gaussLinking_closeUp_eq_tent hT.hasPairedEnds.1 (finSumFinEquiv b') (σ := 1)
        (Or.inl rfl) hβ hβp (fun t => ?_) (fun t ht => ?_)
        (fun τ t => hT.tent_ne_parallelLoop b' b τ t)
      · rw [mul_one] at key
        exact key.symm
      · rw [one_mul]
        show (parallelLoop S K b t).2.1 < 1
        rcases hT.parallelLoop_cases b t with ⟨p, hp, h⟩ | ⟨hy, -⟩
        · rw [h]
          exact (hT.boxArcTube_mem_openBox b hp h1).2.2.2.1
        · rw [hy]; norm_num
      · rw [one_mul] at ht
        change 0 < (parallelLoop S K b t).2.1 at ht
        show (parallelLoop S K b t).2.2 ∈ _
        rcases hT.parallelLoop_cases b t with ⟨p, hp, h⟩ | ⟨hy, -⟩
        · rw [h]
          exact ⟨(hT.boxArcTube_mem_openBox b hp h1).2.2.2.2.1,
            (hT.boxArcTube_mem_openBox b hp h1).2.2.2.2.2⟩
        · rw [hy] at ht; norm_num at ht
    · rfl
  have hpar : ContDiff ℝ 2 fun t => boxArcTube S K b (t, 1) :=
    (contDiff_infty.1 (hT.contDiff_boxArcTube b) 2).comp (contDiff_id.prodMk contDiff_const)
  have key := gaussLinking_closeUp_eq_closeTo (γ := fun t => boxArcTube S K b (t, 1))
    (c := S.toTangleB.sideCurve 3 κ) (σ := -1) (z₀ := (S.arc (finSumFinEquiv b) 0).2.2) (l := 0)
    (Or.inr rfl) hpar (S.toTangleB.contDiff_sideCurve 3 κ) (S.toTangleB.sideCurve_periodic 3 κ)
    (fun p hp => (hT.abs_boxArcTube_snd_fst_lt b hp h1).trans one_lt_two)
    (fun x hx => by rw [(hT.boxArcTube_end b hx h1).1]; norm_num)
    (fun x hx => by
      rw [(hT.boxArcTube_end b hx h1).2]
      rcases hx with rfl | rfl
      exacts [rfl, (hT.hasPairedEnds.1 _).symm])
    (fun s => by linarith [(sideCurve_three_spec S κ s).1])
    (fun s hs => by
      refine ⟨le_of_eq (zero_mul _), fun h => ?_⟩
      have := (sideCurve_three_spec S κ s).2 (by linarith)
      rw [h] at this
      rcases (S.arc_zero_mem (finSumFinEquiv b)).2.2.2 with h | h <;>
        linarith [this.1, this.2])
    (fun p hp s => by
      simpa using hT.boxArcTube_ne_sideCurve b hp (u := 1) (by simp) (Or.inl one_ne_zero) s)
    (fun s t => hT.parallelLoop_ne_sideCurve b κ t s)
  rw [mul_neg, mul_one] at key
  rw [step1, gaussLinking_symm zero_le_one ((S.toTangleB.contDiff_sideCurve 3 κ).of_le
    (by norm_num)) (hβ.of_le (by norm_num))
    (fun s t e => hT.parallelLoop_ne_sideCurve b κ t s e.symm), key]
  rfl

/-- Along the radius of a tube the linking with a component closed towards the back is constant,
as long as the tube misses it. -/
theorem gaussLinking_closeUp_boxArcTube_radial (b : ArcIndex g f) (κ : Fin (g + f) ⊕ Fin k) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hne : u ≠ 0 ∨ κ ≠ Sum.inl (finSumFinEquiv b)) :
    gaussLinking 1 (closeUp (-3) fun t => boxArcTube S K b (t, 1)) (S.toTangleB.sideCurve 3 κ) =
      gaussLinking 1 (closeUp (-3) fun t => boxArcTube S K b (t, u))
        (S.toTangleB.sideCurve 3 κ) := by
  have key := gaussLinking_eq_of_disjoint_on_uIcc (T := 1)
    (c₁ := fun x : ℝ => closeUp (-3) fun t => boxArcTube S K b (t, (x : ℂ)))
    (c₂ := fun _ => S.toTangleB.sideCurve 3 κ)
    (contDiff_closeUp_family (n := 2) (-3) (g := fun x t => boxArcTube S K b (t, (x : ℂ)))
      ((contDiff_infty.1 (hT.contDiff_boxArcTube b) 2).comp
        (contDiff_snd.prodMk (Complex.ofRealCLM.contDiff.comp contDiff_fst))))
    ((S.toTangleB.contDiff_sideCurve 3 κ).comp contDiff_snd)
    (fun x s => closeUp_periodic _ _ s) (fun _ => S.toTangleB.sideCurve_periodic 3 κ) (u := 1)
    (u' := u) fun x hx v s => by
      rw [uIcc_of_ge hu.2] at hx
      refine hT.closeUp_boxArcTube_ne_sideCurve b ⟨hu.1.trans hx.1, hx.2⟩ (hne.imp_left ?_) v s
      intro h hx0
      subst hx0
      exact h (le_antisymm hx.1 hu.1)
  simpa using key

/-- The parallel of an arc links the arc closed towards the back by its framing number. -/
theorem gaussLinking_closeUp_boxArcTube_self (b : ArcIndex g f) :
    gaussLinking 1 (closeUp (-3) fun t => boxArcTube S K b (t, 1))
        (S.toTangleB.sideCurve 3 (Sum.inl (finSumFinEquiv b))) =
      4 * Real.pi * S.framingNumber (finSumFinEquiv b) := by
  set i := finSumFinEquiv b
  set v := S.arcFrame i
  set c : ℝ → ℝ × ℝ × ℝ := fun t => boxArcTube S K b (t, 0) with hc
  have hA : ContDiff ℝ ∞ (boxArcTube S K b) := hT.contDiff_boxArcTube b
  have hcd : ContDiff ℝ ∞ c := hA.comp (contDiff_id.prodMk contDiff_const)
  have heq : EqOn c (S.arc i) (Icc 0 1) := fun t ht => hT.boxArcTube_core b ht
  have hF := S.isFramedArc i
  set B : ℝ → ℝ → ℝ → ℝ × ℝ × ℝ := fun u t a =>
    (1 - u) • boxArcTube S K b (t, ((12 * a : ℝ) : ℂ)) + u • (c t + a • v t) with hB
  have hBs : ContDiff ℝ 2 fun x : ℝ × ℝ × ℝ => B x.1 x.2.1 x.2.2 := by
    have h1 : ContDiff ℝ 2 fun x : ℝ × ℝ × ℝ => boxArcTube S K b (x.2.1, ((12 * x.2.2 : ℝ) : ℂ)) :=
      (contDiff_infty.1 hA 2).comp ((contDiff_fst.comp contDiff_snd).prodMk
        (Complex.ofRealCLM.contDiff.comp
          (contDiff_const.mul (contDiff_snd.comp contDiff_snd))))
    exact ((contDiff_const.sub contDiff_fst).smul h1).add
      (contDiff_fst.smul (((contDiff_infty.1 hcd 2).comp (contDiff_fst.comp contDiff_snd)).add
        ((contDiff_snd.comp contDiff_snd).smul
          ((contDiff_infty.1 (S.arcFrame_contDiff i) 2).comp (contDiff_fst.comp contDiff_snd)))))
  have hB0 : ∀ u t, B u t 0 = c t := fun u t => by
    simp only [hB, mul_zero, Complex.ofReal_zero, zero_smul, add_zero, hc]
    module
  have hend : ∀ u a, |a| ≤ 1 / 6 → ∀ x : ℝ, x = 0 ∨ x = 1 → B u x a = c x + (0, -a, 0) := by
    intro u a ha x hx
    have ha2 : ‖((12 * a : ℝ) : ℂ)‖ ≤ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      norm_num
      linarith
    have h0 : ‖(0 : ℂ)‖ ≤ 2 := by simp
    have he : boxArcTube S K b (x, ((12 * a : ℝ) : ℂ)) = c x + (0, -a, 0) := by
      rcases hx with rfl | rfl
      · simp only [hc, boxArcTube, cubeCoords_apply, (hT.2.2.1 b _ ha2).1, (hT.2.2.1 b _ h0).1,
          coe_endPoint b false ha2, coe_endPoint b false h0]
        ext <;> simp
      · simp only [hc, boxArcTube, cubeCoords_apply, (hT.2.2.1 b _ ha2).2, (hT.2.2.1 b _ h0).2,
          coe_endPoint b true ha2, coe_endPoint b true h0]
        ext <;> simp
    have hv : v x = (0, -1, 0) := hF.frame_end hx
    have hav : a • v x = ((0 : ℝ), -a, (0 : ℝ)) := by rw [hv]; simp
    rw [hB]
    simp only [he, hav]
    module
  have hind : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![deriv c t, deriv (B u t) 0] := by
    intro u hu t ht
    obtain ⟨p, q, hp, hpq⟩ := ((hT.1 b).2 t ht).2
    have hγ : deriv (fun t => boxToCube S.toTangleB (S.arc i t)) t =
        boxToCubeLinear S.toTangleB (deriv (S.arc i) t) :=
      deriv_boxToCube_comp _ (S.arc_contDiff i) t
    have hK : DifferentiableAt ℝ (K b) ((t, 0) : ℝ × ℂ) :=
      (hT.1 b).1.differentiable (by simp) _
    have hline : HasDerivAt (fun a : ℝ => (t, ((12 * a : ℝ) : ℂ)))
        ((12 : ℝ) • ((0 : ℝ), (1 : ℂ))) 0 := by
      have h := (hasDerivAt_const (0 : ℝ) t).prodMk
        ((hasDerivAt_id (0 : ℝ)).const_mul (12 : ℝ)).ofReal_comp
      simpa [Prod.smul_mk] using h
    have hKl := hK.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    have h12 : deriv (fun a : ℝ => boxArcTube S K b (t, ((12 * a : ℝ) : ℂ))) 0 =
        (12 * p) • v t + (12 * q) • deriv (S.arc i) t := by
      show deriv (fun a : ℝ => cubeCoords S.toTangleB
        ((K b ∘ fun a : ℝ => (t, ((12 * a : ℝ) : ℂ))) a)) 0 = _
      rw [deriv_cubeCoords_comp _ hKl.differentiableAt, hKl.deriv, map_smul, hpq, hγ]
      simp only [map_smul, map_add, coords3_cubeToBoxLinear_boxToCubeLinear]
      module
    have hd1 : HasDerivAt (fun a : ℝ => boxArcTube S K b (t, ((12 * a : ℝ) : ℂ)))
        ((12 * p) • v t + (12 * q) • deriv (S.arc i) t) 0 := by
      rw [← h12]
      exact ((hA.differentiable (by simp) _).comp 0 hline.differentiableAt).hasDerivAt
    have hd2 : HasDerivAt (fun a : ℝ => c t + a • v t) (v t) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v t)).const_add (c t)
    have hd : HasDerivAt (B u t) (((1 - u) * (12 * p) + u) • v t +
        ((1 - u) * (12 * q)) • deriv (S.arc i) t) 0 := by
      have := (hd1.const_smul (1 - u)).add (hd2.const_smul u)
      refine this.congr_deriv ?_
      module
    rw [hd.deriv, deriv_eq_of_eqOn_Icc (hcd.differentiable (by simp))
      ((S.arc_contDiff i).differentiable (by simp)) heq ht]
    refine linearIndependent_pair_smul_add (hF.indep t ht) ?_ _
    rcases hu.2.lt_or_eq with h | h
    · nlinarith [mul_pos (sub_pos.2 h) (mul_pos (by norm_num : (0 : ℝ) < 12) hp), hu.1]
    · simp [h]
  obtain ⟨ε, hε, hclear⟩ := exists_pos_forall_band_clear (c := c) (B := B)
    (hBs.of_le (by norm_num)) hB0
    (fun x hx y hy e => hF.injOn hx hy ((heq hx).symm.trans (e.trans (heq hy))))
    (fun t ht => heq ht ▸ hF.abs_snd_lt t ht)
    (fun t ht x hx h1 h3 => by
      have hxm : x ∈ Icc (0 : ℝ) 1 := by rcases hx with rfl | rfl <;> simp
      rw [heq ht, heq hxm] at h1 h3
      exact hF.eq_of_line t ht x hx h1 h3)
    (by norm_num : (0 : ℝ) < 1 / 6) hend hind
  obtain ⟨ε₀, hε₀, hfr⟩ := FramedTangleB.exists_pos_forall_framingIntegral_eq S i
  set a := min ε (min ε₀ (1 / 12))
  have ha : 0 < a := lt_min hε (lt_min hε₀ (by norm_num))
  have ha12 : 12 * a ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, by linarith [(min_le_right ε _).trans (min_le_right ε₀ (1 / 12 : ℝ))]⟩
  have hclear' := hclear a ⟨ha, min_le_left _ _⟩
  have harc2 : ContDiff ℝ 2 (S.arc i) := contDiff_infty.1 (S.arc_contDiff i) 2
  have hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s r,
      closeUp (-3) (fun t => B u t a) s ≠ closeUp 3 (S.arc i) r := by
    intro u hu s r e
    obtain ⟨h1, h2, h3⟩ := hclear' u hu s
    have hr := closeParam_mem_Icc r
    rcases closeOffset_or_closeParam r with h | h | h | h
    · exact h1 _ hr (by simpa [closeUp, h, Prod.mk_zero_zero, heq hr] using e)
    · have hy := abs_lt.1 (S.toTangleB.abs_arc_snd_fst_lt i hr)
      rw [e] at h3
      simp only [closeUp_snd_fst, h, mul_one] at h3
      linarith
    · refine h2 0 (Or.inl rfl) (3 * closeOffset r) (by linarith [(closeOffset_mem_Icc r).1]) ?_
      simpa [closeUp, h, heq (left_mem_Icc.2 (zero_le_one (α := ℝ)))] using e
    · refine h2 1 (Or.inr rfl) (3 * closeOffset r) (by linarith [(closeOffset_mem_Icc r).1]) ?_
      simpa [closeUp, h, heq (right_mem_Icc.2 (zero_le_one (α := ℝ)))] using e
  have hfam := gaussLinking_eq_of_disjoint_on_uIcc (T := 1)
    (c₁ := fun u => closeUp (-3) fun t => B u t a) (c₂ := fun _ => closeUp 3 (S.arc i))
    (contDiff_closeUp_family (n := 2) (-3) (g := fun u t => B u t a)
      (hBs.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))))
    ((contDiff_closeUp 3 harc2).comp contDiff_snd)
    (fun u s => closeUp_periodic _ _ s) (fun _ => closeUp_periodic 3 (S.arc i)) (u := 0) (u' := 1)
    fun u hu => hne u (by rwa [uIcc_of_le zero_le_one] at hu)
  have e0 : (closeUp (-3) fun t => B 0 t a) =
      closeUp (-3) fun t => boxArcTube S K b (t, ((12 * a : ℝ) : ℂ)) := by
    simp [hB]
  have e1 : (closeUp (-3) fun t => B 1 t a) = closeUp (-3) fun t => S.arc i t + a • v t := by
    funext s
    simp only [closeUp, hB, sub_self, zero_smul, one_smul, zero_add,
      heq (closeParam_mem_Icc s)]
  beta_reduce at hfam
  rw [hT.gaussLinking_closeUp_boxArcTube_radial b _ ha12 (Or.inl (by positivity)),
    show S.toTangleB.sideCurve 3 (Sum.inl i) = closeUp 3 (S.arc i) from rfl, ← e0, hfam, e1,
    ← hfr a ⟨ha, (min_le_right ε _).trans (min_le_left _ _)⟩, FramedTangleB.framingIntegral,
    mul_div_cancel₀ _ (by positivity), pushLinking]
  refine (arcLinking_eq_gaussLinking_closeUp
    ((contDiff_closeUp (-3) (harc2.add
      ((contDiff_infty.1 (S.arcFrame_contDiff i) 2).const_smul a))).of_le (by norm_num))
    (harc2.of_le (by norm_num)) (closeUp_periodic _ _) (fun s r => ?_) (fun s x hx l hl => ?_)
    (fun s => ?_) (fun t ht => (abs_lt.1 (S.toTangleB.abs_arc_snd_fst_lt i ht)).1.le)).symm
  · rw [← e1]
    exact hne 1 (by simp) s r
  · have hxm : x ∈ Icc (0 : ℝ) 1 := by rcases hx with rfl | rfl <;> simp
    rw [← e1, ← heq hxm]
    exact (hclear' 1 (by simp) s).2.1 x hx l hl
  · rw [← e1]
    exact (hclear' 1 (by simp) s).2.2

variable {X : Type} [DecidableEq X] {D : QTangleDecomposition X} {e : X ≃ Fin (g + f) ⊕ Fin k}

/-- **Closed components and closed parallels of arcs link by the writhe.** -/
theorem gaussLinking_closedCurve_parallelLoop (hD : D.Presents e S) (κ : Fin (g + f) ⊕ Fin k)
    (b : ArcIndex g f) :
    gaussLinking 1 (S.toTangleB.closedCurve κ) (parallelLoop S K b) =
      (if κ = Sum.inl (finSumFinEquiv b) then 4 else 2) * Real.pi *
        (D.writhe (e.symm κ) (e.symm (Sum.inl (finSumFinEquiv b))) : ℝ) := by
  rw [hT.gaussLinking_parallelLoop_eq_closeUp]
  split_ifs with h
  · subst h
    rw [hT.gaussLinking_closeUp_boxArcTube_self, hD.framingNumber_eq_writhe]
  · rw [hT.gaussLinking_closeUp_boxArcTube_radial b κ (left_mem_Icc.2 zero_le_one) (Or.inr h)]
    have e0 : (closeUp (-3) fun t => boxArcTube S K b (t, ((0 : ℝ) : ℂ))) =
        S.toTangleB.sideCurve (-3) (Sum.inl (finSumFinEquiv b)) := by
      funext s
      simp only [TangleB.sideCurve, Sum.elim_inl, closeUp, Complex.ofReal_zero,
        hT.boxArcTube_core b (closeParam_mem_Icc s)]
    rw [e0, hD.sideLinking_eq_writhe hT.hasStandardEnds (Ne.symm h), D.writhe_symm]

omit [DecidableEq X] in
/-- Along the radius of a tube around a circle the linking with a closed curve is constant, as long
as the tube misses it. -/
theorem gaussLinking_circleTube_radial (j : Fin k) {c : ℝ → ℝ × ℝ × ℝ} (hc : ContDiff ℝ 2 c)
    (hcp : Periodic c 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hne : ∀ x ∈ Icc u 1, ∀ s t, c s ≠ circleTube S J j (t, ((x : ℝ) : ℂ))) :
    gaussLinking 1 c (fun t => circleTube S J j (t, 1)) =
      gaussLinking 1 c (fun t => circleTube S J j (t, ((u : ℝ) : ℂ))) := by
  have hA : ContDiff ℝ ∞ (circleTube S J j) := hT.contDiff_circleTube j
  -- the family is extended by clamping the radius
  set r : ℝ → ℝ := fun x => u + (1 - u) * Real.smoothTransition x with hr
  have hru : ∀ x, r x ∈ Icc u 1 := fun x => by
    have h0 := Real.smoothTransition.nonneg x
    have h1 := Real.smoothTransition.le_one x
    constructor <;> simp only [hr] <;> nlinarith [hu.2]
  have hrc : ContDiff ℝ 2 r :=
    contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
  have key := gaussLinking_eq_of_smooth_family (T := 1) (g₁ := fun _ => c)
    (g₂ := fun x t => circleTube S J j (t, ((r x : ℝ) : ℂ))) (hc.comp contDiff_snd)
    ((contDiff_infty.1 hA 2).comp (contDiff_snd.prodMk
      (Complex.ofRealCLM.contDiff.comp (hrc.comp contDiff_fst))))
    (fun _ => hcp) (fun x => hT.circleTube_periodic j
      (norm_ofReal_le_two ⟨hu.1.trans (hru x).1, (hru x).2⟩))
    (fun x s t => hne _ (hru x) s t) 1 0
  simpa [hr] using key

omit [DecidableEq X] in
/-- The parallel of a circle links it as the linking matrix says. -/
theorem gaussLinking_circle_circleTube_self {Lk : Matrix (Fin k) (Fin k) ℤ}
    (hLk : IsCircleLinkingMatrix S Lk) (j : Fin k) :
    gaussLinking 1 (S.circle j) (fun t => circleTube S J j (t, 1)) =
      4 * Real.pi * (Lk j j : ℝ) := by
  have hA : ContDiff ℝ ∞ (circleTube S J j) := hT.contDiff_circleTube j
  -- the band between the tube and the framing
  set ν := S.circleFrame j
  set B : ℝ → ℝ → ℝ → ℝ × ℝ × ℝ := fun u t a =>
    (1 - u) • circleTube S J j (t, ((Real.sin a : ℝ) : ℂ)) + u • (S.circle j t + a • ν t)
    with hB
  have hBs : ContDiff ℝ 2 fun x : ℝ × ℝ × ℝ => B x.1 x.2.1 x.2.2 := by
    have h1 : ContDiff ℝ 2 fun x : ℝ × ℝ × ℝ =>
        circleTube S J j (x.2.1, ((Real.sin x.2.2 : ℝ) : ℂ)) :=
      (contDiff_infty.1 hA 2).comp ((contDiff_fst.comp contDiff_snd).prodMk
        (Complex.ofRealCLM.contDiff.comp
          (Real.contDiff_sin.comp (contDiff_snd.comp contDiff_snd))))
    exact ((contDiff_const.sub contDiff_fst).smul h1).add
      (contDiff_fst.smul
        (((contDiff_infty.1 (S.circle_contDiff j) 2).comp (contDiff_fst.comp contDiff_snd)).add
        ((contDiff_snd.comp contDiff_snd).smul
          ((contDiff_infty.1 (S.circleFrame_contDiff j) 2).comp
            (contDiff_fst.comp contDiff_snd)))))
  have hB0 : ∀ u, (fun t => B u t 0) = S.circle j := fun u => funext fun t => by
    simp only [hB, Real.sin_zero, Complex.ofReal_zero, hT.circleTube_core, zero_smul, add_zero]
    module
  set P : Set (ℝ × ℝ) :=
    (fun x : ℝ × ℝ => (x.1, x.1 + x.2)) '' (Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))
  have hP : IsCompact P := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  obtain ⟨ε, hε, hband⟩ := exists_pos_forall_band (B := B) (hBs.of_le (by norm_num)) hP
    (fun u _ p hp he => by
      obtain ⟨⟨x, y⟩, ⟨-, hy⟩, rfl⟩ := hp
      rw [congrFun (hB0 u), congrFun (hB0 u)] at he
      obtain ⟨-, n, hn⟩ := S.circle_eq_imp he
      have hn0 : n = 0 := by
        have h2 : |(n : ℝ)| < 1 := by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2]
        rw [← Int.cast_abs] at h2
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
      rw [hn0, Int.cast_zero] at hn
      linarith)
    (fun u hu p _ _ => by
      rw [hB0 u]
      set t := p.1
      obtain ⟨p', q, hp', hpq⟩ := ((hT.2.1 j).2 t (mem_univ t)).2
      have hγ : deriv (fun t => boxToCube S.toTangleB (S.circle j t)) t =
          boxToCubeLinear S.toTangleB (deriv (S.circle j) t) :=
        deriv_boxToCube_comp _ (S.circle_contDiff j) t
      have hJ : DifferentiableAt ℝ (J j) ((t, 0) : ℝ × ℂ) :=
        (hT.2.1 j).1.differentiable (by simp) _
      have hline : HasDerivAt (fun a : ℝ => (t, ((Real.sin a : ℝ) : ℂ)))
          (((0 : ℝ), (1 : ℂ))) 0 := by
        have h := (hasDerivAt_const (0 : ℝ) t).prodMk (Real.hasDerivAt_sin 0).ofReal_comp
        simpa using h
      have hJl := hJ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
      have h12 : deriv (fun a : ℝ => circleTube S J j (t, ((Real.sin a : ℝ) : ℂ))) 0 =
          p' • ν t + q • deriv (S.circle j) t := by
        show deriv (fun a : ℝ => cubeCoords S.toTangleB
          ((J j ∘ fun a : ℝ => (t, ((Real.sin a : ℝ) : ℂ))) a)) 0 = _
        rw [deriv_cubeCoords_comp _ hJl.differentiableAt, hJl.deriv, hpq, hγ]
        simp only [map_smul, map_add, coords3_cubeToBoxLinear_boxToCubeLinear]
        rfl
      have hd1 : HasDerivAt (fun a : ℝ => circleTube S J j (t, ((Real.sin a : ℝ) : ℂ)))
          (p' • ν t + q • deriv (S.circle j) t) 0 := by
        rw [← h12]
        exact ((hA.differentiable (by simp) _).comp 0 hline.differentiableAt).hasDerivAt
      have hd2 : HasDerivAt (fun a : ℝ => S.circle j t + a • ν t) (ν t) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ν t)).const_add (S.circle j t)
      have hd : HasDerivAt (B u t) (((1 - u) * p' + u) • ν t +
          ((1 - u) * q) • deriv (S.circle j) t) 0 :=
        ((hd1.const_smul (1 - u)).add (hd2.const_smul u)).congr_deriv (by module)
      rw [hd.deriv]
      refine linearIndependent_pair_smul_add ((LinearIndependent.pair_iff' ?_).2 fun r hr =>
        S.circleFrame_not_tangent j t r hr.symm) ?_ _
      · exact S.circle_deriv_ne_zero j t
      · rcases hu.2.lt_or_eq with h | h
        · nlinarith [mul_pos (sub_pos.2 h) hp', hu.1]
        · simp [h])
  obtain ⟨ε₀, hε₀, hL⟩ := hLk
  set a := min (min ε 1) (ε₀ / 2)
  have ha : 0 < a := lt_min (lt_min hε one_pos) (half_pos hε₀)
  have haε : a ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have ha1 : a ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hBp : ∀ u, Periodic (fun t => B u t a) 1 := fun u t => by
    simp only [hB]
    have hw : ‖((Real.sin a : ℝ) : ℂ)‖ ≤ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith [Real.abs_sin_le_one a]
    have hp : circleTube S J j (t + 1, ((Real.sin a : ℝ) : ℂ)) =
        circleTube S J j (t, ((Real.sin a : ℝ) : ℂ)) := hT.circleTube_periodic j hw t
    rw [hp, S.circle_periodic j t, show ν (t + 1) = ν t from S.circleFrame_periodic j t]
  have hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, S.circle j s ≠ B u t a := by
    intro u hu s t he
    set x := Int.fract t
    set y := s - t - round (s - t)
    have hy : y ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by
      have := abs_le.1 (abs_sub_round (s - t))
      exact ⟨by linarith, by linarith⟩
    have hx : x ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have hB1 : B u x a = B u t a := by
      have := (hBp u).sub_int_mul_eq (x := t) ⌊t⌋
      rw [mul_one] at this
      exact this
    have hB2 : B u (x + y) 0 = S.circle j s := by
      have h := Periodic.sub_int_mul_eq (S.circle_periodic j) (x := s) (⌊t⌋ + round (s - t))
      rw [congrFun (hB0 u), ← h]
      congr 1
      simp only [x, y, Int.fract]
      push_cast
      ring
    have := hband u hu (x, x + y) ⟨(x, y), ⟨hx, hy⟩, rfl⟩ a 0 (by rwa [abs_of_pos ha])
      (by simpa using hε.le) (hB1.trans (he.symm.trans hB2.symm))
    exact ha.ne' this.2
  have hsin : Real.sin a ∈ Ioc (0 : ℝ) 1 :=
    ⟨Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_gt_three]), Real.sin_le_one a⟩
  have hc2 : ContDiff ℝ 2 (S.circle j) := contDiff_infty.1 (S.circle_contDiff j) 2
  rw [hT.gaussLinking_circleTube_radial j hc2 (S.circle_periodic j) (u := Real.sin a)
    ⟨hsin.1.le, hsin.2⟩ fun x hx s t he => by
    rw [← hT.circleTube_core] at he
    have := (hT.circleTube_inj (by simp) (norm_ofReal_le_two ⟨hsin.1.le.trans hx.1, hx.2⟩) he).2.2
    have hx0 : x = 0 := by exact_mod_cast this.symm
    linarith [hx.1, hsin.1]]
  have key := gaussLinking_eq_of_disjoint_on_uIcc (T := 1) (c₁ := fun _ => S.circle j)
    (c₂ := fun u t => B u t a) (hc2.comp contDiff_snd)
    (hBs.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)))
    (fun _ => S.circle_periodic j) (fun u => hBp u) (u := 0) (u' := 1)
    fun u hu => hne u (by rwa [uIcc_of_le zero_le_one] at hu)
  simp only [hB, sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] at key
  rw [key]
  obtain ⟨m, hm⟩ := exists_int_gaussLinking (T := 1) (hc2.of_le (by norm_num))
    ((hc2.add ((contDiff_infty.1 (S.circleFrame_contDiff j) 2).const_smul a)).of_le
      (by norm_num)) (S.circle_periodic j)
    (fun t => by rw [S.circle_periodic j, S.circleFrame_periodic j])
    fun s t he => hne 1 (by simp) s t (by simpa [hB] using he)
  have hma : Lk j j = m := by
    rw [hL a ⟨ha, (min_le_right _ _).trans_lt (half_lt_self hε₀)⟩ j j, curveLinkingNumber_eq, hm,
      mul_div_cancel_left₀ _ (by positivity), round_intCast]
  rw [hm, hma]

/-- **Closed components and parallels of circles link by the writhe and the linking matrix.** -/
theorem gaussLinking_closedCurve_circleTube (hD : D.Presents e S)
    {Lk : Matrix (Fin k) (Fin k) ℤ} (hLk : IsCircleLinkingMatrix S Lk)
    (κ : Fin (g + f) ⊕ Fin k) (j : Fin k) :
    gaussLinking 1 (S.toTangleB.closedCurve κ) (fun t => circleTube S J j (t, 1)) =
      if κ = Sum.inr j then 4 * Real.pi * (Lk j j : ℝ)
      else 2 * Real.pi * (D.writhe (e.symm κ) (e.symm (Sum.inr j)) : ℝ) := by
  have hA : ContDiff ℝ ∞ (circleTube S J j) := hT.contDiff_circleTube j
  have h1 : ‖(1 : ℂ)‖ ≤ 2 := by norm_num
  have hpar : ContDiff ℝ 2 fun t => circleTube S J j (t, 1) :=
    (contDiff_infty.1 hA 2).comp (contDiff_id.prodMk contDiff_const)
  have hcore : (fun t => circleTube S J j (t, ((0 : ℝ) : ℂ))) = S.circle j := funext fun t => by
    simpa using hT.circleTube_core j t
  split_ifs with h
  · subst h
    exact hT.gaussLinking_circle_circleTube_self hLk j
  · have hside : gaussLinking 1 (S.toTangleB.closedCurve κ) (fun t => circleTube S J j (t, 1)) =
        gaussLinking 1 (S.toTangleB.sideCurve (-3) κ) (fun t => circleTube S J j (t, 1)) := by
      rcases κ with i | d
      · obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective i
        have hbox := fun t => hT.circleTube_mem_openBox j t h1
        have key := gaussLinking_closeUp_eq_tent hT.hasPairedEnds.1 (finSumFinEquiv b) (σ := -1)
          (Or.inr rfl) hpar (hT.circleTube_periodic j h1)
          (fun t => by linarith [(hbox t).2.2.1])
          (fun t _ => ⟨(hbox t).2.2.2.2.1, (hbox t).2.2.2.2.2⟩)
          fun τ t he => by
            obtain ⟨p, hp, he'⟩ := hT.tent_eq_boxArcTube_zero b (τ := τ)
              (he ▸ ⟨(hbox t).2.2.2.2.1.le, (hbox t).2.2.2.2.2.le⟩)
            exact hT.boxArcTube_ne_circleTube hp (by simp) h1 (he'.symm.trans he)
        rw [mul_neg, mul_one] at key
        exact key.symm
      · rfl
    have hne : ∀ x ∈ Icc (0 : ℝ) 1, ∀ s t,
        S.toTangleB.sideCurve (-3) κ s ≠ circleTube S J j (t, ((x : ℝ) : ℂ)) := by
      intro x hx s t he
      have hw := norm_ofReal_le_two hx
      rcases κ with i | d
      · obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective i
        simp only [TangleB.sideCurve, Sum.elim_inl] at he
        obtain ⟨-, -, hy, -, hz⟩ := hT.circleTube_mem_openBox j t hw
        rw [← he] at hy hz
        simp only [closeUp_snd_fst, closeUp_snd_snd] at hy hz
        have hq := closeParam_mem_Icc s
        rcases closeOffset_or_closeParam s with h' | h' | h' | h'
        · exact hT.boxArcTube_ne_circleTube (w := 0) hq (by simp) hw (by
            rw [hT.boxArcTube_core b hq, ← he]
            show _ = closeUp _ _ s
            simp [closeUp, h', Prod.mk_zero_zero])
        · have := abs_lt.1 (S.toTangleB.abs_arc_snd_fst_lt (finSumFinEquiv b) hq)
          rw [h'] at hy
          linarith
        · rw [h'] at hz
          rcases (S.arc_zero_mem (finSumFinEquiv b)).2.2.2 with h'' | h'' <;>
            linarith [hz.1, hz.2]
        · rw [h'] at hz
          rcases (S.arc_one_mem (finSumFinEquiv b)).2.2.2 with h'' | h'' <;>
            linarith [hz.1, hz.2]
      · simp only [TangleB.sideCurve, Sum.elim_inr, ← hT.circleTube_core] at he
        exact h (congrArg Sum.inr (hT.circleTube_inj (by simp) hw he).1)
    rw [hside, hT.gaussLinking_circleTube_radial j (S.toTangleB.contDiff_sideCurve _ κ)
      (S.toTangleB.sideCurve_periodic _ κ) (left_mem_Icc.2 zero_le_one) hne, hcore]
    exact hD.sideLinking_eq_writhe hT.hasStandardEnds (κ' := Sum.inr j) h

/-- A tent meets the translates of an end disc out of the box only in their centres. -/
theorem tent_eq_lifted_disc (b' b : ArcIndex g f) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) {w : ℂ}
    (hw : ‖w‖ ≤ 2) {τ : ℝ} (he : S.toTangleB.tent (finSumFinEquiv b') τ =
      boxArcTube S K b (1, w) + ((0 : ℝ), (0 : ℝ), u * S.toTangleB.outward (finSumFinEquiv b))) :
    b' = b ∧ w = 0 ∧ closeParam τ = 1 ∧ closeOffset τ = u := by
  have hz : (boxArcTube S K b (1, w) +
      ((0 : ℝ), (0 : ℝ), u * S.toTangleB.outward (finSumFinEquiv b))).2.2 =
      (S.arc (finSumFinEquiv b) 0).2.2 + u * S.toTangleB.outward (finSumFinEquiv b) := by
    simp [(hT.boxArcTube_end b (Or.inr rfl) hw).2, ← hT.hasPairedEnds.1]
  have e3 := congrArg (fun r : ℝ × ℝ × ℝ => r.2.2) he
  simp only [hz] at e3
  have hface : ∀ l : Fin (g + f), ((S.arc l 0).2.2 = 0 ∧ S.toTangleB.outward l = -1) ∨
      ((S.arc l 0).2.2 = S.height ∧ S.toTangleB.outward l = 1) := fun l => by
    rcases (S.arc_zero_mem l).2.2.2 with h | h
    · exact Or.inl ⟨h, if_pos h⟩
    · exact Or.inr ⟨h, if_neg (by rw [h]; exact S.height_pos.ne')⟩
  have hh := S.height_pos
  rcases hT.tent_legs b' τ with ⟨hp, e⟩ | ⟨-, e⟩ | ⟨x, hx, hpx, e⟩
  · have hb := S.arc_mem_openBox (finSumFinEquiv b') _ hp
    rw [e] at e3
    rcases hface (finSumFinEquiv b) with ⟨h0, ho⟩ | ⟨h0, ho⟩ <;> rw [h0, ho] at e3 <;>
      linarith [hb.2.2.2.2.1, hb.2.2.2.2.2, hu.1]
  · rw [e] at e3
    rcases hface (finSumFinEquiv b) with ⟨h0, ho⟩ | ⟨h0, ho⟩ <;>
      rcases hface (finSumFinEquiv b') with ⟨h0', ho'⟩ | ⟨h0', ho'⟩ <;>
      rw [h0, ho, h0', ho'] at e3 <;> linarith [hu.1, hu.2]
  · have hxm : x ∈ Icc (0 : ℝ) 1 := by rcases hx with rfl | rfl <;> simp
    have hz' : (S.arc (finSumFinEquiv b') x).2.2 = (S.arc (finSumFinEquiv b') 0).2.2 := by
      rcases hx with rfl | rfl
      exacts [rfl, (hT.hasPairedEnds.1 (finSumFinEquiv b')).symm]
    have ho := closeOffset_mem_Icc τ
    rw [e] at e3 he
    simp only [Prod.snd_add, hz'] at e3
    have hou : closeOffset τ = u ∧ S.toTangleB.outward (finSumFinEquiv b') =
        S.toTangleB.outward (finSumFinEquiv b) := by
      rcases hface (finSumFinEquiv b) with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
        rcases hface (finSumFinEquiv b') with ⟨h0', h1'⟩ | ⟨h0', h1'⟩ <;>
        rw [h0, h1, h0', h1'] at e3 <;>
        refine ⟨by linarith [ho.1, hu.1], ?_⟩ <;> rw [h1, h1'] <;>
        linarith [ho.1, hu.1]
    rw [hou.1, hou.2, add_left_inj, ← hT.boxArcTube_core b' hxm] at he
    obtain ⟨hb, hx1, hw0⟩ := hT.boxArcTube_inj hxm (by simp) (by simp) hw he
    exact ⟨hb, hw0.symm, hpx.trans hx1, hou.1⟩

/-- **The meridian links the tent of its arc once and no other component.** -/
theorem gaussLinking_closedCurve_meridian (κ : Fin (g + f) ⊕ Fin k) (b : ArcIndex g f) :
    gaussLinking 1 (S.toTangleB.closedCurve κ)
        (fun t => boxArcTube S K b (1, (Circle.exp (2 * Real.pi * t) : ℂ))) =
      if κ = Sum.inl (finSumFinEquiv b) then 4 * Real.pi else 0 := by
  set i := finSumFinEquiv b
  set w : ℝ → ℂ := fun t => (Circle.exp (2 * Real.pi * t) : ℂ) with hwdef
  have hw1 : ∀ t, ‖w t‖ = 1 := fun t => Circle.norm_coe _
  have hwc : ContDiff ℝ 2 w := by
    have : w = fun t => Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := rfl
    rw [this]
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
      contDiff_const).cexp
  have hwp : Periodic w 1 := fun t => by
    simp only [hwdef, mul_add, mul_one, Circle.exp_add_two_pi]
  have hA : ContDiff ℝ 2 (boxArcTube S K b) := contDiff_infty.1 (hT.contDiff_boxArcTube b) 2
  have hm1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hcl : ContDiff ℝ 2 (S.toTangleB.closedCurve κ) :=
    contDiff_infty.1 (S.toTangleB.contDiff_closedCurve κ) 2
  have hclp : Periodic (S.toTangleB.closedCurve κ) 1 := S.toTangleB.closedCurve_periodic κ
  have hzw : ∀ {v : ℂ}, ‖v‖ ≤ 2 →
      (boxArcTube S K b (1, v)).2.2 = (S.arc i 0).2.2 := fun {v} hv => by
    rw [(hT.boxArcTube_end b (Or.inr rfl) hv).2, hT.hasPairedEnds.1]
  split_ifs with h
  · subst h
    -- lift the disc above the end
    set o := S.toTangleB.outward i
    set d : ℝ × ℝ × ℝ := (0, 0, o)
    have hlift := gaussLinking_eq_of_disjoint_on_uIcc (T := 1)
      (c₁ := fun _ => S.toTangleB.closedCurve (Sum.inl i))
      (c₂ := fun u t => boxArcTube S K b (1, w t) + ((0 : ℝ), (0 : ℝ), u * o))
      (hcl.comp contDiff_snd)
      ((hA.comp (contDiff_const.prodMk (hwc.comp contDiff_snd))).add
        (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_fst.mul contDiff_const))))
      (fun _ => hclp) (fun u t => by rw [hwp t]) (u := 0) (u' := 1 / 2) fun u hu s t he => by
        rw [uIcc_of_le (by norm_num)] at hu
        have := (hT.tent_eq_lifted_disc b b ⟨hu.1, by linarith [hu.2]⟩
          ((hw1 t).trans_le one_le_two) he).2.1
        have h1 := hw1 t
        rw [this, norm_zero] at h1
        norm_num at h1
    simp only [zero_mul, Prod.mk_zero_zero, add_zero] at hlift
    rw [hlift]
    -- the curve near the middle of the leg
    set sgn : ℝ := if b.rightEnd true then 1 else -1
    set U : ℝ × ℝ × ℝ := (0, -(1 / 12), 0)
    set V : ℝ × ℝ × ℝ := (sgn * b.footWidth * S.width / 2, 0, 0)
    set γ := S.toTangleB.tent i
    have hP : ∀ᶠ t in 𝓝 (1 / 4 : ℝ), closeParam t = 1 := by
      have hs : ∀ᶠ t in 𝓝 (1 / 4 : ℝ), 1 / 2 < Real.sin (2 * Real.pi * t) := by
        refine (Real.continuous_sin.comp
          (continuous_const.mul continuous_id)).continuousAt.eventually
          (eventually_gt_nhds ?_)
        show (1 : ℝ) / 2 < Real.sin (2 * Real.pi * (1 / 4))
        rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
        norm_num
      exact hs.mono fun t ht => Real.smoothTransition.one_of_one_le (by linarith)
    have hO : closeOffset = fun t => closeParam (t - 1 / 4) := funext fun t => by
      rw [closeOffset, closeParam,
        show 2 * Real.pi * (t - 1 / 4) = 2 * Real.pi * t - Real.pi / 2 by ring,
        Real.sin_sub_pi_div_two]
      ring_nf
    obtain ⟨κ', hκ', hdκ⟩ := exists_pos_hasDerivAt_closeParam_zero
    have hOd : HasDerivAt closeOffset κ' (1 / 4) := by
      rw [hO]
      exact HasDerivAt.comp_sub_const (1 / 4) (1 / 4) (by simpa using hdκ)
    have hO4 : closeOffset (1 / 4) = 1 / 2 := by
      rw [hO]
      simp only [sub_self, closeParam, mul_zero, Real.sin_zero, add_zero, smoothTransition_one_half]
    have hev : γ =ᶠ[𝓝 (1 / 4 : ℝ)]
        fun t => S.arc i 1 + ((0 : ℝ), (0 : ℝ), closeOffset t * o) := by
      filter_upwards [hP] with t ht
      simp only [γ, TangleB.tent, closeTo, ht, sub_self, zero_smul, one_smul, zero_add,
        add_sub_cancel_left, Prod.smul_mk, smul_eq_mul, mul_zero, o]
    have hγd : HasDerivAt γ ((0 : ℝ), (0 : ℝ), κ' * o) (1 / 4) := by
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      simpa using ((hasDerivAt_const (1 / 4 : ℝ) (0 : ℝ)).prodMk
        ((hasDerivAt_const (1 / 4 : ℝ) (0 : ℝ)).prodMk (hOd.mul_const o))).const_add (S.arc i 1)
    have hγ4 : γ (1 / 4) = S.arc i 1 + ((0 : ℝ), (0 : ℝ), 1 / 2 * o) := by
      rw [hev.eq_of_nhds, hO4]
    have hdisc : ∀ v : ℂ, ‖v‖ ≤ 2 →
        γ (1 / 4) + v.re • U + v.im • V =
          boxArcTube S K b (1, v) + ((0 : ℝ), (0 : ℝ), 1 / 2 * o) := fun v hv => by
      rw [hγ4, hT.boxArcTube_end_eq b hv]
      abel
    have hpos : 0 < sgn * o := by
      have htop := hT.hasStandardEnds.isTopEnd_iff b false
      simp only [TangleB.IsTopEnd, TangleB.endPoint, Bool.false_eq_true, if_false] at htop
      rcases (S.arc_zero_mem i).2.2.2 with h0 | h0 <;> rcases b with x | x <;>
        simp_all [sgn, o, i, TangleB.outward, ArcIndex.rightEnd, ArcIndex.isTop,
          S.height_pos.ne']
    have hD : 0 < det3 U V (deriv γ (1 / 4)) := by
      rw [hγd.deriv]
      have hfw := ArcIndex.footWidth_pos b
      have := S.width_pos
      simp only [det3, U, V]
      have hr : 0 < b.footWidth * S.width / 2 * κ' := by positivity
      nlinarith [mul_pos hpos hr]
    have hflat := gaussLinking_flat_meridian (T := 1) (s₀ := 1 / 4) one_pos hcl
      hclp (u := U) (v := V) (fun s x y hxy he => ?_) hD.ne'
    · change _ = 4 * Real.pi * Real.sign (det3 U V (deriv γ (1 / 4))) at hflat
      rw [Real.sign_of_pos hD, mul_one] at hflat
      convert hflat using 3 with t
      have hcs : (w t).re = Real.cos (2 * Real.pi * t) ∧ (w t).im = Real.sin (2 * Real.pi * t) :=
        ⟨Complex.exp_ofReal_mul_I_re _, Complex.exp_ofReal_mul_I_im _⟩
      rw [div_one]
      show _ = γ (1 / 4) + _ + _
      rw [← hcs.1, ← hcs.2, hdisc _ ((hw1 t).trans_le one_le_two)]
    · set v : ℂ := ⟨x, y⟩
      have hv : ‖v‖ ≤ 2 := by
        rw [Complex.norm_def, Complex.normSq_apply]
        exact Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
      obtain ⟨-, hv0, hps, hos⟩ := hT.tent_eq_lifted_disc b b (u := 1 / 2)
        ⟨by norm_num, by norm_num⟩ hv (τ := s) (he.trans (hdisc v hv))
      have hcos : Real.cos (2 * Real.pi * s) = 0 := by
        rw [closeOffset, Real.smoothTransition_eq_half_iff] at hos
        linarith
      have hsin : Real.sin (2 * Real.pi * s) = 1 := by
        rcases mul_self_eq_one_iff.1 (show
          Real.sin (2 * Real.pi * s) * Real.sin (2 * Real.pi * s) = 1
          by nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * s)]) with h | h
        · exact h
        · rw [closeParam, h, Real.smoothTransition.zero_of_nonpos (by norm_num)] at hps
          norm_num at hps
      obtain ⟨m, hm⟩ := (Real.sin_eq_one_iff).1 hsin
      refine ⟨congrArg Complex.re hv0, congrArg Complex.im hv0, m, ?_⟩
      have hpi := Real.pi_pos
      nlinarith [hm]
  · -- the disc shrinks to a point
    have key := gaussLinking_eq_of_disjoint_on_uIcc (T := 1)
      (c₁ := fun _ => S.toTangleB.closedCurve κ)
      (c₂ := fun (u : ℝ) t => boxArcTube S K b (1, (u : ℂ) * w t))
      (hcl.comp contDiff_snd)
      (hA.comp (contDiff_const.prodMk
        ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul (hwc.comp contDiff_snd))))
      (fun _ => hclp) (fun u t => by rw [hwp t]) (u := 1) (u' := 0) fun u hu s t he => by
        rw [uIcc_of_ge zero_le_one] at hu
        have hv : ‖(u : ℂ) * w t‖ ≤ 2 := by
          rw [norm_mul, hw1, mul_one]
          exact norm_ofReal_le_two hu
        rcases κ with i' | d
        · obtain ⟨b', rfl⟩ := finSumFinEquiv.surjective i'
          refine h (congrArg (fun x => Sum.inl (finSumFinEquiv x)) (hT.tent_eq_lifted_disc b' b
            (u := 0) ⟨le_rfl, one_pos⟩ hv (τ := s) ?_).1)
          simpa [Prod.mk_zero_zero, TangleB.closedCurve] using he
        · exact hT.boxArcTube_ne_circleTube hm1 hv (by simp)
            (he.symm.trans (hT.circleTube_core d s).symm)
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul] at key
    rw [key]
    exact gaussLinking_const_right _ _ _

end AreTubesOf

end FiniteTypeFoundations

end
