/-
Discs with connected traces on framed circles which may meet the given discs.
-/
import Canon.Lemmas.DiscEmbedding.Good.CollarPhase
import Canon.Lemmas.DiscEmbedding.Good.CopyBody.StageLoops
import Canon.Lemmas.DiscEmbedding.Good.DualSystem
import Canon.Lemmas.DiscEmbedding.Grope.PairTube.DualTori
import Canon.Lemmas.DiscEmbedding.Grope.StoreyMove
import Canon.Lemmas.DiscEmbedding.Grope.StoreyRestrict
import Canon.Lemmas.DiscEmbedding.Proofs.Good.TraceDiscs
import Canon.Lemmas.DiscEmbedding.TranslationFlow
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.Port.Analysis.CountableAvoidance
import Canon.Lemmas.Port.Manifold.Curve.Complement

/-!
# Discs with connected traces on arbitrary circles

The points of a tube which lie on given discs project to a set of dimension at most two in the
three directions across the circle.  So a small shift moves framed circles off the discs; discs
with connected traces on the shifted circles are carried to the circles by an ambient move
supported in thin tubes inside the open set, which keeps the traces.

## Main results

* `DiscEmbedding.exists_shift_off`: the shift.
* `DiscEmbedding.exists_unshift`: the ambient move.
* `DiscEmbedding.exists_traceDiscs`: the discs.
-/

open Set Filter Function Metric Module Manifold FundamentalGroup
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace DiscEmbedding

/-- The place of a point of a tube across the circle. -/
def acrossPart : ℂ × ℂ →L[ℝ] ℝ × ℂ :=
  (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod (ContinuousLinearMap.snd ℝ ℂ ℂ)

/-- A place across the circle as a shift of the tube. -/
def acrossShift : ℝ × ℂ →L[ℝ] ℂ × ℂ :=
  ((ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight Complex.I).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)

theorem acrossShift_apply (a : ℝ × ℂ) : acrossShift a = ((a.1 : ℂ) * Complex.I, a.2) := by
  simp [acrossShift, Complex.real_smul]

theorem acrossPart_apply (q : ℂ × ℂ) : acrossPart q = (q.1.im, q.2) := rfl

theorem norm_acrossPart_le {q : ℂ × ℂ} {θ : ℝ} :
    ‖acrossPart q‖ ≤ θ ↔ |q.1.im| ≤ θ ∧ ‖q.2‖ ≤ θ := by
  rw [acrossPart_apply, Prod.norm_def, max_le_iff, Real.norm_eq_abs]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] {ι κ : Type*}

omit [T2Space M] in
/-- **Shifts off discs.**  There are arbitrarily small shifts which move the lines of finitely
many tubes off the discs. -/
theorem exists_shift_off [Finite ι] [Finite κ] (D : PlumbedDiscs (𝓡∂ 4) M ι) {C : κ → ℂ × ℂ → M}
    (hC : ∀ w, IsTube (𝓡∂ 4) circlePeriods (C w)) {r : ℝ} (hr : 0 < r) :
    ∃ a : ℝ × ℂ, ‖a‖ < r ∧ ∀ w (s : ℝ), C w (((s : ℂ), 0) + acrossShift a) ∉ D.support := by
  set bad : κ × ι → Set (ℝ × ℂ) := fun p =>
    (fun x => acrossPart (invFun (C p.1) (D.toFun p.2 (x, 0)))) ''
      {x | ‖x‖ ≤ 1 ∧ D.toFun p.2 (x, 0) ∈ range (C p.1)}
  have hdim : ∀ p, dimH (bad p) < (finrank ℝ (ℝ × ℂ) : ℕ) := by
    rintro ⟨w, i⟩
    refine (Port.dimH_image_le_of_contDiffAt fun x hx => ?_).trans_lt ?_
    · obtain ⟨hx1, p, hp⟩ := hx
      have hl := (hC w).isLocalDiffeomorphAt p
      have hDx : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ (fun y : ℂ => D.toFun i (y, 0)) x :=
        ((D.contMDiffOn i).contMDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds
          ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_self D.radius_pos⟩)).comp x
          ((contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt)
      have hg : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℂ) ∞
          (fun y => acrossPart (hl.localInverse (D.toFun i (y, 0)))) x :=
        acrossPart.contMDiff.contMDiffAt.comp x
          ((hp ▸ hl.localInverse_contMDiffAt).comp x hDx)
      refine ((contMDiffAt_iff_contDiffAt.1 hg).of_le (by simp)).congr_of_eventuallyEq ?_
      filter_upwards [hDx.continuousAt.tendsto.eventually
        (show ∀ᶠ y in 𝓝 (D.toFun i (x, 0)), C w (hl.localInverse y) = y from
          hp ▸ hl.localInverse_eventuallyEq_right)] with y hy
      obtain ⟨h2, h1⟩ := ((hC w).eq_iff _ _).1
        ((invFun_eq (f := C w) ⟨_, hy⟩).trans hy.symm)
      obtain ⟨n, hn⟩ := mem_circlePeriods.1 h1
      refine Prod.ext ?_ h2
      have := congrArg Complex.im hn
      simp at this
      simp only [acrossPart_apply]
      linarith
    · rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex]
      exact_mod_cast (by norm_num : 2 < 1 + 2)
  obtain ⟨a, ha, hbad⟩ := (Port.dense_compl_iUnion_of_dimH_lt hdim).exists_dist_lt 0 hr
  refine ⟨a, by simpa [dist_eq_norm, norm_sub_rev] using hbad, fun w s hm => ?_⟩
  obtain ⟨i, x, hx, he⟩ := mem_iUnion.1 hm
  refine ha (mem_iUnion.2 ⟨(w, i), x, ⟨mem_closedBall_zero_iff.1 hx, _, he.symm⟩, ?_⟩)
  obtain ⟨h2, h1⟩ := ((hC w).eq_iff _ _).1 ((invFun_eq (f := C w) ⟨_, he.symm⟩).trans he)
  obtain ⟨n, hn⟩ := mem_circlePeriods.1 h1
  have him := congrArg Complex.im hn
  simp [acrossShift_apply] at him h2
  refine Prod.ext ?_ ?_
  · simp only [acrossPart_apply]
    linarith
  · exact h2

/-- **The move back.**  A small shift across thin disjoint tubes is undone by an ambient move
supported in them. -/
theorem exists_unshift [Finite κ] {U : Set M} {C : κ → ℂ × ℂ → M}
    (hC : ∀ w, IsTube (𝓡∂ 4) circlePeriods (C w)) {ρ : ℝ} (hρ : 0 < ρ)
    (hρU : ∀ w (q : ℂ × ℂ), |q.1.im| ≤ ρ → ‖q.2‖ ≤ ρ → C w q ∈ U)
    (hsep : ∀ w w' (q q' : ℂ × ℂ), w ≠ w' → |q.1.im| ≤ ρ → ‖q.2‖ ≤ ρ → |q'.1.im| ≤ ρ →
      ‖q'.2‖ ≤ ρ → C w q ≠ C w' q') {a : ℝ × ℂ} (ha : ‖a‖ < ρ / 2) :
    ∃ Φ : M ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ M, (∀ w (q : ℂ × ℂ), |q.1.im| ≤ ρ / 4 → ‖q.2‖ ≤ ρ / 4 →
        Φ (C w (q + acrossShift a)) = C w q) ∧
      ∀ x ∉ U, Φ x = x := by
  classical
  obtain ⟨Q, Θ, -, hQ, hΘ, hΘ0, hΘadd, hΘfix, hΘP, -⟩ :=
    exists_translationFlow (E := ℝ × ℂ) (w := fun _ => -a) contDiff_const
      (isCompact_closedBall a (ρ / 4)) (U := ball 0 ρ) isOpen_ball
      (fun z hz r hr => by
        rw [mem_closedBall, dist_eq_norm] at hz
        rw [mem_ball_zero_iff, show z + r • -a = (z - a) + (1 - r) • a by module]
        refine (norm_add_le _ _).trans_lt ?_
        rw [norm_smul, Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 - r by linarith [hr.2])]
        nlinarith [norm_nonneg a, hr.1])
      fun _ _ _ _ => rfl
  set mv : ℝ → ℂ × ℂ → ℂ × ℂ := fun t q =>
    ((q.1.re : ℂ) + ((Θ t (acrossPart q)).1 : ℂ) * Complex.I, (Θ t (acrossPart q)).2)
  have hpart : ∀ t q, acrossPart (mv t q) = Θ t (acrossPart q) := fun t q =>
    Prod.ext (by simp [mv, acrossPart_apply]) rfl
  have hinv : ∀ s t, s + t = 0 → LeftInverse (mv s) (mv t) := fun s t hst q => by
    show (_, _) = q
    rw [hpart, ← hΘadd, hst, hΘ0]
    simp [mv, acrossPart_apply, Complex.re_add_im]
  have hsmooth : ∀ t, ContDiff ℝ ∞ (mv t) := fun t => by
    have h : ContDiff ℝ ∞ fun q : ℂ × ℂ => Θ t (acrossPart q) :=
      hΘ.comp (contDiff_const.prodMk acrossPart.contDiff)
    exact ((Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp contDiff_fst)).add
      ((Complex.ofRealCLM.contDiff.comp h.fst).mul contDiff_const)).prodMk h.snd
  have hper : ∀ t z v, ∀ l ∈ circlePeriods, mv t (z + l, v) = mv t (z, v) + (l, 0) :=
    fun t z v l hl => by
    obtain ⟨n, rfl⟩ := mem_circlePeriods.1 hl
    refine Prod.ext ?_ ?_ <;> simp [mv, acrossPart_apply]
    ring
  set K : κ → Set M := fun w => C w ''
    ((fun p : ℝ × (ℝ × ℂ) => ((p.1 : ℂ) + (p.2.1 : ℂ) * Complex.I, p.2.2)) ''
      (Icc (0 : ℝ) 1 ×ˢ closedBall 0 ρ))
  have hK : ∀ w, IsCompact (K w) := fun w => ((isCompact_Icc.prod (isCompact_closedBall _ _)).image
    (by fun_prop)).image (hC w).contMDiff.continuous
  have hKmem : ∀ w x, x ∈ K w → ∃ q, C w q = x ∧ |q.1.im| ≤ ρ ∧ ‖q.2‖ ≤ ρ := by
    rintro w _ ⟨_, ⟨p, ⟨-, hp⟩, rfl⟩, rfl⟩
    obtain ⟨h1, h2⟩ := (max_le_iff (a := ‖p.2.1‖) (b := ‖p.2.2‖)).1 (mem_closedBall_zero_iff.1 hp)
    exact ⟨_, rfl, by simpa [Real.norm_eq_abs] using h1, h2⟩
  have hmemK : ∀ w q, ‖acrossPart q‖ ≤ ρ → C w q ∈ K w := fun w q hq => by
    refine ⟨(((Int.fract q.1.re : ℝ) : ℂ) + (q.1.im : ℂ) * Complex.I, q.2),
      ⟨(Int.fract q.1.re, acrossPart q),
        ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, mem_closedBall_zero_iff.2 hq⟩, rfl⟩,
      ((hC w).eq_iff _ _).2 ⟨rfl, mem_circlePeriods.2 ⟨⌊q.1.re⌋, ?_⟩⟩⟩
    exact Complex.ext (by simp [← Int.self_sub_fract]) (by simp)
  have hKdisj : ∀ w w', w ≠ w' → ∀ x, x ∈ K w → x ∉ K w' := fun w w' hne x hx hx' => by
    obtain ⟨q, hq, h1, h2⟩ := hKmem w x hx
    obtain ⟨q', hq', h1', h2'⟩ := hKmem w' x hx'
    exact hsep w w' q q' hne h1 h2 h1' h2' (hq.trans hq'.symm)
  have hmove : ∀ w, ∃ Φ : M ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ M,
      (∀ q, Φ (C w q) = C w (mv 1 q)) ∧ ∀ x ∉ K w, Φ x = x := fun w =>
    (hC w).exists_diffeomorph_move (hsmooth 1) (hsmooth (-1)) (hper 1) (hper (-1))
      (hinv _ _ (by norm_num)) (hinv _ _ (by norm_num)) (hK w) (image_subset_range _ _)
      fun q hq => by
        have h : acrossPart q ∉ Q := fun h => hq (hmemK w q (mem_ball_zero_iff.1 (hQ h)).le)
        constructor <;>
          (show (_, _) = q; rw [hΘfix _ _ h]; simp [acrossPart_apply, Complex.re_add_im])
  choose Φ hΦ hΦfix using hmove
  cases nonempty_fintype κ
  suffices ∀ S : Finset κ, ∃ Ψ : M ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ M,
      (∀ w ∈ S, ∀ q : ℂ × ℂ, |q.1.im| ≤ ρ / 4 → ‖q.2‖ ≤ ρ / 4 →
        Ψ (C w (q + acrossShift a)) = C w q) ∧
      ∀ x, (∀ w ∈ S, x ∉ K w) → Ψ x = x by
    obtain ⟨Ψ, h1, h2⟩ := this Finset.univ
    refine ⟨Ψ, fun w => h1 w (Finset.mem_univ w), fun x hx => h2 x fun w _ hm => hx ?_⟩
    obtain ⟨q, rfl, hq, hq'⟩ := hKmem w x hm
    exact hρU w q hq hq'
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨Diffeomorph.refl _ _ _, by simp, fun x _ => rfl⟩
  | insert b S hb ih =>
    obtain ⟨Ψ, hΨ, hΨfix⟩ := ih
    refine ⟨Ψ.trans (Φ b), fun w hw q hq hq' => ?_, fun x hx => ?_⟩
    · have hq0 : ‖acrossPart q‖ ≤ ρ / 4 := norm_acrossPart_le.2 ⟨hq, hq'⟩
      have hqa : acrossPart (q + acrossShift a) = acrossPart q + a := by
        rw [map_add]
        exact congrArg _ (Prod.ext (by simp [acrossShift_apply, acrossPart_apply])
          (by simp [acrossShift_apply, acrossPart_apply]))
      show Φ b (Ψ _) = _
      rcases eq_or_ne w b with rfl | hwb
      · rw [hΨfix _ fun w' hw' => hKdisj w w' (fun e => hb (e ▸ hw')) _ (hmemK w _ ?_), hΦ]
        · congr 1
          have h := hΘP (acrossPart (q + acrossShift a))
            (by rw [mem_closedBall, dist_eq_norm, hqa, add_sub_cancel_right]; exact hq0) 1
            ⟨zero_le_one, le_rfl⟩
          show (_, _) = q
          rw [h, one_smul, hqa, add_neg_cancel_right]
          simp [acrossShift_apply, acrossPart_apply, Complex.re_add_im]
        · rw [hqa]
          exact (norm_add_le _ _).trans (by linarith)
      · rw [hΨ w ((Finset.mem_insert.1 hw).resolve_left hwb) q hq hq',
          hΦfix b _ (hKdisj w b hwb _ (hmemK w q (by linarith)))]
    · show Φ b (Ψ x) = x
      rw [hΨfix x fun w hw => hx w (Finset.mem_insert_of_mem hw),
        hΦfix b x (hx b (Finset.mem_insert_self b S))]

variable {o : Orientation (𝓡∂ 4) M}
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))} {U W : Set M}

/-- **Discs with connected traces on arbitrary circles.**  If plumbed discs have collars in `U`
and connected traces in it, also for small parallels, then disjoint framed circles in `U` whose
classes are in the normal closure of the rims bound plumbed discs which leave the circles turned
and have connected traces in `U`. -/
theorem exists_traceDiscs [Finite ι] [Finite κ] (hU : IsOpen U) (hW : IsOpen W)
    (hWint : W ⊆ (𝓡∂ 4).interior M) (hUW : U ⊆ W) (D₀ : PlumbedDiscs (𝓡∂ 4) M ι)
    (hD₀ : D₀.support ⊆ W)
    (hpos₀ : ∀ i, ∀ z ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D₀.radius,
      (Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o (D₀.toFun i) z)
    {δ : ℝ} (hδ : 0 < δ)
    (hcollar : ∀ i, ∀ x : ℂ, 1 - δ < ‖x‖ → ‖x‖ ≤ 1 → D₀.toFun i (x, 0) ∈ U)
    (htrace : ∀ i (v : ℂ), ‖v‖ < δ → IsPreconnected {x : ℂ | ‖x‖ < 1 ∧ D₀.toFun i (x, v) ∈ U})
    {C : κ → ℂ × ℂ → M} (hC : ∀ w, IsTube (𝓡∂ 4) circlePeriods (C w))
    (hpos : ∀ w, (Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o (C w ∘ collarSwap) 0)
    (hCU : ∀ w (s : ℝ), C w ((s : ℂ), 0) ∈ U)
    (hdisj : Pairwise fun w w' => ∀ s t : ℝ, C w ((s : ℂ), 0) ≠ C w' ((t : ℂ), 0))
    (old : ι → C(Circle, ↥U))
    (hold : ∀ i (s : ℝ), (old i (Circle.exp (2 * Real.pi * s)) : M) =
      D₀.toFun i (Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I), 0))
    (new : κ → C(Circle, ↥U))
    (hnew : ∀ w (s : ℝ), (new w (Circle.exp (2 * Real.pi * s)) : M) = C w ((s : ℂ), 0))
    {y : κ → ↥U} {g : ∀ w, FundamentalGroup (↥U) (y w)}
    (hg : ∀ w, RepresentsLoop (g w) (new w))
    (hmem : ∀ w, g w ∈ Subgroup.normalClosure {a | ∃ i, RepresentsLoop a (old i)}) :
    ∃ (D : PlumbedDiscs (𝓡∂ 4) M κ) (j : κ → ℤ), D.support ⊆ W ∧
      (∀ w, D.HasCollar w (turnCircle (j w) (C w))) ∧
      ∀ w, IsPreconnected {x : ℂ | ‖x‖ < 1 ∧ D.toFun w (x, 0) ∈ U} := by
  obtain ⟨ρ, hρ, hρU, hsep⟩ := (((eventually_thin_tubes hU hC hCU hdisj).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists.imp
      fun _ h => And.intro h.2 h.1
  obtain ⟨a, ha, hoff⟩ := exists_shift_off D₀ hC (r := ρ / 2) (by linarith)
  have hc : ∀ w, Continuous (C w) := fun w => (hC w).contMDiff.continuous
  have hshift : ∀ (s : ℝ) (t : ℝ), |t| ≤ 1 →
      |(((s : ℂ), (0 : ℂ)) + t • acrossShift a).1.im| ≤ ρ ∧
        ‖(((s : ℂ), (0 : ℂ)) + t • acrossShift a).2‖ ≤ ρ := fun s t ht => by
    obtain ⟨h1, h2⟩ := max_lt_iff.1 ha
    refine ⟨?_, ?_⟩ <;> simp [acrossShift_apply, abs_mul]
    · rw [Real.norm_eq_abs] at h1
      nlinarith [abs_nonneg a.1]
    · nlinarith [norm_nonneg a.2]
  -- the shifted circles
  set C' : κ → ℂ × ℂ → M := fun w q => C w (q + acrossShift a) with hC'def
  have hC' : ∀ w, IsTube (𝓡∂ 4) circlePeriods (C' w) := fun w => by
    convert ((hC w).translate ((a.1 : ℂ) * Complex.I)).translate_snd a.2 using 1
    funext q
    simp [C', acrossShift_apply, Prod.add_def, add_comm]
  have hpos' : ∀ w, (Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o (C' w ∘ collarSwap) 0 :=
    fun w => by
    have hd : ∀ p, MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (C w ∘ collarSwap) p := fun p =>
      ((hC w).contMDiff.comp collarSwap.contDiff.contMDiff).mdifferentiableAt (by simp)
    set c := collarSwap.symm (acrossShift a)
    have hT : HasFDerivAt (fun q : ℂ × ℂ => q + c) (ContinuousLinearMap.id ℝ (ℂ × ℂ)) 0 :=
      (hasFDerivAt_id _).add_const _
    have he : C' w ∘ collarSwap = (C w ∘ collarSwap) ∘ fun q => q + c := funext fun q => by
      show C w (collarSwap q + acrossShift a) = C w (collarSwap (q + c))
      rw [map_add, ContinuousLinearEquiv.apply_symm_apply]
    rw [he]
    obtain ⟨A, hA, hAo⟩ := (Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).preservesAt_id
      (0 : ℂ × ℂ)
    refine Orientation.PreservesAt.comp ((hpos w).of_isPreconnected
      isPreconnected_univ (fun q _ => (((hC w).contMDiff.comp
        collarSwap.contDiff.contMDiff).contMDiffAt).of_le (by simp)) (fun q _ => ?_) (mem_univ _)
      (mem_univ _)) ⟨A, fun v => (hA v).trans ?_, hAo⟩ (hd _) hT.differentiableAt.mdifferentiableAt
    · rw [mfderiv_comp q ((hC w).contMDiff.mdifferentiableAt (by simp))
        collarSwap.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, collarSwap.fderiv]
      exact ((hC w).bijective_mfderiv _).comp collarSwap.bijective
    · rw [mfderiv_id, mfderiv_eq_fderiv, hT.fderiv]
      rfl
  have hline : ∀ w (s : ℝ), C' w ((s : ℂ), 0) = C w (((s : ℂ), 0) + (1 : ℝ) • acrossShift a) :=
    fun w s => by rw [one_smul]
  have hCU' : ∀ w (s : ℝ), C' w ((s : ℂ), 0) ∈ U := fun w s => by
    rw [hline]
    exact hρU w _ (hshift s 1 (by norm_num)).1 (hshift s 1 (by norm_num)).2
  have hdisj' : Pairwise fun w w' => ∀ s t : ℝ, C' w ((s : ℂ), 0) ≠ C' w' ((t : ℂ), 0) :=
    fun w w' hne s t => by
    simp only [hline]
    exact hsep w w' _ _ hne (hshift s 1 (by norm_num)).1 (hshift s 1 (by norm_num)).2
      (hshift t 1 (by norm_num)).1 (hshift t 1 (by norm_num)).2
  -- their loops are those of the circles
  have hloop : ∀ w, ∃ γ : C(Circle, C(I, ↥U)), ∀ (s : ℝ) (t : I),
      (γ (Circle.exp (2 * Real.pi * s)) t : M) =
        C w (((s : ℂ), 0) + (t : ℝ) • acrossShift a) := fun w => by
    have hmem' : ∀ (s : ℝ) (t : I), C w (((s : ℂ), 0) + (t : ℝ) • acrossShift a) ∈ U := fun s t =>
      hρU w _ (hshift s t (abs_le.2 ⟨by linarith [t.2.1], t.2.2⟩)).1
        (hshift s t (abs_le.2 ⟨by linarith [t.2.1], t.2.2⟩)).2
    let G : C(ℝ × I, ↥U) := ⟨fun z => ⟨_, hmem' z.1 z.2⟩,
      Continuous.subtype_mk ((hc w).comp (by fun_prop)) _⟩
    obtain ⟨γ, hγ⟩ := exists_circleMap_of_periodic (g := G.curry) G.curry.continuous fun s => by
      refine ContinuousMap.ext fun t => Subtype.ext (((hC w).eq_iff _ _).2 ⟨?_, ?_⟩)
      · simp
      · exact mem_circlePeriods.2 ⟨-1, by simp⟩
    exact ⟨γ, fun s t => by rw [hγ]; rfl⟩
  choose γ hγ using hloop
  set new' : κ → C(Circle, ↥U) := fun w =>
    ⟨fun x => γ w x 1, (continuous_eval_const 1).comp (γ w).continuous⟩
  have hhom : ∀ w, (new w).Homotopic (new' w) := fun w => by
    refine ⟨{
      toContinuousMap := (γ w).uncurry.comp ⟨Prod.swap, continuous_swap⟩
      map_zero_left := fun x => ?_
      map_one_left := fun x => rfl }⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective x
    refine Subtype.ext ?_
    show (γ w (Circle.exp θ) 0 : M) = (new w (Circle.exp θ) : M)
    rw [show θ = 2 * Real.pi * (θ / (2 * Real.pi)) by field_simp, hγ, hnew]
    simp
  obtain ⟨D, j, hDW, -, -, hDcol, hDtr⟩ := exists_traceDiscs_off hU hW hWint hUW D₀ hD₀ hpos₀ hδ
    hcollar htrace hC' hpos' hCU' hdisj' hoff old hold new'
    (fun w s => by
      show (γ w _ 1 : M) = _
      rw [hγ, hline]
      rfl)
    (fun w => (hg w).of_homotopic (hhom w)) hmem
  obtain ⟨Φ, hΦ, hΦfix⟩ := exists_unshift hC hρ hρU hsep ha
  have hkeep : ∀ (V : Set M), U ⊆ V → ∀ x, Φ x ∈ V ↔ x ∈ V := fun V hV x => by
    by_cases hx : x ∈ U
    · refine iff_of_true ?_ (hV hx)
      by_contra h
      have := Φ.injective (hΦfix _ fun h' => h (hV h'))
      exact h (by rw [show Φ x = x from this]; exact hV hx)
    · rw [hΦfix x hx]
  refine ⟨(D.comap Sum.inr Sum.inr_injective).map Φ, j, ?_, fun w => ?_, fun w => ?_⟩
  · rw [PlumbedDiscs.support_map]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, hw⟩ := mem_iUnion.1 hx
    exact (hkeep W hUW x).2 (hDW (mem_iUnion.2 ⟨.inr w, hw⟩))
  · obtain ⟨δ', hδ', hcol⟩ := hDcol w
    refine ⟨min δ' (ρ / 8), lt_min hδ' (by linarith), fun s t v ht hv => ?_⟩
    have h := hcol s t v (ht.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _))
    refine (congrArg Φ h).trans (hΦ w _ ?_ ?_)
    · exact ((Complex.abs_re_le_norm v).trans_eq' (by simp)).trans
        (by linarith [min_le_right δ' (ρ / 8)])
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      linarith [Complex.abs_im_le_norm v, min_le_right δ' (ρ / 8)]
  · have he : {x : ℂ | ‖x‖ < 1 ∧ ((D.comap Sum.inr Sum.inr_injective).map Φ).toFun w (x, 0) ∈ U} =
        {x : ℂ | ‖x‖ < 1 ∧ D.toFun (.inr w) (x, 0) ∈ U} := by
      ext x
      exact and_congr_right fun _ => hkeep U Subset.rfl _
    rw [he]
    exact hDtr _

end DiscEmbedding
