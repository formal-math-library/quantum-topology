/-
A column in which the legs of a coupon are straightened.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Germs.Straightening

/-!
# The column that straightens the legs of a coupon

A map `T` of space reads a neighbourhood of the square of a coupon, the coupon being the square
itself, and the legs leave it tangent to given target curves in its plane.  Then an embedded
column shows the coupon and its legs along a profile, and along another profile the legs run
straight along the targets near the ports.  In the windows, which may be as short as wanted, the
new legs stay near the ports with their velocities, and their framings between the old one and
the front.

## Main definitions

* `FieldTheoryResults.Orbifold.Germs.IsStraightened`: what is said of the new leg at one place.

## Main results

* `FieldTheoryResults.Orbifold.Germs.exists_straight_column`: the column with the two profiles.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Filter DGGPR DGGPR.Spanning
open scoped ContDiff Topology

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold.Germs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- The leg `γ`, framed by `ν` on the window `[0, w]` and read by `T`, is `ε₀`-near its port
`(η (level top), level top, 0)` with velocity `b` times `(o η', o, 0)` and with the slope of the
framing between `0` and `ρ₀`, and near the port runs along the target `η`, framed by the
front. -/
def IsStraightened (T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (O : Set (ℝ × ℝ × ℝ)) (top : Bool) (η : ℝ → ℝ)
    (b ρ₀ ε₀ w : ℝ) (γ ν : ℝ → ℝ × ℝ × ℝ) : Prop :=
  ∃ N : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ N ∧
    (∀ u ∈ Icc 0 w, N u ∈ O ∧ γ u = T (N u) ∧ (0 < u → 0 < toEnd top (N u).2.1) ∧
      ‖N u - (η (level top), level top, 0)‖ < ε₀ ∧
      ‖deriv N u - b • (outward top * deriv η (level top), outward top, 0)‖ < ε₀ ∧
      ∃ θ ∈ Icc (0 : ℝ) 1, ∃ r : ℝ, |r - θ * ρ₀| < ε₀ ∧ ∃ β > (0 : ℝ), ∃ κ : ℝ,
        ν u = β • fderiv ℝ T (N u) (r, 0, 1) + κ • fderiv ℝ T (N u) (deriv N u)) ∧
    ∃ e > (0 : ℝ), ∃ k > (0 : ℝ), ∀ u ∈ Icc 0 e,
      (N u).1 = η (N u).2.1 ∧ (N u).2.2 = 0 ∧ ν u = k • fderiv ℝ T (N u) (0, 0, 1)

variable {D : Diagram A B} {c : Fin D.graph.coupons} {T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {O : Set (ℝ × ℝ × ℝ)}

/-- The neighbourhood of a coupon in which only its legs are seen, next to their ports. -/
theorem IsPrismChart.exists_clean (hT : IsPrismChart D c T O) {η₁ : ℝ} (hη : 0 < η₁) :
    ∃ τ > (0 : ℝ), ∀ x : ℝ × ℝ × ℝ, x.1 ∈ Icc (-τ) (1 + τ) → x.2.1 ∈ Icc (-τ) (1 + τ) →
      |x.2.2| ≤ τ → x ∈ O ∧ (∀ c', c' ≠ c → ∀ q ∈ unitSquare, D.plaque c' q ≠ T x) ∧
        ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s = T x →
          ∃ p : Place D.graph c, (legAt p).1 = r ∧ -toEnd (legAt p).2 s < η₁ := by
  classical
  set Pl := ⋃ (c' : Fin D.graph.coupons) (_ : c' ≠ c), D.plaque c' '' unitSquare
  set K := ⋃ r, D.strand r '' (Icc 0 1 ∩
    ⋂ (p : Place D.graph c) (_ : (legAt p).1 = r), {s | η₁ ≤ -toEnd (legAt p).2 s})
  have hPl : IsClosed Pl := (isCompact_iUnion fun c' => isCompact_iUnion fun _ =>
    (isCompact_Icc.prod isCompact_Icc).image (D.plaque_contDiff c').continuous).isClosed
  have hK : IsClosed K := (isCompact_iUnion fun r => (isCompact_Icc.inter_right
    (isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_le continuous_const
      (continuous_toEnd _).neg)).image (D.strand_contDiff r).continuous).isClosed
  have hsq : IsCompact ((fun q : ℝ × ℝ => (q.1, q.2, (0 : ℝ))) '' unitSquare) :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hsub : (fun q : ℝ × ℝ => (q.1, q.2, (0 : ℝ))) '' unitSquare ⊆
      O ∩ T ⁻¹' (Plᶜ ∩ Kᶜ) := by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨hT.square_mem q hq, fun hm => ?_, fun hm => ?_⟩
    · obtain ⟨c', hc', q', hq', e⟩ := mem_iUnion₂.1 hm
      exact hc' (D.plaque_injective c' c q' q hq' hq (e.trans (hT.plaque q hq).symm)).1
    · obtain ⟨r, s, ⟨hs, hfar⟩, e⟩ := mem_iUnion.1 hm
      obtain ⟨e', top, hleg, rfl, -⟩ :=
        D.strand_plaque r c s q hs hq (e.trans (hT.plaque q hq).symm)
      obtain ⟨p, -, hp⟩ := exists_legAt hleg
      have := mem_iInter₂.1 hfar p (congrArg Prod.fst hp)
      simp [show (legAt p).2 = e' from congrArg Prod.snd hp, toEnd] at this
      linarith
  obtain ⟨τ, hτ, hth⟩ := hsq.exists_thickening_subset_open
    (hT.isOpen.inter ((hPl.isOpen_compl.inter hK.isOpen_compl).preimage hT.smooth.continuous)) hsub
  refine ⟨τ / 2, half_pos hτ, fun x h1 h2 h3 => ?_⟩
  obtain ⟨hO, hP, hK'⟩ := hth (Metric.mem_thickening_iff.2
    ⟨_, ⟨(max 0 (min 1 x.1), max 0 (min 1 x.2.1)),
      ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
        le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, rfl⟩, (by
      have key : ∀ v ∈ Icc (-(τ / 2)) (1 + τ / 2), |v - max 0 (min 1 v)| ≤ τ / 2 := by
        intro v hv
        rw [abs_le]
        rcases le_total v 0 with h | h <;> rcases le_total v 1 with h' | h' <;>
          simp [h, h'] <;> (try constructor) <;> linarith [hv.1, hv.2]
      rw [dist_eq_norm, Prod.norm_def, Prod.norm_def]
      simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, sub_zero, max_lt_iff]
      exact ⟨(key _ h1).trans_lt (by linarith), (key _ h2).trans_lt (by linarith),
        h3.trans_lt (by linarith)⟩)⟩)
  refine ⟨hO, fun c' hc q hq e => hP (mem_iUnion₂.2 ⟨c', hc, q, hq, e⟩), fun r s hs e => ?_⟩
  by_contra! hfar
  exact hK' (mem_iUnion.2 ⟨r, s, ⟨hs, mem_iInter₂.2 fun p hp => hfar p hp⟩, e⟩)

/-- Small positive numbers below a bound. -/
theorem exists_pos_of_eventually {p : ℝ → Prop} (h : ∀ᶠ x in 𝓝 (0 : ℝ), p x) :
    ∃ x > (0 : ℝ), p x :=
  (Eventually.and (show ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioi (0 : ℝ) from self_mem_nhdsWithin)
    (h.filter_mono nhdsWithin_le_nhds)).exists

/-- What holds near zero holds up to some distance. -/
theorem exists_forall_abs_le {p : ℝ → Prop} (h : ∀ᶠ x in 𝓝 (0 : ℝ), p x) :
    ∃ l > (0 : ℝ), ∀ x, |x| ≤ l → p x := by
  obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.1 h
  exact ⟨d / 2, half_pos hd, fun x hx => hball (by rw [Real.dist_eq, sub_zero]; linarith)⟩

/-- The functions of all legs at a coupon that leave it tangent to targets in its plane. -/
theorem IsPrismChart.exists_legs (hT : IsPrismChart D c T O) {η : Place D.graph c → ℝ → ℝ}
    {b : Place D.graph c → ℝ} (hb : ∀ p, 0 < b p)
    (hport : ∀ p, η p (level p.1) ∈ Icc (0 : ℝ) 1 ∧
      D.strand (legAt p).1 (level (legAt p).2) = T (η p (level p.1), level p.1, 0))
    (htan : ∀ p, deriv (fun u => D.strand (legAt p).1 (before (legAt p).2 u)) 0 =
      b p • fderiv ℝ T (η p (level p.1), level p.1, 0)
        (outward p.1 * deriv (η p) (level p.1), outward p.1, 0)) :
    (∀ p, η p (level p.1) ∈ Ioo (0 : ℝ) 1) ∧
      (∀ top (j j' : Fin (D.graph.legs c top).length), j < j' →
        η ⟨top, j⟩ (level top) < η ⟨top, j'⟩ (level top)) ∧
      ∃ (η₀ : Place D.graph c → ℝ) (σ Y X ρ : Place D.graph c → ℝ → ℝ), ∀ p,
        IsLegData T (fun u => D.strand (legAt p).1 (before (legAt p).2 u))
          (fun u => D.framing (legAt p).1 (before (legAt p).2 u)) p.1 (η p (level p.1))
          (outward p.1 * deriv (η p) (level p.1)) (η₀ p) (σ p) (Y p) (X p) (ρ p) ∧
        deriv (σ p) 0 = b p := by
  obtain ⟨a, haI, hmono, hfeet⟩ := exists_feet D c
  have hlev : ∀ top : Bool, level top ∈ Icc (0 : ℝ) 1 := fun top => by cases top <;> simp [level]
  have hηa : ∀ p, η p (level p.1) = a p := fun p => congrArg Prod.fst
    (D.plaque_injective c c (η p (level p.1), level p.1) (a p, level p.1) ⟨(hport p).1, hlev _⟩
      ⟨Ioo_subset_Icc_self (haI p), hlev _⟩
      (((hT.plaque _ ⟨(hport p).1, hlev _⟩).trans (hport p).2.symm).trans (hfeet p).1)).2
  have hsqp : ∀ p, (a p, level p.1) ∈ unitSquare := fun p =>
    ⟨Ioo_subset_Icc_self (haI p), hlev _⟩
  have hbs : ∀ e, ContDiff ℝ ∞ (before e) := fun e => (contDiff_fromEnd e).comp contDiff_neg
  refine ⟨fun p => hηa p ▸ haI p, fun top j j' h => ?_, ?_⟩
  · rw [hηa ⟨top, j⟩, hηa ⟨top, j'⟩]
    exact hmono top j j' h
  have hdata : ∀ p, ∃ (η₀ : ℝ) (σ Y X ρ : ℝ → ℝ), IsLegData T
      (fun u => D.strand (legAt p).1 (before (legAt p).2 u))
      (fun u => D.framing (legAt p).1 (before (legAt p).2 u)) p.1 (η p (level p.1))
      (outward p.1 * deriv (η p) (level p.1)) η₀ σ Y X ρ ∧ deriv σ 0 = b p := by
    intro p
    have hO : (η p (level p.1), level p.1, (0 : ℝ)) ∈ O := by
      rw [hηa]
      exact hT.square_mem _ (hsqp p)
    obtain ⟨η₀, σ, Y, X, ρ, h⟩ := exists_legData (m := outward p.1 * deriv (η p) (level p.1))
      (γ := fun u => D.strand (legAt p).1 (before (legAt p).2 u))
      (ν := fun u => D.framing (legAt p).1 (before (legAt p).2 u)) hT.smooth
      ((D.strand_contDiff _).comp (hbs _)) ((D.framing_contDiff _).comp (hbs _)) (hT.det_pos _ hO)
      (by simpa [before_zero] using (hport p).2) (hb p) (htan p) (by
        have h := (hfeet p).2
        rw [fderiv_plaque_prism hT.smooth hT.plaque (hsqp p),
          fderiv_plaque_prism hT.smooth hT.plaque (hsqp p)] at h
        simpa [before_zero, hηa] using h)
    refine ⟨η₀, σ, Y, X, ρ, h, ?_⟩
    obtain ⟨hη0, hσs, hYs, hXs, -, hσ0, -, ⟨hY0, hY'⟩, ⟨hX0, hX'⟩, hcurve, -⟩ := h
    set Pt : ℝ → ℝ × ℝ × ℝ := fun s => (Y s, fromEnd p.1 s, X s)
    have hPt : HasDerivAt Pt (outward p.1 * deriv (η p) (level p.1), outward p.1, 0) 0 :=
      ((hYs.differentiable (by simp) 0).hasDerivAt.congr_deriv hY').prodMk
        ((hasDerivAt_fromEnd _ _).prodMk
          ((hXs.differentiable (by simp) 0).hasDerivAt.congr_deriv hX'))
    have hpt0 : Pt 0 = (η p (level p.1), level p.1, 0) := by simp [Pt, hY0, hX0, fromEnd]
    have h1 : HasDerivAt (fun u => T (Pt (σ u)))
        (fderiv ℝ T (η p (level p.1), level p.1, 0)
          (deriv σ 0 • (outward p.1 * deriv (η p) (level p.1), outward p.1, (0 : ℝ)))) 0 := by
      have := (hT.smooth.differentiable (by simp) (Pt (σ 0))).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((show HasDerivAt Pt (outward p.1 * deriv (η p) (level p.1), outward p.1, 0) (σ 0) from
          hσ0.symm ▸ hPt).scomp (0 : ℝ) (hσs.differentiable (by simp) 0).hasDerivAt)
      rwa [hσ0, hpt0] at this
    have h3 := (uniqueDiffOn_Icc hη0 0 (left_mem_Icc.2 hη0.le)).eq_deriv _
      (h1.hasDerivWithinAt.congr (fun x hx => hcurve x hx) (hcurve 0 (left_mem_Icc.2 hη0.le)))
      ((((D.strand_contDiff (legAt p).1).comp (hbs (legAt p).2)).differentiable (by simp)
        0).hasDerivAt).hasDerivWithinAt
    rw [show deriv (D.strand (legAt p).1 ∘ before (legAt p).2) 0 = _ from htan p, ← map_smul] at h3
    have h4 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.1)
      (injective_of_det3_pos _ (hT.det_pos _ hO) h3)
    simp only [Prod.smul_mk, smul_eq_mul] at h4
    exact mul_right_cancel₀ (by cases p.1 <;> simp [outward]) h4
  choose η₀ σ Y X ρ h using hdata
  exact ⟨η₀, σ, Y, X, ρ, h⟩

/-- A weight in the unit interval does not increase a bound. -/
theorem abs_mul_le_of_mem {k x b : ℝ} (hk : k ∈ Icc (0 : ℝ) 1) (hx : |x| ≤ b) : |k * x| ≤ b := by
  rw [abs_mul, abs_of_nonneg hk.1]
  exact (mul_le_of_le_one_left (abs_nonneg x) hk.2).trans hx

/-- Data small on the range give a small shear. -/
theorem isSmallShear_of_bounds {ι : Type*} [Fintype ι] {r l ε e μ M : ℝ} {a : ι → ℝ}
    {Y X ρ : ι → ℝ → ℝ} (hr : 0 < r) (hε : 0 < ε) (hεl : ε < l) (hM : 1 ≤ M)
    (hεM : M * (2 * ε) < μ / 4)
    (hb : ∀ t, |t| ≤ l → ∀ p, |Y p t - a p| < μ / 4 ∧ (M + 1) * |X p t| < μ / 4 ∧ |ρ p t| ≤ M)
    (hμs : Fintype.card ι * (44 / r) * μ * (1 + Fintype.card ι * M) < 1) :
    IsSmallShear r (fun p t => smoothStep (-l) 0 t * ordinateShift e (a p) (Y p) (X p) (ρ p) t)
      (fun p t => smoothStep (-l) 0 t * ρ p t) (fun p t => smoothStep (-l) 0 t * X p t)
      ε (2 * ε) μ M := by
  have hμ : 0 < μ := by nlinarith
  have hl0 : -l < 0 := by linarith
  refine ⟨hr, fun p t ht _ => ?_, hμs⟩
  rcases le_or_gt t (-l) with htl | htl
  · simp [smoothStep_of_le hl0 htl, hμ.le, zero_le_one.trans hM]
  have htl' : |t| ≤ l := abs_le.2 ⟨htl.le, ht.trans hεl.le⟩
  obtain ⟨hY, hX, hρ⟩ := hb t htl' p
  have hc : smoothStep (-l) 0 t ∈ Icc (0 : ℝ) 1 :=
    ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
  have hX' : |X p t| < μ / 4 :=
    (le_mul_of_one_le_left (abs_nonneg _) (by linarith)).trans_lt hX
  refine ⟨?_, (abs_mul_le_of_mem hc le_rfl).trans (by linarith), abs_mul_le_of_mem hc hρ⟩
  have h1 : |ρ p t * (hold e t * X p t)| ≤ μ / 4 := by
    rw [abs_mul]
    calc |ρ p t| * |hold e t * X p t| ≤ M * |X p t| :=
          mul_le_mul hρ (abs_mul_le_of_mem (hold_mem e t) le_rfl) (abs_nonneg _) (by linarith)
      _ ≤ μ / 4 := by nlinarith [abs_nonneg (X p t)]
  have h2 : |smoothStep (-l) 0 t * ordinateShift e (a p) (Y p) (X p) (ρ p) t| ≤ μ / 2 :=
    abs_mul_le_of_mem hc ((abs_sub _ _).trans (by linarith))
  have h3 : |smoothStep (-l) 0 t * ρ p t| * (2 * ε) ≤ μ / 4 :=
    (mul_le_mul_of_nonneg_right (abs_mul_le_of_mem hc hρ) (by linarith)).trans hεM.le
  linarith

/-- A small shear takes the column of a straightening near the square. -/
theorem Straightening.inPrism_mem_box {Γ : RibbonGraphB} {c : Fin Γ.coupons}
    (a : Place Γ c → ℝ) (σ Y X ρ H : Place Γ c → ℝ → ℝ) (w : Place Γ c → ℝ)
    {r ε e l η₁ μ M τ : ℝ} {g gi : ℝ → ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hετ : ε < τ / 2)
    (hμτ : Fintype.card (Place Γ c) * μ < τ / 2) (hgm : StrictMono g)
    (hgbot : g (-1) = -(ε / 2)) (hgtop : g 2 = 1 + ε / 2)
    (hsmall : IsSmallShear r
      (fun p t => smoothStep (-l) 0 t * ordinateShift e (a p) (Y p) (X p) (ρ p) t)
      (fun p t => smoothStep (-l) 0 t * ρ p t) (fun p t => smoothStep (-l) 0 t * X p t)
      ε (2 * ε) μ M) {x : ℝ × ℝ × ℝ} (hx : x ∈ column) :
    let y := (Straightening.mk a σ Y X ρ H w r ε e l g gi η₁).inPrism x
    y.1 ∈ Icc (-τ) (1 + τ) ∧ y.2.1 ∈ Icc (-τ) (1 + τ) ∧ |y.2.2| ≤ τ := by
  revert hx
  rintro ⟨⟨⟨x0, x1⟩, y0, y1⟩, z0, z1⟩
  simp only at x0 x1 y0 y1
  have hbox : squeezeMap g ε x ∈ shearBox (fun p : Place Γ c => p.1) ε (2 * ε) := by
    refine ⟨abs_le.2 ⟨?_, ?_⟩, fun p => ?_⟩
    · show -(2 * ε) ≤ ε * (2 * x.1 - 1)
      nlinarith
    · show ε * (2 * x.1 - 1) ≤ 2 * ε
      nlinarith
    · have := hgm.monotone z0
      have := hgm.monotone z1
      cases hp : p.1 <;> simp [hp, squeezeMap, toEnd, level, outward] <;> constructor <;> linarith
  have hsum : ∀ F : Place Γ c → ℝ, (∀ p, |F p| ≤ μ) →
      |∑ p, shearWeight e r (fun p : Place Γ c => p.1) a p (squeezeMap g ε x) * F p| ≤
        (Fintype.card (Place Γ c) : ℝ) * μ := fun F hF =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun p _ =>
      abs_mul_le_of_mem ⟨mul_nonneg (gate_mem _ _).1 (plateau_mem _ _ _).1,
        mul_le_one₀ (gate_mem _ _).2 (plateau_mem _ _ _).1 (plateau_mem _ _ _).2⟩
        (hF p)).trans_eq (nsmul_eq_mul _ _))
  have h1 := abs_le.1 (hsum (fun p => smoothStep (-l) 0 (toEnd p.1 (g x.2.2)) *
      ordinateShift e (a p) (Y p) (X p) (ρ p) (toEnd p.1 (g x.2.2)) +
      smoothStep (-l) 0 (toEnd p.1 (g x.2.2)) * ρ p (toEnd p.1 (g x.2.2)) *
        (ε * (2 * x.1 - 1))) fun p => by
    refine (abs_add_le _ _).trans (le_trans ?_ (hsmall.bound p _ (hbox.2 p).1 (hbox.2 p).2).1)
    rw [abs_mul (smoothStep _ _ _ * ρ p _)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hbox.1 (abs_nonneg _)))
  have h3 := abs_le.1 (hsum (fun p => smoothStep (-l) 0 (toEnd p.1 (g x.2.2)) *
    X p (toEnd p.1 (g x.2.2))) fun p => (hsmall.bound p _ (hbox.2 p).1 (hbox.2 p).2).2.1)
  have q0 : g (-1) ≤ g x.2.1 := hgm.monotone (by linarith)
  have q1 : g x.2.1 ≤ g 2 := hgm.monotone (by linarith)
  have r0 := hgm.monotone z0
  have r1 := hgm.monotone z1
  have u0 : -ε ≤ ε * (2 * x.1 - 1) := by nlinarith
  have u1 : ε * (2 * x.1 - 1) ≤ ε := by nlinarith
  simp only [squeezeMap] at h1 h3
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;>
    simp only [Straightening.inPrism, Straightening.shearMap, Function.comp_apply, shear,
      squeezeMap] <;> linarith

/-- Sizes exist with which the functions of the legs fit into a straightening, as short as
wanted. -/
theorem IsPrismChart.exists_isGood (hT : IsPrismChart D c T O) {a m η₀ lw : Place D.graph c → ℝ}
    {σ Y X ρ H : Place D.graph c → ℝ → ℝ}
    (hleg : ∀ p, IsLegData T (fun u => D.strand (legAt p).1 (before (legAt p).2 u))
      (fun u => D.framing (legAt p).1 (before (legAt p).2 u)) p.1 (a p) (m p) (η₀ p) (σ p) (Y p)
      (X p) (ρ p))
    (hH : ∀ p, ContDiff ℝ ∞ (H p) ∧ H p 0 = a p) (haI : ∀ p, a p ∈ Ioo (0 : ℝ) 1)
    (hmono : ∀ top (j j' : Fin (D.graph.legs c top).length), j < j' → a ⟨top, j⟩ < a ⟨top, j'⟩)
    (hlw : ∀ p, 0 < lw p) {η₁ : ℝ} (hη₁ : 0 < η₁) (hη₁half : η₁ < 1 / 2)
    (hη₁p : ∀ p, η₁ ≤ η₀ p)
    (hη₁O : ∀ p, ∀ u ∈ Icc 0 η₁, (Y p (σ p u), fromEnd p.1 (σ p u), X p (σ p u)) ∈ O)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ s : Straightening D.graph c, s.IsGood T O ∧ (s.foot = a ∧ s.dist = σ ∧ s.ordinate = Y ∧
      s.height = X ∧ s.slope = ρ ∧ s.target = H ∧ s.reach = η₁) ∧
      ∀ p, ∀ u ∈ Icc 0 (s.window p),
        σ p u ∈ Icc 0 (lw p) ∧ |ρ p (σ p u) - ρ p 0| < ε₀ := by
  have hlegp : ∀ p, ∀ u ∈ Icc 0 η₁, u ∈ Icc 0 (η₀ p) := fun p u hu =>
    ⟨hu.1, hu.2.trans (hη₁p p)⟩
  have hσpos : ∀ p, 0 < σ p η₁ := fun p => (hleg p).dist_zero ▸
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hleg p).contDiff_dist.continuous.continuousOn
      (fun u hu => (hleg p).deriv_dist_pos u (hlegp p u (interior_subset hu)))
      (left_mem_Icc.2 hη₁.le) (right_mem_Icc.2 hη₁.le) hη₁
  obtain ⟨τ, hτ, hclean⟩ := hT.exists_clean hη₁
  obtain ⟨r, hr, hra, hgap⟩ := exists_pos_of_eventually (p := fun r =>
      (∀ p, r < a p ∧ r < 1 - a p) ∧
        ∀ top (j j' : Fin (D.graph.legs c top).length), j < j' →
          3 * r < a ⟨top, j'⟩ - a ⟨top, j⟩) <| by
    refine (eventually_all.2 fun p => (eventually_lt_nhds (haI p).1).and
      (eventually_lt_nhds (by linarith [(haI p).2]))).and (eventually_all.2 fun top =>
      eventually_all.2 fun j => eventually_all.2 fun j' => ?_)
    by_cases hj : j < j'
    · have h0 : (3 : ℝ) * 0 < a ⟨top, j'⟩ - a ⟨top, j⟩ := by
        linarith [hmono top j j' hj]
      filter_upwards [(continuous_const.mul continuous_id).continuousAt.eventually_lt_const h0]
        with r hr _
      exact hr
    · exact Eventually.of_forall fun r h => absurd h hj
  set nP : ℝ := (Fintype.card (Place D.graph c) : ℝ)
  have hnP : 0 ≤ nP := Nat.cast_nonneg _
  set M : ℝ := 1 + ∑ p, |ρ p 0|
  have hM : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => abs_nonneg _)
  obtain ⟨μ, hμ, hμr, hμτ, hμs⟩ := exists_pos_of_eventually (p := fun μ =>
      μ < r / 2 ∧ nP * μ < τ / 2 ∧ nP * (44 / r) * μ * (1 + nP * M) < 1) <|
    (eventually_lt_nhds (by positivity)).and
      (((continuous_const.mul continuous_id).continuousAt.eventually_lt_const
          (by simpa using half_pos hτ)).and
        (((continuous_const.mul continuous_id).mul continuous_const).continuousAt
          |>.eventually_lt_const (by simp)))
  obtain ⟨l, hl, hlb⟩ := exists_forall_abs_le (p := fun s => ∀ p, |Y p s - a p| < μ / 4 ∧
      (M + 1) * |X p s| < μ / 4 ∧ |H p s - a p| < μ / 4 ∧ |ρ p s - ρ p 0| < min 1 ε₀ ∧
        s < lw p) <| eventually_all.2 fun p => by
    refine (((hleg p).contDiff_ordinate.continuous.sub
      continuous_const).abs.continuousAt.eventually_lt_const ?_).and
      (((continuous_const.mul
        (hleg p).contDiff_height.continuous.abs).continuousAt.eventually_lt_const ?_).and
      ((((hH p).1.continuous.sub continuous_const).abs.continuousAt.eventually_lt_const ?_).and
      ((((hleg p).contDiff_slope.continuous.sub
        continuous_const).abs.continuousAt.eventually_lt_const ?_).and
      (eventually_lt_nhds (hlw p)))))
    · simp [(hleg p).ordinate_zero.1, hμ]
    · simp [(hleg p).height_zero.1, hμ]
    · simp [(hH p).2, hμ]
    · simp [hε₀]
  obtain ⟨ε, hε, hε1, hεl, hετ, hεM, hεσ⟩ := exists_pos_of_eventually (p := fun ε =>
      ε < 1 ∧ ε < l ∧ ε < τ / 2 ∧ M * (2 * ε) < μ / 4 ∧ ∀ p, ε / 2 < σ p η₁) <|
    (eventually_lt_nhds one_pos).and ((eventually_lt_nhds hl).and
      ((eventually_lt_nhds (half_pos hτ)).and
      (((continuous_const.mul (continuous_const.mul continuous_id)).continuousAt.eventually_lt_const
          (by simpa using show (0 : ℝ) < μ / 4 by positivity)).and
      (eventually_all.2 fun p => (continuous_id.div_const 2).continuousAt.eventually_lt_const
        (by simpa using hσpos p)))))
  have hw : ∀ p, ∃ w ∈ Icc 0 η₁, σ p w = ε / 2 := fun p => intermediate_value_Icc hη₁.le
    (hleg p).contDiff_dist.continuous.continuousOn
    ⟨by rw [(hleg p).dist_zero]; linarith, (hεσ p).le⟩
  choose w hwI hwσ using hw
  have hw0 : ∀ p, 0 < w p := fun p => (hwI p).1.lt_of_ne fun h => by
    have := hwσ p
    rw [← h, (hleg p).dist_zero] at this
    linarith
  obtain ⟨g, hg, hg', hga, hgbot, hgtop⟩ := exists_squeeze hε hε1
  have hgm : StrictMono g := strictMono_of_deriv_pos hg'
  have hghi : 1 < g (9 / 10) := by
    have := hgm (show (3 / 4 : ℝ) < 9 / 10 by norm_num)
    rw [hga _ ⟨by norm_num, le_rfl⟩] at this
    linarith
  have hglo : g (1 / 10) < 0 := by
    have := hgm (show (1 / 10 : ℝ) < 1 / 4 by norm_num)
    rw [hga _ ⟨le_rfl, by norm_num⟩] at this
    linarith
  obtain ⟨e, he, he1, he2, hel, heX⟩ := exists_pos_of_eventually (p := fun e =>
      2 * e < g (9 / 10) - 1 ∧ 2 * e < -g (1 / 10) ∧ 2 * e < l ∧
        ∀ s : ℝ, |s| ≤ 2 * e → ∀ p, |X p s| < ε) <| by
    obtain ⟨l', hl', hl'b⟩ := exists_forall_abs_le (p := fun s => ∀ p, |X p s| < ε) <|
      eventually_all.2 fun p => (hleg p).contDiff_height.continuous.abs.continuousAt
        |>.eventually_lt_const (by simp [(hleg p).height_zero.1, hε])
    have h2 : ∀ {x : ℝ}, 0 < x → ∀ᶠ e in 𝓝 (0 : ℝ), 2 * e < x := fun {x} hx =>
      (continuous_const.mul continuous_id).continuousAt.eventually_lt_const (by simpa using hx)
    filter_upwards [h2 (show 0 < g (9 / 10) - 1 by linarith),
      h2 (show 0 < -g (1 / 10) by linarith), h2 hl, h2 hl'] with e e1 e2 e3 e4
    exact ⟨e1, e2, e3, fun s hs => hl'b s (hs.trans e4.le)⟩
  obtain ⟨gi, hgi, hgi', hgig⟩ := exists_inverse_on hg (by norm_num : (-1 : ℝ) ≤ 2)
    fun x _ => hg' x
  have hl0 : -l < 0 := by linarith
  have hρM : ∀ p s, |s| ≤ l → |ρ p s| ≤ M := fun p s hs => by
    have h1 : |ρ p 0| ≤ ∑ p, |ρ p 0| := Finset.single_le_sum
      (f := fun p => |ρ p 0|) (fun _ _ => abs_nonneg _) (Finset.mem_univ p)
    linarith [abs_sub_abs_le_abs_sub (ρ p s) (ρ p 0), (hlb s hs p).2.2.2.1, min_le_left 1 ε₀]
  let s : Straightening D.graph c :=
    { foot := a, dist := σ, ordinate := Y, height := X, slope := ρ, target := H, window := w
      radius := r, width := ε, near := e, range := l, squeeze := g, unsqueeze := gi
      reach := η₁ }
  have hsmall := isSmallShear_of_bounds (e := e) (a := a) (Y := Y) (X := X) (ρ := ρ) hr hε hεl hM
    hεM
    (fun t ht p => ⟨(hlb t ht p).1, (hlb t ht p).2.1, hρM p t ht⟩) hμs
  have hprism := fun x (hx : x ∈ column) => Straightening.inPrism_mem_box a σ Y X ρ H w
    (η₁ := η₁) (gi := gi) hε hε1 hετ hμτ hgm hgbot hgtop hsmall hx
  have hs : s.IsGood T O := by
    refine ⟨hT, fun p => ⟨(hleg p).contDiff_dist, (hleg p).contDiff_ordinate,
      (hleg p).contDiff_height, (hleg p).contDiff_slope, (hH p).1⟩, fun p => ⟨(hleg p).dist_zero,
      (hleg p).ordinate_zero.1, (hH p).2, (hleg p).height_zero.1, (hleg p).height_zero.2⟩, hr,
      fun p => ⟨(hra p).1.le, (hra p).2.le⟩, fun top j j' h => ?_, ⟨hε, hε1⟩, hl, hg, hg', hga,
      ⟨hgbot, hgtop⟩, hgi, hgi', hgig, he, ⟨he1.le, he2.le⟩,
      fun p t ht => ⟨heX t ht p, ?_, ?_⟩, ⟨hη₁, hη₁half⟩, fun p => ⟨hw0 p, (hwI p).2⟩, hwσ,
      fun p u hu => (hleg p).deriv_dist_pos u (hlegp p u hu),
      hη₁O,
      fun p u hu => (hleg p).curve_eq u (hlegp p u hu), fun p u hu => ?_,
      fun x hx => hclean _ (hprism x hx).1 (hprism x hx).2.1 (hprism x hx).2.2, ⟨μ, M, hsmall⟩⟩
    · show a ⟨top, j⟩ + 3 * r ≤ a ⟨top, j'⟩
      linarith [hgap top j j' h]
    · show |Y p t - a p| < r / 2
      linarith [(hlb t (ht.trans hel.le) p).1]
    · show |H p t - a p| < r / 2
      linarith [(hlb t (ht.trans hel.le) p).2.2.1]
    · obtain ⟨β, hβ, κ, h⟩ := (hleg p).framing_eq u (hlegp p u hu)
      refine ⟨β, hβ, κ * -outward (legAt p).2, ?_⟩
      refine h.trans ?_
      rw [show deriv (fun u => D.strand (legAt p).1 (before (legAt p).2 u)) u = _ from
        (((D.strand_contDiff _).differentiable (by simp) _).hasDerivAt.scomp u
          (hasDerivAt_before _ u)).deriv, smul_smul]
      rfl
  refine ⟨s, hs, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun p u hu => ?_⟩
  obtain ⟨-, s0, s1⟩ := hs.dist_mem hu
  change σ p u ≤ ε / 2 at s1
  change 0 ≤ σ p u at s0
  have hsl : |σ p u| ≤ l := by rw [abs_of_nonneg s0]; linarith
  exact ⟨⟨s0, (hlb _ hsl p).2.2.2.2.le⟩, (hlb _ hsl p).2.2.2.1.trans_le (min_le_right _ _)⟩

/-- In a straightening with short windows every leg is straightened. -/
theorem Straightening.IsGood.isStraightened {s : Straightening D.graph c} (hs : s.IsGood T O)
    (p : Place D.graph c) {η : ℝ → ℝ} {b ε₀ η' : ℝ} (hε₀ : 0 < ε₀) (hb : 0 < b)
    (htarget : ∀ t, s.target p t = η (fromEnd p.1 t))
    (hη' : η' < ε₀ ∧ (b + 1) * η' ≤ ε₀ / 4)
    (hσ : ∀ u ∈ Icc 0 (s.window p), |deriv (s.dist p) u - b| *
      (‖(outward p.1 * deriv η (level p.1), outward p.1, (0 : ℝ))‖ + 1) < ε₀ / 4 ∧
        |deriv (s.dist p) u - b| < 1)
    (hρ : ∀ u ∈ Icc 0 (s.window p), |s.slope p (s.dist p u) - s.slope p 0| < ε₀)
    (hnear : ∀ u ∈ Icc 0 (s.window p),
      ‖s.newPoint p u - (η (level p.1), level p.1, 0)‖ ≤ η' ∧
      ‖deriv (straightLeg s.near p.1 (s.foot p) (s.target p) (s.ordinate p) (s.height p)
          (s.slope p)) (s.dist p u) - (outward p.1 * deriv η (level p.1), outward p.1, 0)‖ ≤ η') :
    IsStraightened T O p.1 η b (s.slope p 0) ε₀ (s.window p)
      (fun u => newStrand D (T ∘ s.inPrism) s.place s.newProfile s.param s.window (legAt p).1
        (before (legAt p).2 u))
      (fun u => newFraming D (T ∘ s.inPrism) s.place s.newProfile s.param s.window (legAt p).1
        (before (legAt p).2 u)) := by
  refine ⟨s.newPoint p, hs.contDiff_newPoint p, fun u hu => ?_, ?_⟩
  · obtain ⟨hu1, s0, s1⟩ := hs.dist_mem hu
    refine ⟨hs.newPoint_mem hu, hs.newStrand_eq hu, fun hu0 => ?_, ?_, ?_,
      gate s.near (s.dist p u), gate_mem _ _, gate s.near (s.dist p u) * s.slope p (s.dist p u), ?_,
      hs.newFraming_eq hu⟩
    · show 0 < toEnd p.1 (fromEnd p.1 (s.dist p u))
      rw [toEnd_fromEnd, ← (hs.start p).1]
      exact hs.strictMonoOn_dist p (left_mem_Icc.2 hs.reach_mem.1.le) hu1 hu0
    · exact (hnear u hu).1.trans_lt hη'.1
    · have hd := (hs.smooth p).1.differentiable (by simp) u
      rw [show deriv (s.newPoint p) u = deriv (s.dist p) u • deriv (straightLeg s.near p.1
          (s.foot p) (s.target p) (s.ordinate p) (s.height p) (s.slope p)) (s.dist p u) from
        (((contDiff_straightLeg (hs.smooth p).2.2.2.2 (hs.smooth p).2.1 (hs.smooth p).2.2.1
          (hs.smooth p).2.2.2.1).differentiable (by simp) _).hasDerivAt.scomp u
          hd.hasDerivAt).deriv]
      obtain ⟨hd2, hd1⟩ := hσ u hu
      have hn2 := (hnear u hu).2
      generalize deriv (straightLeg s.near p.1 (s.foot p) (s.target p) (s.ordinate p) (s.height p)
        (s.slope p)) (s.dist p u) = V at hn2 ⊢
      generalize (outward p.1 * deriv η (level p.1), outward p.1, (0 : ℝ)) = v at hn2 hd2 ⊢
      generalize deriv (s.dist p) u = k at hd1 hd2 ⊢
      rw [show k • V - b • v = k • (V - v) + (k - b) • v by module]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hk : |k| ≤ b + 1 := by
        have := abs_sub_abs_le_abs_sub k b
        rw [abs_of_pos hb] at this
        linarith
      have h1 : |k| * ‖V - v‖ ≤ ε₀ / 4 :=
        (mul_le_mul hk hn2 (norm_nonneg _) (by linarith)).trans hη'.2
      nlinarith [abs_nonneg (k - b)]
    · rw [← mul_sub, abs_mul, abs_of_nonneg (gate_mem _ _).1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (gate_mem _ _).2) (hρ u hu)
  · obtain ⟨d, hd, hdw, hfr⟩ := hs.exists_front p
    refine ⟨d, hd, 2 * s.width, mul_pos two_pos hs.width_mem.1, fun u hu => ?_⟩
    obtain ⟨⟨s0, s1⟩, hν⟩ := hfr u hu
    have hN : s.newPoint p u = (s.target p (s.dist p u), fromEnd p.1 (s.dist p u), 0) :=
      straightLeg_of_le hs.near_pos s0 s1
    exact ⟨by rw [hN]; exact htarget _, by rw [hN], hν⟩

/-- **The column that straightens the legs.** -/
theorem exists_straight_column (hT : IsPrismChart D c T O) {η : Place D.graph c → ℝ → ℝ}
    (hη : ∀ p, ContDiff ℝ ∞ (η p)) {b : Place D.graph c → ℝ} (hb : ∀ p, 0 < b p)
    (hport : ∀ p, η p (level p.1) ∈ Icc (0 : ℝ) 1 ∧
      D.strand (legAt p).1 (level (legAt p).2) = T (η p (level p.1), level p.1, 0))
    (htan : ∀ p, deriv (fun u => D.strand (legAt p).1 (before (legAt p).2 u)) 0 =
      b p • fderiv ℝ T (η p (level p.1), level p.1, 0)
        (outward p.1 * deriv (η p) (level p.1), outward p.1, 0)) :
    ∃ ρ₀ : Place D.graph c → ℝ,
      (∀ p, ∃ β > (0 : ℝ), ∃ κ : ℝ, D.framing (legAt p).1 (level (legAt p).2) =
        β • fderiv ℝ T (η p (level p.1), level p.1, 0) (ρ₀ p, 0, 1) +
          κ • deriv (fun u => D.strand (legAt p).1 (before (legAt p).2 u)) 0) ∧
      ∀ ε₀ > (0 : ℝ), ∃ (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (U : Set (ℝ × ℝ × ℝ))
        (y : Place D.graph c → ℝ) (δ : ℝ) (P Q : Place D.graph c → ℝ → ℝ × ℝ × ℝ)
        (ψ : Place D.graph c → ℝ → ℝ) (w : Place D.graph c → ℝ),
        IsShown D c Φ y P ψ w ∧ IsColumnMap Φ U ∧ IsSpread y δ ∧ IsProfile δ P ∧
          IsProfile δ Q ∧ Φ '' column ⊆ T '' O ∧ ∀ p, w p < ε₀ ∧
            IsStraightened T O p.1 (η p) (b p) (ρ₀ p) ε₀ (w p)
              (fun u => newStrand D Φ y Q ψ w (legAt p).1 (before (legAt p).2 u))
              (fun u => newFraming D Φ y Q ψ w (legAt p).1 (before (legAt p).2 u)) := by
  classical
  obtain ⟨haI, hmono, η₀, σ, Y, X, ρ, hall⟩ := hT.exists_legs hb hport htan
  set a : Place D.graph c → ℝ := fun p => η p (level p.1)
  have hleg := fun p => (hall p).1
  have hσb := fun p => (hall p).2
  refine ⟨fun p => ρ p 0, fun p => ?_, fun ε₀ hε₀ => ?_⟩
  · obtain ⟨β, hβ, κ, h⟩ := (hleg p).framing_eq 0 (left_mem_Icc.2 (hleg p).pos.le)
    refine ⟨β, hβ, κ, ?_⟩
    simpa [before_zero, (hleg p).dist_zero, (hleg p).ordinate_zero.1, (hleg p).height_zero.1,
      fromEnd] using h
  set v₀ : Place D.graph c → ℝ × ℝ × ℝ := fun p =>
    (outward p.1 * deriv (η p) (level p.1), outward p.1, 0)
  set H : Place D.graph c → ℝ → ℝ := fun p s => η p (fromEnd p.1 s)
  have hHs : ∀ p, ContDiff ℝ ∞ (H p) := fun p => (hη p).comp (contDiff_fromEnd _)
  have hH0 : ∀ p, H p 0 = a p ∧ deriv (H p) 0 = (v₀ p).1 := fun p => by
    refine ⟨by simp [H, a, fromEnd], ?_⟩
    have h := ((hη p).differentiable (by simp) (fromEnd p.1 0)).hasDerivAt.comp (0 : ℝ)
      (hasDerivAt_fromEnd p.1 0)
    rw [show deriv (H p) 0 = _ from h.deriv]
    simp [v₀, fromEnd, mul_comm]
  obtain ⟨η₁, hη₁, hη₁'⟩ := exists_forall_abs_le (p := fun u => u < ε₀ ∧ u < 1 / 2 ∧
      ∀ p, u < η₀ p ∧ (Y p (σ p u), fromEnd p.1 (σ p u), X p (σ p u)) ∈ O ∧
        |deriv (σ p) u - b p| * (‖v₀ p‖ + 1) < ε₀ / 4 ∧ |deriv (σ p) u - b p| < 1) <| by
    refine (eventually_lt_nhds hε₀).and ((eventually_lt_nhds (by norm_num)).and
      (eventually_all.2 fun p => (eventually_lt_nhds (hleg p).pos).and (.and ?_ (.and ?_ ?_))))
    · have hc : Continuous fun u => (Y p (σ p u), fromEnd p.1 (σ p u), X p (σ p u)) :=
        ((hleg p).contDiff_ordinate.continuous.comp (hleg p).contDiff_dist.continuous).prodMk
          (((contDiff_fromEnd _).continuous.comp (hleg p).contDiff_dist.continuous).prodMk
            ((hleg p).contDiff_height.continuous.comp (hleg p).contDiff_dist.continuous))
      refine hc.continuousAt.eventually_mem (hT.isOpen.mem_nhds ?_)
      simpa [(hleg p).dist_zero, (hleg p).ordinate_zero.1, (hleg p).height_zero.1, fromEnd]
        using hT.square_mem (η p (level p.1), level p.1)
          ⟨(hport p).1, by cases p.1 <;> simp [level]⟩
    · refine ((((hleg p).contDiff_dist.continuous_deriv (by simp)).sub
        continuous_const).abs.mul continuous_const).continuousAt.eventually_lt_const ?_
      simp [hσb, hε₀]
    · refine (((hleg p).contDiff_dist.continuous_deriv (by simp)).sub
        continuous_const).abs.continuousAt.eventually_lt_const ?_
      simp [hσb]
  obtain ⟨hη₁ε, hη₁half, hη₁p⟩ := hη₁' η₁ (abs_of_pos hη₁).le
  obtain ⟨hη₁ε, hη₁half, hη₁p⟩ := hη₁' η₁ (abs_of_pos hη₁).le
  set η' : Place D.graph c → ℝ := fun p => min (ε₀ / (4 * (b p + 1))) (ε₀ / 2)
  have hη'0 : ∀ p, 0 < η' p := fun p => by
    have := hb p
    exact lt_min (by positivity) (half_pos hε₀)
  choose lw hlw hnear using fun p => exists_straightLeg_near p.1 (hHs p)
    (hleg p).contDiff_ordinate (hleg p).contDiff_height (hleg p).contDiff_slope (hH0 p)
    (hleg p).ordinate_zero (hleg p).height_zero (hη'0 p)
  have hu' : ∀ u ∈ Icc 0 η₁, |u| ≤ η₁ := fun u hu => by rw [abs_of_nonneg hu.1]; exact hu.2
  obtain ⟨s, hs, ⟨hfoot, hdist, hord, hhei, hslo, htgt, hreach⟩, hwin⟩ :=
    hT.exists_isGood hleg (fun p => ⟨hHs p, (hH0 p).1⟩) haI hmono hlw hη₁ hη₁half
      (fun p => (hη₁p p).1.le) (fun p u hu => ((hη₁' u (hu' u hu)).2.2 p).2.1) hε₀
  have hwr : ∀ p, s.window p ≤ η₁ := fun p => hreach ▸ (hs.window_mem p).2
  refine ⟨T ∘ s.inPrism, hs.domain, s.place, s.radius / 4, s.oldProfile, s.newProfile, s.param,
    s.window, hs.isShown, hs.isColumnMap, hs.isSpread, hs.isProfile_old, hs.isProfile_new, ?_,
    fun p => ⟨(hwr p).trans_lt hη₁ε, ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_image_of_mem T (hs.clean x hx).1
  have hbp := hb p
  have h := hs.isStraightened p (η := η p) (b := b p) (ε₀ := ε₀) (η' := η' p) hε₀ hbp
    (fun t => by rw [htgt])
    ⟨(min_le_right _ _).trans_lt (by linarith),
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)).trans_eq (by field_simp)⟩
    (fun u hu => by
      rw [hdist]
      exact ((hη₁' u (hu' u ⟨hu.1, hu.2.trans (hwr p)⟩)).2.2 p).2.2)
    (fun u hu => by rw [hslo, hdist]; exact (hwin p u hu).2)
    (fun u hu => by
      have := hnear p s.near hs.near_pos _ (hwin p u hu).1
      simp only [Straightening.newPoint, hfoot, hdist, hord, hhei, hslo, htgt]
      exact this)
  rwa [hslo] at h

end FieldTheoryResults.Orbifold.Germs

end
