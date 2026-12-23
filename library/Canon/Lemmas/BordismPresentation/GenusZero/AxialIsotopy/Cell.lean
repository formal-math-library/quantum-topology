/-
An isotopy in the lower cell of a disc with holes on its axis.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.LayerMap
import Canon.Lemmas.Jordan.Arc
import Canon.Lemmas.Jordan.Straighten

/-!
# Isotopies of the lower cell

The part of a round disc below a graph `-u` over its diameter is a cell.  A self-homeomorphism of
the cell which fixes the arc of the circle and the graph where `u` is positive is joined to the
identity by a family of such homeomorphisms: first the motion along the diameter is undone by a
linear interpolation, then the Alexander trick is used in the half disc.

## Main results

* `BordismPresentation.GenusZero.exists_cellFamily`.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace BordismPresentation.GenusZero

/-- The height of the circle about `a` of radius `R`. -/
def discArc (a R x : ℝ) : ℝ :=
  √(R ^ 2 - (x - a) ^ 2)

/-- The lower half of a disc about a point of the axis. -/
def halfDisc (a R : ℝ) : Set ℂ :=
  band (a - R) (a + R) (fun x => -discArc a R x) (fun _ => 0)

theorem continuous_discArc (a R : ℝ) : Continuous (discArc a R) := by
  unfold discArc; fun_prop

theorem norm_sub_ofReal_sq (z : ℂ) (a : ℝ) :
    ‖z - (a : ℂ)‖ ^ 2 = (z.re - a) ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  ring

theorem mem_halfDisc {a R : ℝ} (hR : 0 ≤ R) {z : ℂ} :
    z ∈ halfDisc a R ↔ ‖z - (a : ℂ)‖ ≤ R ∧ z.im ≤ 0 := by
  have h := norm_sub_ofReal_sq z a
  constructor
  · rintro ⟨hx, h1, h2⟩
    refine ⟨?_, h2⟩
    have h3 : -z.im ≤ √(R ^ 2 - (z.re - a) ^ 2) := by
      have : -discArc a R z.re ≤ z.im := h1
      unfold discArc at this
      linarith
    rw [Real.le_sqrt (by linarith) (by nlinarith [hx.1, hx.2])] at h3
    nlinarith [norm_nonneg (z - (a : ℂ))]
  · rintro ⟨hn, him⟩
    have hsq : (z.re - a) ^ 2 + z.im ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (z - (a : ℂ))]
    have hx : |z.re - a| ≤ R := abs_le_of_sq_le_sq (by nlinarith) hR
    refine ⟨⟨by linarith [(abs_le.1 hx).1], by linarith [(abs_le.1 hx).2]⟩, ?_, him⟩
    have : -z.im ≤ √(R ^ 2 - (z.re - a) ^ 2) := by
      rw [Real.le_sqrt (by linarith) (by nlinarith)]
      nlinarith
    show -discArc a R z.re ≤ z.im
    unfold discArc
    linarith

theorem convex_halfDisc {a R : ℝ} (hR : 0 ≤ R) : Convex ℝ (halfDisc a R) := by
  have : halfDisc a R = closedBall (a : ℂ) R ∩ {z : ℂ | z.im ≤ 0} := by
    ext z
    simp [mem_halfDisc hR, dist_eq_norm]
  rw [this]
  exact (convex_closedBall _ _).inter (convex_halfSpace_im_le 0)

theorem isCompact_halfDisc {a R : ℝ} (hR : 0 ≤ R) : IsCompact (halfDisc a R) := by
  have : halfDisc a R = closedBall (a : ℂ) R ∩ {z : ℂ | z.im ≤ 0} := by
    ext z
    simp [mem_halfDisc hR, dist_eq_norm]
  rw [this]
  exact (isCompact_closedBall _ _).inter_right
    (isClosed_le Complex.continuous_im continuous_const)

theorem discArc_ends (a R : ℝ) :
    discArc a R (a - R) = 0 ∧ discArc a R (a + R) = 0 := by
  unfold discArc
  constructor <;> norm_num

theorem discArc_pos {a R x : ℝ} (hx : |x - a| < R) : 0 < discArc a R x :=
  Real.sqrt_pos.2 (by nlinarith [abs_lt.1 hx])

/-- **The family of shears.**  An increasing map of the diameter fixing its ends is joined to the
identity by a family of homeomorphisms of the half disc which fix the arc. -/
theorem exists_shearFamily {a R : ℝ} (hR : 0 < R) {b : ℝ → ℝ} (hb : Continuous b)
    (hmono : StrictMonoOn b (Icc (a - R) (a + R))) (hl : b (a - R) = a - R)
    (hr : b (a + R) = a + R) :
    ∃ E : ℝ → ℂ → ℂ,
      ContinuousOn (fun q : ℝ × ℂ => E q.1 q.2) (Icc 0 1 ×ˢ halfDisc a R) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, BijOn (E s) (halfDisc a R) (halfDisc a R) ∧
        (∀ x ∈ Icc (a - R) (a + R), E s ⟨x, -discArc a R x⟩ = ⟨x, -discArc a R x⟩) ∧
        ∀ x ∈ Icc (a - R) (a + R), E s ⟨x, 0⟩ = ⟨(1 - s) * x + s * b x, 0⟩) ∧
      ∀ z ∈ halfDisc a R, E 0 z = z := by
  classical
  have hlr : a - R ≤ a + R := by linarith
  set lo : ℝ → ℝ := fun x => -discArc a R x with hlo
  have hloc : Continuous lo := (continuous_discArc a R).neg
  set V : ℝ → ℝ × ℝ → ℝ := fun s p => (1 - p.2) * p.1 + p.2 * ((1 - s) * p.1 + s * b p.1) with hV
  have hlayer : ∀ s ∈ Icc (0 : ℝ) 1, ∃ F : ℂ → ℂ, BijOn F (halfDisc a R) (halfDisc a R) ∧
      ∀ p ∈ Icc (a - R) (a + R) ×ˢ Icc (0 : ℝ) 1,
        F (bandPoint lo (fun _ => 0) p) = bandPoint lo (fun _ => 0) (V s p, p.2) := by
    intro s hs
    have hv : Continuous (fun x => (1 - s) * x + s * b x) ∧
        StrictMonoOn (fun x => (1 - s) * x + s * b x) (Icc (a - R) (a + R)) ∧
        (1 - s) * (a - R) + s * b (a - R) = a - R ∧ (1 - s) * (a + R) + s * b (a + R) = a + R := by
      refine ⟨by fun_prop, fun x hx y hy h => ?_, by rw [hl]; ring, by rw [hr]; ring⟩
      have := hmono hx hy h
      rcases eq_or_lt_of_le hs.1 with e | e
      · subst e; linarith
      · show (1 - s) * x + s * b x < (1 - s) * y + s * b y
        nlinarith [hs.2]
    have hd1 : ∀ x ∈ Icc (a - R) (a + R), ∀ t ∈ Icc (0 : ℝ) 1, (lo x = 0 ↔
        lo ((1 - t) * id x + t * ((1 - s) * x + s * b x)) = 0) := by
      intro x hx t ht
      by_cases hend : x = a - R ∨ x = a + R
      · rcases hend with rfl | rfl <;> simp only [id_eq, hl, hr] <;>
          · constructor <;> intro h <;> convert h using 2 <;> ring
      · simp only [not_or] at hend
        obtain ⟨h1, h2⟩ := hend
        have mono : ∀ {y z : ℝ}, y ∈ Icc (a - R) (a + R) → z ∈ Icc (a - R) (a + R) → y < z →
            (1 - t) * y + t * ((1 - s) * y + s * b y) <
              (1 - t) * z + t * ((1 - s) * z + s * b z) := by
          intro y z hy hz hyz
          have := hv.2.1 hy hz hyz
          rcases eq_or_lt_of_le ht.1 with e | e
          · subst e; linarith
          · nlinarith [ht.2]
        have l1 := mono ⟨le_rfl, hlr⟩ hx (lt_of_le_of_ne hx.1 (Ne.symm h1))
        have r1 := mono hx ⟨hlr, le_rfl⟩ (lt_of_le_of_ne hx.2 h2)
        rw [hl] at l1
        rw [hr] at r1
        have p1 := discArc_pos (a := a) (R := R) (x := x) (abs_lt.2
          ⟨by linarith [lt_of_le_of_ne hx.1 (Ne.symm h1)],
            by linarith [lt_of_le_of_ne hx.2 h2]⟩)
        have p2 := discArc_pos (a := a) (R := R)
          (x := (1 - t) * id x + t * ((1 - s) * x + s * b x))
          (abs_lt.2 ⟨by simp only [id_eq]; nlinarith, by simp only [id_eq]; nlinarith⟩)
        exact iff_of_false (neg_ne_zero.2 p1.ne') (neg_ne_zero.2 p2.ne')
    have hd2 : ∀ x ∈ Icc (a - R) (a + R), lo x = 0 → id x = (1 - s) * x + s * b x := by
      intro x hx h
      have : ¬|x - a| < R := fun hc => (neg_ne_zero.2 (discArc_pos hc).ne') h
      have hx' : |x - a| ≤ R := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rcases abs_eq hR.le |>.1 (le_antisymm hx' (not_lt.1 this)) with e | e
      · rw [show x = a + R by linarith, hr, id_eq]; ring
      · rw [show x = a - R by linarith, hl, id_eq]; ring
    obtain ⟨F, hFc, hFi, hFim, hF⟩ := exists_oneLayerMap (a' := a - R) (b' := a + R) hlr
      (lo := lo) (hi := fun _ => 0) (Lo := lo) (Hi := fun _ => 0)
      hloc continuous_const hloc continuous_const
      (fun x _ => neg_nonpos.2 (Real.sqrt_nonneg _)) (fun x _ => neg_nonpos.2 (Real.sqrt_nonneg _))
      ⟨continuous_id, strictMono_id.strictMonoOn _, rfl, rfl⟩ hv hd1 hd2
    exact ⟨F, ⟨fun z hz => hFim.subset (mem_image_of_mem F hz), hFi, hFim.symm.subset⟩,
        fun p hp => (hF p.1 hp.1).2 p.2 hp.2⟩
  set K : Set (ℝ × ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ (Icc (a - R) (a + R) ×ˢ Icc (0 : ℝ) 1)
  set P : ℝ × ℝ × ℝ → ℝ × ℂ := fun q => (q.1, bandPoint lo (fun _ => 0) q.2) with hP
  set Q : ℝ × ℝ × ℝ → ℝ × ℂ :=
    fun q => (q.1, bandPoint lo (fun _ => 0) (V q.1 q.2, q.2.2)) with hQ
  have hcb := continuous_bandPoint hloc (continuous_const (y := (0 : ℝ)))
  have hPc : Continuous P := continuous_fst.prodMk (hcb.comp continuous_snd)
  have hQc : Continuous Q := by
    have hVc : Continuous fun q : ℝ × ℝ × ℝ => V q.1 q.2 := by simp only [hV]; fun_prop
    exact continuous_fst.prodMk (hcb.comp (hVc.prodMk (continuous_snd.comp continuous_snd)))
  have hband : bandPoint lo (fun _ => (0 : ℝ)) '' (Icc (a - R) (a + R) ×ˢ Icc (0 : ℝ) 1) =
      halfDisc a R := bandPoint_image fun x _ => neg_nonpos.2 (Real.sqrt_nonneg _)
  obtain ⟨F, hFc, -, -, hF⟩ := exists_map_of_fibres
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) : IsCompact K)
    hPc.continuousOn hQc.continuousOn (by
      rintro ⟨s, p⟩ ⟨hs, hp⟩ ⟨s', p'⟩ ⟨hs', hp'⟩
      obtain ⟨L, hL, hLv⟩ := hlayer s hs
      simp only [hP, hQ, Prod.mk.injEq]
      refine and_congr_right fun e => ?_
      subst e
      rw [← hLv p hp, ← hLv p' hp',
        hL.injOn.eq_iff (hband.subset (mem_image_of_mem _ hp))
          (hband.subset (mem_image_of_mem _ hp'))])
  have hPK : P '' K = Icc (0 : ℝ) 1 ×ˢ halfDisc a R := by
    rw [← hband]
    ext ⟨s, z⟩
    constructor
    · rintro ⟨⟨s', p⟩, ⟨hs, hp⟩, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ e
      exact ⟨hs, mem_image_of_mem _ hp⟩
    · rintro ⟨hs, p, hp, rfl⟩
      exact ⟨(s, p), ⟨hs, hp⟩, rfl⟩
  rw [hPK] at hFc
  have hval : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (a - R) (a + R) ×ˢ Icc (0 : ℝ) 1,
      (F (s, bandPoint lo (fun _ => 0) p)).2 = bandPoint lo (fun _ => 0) (V s p, p.2) := by
    intro s hs p hp
    exact congrArg Prod.snd (hF (s, p) ⟨hs, hp⟩)
  refine ⟨fun s z => (F (s, z)).2, ?_, fun s hs => ?_, fun z hz => ?_⟩
  · exact continuous_snd.comp_continuousOn hFc
  · obtain ⟨L, hL, hLv⟩ := hlayer s hs
    have heq : EqOn (fun z => (F (s, z)).2) L (halfDisc a R) := by
      intro z hz
      obtain ⟨p, hp, rfl⟩ := hband.symm.subset hz
      exact (hval s hs p hp).trans (hLv p hp).symm
    refine ⟨hL.congr heq.symm, fun x hx => ?_, fun x hx => ?_⟩
    · have e : bandPoint lo (fun _ => 0) (x, 0) = ⟨x, -discArc a R x⟩ := by
        simp [bandPoint, hlo]
      rw [← e]
      refine (hval s hs (x, 0) ⟨hx, le_rfl, zero_le_one⟩).trans ?_
      simp [hV]
    · have e : bandPoint lo (fun _ => 0) (x, 1) = ⟨x, 0⟩ := by simp [bandPoint]
      rw [← e]
      refine (hval s hs (x, 1) ⟨hx, zero_le_one, le_rfl⟩).trans ?_
      simp [bandPoint, hV]
  · obtain ⟨p, hp, rfl⟩ := hband.symm.subset hz
    refine (hval 0 ⟨le_rfl, zero_le_one⟩ p hp).trans ?_
    simp [hV]
    congr 1
    ext
    · ring
    · rfl

/-- **The family in the lower cell.** -/
theorem exists_cellFamily {a R : ℝ} (hR : 0 < R) {u : ℝ → ℝ} (hu : Continuous u)
    (hu0 : ∀ x, 0 ≤ u x) (hle : ∀ x ∈ Icc (a - R) (a + R), u x ≤ discArc a R x)
    (hlt : ∀ x, |x - a| < R → u x < discArc a R x) {g : ℂ → ℂ}
    (hgc : ContinuousOn g (band (a - R) (a + R) (fun x => -discArc a R x) fun x => -u x))
    (hgb : BijOn g (band (a - R) (a + R) (fun x => -discArc a R x) fun x => -u x)
      (band (a - R) (a + R) (fun x => -discArc a R x) fun x => -u x))
    (hbot : ∀ x ∈ Icc (a - R) (a + R), g ⟨x, -discArc a R x⟩ = ⟨x, -discArc a R x⟩)
    (htop : ∀ x ∈ Icc (a - R) (a + R), (0 < u x → g ⟨x, -u x⟩ = ⟨x, -u x⟩) ∧
      (u x = 0 → (g ⟨x, 0⟩).im = 0)) :
    ∃ f : ℝ → ℂ → ℂ,
      ContinuousOn (fun q : ℝ × ℂ => f q.1 q.2)
        (Icc 0 1 ×ˢ band (a - R) (a + R) (fun x => -discArc a R x) fun x => -u x) ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        BijOn (f s) (band (a - R) (a + R) (fun x => -discArc a R x) fun x => -u x)
          (band (a - R) (a + R) (fun x => -discArc a R x) fun x => -u x) ∧
        (∀ x ∈ Icc (a - R) (a + R), f s ⟨x, -discArc a R x⟩ = ⟨x, -discArc a R x⟩) ∧
        (∀ x ∈ Icc (a - R) (a + R), g ⟨x, -u x⟩ = ⟨x, -u x⟩ → f s ⟨x, -u x⟩ = ⟨x, -u x⟩) ∧
        ∀ z ∈ band (a - R) (a + R) (fun x => -discArc a R x) fun x => -u x,
          ((f s z).im = 0 ↔ z.im = 0)) ∧
      (∀ z ∈ band (a - R) (a + R) (fun x => -discArc a R x) fun x => -u x, f 0 z = z) ∧
      ∀ z ∈ band (a - R) (a + R) (fun x => -discArc a R x) fun x => -u x, f 1 z = g z := by
  classical
  set C := band (a - R) (a + R) (fun x => -discArc a R x) fun x => -u x with hC
  set D := halfDisc a R with hD
  set J := Icc (a - R) (a + R) with hJ
  have hlr : a - R ≤ a + R := by linarith
  obtain ⟨ve1, ve2⟩ := discArc_ends a R
  have ue1 : u (a - R) = 0 := le_antisymm (by simpa [ve1] using hle _ ⟨le_rfl, hlr⟩) (hu0 _)
  have ue2 : u (a + R) = 0 := le_antisymm (by simpa [ve2] using hle _ ⟨hlr, le_rfl⟩) (hu0 _)
  have hDc : IsCompact D := isCompact_halfDisc hR.le
  -- straighten the cell
  obtain ⟨P, hPc, hPi, hPim, hPv⟩ := exists_oneLayerMap (a' := a - R) (b' := a + R) hlr
    (lo := fun x => -discArc a R x) (hi := fun _ => 0)
    (Lo := fun x => -discArc a R x) (Hi := fun x => -u x)
    (continuous_discArc a R).neg continuous_const (continuous_discArc a R).neg hu.neg
    (fun x _ => neg_nonpos.2 (Real.sqrt_nonneg _)) (fun x hx => neg_le_neg (hle x hx))
    ⟨continuous_id, strictMono_id.strictMonoOn _, rfl, rfl⟩
    ⟨continuous_id, strictMono_id.strictMonoOn _, rfl, rfl⟩
    (fun x hx t _ => by
      rw [show (1 - t) * id x + t * id x = x by simp only [id_eq]; ring]
      by_cases h : |x - a| < R
      · exact iff_of_false (neg_ne_zero.2 (discArc_pos h).ne')
          (fun e => (hlt x h).ne (neg_injective e).symm)
      · have hx' : |x - a| ≤ R := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
        rcases abs_eq hR.le |>.1 (le_antisymm hx' (not_lt.1 h)) with e | e
        · have : x = a + R := by linarith
          subst this
          simp [ve2, ue2]
        · have : x = a - R := by linarith
          subst this
          simp [ve1, ue1])
    (fun _ _ _ => rfl)
  have hPb : BijOn P D C := ⟨fun z hz => hPim.subset (mem_image_of_mem P hz), hPi, hPim.symm.subset⟩
  have hP0 : ∀ x ∈ J, P ⟨x, -discArc a R x⟩ = ⟨x, -discArc a R x⟩ ∧ P ⟨x, 0⟩ = ⟨x, -u x⟩ :=
    fun x hx => (hPv x hx).1
  set Pi : ℂ → ℂ := Function.invFunOn P D with hPi'
  have hPic : ContinuousOn Pi C := by
    rw [hC, ← hPim]
    exact Jordan.continuousOn_invFunOn hDc hPc hPi
  have hPib : BijOn Pi C D := by
    refine hPb.symm ⟨?_, ?_⟩
    · exact fun z hz => Function.invFunOn_eq (hPb.surjOn hz)
    · exact fun z hz => hPi (Function.invFunOn_mem ⟨z, hz, rfl⟩) hz
        (Function.invFunOn_eq ⟨z, hz, rfl⟩)
  have hPPi : ∀ y ∈ C, P (Pi y) = y := fun y hy => Function.invFunOn_eq (hPb.surjOn hy)
  have hPiP : ∀ z ∈ D, Pi (P z) = z := fun z hz =>
    hPi (Function.invFunOn_mem ⟨z, hz, rfl⟩) hz (Function.invFunOn_eq ⟨z, hz, rfl⟩)
  have hmemBot : ∀ x ∈ J, (⟨x, -discArc a R x⟩ : ℂ) ∈ D ∧ (⟨x, -discArc a R x⟩ : ℂ) ∈ C :=
    fun x hx => ⟨⟨hx, le_rfl, neg_nonpos.2 (Real.sqrt_nonneg _)⟩,
      hx, le_rfl, neg_le_neg (hle x hx)⟩
  have hmemTop : ∀ x ∈ J, (⟨x, 0⟩ : ℂ) ∈ D ∧ (⟨x, -u x⟩ : ℂ) ∈ C :=
    fun x hx => ⟨⟨hx, neg_nonpos.2 (Real.sqrt_nonneg _), le_rfl⟩, hx, neg_le_neg (hle x hx), le_rfl⟩
  -- the motion along the diameter
  set b₀ : ℝ → ℝ := fun x => (g ⟨x, -u x⟩).re with hb₀
  have htopval : ∀ x ∈ J, g ⟨x, -u x⟩ = ⟨b₀ x, -u (b₀ x)⟩ := by
    intro x hx
    rcases eq_or_lt_of_le (hu0 x) with h | h
    · have him : (g ⟨x, -u x⟩).im = 0 := by rw [← h, neg_zero]; exact (htop x hx).2 h.symm
      have hC' := hgb.mapsTo (hmemTop x hx).2
      have h0 : u (b₀ x) = 0 := by
        refine le_antisymm ?_ (hu0 _)
        have := hC'.2.2
        rw [him] at this
        simpa [hb₀] using this
      exact Complex.ext rfl (by rw [him, h0]; simp)
    · have e := (htop x hx).1 h
      have : b₀ x = x := by simp only [hb₀, e]
      rw [this, e]
  set b : ℝ → ℝ := IccExtend hlr (J.domRestrict b₀) with hb
  have hbJ : ∀ x ∈ J, b x = b₀ x := fun x hx => IccExtend_of_mem hlr _ hx
  have hb₀c : ContinuousOn b₀ J := by
    have hpath : Continuous fun x : ℝ => (⟨x, -u x⟩ : ℂ) := by
      have : Continuous fun x : ℝ => (x : ℂ) + ((-u x : ℝ) : ℂ) * Complex.I := by fun_prop
      exact this.congr fun x => (Complex.mk_eq_add_mul_I _ _).symm
    exact Complex.continuous_re.comp_continuousOn
      (hgc.comp hpath.continuousOn fun x hx => (hmemTop x hx).2)
  have hbc : Continuous b :=
    (continuousOn_iff_continuous_domRestrict.1 hb₀c).Icc_extend'
  have hb1 : b₀ (a - R) = a - R := by
    have := hbot (a - R) ⟨le_rfl, hlr⟩
    simp only [ve1] at this
    simp only [hb₀, ue1, this]
  have hb2 : b₀ (a + R) = a + R := by
    have := hbot (a + R) ⟨hlr, le_rfl⟩
    simp only [ve2] at this
    simp only [hb₀, ue2, this]
  have hb₀i : InjOn b₀ J := fun x hx y hy e => by
    have : g ⟨x, -u x⟩ = g ⟨y, -u y⟩ := by rw [htopval x hx, htopval y hy, e]
    exact congrArg Complex.re (hgb.injOn (hmemTop x hx).2 (hmemTop y hy).2 this)
  have hmono : StrictMonoOn b₀ J :=
    hb₀c.strictMonoOn_of_injOn_Icc hlr (by rw [hb1, hb2]; exact hlr) hb₀i
  obtain ⟨E, hEc, hE, hE0⟩ := exists_shearFamily hR hbc
    (hmono.congr fun x hx => (hbJ x hx).symm)
    (by rw [hbJ _ ⟨le_rfl, hlr⟩, hb1]) (by rw [hbJ _ ⟨hlr, le_rfl⟩, hb2])
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨hE1, hE1bot, hE1top⟩ := hE 1 one
  have hE1c : ContinuousOn (E 1) D :=
    hEc.comp (continuous_const.prodMk continuous_id).continuousOn fun z hz => ⟨one, hz⟩
  -- what is left fixes the frontier of the half disc
  set E1i : ℂ → ℂ := Function.invFunOn (E 1) D with hE1i
  have hE1ic : ContinuousOn E1i D := by
    have := Jordan.continuousOn_invFunOn hDc hE1c hE1.injOn
    rwa [hE1.image_eq] at this
  have hE1eq : ∀ z ∈ D, E 1 (E1i z) = z := fun z hz => Function.invFunOn_eq (hE1.surjOn hz)
  have hE1mem : ∀ z ∈ D, E1i z ∈ D := fun z hz => Function.invFunOn_mem (hE1.surjOn hz)
  have hE1ib : BijOn E1i D D :=
    hE1.symm ⟨hE1eq, fun z hz => hE1.injOn (hE1mem _ (hE1.mapsTo hz)) hz
      (hE1eq _ (hE1.mapsTo hz))⟩
  set k : ℂ → ℂ := fun z => if z ∈ D then Pi (g (P (E1i z))) else z with hk
  have hkD : ∀ z ∈ D, k z = Pi (g (P (E1i z))) := fun z hz => if_pos hz
  have hkb : BijOn k D D :=
    ((hPib.comp (hgb.comp (hPb.comp hE1ib))).congr fun z hz => (hkD z hz).symm)
  set F3 : Set ℂ := {z | 0 ≤ z.im ∨ R ≤ ‖z - (a : ℂ)‖} with hF3
  have hkfix : ∀ z ∈ F3, k z = z := by
    intro z hz
    by_cases hzD : z ∈ D
    swap
    · exact if_neg hzD
    rw [hkD z hzD]
    obtain ⟨hn, him⟩ := (mem_halfDisc hR.le).1 hzD
    rcases hz with h | h
    · -- on the diameter
      have hz0 : z.im = 0 := le_antisymm him h
      have hzJ : z.re ∈ J := hzD.1
      obtain ⟨x, hx, hxe⟩ : z.re ∈ b₀ '' J := by
        rw [hb₀c.image_Icc_of_monotoneOn hlr hmono.monotoneOn, hb1, hb2]; exact hzJ
      have he : E1i z = ⟨x, 0⟩ := by
        refine hE1.injOn (hE1mem z hzD) (hmemTop x hx).1 ?_
        rw [hE1eq z hzD, hE1top x hx, hbJ x hx, hxe]
        exact Complex.ext (by ring) hz0
      rw [he, (hP0 x hx).2, htopval x hx, ← (hP0 _ (hxe ▸ hzJ)).2,
        hPiP _ (hmemTop _ (hxe ▸ hzJ)).1]
      exact Complex.ext hxe hz0.symm
    · -- on the arc
      have hsq := norm_sub_ofReal_sq z a
      rw [le_antisymm hn h] at hsq
      have he : z = ⟨z.re, -discArc a R z.re⟩ := by
        refine Complex.ext rfl ?_
        show z.im = -√(R ^ 2 - (z.re - a) ^ 2)
        rw [show R ^ 2 - (z.re - a) ^ 2 = (-z.im) ^ 2 by linarith, Real.sqrt_sq (by linarith),
          neg_neg]
      have hzJ : z.re ∈ J := hzD.1
      have he' : E1i z = z := hE1.injOn (hE1mem z hzD) hzD (by
        rw [hE1eq z hzD]; conv_rhs => rw [he, hE1bot _ hzJ, ← he])
      rw [he', he, (hP0 _ hzJ).1, hbot _ hzJ]
      conv_lhs => rw [← (hP0 _ hzJ).1]
      exact hPiP _ (hmemBot _ hzJ).1
  have hkc : Continuous k := by
    rw [← continuousOn_univ, show (univ : Set ℂ) = D ∪ F3 from (eq_univ_of_forall fun z => by
      by_cases h : z ∈ D
      · exact Or.inl h
      · refine Or.inr ?_
        rw [mem_halfDisc hR.le] at h
        rcases not_and_or.1 h with h | h
        · exact Or.inr (not_le.1 h).le
        · exact Or.inl (not_le.1 h).le).symm]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_id.congr hkfix) hDc.isClosed
      ((isClosed_le continuous_const Complex.continuous_im).union
        (isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))))
    refine ContinuousOn.congr ?_ hkD
    exact hPic.comp (hgc.comp (hPc.comp hE1ic hE1mem) fun z hz => hPb.mapsTo (hE1mem z hz))
      fun z hz => hgb.mapsTo (hPb.mapsTo (hE1mem z hz))
  have hkbij : Function.Bijective k := by
    refine ⟨fun z w e => ?_, fun y => ?_⟩
    · by_cases hz : z ∈ D <;> by_cases hw : w ∈ D
      · exact hkb.injOn hz hw e
      · exact absurd (hkb.mapsTo hz) (by rw [e, hk]; simp [hw])
      · exact absurd (hkb.mapsTo hw) (by rw [← e, hk]; simp [hz])
      · simpa [hk, hz, hw] using e
    · by_cases hy : y ∈ D
      · obtain ⟨z, -, e⟩ := hkb.surjOn hy
        exact ⟨z, e⟩
      · exact ⟨y, if_neg hy⟩
  set ke : ℂ ≃ ℂ := Equiv.ofBijective k hkbij
  have hkinv : Continuous ke.symm := by
    have hinD : ContinuousOn ke.symm D := by
      have h1 := Jordan.continuousOn_invFunOn hDc hkc.continuousOn hkb.injOn
      rw [hkb.image_eq] at h1
      refine h1.congr fun y hy => hkbij.1 ?_
      rw [Function.invFunOn_eq (hkb.surjOn hy)]
      exact ke.apply_symm_apply y
    rw [← continuousOn_univ, show (univ : Set ℂ) = D ∪ F3 from (eq_univ_of_forall fun z => by
      by_cases h : z ∈ D
      · exact Or.inl h
      · refine Or.inr ?_
        rw [mem_halfDisc hR.le] at h
        rcases not_and_or.1 h with h | h
        · exact Or.inr (not_le.1 h).le
        · exact Or.inl (not_le.1 h).le).symm]
    refine hinD.union_of_isClosed (continuousOn_id.congr fun y hy => hkbij.1 ?_) hDc.isClosed
      ((isClosed_le continuous_const Complex.continuous_im).union
        (isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))))
    exact (ke.apply_symm_apply y).trans (hkfix y hy).symm
  have hint : ∀ z : ℂ, z ∉ interior D → k z = z := by
    intro z hz
    refine hkfix z ?_
    by_contra h
    simp only [hF3, mem_ofPred_eq, not_or, not_le] at h
    refine hz (mem_interior.2 ⟨{w : ℂ | w.im < 0 ∧ ‖w - (a : ℂ)‖ < R}, ?_, ?_, h⟩)
    · exact fun w hw => (mem_halfDisc hR.le).2 ⟨hw.2.le, hw.1.le⟩
    · exact (isOpen_lt Complex.continuous_im continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)
  obtain ⟨A, hAc, hA0, hA1, hAfix⟩ := Jordan.exists_family_of_convex (convex_halfDisc hR.le)
    hDc.isBounded ⟨ke, hkc, hkinv⟩ hint
  have hAb : ∀ t, BijOn (A t) D D := by
    intro t
    have hout : ∀ z, z ∉ D → A t z = z := fun z hz => hAfix t z fun h => hz (interior_subset h)
    refine ⟨fun z hz => ?_, (A t).injective.injOn, fun y hy => ?_⟩
    · by_contra h
      have := (A t).injective (hout _ h)
      exact h (by rw [this]; exact hz)
    · refine ⟨(A t).symm y, ?_, (A t).apply_symm_apply y⟩
      by_contra h
      have := hout _ h
      rw [(A t).apply_symm_apply] at this
      exact h (this ▸ hy)
  have hAaxis : ∀ t (x : ℝ), A t ⟨x, 0⟩ = ⟨x, 0⟩ := fun t x => hAfix t _ fun h => by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ h
    have hmem : (⟨x, ε / 2⟩ : ℂ) ∈ ball (⟨x, 0⟩ : ℂ) ε := by
      rw [mem_ball, dist_eq_norm]
      have : (⟨x, ε / 2⟩ : ℂ) - ⟨x, 0⟩ = ((ε / 2 : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      linarith
    have : (ε / 2 : ℝ) ≤ 0 := ((mem_halfDisc hR.le).1 (interior_subset (hball hmem))).2
    linarith
  have hAarc : ∀ t, ∀ x ∈ J, A t ⟨x, -discArc a R x⟩ = ⟨x, -discArc a R x⟩ := by
    intro t x hx
    refine hAfix t _ fun h => ?_
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ h
    have hmem : (⟨x, -discArc a R x - ε / 2⟩ : ℂ) ∈ ball (⟨x, -discArc a R x⟩ : ℂ) ε := by
      rw [mem_ball, dist_eq_norm]
      have : (⟨x, -discArc a R x - ε / 2⟩ : ℂ) - ⟨x, -discArc a R x⟩ =
          ((-(ε / 2) : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
        ring
      rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_neg, abs_of_pos (by linarith)]
      linarith
    have : -discArc a R x ≤ -discArc a R x - ε / 2 := (interior_subset (hball hmem)).2.1
    linarith
  set f : ℝ → ℂ → ℂ := fun s z => P (A (projIcc 0 1 zero_le_one s) (E s (Pi z))) with hf
  have hcore : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ J, f s ⟨x, -u x⟩ =
      ⟨(1 - s) * x + s * b x, -u ((1 - s) * x + s * b x)⟩ ∧
        (1 - s) * x + s * b x ∈ J := by
    intro s hs x hx
    obtain ⟨hEb, -, hEtop⟩ := hE s hs
    have hm := hEb.mapsTo (hmemTop x hx).1
    rw [hEtop x hx] at hm
    refine ⟨?_, hm.1⟩
    simp only [hf]
    rw [← (hP0 x hx).2, hPiP _ (hmemTop x hx).1, hEtop x hx, hAaxis, (hP0 _ hm.1).2]
  refine ⟨f, ?_, fun s hs => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have h1 : ContinuousOn (fun q : ℝ × ℂ => E q.1 (Pi q.2)) (Icc 0 1 ×ˢ C) :=
      hEc.comp (f := fun q : ℝ × ℂ => (q.1, Pi q.2))
        (continuousOn_fst.prodMk (hPic.comp continuousOn_snd fun q hq => hq.2))
        fun q hq => ⟨hq.1, hPib.mapsTo hq.2⟩
    have h2 : ContinuousOn
        (fun q : ℝ × ℂ => A (projIcc 0 1 zero_le_one q.1) (E q.1 (Pi q.2))) (Icc 0 1 ×ˢ C) :=
      hAc.comp_continuousOn
        (((continuous_projIcc (h := zero_le_one)).comp continuous_fst).continuousOn.prodMk h1)
    exact hPc.comp h2 fun q hq => (hAb _).mapsTo ((hE q.1 hq.1).1.mapsTo (hPib.mapsTo hq.2))
  · obtain ⟨hEb, hEbot, hEtop⟩ := hE s hs
    have hfb : BijOn (f s) C C := hPb.comp ((hAb _).comp (hEb.comp hPib))
    refine ⟨hfb, fun x hx => ?_, fun x hx hg => ?_, fun z hz => ?_⟩
    · simp only [hf]
      conv_lhs => rw [← (hP0 x hx).1, hPiP _ (hmemBot x hx).1, hEbot x hx, hAarc _ x hx,
        (hP0 x hx).1]
    · rw [(hcore s hs x hx).1, hbJ x hx, show b₀ x = x by simp only [hb₀, hg],
        show (1 - s) * x + s * x = x by ring]
    · set B : ℝ → ℝ := fun y => (1 - s) * y + s * b y with hB
      have hBi : InjOn B J := fun y hy y' hy' e => by
        have h1 := hcore s hs y hy
        have h2 := hcore s hs y' hy'
        have : f s ⟨y, -u y⟩ = f s ⟨y', -u y'⟩ := by
          rw [h1.1, h2.1]
          simp only [hB] at e
          rw [e]
        exact congrArg Complex.re (hfb.injOn (hmemTop y hy).2 (hmemTop y' hy').2 this)
      have hfixb : ∀ y ∈ J, 0 < u y → B y = y := fun y hy h => by
        simp only [hB]
        rw [hbJ y hy, show b₀ y = y by simp only [hb₀, (htop y hy).1 h]]
        ring
      constructor
      · intro h0
        have hm := hfb.mapsTo hz
        have hu' : u (f s z).re = 0 := by
          refine le_antisymm ?_ (hu0 _)
          have := hm.2.2
          rw [h0] at this
          linarith
        obtain ⟨x, hx, hxe⟩ : (f s z).re ∈ B '' J := by
          refine intermediate_value_Icc hlr
            ((continuous_const.mul continuous_id).add (continuous_const.mul hbc)).continuousOn ?_
          have e1 : B (a - R) = a - R := by
            simp only [hB]; rw [hbJ _ ⟨le_rfl, hlr⟩, hb1]; ring
          have e2 : B (a + R) = a + R := by
            simp only [hB]; rw [hbJ _ ⟨hlr, le_rfl⟩, hb2]; ring
          show (f s z).re ∈ Icc (B (a - R)) (B (a + R))
          rw [e1, e2]
          exact hm.1
        have hux : u x = 0 := by
          rcases eq_or_lt_of_le (hu0 x) with h | h
          · exact h.symm
          · rw [hfixb x hx h] at hxe
            rw [← hxe] at hu'
            exact hu'
        have e : f s ⟨x, -u x⟩ = f s z := by
          rw [(hcore s hs x hx).1]
          refine Complex.ext hxe ?_
          simp only [hB] at hxe
          show -u _ = _
          rw [hxe, hu', h0, neg_zero]
        rw [← hfb.injOn (hmemTop x hx).2 hz e]
        simp [hux]
      · intro h0
        have hx : z.re ∈ J := hz.1
        have hux : u z.re = 0 := by
          refine le_antisymm ?_ (hu0 _)
          have := hz.2.2
          rw [h0] at this
          linarith
        rw [show z = ⟨z.re, -u z.re⟩ from Complex.ext rfl (by simp [h0, hux]),
          (hcore s hs _ hx).1]
        show -u (B z.re) = 0
        by_contra hne
        have hpos : 0 < u (B z.re) :=
          lt_of_le_of_ne (hu0 _) fun e => hne (by rw [← e, neg_zero])
        have hBJ : B z.re ∈ J := (hcore s hs _ hx).2
        have := hBi hBJ hx (hfixb _ hBJ hpos)
        rw [this, hux] at hpos
        exact lt_irrefl _ hpos
  · simp only [hf, projIcc_left]
    rw [show (⟨0, left_mem_Icc.2 zero_le_one⟩ : I) = 0 from rfl, hA0, hE0 _ (hPib.mapsTo hz)]
    exact hPPi z hz
  · simp only [hf, projIcc_right]
    rw [show (⟨1, right_mem_Icc.2 zero_le_one⟩ : I) = 1 from rfl, hA1]
    show P (k (E 1 (Pi z))) = g z
    have hm := hE1.mapsTo (hPib.mapsTo hz)
    have e : E1i (E 1 (Pi z)) = Pi z :=
      hE1.injOn (hE1mem _ hm) (hPib.mapsTo hz) (hE1eq _ hm)
    rw [hkD _ hm, e, hPPi z hz, hPPi _ (hgb.mapsTo hz)]

end BordismPresentation.GenusZero
