/-
Links of a marked surface which agree outside a ball get good bands by one push at their ends.
-/
import Canon.Bridge.Proofs.Skein.Marked.EndTime
import Canon.Bridge.Proofs.Skein.Marked.PushFamilies

/-!
# One push at the ends of several links

Parametrised links of a marked surface with the same points outside a compact subset `K` of the
interior of `F × ℝ` are moved by one map of their points, the inward push of the surface for a
small time which vanishes near `K` and starts positively at all ends.  The moved links have good
bands and the old classes; they agree outside `K`, and in `K` and at their ends nothing moves.

## Main results

* `Skein.MarkedBridge.exists_endPush`.
-/

noncomputable section

open Set Filter Function Manifold Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] [CompactSpace F] {B : Set F}
  {ι : Type*} [Finite ι] {N M : ι → ℕ} {c : ∀ i, Fin (N i) → ℝ × ℝ → F × ℝ}
  {a : ∀ i, Fin (M i) → ℝ × ℝ → F × ℝ}

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F] [CompactSpace F]
  [IsManifold (𝓡∂ 2) ∞ F] in
/-- A map which fixes the annuli carries the points of a system of bands to those of the system
with moved rectangles. -/
theorem bandSystemSet_comp_of_fix {n m : ℕ} {cl : Fin n → ℝ × ℝ → F × ℝ}
    {al : Fin m → ℝ × ℝ → F × ℝ} {P : F × ℝ → F × ℝ} (hP : ∀ y ∈ bandSet cl, P y = y) :
    bandSystemSet cl (fun j => P ∘ al j) = P '' bandSystemSet cl al := by
  rw [bandSystemSet, bandSystemSet, image_union,
    show P '' bandSet cl = bandSet cl from EqOn.image_eq_self hP]
  simp only [arcBandSet, image_iUnion, image_comp]

/-- **One push gives good bands.**  Parametrised links with the same points outside a compact
subset `K` of the interior are moved to parametrised links with good bands and the same classes,
still with the same points outside `K`; the points in `K` and those of the ends stay. -/
theorem exists_endPush (h : ∀ i, IsMarkedLinkParam (𝓡∂ 2) B (c i) (a i)) {K : Set (F × ℝ)}
    (hK : IsCompact K) (hKi : ∀ x ∈ K, (𝓡∂ 2).IsInteriorPoint x.1)
    (heq : ∀ i i', bandSystemSet (c i) (a i) \ K = bandSystemSet (c i') (a i') \ K) :
    ∃ a' : ∀ i, Fin (M i) → ℝ × ℝ → F × ℝ,
      (∀ i, IsGoodParam B (c i) (a' i)) ∧
      (∀ i (L L' : MarkedLink (𝓡∂ 2) B), L.1 = bandSystemSet (c i) (a i) →
        L'.1 = bandSystemSet (c i) (a' i) → MarkedLinkClass.mk L = MarkedLinkClass.mk L') ∧
      (∀ i i', bandSystemSet (c i) (a' i) \ K = bandSystemSet (c i') (a' i') \ K) ∧
      (∀ i, bandSystemSet (c i) (a' i) ∩ K = bandSystemSet (c i) (a i) ∩ K) ∧
      ∀ i j, ∀ p ∈ bandRect, (p.1 = 0 ∨ p.1 = 1) ∨ a i j p ∈ K → a' i j p = a i j p := by
  obtain ⟨Ψ, hΨ, h0, hint, hspeed⟩ := exists_contMDiff_normalSpeed_pos (n := 2) (M := F)
  obtain ⟨T, hTs, hTK, hTc, hT⟩ := exists_endTime h hK hKi heq
  have hs : ∀ i j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (a i j) bandRect :=
    fun i j => (h i).1.2.1 j
  have hTg : ∀ i j, ContDiffOn ℝ ∞ (fun p => T (a i j p)) bandRect := fun i j =>
    (hTs.comp_contMDiffOn (hs i j)).contDiffOn
  -- the map of the points
  set P : ℝ → F × ℝ → F × ℝ := fun ε y => (Ψ (halfLineMk (ε ^ 2 * T y), y.1), y.2) with hP
  have hfix : ∀ ε y, T y = 0 → P ε y = y := fun ε y hy => by simp [hP, hy, h0]
  have hPc : Continuous (uncurry P) := by
    refine (hΨ.continuous.comp (Continuous.prodMk ?_ continuous_snd.fst)).prodMk continuous_snd.snd
    exact continuous_halfLineMk.comp
      ((continuous_fst.pow 2).mul (hTs.continuous.comp continuous_snd))
  obtain ⟨W, hW, hKW, hTW⟩ := mem_nhdsSet_iff_exists.1 hTK
  -- small times
  have hsys : ∀ i, ∃ κ > 0, ∀ ε : ℝ, |ε| ≤ κ →
      IsBandSystem thickeningModel (c i)
          (fun j => timedPush Ψ (fun p => ε ^ 2 * T (a i j p)) (a i j)) ∧
        ∀ j, IsBandSystem thickeningModel (Fin.elim0 : Fin 0 → ℝ × ℝ → F × ℝ)
          ![timedPush Ψ (fun p => ε ^ 2 * T (a i j p)) (a i j)] := by
    intro i
    obtain ⟨κ, hκ, hsys⟩ := exists_pos_forall_isBandSystem_timedPush hΨ h0
      (isInteriorPoint_push h0 hint) (C := fun _ => c i) (A := fun _ => a i)
      ⟨fun l => ((h i).1.1.1 l).comp contDiff_snd.contMDiff,
        fun j => (hs i j).comp contDiff_snd.contMDiff.contMDiffOn fun x hx => hx.2⟩
      (fun _ _ => (h i).1) (T := fun j e p => e.1 ^ 2 * T (a i j p))
      (fun j => ((contDiff_fst.fst.pow 2).contDiffOn).mul
        ((hTg i j).comp contDiff_snd.contDiffOn fun x hx => hx.2))
      (fun j e p hp => ⟨mul_nonneg (sq_nonneg _) (hT i j p hp).1,
        fun he => by rw [((hT i j p hp).2 he).1, mul_zero]⟩)
      (fun j u p _ => by simp)
    exact ⟨κ, hκ, fun ε hε => hsys ε hε 0 (left_mem_Icc.2 zero_le_one)⟩
  choose κ hκ hsys using hsys
  have hout : ∀ i j, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y ∈ a i j '' bandRect \ W, P ε y ∉ K := fun i j => by
    refine (((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (hs i j).continuousOn).diff hW).eventually_forall_of_forall_eventually fun y hy => ?_
    exact hPc.continuousAt.eventually_mem (hK.isClosed.isOpen_compl.mem_nhds (by
      show P 0 y ∉ K
      rw [show P 0 y = y by simp [hP, h0]]
      exact fun hyK => hy.2 (hKW hyK)))
  obtain ⟨ε, ⟨hεκ, hεout⟩, hε⟩ : ∃ ε : ℝ,
      ((∀ i, |ε| ≤ κ i) ∧ ∀ i j, ∀ y ∈ a i j '' bandRect \ W, P ε y ∉ K) ∧ 0 < ε := by
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i, |ε| ≤ κ i := eventually_all.2 fun i =>
      ((continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually (eventually_le_nhds (hκ i)))
    have h2 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i j, ∀ y ∈ a i j '' bandRect \ W, P ε y ∉ K :=
      eventually_all.2 fun i => eventually_all.2 fun j => hout i j
    exact (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  -- the links of all smaller times
  have hparam : ∀ i (e : ℝ), |e| ≤ |ε| →
      IsMarkedLinkParam (𝓡∂ 2) B (c i) (fun j => P e ∘ a i j) := by
    intro i e he
    have hek : |e| ≤ κ i := he.trans (hεκ i)
    obtain ⟨-, hh, hB, hU⟩ := h i
    refine ⟨(hsys i e hek).1, fun j => hh j, fun j t ht => ?_, fun j => ?_⟩
    · refine (existsUnique_congr fun p => and_congr_right fun hp => and_congr_right fun hpt => ?_).2
        (hB j t ht)
      show (P e (a i j p)).1 ∈ B ↔ _
      rw [hfix e _ ((hT i j p hp).2 (hpt ▸ ht)).1]
    · have key := isUntwistedBand_timedPush hΨ h0 (hs i j) (hU j)
        (T := fun v p => (e * (1 - v)) ^ 2 * T (a i j p))
        (((contDiff_const.mul (contDiff_const.sub contDiff_fst)).pow 2).contDiffOn.mul
          ((hTg i j).comp contDiff_snd.contDiffOn fun x hx => hx.2))
        (fun v p hp => ⟨mul_nonneg (sq_nonneg _) (hT i j p hp).1,
          fun he => by rw [((hT i j p hp).2 he).1, mul_zero]⟩)
        (fun p _ => by simp) fun v hv => (hsys i _ (le_trans (by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg e) (abs_le.2 ⟨by linarith [hv.2],
            by linarith [hv.1]⟩)) hek)).2 j
      simp only [sub_zero, mul_one] at key
      exact key
  have hset : ∀ i e, bandSystemSet (c i) (fun j => P e ∘ a i j) =
      P e '' bandSystemSet (c i) (a i) := fun i e =>
    bandSystemSet_comp_of_fix fun y hy => hfix e y (hTc i y hy)
  have hKfix : ∀ e y, y ∈ K → P e y = y := fun e y hy => hfix e y (hTW (hKW hy))
  have hout' : ∀ i, ∀ y ∈ bandSystemSet (c i) (a i), y ∉ K → P ε y ∉ K := by
    intro i y hy hyK
    by_cases hyW : y ∈ W
    · rwa [hfix ε y (hTW hyW)]
    · rcases hy with hy | hy
      · rwa [hfix ε y (hTc i y hy)]
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
        exact hεout i j y ⟨hj, hyW⟩
  have hclass : ∀ i (L L' : MarkedLink (𝓡∂ 2) B), L.1 = bandSystemSet (c i) (a i) →
      L'.1 = bandSystemSet (c i) (fun j => P ε ∘ a i j) →
      MarkedLinkClass.mk L = MarkedLinkClass.mk L' := by
    intro i L L' hL hL'
    let σ : ℝ → ℝ := fun u => ε * Real.smoothTransition u
    have hσI : ∀ u, |σ u| ≤ |ε| := fun u => by
      rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg u)]
      exact mul_le_of_le_one_right (abs_nonneg ε) (Real.smoothTransition.le_one u)
    let A : ℝ → Fin (M i) → ℝ × ℝ → F × ℝ := fun u j => P (σ u) ∘ a i j
    have hA : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞
        (fun x : ℝ × ℝ × ℝ => timedPush Ψ (fun p => σ x.1 ^ 2 * T (a i j p)) (a i j) x.2)
        (univ ×ˢ bandRect) := fun j => by
      have hσ : ContDiff ℝ ∞ σ := contDiff_const.mul Real.smoothTransition.contDiff
      have h1 : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ × ℝ => σ x.1 ^ 2) (univ ×ˢ bandRect) :=
        ((hσ.comp contDiff_fst).pow 2).contDiffOn
      have h2 : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ × ℝ => T (a i j x.2)) (univ ×ˢ bandRect) :=
        (hTg i j).comp contDiff_snd.contDiffOn fun x hx => hx.2
      have hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞
          (fun x : ℝ × ℝ × ℝ => a i j x.2) (univ ×ˢ bandRect) :=
        (hs i j).comp contDiff_snd.contMDiff.contMDiffOn fun x hx => hx.2
      exact contMDiffOn_timedPush (X := ℝ × ℝ × ℝ) hΨ (q := Prod.snd)
        (T := fun x p => σ x.1 ^ 2 * T (a i j p)) (g := fun _ => a i j) (h1.mul h2)
        (fun x hx => mul_nonneg (sq_nonneg _) (hT i j x.2 hx.2).1) hg
    have hd : IsSmoothBandDeformation thickeningModel (fun _ => c i) A :=
      ⟨fun l => ((h i).1.1.1 l).comp contDiff_snd.contMDiff, hA⟩
    have hA0 : L.1 = bandSystemSet (c i) (A 0) := by
      rw [hL, show bandSystemSet (c i) (A 0) = P (σ 0) '' bandSystemSet (c i) (a i) from hset i _]
      exact (EqOn.image_eq_self fun y _ => by simp [hP, σ, h0]).symm
    have hA1 : L'.1 = bandSystemSet (c i) (A 1) := by
      rw [hL', show A 1 = fun j => P ε ∘ a i j by simp [A, σ]]
    exact markedLinkClass_eq_of_family hd (fun u _ => hparam i _ (hσI u)) hA0 hA1
  refine ⟨fun i j => P ε ∘ a i j, fun i => ⟨hparam i ε le_rfl, fun j p hp he => ?_⟩,
    fun i L L' hL hL' => ?_, fun i i' => ?_, fun i => ?_, fun i j p hp hor => ?_⟩
  · obtain ⟨hT0, hTd⟩ := (hT i j p hp).2 he
    show (bandVel (timedPush Ψ (fun q => ε ^ 2 * T (a i j q)) (a i j)) p).1 0 ≠ 0
    rw [bandVel_timedPush_normal hΨ h0 (hs i j) (contDiffOn_const.mul (hTg i j))
      (fun q hq => mul_nonneg (sq_nonneg _) (hT i j q hq).1) hp (by rw [hT0, mul_zero]),
      fderivWithin_const_mul (uniqueDiffOn_bandRect p hp)
        ((hTg i j).differentiableOn (by simp) p hp)]
    have hbd : (𝓡∂ 2).IsBoundaryPoint (a i j p).1 :=
      TangleStack.mem_boundary_prod_real_iff.1 (((h i).1.2.2.2.2.1 j p hp).2 he)
    have hn := bandVel_normal_sign (hs i j) hp hbd
    have hsp : 0 < ε ^ 2 * ((1 - 2 * p.1) * alongVel (fun q => T (a i j q)) p) *
        normalSpeed 2 Ψ (a i j p).1 :=
      mul_pos (mul_pos (pow_pos hε 2) hTd) (hspeed _ hbd)
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    intro hc
    rcases he with he | he <;> rw [he] at hn hsp <;> simp only [alongVel] at hsp <;> linarith
  · exact hclass i L L' hL hL'
  · have key : ∀ i, bandSystemSet (c i) (fun j => P ε ∘ a i j) \ K =
        P ε '' (bandSystemSet (c i) (a i) \ K) := fun i => by
      rw [hset]
      ext z
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hz⟩
        exact ⟨y, ⟨hy, fun hyK => hz ((hKfix ε y hyK).symm ▸ hyK)⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hyK⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, hout' i y hy hyK⟩
    rw [key, key, heq i i']
  · rw [hset]
    ext z
    refine ⟨?_, fun hz => ⟨⟨z, hz.1, hKfix ε z hz.2⟩, hz.2⟩⟩
    rintro ⟨⟨y, hy, rfl⟩, hz⟩
    by_cases hyK : y ∈ K
    · rw [hKfix ε y hyK]
      exact ⟨hy, hyK⟩
    · exact absurd hz (hout' i y hy hyK)
  · rcases hor with he | hK'
    · exact hfix ε _ ((hT i j p hp).2 he).1
    · exact hKfix ε _ hK'

end Skein.MarkedBridge
