import Canon.CobordismProgram.Wall.Proofs.Collar.Band

/-!
# Moved families with collars

A family with a collar over a box, moved by a small move which over this box is a blended
perturbation, has collars over every smaller box: the points of the product are moved to a
product, the derivative of the move keeps vectors tangent to the wall and fixes the direction of
the collar on it.

## Main results

* `CobordismProgram.Collar.hasCollar_of_piece_moveField`.
-/

open CategoryTheory Opposite Set Filter Canon Canon.Bordism
open CobordismGeneral (labelType)
open CobordismLow (Opens.value Stage.IsPiece)
open scoped Topology

noncomputable section

namespace CobordismProgram.Collar

open CobordismLow
open CobordismLow.Generic (Move)
open CobordismLow.Tower (Scale trim trimGrid)

variable {M n m m' : ℕ} {k k' : Fin (n + 1) → ℕ} {b e : SimplexCategory} {L : Type}
  [TopologicalSpace L]

/-- On the wall the derivative of a blended map kills the direction of the collar. -/
theorem fderiv_collarBlend_single {a : ℝ} (ha : 0 < a)
    {g : (Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ) → (Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ)}
    (hg : Differentiable ℝ g) {v : (Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ)} (hv : v.1 0 = 0)
    (c : ℝ) : fderiv ℝ (collarBlend a g) v (Pi.single 0 c, 0) = 0 := by
  have hnear : collarBlend a g =ᶠ[𝓝 v] fun y ↦ flatten (g (collarPoint y)) := by
    filter_upwards [(continuous_abs.comp ((continuous_apply 0).comp continuous_fst)).tendsto v
      |>.eventually (gt_mem_nhds (show |v.1 0| < a by simpa [hv] using ha))] with y hy
    exact collarBlend_of_abs_le g hy.le
  rw [hnear.fderiv_eq]
  have hd : DifferentiableAt ℝ (fun y ↦ flatten (g (collarPoint y))) v :=
    flatten.toContinuousLinearMap.differentiableAt.comp v
      (hg.differentiableAt.comp v (contDiff_collarPoint.differentiable (by simp) v))
  let w : (Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ) := (Pi.single 0 c, 0)
  have hline : HasDerivAt (fun t : ℝ ↦ v + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
  have h₁ := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  -- along the line the point on the wall moves to second order
  have hcp : HasDerivAt (fun t : ℝ ↦ collarPoint (v + t • w)) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (collarPoint v).1).prodMk ?_ |>.congr_of_eventuallyEq
      (f₁ := fun t : ℝ ↦ collarPoint (v + t • w))
      (f := fun t : ℝ ↦ ((collarPoint v).1,
        Function.update v.2 (Fin.last n) (v.2 (Fin.last n) - (t * c) ^ 2)))
      (Eventually.of_forall fun t ↦ ?_)
    · refine hasDerivAt_pi.2 fun i ↦ ?_
      rcases eq_or_ne i (Fin.last n) with rfl | hi
      · simp only [Function.update_self, Pi.zero_apply]
        simpa using (((hasDerivAt_id (0 : ℝ)).mul_const c).pow 2).const_sub (v.2 (Fin.last n))
      · simp only [Function.update_of_ne hi, Pi.zero_apply]
        exact hasDerivAt_const _ _
    · refine Prod.ext (funext fun i ↦ ?_) ?_
      · rcases eq_or_ne i 0 with rfl | hi
        · simp [collarPoint]
        · simp [collarPoint, w, hi]
      · simp [collarPoint, w, hv]
  have h₂ := (flatten.toContinuousLinearMap.differentiableAt.comp (collarPoint v)
    hg.differentiableAt).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hcp (by simp)
  rw [map_zero] at h₂
  exact h₁.unique h₂

/-- **Moved collars.** A family with a collar over a box, moved by a small move which is a blended
perturbation over a box inside, has collars on its pieces over the boxes inside with a margin. -/
theorem hasCollar_of_piece_moveField
    (σ : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b)
    {F : Move (n + 1) (M + 1) (TopologicalSimplex b.len)} (h : F.Fits σ.family)
    {r : Scale b.len} (hcol : HasCollar (trim r σ)) {a δ : ℝ} (hδ : 0 < δ) (hδa : δ < a)
    {lo hi lo' hi' : TopologicalSimplex b.len → Fin (n + 1) → ℝ}
    (hlo : ∀ s i, (trimGrid r σ.family.intervals i).lo 0 s < lo' s i)
    (hhi : ∀ s i, hi' s i < (trimGrid r σ.family.intervals i).hi (Fin.last _) s)
    (hmargin : ∀ s i, lo' s i + 3 * δ ≤ lo s i ∧ hi s i + 3 * δ ≤ hi' s i)
    (hsmall : ∀ v s, inclPoint (M + 1) (v, s) ∈ σ.family.total → ‖F.change (v, s)‖ ≤ δ)
    (g : TopologicalSimplex b.len →
      (Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ) → (Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ))
    (hg : ∀ s, Differentiable ℝ (g s))
    (hwin : ∀ v s, inclPoint (M + 1) (v, s) ∈ σ.family.total →
      (v + F.change (v, s)).2 ∈ Icc (lo' s) (hi' s) →
        ∀ᶠ y in 𝓝 v, F.change (y, s) = collarBlend a (g s) y)
    (hband : ∀ (v : (Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ)) (s : TopologicalSimplex b.len),
      |v.1 0| ≤ a → v.2 ∈ Icc (lo' s) (hi' s) →
        (inclPoint (M + 1) (v, s) ∈ σ.family.total ↔
          inclPoint (M + 1) (collarPoint v, s) ∈ σ.family.total))
    {τ : StructuredFamily (fieldStructure (labelType (n + 1) L)) m' k' e}
    {c : C(TopologicalSimplex e.len, TopologicalSimplex b.len)}
    (hτ : Stage.IsPiece 0 (Move.moveField σ h) τ c)
    (hspan : ∀ t i, lo (c t) i ≤ (τ.family.intervals i).lo 0 t ∧
      (τ.family.intervals i).hi (Fin.last _) t ≤ hi (c t) i) :
    HasCollar τ := by
  have hmem : ∀ (x : Bordism.Ambient (n + 1)) (s : TopologicalSimplex b.len),
      (x, s) ∈ h.moveFamily.total ↔ ∃ w ∈ (fun v ↦ v + F.change (v, s)) ''
        {v | inclPoint (M + 1) (v, s) ∈ σ.family.total}, inclLinear (n + 1) (M + 1) w = x := by
    intro x s
    rw [h.total_moveFamily]
    constructor
    · rintro ⟨p, hp, hpx⟩
      obtain ⟨⟨v, s'⟩, rfl⟩ := exists_inclPoint (h.chart.zero p hp)
      rw [F.apply_inclPoint, inclPoint_eq] at hpx
      obtain rfl : s' = s := congrArg Prod.snd hpx
      exact ⟨_, ⟨v, hp, rfl⟩, congrArg Prod.fst hpx⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨_, hv, by rw [F.apply_inclPoint, inclPoint_eq]; rfl⟩
  have hwinbox : ∀ p ∈ τ.family.total, p.1.2 ∈ Icc (lo (c p.2)) (hi (c p.2)) := fun p hp ↦ by
    have hb := τ.family.isBordismFamily_total.mem_box p hp
    exact ⟨fun i ↦ (hspan p.2 i).1.trans (hb i).1.le, fun i ↦ (hb i).2.le.trans (hspan p.2 i).2⟩
  -- a point of the wall comes from a point of the wall, with a collar there
  have hkey : ∀ p : τ.family.total, p.1.1.1 0 = 0 →
      ∃ (v : (Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ)) (q : (trim r σ).family.total),
        v.1 0 = 0 ∧ q.1 = inclPoint (M + 1) (v, c p.1.2) ∧
        (Opens.value τ p).1 =
          (F.tangentMap (inclPoint (M + 1) (v, c p.1.2))).toLinearMap ∘
            (Opens.value (trim r σ) q).1 ∧
        ((fun y ↦ F.change (y, c p.1.2)) =ᶠ[𝓝 v] collarBlend a (g (c p.1.2))) := by
    intro p hp
    obtain ⟨_, ⟨v, hv, rfl⟩, hw⟩ :=
      (hmem p.1.1 (c p.1.2)).1 (hτ.mem_total p.1 p.2)
    have hbox : (v + F.change (v, c p.1.2)).2 ∈ Icc (lo' (c p.1.2)) (hi' (c p.1.2)) :=
      mem_Icc_of_abs_le (hmargin _) (t := p.1.1.2) (hwinbox p.1 p.2) fun i ↦ by
        rw [← hw]
        simp [inclLinear, hδ.le]
    have h0 : v.1 0 = 0 := by
      refine eq_zero_of_moved hδa.le (f := fun y ↦ F.change (y, c p.1.2))
        (fun u hu ↦ hsmall u _ hu) (fun u hu hu' ↦ (hwin u _ hu hu').self_of_nhds) hv ?_ hbox
      rw [← hw] at hp
      simpa [inclLinear] using hp
    have hq : inclPoint (M + 1) (v, c p.1.2) ∈ (trim r σ).family.total := by
      obtain ⟨β, hβ⟩ := mem_iUnion.1 (show inclPoint (M + 1) (v, c p.1.2) ∈ σ.family.total from hv)
      refine mem_iUnion.2 ⟨β, Tower.mem_trim_part_iff.2 ⟨fun i ↦ ?_, hβ⟩⟩
      have hb : v.2 ∈ Icc (lo' (c p.1.2)) (hi' (c p.1.2)) :=
        mem_Icc_of_abs_le (hmargin _) (t := p.1.1.2) (hwinbox p.1 p.2) fun i ↦ by
          rw [← hw]
          have := ((norm_le_pi_norm (F.change (v, c p.1.2)).2 i).trans
            (norm_snd_le _)).trans (hsmall v _ hv)
          simp only [inclLinear, Real.norm_eq_abs] at this ⊢
          simpa using this.trans (by linarith)
      exact ⟨(hlo _ i).trans_le (hb.1 i), (hb.2 i).trans_lt (hhi _ i)⟩
    refine ⟨v, ⟨_, hq⟩, h0, rfl, ?_, hwin v _ hv hbox⟩
    have hold : h.oldPoint ⟨(p.1.1, c p.1.2), hτ.mem_total p.1 p.2⟩ =
        ⟨inclPoint (M + 1) (v, c p.1.2), hv⟩ :=
      Subtype.ext (F.homeo.symm_apply_eq.2 (by
        change ((p.1.1, c p.1.2) : Point (n + 1) b.len) = F.apply (inclPoint (M + 1) (v, c p.1.2))
        rw [F.apply_inclPoint, inclPoint_eq]
        exact Prod.ext hw.symm rfl))
    rw [hτ.value_eq p.1 p.2]
    change (F.tangentMap (h.oldPoint ⟨(p.1.1, c p.1.2), hτ.mem_total p.1 p.2⟩).1).toLinearMap ∘
      (TangentField.value σ.2 (h.oldPoint ⟨(p.1.1, c p.1.2), hτ.mem_total p.1 p.2⟩)).1 = _
    rw [hold]
    rfl
  refine ⟨fun p hp i ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨v, q, h0, hq, hval, hnear⟩ := hkey p hp
    have hq0 : q.1.1.1 0 = 0 := by simpa [hq, inclPoint] using h0
    rw [hval]
    let u := (Opens.value (trim r σ) q).1 i.castSucc
    have hu : u.1 0 = 0 := hcol.frame_tangent q hq0 i
    have hzero : (fibreDeriv F.change (v, c p.1.2)
        (projLinear (n + 1) (M + 1) u)).1 0 = 0 := by
      let P : ((Fin (M + 1) → ℝ) × (Fin (n + 1) → ℝ)) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)
      have hd : DifferentiableAt ℝ (fun y ↦ F.change (y, c p.1.2)) v :=
        (F.isSmoothAlongFibres.1 (v, c p.1.2) trivial).differentiableAt (by simp)
      have hev : (fun y ↦ P (F.change (y, c p.1.2))) =ᶠ[𝓝 v] fun _ ↦ 0 := by
        filter_upwards [hnear, (continuous_abs.comp ((continuous_apply 0).comp
          continuous_fst)).tendsto v |>.eventually (gt_mem_nhds (show |v.1 0| < a by
            simpa [h0] using hδ.trans hδa))] with y hy hya
        simp [P, hy, collarBlend_of_abs_le _ (le_of_lt hya), flatten]
      have heq := (P.hasFDerivAt.comp v hd.hasFDerivAt).fderiv.symm.trans
        (hev.fderiv_eq.trans (fderiv_const_apply 0))
      exact DFunLike.congr_fun heq (projLinear (n + 1) (M + 1) u)
    change (u + inclLinear (n + 1) (M + 1) (fibreDeriv F.change
      (projLinear (n + 1) (M + 1) (inclPoint (M + 1) (v, c p.1.2)).1, c p.1.2)
        (projLinear (n + 1) (M + 1) u))).1 0 = 0
    rw [inclPoint_eq, projLinear_inclLinear]
    simp [inclLinear, hu, hzero]
  · obtain ⟨v, q, h0, hq, hval, hnear⟩ := hkey p hp
    have hq0 : q.1.1.1 0 = 0 := by simpa [hq, inclPoint] using h0
    obtain ⟨c', hc', hfr⟩ := hcol.frame_normal q hq0
    refine ⟨c', hc', ?_⟩
    rw [hval]
    change (Opens.value (trim r σ) q).1 (Fin.last n) + inclLinear (n + 1) (M + 1)
      (fibreDeriv F.change (projLinear (n + 1) (M + 1) (inclPoint (M + 1) (v, c p.1.2)).1, c p.1.2)
        (projLinear (n + 1) (M + 1) ((Opens.value (trim r σ) q).1 (Fin.last n)))) = _
    rw [hfr, inclPoint_eq, projLinear_inclLinear]
    have hproj : projLinear (n + 1) (M + 1) ((Pi.single 0 c', 0) : Bordism.Ambient (n + 1)) =
        (Pi.single 0 c', 0) := by
      refine Prod.ext (funext fun j ↦ ?_) rfl
      rcases eq_or_ne j 0 with rfl | hj
      · simp [projLinear]
      · simp [projLinear, hj, Fin.val_eq_zero_iff]
    rw [hproj, show fibreDeriv F.change (v, c p.1.2) =
      fderiv ℝ (collarBlend a (g (c p.1.2))) v from hnear.fderiv_eq,
      fderiv_collarBlend_single (hδ.trans hδa) (hg _) h0]
    simp
  · obtain ⟨η, hη, hηa, hη₂⟩ : ∃ η > 0, η + δ ≤ a ∧ η ^ 2 ≤ δ :=
      ⟨min (a - δ) (Real.sqrt δ), lt_min (sub_pos.2 hδa) (Real.sqrt_pos.2 hδ),
        by linarith [min_le_left (a - δ) (Real.sqrt δ)],
        (pow_le_pow_left₀ (le_min (sub_pos.2 hδa).le (Real.sqrt_nonneg _)) (min_le_right _ _)
          2).trans (Real.sq_sqrt hδ.le).le⟩
    have hbn := (τ.family.intervals.isOpen_box.preimage
      continuous_timeParam).eventually_mem (τ.family.isBordismFamily_total.mem_box p.1 p.2)
    have hsh := tendsto_collarShear n (l := e.len) hp
    filter_upwards [hτ.eventually p.1 p.2, hsh.eventually (hτ.eventually p.1 p.2), hbn,
      ((continuous_abs.comp ((continuous_apply 0).comp (continuous_fst.comp continuous_fst))
        ).tendsto p.1).eventually (gt_mem_nhds (show |p.1.1.1 0| < η by simpa [hp] using hη))]
      with z h₁ h₂ hb hz0
    have hiff : (z.1, c z.2) ∈ h.moveFamily.total ↔
        (collarShear n z.1, c z.2) ∈ h.moveFamily.total := by
      rw [hmem, hmem]
      have hwbox : z.1.2 ∈ Icc (lo (c z.2)) (hi (c z.2)) :=
        ⟨fun i ↦ (hspan z.2 i).1.trans (hb i).1.le, fun i ↦ (hb i).2.le.trans (hspan z.2 i).2⟩
      have key : ∀ w, inclLinear (n + 1) (M + 1) w = z.1 →
          (w ∈ (fun v ↦ v + F.change (v, c z.2)) ''
              {v | inclPoint (M + 1) (v, c z.2) ∈ σ.family.total} ↔
            collarPoint w ∈ (fun v ↦ v + F.change (v, c z.2)) ''
              {v | inclPoint (M + 1) (v, c z.2) ∈ σ.family.total}) := fun w hw ↦ by
        have hw0 : w.1 0 = z.1.1 0 := by rw [← hw]; simp [inclLinear]
        have hz0' : |z.1.1 0| < η := hz0
        refine mem_image_iff_collarPoint hδa.le (hmargin _) (fun u hu ↦ hsmall u _ hu)
          (g := g (c z.2)) (fun u hu hu' ↦ (hwin u _ hu hu').self_of_nhds)
          (fun u hu hu' ↦ hband u _ hu hu') (by rw [hw0]; linarith) ?_ ?_
        · rw [hw0, ← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) hz0'.le 2).trans hη₂
        · rwa [← hw] at hwbox
      constructor
      · rintro ⟨w, hwmem, hw⟩
        exact ⟨collarPoint w, (key w hw).1 hwmem, by rw [← collarShear_inclLinear, hw]⟩
      · rintro ⟨u, humem, hu⟩
        obtain ⟨⟨w, s⟩, hw⟩ := exists_inclPoint (N := M + 1) (p := ((z.1, c z.2) : Point _ _))
          fun j hj ↦ by
            have := congrArg (fun x : Bordism.Ambient (n + 1) ↦ x.1 j) hu
            simpa [inclLinear, collarShear, show j ≠ 0 by omega,
              show ¬j ≤ M by omega] using this.symm
        rw [inclPoint_eq] at hw
        have hw' : inclLinear (n + 1) (M + 1) w = z.1 := congrArg Prod.fst hw
        have hu' : u = collarPoint w := by
          have := congrArg (projLinear (n + 1) (M + 1)) hu
          rwa [← hw', collarShear_inclLinear, projLinear_inclLinear,
            projLinear_inclLinear] at this
        exact ⟨w, (key w hw').2 (hu' ▸ humem), hw'⟩
    exact ⟨fun hm ↦ h₂ (hiff.1 (hτ.mem_total z hm)), fun hm ↦ h₁ (hiff.2 (hτ.mem_total _ hm))⟩

end CobordismProgram.Collar
