import Canon.Bridge.Proofs.MullerSkein.EndPush
import Canon.Bridge.Proofs.MullerSkein.Value
import Canon.Lemmas.Skein.VerticalArcHeight
import Canon.Other.Proofs.Lemmas.Manifold.ArcHomotopy

/-!
# A band over a simple arc as the lift of a crossingless link

A tangle of one band with vertical cross sections over a simple arc is isotopic to the lift of a
link with one arc, no crossing and simultaneous ends, homotopic to the arc. The power of `v` of
these heights is `0` for an arc between two points and `1` or `-1` for a loop, as the lower end is
first or second about its point.

## Main results

* `Canon.MarkedSurface.exists_link_isotopicB`: the link.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- The ends of a band with two ends are its points on the boundary. -/
lemma bandEnds_eq_inter_boundary {n m : ℕ} {X : Set S.carrier}
    {c : Fin n → ℝ × ℝ → S.carrier × ℝ} {a : Fin m → ℝ × ℝ → S.carrier × ℝ}
    (h : _root_.Skein.IsTangleParam (𝓡∂ 2) X c a) (σ : Fin m → Bool → Unit) (l : Unit) :
    _root_.Skein.bandEnds a σ l = _root_.Skein.bandSystemSet c a ∩
      ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S.carrier × ℝ) := by
  obtain ⟨⟨hc, -, -, -, hb, -⟩, -⟩ := h
  ext p
  constructor
  · rintro ⟨j, s, hs, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    · exact ⟨.inr (mem_iUnion.2 ⟨j, (0, s), ⟨by simp, hs⟩, rfl⟩),
        (hb j (0, s) ⟨by simp, hs⟩).2 (.inl rfl)⟩
    · exact ⟨.inr (mem_iUnion.2 ⟨j, (1, s), ⟨by simp, hs⟩, rfl⟩),
        (hb j (1, s) ⟨by simp, hs⟩).2 (.inr rfl)⟩
  · rintro ⟨hp, hpb⟩
    rcases hp with ⟨i, s, t, ht, rfl⟩ | hp
    · exact absurd hpb
        (((((𝓡∂ 2).prod 𝓘(ℝ, ℝ))).isInteriorPoint_iff_not_isBoundaryPoint _).1
          (hc.2.2.2.2 i s t ht))
    · obtain ⟨j, ⟨t, s⟩, hq, rfl⟩ := mem_iUnion.1 hp
      rcases (hb j _ hq).1 hpb with h | h <;> simp only at h <;> subst h
      · exact ⟨j, s, hq.2, .inl ⟨Subsingleton.elim _ _, rfl⟩⟩
      · exact ⟨j, s, hq.2, .inr ⟨Subsingleton.elim _ _, rfl⟩⟩

/-- Vectors on one line make no positive frame at a point of a box. -/
lemma BoundaryBox.not_isPositiveFrame_smul {p : S.carrier} (B : BoundaryBox S p) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : ¬IsPositiveFrame p (c • v) v := by
  rw [B.isPositiveFrame_iff p B.mem_nbhd, map_smul]
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring_nf
  exact lt_irrefl 0

/-- A band with vertical cross sections over a simple arc, whose end `lo` lies below the other
end in the box where they share a point, is isotopic to the lift of a crossingless arc with
simultaneous ends which is arc homotopic to it, at heights with the same end heights. -/
theorem exists_link_isotopicB (hS : S.BoundaryMarked) (B : ∀ p : S.marked, BoundaryBox S p.1)
    (hB : Pairwise fun p q : S.marked => Disjoint (B p).nbhd (B q).nbhd)
    (A : _root_.Skein.MarkedTangle (𝓡∂ 2) (S.marked : Set S.carrier))
    {a : ℝ × ℝ → S.carrier × ℝ} {γ : ℝ → S.carrier}
    (hpar : _root_.Skein.IsTangleParam (𝓡∂ 2) (S.marked : Set S.carrier)
      (fun i : Fin 0 => i.elim0) fun _ : Fin 1 => a)
    (hA : A.1.1 = _root_.Skein.bandSystemSet (fun i : Fin 0 => i.elim0) fun _ : Fin 1 => a)
    (hv : ∀ q ∈ _root_.Skein.bandRect, (a q).1 = γ q.1) (hinj : InjOn γ (Ioo 0 1))
    (hmk : ∀ b, γ (endParam b) ∈ S.marked)
    (g : ∀ b, (B ⟨_, hmk b⟩).EndGerm fun τ => γ (fromEndTime b τ)) (lo : Bool)
    (hord : γ 0 = γ 1 → ∀ᶠ r in 𝓝[>] 0, (g lo).G r < (g (!lo)).G r) :
    ∃ (L : Link S) (h : Fin L.numCurves → ℝ → ℝ) (r : ℝ) (H : IsLiftHeight L h r),
      A.IsotopicB (liftTangle hS H) ∧
      L.numCurves = 1 ∧ L.IsCrossingless ∧
      (∀ j, L.isArc j = true ∧ (L.curve j 0 = L.curve j 1 → L.height j 0 = L.height j 1)) ∧
      (∀ j, IsArcHomotopic (L.curve j) γ) ∧
      (γ 0 ≠ γ 1 → liftExponent L h = 0) ∧
      (γ 0 = γ 1 → (a (0, 0)).2 ≠ (a (1, 0)).2 ∧ liftExponent L h =
        if (a (endParam lo, 0)).2 < (a (endParam (!lo), 0)).2 then 1 else -1) := by
  classical
  have hrect0 : ∀ t ∈ Icc (0 : ℝ) 1, (t, (0 : ℝ)) ∈ _root_.Skein.bandRect := fun t ht =>
    ⟨ht, by simp⟩
  obtain ⟨hγ₀, hv₀, hζ, hpos, hdist⟩ := hpar.curve_height fun q hq =>
    (hv q hq).trans (hv (q.1, 0) (hrect0 _ hq.1)).symm
  have hEq : EqOn γ (fun t => (a (t, 0)).1) (Icc 0 1) := fun t ht => (hv _ (hrect0 t ht)).symm
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1) := hγ₀.congr hEq
  have hvel : ∀ t ∈ Icc (0 : ℝ) 1, curveVelocityWithin S true γ t ≠ 0 := fun t ht h0 => by
    refine hv₀ t ht (ContinuousLinearMap.ext_ring ?_)
    rw [← mfderivWithin_congr_of_mem hEq ht]
    exact h0
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S.boundary ↔ t = 0 ∨ t = 1 := fun t ht => by
    have h := hpar.1.2.2.2.2.1 0 (t, 0) (hrect0 t ht)
    rw [ModelWithCorners.boundary_of_boundaryless_right] at h
    rw [← hv _ (hrect0 t ht)]
    exact ⟨fun hb => h.1 ⟨hb, mem_univ _⟩, fun he => (h.2 he).1⟩
  obtain ⟨Γ, hΓ, hΓv, hΓb, hΓi, hΓe, hΓ0, hΓt, hΓf⟩ :=
    exists_pushed hS B hB hγ hvel hinj hbd hmk g lo hord
  -- heights
  set h : ℝ → ℝ := fun t => (a (t, 0)).2
  have hh : ContDiffOn ℝ ∞ h (Icc 0 1) :=
    hζ.comp (contDiff_id.prodMk contDiff_const).contDiffOn hrect0
  have hne : γ 0 = γ 1 → ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1,
      (a (0, s)).2 ≠ (a (1, s')).2 := fun e => hdist <| by
    show connectedComponentIn _ ((fun t => (a (t, 0)).1) (0 : ℝ)) =
      connectedComponentIn _ ((fun t => (a (t, 0)).1) (1 : ℝ))
    rw [← hEq (left_mem_Icc.2 zero_le_one), ← hEq (right_mem_Icc.2 zero_le_one), e]
  obtain ⟨r, hr, hgap⟩ : ∃ r > 0, γ 0 = γ 1 → 2 * r < |h 0 - h 1| := by
    by_cases e : γ 0 = γ 1
    · have := abs_pos.2 (sub_ne_zero.2 (hne e 0 (by simp) 0 (by simp)))
      exact ⟨|h 0 - h 1| / 3, by positivity, fun _ => by linarith⟩
    · exact ⟨1, one_pos, fun h' => absurd h' e⟩
  set ζ : ℝ → ℝ × ℝ → ℝ := fun u q => (1 - u) * (a q).2 + u * (h q.1 + r * q.2)
  have hζ1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => h q.1 + r * q.2) _root_.Skein.bandRect :=
    (hh.comp contDiff_fst.contDiffOn _root_.Skein.bandRect_subset_fst).add
      (contDiff_const.mul contDiff_snd).contDiffOn
  have hrectu : UniqueDiffOn ℝ _root_.Skein.bandRect :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
  have hζu : ∀ u, ContDiffOn ℝ ∞ (ζ u) _root_.Skein.bandRect := fun u =>
    (contDiffOn_const.mul hζ).add (contDiffOn_const.mul hζ1)
  have hposu : ∀ u ∈ Icc (0 : ℝ) 1, ∀ q ∈ _root_.Skein.bandRect,
      0 < fderivWithin ℝ (ζ u) _root_.Skein.bandRect q (0, 1) := by
    intro u hu q hq
    have h2 : HasFDerivWithinAt (fun q : ℝ × ℝ => h q.1 + r * q.2)
        ((fderivWithin ℝ h (Icc 0 1) q.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
          r • ContinuousLinearMap.snd ℝ ℝ ℝ) _root_.Skein.bandRect q :=
      ((hh.differentiableOn (by simp) q.1 hq.1).hasFDerivWithinAt.comp q hasFDerivWithinAt_fst
        _root_.Skein.bandRect_subset_fst).add (hasFDerivWithinAt_snd.const_mul r)
    have h1 := ((hζ.differentiableOn (by simp) q hq).hasFDerivWithinAt.const_mul (1 - u)).add
      (h2.const_mul u)
    rw [show ζ u = (fun y => (1 - u) * (a y).2) + fun y => u * (h y.1 + r * y.2) from rfl,
      h1.fderivWithin (hrectu q hq)]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      map_zero, zero_add, smul_eq_mul, mul_one]
    rcases hu.1.eq_or_lt with rfl | hu0
    · simpa using hpos q hq
    · have := mul_nonneg (sub_nonneg.2 hu.2) (hpos q hq).le
      have := mul_pos hu0 hr
      linarith
  have hend : ∀ u ∈ Icc (0 : ℝ) 1, γ 0 = γ 1 →
      ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1,
      ζ u (0, s) ≠ ζ u (1, s') := by
    intro u hu e s hs s' hs'
    set d : ℝ × ℝ → ℝ := fun x => (a (0, x.1)).2 - (a (1, x.2)).2
    have hd : ContinuousOn d (Icc (-1) 1 ×ˢ Icc (-1) 1) :=
      (hζ.continuousOn.comp ((continuous_const.prodMk continuous_fst).continuousOn)
        fun x hx => ⟨by simp, hx.1⟩).sub
      (hζ.continuousOn.comp ((continuous_const.prodMk continuous_snd).continuousOn)
        fun x hx => ⟨by simp, hx.2⟩)
    have hsign : 0 < d (s, s') * d (0, 0) := by
      by_contra hle
      have hx : (s, s') ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1) 1 := ⟨hs, hs'⟩
      have h00 : ((0 : ℝ), (0 : ℝ)) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1) 1 := by simp
      have hC := ((convex_Icc (-1 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).isPreconnected
      obtain ⟨x, hx', hx0⟩ : ∃ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1) 1, d x = 0 := by
        rcases mul_nonpos_iff.1 (not_lt.1 hle) with ⟨p, q⟩ | ⟨p, q⟩
        · exact hC.intermediate_value h00 hx hd ⟨q, p⟩
        · exact hC.intermediate_value hx h00 hd ⟨p, q⟩
      exact hne e x.1 hx'.1 x.2 hx'.2 (sub_eq_zero.1 hx0)
    have hgap' := hgap e
    have hσ : |r * s - r * s'| ≤ 2 * r := by
      rw [← mul_sub, abs_mul, abs_of_pos hr, mul_comm 2 r]
      exact mul_le_mul_of_nonneg_left
        (abs_le.2 ⟨by linarith [hs.1, hs'.2], by linarith [hs.2, hs'.1]⟩) hr.le
    have hh0 : 0 < (h 0 + r * s - (h 1 + r * s')) * d (0, 0) := by
      show 0 < _ * (h 0 - h 1)
      rw [abs_le] at hσ
      rcases lt_abs.1 hgap' with hlt | hlt
      · exact mul_pos (by linarith) (by linarith)
      · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    intro eq
    have hzero : ((1 - u) * d (s, s') + u * (h 0 + r * s - (h 1 + r * s'))) * d (0, 0) = 0 := by
      have : (1 - u) * d (s, s') + u * (h 0 + r * s - (h 1 + r * s')) = 0 := by
        simp only [d, ζ] at eq ⊢
        linarith
      rw [this, zero_mul]
    rcases hu.1.eq_or_lt with rfl | hu0
    · simp only [sub_zero, one_mul, zero_mul, add_zero] at hzero
      linarith
    · nlinarith [mul_pos hu0 hh0, mul_nonneg (sub_nonneg.2 hu.2) hsign.le]
  -- the link
  have hmid : ∀ u, ∀ t ∈ Ioo (0 : ℝ) 1, Γ u t ∉ S.boundary := fun u t ht hb => by
    rcases (hΓb u t (Ioo_subset_Icc_self ht)).1 hb with h | h <;> linarith [ht.1, ht.2]
  have hmid' : ∀ t ∈ Ioo (0 : ℝ) 1, Γ 1 t ∉ S.boundary := hmid 1
  have hsimple : ∀ s ∈ innerDomain true, ∀ t ∈ innerDomain true, Γ 1 s = Γ 1 t →
      ∃ k : ℤ, t = s + k := fun s hs t ht e => ⟨0, by simp [hΓi 1 hs ht e]⟩
  let L : Link S :=
    { numCurves := 1
      isArc := fun _ => true
      curve := fun _ => Γ 1
      isTransverse := ⟨fun _ hh' => absurd hh' (by simp),
        fun _ => hΓ.comp (contMDiff_iff_contDiff.2
          (contDiff_const.prodMk contDiff_id)).contMDiffOn fun t ht => ⟨mem_univ _, ht⟩,
        fun _ t ht => hΓv 1 t ht,
        fun _ _ b => ⟨show Γ 1 (endParam b) ∈ S.marked by rw [hΓe]; exact hmk b,
          fun _ => hΓt b⟩,
        fun _ t ht => ⟨((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 (hmid' t ht),
          fun hm => hmid' t ht (hS hm)⟩,
        fun i j s hs t ht e hne' =>
          absurd ⟨Subsingleton.elim i j, hsimple s hs t ht e⟩ hne',
        fun i j _ s hs t ht _ _ e _ => .inl ⟨Subsingleton.elim i j, hsimple s hs t ht e⟩,
        fun i j _ _ b b' e hne' ρ _ hv' => ?_⟩
      height := fun _ _ => 0
      continuous_height := fun _ => continuous_const
      periodic_height := fun _ hh' => absurd hh' (by simp)
      height_ne := fun i j s hs t ht e hne' =>
        absurd ⟨Subsingleton.elim i j, hsimple s hs t ht e⟩ hne' }
  rotate_left
  · have hbb : b' = !b := by
      cases b <;> cases b' <;> first | rfl | exact absurd ⟨Subsingleton.elim i j, rfl⟩ hne'
    subst hbb
    change Γ 1 _ = Γ 1 _ at e
    rw [hΓe, hΓe] at e
    have hloop : γ 0 = γ 1 := by cases b <;> simp [endParam] at e <;> simp [e]
    have hp := hΓf hloop
    have e0 : γ 0 = γ (endParam lo) := by cases lo <;> simp [endParam, hloop]
    rw [e0] at hp
    rcases eq_or_ne b lo with rfl | hb
    · rw [hv'] at hp
      exact (B ⟨_, hmk b⟩).not_isPositiveFrame_smul ρ _ hp
    · obtain rfl : b = !lo := by cases b <;> cases lo <;> simp at hb ⊢
      dsimp only at hv'
      rw [Bool.not_not] at hv'
      refine (B ⟨_, hmk lo⟩).not_isPositiveFrame_smul ρ⁻¹ (endVelocity S (Γ 1) (!lo)) ?_
      rwa [show endVelocity S (Γ 1) lo = ρ⁻¹ • endVelocity S (Γ 1) (!lo) by
        rw [hv', smul_smul, inv_mul_cancel₀ (ne_of_gt (by assumption)), one_smul]] at hp
  have hfalse : ∀ {i j : Fin L.numCurves} {s t : ℝ}, s ∈ innerDomain (L.isArc i) →
      t ∈ innerDomain (L.isArc j) → L.curve i s = L.curve j t →
      ¬(i = j ∧ ∃ k : ℤ, t = s + k) → False := fun {i j s t} hs ht e hne' =>
    hne' ⟨Subsingleton.elim (α := Fin 1) i j, hsimple s hs t ht e⟩
  have hopp : ∀ {i j : Fin L.numCurves} {b b' : Bool},
      L.curve i (endParam b) = L.curve j (endParam b') → ¬(i = j ∧ b = b') →
      b' = !b ∧ γ 0 = γ 1 := by
    intro i j b b' e hne'
    have hbb : b' = !b := by
      cases b <;> cases b' <;>
        first | rfl | exact absurd ⟨Subsingleton.elim (α := Fin 1) i j, rfl⟩ hne'
    subst hbb
    change Γ 1 _ = Γ 1 _ at e
    rw [hΓe, hΓe] at e
    exact ⟨rfl, by cases b <;> simp [endParam] at e <;> simp [e]⟩
  have H : IsLiftHeight L (fun _ => h) r :=
    { contDiffOn := fun _ => hh
      periodic := fun _ hh' => absurd hh' (by simp [L])
      crossing := fun i j s hs t ht e hne' => (hfalse hs ht e hne').elim
      end_ne := fun i _ b j _ b' e hne' => by
        obtain ⟨rfl, hloop⟩ := hopp e hne'
        have := hne hloop 0 (by simp) 0 (by simp)
        cases b <;> simp only [endParam, Bool.not_false, Bool.not_true, cond_true, cond_false]
        exacts [this, this.symm]
      width_pos := hr
      crossing_gap := fun i j s hs t ht e hne' => (hfalse hs ht e hne').elim
      end_gap := fun i _ b j _ b' e hne' => by
        obtain ⟨rfl, hloop⟩ := hopp e hne'
        have := hgap hloop
        cases b <;> simp only [endParam, Bool.not_false, Bool.not_true, cond_true, cond_false]
        exacts [this, abs_sub_comm (h 0) (h 1) ▸ this] }
  refine ⟨L, fun _ => h, r, H, ?_, rfl,
    fun i j s hs t ht e => ⟨Subsingleton.elim (α := Fin 1) i j, hsimple s hs t ht e⟩,
    fun _ => ⟨rfl, fun _ => rfl⟩, fun _ => ?_, fun hdiff => ?_,
    fun hloop => ⟨hne hloop 0 (by simp) 0 (by simp), ?_⟩⟩
  · -- the isotopy
    have hsm : _root_.Skein.IsSmoothBandDeformation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (fun _ : ℝ => fun i : Fin 0 => (i.elim0 : ℝ × ℝ → S.carrier × ℝ))
        (fun u => fun _ : Fin 1 => fun q => (Γ u q.1, ζ u q)) := by
      refine ⟨fun i => i.elim0, fun _ => ?_⟩
      have h₁ : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ × ℝ => ζ x.1 x.2)
          (univ ×ˢ _root_.Skein.bandRect) :=
        ((contDiffOn_const.sub contDiffOn_fst).mul (hζ.comp contDiff_snd.contDiffOn
          fun x hx => hx.2)).add
          (contDiffOn_fst.mul (hζ1.comp contDiff_snd.contDiffOn fun x hx => hx.2))
      exact (hΓ.comp (contMDiff_iff_contDiff.2 (contDiff_fst.prodMk
        (contDiff_fst.comp contDiff_snd))).contMDiffOn
          fun x hx => ⟨mem_univ _, hx.2.1⟩).prodMk (contMDiffOn_iff_contDiffOn.2 h₁)
    have hparu : ∀ u ∈ Icc (0 : ℝ) 1, _root_.Skein.IsTangleParam (𝓡∂ 2)
        (S.marked : Set S.carrier) (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → S.carrier × ℝ))
        (fun _ : Fin 1 => fun q => (Γ u q.1, ζ u q)) := fun u hu => by
      refine _root_.Skein.isTangleParam_curve_height _
        (hΓ.comp (contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id)).contMDiffOn
          fun t ht => ⟨mem_univ _, ht⟩)
        (fun t ht h0 => hΓv u t ht (congrArg (fun f => f (1 : ℝ)) h0))
        (hζu u) (hposu u hu) (hΓi u) (hΓb u)
        ⟨by rw [show Γ u 0 = γ 0 from hΓe u false]; exact hmk false,
          by rw [show Γ u 1 = γ 1 from hΓe u true]; exact hmk true⟩ fun hc => hend u hu ?_
      rw [show Γ u 0 = γ 0 from hΓe u false, show Γ u 1 = γ 1 from hΓe u true] at hc
      by_contra hne'
      exact IsPreconnected.infinite_of_nontrivial isPreconnected_connectedComponentIn
        ⟨_, hc ▸ mem_connectedComponentIn (F := (S.marked : Set S.carrier)) (hmk false), _,
          mem_connectedComponentIn (F := (S.marked : Set S.carrier)) (hmk true), hne'⟩
        (S.marked.finite_toSet.subset (connectedComponentIn_subset _ _))
    have hA0 : A.1.1 = _root_.Skein.bandSystemSet (fun i : Fin 0 => i.elim0)
        fun _ : Fin 1 => fun q => (Γ 0 q.1, ζ 0 q) := by
      rw [hA, _root_.Skein.bandSystemSet_fin_zero_one, _root_.Skein.bandSystemSet_fin_zero_one]
      exact image_congr fun q hq => Prod.ext (by rw [hv q hq, hΓ0 _ hq.1]) (by simp [ζ])
    obtain ⟨_, _, cA, aA, σA, hpA, hBA, hEA⟩ := A.2
    refine ⟨0, 1, _, _, fun _ _ => (), hsm, hparu, Prod.ext hA0 (funext fun l => ?_), ?_⟩
    · dsimp only
      rw [hEA, bandEnds_eq_inter_boundary hpA,
        bandEnds_eq_inter_boundary (hparu 0 (left_mem_Icc.2 zero_le_one)), ← hBA, hA0]
    · have hset : (liftTangle hS H).1.1 = _root_.Skein.bandSystemSet (fun i : Fin 0 => i.elim0)
          fun _ : Fin 1 => fun q => (Γ 1 q.1, ζ 1 q) := by
        ext x
        rw [mem_liftTangle_iff, _root_.Skein.bandSystemSet_fin_zero_one]
        constructor
        · rintro ⟨i, t, ht, s, hs, rfl⟩
          exact ⟨(t, s), ⟨ht, hs⟩, by simp [liftBand, _root_.Skein.verticalBand, ζ, L]⟩
        · rintro ⟨⟨t, s⟩, hq, rfl⟩
          exact ⟨(0 : Fin 1), t, hq.1, s, hq.2,
            by simp [liftBand, _root_.Skein.verticalBand, ζ, L]⟩
      obtain ⟨_, _, cL, aL, σL, hpL, hBL, hEL⟩ := (liftTangle hS H).2
      refine Prod.ext hset (funext fun l => ?_)
      dsimp only
      rw [hEL, bandEnds_eq_inter_boundary hpL,
        bandEnds_eq_inter_boundary (hparu 1 (right_mem_Icc.2 zero_le_one)), ← hBL, hset]
  · -- the homotopy
    refine ⟨fun x => Γ (1 - x.1) x.2, hΓ.continuousOn.comp
      ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
      fun x hx => ⟨mem_univ _, hx.2⟩, fun t _ => by simp [L],
      fun t ht => by simp [hΓ0 t ht], fun s _ => ⟨?_, ?_⟩,
      fun s _ t ht hm => hmid _ t ht (hS hm)⟩
    · exact (hΓe _ false).trans (hΓe 1 false).symm
    · exact (hΓe _ true).trans (hΓe 1 true).symm
  · -- different points
    have hno : ∀ x y : L.ends, L.endPoint x = L.endPoint y →
        ¬IsPositiveFrame (L.endPoint x) (L.endVec x) (L.endVec y) := by
      rintro ⟨⟨i, b⟩, hi⟩ ⟨⟨j, b'⟩, hj⟩ e
      by_cases hbb : b = b'
      · subst hbb
        obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
        intro hf
        refine (B ⟨_, hmk b⟩).not_isPositiveFrame_smul 1 (endVelocity S (Γ 1) b) ?_
        rw [one_smul]
        have := hΓe 1 b
        simpa [CurveDiagram.endPoint, CurveDiagram.endVec, L, this] using hf
      · exact absurd (hopp e fun h' => hbb h'.2).2 hdiff
    have htw : L.endpointTwist = 0 := by
      rw [Link.endpointTwist_eq_sum]
      exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
        simp [Link.endHeight, L]
    have hn : L.numEndPairs = 0 := Finset.card_eq_zero.2 <|
      Finset.filter_eq_empty_iff.2 fun q _ hq => hno q.1 q.2 hq.1 hq.2
    have hi : L.inversions (fun _ => h) = ∅ := Finset.eq_empty_of_forall_notMem fun q hq =>
      hno q.1 q.2 (Link.mem_inversions.1 hq).1.1 (Link.mem_inversions.1 hq).1.2
    simp [liftExponent, htw, hn, hi]
  · -- one point
    let E : Bool → L.ends := fun b =>
      ⟨((0 : Fin 1), b), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
    have hE : ∀ x : L.ends, x = E x.1.2 := fun x =>
      Subtype.ext (Prod.ext (Subsingleton.elim (α := Fin 1) _ _) rfl)
    have hp : ∀ b, L.endPoint (E b) = γ 0 := fun b => (hΓe 1 b).trans <| by
      cases b <;> simp [endParam, hloop]
    have hf : IsPositiveFrame (L.endPoint (E lo)) (L.endVec (E lo)) (L.endVec (E (!lo))) := by
      rw [hp]
      exact hΓf hloop
    have honly : ∀ x y : L.ends, L.endPoint x = L.endPoint y ∧
        IsPositiveFrame (L.endPoint x) (L.endVec x) (L.endVec y) ↔ x = E lo ∧ y = E (!lo) := by
      refine fun x y => ⟨fun ⟨e, hxy⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
      · have hne' : x ≠ y := fun e' => by
          subst e'
          refine (B ⟨_, hmk x.1.2⟩).not_isPositiveFrame_smul 1 (L.endVec x) ?_
          rw [one_smul]
          have := hΓe 1 x.1.2
          simpa [CurveDiagram.endPoint, L, this] using hxy
        have hb : y.1.2 = !x.1.2 := by
          have : x.1.2 ≠ y.1.2 := fun e' => hne' (by rw [hE x, hE y, e'])
          revert this
          cases x.1.2 <;> cases y.1.2 <;> simp
        rcases eq_or_ne x.1.2 lo with hx | hx
        · exact ⟨by rw [hE x, hx], by rw [hE y, hb, hx]⟩
        · have hx' : x.1.2 = !lo := by revert hx; cases x.1.2 <;> cases lo <;> simp
          rw [hE x, hE y, hb, hx', Bool.not_not, hp] at hxy
          exact absurd hxy ((CurveDiagram.frame_iff_not hS (a := E lo) (b := E (!lo))
            ((hp _).trans (hp _).symm) (fun e' => by
              have := congrArg (fun z : L.ends => z.1.2) e'
              simp [E] at this)).1 hf |> fun h' => by rwa [hp] at h')
      · rw [h1, h2]
        exact ⟨(hp _).trans (hp _).symm, hf⟩
    have htw : L.endpointTwist = 0 := by
      rw [Link.endpointTwist_eq_sum]
      exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
        simp [Link.endHeight, L]
    have hn : L.numEndPairs = 1 := Finset.card_eq_one.2 ⟨(E lo, E (!lo)), Finset.ext fun q => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [honly, Prod.ext_iff]⟩
    have hi : (L.inversions (fun _ => h)).card =
        if h (endParam lo) < h (endParam (!lo)) then 1 else 0 := by
      split_ifs with hlt
      · refine Finset.card_eq_one.2 ⟨(E lo, E (!lo)), Finset.ext fun ⟨x, y⟩ => ?_⟩
        rw [Link.mem_inversions, honly, Finset.mem_singleton, Prod.ext_iff]
        exact ⟨fun h' => h'.1,
          fun h' => ⟨h', by dsimp only at h' ⊢; rw [h'.1, h'.2]; exact hlt⟩⟩
      · refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun ⟨x, y⟩ hq => hlt ?_)
        rw [Link.mem_inversions, honly] at hq
        obtain ⟨⟨rfl, rfl⟩, hlt'⟩ := hq
        exact hlt'
    simp only [liftExponent, htw, hn, hi, h]
    split_ifs <;> norm_num

end Canon.MarkedSurface
