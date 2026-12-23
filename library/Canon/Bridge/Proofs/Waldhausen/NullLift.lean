import Canon.Bridge.Proofs.Waldhausen.DiscSystem
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-!
# Discs in the surface with its meridian discs give discs in the surgered surface

A disc mapped into the surface together with the discs of a system, with boundary off the slabs,
is pushed into the surgered surface: read by the height through a slab, each preimage of a middle
disc has a side, and it goes to the centre of the cap on that side.

* `WaldhausenSphere.exists_disc_capped`: one disc.
* `WaldhausenSphere.DiscSystem.exists_disc_zeros`: all discs of a system.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

/-- The amount by which the model falls short of the cylinder's equation. -/
def capDrop (τ t : ℝ) : ℝ := 2 * Real.exp 1 * expNegInvGlue (1 - (t / τ) ^ 2)

/-- The model of a handle in terms of the drop of the cap. -/
theorem handleModel_eq_capDrop (τ : ℝ) (p : ℂ × ℝ) :
    handleModel τ p = 1 - ‖p.1‖ ^ 2 - capDrop τ p.2 := rfl

/-- The drop of the cap is continuous. -/
theorem continuous_capDrop (τ : ℝ) : Continuous (capDrop τ) :=
  continuous_const.mul ((expNegInvGlue.contDiff (n := 0)).continuous.comp
    (continuous_const.sub ((continuous_id.div_const τ).pow 2)))

/-- The drop of the cap is non-negative. -/
theorem capDrop_nonneg (τ t : ℝ) : 0 ≤ capDrop τ t :=
  mul_nonneg (by positivity) (expNegInvGlue.nonneg _)

/-- The drop of the cap is even in the height. -/
theorem capDrop_neg (τ t : ℝ) : capDrop τ (-t) = capDrop τ t := by
  rw [capDrop, capDrop, neg_div, neg_sq]

/-- A cap has a centre, beyond which it stays inside the cylinder. -/
theorem exists_capCentre {τ : ℝ} (hτ : 0 < τ) :
    ∃ σ ∈ Ioo 0 τ, capDrop τ σ = 1 ∧ ∀ t, σ ≤ |t| → capDrop τ t ≤ 1 := by
  have hc := continuous_capDrop τ
  have h0 : capDrop τ 0 = 2 := by
    simp [capDrop, expNegInvGlue, mul_assoc, ← Real.exp_add]
  have hbig : ∀ t, τ ≤ |t| → capDrop τ t = 0 := fun t ht => by
    have h := handleModel_of_le hτ (p := ((0 : ℂ), t)) ht
    rw [handleModel_eq_capDrop] at h
    linarith
  set K := Icc 0 τ ∩ capDrop τ ⁻¹' Ici 1
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_Ici.preimage hc)
  obtain ⟨σ, hσK, hmax⟩ := hK.exists_isMaxOn ⟨0, ⟨le_rfl, hτ.le⟩, by simp [h0]⟩
    continuous_id.continuousOn
  have hστ : σ < τ := hσK.1.2.lt_of_ne fun e => by
    have h1 : (1 : ℝ) ≤ capDrop τ σ := hσK.2
    rw [e, hbig τ (abs_of_pos hτ).ge] at h1
    linarith
  have hgt : ∀ t, σ < t → capDrop τ t < 1 := fun t ht => not_le.1 fun h1 => by
    rcases le_or_gt t τ with h2 | h2
    · exact (hmax ⟨⟨hσK.1.1.trans ht.le, h2⟩, h1⟩).not_gt ht
    · rw [hbig t (h2.le.trans (le_abs_self t))] at h1
      linarith
  have h1 : capDrop τ σ = 1 := by
    refine le_antisymm ?_ hσK.2
    have hmem : σ ∈ closure (Ioi σ) := by simp
    exact le_on_closure (f := capDrop τ) (g := fun _ => 1) (fun t ht => (hgt t ht).le)
      hc.continuousOn continuousOn_const hmem
  refine ⟨σ, ⟨hσK.1.1.lt_of_ne fun e => ?_, hστ⟩, h1, fun t ht => ?_⟩
  · rw [← e, h0] at h1
    norm_num at h1
  · rw [show capDrop τ t = capDrop τ |t| by
      rcases abs_choice t with h | h <;> simp [h, capDrop_neg]]
    rcases ht.eq_or_lt with h | h
    · exact (h ▸ h1).le
    · exact (hgt _ h).le

variable {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The band and the middle disc of a slab. -/
def spokes (τ : ℝ) : Set (ℂ × ℝ) := {p | |p.2| ≤ τ ∧ (‖p.1‖ = 1 ∨ ‖p.1‖ ≤ 1 ∧ p.2 = 0)}

/-- The caps of a slab. -/
def caps (τ : ℝ) : Set (ℂ × ℝ) := slab τ ∩ {p | handleModel τ p = 0}

/-- The spokes lie in the slab. -/
theorem spokes_subset_slab {τ : ℝ} (hτ : 0 < τ) : spokes τ ⊆ slab τ := fun p hp => by
  refine ⟨mem_closedBall_zero_iff.2 ?_, abs_le.1 hp.1⟩
  rcases hp.2 with h | h
  · linarith
  · linarith [h.1]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A disc in a set with a band and its middle disc, its boundary off the slab, gives one with the
same boundary in the set with the two caps. -/
theorem exists_disc_capped (e : OpenPartialHomeomorph (ℂ × ℝ) N) {τ : ℝ} (hτ : 0 < τ)
    (hsub : slab τ ⊆ e.source) {A : Set N} (hA : A ∩ e '' slab τ ⊆ e '' spokes τ) {F : ℂ → N}
    (hF : ContinuousOn F (closedBall 0 1))
    (hFA : MapsTo F (closedBall 0 1) (A ∪ e '' spokes τ))
    (hF1 : ∀ z, ‖z‖ = 1 → F z ∉ e '' slab τ) :
    ∃ F' : ℂ → N, ContinuousOn F' (closedBall 0 1) ∧
      MapsTo F' (closedBall 0 1) ((A \ e '' slab τ) ∪ e '' caps τ) ∧
      ∀ z, ‖z‖ = 1 → F' z = F z := by
  classical
  obtain ⟨σ, hσ, hσ1, hσle⟩ := exists_capCentre hτ
  set E := e '' slab τ
  have hEc : IsClosed E :=
    ((isCompact_slab τ).image_of_continuousOn (e.continuousOn.mono hsub)).isClosed
  have hsymm : ContinuousOn e.symm E := e.continuousOn_symm.mono fun _ ⟨p, hp, hpx⟩ =>
    hpx ▸ e.map_source (hsub hp)
  have hinv : ∀ x ∈ E, e.symm x ∈ slab τ ∧ e (e.symm x) = x := by
    rintro _ ⟨p, hp, rfl⟩
    simp [e.left_inv (hsub hp), hp]
  -- on the disc
  let B := closedBall (0 : ℂ) 1
  let f : B → N := fun z => F z
  have hfc : Continuous f := hF.domRestrict
  have hspoke : ∀ z : B, f z ∈ E → e.symm (f z) ∈ spokes τ := fun z hz => by
    obtain ⟨p, hp, hpe⟩ : f z ∈ e '' spokes τ := (hFA z.2).elim (fun h => hA ⟨h, hz⟩) id
    rw [← hpe, e.left_inv (hsub (spokes_subset_slab hτ hp))]
    exact hp
  have hband : ∀ z : B, f z ∈ frontier E → |(e.symm (f z)).2| = τ := fun z hz => by
    by_contra hne
    have hzE : f z ∈ E := hEc.frontier_subset hz
    obtain ⟨hs, hse⟩ := hinv _ hzE
    refine hz.2 (mem_interior.2 ⟨e '' (ball 0 (1 + τ) ×ˢ Ioo (-τ) τ),
      image_mono (Set.prod_mono ball_subset_closedBall Ioo_subset_Icc_self),
      e.isOpen_image_of_subset_source (isOpen_ball.prod isOpen_Ioo)
        ((Set.prod_mono ball_subset_closedBall Ioo_subset_Icc_self).trans hsub),
      e.symm (f z), ⟨mem_ball_zero_iff.2 ?_, ?_⟩, hse⟩)
    · rcases (hspoke z hzE).2 with h | h
      · linarith
      · linarith [h.1]
    · exact abs_lt.1 ((abs_le.2 hs.2).lt_of_ne hne)
  -- the height as an angle and its lift
  let θ : B → AddCircle (1 : ℝ) := fun z =>
    if f z ∈ E then ((((e.symm (f z)).2 / τ + 1) / 2 : ℝ) : AddCircle (1 : ℝ)) else 0
  have hvc : ContinuousOn (fun z => e.symm (f z)) (f ⁻¹' E) :=
    hsymm.comp hfc.continuousOn fun z hz => hz
  have hθc : Continuous θ := by
    refine continuous_if (fun z hz => ?_) ?_ continuousOn_const
    · have h' := hband z (hfc.frontier_preimage_subset E hz)
      rcases (abs_eq hτ.le).1 h' with h | h
      · rw [h, div_self hτ.ne']
        norm_num
      · rw [h, neg_div, div_self hτ.ne']
        norm_num
    · rw [show closure {z | f z ∈ E} = f ⁻¹' E from (hEc.preimage hfc).closure_eq]
      exact (AddCircle.continuous_mk' 1).comp_continuousOn
        (((hvc.snd.div_const τ).add continuousOn_const).div_const 2)
  have : ContractibleSpace B := (convex_closedBall _ _).contractibleSpace
    (nonempty_closedBall.2 zero_le_one)
  have : LocallyPathConnectedSpace B := (convex_closedBall _ _).locallyPathConnectedSpace
  let z₁ : B := ⟨1, by simp [B]⟩
  have hθ1 : ∀ z : B, ‖(z : ℂ)‖ = 1 → θ z = 0 := fun z hz => if_neg (hF1 z hz)
  obtain ⟨L, ⟨hL1, hLθ⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe 1).existsUnique_continuousMap_lifts ⟨θ, hθc⟩ z₁ (e₀ := (0 : ℝ))
      (by simp [hθ1 z₁ (by simp [z₁])])
  have hL : ∀ z, ((L z : ℝ) : AddCircle (1 : ℝ)) = θ z := fun z => congr_fun hLθ z
  have hint : ∀ z, θ z = 0 → ∃ k : ℤ, L z = k := fun z hz => by
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff 1).1 ((hL z).trans hz)
    exact ⟨k, by rw [← hk]; simp⟩
  -- it vanishes on the boundary
  have hL0 : ∀ z : B, ‖(z : ℂ)‖ = 1 → L z = 0 := fun z hz => by
    let cmap : Circle → B := fun u => ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩
    have hcm : Continuous cmap := continuous_subtype_val.subtype_mk _
    have : PreconnectedSpace Circle :=
      (Circle.exp_surjective.connectedSpace Circle.exp.continuous).toPreconnectedSpace
    by_contra hne
    obtain ⟨k, hk⟩ := hint z (hθ1 z hz)
    have hk0 : k ≠ 0 := fun e => hne (by rw [hk, e, Int.cast_zero])
    let u : Circle := ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
    have hg : Continuous fun v => L (cmap v) := L.continuous.comp hcm
    have hu : L (cmap u) = k := hk
    have h1 : L (cmap 1) = 0 := by
      rw [show cmap 1 = z₁ from Subtype.ext Circle.coe_one]
      exact hL1
    obtain ⟨v, hv⟩ : ∃ v, L (cmap v) = (if 0 < k then (1 / 2 : ℝ) else -(1 / 2)) := by
      split_ifs with hpos
      · refine intermediate_value_univ 1 u hg ⟨h1.le.trans (by norm_num), ?_⟩
        rw [hu]
        have : (1 : ℝ) ≤ k := by exact_mod_cast hpos
        linarith
      · refine intermediate_value_univ u 1 hg ⟨?_, by rw [h1]; norm_num⟩
        rw [hu]
        have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        linarith
    obtain ⟨m, hm⟩ := hint (cmap v) (hθ1 _ (Circle.norm_coe v))
    have h2 : ((2 * m : ℤ) : ℝ) = if 0 < k then (1 : ℝ) else -1 := by
      push_cast
      rw [← hm, hv]
      split_ifs <;> norm_num
    have : 2 * m = 1 ∨ 2 * m = -1 := by
      split_ifs at h2
      · exact Or.inl (by exact_mod_cast h2)
      · exact Or.inr (by exact_mod_cast h2)
    omega
  -- the lift through the slab
  have hform : ∀ z, f z ∈ E → ∃ m : ℤ, L z = ((e.symm (f z)).2 / τ + 1) / 2 + m ∧
      0 ≤ ((e.symm (f z)).2 / τ + 1) / 2 ∧ ((e.symm (f z)).2 / τ + 1) / 2 ≤ 1 := fun z hz => by
    have h := (hL z).trans (if_pos hz : θ z = _)
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 (show
      ((L z - ((e.symm (f z)).2 / τ + 1) / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 by
        rw [AddCircle.coe_sub, h, sub_self])
    obtain ⟨hlo, hhi⟩ := (hinv _ hz).1.2
    refine ⟨m, by rw [zsmul_one] at hm; linarith, ?_, ?_⟩
    · have : -1 ≤ (e.symm (f z)).2 / τ := by rw [le_div_iff₀ hτ]; linarith
      linarith
    · have : (e.symm (f z)).2 / τ ≤ 1 := by rw [div_le_one hτ]; exact hhi
      linarith
  let up : ℝ → ℝ := fun t => σ + t * (τ - σ) / τ
  let down : ℝ → ℝ := fun t => -σ + t * (τ - σ) / τ
  let cap : ℂ → ℝ → ℂ × ℝ := fun w t => (Real.sqrt (1 - capDrop τ t) • w, t)
  have hcap : ∀ w t, σ ≤ |t| → |t| ≤ τ → (‖w‖ = 1 ∨ ‖w‖ ≤ 1 ∧ |t| = σ) →
      cap w t ∈ caps τ := fun w t ht ht' hw => by
    have hD := hσle t ht
    have hn : ‖(cap w t).1‖ ^ 2 = (1 - capDrop τ t) * ‖w‖ ^ 2 := by
      simp only [cap]
      rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by linarith)]
    have hw1 : ‖w‖ ≤ 1 := hw.elim Eq.le And.left
    refine ⟨⟨mem_closedBall_zero_iff.2 ?_, abs_le.1 ht'⟩, ?_⟩
    · nlinarith [norm_nonneg (cap w t).1, capDrop_nonneg τ t, norm_nonneg w]
    · change handleModel τ (cap w t) = 0
      rw [handleModel_eq_capDrop, hn]
      show 1 - (1 - capDrop τ t) * ‖w‖ ^ 2 - capDrop τ t = 0
      rcases hw with h | ⟨-, h⟩
      · rw [h]; ring
      · have : capDrop τ t = 1 := by
          rcases (abs_eq hσ.1.le).1 h with h' | h'
          · rw [h', hσ1]
          · rw [h', capDrop_neg, hσ1]
        rw [this]; ring
  have hcapτ : ∀ (w : ℂ) t, |t| = τ → cap w t = (w, t) := fun w t ht => by
    have h := handleModel_of_le hτ (p := ((0 : ℂ), t)) ht.ge
    rw [handleModel_eq_capDrop] at h
    simp only [norm_zero] at h
    simp only [cap, show capDrop τ t = 0 by linarith, sub_zero, Real.sqrt_one, one_smul]
  have hcapσ : ∀ (w : ℂ) t, |t| = σ → cap w t = (0, t) := fun w t ht => by
    have : capDrop τ t = 1 := by
      rcases (abs_eq hσ.1.le).1 ht with h' | h'
      · rw [h', hσ1]
      · rw [h', capDrop_neg, hσ1]
    simp [cap, this]
  have hk : 0 ≤ τ - σ := (sub_pos.2 hσ.2).le
  have hup : ∀ t, 0 ≤ t → t ≤ τ → σ ≤ |up t| ∧ |up t| ≤ τ := fun t h0 h1 => by
    have h2 : 0 ≤ t * (τ - σ) / τ := by positivity
    have h3 : t * (τ - σ) / τ ≤ τ - σ := by
      rw [div_le_iff₀ hτ, mul_comm (τ - σ)]
      exact mul_le_mul_of_nonneg_right h1 hk
    rw [abs_of_nonneg (by linarith [hσ.1] : 0 ≤ up t)]
    exact ⟨by linarith, by linarith⟩
  have hdown : ∀ t, down t = -up (-t) := fun t => by simp only [up, down]; ring
  let G : B → N := fun z =>
    if 1 / 2 ≤ L z then e (0, -σ) else if L z ≤ -(1 / 2) then e (0, σ) else
      if f z ∈ E then
        (if 0 < (e.symm (f z)).2 then e (cap (e.symm (f z)).1 (up (e.symm (f z)).2))
          else e (cap (e.symm (f z)).1 (down (e.symm (f z)).2)))
      else f z
  set Pp := f ⁻¹' E ∩ {z | L z ∈ Icc (-(1 / 2) : ℝ) 0} ∩ {z | f z ∈ E ∧ 0 ≤ (e.symm (f z)).2}
  set Pm := f ⁻¹' E ∩ {z | L z ∈ Icc (0 : ℝ) (1 / 2)} ∩ {z | f z ∈ E ∧ (e.symm (f z)).2 ≤ 0}
  set P0 := closure (f ⁻¹' Eᶜ) ∩ {z | L z ∈ Icc (-(1 / 2) : ℝ) (1 / 2)}
  have hmemS : ∀ z, f z ∈ E → e.symm (f z) ∈ slab τ := fun z hz => (hinv _ hz).1
  have hGp : ∀ z ∈ Pp, G z = e (cap (e.symm (f z)).1 (up (e.symm (f z)).2)) := by
    rintro z ⟨⟨hzE, hl1, hl2⟩, -, ht⟩
    replace hzE : f z ∈ E := hzE
    obtain ⟨m, hm, hb1, hb2⟩ := hform z hzE
    simp only [G, if_neg (show ¬1 / 2 ≤ L z by linarith), if_pos hzE]
    split_ifs with h1 h2
    · have hv : ((e.symm (f z)).2 / τ + 1) / 2 = -(1 / 2) - m := by linarith
      have h2 : (1 / 2 : ℝ) ≤ ((e.symm (f z)).2 / τ + 1) / 2 := by
        have : 0 ≤ (e.symm (f z)).2 / τ := div_nonneg ht hτ.le
        linarith
      have h3 : m = -1 := by
        have a1 : (m : ℝ) ≤ -1 := by linarith
        have a2 : (-2 : ℝ) < m := by linarith
        have b1 : m ≤ -1 := by exact_mod_cast a1
        have b2 : -2 < m := by exact_mod_cast a2
        omega
      rw [h3] at hv
      push_cast at hv
      have h0 : (e.symm (f z)).2 = 0 := by
        have : (e.symm (f z)).2 / τ = 0 := by linarith
        simpa [hτ.ne'] using this
      have hu0 : up 0 = σ := by simp [up]
      rw [h0, hu0, hcapσ _ σ (abs_of_pos hσ.1)]
    · rfl
    · exact absurd (le_antisymm (not_lt.1 h2) ht) fun h0 => by
        rw [h0, zero_div, zero_add] at hm
        have a1 : (m : ℝ) < 0 := by linarith
        have a2 : (-1 : ℝ) < m := by linarith
        have b1 : m < 0 := by exact_mod_cast a1
        have b2 : -1 < m := by exact_mod_cast a2
        omega
  have hGm : ∀ z ∈ Pm, G z = e (cap (e.symm (f z)).1 (down (e.symm (f z)).2)) := by
    rintro z ⟨⟨hzE, hl1, hl2⟩, -, ht⟩
    replace hzE : f z ∈ E := hzE
    obtain ⟨m, hm, hb1, hb2⟩ := hform z hzE
    simp only [G, if_neg (show ¬L z ≤ -(1 / 2) by linarith), if_pos hzE,
      if_neg ht.not_gt]
    split_ifs with h1
    · have h2 : ((e.symm (f z)).2 / τ + 1) / 2 ≤ 1 / 2 := by
        have : (e.symm (f z)).2 / τ ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht hτ.le
        linarith
      have h3 : m = 0 := by
        have a1 : (0 : ℝ) ≤ m := by linarith
        have a2 : (m : ℝ) < 1 := by linarith
        have b1 : 0 ≤ m := by exact_mod_cast a1
        have b2 : m < 1 := by exact_mod_cast a2
        omega
      rw [h3] at hm
      push_cast at hm
      have h0 : (e.symm (f z)).2 = 0 := by
        have : (e.symm (f z)).2 / τ = 0 := by linarith
        simpa [hτ.ne'] using this
      have hd0 : down 0 = -σ := by simp [down]
      rw [h0, hd0, hcapσ _ (-σ) (by rw [abs_neg, abs_of_pos hσ.1])]
    · rfl
  have hG0 : ∀ z ∈ P0, G z = f z := by
    rintro z ⟨hz, hl1, hl2⟩
    have hLint : ∀ k : ℤ, L z = k → L z = 0 := fun k hk => by
      have a1 : (-1 : ℝ) < k := by linarith
      have a2 : (k : ℝ) < 1 := by linarith
      have b1 : -1 < k := by exact_mod_cast a1
      have b2 : k < 1 := by exact_mod_cast a2
      rw [hk, show k = 0 by omega, Int.cast_zero]
    by_cases hzE : f z ∈ E
    · have hfr : f z ∈ frontier E := by
        refine ⟨subset_closure hzE, fun hi => ?_⟩
        have hcl := (hfc.closure_preimage_subset Eᶜ hz : f z ∈ closure Eᶜ)
        rw [closure_compl] at hcl
        exact hcl hi
      have htau := hband z hfr
      obtain ⟨m, hm, hb1, hb2⟩ := hform z hzE
      have hk0 : L z = 0 := by
        rcases (abs_eq hτ.le).1 htau with h | h
        · exact hLint (1 + m) (by rw [hm, h, div_self hτ.ne']; push_cast; ring)
        · exact hLint m (by rw [hm, h, neg_div, div_self hτ.ne']; ring)
      simp only [G, hk0, if_neg (show ¬(1 / 2 : ℝ) ≤ 0 by norm_num),
        if_neg (show ¬(0 : ℝ) ≤ -(1 / 2) by norm_num), if_pos hzE]
      rcases (abs_eq hτ.le).1 htau with h | h
      · rw [if_pos (h ▸ hτ), h, show up τ = τ by simp only [up]; field_simp; ring,
          hcapτ _ τ (abs_of_pos hτ)]
        exact (congrArg e (Prod.ext rfl h.symm :
          (((e.symm (f z)).1, τ) : ℂ × ℝ) = e.symm (f z))).trans (hinv _ hzE).2
      · rw [if_neg (by linarith : ¬0 < (e.symm (f z)).2), h,
          show down (-τ) = -τ by simp only [down]; field_simp; ring,
          hcapτ _ (-τ) (by rw [abs_neg, abs_of_pos hτ])]
        exact (congrArg e (Prod.ext rfl h.symm :
          (((e.symm (f z)).1, -τ) : ℂ × ℝ) = e.symm (f z))).trans (hinv _ hzE).2
    · obtain ⟨k, hk⟩ := hint z (if_neg hzE)
      simp only [G, hLint k hk, if_neg (show ¬(1 / 2 : ℝ) ≤ 0 by norm_num),
        if_neg (show ¬(0 : ℝ) ≤ -(1 / 2) by norm_num), if_neg hzE]
  have hcover : ∀ z, 1 / 2 ≤ L z ∨ L z ≤ -(1 / 2) ∨ z ∈ Pp ∨ z ∈ Pm ∨ z ∈ P0 := fun z => by
    by_cases hhi : 1 / 2 ≤ L z
    · exact Or.inl hhi
    by_cases hlo : L z ≤ -(1 / 2)
    · exact Or.inr (Or.inl hlo)
    refine Or.inr (Or.inr ?_)
    by_cases hzE : f z ∈ E
    · obtain ⟨m, hm, hb1, hb2⟩ := hform z hzE
      rcases le_or_gt (e.symm (f z)).2 0 with ht | ht
      · refine Or.inr (Or.inl ⟨⟨hzE, ?_, (not_le.1 hhi).le⟩, hzE, ht⟩)
        have : (e.symm (f z)).2 / τ ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht hτ.le
        have a1 : (-1 : ℝ) < m := by linarith
        have b1 : -1 < m := by exact_mod_cast a1
        have c1 : (0 : ℝ) ≤ m := by exact_mod_cast (show 0 ≤ m by omega)
        linarith
      · refine Or.inl ⟨⟨hzE, (not_le.1 hlo).le, ?_⟩, hzE, ht.le⟩
        have : 0 < (e.symm (f z)).2 / τ := div_pos ht hτ
        have a1 : (m : ℝ) < 0 := by linarith
        have b1 : m < 0 := by exact_mod_cast a1
        have c1 : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
        linarith
    · exact Or.inr (Or.inr ⟨subset_closure hzE, (not_le.1 hlo).le, (not_le.1 hhi).le⟩)
  have hEp : IsClosed (f ⁻¹' E) := hEc.preimage hfc
  have hLc := L.continuous
  have hcapc : Continuous fun q : ℂ × ℝ => cap q.1 q.2 :=
    ((continuous_const.sub ((continuous_capDrop τ).comp continuous_snd)).sqrt.smul
      continuous_fst).prodMk continuous_snd
  have hPpc : IsClosed Pp := by
    refine (hEp.inter (isClosed_Icc.preimage hLc)).inter ?_
    exact hvc.snd.preimage_isClosed_of_isClosed hEp isClosed_Ici
  have hPmc : IsClosed Pm := by
    refine (hEp.inter (isClosed_Icc.preimage hLc)).inter ?_
    exact hvc.snd.preimage_isClosed_of_isClosed hEp isClosed_Iic
  have hcapS : ∀ z, f z ∈ E → ∀ t, σ ≤ |t| → |t| ≤ τ → ((e.symm (f z)).2 = 0 → |t| = σ) →
      cap (e.symm (f z)).1 t ∈ caps τ := fun z hz t h1 h2 h3 => by
    refine hcap _ _ h1 h2 ((hspoke z hz).2.imp id fun h => ⟨h.1, h3 h.2⟩)
  have hupS : ∀ z ∈ Pp, cap (e.symm (f z)).1 (up (e.symm (f z)).2) ∈ caps τ := fun z hz =>
    hcapS z hz.2.1 _ (hup _ hz.2.2 (hmemS z hz.2.1).2.2).1 (hup _ hz.2.2 (hmemS z hz.2.1).2.2).2
      fun h0 => by simp [up, h0, abs_of_pos hσ.1]
  have hdownS : ∀ z ∈ Pm, cap (e.symm (f z)).1 (down (e.symm (f z)).2) ∈ caps τ := fun z hz => by
    have h := hup (-(e.symm (f z)).2) (neg_nonneg.2 hz.2.2)
      (by linarith [(hmemS z hz.2.1).2.1])
    refine hcapS z hz.2.1 _ ?_ ?_ fun h0 => by simp [down, h0, abs_of_pos hσ.1]
    · rw [hdown, abs_neg]; exact h.1
    · rw [hdown, abs_neg]; exact h.2
  have hcapsS : caps τ ⊆ e.source := fun p hp => hsub hp.1
  have hG1 : ∀ z, 1 / 2 ≤ L z → G z = e (0, -σ) := fun z hz => if_pos hz
  have hG2 : ∀ z, L z ≤ -(1 / 2) → G z = e (0, σ) := fun z hz =>
    (if_neg (show ¬1 / 2 ≤ L z by linarith)).trans (if_pos hz)
  have hGc : Continuous G := by
    rw [← continuousOn_univ, show (univ : Set B) = {z | 1 / 2 ≤ L z} ∪ {z | L z ≤ -(1 / 2)} ∪
      Pp ∪ Pm ∪ P0 from (eq_univ_of_forall fun z => by
        simpa only [mem_union, mem_ofPred_eq, or_assoc] using hcover z).symm]
    have hc1 : IsClosed {z | 1 / 2 ≤ L z} := isClosed_le continuous_const hLc
    have hc2 : IsClosed {z | L z ≤ -(1 / 2)} := isClosed_le hLc continuous_const
    refine ((((continuousOn_const (c := e (0, -σ))).congr hG1).union_of_isClosed
      ((continuousOn_const (c := e (0, σ))).congr hG2) hc1 hc2
      ).union_of_isClosed ?_ (hc1.union hc2) hPpc).union_of_isClosed ?_
      ((hc1.union hc2).union hPpc) hPmc |>.union_of_isClosed ?_
        (((hc1.union hc2).union hPpc).union hPmc) (isClosed_closure.inter (isClosed_Icc.preimage
            hLc))
    · have hv := hvc.mono (show Pp ⊆ f ⁻¹' E from fun z hz => hz.1.1)
      refine (e.continuousOn.comp (hcapc.comp_continuousOn (hv.fst.prodMk ?_))
        fun z hz => hcapsS (hupS z hz)).congr hGp
      exact (continuous_const.add ((continuous_id.mul continuous_const).div_const _)
        ).comp_continuousOn hv.snd
    · have hv := hvc.mono (show Pm ⊆ f ⁻¹' E from fun z hz => hz.1.1)
      refine (e.continuousOn.comp (hcapc.comp_continuousOn (hv.fst.prodMk ?_))
        fun z hz => hcapsS (hdownS z hz)).congr hGm
      exact (continuous_const.add ((continuous_id.mul continuous_const).div_const _)
        ).comp_continuousOn hv.snd
    · exact hfc.continuousOn.congr hG0
  have hGmem : ∀ z, G z ∈ (A \ E) ∪ e '' caps τ := fun z => by
    rcases hcover z with hz | hz | hz | hz | hz
    · refine Or.inr ⟨_, hcap 0 (-σ) ?_ ?_ (Or.inr ⟨by simp, ?_⟩), ?_⟩
      any_goals simp [abs_of_pos hσ.1, hσ.2.le]
      simp only [G, if_pos hz, cap, smul_zero]
    · refine Or.inr ⟨_, hcap 0 σ ?_ ?_ (Or.inr ⟨by simp, ?_⟩), ?_⟩
      any_goals simp [abs_of_pos hσ.1, hσ.2.le]
      simp only [G, if_neg (show ¬1 / 2 ≤ L z by linarith), if_pos hz, cap, smul_zero]
    · exact Or.inr ⟨_, hupS z hz, (hGp z hz).symm⟩
    · exact Or.inr ⟨_, hdownS z hz, (hGm z hz).symm⟩
    · rw [hG0 z hz]
      by_cases hzE : f z ∈ E
      · have hfr : f z ∈ frontier E := by
          refine ⟨subset_closure hzE, fun hi => ?_⟩
          have hcl := (hfc.closure_preimage_subset Eᶜ hz.1 : f z ∈ closure Eᶜ)
          rw [closure_compl] at hcl
          exact hcl hi
        have htau := hband z hfr
        refine Or.inr ⟨e.symm (f z), ?_, (hinv _ hzE).2⟩
        have h := hcapS z hzE (e.symm (f z)).2 (by linarith [hσ.2]) htau.le
          fun h0 => absurd htau (by rw [h0, abs_zero]; exact hτ.ne)
        rwa [hcapτ _ _ htau] at h
      · exact Or.inl ⟨(hFA z.2).resolve_right
          fun h => hzE (image_mono (spokes_subset_slab hτ) h), hzE⟩
  refine ⟨Function.extend Subtype.val G F, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact hGc.congr fun z => (Subtype.val_injective.extend_apply G F z).symm
  · rw [show Function.extend Subtype.val G F z = G ⟨z, hz⟩ from
      Subtype.val_injective.extend_apply G F ⟨z, hz⟩]
    exact hGmem _
  · have hzB : z ∈ B := mem_closedBall_zero_iff.2 hz.le
    rw [show Function.extend Subtype.val G F z = G ⟨z, hzB⟩ from
      Subtype.val_injective.extend_apply G F ⟨z, hzB⟩]
    refine hG0 ⟨z, hzB⟩ ⟨subset_closure (hF1 z hz), ?_⟩
    show L ⟨z, hzB⟩ ∈ Icc (-(1 / 2) : ℝ) (1 / 2)
    rw [hL0 ⟨z, hzB⟩ hz]
    norm_num

namespace DiscSystem

variable {h : N → ℝ} (D : DiscSystem h)

omit [T2Space N] in
/-- The surface meets a slab in its band, which is part of the spokes. -/
theorem zeros_inter_slab_subset (i : Fin D.card) :
    {x | h x = 0} ∩ D.chart i '' slab (D.height i) ⊆ D.chart i '' spokes (D.height i) := by
  rintro _ ⟨hx, p, hp, rfl⟩
  exact mem_image_of_mem _
    ⟨abs_le.2 hp.2, Or.inl (((D.isMeridianChart i).eq_zero_iff p (D.slab_subset i hp)).1 hx)⟩

omit [T2Space N] in
/-- The middle discs are spokes. -/
theorem disc_subset_spokes (i : Fin D.card) : D.disc i ⊆ D.chart i '' spokes (D.height i) := by
  rintro _ ⟨z, hz, rfl⟩
  exact mem_image_of_mem _
    ⟨by simpa using (D.height_pos i).le, Or.inr ⟨mem_closedBall_zero_iff.1 hz, rfl⟩⟩

/-- A disc in the surface with the discs of a system, with boundary off the slabs, gives a disc
in the surgered surface with the same boundary. -/
theorem exists_disc_zeros {F : ℂ → N} (hF : ContinuousOn F (closedBall 0 1))
    (hFA : MapsTo F (closedBall 0 1) ({x | h x = 0} ∪ D.discs))
    (hF1 : ∀ z, ‖z‖ = 1 → F z ∉ D.slabs) :
    ∃ F' : ℂ → N, ContinuousOn F' (closedBall 0 1) ∧ MapsTo F' (closedBall 0 1) D.zeros ∧
      ∀ z, ‖z‖ = 1 → F' z = F z := by
  classical
  suffices ∀ s : Finset (Fin D.card), ∃ F' : ℂ → N, ContinuousOn F' (closedBall 0 1) ∧
      MapsTo F' (closedBall 0 1) (({x | h x = 0} \ D.slabs) ∪
        (⋃ i ∈ s, D.chart i '' caps (D.height i)) ∪
        ⋃ i ∈ sᶜ, D.chart i '' spokes (D.height i)) ∧
      ∀ z, ‖z‖ = 1 → F' z = F z by
    obtain ⟨F', h1, h2, h3⟩ := this Finset.univ
    refine ⟨F', h1, h2.mono_right ?_, h3⟩
    simp [zeros, caps]
  intro s
  induction s using Finset.induction with
  | empty =>
    refine ⟨F, hF, hFA.mono_right ?_, fun _ _ => rfl⟩
    rintro x (hx | hx)
    · rcases D.notMem_slabs_or x with hn | ⟨i, p, hp, rfl⟩
      · exact Or.inl (Or.inl ⟨hx, hn⟩)
      · exact Or.inr (mem_iUnion₂.2 ⟨i, by simp,
          D.zeros_inter_slab_subset i ⟨hx, mem_image_of_mem _ hp⟩⟩)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact Or.inr (mem_iUnion₂.2 ⟨i, by simp, D.disc_subset_spokes i hi⟩)
  | insert i s his ih =>
    obtain ⟨F₁, hF₁, hF₁A, hF₁b⟩ := ih
    set A := ({x | h x = 0} \ D.slabs) ∪ (⋃ j ∈ s, D.chart j '' caps (D.height j)) ∪
      ⋃ j ∈ (insert i s)ᶜ, D.chart j '' spokes (D.height j) with hAdef
    have hA : A ∩ D.chart i '' slab (D.height i) ⊆ D.chart i '' spokes (D.height i) := by
      rintro x ⟨(⟨hx, hn⟩ | hx) | hx, p, hp, rfl⟩
      · exact absurd (D.mem_slabs hp) hn
      · obtain ⟨j, hj, q, hq, he⟩ := mem_iUnion₂.1 hx
        obtain ⟨rfl, -⟩ := D.chart_eq hq.1 hp he
        exact absurd hj his
      · obtain ⟨j, hj, q, hq, he⟩ := mem_iUnion₂.1 hx
        obtain ⟨rfl, -⟩ := D.chart_eq (spokes_subset_slab (D.height_pos j) hq) hp he
        exact absurd hj (by simp)
    have hsplit : ({x | h x = 0} \ D.slabs) ∪ (⋃ j ∈ s, D.chart j '' caps (D.height j)) ∪
        (⋃ j ∈ sᶜ, D.chart j '' spokes (D.height j)) ⊆
        A ∪ D.chart i '' spokes (D.height i) := by
      rintro x (hx | hx)
      · exact Or.inl (Or.inl hx)
      · obtain ⟨j, hj, hx⟩ := mem_iUnion₂.1 hx
        by_cases hji : j = i
        · exact Or.inr (hji ▸ hx)
        · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨j, by
            simp only [Finset.mem_compl, Finset.mem_insert, not_or] at hj ⊢
            exact ⟨hji, hj⟩, hx⟩))
    obtain ⟨F', hF', hF'A, hF'b⟩ := exists_disc_capped (D.chart i) (D.height_pos i)
      (D.slab_subset i) hA hF₁ (hF₁A.mono_right hsplit) fun z hz hzs =>
        hF1 z hz (hF₁b z hz ▸ mem_iUnion.2 ⟨i, hzs⟩)
    refine ⟨F', hF', hF'A.mono_right ?_, fun z hz => (hF'b z hz).trans (hF₁b z hz)⟩
    rintro x (⟨(hx | hx) | hx, -⟩ | hx)
    · exact Or.inl (Or.inl hx)
    · obtain ⟨j, hj, hx⟩ := mem_iUnion₂.1 hx
      exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨j, Finset.mem_insert_of_mem hj, hx⟩))
    · exact Or.inr hx
    · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨i, Finset.mem_insert_self i s, hx⟩))

end DiscSystem

end WaldhausenSphere
