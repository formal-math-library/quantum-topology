/-
A disk that winds zero times about the divisor of a point can be moved off it.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DivisorSweep
import Canon.Lemmas.FloerAnalysis.CLS.MultiplicityExistence
import Canon.Lemmas.FloerAnalysis.CLS.TubePaths

/-!
# Moving a disk off a divisor

Let a disk in a symmetric product of a connected surface, with at least two entries, have its
boundary off the divisor of the point `p` and wind zero times about it.  Then it is homotopic
relative to the circle to a disk that misses the divisor altogether: make it transverse, squeeze
an inner disc that holds all the crossings into a tube about the divisor, and there replace the
coordinate of the near point, which does not wind along the inner circle, by a function without
zeros.

## Main results

* `FloerAnalysis.HasWindingAt.of_homotopicRel`: the winding is that of every disk homotopic
  relative to the circle.
* `FloerAnalysis.exists_homotopicRel_avoid`: the push off the divisor.
-/

noncomputable section

namespace FloerAnalysis

open Set Metric Filter HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.DivisorLift
open DivisorAvoid
open SymmetricProductSpace (points mem_points_mk)
open scoped unitInterval Topology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ} {p : S}
  {u v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- Disks homotopic relative to the circle, with boundary off the divisor, wind equally often. -/
theorem HasWindingAt.of_homotopicRel {n : ℤ} (h : u.HomotopicRel v {z | ‖(z : ℂ)‖ = 1})
    (hu : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → p ∉ points (u z))
    (hn : HasWindingAt p u n) : HasWindingAt p v n := by
  obtain ⟨H⟩ := h
  set F : ℝ × ℂ → SymmetricProductSpace S d :=
    fun q => diskExtension (H.curry (projIcc (0 : ℝ) 1 zero_le_one q.1)) q.2 with hF
  have hFeq : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1, ∀ hz : q.2 ∈ closedBall (0 : ℂ) 1,
      F q = H (projIcc (0 : ℝ) 1 zero_le_one q.1, ⟨q.2, hz⟩) := fun q _ hz => by
    simp only [hF, diskExtension, dif_pos hz]
    rfl
  refine (HasDiscWinding.of_homotopy SymmetricProductSpace.isQuotientMap_mk mk_fibres (F := F)
    ?_ (fun s hs z hz P hP k hk => ?_) (hn.congr fun z hz => ?_)).congr fun z hz => ?_
  · rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr (f := fun q : ↥(Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1) =>
      H (projIcc (0 : ℝ) 1 zero_le_one q.1.1, ⟨q.1.2, q.2.2⟩)) (by fun_prop)
      fun q => (hFeq q.1 q.2 q.2.2).symm
  · have hz' : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    have hmem : p ∈ points (H (projIcc (0 : ℝ) 1 zero_le_one s, ⟨z, hz'⟩)) := by
      rw [← hFeq (s, z) ⟨hs, hz'⟩ hz', ← hP]
      exact mem_points_mk.2 ⟨k, hk⟩
    rw [H.eq_fst _ (show ‖z‖ = 1 from hz1)] at hmem
    exact hu ⟨z, hz'⟩ hz1 hmem
  · rw [hFeq (0, z) ⟨left_mem_Icc.2 zero_le_one, hz⟩ hz, projIcc_left, diskExtension, dif_pos hz]
    exact (H.apply_zero _).symm
  · rw [hFeq (1, z) ⟨right_mem_Icc.2 zero_le_one, hz⟩ hz, projIcc_right, diskExtension,
      dif_pos hz]
    exact H.apply_one _

variable [Nonempty S]

/-- The push off the divisor, given that paths off the divisor with ends in the small tubes can
be pushed into them. -/
theorem exists_homotopicRel_avoid_of_canPush
    (hpush : ∀ ρ, 0 < ρ → ρ < radius p →
      CanPush {s : SymmetricProductSpace S d | p ∈ points s} (tube p ρ))
    (hu : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → p ∉ points (u z))
    (hw : HasWindingAt p u 0) :
    ∃ v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
      u.HomotopicRel v {z | ‖(z : ℂ)‖ = 1} ∧ ∀ z, p ∉ points (v z) := by
  classical
  obtain ⟨v₀, hv₀, -, Z, sgn, hZ, hcross, -⟩ := CLS.exists_homotopicRel_hasMultiplicity u hu
  have hZ' : ∀ z : closedBall (0 : ℂ) 1, p ∈ points (v₀ z) → (z : ℂ) ∈ Z := fun z hz => by
    refine (hZ z z.2).1 ?_
    obtain ⟨P, hP⟩ := SymmetricProductSpace.mk_surjective (v₀ z)
    rw [← hP, mem_points_mk] at hz
    exact ⟨P, hP.trans (CLS.diskExtension_apply v₀ z).symm, hz⟩
  -- the radius of the tube
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ z ∈ Z, diskExtension v₀ z ∈ tube p ρ := by
    rw [Finset.eventually_all]
    intro z hz
    obtain ⟨-, hone, -⟩ := hcross z hz
    obtain ⟨P, hP⟩ := SymmetricProductSpace.mk_surjective (diskExtension v₀ z)
    rw [← hP]
    exact eventually_mem_tube (hone P hP)
  obtain ⟨ρ, hρZ, hρlt, hρ0⟩ := (hev.and (((eventually_lt_nhds (radius_pos p)).filter_mono
    nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  replace hρ0 : 0 < ρ := hρ0
  -- the crossings on the axis, and the squeeze
  obtain ⟨φ, T, hφfix, hT1, hφ⟩ := exists_motion_onto_axis fun z hz => (hcross z hz).1
  by_cases hnone : ∀ z, p ∉ points ((v₀.comp φ) z)
  · exact ⟨v₀.comp φ, hv₀.trans (homotopicRel_comp v₀ φ hφfix), hnone⟩
  push Not at hnone
  obtain ⟨v₁, R, hv₁, hR0, hR1, hv₁R⟩ := exists_squeeze (A := {s | p ∈ points s})
    (isOpen_tube hρlt.le) (hpush ρ hρ0 hρlt) (v₀.comp φ) hT1 (fun z hz => by
      have h := hZ' _ hz
      refine ⟨(hφ z h).1, (hφ z h).2, ?_⟩
      rw [ContinuousMap.comp_apply, ← CLS.diskExtension_apply v₀]
      exact hρZ _ h) hnone
  have huv₁ : u.HomotopicRel v₁ {z | ‖(z : ℂ)‖ = 1} :=
    (hv₀.trans (homotopicRel_comp v₀ φ hφfix)).trans hv₁
  -- the coordinate does not wind on the inner circle
  set f : ℂ → SymmetricProductSpace S d := fun z => diskExtension v₁ ((R : ℂ) * z) with hf
  have hsc : ∀ s ∈ Icc R 1, MapsTo (fun z : ℂ => (s : ℂ) * z) (closedBall 0 1)
      (closedBall 0 1) := fun s hs z hz => by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hR0.trans_le hs.1)]
    exact mul_le_one₀ hs.2 (norm_nonneg z) (mem_closedBall_zero_iff.1 hz)
  have hscR := hsc R (left_mem_Icc.2 hR1.le)
  have hfc : ContinuousOn f (closedBall 0 1) :=
    (MultiplicityUnique.continuousOn_diskExtension v₁).comp (by fun_prop) hscR
  have hftube : MapsTo f (closedBall 0 1) (tube p ρ) := fun z hz => by
    show diskExtension v₁ _ ∈ tube p ρ
    rw [show (R : ℂ) * z = ((⟨_, hscR hz⟩ : closedBall (0 : ℂ) 1) : ℂ) from rfl,
      CLS.diskExtension_apply]
    refine (hv₁R _).2 ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0]
    exact mul_le_of_le_one_right hR0.le (mem_closedBall_zero_iff.1 hz)
  have hfw : HasDiscWinding SymmetricProductSpace.mk p f 0 := by
    obtain ⟨G, hG, hGl, hGw⟩ := hw.of_homotopicRel huv₁ hu
    refine ⟨fun z => G ((R : ℂ) * z), hG.comp (by fun_prop) hscR,
      fun z hz => hGl _ (hscR hz), ?_⟩
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) + s * R ∈ Icc R 1 := fun s hs =>
      ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
    have h := MultiplicityUnique.hasWinding_of_homotopy
      (F := fun s z => G ((((1 - s) + s * R : ℝ) : ℂ) * z) 0) ?_ (fun s hs z hz h0 => ?_)
      (n := 0) (by simpa using hGw)
    · simpa using h
    · exact (continuous_apply 0).comp_continuousOn (hG.comp (by fun_prop) fun q hq =>
        hsc _ (hseg q.1 hq.1) (sphere_subset_closedBall hq.2))
    · have hzmem := hsc _ (hseg s hs) (mem_closedBall_zero_iff.2 hz.le)
      obtain ⟨P, hP, k, hk⟩ := (apply_zero_eq_zero_iff p SymmetricProductSpace.mk_surjective
        (hGl _ hzmem)).1 h0
      have hmem : p ∈ points (v₁ ⟨_, hzmem⟩) := by
        rw [← CLS.diskExtension_apply, ← hP]
        exact mem_points_mk.2 ⟨k, hk⟩
      have := (hv₁R _).1 hmem
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hR0.trans_le (hseg s hs).1),
        hz, mul_one] at this
      exact this.not_ge (hseg s hs).1
  obtain ⟨ψ, hψc, hψ0, hψρ, hψeq⟩ := exists_extension_of_hasWinding_zero
    (((continuousOn_coordinate hρ0 hρlt.le).comp hfc hftube).mono sphere_subset_closedBall)
    (hasWinding_coordinate hρ0 hρlt.le hfc hftube hfw)
    fun z hz => norm_coordinate_lt hρlt.le (hftube (mem_closedBall_zero_iff.2 hz.le))
  -- the near point moved inside the inner disc
  set m : I × closedBall (0 : ℂ) 1 → ℂ := fun q =>
    (1 - (q.1 : ℝ)) • coordinate p ρ (v₁ q.2) + (q.1 : ℝ) • ψ ((q.2 : ℂ) / R) with hm
  set g : I × closedBall (0 : ℂ) 1 → SymmetricProductSpace S d := fun q =>
    if ‖(q.2 : ℂ)‖ ≤ R then replace p ρ (v₁ q.2) (m q) else v₁ q.2 with hg
  have hmball : ∀ q : I × closedBall (0 : ℂ) 1, ‖(q.2 : ℂ)‖ ≤ R → m q ∈ ball (0 : ℂ) ρ :=
    fun q hq => convex_ball (0 : ℂ) ρ
      (mem_ball_zero_iff.2 (norm_coordinate_lt hρlt.le ((hv₁R q.2).2 hq)))
      (mem_ball_zero_iff.2 (hψρ _)) (sub_nonneg.2 q.1.2.2) q.1.2.1 (sub_add_cancel _ _)
  have hedge : ∀ q : I × closedBall (0 : ℂ) 1, ‖(q.2 : ℂ)‖ = R →
      replace p ρ (v₁ q.2) (m q) = v₁ q.2 := fun q hq => by
    have h1 : ‖(q.2 : ℂ) / R‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0, hq, div_self hR0.ne']
    have h2 : f ((q.2 : ℂ) / R) = v₁ q.2 := by
      show diskExtension v₁ _ = _
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hR0.ne'), CLS.diskExtension_apply]
    rw [show m q = coordinate p ρ (v₁ q.2) by
      simp only [hm, hψeq _ h1, Function.comp_apply, h2]
      rw [← add_smul, sub_add_cancel, one_smul]]
    exact replace_coordinate hρlt.le ((hv₁R q.2).2 hq.le)
  have hgc : Continuous g := by
    refine continuous_if_le (by fun_prop) continuous_const ?_
      (v₁.continuous.comp continuous_snd).continuousOn hedge
    refine (continuousOn_replace hρlt.le).comp
      (f := fun q : I × closedBall (0 : ℂ) 1 => (v₁ q.2, m q))
      ((v₁.continuous.comp continuous_snd).continuousOn.prodMk ?_)
      fun q hq => ⟨(hv₁R q.2).2 hq, hmball q hq⟩
    have hc : ContinuousOn (fun q : I × closedBall (0 : ℂ) 1 => coordinate p ρ (v₁ q.2))
        {q | ‖(q.2 : ℂ)‖ ≤ R} :=
      (continuousOn_coordinate hρ0 hρlt.le).comp
        (v₁.continuous.comp continuous_snd).continuousOn fun q hq => (hv₁R q.2).2 hq
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).continuousOn.smul
      hc).add ((continuous_subtype_val.comp continuous_fst).smul
        (hψc.comp (by fun_prop))).continuousOn
  refine ⟨⟨fun z => g (1, z), hgc.comp (by fun_prop)⟩, huv₁.trans
    ⟨{ toFun := g
       continuous_toFun := hgc
       map_zero_left := fun z => ?_
       map_one_left := fun z => rfl
       prop' := fun r z hz => ?_ }⟩, fun z hz => ?_⟩
  · simp only [hg]
    split_ifs with h
    · rw [show m (0, z) = coordinate p ρ (v₁ z) by simp [hm]]
      exact replace_coordinate hρlt.le ((hv₁R z).2 h)
    · rfl
  · show g (r, z) = v₁ z
    simp only [hg]
    rw [if_neg (by rw [show ‖(z : ℂ)‖ = 1 from hz]; exact hR1.not_ge)]
  · change p ∈ points (g (1, z)) at hz
    simp only [hg] at hz
    split_ifs at hz with h
    · rw [mem_points_replace_iff hρ0 hρlt.le ((hv₁R z).2 h)
        (mem_ball_zero_iff.1 (hmball (1, z) h))] at hz
      exact hψ0 _ (by simpa [hm] using hz)
    · exact h ((hv₁R z).1 hz).le

variable [ConnectedSpace S]

/-- **Moving a disk off a divisor.**  A disk in the symmetric product of a connected surface, of
two or more entries, whose boundary misses the divisor of a point and winds zero times about it
is homotopic relative to the circle to one that misses the divisor. -/
theorem exists_homotopicRel_avoid (hd : 2 ≤ d)
    (hu : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → p ∉ points (u z))
    (hw : HasWindingAt p u 0) :
    ∃ v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
      u.HomotopicRel v {z | ‖(z : ℂ)‖ = 1} ∧ ∀ z, p ∉ points (v z) := by
  have : NeZero d := ⟨by omega⟩
  exact exists_homotopicRel_avoid_of_canPush
    (fun ρ h0 h x y γ hx hy hγ => exists_homotopy_into_tube hd h0 h γ hx hy hγ) hu hw

end FloerAnalysis
