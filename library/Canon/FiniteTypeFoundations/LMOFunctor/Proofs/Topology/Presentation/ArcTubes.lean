/-
The tubes of the arcs of a straightened presentation.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.Presentation.Compression
import Canon.Lemmas.FiniteTypeFoundations.Examples.CubeCobordism
import Canon.Lemmas.FiniteTypeFoundations.Topology.Presentation.StandardArcs
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MovedExtension
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.PolarCoordinates
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The tubes of the arcs

The standard tubes, compressed and read through an embedding of the sphere which is the identity
near the outside of the cube, are tubes in the cube which run straight at the ends of the arcs.

## Main results

* `FiniteTypeFoundations.exists_straightArcTubes`.
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ}

/-- A map smooth on an open set agrees near any compact part of it with a smooth map. -/
private theorem exists_contDiff_eventuallyEq {C W : Set (ℝ × ℂ)} (hC : IsCompact C) (hW : IsOpen W)
    (hCW : C ⊆ W) {f : ℝ × ℂ → Space} (hf : ContDiffOn ℝ ∞ f W) :
    ∃ F : ℝ × ℂ → Space, ContDiff ℝ ∞ F ∧ ∀ p ∈ C, F =ᶠ[𝓝 p] f := by
  obtain ⟨K₁, hK₁, hCK₁, hK₁W⟩ := exists_compact_between hC hW hCW
  obtain ⟨K₂, hK₂, hK₁K₂, hK₂W⟩ := exists_compact_between hK₁ hW hK₁W
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, ℝ × ℂ) (n := ⊤)
    isOpen_interior.isClosed_compl hK₁.isClosed
    (disjoint_left.2 fun p hp hp' => hp (hK₁K₂ hp'))
  refine ⟨fun p => χ p • f p, contDiff_iff_contDiffAt.2 fun p => ?_, fun p hp => ?_⟩
  · by_cases hp : p ∈ W
    · exact (χ.contMDiff.contDiff.contDiffAt).smul (hf.contDiffAt (hW.mem_nhds hp))
    · refine (contDiffAt_const (c := (0 : Space))).congr_of_eventuallyEq ?_
      filter_upwards [hK₂.isClosed.isOpen_compl.mem_nhds fun h => hp (hK₂W h)] with q hq
      rw [hχ0 fun h => hq (interior_subset h), Pi.zero_apply, zero_smul]
  · filter_upwards [isOpen_interior.mem_nhds (hCK₁ hp)] with q hq
    rw [hχ1 (interior_subset hq), Pi.one_apply, one_smul]

/-- The velocity of a standard tube in the direction `1` of an end disc. -/
private theorem hasDerivAt_standardArc_end (a : ArcIndex g f) (t : ℝ) :
    HasDerivAt (fun s : ℝ => standardArc a (t, (s : ℂ))) (!₂[0, -(1 / 12), 0] : Space) 0 := by
  have e : (fun s : ℝ => standardArc a (t, (s : ℂ))) =
      fun s : ℝ => standardArc a (t, 0) + s • (!₂[0, -(1 / 12), 0] : Space) := funext fun s => by
    ext i
    fin_cases i <;> simp [standardArc]
    ring
  rw [e]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (!₂[0, -(1 / 12), 0] : Space)).const_add
    (standardArc a (t, 0))

/-- A neighbourhood of the ends on which standard tubes read through `e` are standard. -/
private theorem exists_endWindow {W : Set Canon.SphereThree} (hW : IsOpen W)
    (hout : (Canon.toSphereThree '' openCube)ᶜ ⊆ W) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ' > 0, δ' < δ ∧ δ' < 1 / 6 ∧ ∀ (a : ArcIndex g f) (t : ℝ), |t| ≤ δ' →
      ∀ w ∈ closedBall (0 : ℂ) 2, Canon.toSphereThree (standardArc a (t, w)) ∈ W ∧
        Canon.toSphereThree (standardArc a (1 + t, w)) ∈ W := by
  have hcont : ∀ a : ArcIndex g f, Continuous fun p => Canon.toSphereThree (standardArc a p) :=
    fun a => Canon.continuous_toSphereThree.comp (contDiff_standardArc a).continuous
  have hmem : ∀ (a : ArcIndex g f) {t : ℝ}, t ∉ Ioo (0 : ℝ) 1 → ∀ w,
      Canon.toSphereThree (standardArc a (t, w)) ∈ W := fun a t ht w => hout fun ⟨x, hx, e⟩ =>
    standardArc_notMem_openCube ht w (Canon.toSphereThree_injective e ▸ hx)
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a : ArcIndex g f, ∀ w ∈ closedBall (0 : ℂ) 2,
      Canon.toSphereThree (standardArc a (t, w)) ∈ W ∧
        Canon.toSphereThree (standardArc a (1 + t, w)) ∈ W :=
    eventually_all.2 fun a => (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
      fun w _ => (((hW.preimage (hcont a))).inter (hW.preimage ((hcont a).comp
        (f := fun z : ℝ × ℂ => (1 + z.1, z.2)) (by fun_prop)))).mem_nhds
          ⟨hmem a (by simp) w, hmem a (by simp) w⟩
  obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min (d / 2) (min (δ / 2) (1 / 12)), by positivity, ?_, ?_, fun a t ht => hball ?_ a⟩
  · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  · exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by norm_num)
  · rw [dist_zero_right, Real.norm_eq_abs]
    exact (ht.trans (min_le_left _ _)).trans_lt (half_lt_self hd)

/-- **The tubes of the arcs.** The compressed standard tubes, read through a map `e` of the sphere
which embeds a neighbourhood `V` of the outside of the cube and the standard tubes and is the
identity near the outside, are tubes in the cube, straight with a constant frame near the ends. -/
theorem exists_straightArcTubes {V W : Set Canon.SphereThree}
    {e : Canon.SphereThree → Canon.SphereThree} (hV : IsOpen V) (hW : IsOpen W)
    (houtW : (Canon.toSphereThree '' openCube)ᶜ ⊆ W) (hWV : W ⊆ V)
    (harc : ∀ (i : ArcIndex g f) (t : ℝ) (w : ℂ), t ∈ Icc (0 : ℝ) 1 → ‖w‖ ≤ 1 →
      Canon.toSphereThree (standardArc i (t, w)) ∈ V)
    (he : ∀ q ∈ V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e q) (heinj : InjOn e V)
    (heid : EqOn e id W) :
    ∃ (ρ : ℝ × ℂ → ℂ) (K : ArcIndex g f → ℝ × ℂ → Space),
      (Continuous ρ ∧ (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ closedBall 0 2, ‖ρ p‖ ≤ 2) ∧
        InjOn (fun p => (p.1, ρ p)) (Icc (0 : ℝ) 1 ×ˢ closedBall 0 2) ∧
        (∀ w, ρ (0, w) = w ∧ ρ (1, w) = w) ∧ (∀ t w, ‖w‖ = 1 → ρ (t, w) = w) ∧
        ∀ t, (fun w => ρ (t, w)) '' ball 0 1 = ball 0 1) ∧
      (∀ a, ContDiff ℝ ∞ (K a)) ∧
      (∀ a, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ closedBall 0 2,
        Canon.toSphereThree (standardArc a (p.1, ρ p)) ∈ V ∧
          Canon.toSphereThree (K a p) = e (Canon.toSphereThree (standardArc a (p.1, ρ p)))) ∧
      (∀ a w, ‖w‖ ≤ 2 → K a (0, w) = (endPoint a false w : Space) ∧
        K a (1, w) = (endPoint a true w : Space)) ∧
      (∀ a, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ w, ‖w‖ ≤ 2 → K a (t, w) ∈ openCube) ∧
      InjOn (fun p : ArcIndex g f × ℝ × ℂ => K p.1 p.2) {p | p.2.1 ∈ Icc 0 1 ∧ ‖p.2.2‖ ≤ 2} ∧
      (∀ a, ∀ t ∈ Icc (0 : ℝ) 1, Injective (fderiv ℝ (K a) (t, 0))) ∧
      ∃ δ > 0, TubesStraight K (fun _ => 1) δ ∧ ∀ a, ∀ t ∈ Icc (0 : ℝ) 1,
        t < δ ∨ 1 - δ < t → fderiv ℝ (K a) (t, 0) (0, 1) = !₂[0, -(1 / 12), 0] := by
  -- the compression
  have hout : (Canon.toSphereThree '' openCube)ᶜ ⊆ V := houtW.trans hWV
  have hendOut : ∀ (a : ArcIndex g f) (b : Bool) (w : ℂ),
      Canon.toSphereThree (endPoint a b w : Space) ∈ (Canon.toSphereThree '' openCube)ᶜ :=
    fun a b w ⟨x, hx, hxe⟩ => (mem_modelSurface_zero.1 (endPoint a b w).2).2
      (Canon.toSphereThree_injective hxe ▸ hx)
  obtain ⟨ρ, hρ, hρO, hρinj, hρend, hρ0, hρ1, hρball, hρd, δ₀, hδ₀, hρid⟩ := exists_compression
    (O := ⋂ a : ArcIndex g f, (fun p => Canon.toSphereThree (standardArc a p)) ⁻¹' V)
    (isOpen_iInter_of_finite fun a => hV.preimage
      (Canon.continuous_toSphereThree.comp (contDiff_standardArc a).continuous))
    (fun p hp => mem_iInter.2 fun a => harc a p.1 p.2 hp.1 (mem_closedBall_zero_iff.1 hp.2))
    fun w hw => by
      rw [mem_closedBall_zero_iff] at hw
      refine ⟨mem_iInter.2 fun a => ?_, mem_iInter.2 fun a => ?_⟩ <;> rw [mem_preimage]
      · rw [standardArc_zero hw]
        exact hout (hendOut a false w)
      · rw [standardArc_one hw]
        exact hout (hendOut a true w)
  let G : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, ρ p)
  have hG : ContDiff ℝ ∞ G := contDiff_fst.prodMk hρ
  let E : ArcIndex g f → ℝ × ℂ → Canon.SphereThree := fun a p =>
    e (Canon.toSphereThree (standardArc a (G p)))
  have hmemV : ∀ a, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ closedBall 0 2,
      Canon.toSphereThree (standardArc a (G p)) ∈ V := fun a p hp => mem_iInter.1 (hρO p hp).1 a
  have hends : ∀ a w, ‖w‖ ≤ 2 →
      E a (0, w) = Canon.toSphereThree (endPoint a false w : Space) ∧
      E a (1, w) = Canon.toSphereThree (endPoint a true w : Space) := fun a w hw => by
    simp only [E, G, (hρend w).1, (hρend w).2, standardArc_zero hw, standardArc_one hw]
    exact ⟨heid (houtW (hendOut a false w)), heid (houtW (hendOut a true w))⟩
  have hint : ∀ a, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ w, ‖w‖ ≤ 2 →
      E a (t, w) ∈ Canon.toSphereThree '' openCube := fun a t ht w hw => by
    have hp : (t, w) ∈ Icc (0 : ℝ) 1 ×ˢ closedBall 0 2 :=
      ⟨Ioo_subset_Icc_self ht, mem_closedBall_zero_iff.2 hw⟩
    by_contra hn
    have h1 := heinj (hout hn) (hmemV a _ hp) (heid (houtW hn))
    exact hn (h1 ▸ mem_image_of_mem _ (standardArc_mem_openCube ht (hρO _ hp).2))
  have hne : ∀ a, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ closedBall 0 2,
      E a p ≠ Canon.SphereThree.northPole := by
    rintro a ⟨t, w⟩ ⟨ht, hw⟩ h
    rw [mem_closedBall_zero_iff] at hw
    rcases ht.1.eq_or_lt with rfl | ht0
    · exact Canon.toSphereThree_ne_northPole _ ((hends a w hw).1.symm.trans h)
    rcases ht.2.eq_or_lt with rfl | ht1
    · exact Canon.toSphereThree_ne_northPole _ ((hends a w hw).2.symm.trans h)
    obtain ⟨x, -, hx⟩ := hint a t ⟨ht0, ht1⟩ w hw
    exact Canon.toSphereThree_ne_northPole _ (hx.trans h)
  -- the smooth tubes
  have hinner : ∀ a, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞
      fun p => Canon.toSphereThree (standardArc a (G p)) := fun a : ArcIndex g f =>
    Canon.contMDiff_toSphereThree.comp (f := fun p => standardArc a (G p))
      ((contDiff_standardArc a).comp hG).contMDiff
  let dom : ArcIndex g f → Set (ℝ × ℂ) := fun a =>
    (fun p => Canon.toSphereThree (standardArc a (G p))) ⁻¹' V ∩
      E a ⁻¹' {Canon.SphereThree.northPole}ᶜ
  have hdom : ∀ a, IsOpen (dom a) := fun a =>
    ContinuousOn.isOpen_inter_preimage (fun p hp => ((he _ hp).contMDiffAt.continuousAt.comp
      (f := fun p => Canon.toSphereThree (standardArc a (G p)))
      (hinner a).continuous.continuousAt).continuousWithinAt)
      (hV.preimage (hinner a).continuous) isOpen_compl_singleton
  choose F hF hFeq using fun a => exists_contDiff_eventuallyEq
    (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) 2)) (hdom a)
    (fun p hp => ⟨hmemV a p hp, hne a p hp⟩) (f := fun p => Canon.ofSphereThree (E a p))
    fun p hp => (contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := Canon.ofSphereThree) p
      (Canon.isLocalDiffeomorphAt_ofSphereThree hp.2).1.contMDiffAt
      ((he _ hp.1).contMDiffAt.comp p (hinner a).contMDiffAt))).contDiffWithinAt
  -- near the ends, the straight tubes for every disc coordinate
  obtain ⟨δ, hδ, hδ₀', hδ6, hδW⟩ := exists_endWindow (g := g) (f := f) hW houtW hδ₀
  let χ : ℝ → ℝ := fun t => Real.smoothTransition (2 - 4 * (t / δ) ^ 2) +
    Real.smoothTransition (2 - 4 * ((t - 1) / δ) ^ 2)
  have hbump0 : ∀ t, δ ≤ |t| → Real.smoothTransition (2 - 4 * (t / δ) ^ 2) = 0 := fun t ht => by
    refine Real.smoothTransition.zero_of_nonpos ?_
    have := one_le_sq_iff_one_le_abs _ |>.2 (show 1 ≤ |t / δ| by
      rwa [abs_div, abs_of_pos hδ, one_le_div hδ])
    linarith
  have hbump1 : ∀ t, |t| ≤ δ / 2 → Real.smoothTransition (2 - 4 * (t / δ) ^ 2) = 1 := fun t ht => by
    refine Real.smoothTransition.one_of_one_le ?_
    have h : |t / δ| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ]
      linarith
    nlinarith [abs_le.1 h]
  have hχ1 : ∀ t, |t| ≤ δ / 2 ∨ |t - 1| ≤ δ / 2 → χ t = 1 := by
    rintro t (h | h)
    · simp only [χ, hbump1 t h]
      rw [hbump0 _ (le_abs.2 (Or.inr (by linarith [(abs_le.1 h).2]))), add_zero]
    · simp only [χ, hbump1 _ h]
      rw [hbump0 _ (le_abs.2 (Or.inl (by linarith [(abs_le.1 h).1]))), zero_add]
  let K : ArcIndex g f → ℝ × ℂ → Space := fun a p =>
    F a p + χ p.1 • (standardArc a p - F a p)
  have hχs : ContDiff ℝ ∞ χ := (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul ((contDiff_id.div_const _).pow 2)))).add
      (Real.smoothTransition.contDiff.comp
        (contDiff_const.sub (contDiff_const.mul
          (((contDiff_id.sub contDiff_const).div_const _).pow 2))))
  have hK : ∀ a, ContDiff ℝ ∞ (K a) := fun a =>
    (hF a).add ((hχs.comp contDiff_fst).smul ((contDiff_standardArc a).sub (hF a)))
  have hKeq : ∀ a, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ closedBall 0 2,
      K a =ᶠ[𝓝 p] fun q => Canon.ofSphereThree (E a q) := fun a p hp => by
    have hmid : (∀ᶠ q in 𝓝 p, χ q.1 = 0) ∨
        ∀ᶠ q in 𝓝 p, Canon.ofSphereThree (E a q) = standardArc a q := by
      by_cases hend : |p.1| ≤ δ ∨ |p.1 - 1| ≤ δ
      · right
        have hsmall : ∀ᶠ q in 𝓝 p, (|q.1| < δ₀ ∨ |q.1 - 1| < δ₀) ∧
            Canon.toSphereThree (standardArc a q) ∈ W := by
          refine ((show IsOpen ({q : ℝ × ℂ | |q.1| < δ₀} ∪ {q | |q.1 - 1| < δ₀}) from
            (isOpen_lt (by fun_prop) continuous_const).union
              (isOpen_lt (by fun_prop) continuous_const)).inter (hW.preimage
              (Canon.continuous_toSphereThree.comp (contDiff_standardArc a).continuous))).mem_nhds
                ⟨hend.imp (fun h => h.trans_lt hδ₀') fun h => h.trans_lt hδ₀', ?_⟩
          rcases hend with h | h
          · simpa using (hδW a p.1 h p.2 hp.2).1
          · simpa using (hδW a (p.1 - 1) h p.2 hp.2).2
        filter_upwards [hsmall] with q ⟨hq, hqW⟩
        have hρq : ρ q = q.2 := by
          rcases hq with h | h
          · exact (hρid q.1 q.2 h).1
          · simpa using (hρid (q.1 - 1) q.2 h).2
        simp only [E, G, hρq, heid hqW, id_eq, Canon.ofSphereThree_toSphereThree]
      · left
        rw [not_or, not_le, not_le] at hend
        filter_upwards [((isOpen_lt continuous_const (by fun_prop)).inter
          (isOpen_lt continuous_const (by fun_prop))).mem_nhds
            (show p ∈ {q : ℝ × ℂ | δ < |q.1|} ∩ {q : ℝ × ℂ | δ < |q.1 - 1|} from hend)] with q hq
        simp only [χ, hbump0 _ hq.1.le, hbump0 _ hq.2.le, add_zero]
    rcases hmid with h | h <;> filter_upwards [hFeq a p hp, h] with q hq hq'
    · simp only [K, hq', hq, zero_smul, add_zero]
    · simp only [K, hq, hq', sub_self, smul_zero, add_zero]
  have hKs : ∀ a, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ closedBall 0 2, Canon.toSphereThree (K a p) = E a p :=
    fun a p hp => by
      rw [(hKeq a p hp).self_of_nhds]
      exact Canon.toSphereThree_ofSphereThree (hne a p hp)
  have hK' : ∀ a w, ‖w‖ ≤ 2 → K a (0, w) = (endPoint a false w : Space) ∧
      K a (1, w) = (endPoint a true w : Space) := fun a w hw =>
    ⟨Canon.toSphereThree_injective ((hKs a _ ⟨left_mem_Icc.2 zero_le_one,
      mem_closedBall_zero_iff.2 hw⟩).trans (hends a w hw).1),
    Canon.toSphereThree_injective ((hKs a _ ⟨right_mem_Icc.2 zero_le_one,
      mem_closedBall_zero_iff.2 hw⟩).trans (hends a w hw).2)⟩
  have hKstd : ∀ a t w, |t| ≤ δ / 2 ∨ |t - 1| ≤ δ / 2 → K a (t, w) = standardArc a (t, w) :=
    fun a t w h => by simp only [K, hχ1 t h, one_smul, add_sub_cancel]
  refine ⟨ρ, K, ⟨hρ.continuous, fun p hp => (hρO p hp).2, hρinj, hρend, hρ1, hρball⟩, hK,
    fun a p hp => ⟨hmemV a p hp, hKs a p hp⟩, hK', fun a t ht w hw => ?_, ?_, fun a t ht => ?_,
    δ / 2, half_pos hδ, fun a w t ht => ⟨?_, ?_⟩, fun a t ht hte => ?_⟩
  · obtain ⟨x, hx, hxe⟩ := hint a t ht w hw
    rwa [Canon.toSphereThree_injective ((hKs a (t, w) ⟨Ioo_subset_Icc_self ht,
      mem_closedBall_zero_iff.2 hw⟩).trans hxe.symm)]
  · rintro ⟨a, p⟩ ⟨hp, hp'⟩ ⟨b, q⟩ ⟨hq, hq'⟩ h
    have hpS : p ∈ Icc (0 : ℝ) 1 ×ˢ closedBall 0 2 := ⟨hp, mem_closedBall_zero_iff.2 hp'⟩
    have hqS : q ∈ Icc (0 : ℝ) 1 ×ˢ closedBall 0 2 := ⟨hq, mem_closedBall_zero_iff.2 hq'⟩
    have h1 : E a p = E b q := by rw [← hKs a p hpS, ← hKs b q hqS]; exact congrArg _ h
    have hI : ∀ x ∈ Icc (0 : ℝ) 1, x ∈ Ioo (-(1 / 2) : ℝ) (3 / 2) := fun x hx =>
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h2 := injOn_standardArc (x₁ := (a, G p)) ⟨hI _ hp, (hρO p hpS).2⟩ (x₂ := (b, G q))
      ⟨hI _ hq, (hρO q hqS).2⟩
      (Canon.toSphereThree_injective (heinj (hmemV a p hpS) (hmemV b q hqS) h1))
    obtain ⟨rfl, h3⟩ := Prod.mk.inj h2
    exact Prod.ext rfl (hρinj hpS hqS h3)
  · have hp : (t, (0 : ℂ)) ∈ Icc (0 : ℝ) 1 ×ˢ closedBall 0 2 :=
      ⟨ht, mem_closedBall_self zero_le_two⟩
    have hGd : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ G (t, 0) :=
      Canon.isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ hG.contMDiff.contMDiffOn
        (mem_univ _) (by rw [mfderiv_eq_fderiv]; exact hρd t)
    have hAd : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (standardArc a) (G (t, 0)) :=
      Canon.isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
        (contDiff_standardArc a).contMDiff.contMDiffOn (mem_univ _) (by
          rw [mfderiv_eq_fderiv]
          exact bijective_fderiv_standardArc a _ (hρO _ hp).2)
    have hall : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (K a) (t, 0) :=
      Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((((hGd.comp (K := 𝓡 3) (P := Space) hAd).comp (K := 𝓡 3) (P := Canon.SphereThree)
          (Canon.isLocalDiffeomorphAt_toSphereThree _)).comp (K := 𝓡 3) (P := Canon.SphereThree)
            (he _ (hmemV a _ hp))).comp (K := 𝓡 3) (P := Space)
              (Canon.isLocalDiffeomorphAt_ofSphereThree (hne a _ hp)).1) (hKeq a _ hp).symm
    have hb := Canon.bijective_differential hall (by simp)
    rw [Canon.differential, mfderiv_eq_fderiv] at hb
    exact hb.1
  · rw [hKstd a t w (Or.inl ht.le), standardArc_of_le (by linarith [(abs_lt.1 ht).2]), one_mul]
  · rw [hKstd a (1 + t) w (Or.inr (by simpa using ht.le)),
      standardArc_of_ge (by linarith [(abs_lt.1 ht).1]), one_mul, add_sub_cancel_left]
  · have hnear : |t| ≤ δ / 2 ∨ |t - 1| ≤ δ / 2 :=
      hte.imp (fun h => abs_le.2 ⟨by linarith [ht.1], h.le⟩)
        fun h => abs_le.2 ⟨by linarith, by linarith [ht.2]⟩
    have h1 : HasDerivAt (fun s : ℝ => K a (t, (s : ℂ))) (fderiv ℝ (K a) (t, 0) (0, 1)) 0 :=
      ((hK a).differentiable (by simp) (t, 0)).hasFDerivAt.comp_hasDerivAt_of_eq 0
        ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ)).ofReal_comp) (by simp)
    simp only [hKstd a t _ hnear] at h1
    exact h1.unique (hasDerivAt_standardArc_end a t)

end FiniteTypeFoundations

end
