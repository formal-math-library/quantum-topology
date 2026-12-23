/-
Closed curves fitted from pieces.
-/
import Canon.Bridge.Proofs.Waldhausen.BandSum.Pieces
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Closed curves fitted from pieces

A map of the unit interval with equal ends is a periodic map of the line. It is a regular smooth
curve if it agrees near each point with one, and a family of such maps is a periodic homotopy.

## Main definitions

* `WaldhausenSphere.fourPieces`: four pieces on the unit interval.

## Main results

* `WaldhausenSphere.periodicHomotopic_of_continuousOn`: homotopies on the unit interval.
* `WaldhausenSphere.regular_fourPieces`: germs fitted into a regular closed curve.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N]

/-- Four pieces on the unit interval, the second of length `η` from `c`, the last of length `η`. -/
def fourPieces (c η : ℝ) (P Q R S : ℝ → N) (x : ℝ) : N :=
  if x ≤ c then P x else if x ≤ c + η then Q x else if x ≤ 1 - η then R x else S x

/-- A map defined by two cases is continuous on a closed set where the cases agree on the border. -/
theorem continuousOn_ite_le {X : Type*} [TopologicalSpace X] {D : Set X} (hD : IsClosed D)
    {u v : X → ℝ} (hu : Continuous u) (hv : Continuous v) {f g : X → N}
    (hf : ContinuousOn f (D ∩ {x | u x ≤ v x})) (hg : ContinuousOn g (D ∩ {x | v x ≤ u x}))
    (hfg : ∀ x ∈ D, u x = v x → f x = g x) :
    ContinuousOn (fun x => if u x ≤ v x then f x else g x) D := by
  have h : D = D ∩ {x | u x ≤ v x} ∪ D ∩ {x | v x ≤ u x} := by
    ext x
    simpa [← and_or_left] using fun _ => le_total (u x) (v x)
  rw [h]
  refine (hf.congr fun x hx => if_pos hx.2).union_of_isClosed (hg.congr fun x hx => ?_)
    (hD.inter (isClosed_le hu hv)) (hD.inter (isClosed_le hv hu))
  split_ifs with h'
  · exact hfg x hx.1 (h'.antisymm hx.2)
  · rfl

/-- A family of paths with equal ends in a set is a homotopy of periodic maps. -/
theorem periodicHomotopic_of_continuousOn {S : Set N} {f : ℝ → ℝ → N}
    (hf : ContinuousOn (uncurry f) (Icc 0 1 ×ˢ Icc 0 1)) (h01 : ∀ s ∈ Icc (0 : ℝ) 1, f s 0 = f s 1)
    (hS : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, f s x ∈ S) :
    PeriodicHomotopic S (fun t => f 0 (Int.fract t)) fun t => f 1 (Int.fract t) := by
  set p : ℝ → ℝ := fun s => max 0 (min 1 s)
  have hp : ∀ s, p s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  refine ⟨fun q => f (p q.1) (Int.fract q.2), ?_, fun s t => ?_, fun q => ?_, fun t => ?_,
    fun t => ?_⟩
  · refine ContinuousOn.comp_fract (f := fun (q : ℝ × ℝ) x => f (p q.1) x) (s := Prod.snd) ?_
      continuous_snd fun q => h01 _ (hp _)
    exact hf.comp (((show Continuous p by fun_prop).comp
      (continuous_fst.comp continuous_fst)).prodMk continuous_snd).continuousOn
      fun q hq => ⟨hp _, hq.2⟩
  · simp only [Int.fract_add_one]
  · exact hS _ (hp _) _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  · simp [p]
  · simp [p]

/-- A moving piece of a fitted curve gives a homotopy. -/
theorem periodicHomotopic_fourPieces {S : Set N} {c η : ℝ} (hc : 0 ≤ c) (hη : 0 < η)
    (hcη : c + η < 1 - η) {P R : ℝ → N} {Q T : ℝ → ℝ → N} (hP : ContinuousOn P (Icc 0 c))
    (hR : ContinuousOn R (Icc (c + η) (1 - η)))
    (hQ : ContinuousOn (uncurry Q) (Icc 0 1 ×ˢ Icc c (c + η)))
    (hT : ContinuousOn (uncurry T) (Icc 0 1 ×ˢ Icc (1 - η) 1))
    (hPQ : ∀ s ∈ Icc (0 : ℝ) 1, P c = Q s c ∧ Q s (c + η) = R (c + η) ∧
      R (1 - η) = T s (1 - η) ∧ T s 1 = P 0)
    (hPS : MapsTo P (Icc 0 c) S) (hRS : MapsTo R (Icc (c + η) (1 - η)) S)
    (hQS : MapsTo (uncurry Q) (Icc 0 1 ×ˢ Icc c (c + η)) S)
    (hTS : MapsTo (uncurry T) (Icc 0 1 ×ˢ Icc (1 - η) 1) S) :
    PeriodicHomotopic S (fun t => fourPieces c η P (Q 0) R (T 0) (Int.fract t))
      fun t => fourPieces c η P (Q 1) R (T 1) (Int.fract t) := by
  refine periodicHomotopic_of_continuousOn (f := fun s => fourPieces c η P (Q s) R (T s)) ?_
    (fun s hs => ?_) fun s hs x hx => ?_
  · have hI : IsClosed (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isClosed_Icc.prod isClosed_Icc
    have c2 : Continuous (Prod.snd : ℝ × ℝ → ℝ) := continuous_snd
    refine continuousOn_ite_le hI c2 continuous_const ?_ ?_ fun q hq he => ?_
    · exact hP.comp continuousOn_snd fun q hq => ⟨hq.1.2.1, hq.2⟩
    · refine continuousOn_ite_le (hI.inter (isClosed_le continuous_const c2)) c2 continuous_const
        ?_ ?_ fun q hq he => ?_
      · exact hQ.mono fun q hq => ⟨hq.1.1.1, hq.1.2, hq.2⟩
      · refine continuousOn_ite_le ((hI.inter (isClosed_le continuous_const c2)).inter
          (isClosed_le continuous_const c2)) c2 continuous_const ?_ ?_ fun q hq he => ?_
        · exact hR.comp continuousOn_snd fun q hq => ⟨hq.1.2, hq.2⟩
        · exact hT.mono fun q hq => ⟨hq.1.1.1.1, hq.2, hq.1.1.1.2.2⟩
        · rw [he]
          exact (hPQ _ hq.1.1.1).2.2.1
      · rw [he, (hPQ _ hq.1.1).2.1]
        simp [hcη.le]
    · rw [he]
      simp [(hPQ _ hq.1).1, hη.le]
  · rw [show fourPieces c η P (Q s) R (T s) 0 = P 0 from if_pos hc, ← (hPQ s hs).2.2.2]
    rw [fourPieces, if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
  · unfold fourPieces
    split_ifs with h1 h2 h3
    · exact hPS ⟨hx.1, h1⟩
    · exact hQS (x := (s, x)) ⟨hs, le_of_not_ge h1, h2⟩
    · exact hRS ⟨le_of_not_ge h2, h3⟩
    · exact hTS (x := (s, x)) ⟨hs, le_of_not_ge h3, hx.2⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- Translating the time translates the velocity. -/
theorem curveVelocity_comp_sub {g : ℝ → N} {t r : ℝ}
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) g (t - r)) :
    curveVelocity (fun u => g (u - r)) t = curveVelocity g (t - r) := by
  have hd : HasDerivAt (fun u : ℝ => u - r) 1 t := (hasDerivAt_id t).sub_const r
  have h := (hg.hasMFDerivAt.comp t hd.hasFDerivAt.hasMFDerivAt).mfderiv
  rw [curveVelocity, show (fun u => g (u - r)) = g ∘ fun u => u - r from rfl, h]
  exact congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) g (t - r)) (one_smul ℝ (1 : ℝ))

/-- A periodic map agreeing near each point of the period with a regular curve is one. -/
theorem regular_of_periodic {F : ℝ → N} (hF : Periodic F 1)
    (h : ∀ x ∈ Ico (0 : ℝ) 1, ∃ g : ℝ → N, F =ᶠ[𝓝 x] g ∧
      ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ g x ∧ curveVelocity g x ≠ 0) (t : ℝ) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ F t ∧ curveVelocity F t ≠ 0 := by
  obtain ⟨g, he, hg, hv⟩ := h _ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  have hsh : Tendsto (fun u : ℝ => u - ⌊t⌋) (𝓝 t) (𝓝 (Int.fract t)) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  have he' : F =ᶠ[𝓝 t] fun u => g (u - ⌊t⌋) :=
    (hsh.eventually he).mono fun u hu => (hF.sub_int_mul_eq ⌊t⌋ (x := u) |>.symm.trans
      (by simpa using hu))
  have hC : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun u => g (u - ⌊t⌋)) t :=
    (show ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ g (t - ⌊t⌋) from hg).comp t
      (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt
  refine ⟨hC.congr_of_eventuallyEq he', fun h0 => hv ?_⟩
  show curveVelocity g (t - ⌊t⌋) = 0
  rw [← curveVelocity_comp_sub (hg.mdifferentiableAt (by simp))]
  rw [curveVelocity, he'.mfderiv_eq] at h0
  exact h0

/-- Germs of regular curves agreeing at the junctions fit into a regular closed curve. -/
theorem regular_fourPieces {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (hcη : c + η < 1 - η)
    {P Q R S : ℝ → N}
    (hP : ∀ x ∈ Ioo 0 c, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ P x ∧ curveVelocity P x ≠ 0)
    (hQ : ∀ x ∈ Icc c (c + η), ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ Q x ∧ curveVelocity Q x ≠ 0)
    (hR : ∀ x ∈ Ioo (c + η) (1 - η), ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ R x ∧ curveVelocity R x ≠ 0)
    (hS : ∀ x ∈ Icc (1 - η) 1, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ S x ∧ curveVelocity S x ≠ 0)
    (hQP : ∀ᶠ x in 𝓝 c, x ≤ c → Q x = P x)
    (hQR : ∀ᶠ x in 𝓝 (c + η), c + η ≤ x → Q x = R x)
    (hSR : ∀ᶠ x in 𝓝 (1 - η), x ≤ 1 - η → S x = R x)
    (hSP : ∀ᶠ x in 𝓝 1, 1 ≤ x → S x = P (x - 1)) (t : ℝ) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun u => fourPieces c η P Q R S (Int.fract u)) t ∧
      curveVelocity (fun u => fourPieces c η P Q R S (Int.fract u)) t ≠ 0 := by
  set F : ℝ → N := fun u => fourPieces c η P Q R S (Int.fract u)
  have hfr : ∀ u ∈ Ico (0 : ℝ) 1, F u = fourPieces c η P Q R S u := fun u hu => by
    simp only [F, Int.fract_eq_self.2 hu]
  refine regular_of_periodic (F := F) (fun u => by simp only [F, Int.fract_add_one]) (fun x hx =>
    ?_) t
  have hnear : x ≠ 0 → ∀ᶠ u in 𝓝 x, F u = fourPieces c η P Q R S u := fun h0 =>
    eventually_of_mem (Ioo_mem_nhds (lt_of_le_of_ne hx.1 (Ne.symm h0)) hx.2)
      fun u hu => hfr u (Ioo_subset_Ico_self hu)
  rcases eq_or_lt_of_le hx.1 with rfl | h0
  · refine ⟨fun u => S (u + 1), ?_, ?_, ?_⟩
    · have hsh : Tendsto (fun u : ℝ => u + 1) (𝓝 0) (𝓝 1) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      filter_upwards [Ioo_mem_nhds (show (-η : ℝ) < 0 by linarith) hc, hsh.eventually hSP]
        with u hu hu'
      show F u = S (u + 1)
      rcases le_or_gt 0 u with h | h
      · rw [hfr u ⟨h, by linarith [hu.2]⟩, fourPieces, if_pos hu.2.le, hu' (by linarith),
          add_sub_cancel_right]
      · rw [show F u = fourPieces c η P Q R S (u + 1) from ?_]
        · simp only [fourPieces]
          rw [if_neg (by linarith [hu.1]), if_neg (by linarith [hu.1]), if_neg (by linarith [hu.1])]
        · simp only [F, ← Int.fract_add_one u,
            Int.fract_eq_self.2 (show u + 1 ∈ Ico (0 : ℝ) 1 from ⟨by linarith [hu.1], by linarith⟩)]
    · exact (show ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ S ((0 : ℝ) + 1) by
        simpa using (hS 1 ⟨by linarith, le_rfl⟩).1).comp (0 : ℝ)
        (contDiff_id.add contDiff_const).contMDiff.contMDiffAt
    · have h1 := hS 1 ⟨by linarith, le_rfl⟩
      have := curveVelocity_comp_sub (g := S) (t := 0) (r := -1)
        (by simpa using h1.1.mdifferentiableAt (n := (∞ : WithTop ℕ∞)) (by simp))
      simp only [sub_neg_eq_add] at this
      rw [this]
      simpa using h1.2
  have hxF := hnear h0.ne'
  rcases lt_trichotomy x c with hc' | rfl | hc'
  · refine ⟨P, ?_, hP x ⟨h0, hc'⟩⟩
    filter_upwards [hxF, Iio_mem_nhds hc'] with u hu hu'
    rw [hu, fourPieces, if_pos (le_of_lt hu')]
  · refine ⟨Q, ?_, hQ x ⟨le_rfl, by linarith⟩⟩
    filter_upwards [hxF, hQP, Iio_mem_nhds (show x < x + η by linarith)] with u hu hu' (hu'' : u <
      _)
    rw [hu, fourPieces]
    split_ifs with h
    · exact (hu' h).symm
    · rfl
    · exact absurd hu''.le ‹¬u ≤ x + η›
    · exact absurd hu''.le ‹¬u ≤ x + η›
  rcases lt_trichotomy x (c + η) with h1 | rfl | h1
  · refine ⟨Q, ?_, hQ x ⟨hc'.le, h1.le⟩⟩
    filter_upwards [hxF, Ioi_mem_nhds hc', Iio_mem_nhds h1] with u hu (hu' : c < u) (hu'' : u < _)
    rw [hu, fourPieces, if_neg (not_le.2 hu'), if_pos hu''.le]
  · refine ⟨Q, ?_, hQ _ ⟨hc'.le, le_rfl⟩⟩
    filter_upwards [hxF, hQR, Ioi_mem_nhds hc', Iio_mem_nhds hcη] with u hu hu' (hu₁ : c < u)
      (hu₂ : u < _)
    rw [hu, fourPieces, if_neg (not_le.2 hu₁), if_pos hu₂.le]
    split_ifs with h
    · rfl
    · exact (hu' (le_of_not_ge h)).symm
  rcases lt_trichotomy x (1 - η) with h2 | rfl | h2
  · refine ⟨R, ?_, hR x ⟨h1, h2⟩⟩
    filter_upwards [hxF, Ioi_mem_nhds hc', Ioi_mem_nhds h1, Iio_mem_nhds h2] with u hu
      (hu₁ : c < u) (hu₂ : c + η < u) (hu₃ : u < 1 - η)
    rw [hu, fourPieces, if_neg (not_le.2 hu₁), if_neg (not_le.2 hu₂), if_pos hu₃.le]
  · refine ⟨S, ?_, hS _ ⟨le_rfl, by linarith⟩⟩
    filter_upwards [hxF, hSR, Ioi_mem_nhds hc', Ioi_mem_nhds h1] with u hu hu' (hu₁ : c < u)
      (hu₂ : c + η < u)
    rw [hu, fourPieces, if_neg (not_le.2 hu₁), if_neg (not_le.2 hu₂)]
    split_ifs with h
    · exact (hu' h).symm
    · rfl
  · refine ⟨S, ?_, hS x ⟨h2.le, hx.2.le⟩⟩
    filter_upwards [hxF, Ioi_mem_nhds hc', Ioi_mem_nhds h1, Ioi_mem_nhds h2] with u hu
      (hu₁ : c < u) (hu₂ : c + η < u) (hu₃ : 1 - η < u)
    rw [hu, fourPieces, if_neg (not_le.2 hu₁), if_neg (not_le.2 hu₂), if_neg (not_le.2 hu₃)]

end WaldhausenSphere
