/-
Small changes of a perturbation keep the irreducible critical classes and their degrees.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeLimit
import Canon.InstantonFloer.Closed.Proofs.Compact.CoulombSlice
import Canon.InstantonFloer.Closed.Proofs.Compact.CriticalContinuation
import Canon.InstantonFloer.Closed.Proofs.Compact.CriticalLimit
import Canon.InstantonFloer.Closed.Proofs.Compact.Isolation
import Canon.InstantonFloer.Closed.Proofs.Grading.GradeContinuation
import Canon.InstantonFloer.Closed.Proofs.Grading.Inputs

/-!
# The classes and degrees near a perturbation

Let every critical point of the small perturbation `π₀` be non-degenerate.  It has finitely many
irreducible classes, and a perturbation near has one critical point in the slice at each, while by
compactness it has no other irreducible class.  So the classes correspond, and as no eigenvalue of
the Hessians comes near zero on the way, so do their degrees.

## Main results

* `FarTopology.InstantonClosed.exists_radius_covered`: no other classes appear.
* `FarTopology.InstantonClosed.exists_radius_classEquiv`: the classes and degrees.
-/

open Set Module MeasureTheory Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)
  {π₀ : P.Element}

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The trivial connection is reducible. -/
theorem not_isIrreducible_trivial [Nonempty M] : ¬ IsIrreducible e (0 : Form M) := fun h => by
  obtain ⟨x⟩ := ‹Nonempty M›
  set q : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  have hq : ‖q‖ = 1 := by
    have h1 := Quaternion.normSq_eq_norm_mul_self q
    rw [Quaternion.normSq_def'] at h1
    simp [q] at h1
    nlinarith [norm_nonneg q]
  rcases h (fun _ => q) ⟨contMDiff_const, fun _ => hq⟩ (funext fun a => funext fun y => by
      simp [gaugeTransform, OrientedFrame.deriv, Manifold.frameDeriv_fun_const]) with h1 | h1
  · simpa [q] using congrArg QuaternionAlgebra.imI (congrFun h1 x)
  · simpa [q] using congrArg QuaternionAlgebra.imI (congrFun h1 x)

variable [ConnectedSpace M]

omit [ConnectedSpace M] [T2Space M] in
/-- A fixed gauge transformation is bounded on differences in every jet norm. -/
theorem exists_jetNorm_gaugeTransform_sub_le {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A B : Form M, IsConnection A → IsConnection B → ∀ a,
      jetNorm e.toFun m ((gaugeTransform e g A - gaugeTransform e g B) a) ≤
        C * jetNorm e.toFun m (A a - B a) := by
  set mulL := ContinuousLinearMap.mul ℝ ℍ[ℝ]
  set mulR := (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => star (g x) := (star_mem_gaugeGroup hg).1
  have hL : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ fun x => mulL (star (g x)) :=
    mulL.contMDiff.comp hs
  have hR : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ fun x => mulR (g x) :=
    mulR.contMDiff.comp hg.1
  obtain ⟨CL, hCL, hCLb⟩ := exists_jetNorm_clm_le e.isFrame m hL
  obtain ⟨CR, hCR, hCRb⟩ := exists_jetNorm_clm_le e.isFrame m hR
  refine ⟨CR * CL, by positivity, fun A B hA hB a => ?_⟩
  have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (A a - B a) := (hA a).1.sub (hB a).1
  have he : (gaugeTransform e g A - gaugeTransform e g B) a =
      fun x => mulR (g x) (mulL (star (g x)) ((A a - B a) x)) := funext fun x => by
    simp [mulL, mulR, gaugeTransform, inv_eq_star_of_mem_gaugeGroup hg, mul_sub]
  rw [he, mul_assoc]
  exact (hCRb _ (Manifold.contMDiff_bilin mulL hs hd)).trans
    (mul_le_mul_of_nonneg_left (hCLb _ hd) hCR)

/-- **No other classes appear**: with radii at representatives of all classes, every irreducible
critical point of a near perturbation is gauge equivalent to one in a slice within its radius. -/
theorem exists_radius_covered (hπ₀ : IsSmall P π₀)
    (rep : IrreducibleCriticalClass P π₀ → IrreducibleCriticalPoint P π₀)
    (hrep : ∀ i, IrreducibleCriticalClass.mk (rep i) = i)
    (ε : IrreducibleCriticalClass P π₀ → ℝ) (hε : ∀ i, 0 < ε i) :
    ∃ r > 0, ∀ π : P.Element, ‖π - π₀‖ < r → ∀ B ∈ criticalSet P π, IsIrreducible e B →
      ∃ i, ∃ g ∈ gaugeGroup M, covAdjoint e (rep i).1 (gaugeTransform e g B - (rep i).1) = 0 ∧
        HasCBound e 1 (ε i) (gaugeTransform e g B - (rep i).1) := by
  obtain ⟨rs, hrs, hsmall⟩ := hπ₀
  obtain ⟨hzero, hnd0, hred⟩ := hsmall π₀ hrs
  obtain ⟨ε₀, hε₀, hslice⟩ := exists_radius_slice_critical P hzero hnd0
  by_contra hcon
  push Not at hcon
  choose π hπ B hB hBirr hfail using fun n : ℕ =>
    hcon (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hlim : Tendsto π atTop (𝓝 π₀) := tendsto_iff_norm_sub_tendsto_zero.2 <|
    squeeze_zero (fun n => norm_nonneg _) (fun n => (hπ n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ, g, α, hφ, hg, hα, hjets⟩ := exists_subseq_gauge_tendsto P π π₀ B hlim hB
  -- the sequence moved to a given point of the orbit of the limit enters the slice there
  have move : ∀ {β : Form M}, β ∈ criticalSet P π₀ → ∀ {h : M → ℍ[ℝ]}, h ∈ gaugeGroup M →
      gaugeTransform e h α = β → ∀ η > 0, ∀ᶠ n in atTop, ∃ k ∈ gaugeGroup M,
        covAdjoint e β (gaugeTransform e k (B (φ n)) - β) = 0 ∧
          HasCBound e 1 η (gaugeTransform e k (B (φ n)) - β) := by
    intro β hβ h hh hhα η hη
    obtain ⟨ρ, hρ, hc⟩ := exists_coulombGauge hβ hη
    obtain ⟨C, hC, hCb⟩ := exists_jetNorm_gaugeTransform_sub_le (e := e) hh 3
    filter_upwards [eventually_all.2 fun a => (hjets 3 a).eventually
      (Iic_mem_nhds (show (0 : ℝ) < ρ / (C + 1) by positivity))] with n hn
    have hgn := isConnection_gaugeTransform e (hg n) (hB (φ n)).1
    obtain ⟨k, hk, hk1, hk2⟩ := hc (gaugeTransform e h (gaugeTransform e (g n) (B (φ n))))
      (isConnection_gaugeTransform e hh hgn) fun a => by
        have h1 := hCb _ α hgn hα.1 a
        rw [hhα] at h1
        refine h1.trans ((mul_le_mul_of_nonneg_left (hn a) hC).trans ?_)
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
    rw [← gaugeTransform_mul e (hg n) hh,
      ← gaugeTransform_mul e (mul_mem_gaugeGroup (hg n) hh) hk] at hk1 hk2
    exact ⟨_, mul_mem_gaugeGroup (mul_mem_gaugeGroup (hg n) hh) hk, hk1, hk2⟩
  by_cases hirr : IsIrreducible e α
  · set i := IrreducibleCriticalClass.mk (⟨α, hα, hirr⟩ : IrreducibleCriticalPoint P π₀)
    obtain ⟨h, hh, hhα⟩ := exists_gauge_of_mk_eq P π₀ (B := ⟨α, hα, hirr⟩) (hrep i).symm
    obtain ⟨n, k, hk, hk1, hk2⟩ :=
      (move (rep i).2.1 hh hhα.symm (ε i) (hε i)).exists
    exact hfail (φ n) i k hk hk1 hk2
  · obtain ⟨h, hh, rfl⟩ := hred α hα hirr
    have hback := gaugeTransform_star_gaugeTransform (e := e) hh (0 : Form M)
    have hnear : ∀ᶠ n in atTop, ‖π (φ n) - π₀‖ < ε₀ ∧ ‖π (φ n)‖ < rs := by
      have h1 := (hlim.comp hφ.tendsto_atTop)
      exact ((tendsto_iff_norm_sub_tendsto_zero.1 h1).eventually (Iio_mem_nhds hε₀)).and
        (h1.norm.eventually (Iio_mem_nhds hrs))
    obtain ⟨n, ⟨k, hk, hk1, hk2⟩, hn1, hn2⟩ :=
      ((move hzero (star_mem_gaugeGroup hh) hback ε₀ hε₀).and hnear).exists
    obtain ⟨h0, -, -⟩ := hsmall (π (φ n)) hn2
    have hz : ∀ j, e.deriv j (0 : M → ℍ[ℝ]) = 0 := fun j => funext fun y =>
      deriv_const' e j 0 y
    have hcov0 : covAdjoint e (0 : Form M) (0 - 0) = 0 := by
      funext x
      simp [covAdjoint, hz, Ring.lie_def]
    have heq := (hslice _ hn1 0 h0 hcov0 fun w hw a x => by
      clear hw
      have : e.iteratedDeriv w (0 : M → ℍ[ℝ]) = 0 := by
        induction w with
        | nil => rfl
        | cons j w ih =>
          show e.deriv j (e.iteratedDeriv w 0) = 0
          rw [ih, hz]
      simp [this, hε₀.le]).2 _ (gaugeTransform_mem_criticalSet P _ hk (hB (φ n))) hk1 hk2
    exact not_isIrreducible_trivial (e := e) (heq ▸ isIrreducible_gaugeTransform (hBirr (φ n)) hk)

/-- **A small change of the perturbation keeps the classes and their degrees.**  If the irreducible
critical points of a small `π₀` are non-degenerate, so are those of every perturbation near, which
is small, and the irreducible classes correspond with the same degrees. -/
theorem exists_radius_classEquiv (hπ₀ : IsSmall P π₀)
    (hnd : ∀ A ∈ criticalSet P π₀, IsIrreducible e A → IsNondegenerate P π₀ A) :
    ∃ r > 0, ∀ π : P.Element, ‖π - π₀‖ < r → IsSmall P π ∧
      (∀ A ∈ criticalSet P π, IsIrreducible e A → IsNondegenerate P π A) ∧
      ∃ Φ : IrreducibleCriticalClass P π₀ ≃ IrreducibleCriticalClass P π,
        ∀ a i, HasDegree a i → HasDegree (Φ a) i := by
  have hfin : Finite (IrreducibleCriticalClass P π₀) :=
    finite_irreducibleCriticalClass P π₀
      (fun _ => isNondegenerate_of_isSmall hπ₀ hnd) fun A hA => by
      obtain ⟨φ, g, α, hφ, hg, hα, hlim⟩ :=
        exists_subseq_gauge_tendsto P (fun _ => π₀) π₀ A tendsto_const_nhds hA
      exact ⟨φ, hφ, g, hg, α, hα, hlim⟩
  have hsurj : ∀ c : IrreducibleCriticalClass P π₀, ∃ B, IrreducibleCriticalClass.mk B = c :=
    fun ⟨_, B, hB⟩ => ⟨B, Subtype.ext hB⟩
  choose rep hrep using hsurj
  have hndr := fun i => hnd _ (rep i).2.1 (rep i).2.2
  choose ε hε hslice using fun i => exists_radius_slice_critical P (rep i).2.1 (hndr i)
  choose c hc hgap using fun i =>
    exists_gap_hessian_near (rep i).2.1.1 (rep i).2.2 (hndr i)
  obtain ⟨rs, hrs, hsmall⟩ := id hπ₀
  obtain ⟨c₀, hc₀, hgap₀⟩ := exists_gap_trivial_near (hsmall π₀ hrs).2.1
  set pt := fun i => GaugeSpace.point (e := e) (rep i).1 (rep i).2.1.1
  have hsep : ∀ i j, i ≠ j → 0 < dist (pt i) (pt j) := fun i j hij => dist_pos.2 fun h => by
    obtain ⟨g, hg, hgeq⟩ := exists_gauge_of_point_eq (rep i).2.1.1 (rep j).2.1.1 h
    refine hij ?_
    rw [← hrep i, ← hrep j]
    exact Subtype.ext (Quot.sound ⟨g, hg, hgeq.symm⟩)
  obtain ⟨δ₀, hδ₀⟩ := exists_isShift P π₀ hnd
  obtain ⟨d, ⟨hdsep, hd₀, hdδ, hdc⟩, hd⟩ : ∃ d : ℝ, ((∀ p : IrreducibleCriticalClass P π₀ ×
      IrreducibleCriticalClass P π₀, p.1 ≠ p.2 → 3 * d ≤ dist (pt p.1) (pt p.2)) ∧ d ≤ c₀ ∧
      d ≤ δ₀ ∧ ∀ i, d ≤ c i ∧ d ≤ ε i) ∧ 0 < d := by
    have hev : ∀ {b : ℝ}, 0 < b → ∀ᶠ d in 𝓝[>] (0 : ℝ), d ≤ b := fun hb =>
      (eventually_le_nhds hb).filter_mono nhdsWithin_le_nhds
    have h1 : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ p : IrreducibleCriticalClass P π₀ ×
        IrreducibleCriticalClass P π₀, p.1 ≠ p.2 → 3 * d ≤ dist (pt p.1) (pt p.2) :=
      eventually_all.2 fun p => by
        by_cases hp : p.1 = p.2
        · exact Eventually.of_forall fun d h => absurd hp h
        · exact (hev (div_pos (hsep _ _ hp) three_pos)).mono fun d hd _ => by linarith
    exact ((h1.and ((hev hc₀).and ((hev hδ₀.1).and (eventually_all.2 fun i =>
      (hev (hc i)).and (hev (hε i)))))).and self_mem_nhdsWithin).exists
  choose δe hδe hex using fun i =>
    exists_nearCriticalPoint P (rep i).2.1 (rep i).2.2 (hndr i) (η := d) hd
  obtain ⟨r₁, hr₁, hcover⟩ := exists_radius_covered P hπ₀ rep hrep ε hε
  obtain ⟨r, ⟨hrd, hrs', hr1, hre⟩, hr⟩ : ∃ r : ℝ, (r ≤ d ∧ r ≤ rs - ‖π₀‖ ∧ r ≤ r₁ ∧
      ∀ i, r ≤ δe i ∧ r ≤ ε i) ∧ 0 < r := by
    have hev : ∀ {b : ℝ}, 0 < b → ∀ᶠ d in 𝓝[>] (0 : ℝ), d ≤ b := fun hb =>
      (eventually_le_nhds hb).filter_mono nhdsWithin_le_nhds
    exact (((hev hd).and ((hev (sub_pos.2 hrs)).and ((hev hr₁).and (eventually_all.2 fun i =>
      (hev (hδe i)).and (hev (hε i)))))).and self_mem_nhdsWithin).exists
  refine ⟨r, hr, fun π hπ => ?_⟩
  have hnorm : ∀ u ∈ Icc (0 : ℝ) 1, ‖π₀ + u • (π - π₀) - π₀‖ ≤ ‖π - π₀‖ ∧
      ‖π₀ + u • (π - π₀)‖ < rs := fun u hu => by
    have h1 : ‖u • (π - π₀)‖ ≤ ‖π - π₀‖ := by
      rw [norm_smul, Real.norm_of_nonneg hu.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hu.2
    exact ⟨by rwa [add_sub_cancel_left], (norm_add_le _ _).trans_lt (by linarith)⟩
  have hπs : ‖π‖ < rs := by simpa using (hnorm 1 (right_mem_Icc.2 zero_le_one)).2
  have hsmallπ : IsSmall P π := ⟨rs, hπs, hsmall⟩
  choose A hA hAirr hAnd hAco hAb hAj using fun i => hex i π (hπ.trans_le (hre i).1)
  have hAsup : ∀ i a x, ‖A i a x - (rep i).1 a x‖ ≤ d := fun i a x =>
    norm_le_of_hasCBound (hAb i) a x
  set Φ := fun i =>
    IrreducibleCriticalClass.mk (⟨A i, hA i, hAirr i⟩ : IrreducibleCriticalPoint P π)
  -- every irreducible critical point is gauge equivalent to one of the chosen ones
  have hclass : ∀ B ∈ criticalSet P π, IsIrreducible e B →
      ∃ i, ∃ g ∈ gaugeGroup M, gaugeTransform e g (A i) = B := fun B hB hBirr => by
    obtain ⟨i, g, hg, hg1, hg2⟩ := hcover π (hπ.trans_le hr1) B hB hBirr
    have heq := (hslice i π (hπ.trans_le (hre i).2) (A i) (hA i) (hAco i)
      fun w hw a x => (hAb i w hw a x).trans (hdc i).2).2 _
        (gaugeTransform_mem_criticalSet P π hg hB) hg1 hg2
    exact ⟨i, _, star_mem_gaugeGroup hg, by rw [← heq, gaugeTransform_star_gaugeTransform hg]⟩
  have hbij : Function.Bijective Φ := by
    refine ⟨fun i j hij => ?_, fun ⟨_, B, hB⟩ => ?_⟩
    · by_contra hne
      obtain ⟨g, hg, hgeq⟩ := exists_gauge_of_mk_eq P π hij
      have hpt : GaugeSpace.point (e := e) (A j) (hA j).1 = GaugeSpace.point (A i) (hA i).1 := by
        rw [← GaugeSpace.point_gaugeTransform (hA i).1 hg]
        congr 1
      have h1 := GaugeSpace.dist_point_le (e := e) (hA i).1 (rep i).2.1.1 hd.le (hAsup i)
      have h2 := GaugeSpace.dist_point_le (e := e) (hA j).1 (rep j).2.1.1 hd.le (hAsup j)
      rw [hpt] at h2
      linarith [hdsep (i, j) hne, dist_triangle_left (pt i) (pt j)
        (GaugeSpace.point (e := e) (A i) (hA i).1)]
    · obtain ⟨i, g, hg, hgB⟩ := hclass B.1 B.2.1 B.2.2
      exact ⟨i, Subtype.ext ((Quot.sound ⟨g, hg, hgB.symm⟩).trans hB)⟩
  have hndπ : ∀ B ∈ criticalSet P π, IsIrreducible e B → IsNondegenerate P π B := by
    intro B hB hBirr
    obtain ⟨i, g, hg, rfl⟩ := hclass B hB hBirr
    by_contra hdeg
    refine not_isNondegenerate_gaugeTransform P π (star_mem_gaugeGroup hg) hB hdeg ?_
    rw [gaugeTransform_star_gaugeTransform hg]
    exact hAnd i
  -- half the bound is a shift at both ends and no eigenvalue on the way
  have habs : |d / 2| ≤ d := by rw [abs_of_pos (half_pos hd)]; linarith
  have hshift₁ : IsShift P π (d / 2) := by
    refine ⟨half_pos hd, fun B μ hB ⟨u, hu, hne, heq⟩ => not_le.1 fun hle => hne ?_⟩
    have hμ : |μ| ≤ d := hle.trans (by linarith)
    rcases hB with ⟨rfl, hμ0⟩ | ⟨hB, hBirr⟩
    · exact eq_zero_of_eigenspace_eq_bot isConnection_trivial (hgap₀ π
        (hπ.le.trans (hrd.trans hd₀)) (hsmall π hπs).2.1 μ hμ0 (hμ.trans hd₀)) hu heq
    · obtain ⟨i, g, hg, rfl⟩ := hclass B hB hBirr
      exact eq_zero_of_eigenspace_eq_bot hB.1 (eigenspace_gaugeTransform_eq_bot hg (hA i).1
        (hgap i π (A i) (hA i).1 (hπ.le.trans (hrd.trans (hdc i).1))
          (fun a x => (hAsup i a x).trans (hdc i).1) μ (hμ.trans (hdc i).1))) hu heq
  refine ⟨hsmallπ, hndπ, Equiv.ofBijective Φ hbij, fun a i hai => ?_⟩
  obtain ⟨n, hn₀, hn⟩ := exists_common_isGrade (π₀ := π₀) (π := π) (α := (rep a).1) (A := A a)
    (isShift_of_le P π₀ hδ₀ (half_pos hd) (by linarith)) hshift₁ (rep a).2 ⟨hA a, hAirr a⟩
    (fun u hu => hgap₀ _ ((hnorm u hu).1.trans (hπ.le.trans (hrd.trans hd₀)))
      (hsmall _ (hnorm u hu).2).2.1 _ (half_pos hd).ne' (habs.trans hd₀))
    (fun u hu => hgap a _ _ (((rep a).2.1.1.smul _).add ((hA a).1.smul _))
      ((hnorm u hu).1.trans (hπ.le.trans (hrd.trans (hdc a).1))) (fun b x => by
        have h : ((1 - u) • (rep a).1 + u • A a) b x - (rep a).1 b x =
            u • (A a b x - (rep a).1 b x) := by
          simp only [Pi.add_apply, Pi.smul_apply]
          module
        rw [h, norm_smul, Real.norm_of_nonneg hu.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans
          ((hAsup a b x).trans (hdc a).1)) _ (habs.trans (hdc a).1))
  rw [hai.2 _ (hrep a) n hn₀] at hn
  exact (hasDegree_mk_iff P π _).2 hn

end FarTopology.InstantonClosed

end
