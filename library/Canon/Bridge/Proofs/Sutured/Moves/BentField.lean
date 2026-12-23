/-
The gradient-like field with a birth in the free room of a bend.
-/
import Canon.Bridge.Proofs.Sutured.Moves.BentZeros
import Canon.Bridge.Proofs.Sutured.Moves.FreeCentre
import Canon.Bridge.Proofs.Sutured.Moves.TraceModel
import Canon.Lemmas.Sutured.DiagramOfField.Push
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The bent field

In the free room of a bend the height of a diagram is changed to the multiple of the model with a
birth and the field to that of the model.  The new pair is gradient-like with one more zero of
each index; the traces of the old zeros stay and those of the new ones are the two ovals.

## Main results

* `Sutured.Moves.IsBendReady.exists_bentField`.
-/

open Set Metric Filter Function Canon Canon.BirthModel Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.Moves

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- A backward trajectory of the opposite field is a forward trajectory of the field. -/
theorem isMIntegralCurveOn_reverse {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {c : ℝ → M}
    (hc : IsMIntegralCurveOn c (fun q => -w q) (Iic 0)) :
    IsMIntegralCurveOn (c ∘ fun t => t * (-1)) w (Ici 0) := fun t ht => by
  have h1 := (hc.comp_mul (-1)) t (show t * (-1) ∈ Iic (0 : ℝ) by simpa using ht)
  simp only [Pi.smul_apply, neg_one_smul, neg_neg] at h1
  exact h1.mono fun s hs => show s * (-1) ∈ Iic (0 : ℝ) by simpa using hs

theorem norm_axisPoint (u : ℝ) : ‖axisPoint u‖ = |u| := by
  refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 ?_
  rw [norm_sq_eq_sum]
  simp [axisPoint]

/-- In the ball of radius `46` the model with a birth is small against the room. -/
theorem abs_height_le {z : Space} (hz : ‖z‖ ≤ 46) : |height 1 (-1) 0 z| ≤ 50000 := by
  obtain ⟨hc, hc'⟩ := cutoff_mem_Icc z
  have hn : z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2) ≤ 2116 := by
    rw [← norm_sq_eq_sum]; nlinarith [norm_nonneg z]
  obtain ⟨hl, hu⟩ := abs_le.1 (abs_le_of_sq_le_sq
    (show z 0 ^ 2 ≤ (46 : ℝ) ^ 2 by nlinarith [sq_nonneg (z 1), sq_nonneg (z 2)]) (by norm_num))
  rw [abs_le]
  simp only [height, coeff]
  have h3 : |z 0 ^ 3| ≤ 97336 := by
    rw [abs_pow]
    calc |z 0| ^ 3 ≤ 46 ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨hl, hu⟩) 3
      _ = 97336 := by norm_num
  obtain ⟨h31, h32⟩ := abs_le.1 h3
  constructor <;>
    nlinarith [sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 0),
      mul_nonneg hc (by linarith : (0 : ℝ) ≤ 46 - z 0),
      mul_nonneg hc (by linarith : (0 : ℝ) ≤ 46 + z 0)]

variable [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ}
  {Φ : PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M Space ∞} {a : ℝ}

/-- The zeros of the field of a diagram with a free room are outside it. -/
theorem IsBendReady.notMem_of_eq_zero (h : IsBendReady D Φ a) {q : M} (hq : D.field q = 0) :
    q ∉ Φ.symm '' bendRoom := by
  obtain ⟨-, -, -, hzero, hlz, huz, -, -, -⟩ := D.isGradientLike
  rcases (hzero q).1 hq with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact h.lower_disc i _ ((isMIntegralCurve_const hq).isMIntegralCurveOn _) tendsto_const_nhds
      (hlz i).2.le
  · exact h.upper_disc j _ ((isMIntegralCurve_const hq).isMIntegralCurveOn _) tendsto_const_nhds
      (huz j).2.le

/-- **The bent field**: a gradient-like pair with one more zero of each index, equal to the old
one outside the room, whose traces on level zero are the old circles and the two ovals. -/
theorem IsBendReady.exists_bentField (h : IsBendReady D Φ a) :
    ∃ (w : ∀ q : M, TangentSpace (𝓡∂ 3) q) (f : M → ℝ),
      IsGradientLike γ w f (Fin.snoc D.lowerZero (Φ.symm (axisPoint 1)))
        (Fin.snoc D.upperZero (Φ.symm (axisPoint (-1)))) ∧
      (∀ z ∈ bendRoom, f (Φ.symm z) = a * height 1 (-1) 0 z) ∧
      (∀ q ∉ Φ.symm '' closedBall 0 46, f q = D.height q) ∧
      (∀ q ∉ Φ.symm '' closedBall 0 50, w q = D.field q) ∧
      (∀ i, ascendingTrace w f (D.lowerZero i) = D.inclusion '' range (D.lower i)) ∧
      (∀ j, ascendingTrace (fun q => -w q) (fun q => -f q) (D.upperZero j) =
        D.inclusion '' range (D.upper j)) ∧
      ascendingTrace w f (Φ.symm (axisPoint 1)) = Φ.symm '' lowerOval ∧
      ascendingTrace (fun q => -w q) (fun q => -f q) (Φ.symm (axisPoint (-1))) =
        Φ.symm '' (birthSwap '' lowerOval) := by
  classical
  obtain ⟨ha, hsmall, hroom, heq, hld, hud⟩ := id h
  obtain ⟨hw, hf, ⟨hainj, hbinj, habd⟩, hzero, hlz, huz, ⟨hrange, hminus, hplus, hsut⟩, hinc,
    hbv⟩ := id D.isGradientLike
  have hball : closedBall (0 : Space) 50 ⊆ interior bendRoom := fun z hz =>
    mem_interior_bendRoom (mem_closedBall_zero_iff.1 hz)
  have hT50 : closedBall (0 : Space) 50 ⊆ Φ.target :=
    (hball.trans interior_subset).trans hroom
  have hT46 : closedBall (0 : Space) 46 ⊆ Φ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hT50
  set R := Φ.symm '' bendRoom
  set K := Φ.symm '' closedBall (0 : Space) 50
  have hRc : IsClosed R := (isCompact_bendRoom.image_of_continuousOn
    (Φ.symm.contMDiffOn.continuousOn.mono hroom)).isClosed
  have hKc : IsClosed K := ((isCompact_closedBall _ _).image_of_continuousOn
    (Φ.symm.contMDiffOn.continuousOn.mono hT50)).isClosed
  have hK46 : IsClosed (Φ.symm '' closedBall (0 : Space) 46) :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      (Φ.symm.contMDiffOn.continuousOn.mono hT46)).isClosed
  have hKs : K ⊆ Φ.source := fun q ⟨z, hz, hzq⟩ => hzq ▸ Φ.map_target' (hT50 hz)
  have hK46K : Φ.symm '' closedBall (0 : Space) 46 ⊆ K :=
    image_mono (closedBall_subset_closedBall (by norm_num))
  have hKR : K ⊆ interior R := by
    have hU : IsOpen (Φ.source ∩ Φ ⁻¹' interior bendRoom) :=
      Φ.contMDiffOn.continuousOn.isOpen_inter_preimage Φ.open_source isOpen_interior
    refine fun q hq => interior_maximal (s := R)
      (t := Φ.source ∩ Φ ⁻¹' interior bendRoom)
      (fun x hx => ⟨Φ x, interior_subset hx.2, Φ.left_inv' hx.1⟩) hU ⟨hKs hq, ?_⟩
    obtain ⟨z, hz, rfl⟩ := hq
    rw [mem_preimage, show Φ (Φ.symm z) = z from Φ.right_inv' (hT50 hz)]
    exact hball hz
  have hbdK : ∀ q ∈ (𝓡∂ 3).boundary M, q ∉ K := fun q hq hqK =>
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint q).1
      (isInteriorPoint_of_mem_flat_source (hKs hqK)) hq
  -- the height
  set bump : M → ℝ := fun q => if q ∈ Φ.source
    then a * (height 1 (-1) 0 (Φ q) - flat 1 (-1) (Φ q)) else 0
  have hbump0 : ∀ q ∉ Φ.symm '' closedBall (0 : Space) 46, bump q = 0 := fun q hq => by
    simp only [bump]
    split_ifs with hqs
    · rw [height_zero_eq_flat 1 (-1), sub_self, mul_zero]
      by_contra! hlt
      exact hq ⟨Φ q, mem_closedBall_zero_iff.2 (by nlinarith [norm_nonneg (Φ q)]), Φ.left_inv' hqs⟩
    · rfl
  have hbs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ bump := fun q => by
    by_cases hq : q ∈ Φ.source
    · refine ((((contDiff_const (c := a)).mul ((contDiff_height 1 (-1) 0).sub
        (contDiff_flat 1 (-1)))).contMDiff (Φ q)).comp q (Φ.contMDiffOn.contMDiffAt
          (Φ.open_source.mem_nhds hq))).congr_of_eventuallyEq ?_
      filter_upwards [Φ.open_source.mem_nhds hq] with x hx
      simp only [bump, if_pos hx, comp_apply]
    · exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (eventually_of_mem
        (hK46.isOpen_compl.mem_nhds fun hqK => hq (hKs (hK46K hqK))) hbump0)
  set f : M → ℝ := fun q => D.height q + bump q
  have hfs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f := hf.add hbs
  have hfout : ∀ q ∉ Φ.symm '' closedBall (0 : Space) 46, f q = D.height q := fun q hq => by
    simp [f, hbump0 q hq]
  have hfroom : ∀ z ∈ bendRoom, f (Φ.symm z) = a * height 1 (-1) 0 z := fun z hz => by
    simp only [f, bump, if_pos (show Φ.symm z ∈ Φ.source from Φ.map_target' (hroom hz)),
      show Φ (Φ.symm z) = z from Φ.right_inv' (hroom hz), heq z hz]
    ring
  -- the field
  let χ₀ : ContDiffBump (0 : Space) := ⟨46, 50, by norm_num, by norm_num⟩
  set χ : M → ℝ := fun q => if q ∈ Φ.source then χ₀ (Φ q) else 0
  have hχ0 : ∀ q ∉ K, χ q = 0 := fun q hq => by
    simp only [χ]
    split_ifs with hqs
    · by_contra hne
      have hmem : Φ q ∈ support χ₀ := hne
      rw [χ₀.support_eq] at hmem
      exact hq ⟨Φ q, ball_subset_closedBall hmem, Φ.left_inv' hqs⟩
    · rfl
  have hχK : tsupport χ ⊆ K :=
    closure_minimal (fun q hq => by_contra fun hn => hq (hχ0 q hn)) hKc
  set δ : ∀ q : M, TangentSpace (𝓡∂ 3) q := fun q =>
    flatLift Φ q (birthField (Φ q)) - D.field q
  have hχs : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ χ Φ.source :=
    (χ₀.contDiff.contMDiff.comp_contMDiffOn Φ.contMDiffOn).congr fun q hq => by
      simp only [χ, if_pos hq, comp_apply]
  have hδs : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      fun q => (⟨q, (χ • δ) q⟩ : TangentBundle (𝓡∂ 3) M) :=
    hχs.smul_section_of_tsupport Φ.open_source (hχK.trans hKs)
      ((contMDiffOn_flatLift_comp Φ contDiff_birthField).sub_section hw.contMDiffOn)
  set w : ∀ q : M, TangentSpace (𝓡∂ 3) q := fun q => D.field q + (χ • δ) q
  have hws : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M) :=
    hw.add_section hδs
  have hwout : ∀ q ∉ K, w q = D.field q := fun q hq => by simp [w, hχ0 q hq]
  have hreadw : ∀ z ∈ Φ.target, flatRead Φ w z =
      (1 - χ₀ z) • flatRead Φ D.field z + χ₀ z • birthField z := fun z hz => by
    have hq : Φ.symm z ∈ Φ.source := Φ.map_target' hz
    have e : Φ (Φ.symm z) = z := Φ.right_inv' hz
    have hlift := mfderiv_flatLift hq (birthField z)
    set L := mfderiv (𝓡∂ 3) (𝓡 3) Φ (Φ.symm z)
    show L (D.field (Φ.symm z) + χ (Φ.symm z) •
      (flatLift Φ (Φ.symm z) (birthField (Φ (Φ.symm z))) - D.field (Φ.symm z))) = _
    rw [L.map_add, L.map_smul, L.map_sub, e]
    erw [hlift]
    simp only [χ, if_pos hq, e]
    have key : ∀ (c : ℝ) (u x : Space), u + c • (x - u) = (1 - c) • u + c • x := fun c u x => by
      rw [sub_smul, one_smul, smul_sub]
      abel
    exact key _ _ _
  have hread : ∀ z : Space, ‖z‖ < 32 → flatRead Φ w z = birthField z := fun z hz => by
    have hmem : z ∈ closedBall (0 : Space) 46 := mem_closedBall_zero_iff.2 (by linarith)
    rw [hreadw z (hT46 hmem), χ₀.one_of_mem_closedBall hmem, sub_self, zero_smul, zero_add,
      one_smul]
  have hball32 : closedBall (0 : Space) 32 ⊆ Φ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hT50
  have hroom32 : ∀ z : Space, ‖z‖ < 32 → z ∈ bendRoom := fun z hz =>
    interior_subset (mem_interior_bendRoom (by linarith))
  -- the new zeros
  have hax : ∀ u : ℝ, |u| = 1 → ‖axisPoint u‖ < 32 := fun u hu => by
    rw [norm_axisPoint, hu]; norm_num
  have haxR : ∀ u : ℝ, |u| = 1 → Φ.symm (axisPoint u) ∈ R := fun u hu =>
    mem_image_of_mem _ (hroom32 _ (hax u hu))
  have haxK : ∀ u : ℝ, |u| = 1 → Φ.symm (axisPoint u) ∈ K := fun u hu =>
    mem_image_of_mem _ (mem_closedBall_zero_iff.2 ((hax u hu).le.trans (by norm_num)))
  have hold : ∀ q, D.field q = 0 → q ∉ R := fun q hq => h.notMem_of_eq_zero hq
  have haR : ∀ i, D.lowerZero i ∉ R := fun i => hold _ ((hzero _).2 (.inl ⟨i, rfl⟩))
  have hbR : ∀ j, D.upperZero j ∉ R := fun j => hold _ ((hzero _).2 (.inr ⟨j, rfl⟩))
  have hKR' : K ⊆ R := hKR.trans interior_subset
  have hpm : Φ.symm (axisPoint 1) ≠ Φ.symm (axisPoint (-1)) := fun e => by
    have h1 := congrArg Φ e
    rw [show Φ (Φ.symm (axisPoint 1)) = axisPoint 1 from
        Φ.right_inv' (hroom (hroom32 _ (hax 1 abs_one))),
      show Φ (Φ.symm (axisPoint (-1))) = axisPoint (-1) from
        Φ.right_inv' (hroom (hroom32 _ (hax (-1) (by simp))))] at h1
    have h2 := congrArg (fun p : Space => p 0) h1
    simp [axisPoint] at h2
    norm_num at h2
  -- increase
  have hincK : ∀ z ∈ closedBall (0 : Space) 50, z ≠ axisPoint 1 → z ≠ axisPoint (-1) →
      0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (Φ.symm z) (w (Φ.symm z))) := by
    intro z hz hz1 hz2
    have hzt := hT50 hz
    have hq : Φ.symm z ∈ Φ.source := Φ.map_target' hzt
    have e : Φ (Φ.symm z) = z := Φ.right_inv' hzt
    have hev : ∀ {g : M → ℝ} {G : Space → ℝ}, (∀ x ∈ bendRoom, g (Φ.symm x) = G x) →
        g =ᶠ[𝓝 (Φ.symm z)] G ∘ Φ := fun {g G} hgG => by
      filter_upwards [Φ.open_source.mem_nhds hq, (Φ.contMDiffOn.continuousOn.continuousAt
        (Φ.open_source.mem_nhds hq)).preimage_mem_nhds
          (show interior bendRoom ∈ 𝓝 (Φ (Φ.symm z)) by
            rw [e]; exact isOpen_interior.mem_nhds (hball hz))] with x hx hxi
      rw [comp_apply, ← hgG _ (interior_subset hxi)]
      exact congrArg g (Φ.left_inv' hx).symm
    have hdH : DifferentiableAt ℝ (fun x => a * height 1 (-1) 0 x) (Φ (Φ.symm z)) :=
      ((contDiff_const.mul (contDiff_height 1 (-1) 0)).differentiable (by simp)) _
    have h2 := mfderiv_apply_reading Φ (w := w) hq hdH (hev hfroom)
    rw [e] at h2
    rw [h2, hreadw z hzt, fderiv_const_mul ((contDiff_height 1 (-1) 0).differentiable (by simp) z),
      smul_apply, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
    refine mul_pos ha ?_
    have hX : 0 < fderiv ℝ (height 1 (-1) 0) z (birthField z) :=
      fderiv_height_birthField_pos hz1 hz2
    rcases le_or_gt ‖z‖ 46 with hle | hlt
    · rw [χ₀.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hle), sub_self, zero_mul, zero_add,
        one_mul]
      exact hX
    · have hfl : height 1 (-1) 0 =ᶠ[𝓝 z] flat 1 (-1) := by
        filter_upwards [continuous_norm.continuousAt.eventually (eventually_gt_nhds hlt)] with x hx
        exact height_zero_eq_flat 1 (-1) (by nlinarith)
      have hold1 : 0 < fderiv ℝ (height 1 (-1) 0) z (flatRead Φ D.field z) := by
        have hdF : DifferentiableAt ℝ (fun x => a * flat 1 (-1) x) (Φ (Φ.symm z)) :=
          ((contDiff_const.mul (contDiff_flat 1 (-1))).differentiable (by simp)) _
        have h1 := mfderiv_apply_reading Φ (w := D.field) hq hdF (hev heq)
        rw [e, fderiv_const_mul ((contDiff_flat 1 (-1)).differentiable (by simp) z),
          smul_apply, smul_eq_mul] at h1
        have hpos := D.isGradientLike.mfderiv_pos
          (fun h0 => hold _ h0 (hKR' (mem_image_of_mem _ hz)))
          (D.isGradientLike.abs_lt_one_of_interior
            (fun q h0 => D.isGradientLike.abs_lt_one_of_zero h0)
            (isInteriorPoint_of_mem_flat_source hq)).ne
        rw [h1] at hpos
        rw [hfl.fderiv_eq]
        exact (mul_pos_iff_of_pos_left ha).1 hpos
      have hχ1 := χ₀.le_one (x := z)
      rcases eq_or_lt_of_le (χ₀.nonneg (x := z)) with h0 | h0
      · rw [← h0]; simpa using hold1
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hχ1) hold1.le) (mul_pos h0 hX)
  have hwax : ∀ u : ℝ, u = 1 ∨ u = -1 → w (Φ.symm (axisPoint u)) = 0 := fun u hu => by
    have hu1 : |u| = 1 := by rcases hu with rfl | rfl <;> simp
    by_contra hne
    refine flatRead_ne_zero (hroom (hroom32 _ (hax u hu1))) hne ?_
    rw [hread _ (hax u hu1), birthField_eq_zero_iff]
    rcases hu with rfl | rfl <;> simp
  have hgl : IsGradientLike γ w f (Fin.snoc D.lowerZero (Φ.symm (axisPoint 1)))
      (Fin.snoc D.upperZero (Φ.symm (axisPoint (-1)))) := by
    refine ⟨hws, hfs, ⟨Fin.snoc_injective_iff.2 ⟨hainj, fun ⟨i, hi⟩ => haR i (hi ▸ haxR 1 abs_one)⟩,
      Fin.snoc_injective_iff.2 ⟨hbinj, fun ⟨i, hi⟩ => hbR i (hi ▸ haxR (-1) (by simp))⟩, ?_⟩,
      fun q => ?_, ?_, ?_, ⟨fun q => ?_, fun q hq => ?_, fun q hq => ?_, fun i z => ?_⟩,
      fun q hq hwq => ?_,
      fun q => ?_⟩
    · rw [Fin.range_snoc, Fin.range_snoc, disjoint_left]
      rintro q (rfl | ⟨i, rfl⟩) (e | ⟨j, e⟩)
      · exact hpm e
      · exact hbR j (e ▸ haxR 1 abs_one)
      · exact haR i (e ▸ haxR (-1) (by simp))
      · exact disjoint_left.1 habd ⟨i, rfl⟩ ⟨j, e⟩
    · rw [Fin.range_snoc, Fin.range_snoc]
      constructor
      · intro hq
        by_cases hqK : q ∈ K
        · obtain ⟨z, hz, rfl⟩ := hqK
          by_contra hn
          have h1 : z ≠ axisPoint 1 := fun e => hn (.inl (.inl (congrArg Φ.symm e)))
          have h2 : z ≠ axisPoint (-1) := fun e => hn (.inr (.inl (congrArg Φ.symm e)))
          have h3 := hincK z hz h1 h2
          rw [hq] at h3
          exact h3.ne' (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (Φ.symm z)).map_zero
        · rw [hwout q hqK] at hq
          rcases (hzero q).1 hq with hq | hq
          exacts [.inl (.inr hq), .inr (.inr hq)]
      · rintro ((rfl | hq) | (rfl | hq))
        · exact hwax 1 (.inl rfl)
        · rw [hwout q fun hqK => hold q ((hzero q).2 (.inl hq)) (hKR' hqK)]
          exact (hzero q).2 (.inl hq)
        · exact hwax (-1) (.inr rfl)
        · rw [hwout q fun hqK => hold q ((hzero q).2 (.inr hq)) (hKR' hqK)]
          exact (hzero q).2 (.inr hq)
    · refine Fin.lastCases ?_ fun i => ?_
      · rw [Fin.snoc_last]
        refine ⟨hasStandardZero_axisPoint Φ hball32 hread (.inl ⟨rfl, rfl⟩), ?_⟩
        rw [hfroom _ (hroom32 _ (hax 1 abs_one)), height_eq_of_norm_le (hax 1 abs_one).le]
        exact mul_neg_of_pos_of_neg ha (by simp [axisPoint]; norm_num)
      · rw [Fin.snoc_castSucc]
        exact ⟨(hlz i).1.congr_on_open hKc.isOpen_compl (fun hK => haR i (hKR' hK)) hwout,
          (hfout _ fun hK => haR i (hKR' (hK46K hK))).symm ▸ (hlz i).2⟩
    · refine Fin.lastCases ?_ fun j => ?_
      · rw [Fin.snoc_last]
        refine ⟨hasStandardZero_axisPoint Φ hball32 hread (.inr ⟨rfl, rfl⟩), ?_⟩
        rw [hfroom _ (hroom32 _ (hax (-1) (by simp))),
          height_eq_of_norm_le (hax (-1) (by simp)).le]
        exact mul_pos ha (by simp [axisPoint]; norm_num)
      · rw [Fin.snoc_castSucc]
        exact ⟨(huz j).1.congr_on_open hKc.isOpen_compl (fun hK => hbR j (hKR' hK)) hwout,
          (hfout _ fun hK => hbR j (hKR' (hK46K hK))).symm ▸ (huz j).2⟩
    · by_cases hq : q ∈ Φ.symm '' closedBall (0 : Space) 46
      · obtain ⟨z, hz, rfl⟩ := hq
        rw [hfroom z (interior_subset (hball (closedBall_subset_closedBall (by norm_num) hz))),
          mem_Icc, ← abs_le, abs_mul, abs_of_pos ha]
        nlinarith [mul_le_mul_of_nonneg_left (abs_height_le (mem_closedBall_zero_iff.1 hz)) ha.le]
      · rw [hfout q hq]; exact hrange q
    · rw [hfout q fun hK => hbdK q
        (by rw [γ.boundary_eq]; exact .inl (.inl (.inr hq))) (hK46K hK)]
      exact hminus q hq
    · rw [hfout q fun hK => hbdK q
        (by rw [γ.boundary_eq]; exact .inl (.inl (.inl hq))) (hK46K hK)]
      exact hplus q hq
    · show f (γ.collar i (z, 0)) = 0
      rw [hfout _ fun hK => hbdK _ (γ.collar_subset i ⟨(z, 0), rfl⟩) (hK46K hK)]
      exact hsut i z
    · by_cases hqK : q ∈ K
      · obtain ⟨z, hz, rfl⟩ := hqK
        exact hincK z hz (fun e => hwq (e ▸ hwax 1 (.inl rfl)))
          fun e => hwq (e ▸ hwax (-1) (.inr rfl))
      · have hev : f =ᶠ[𝓝 q] D.height := eventually_of_mem (hKc.isOpen_compl.mem_nhds hqK)
          fun x hx => hfout x fun hK => hx (hK46K hK)
        rw [hev.mfderiv_eq, hwout q hqK]
        exact hinc q hq (hwout q hqK ▸ hwq)
    · by_cases hb : q ∈ (𝓡∂ 3).boundary M
      · rw [hwout q (hbdK q hb)]; exact hbv q
      · have hbR : ∀ x ∈ γ.rMinus ∪ γ.rPlus, x ∈ (𝓡∂ 3).boundary M := fun x hx => by
          rw [γ.boundary_eq]
          exact .inl (.inl hx.symm)
        exact ⟨fun hq => absurd (hbR _ (.inr hq.1)) hb, fun hq => absurd (hbR _ (.inl hq.1)) hb,
          fun i z t _ hc => absurd (hc ▸ γ.collar_subset i (mem_range_self (z, t))) hb⟩
  refine ⟨w, f, hgl, hfroom, hfout, hwout, fun i => ?_, fun j => ?_, ?_, ?_⟩
  · rw [ascendingTrace_eq_of_avoid hf hfs
      (fun c t hc => D.isGradientLike.mfderiv_nonneg_of_curve hc)
      (fun c t hc => hgl.mfderiv_nonneg_of_curve hc) hRc hKR
      (fun q hq => hfout q fun hK => hq (hK46K hK)) hwout (haR i) (hld i), D.range_lower,
      D.range_inclusion]
    exact Set.ext fun q => ⟨fun hq => ⟨⟨hq.1, hq.2.1⟩, hq.2.2⟩, fun hq => ⟨hq.1.1, hq.1.2, hq.2⟩⟩
  · rw [ascendingTrace_eq_of_avoid (f₁ := fun q => -D.height q) (w₁ := fun q => -D.field q)
      hf.neg hfs.neg (fun c t hc => D.isGradientLike.mfderiv_nonneg_of_curve_neg hc)
      (fun c t hc => hgl.mfderiv_nonneg_of_curve_neg hc) hRc hKR
      (fun q hq => congrArg Neg.neg (hfout q fun hK => hq (hK46K hK)))
      (fun q hq => congrArg Neg.neg (hwout q hq)) (hbR j) (fun c hc hct h0 => by
        simpa using hud j _ (isMIntegralCurveOn_reverse hc)
          (hct.comp (by simpa using tendsto_neg_atTop_atBot (G := ℝ))) (by simpa using h0)),
      D.range_upper, D.range_inclusion]
    exact Set.ext fun q => mem_ascendingTrace_neg.trans
      ⟨fun hq => ⟨⟨hq.1, hq.2.1⟩, hq.2.2⟩, fun hq => ⟨hq.1.1, hq.1.2, hq.2⟩⟩
  · exact ascendingTrace_model Φ hfs (fun c t hc => hgl.mfderiv_nonneg_of_curve hc) ha hball32
      hread fun z hz => hfroom z (hroom32 z hz)
  · set S := birthSwap.toContinuousLinearEquiv.toDiffeomorph.toPartialDiffeomorph
    set Φ' := Φ.trans S
    have hsymm : ∀ z : Space, Φ'.symm z = Φ.symm (birthSwap z) := fun z => by
      show Φ.symm (birthSwap.symm z) = _
      rw [show birthSwap.symm z = birthSwap z from
        birthSwap.injective (by rw [birthSwap.apply_symm_apply, birthSwap_birthSwap])]
    have htgt : closedBall (0 : Space) 32 ⊆ Φ'.target := fun z hz => by
      refine ⟨mem_univ _, hball32 ?_⟩
      rw [mem_closedBall_zero_iff] at hz ⊢
      exact (birthSwap.symm.norm_map z).le.trans hz
    have hn : ∀ z : Space, ‖z‖ < 32 → ‖birthSwap z‖ < 32 := fun z hz => by
      rwa [birthSwap.norm_map]
    have hread' : ∀ z : Space, ‖z‖ < 32 →
        flatRead Φ' (fun q => -w q) z = birthField z := fun z hz => by
      have hzt : birthSwap z ∈ Φ.target := hroom (hroom32 _ (hn z hz))
      have hq : Φ.symm (birthSwap z) ∈ Φ.source := Φ.map_target' hzt
      have hr : mfderiv (𝓡∂ 3) (𝓡 3) Φ (Φ.symm (birthSwap z)) (w (Φ.symm (birthSwap z))) =
          birthField (birthSwap z) := hread _ (hn z hz)
      show mfderiv (𝓡∂ 3) (𝓡 3) (birthSwap ∘ Φ) (Φ'.symm z) (-w (Φ'.symm z)) = _
      rw [hsymm, mfderiv_comp (g := birthSwap) (Φ.symm (birthSwap z))
        (birthSwap.toContinuousLinearEquiv.toDiffeomorph.contMDiff.mdifferentiableAt (by simp))
        (Φ.mdifferentiableAt (by simp) hq)]
      show mfderiv 𝓘(ℝ, Space) 𝓘(ℝ, Space) birthSwap _
        (mfderiv (𝓡∂ 3) (𝓡 3) Φ (Φ.symm (birthSwap z)) (-w (Φ.symm (birthSwap z)))) = _
      rw [(mfderiv (𝓡∂ 3) (𝓡 3) Φ (Φ.symm (birthSwap z))).map_neg, hr, birthField_birthSwap]
      erw [neg_neg]
      rw [mfderiv_eq_fderiv]
      show fderiv ℝ birthSwap.toContinuousLinearEquiv _ (birthSwap (birthField z)) = _
      rw [ContinuousLinearEquiv.fderiv]
      exact birthSwap_birthSwap _
    have e1 := ascendingTrace_model Φ' (f := fun q => -f q) hfs.neg
      (fun c t hc => hgl.mfderiv_nonneg_of_curve_neg hc) ha htgt hread' fun z hz => by
        rw [hsymm, hfroom _ (hroom32 _ (hn z hz)), height_birthSwap]; ring
    rw [hsymm, birthSwap_axisPoint] at e1
    rw [e1, image_image]
    exact image_congr fun z _ => hsymm z

end Sutured.Moves

end
