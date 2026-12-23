/-
Vector fields along a surface in the solid cylinder.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.Wall
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A field that climbs along a surface near the two discs

A surface in the solid cylinder that is transverse to its boundary is transverse to all horizontal
slices near the two discs.  So there is a smooth field with vertical component `1` which is tangent
to the surface there, and which is vertical on the side wall.

## Main definitions

* `ComparisonTheorems.WehrliEmbedded.StartsIn C q v`: a curve in `C` starts at `q` with velocity `v`.
* `ComparisonTheorems.WehrliEmbedded.IsTangentTo C q v`: the vector `v` is tangent to `C` at `q`.

## Main results

* `ComparisonTheorems.WehrliEmbedded.exists_climbing_field`: the field.
-/

open Set Metric Filter Topology Function BarNatan.CylinderCobordism
open scoped ContDiff Manifold

namespace ComparisonTheorems.WehrliEmbedded

variable {C : Set (ℂ × ℝ)} {q v : ℂ × ℝ}

/-- A curve starts at the point `q`, stays in the set `C` for a short time and has the velocity `v`
at `q`. -/
def StartsIn (C : Set (ℂ × ℝ)) (q v : ℂ × ℝ) : Prop :=
  ∃ γ : ℝ → ℂ × ℝ, γ 0 = q ∧ (∀ᶠ s in 𝓝[>] 0, γ s ∈ C) ∧ HasDerivWithinAt γ v (Ici 0) 0

/-- The vector `v` is tangent to the set `C` at the point `q`: the derivative in this direction of
every smooth function that vanishes on `C` near `q` is zero. -/
def IsTangentTo (C : Set (ℂ × ℝ)) (q v : ℂ × ℝ) : Prop :=
  ∀ g : ℂ × ℝ → ℝ, ContDiff ℝ ∞ g → (∀ᶠ x in 𝓝[C] q, g x = 0) → fderiv ℝ g q v = 0

/-- The velocity of a curve in a set is tangent to the set. -/
theorem StartsIn.isTangentTo (h : StartsIn C q v) (hq : q ∈ C) : IsTangentTo C q v := by
  obtain ⟨γ, rfl, hγ, hγ'⟩ := h
  intro g hg h0
  have h1 : HasDerivWithinAt (g ∘ γ) (fderiv ℝ g (γ 0) v) (Ici 0) 0 :=
    ((hg.differentiable (by simp) (γ 0)).hasFDerivAt).comp_hasDerivWithinAt 0 hγ'
  have hc : Tendsto γ (𝓝[>] 0) (𝓝[C] γ 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hγ'.continuousWithinAt.tendsto.mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self), hγ⟩
  have h2 : HasDerivWithinAt (g ∘ γ) 0 (Ici 0) 0 := by
    refine (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)).congr_of_eventuallyEq ?_
      (h0.self_of_nhdsWithin hq)
    rw [← Ioi_insert, nhdsWithin_insert]
    exact eventually_sup.2 ⟨by simpa using h0.self_of_nhdsWithin hq, hc.eventually h0⟩
  exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h1 h2

/-- The negative of a tangent vector is tangent. -/
theorem IsTangentTo.neg (h : IsTangentTo C q v) : IsTangentTo C q (-v) := fun g hg h0 => by
  rw [map_neg, h g hg h0, neg_zero]

/-- The directions in which the tangent vectors with a given vertical component point form a convex
set. -/
theorem convex_isTangentTo (C : Set (ℂ × ℝ)) (q : ℂ × ℝ) :
    Convex ℝ {x : ℂ | IsTangentTo C q (x, 1)} := by
  intro x hx y hy a b _ _ hab g hg h0
  have e : ((a • x + b • y, 1) : ℂ × ℝ) = a • (x, (1 : ℝ)) + b • (y, (1 : ℝ)) := by
    ext1
    · rfl
    · simp [hab]
  rw [e, map_add, map_smul, map_smul, hx g hg h0, hy g hg h0, smul_zero, smul_zero, add_zero]

/-- A function with positive derivative grows at first. -/
theorem eventually_lt_of_hasDerivWithinAt {u : ℝ → ℝ} {u' : ℝ} (h : HasDerivWithinAt u u' (Ici 0) 0)
    (hu : 0 < u') : ∀ᶠ s in 𝓝[>] 0, u 0 < u s := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 h.Ioi_of_Ici
  filter_upwards [h1.eventually (eventually_gt_nhds hu), self_mem_nhdsWithin] with s hs hs0
  rw [slope_def_field, sub_zero] at hs
  exact sub_pos.1 ((div_pos_iff_of_pos_right hs0).1 hs)

/-- A curve that starts in the inside of the cylinder, or leaves one of the two discs inwards, stays
in the cylinder for a short time. -/
theorem eventually_mem_solidCylinder {γ : ℝ → ℂ × ℝ} (h : HasDerivWithinAt γ v (Ici 0) 0)
    (hn : ‖(γ 0).1‖ < 1) (ht : (γ 0).2 ∈ Icc (0 : ℝ) 1) (h0 : (γ 0).2 = 0 → 0 < v.2)
    (h1 : (γ 0).2 = 1 → v.2 < 0) : ∀ᶠ s in 𝓝[>] 0, γ s ∈ solidCylinder := by
  have hc : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0)) :=
    h.continuousWithinAt.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hd : HasDerivWithinAt (fun s => (γ s).2) v.2 (Ici 0) 0 := h.snd
  have hlo : ∀ᶠ s in 𝓝[>] 0, 0 ≤ (γ s).2 := by
    rcases ht.1.eq_or_lt with e | e
    · filter_upwards [eventually_lt_of_hasDerivWithinAt hd (h0 e.symm)] with s hs
      exact e.trans_le hs.le
    · exact (hc.eventually (continuous_snd.continuousAt.eventually (eventually_gt_nhds e))).mono
        fun s hs => hs.le
  have hhi : ∀ᶠ s in 𝓝[>] 0, (γ s).2 ≤ 1 := by
    rcases ht.2.eq_or_lt with e | e
    · filter_upwards [eventually_lt_of_hasDerivWithinAt hd.neg (neg_pos.2 (h1 e))] with s hs
      exact (neg_lt_neg_iff.1 hs).le.trans e.le
    · exact (hc.eventually (continuous_snd.continuousAt.eventually (eventually_lt_nhds e))).mono
        fun s hs => hs.le
  filter_upwards [hlo, hhi, hc.eventually
    ((continuous_norm.comp continuous_fst).continuousAt.eventually (eventually_lt_nhds hn))]
    with s h1 h2 h3
  exact ⟨mem_closedBall_zero_iff.2 (le_of_lt h3), h1, h2⟩

/-- Near `q` the set `C` is the part in the cylinder of the zero set of `g`. -/
def IsEquation (C : Set (ℂ × ℝ)) (q : ℂ × ℝ) (g : ℂ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ g ∧ ∀ᶠ x in 𝓝 q, x ∈ C ↔ x ∈ solidCylinder ∧ g x = 0

/-- **Tangent vectors are velocities.** -/
theorem startsIn_of_isEquation {g : ℂ × ℝ → ℝ} (hg : IsEquation C q g) (hq : q ∈ C)
    (hne : fderiv ℝ g q ≠ 0) (hv : fderiv ℝ g q v = 0) (hn : ‖q.1‖ < 1) (h0 : q.2 = 0 → 0 < v.2)
    (h1 : q.2 = 1 → v.2 < 0) : StartsIn C q v := by
  have hf : HasStrictFDerivAt g (fderiv ℝ g q) q := hg.1.contDiffAt.hasStrictFDerivAt (by simp)
  have hr : (fderiv ℝ g q).range = ⊤ := LinearMap.range_eq_top.2
    (LinearMap.surjective (f := (fderiv ℝ g q).toLinearMap) fun h =>
      hne (ContinuousLinearMap.ext fun v => congr($h v)))
  let w : (fderiv ℝ g q).ker := ⟨v, hv⟩
  let γ : ℝ → ℂ × ℝ := fun s => hf.implicitFunction g _ hr (g q) (s • w)
  have hγ0 : γ 0 = q := by simp [γ]
  have hγ : HasDerivAt γ v 0 := by
    have h2 : HasDerivAt (fun s : ℝ => s • w) w 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
    have h3 := (hf.to_implicitFunction hr).hasFDerivAt
    rw [← zero_smul ℝ w] at h3
    exact h3.comp_hasDerivAt (0 : ℝ) h2
  have hq' := hg.2.self_of_nhds.1 hq
  refine ⟨γ, hγ0, ?_, hγ.hasDerivWithinAt⟩
  have hz : ∀ᶠ s in 𝓝 (0 : ℝ), g (γ s) = g q := by
    have h2 : Tendsto (fun s : ℝ => (g q, s • w)) (𝓝 0) (𝓝 (g q, 0)) := by
      have : Continuous fun s : ℝ => (g q, s • w) := by fun_prop
      simpa using this.tendsto 0
    exact h2.eventually (hf.map_implicitFunction_eq hr)
  have hcont : Tendsto γ (𝓝 0) (𝓝 q) := by
    simpa only [hγ0] using hγ.continuousAt.tendsto
  filter_upwards [nhdsWithin_le_nhds hz, nhdsWithin_le_nhds (hcont.eventually hg.2),
    eventually_mem_solidCylinder hγ.hasDerivWithinAt (by rwa [hγ0]) (by rw [hγ0]; exact hq'.1.2)
      (by rwa [hγ0]) (by rwa [hγ0])] with s h2 h3 h4
  exact h3.2 ⟨h4, h2.trans hq'.2⟩

/-- The surface `C` is transverse near `q` to the horizontal discs, and on the side wall to the
horizontal circles. -/
def IsHorizontallyRegular (C : Set (ℂ × ℝ)) (q : ℂ × ℝ) : Prop :=
  ∃ (U : Set (ℂ × ℝ)) (g : ℂ × ℝ → ℝ), IsOpen U ∧ q ∈ U ∧ ContDiff ℝ ∞ g ∧
    (∀ x ∈ U, ∃ v : ℂ, IsTangentToDisc x.1 v ∧ fderiv ℝ g x (v, 0) ≠ 0) ∧
    C ∩ U = {x | x ∈ U ∧ x ∈ solidCylinder ∧ g x = 0}

/-- The points with this property form an open set. -/
theorem isOpen_isHorizontallyRegular (C : Set (ℂ × ℝ)) : IsOpen {q | IsHorizontallyRegular C q} :=
  isOpen_iff_mem_nhds.2 fun _ ⟨U, g, hU, hq, h⟩ =>
    mem_of_superset (hU.mem_nhds hq) fun _ hx => ⟨U, g, hU, hx, h⟩

/-- A neat surface is transverse to the horizontal discs at the points of the two discs. -/
theorem isHorizontallyRegular_of_isNeatSurface (hC : IsNeatSurface C) (hq : q ∈ C)
    (ht : q.2 = 0 ∨ q.2 = 1) (hn : ‖q.1‖ ≤ 1) : IsHorizontallyRegular C q := by
  obtain ⟨U, g, hU, hqU, hg, hv, heq⟩ := hC q hq
  obtain ⟨v, hvt, hne⟩ := hv q hqU
  have hv2 : v = (v.1, 0) := Prod.ext rfl (hvt.2 ht)
  have hcont : ∀ w : ℂ × ℝ → ℂ, Continuous w →
      IsOpen (U ∩ {x | fderiv ℝ g x (w x, 0) ≠ 0}) := fun w hw =>
    hU.inter (isOpen_ne_fun ((hg.continuous_fderiv (by simp)).clm_apply
      (hw.prodMk continuous_const)) continuous_const)
  have hsub : ∀ V : Set (ℂ × ℝ), C ∩ (U ∩ V) = {x | x ∈ U ∩ V ∧ x ∈ solidCylinder ∧ g x = 0} :=
    fun V => by
      rw [← inter_assoc, heq]
      ext x
      exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  rcases hn.eq_or_lt with h1 | h1
  · refine ⟨_, g, hcont (fun x => Complex.I * x.1) (by fun_prop), ⟨hqU, fun h0 => hne ?_⟩, hg,
      fun x hx => ⟨Complex.I * x.1, fun _ => ?_, hx.2⟩, hsub _⟩
    · have h2 : v.1 = (q.1.re * v.1.im - q.1.im * v.1.re) • (Complex.I * q.1) := by
        have h3 : q.1.re * q.1.re + q.1.im * q.1.im = 1 := by
          rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h1, one_pow]
        have h4 := hvt.1 h1
        apply Complex.ext
        · simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im]
          linear_combination (-v.1.re) * h3 + q.1.re * h4
        · simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im]
          linear_combination (-v.1.im) * h3 + q.1.im * h4
      have h5 : ((v.1, 0) : ℂ × ℝ) =
          (q.1.re * v.1.im - q.1.im * v.1.re) • ((Complex.I * q.1, 0) : ℂ × ℝ) :=
        Prod.ext h2 (by simp)
      rw [hv2, h5, map_smul, h0, smul_zero]
    · simp only [Complex.I_mul_re, Complex.I_mul_im]
      ring
  · refine ⟨U ∩ ({x | fderiv ℝ g x (v.1, 0) ≠ 0} ∩ {x | ‖x.1‖ < 1}), g, ?_,
      ⟨hqU, fun h0 => hne (by rw [hv2]; exact h0), h1⟩, hg,
      fun x hx => ⟨v.1, fun h => absurd h (ne_of_lt hx.2.2), hx.2.1⟩, hsub _⟩
    rw [← inter_assoc]
    exact (hcont (fun _ => v.1) continuous_const).inter
      (isOpen_lt (by fun_prop) continuous_const)

/-- Near the point `q` there is a smooth field with vertical component `1` which is tangent to the
surface `C` and vertical on the side wall. -/
def HasLocalField (C : Set (ℂ × ℝ)) (q : ℂ × ℝ) : Prop :=
  ∃ N ∈ 𝓝 q, ∃ ν : ℂ × ℝ → ℂ, ContDiffOn ℝ ∞ ν N ∧ ∀ x ∈ N, x ∈ solidCylinder →
    (x ∈ C → IsTangentTo C x (ν x, 1)) ∧ (‖x.1‖ = 1 → ν x = 0)

/-- Off the surface the field is vertical. -/
theorem hasLocalField_of_notMem (hC : IsClosed C) (hq : q ∉ C) : HasLocalField C q :=
  ⟨Cᶜ, hC.isOpen_compl.mem_nhds hq, fun _ => 0, contDiffOn_const,
    fun _ hx _ => ⟨fun h => absurd h hx, fun _ => rfl⟩⟩

/-- The field near a point of the surface off the side wall. -/
theorem IsHorizontallyRegular.hasLocalField (h : IsHorizontallyRegular C q) (hn : ‖q.1‖ < 1) :
    HasLocalField C q := by
  obtain ⟨U, g, hU, hqU, hg, hv, heq⟩ := h
  obtain ⟨v, -, hne⟩ := hv q hqU
  have hd : ∀ w : ℂ × ℝ, ContDiff ℝ ∞ fun x => fderiv ℝ g x w := fun w =>
    (hg.fderiv_right (by simp)).clm_apply contDiff_const
  refine ⟨U ∩ {x | fderiv ℝ g x (v, 0) ≠ 0} ∩ {x | ‖x.1‖ < 1},
    ((hU.inter (isOpen_ne_fun (hd _).continuous continuous_const)).inter
      (isOpen_lt (by fun_prop) continuous_const)).mem_nhds ⟨⟨hqU, hne⟩, hn⟩,
    fun x => -(fderiv ℝ g x (0, 1) / fderiv ℝ g x (v, 0)) • v,
    (((hd _).contDiffOn.div (hd _).contDiffOn fun x hx => hx.1.2).neg).smul contDiffOn_const,
    fun x hx hxc => ⟨fun hxC => ?_, fun h => absurd h (ne_of_lt hx.2)⟩⟩
  set w : ℂ × ℝ := (-(fderiv ℝ g x (0, 1) / fderiv ℝ g x (v, 0)) • v, 1)
  have hw : fderiv ℝ g x w = 0 := by
    have e : w = -(fderiv ℝ g x (0, 1) / fderiv ℝ g x (v, 0)) • ((v, 0) : ℂ × ℝ) + (0, 1) := by
      ext1
      · simp [w]
      · simp [w]
    rw [e, map_add, map_smul, smul_eq_mul, neg_mul, div_mul_cancel₀ _ hx.1.2, neg_add_cancel]
  have hE : IsEquation C x g := ⟨hg, by
    filter_upwards [hU.mem_nhds hx.1.1] with y hy
    have h1 : y ∈ C ∩ U ↔ y ∈ {x | x ∈ U ∧ x ∈ solidCylinder ∧ g x = 0} := by rw [heq]
    exact ⟨fun h => (h1.1 ⟨h, hy⟩).2, fun h => (h1.2 ⟨hy, h⟩).1⟩⟩
  have hne' : fderiv ℝ g x ≠ 0 := fun h => hx.1.2 (by rw [h]; rfl)
  by_cases h1 : x.2 = 1
  · rw [← neg_neg w]
    refine ((startsIn_of_isEquation hE hxC hne' (v := -w) (by rw [map_neg, hw, neg_zero]) hx.2
      (fun h => ?_) fun _ => ?_).isTangentTo hxC).neg
    · rw [h] at h1
      norm_num at h1
    · show -(1 : ℝ) < 0
      norm_num
  · exact (startsIn_of_isEquation hE hxC hne' hw hx.2 (fun _ => one_pos)
      fun h => absurd h h1).isTangentTo hxC

/-- The field near a point of the side wall. -/
theorem hasLocalField_of_norm_eq_one {B T₀ T₁ : Set ℂ} (hC : IsCobordism B T₀ T₁ C) (hq : q ∈ C)
    (hn : ‖q.1‖ = 1) : HasLocalField C q := by
  obtain ⟨δ, f, hδ, hδ1, hf, hf1, -, hfC⟩ := exists_wall_graphs hC one_pos
  obtain ⟨⟨hBf, -, -, -, hB⟩, -, -, -, -, -, -, hw⟩ := id hC
  have hBn : ∀ p ∈ B, ‖p‖ = 1 := fun p hp => mem_sphere_zero_iff_norm.1 (hB.symm.subset hp).2
  obtain ⟨b, t₀⟩ := q
  obtain ⟨hb, ht₀⟩ := (hw b t₀ hn).1 hq
  have hb0 : b ≠ 0 := norm_ne_zero_iff.1 (by rw [hBn b hb]; exact one_ne_zero)
  -- near the point only the strip over `b` is met
  have hstrip : ∀ᶠ x : ℂ × ℝ in 𝓝 (b, t₀), ∀ b' ∈ B, b' ≠ b →
      x.1 ≠ ‖x.1‖ * (b' * Complex.exp (f b' (‖x.1‖, x.2) * Complex.I)) := by
    refine (Filter.eventually_all_finite hBf).2 fun b' hb' => ?_
    by_cases h : b' = b
    · exact Eventually.of_forall fun _ h' => absurd h h'
    have hc : Continuous fun x : ℂ × ℝ =>
        (‖x.1‖ : ℂ) * (b' * Complex.exp (f b' (‖x.1‖, x.2) * Complex.I)) := by
      have := (hf b' hb').continuous
      fun_prop
    have h0 : (b, t₀).1 ≠ (‖(b, t₀).1‖ : ℂ) *
        (b' * Complex.exp (f b' (‖(b, t₀).1‖, (b, t₀).2) * Complex.I)) := by
      simp only [hBn b hb, hf1 b' hb' t₀ ht₀]
      simpa using Ne.symm h
    filter_upwards [(continuous_fst.continuousAt.ne_iff_eventually_ne hc.continuousAt).1 h0]
      with x hx _ using hx
  have hr : ∀ᶠ x : ℂ × ℝ in 𝓝 (b, t₀), 1 - δ < ‖x.1‖ :=
    (continuous_norm.comp continuous_fst).continuousAt.eventually
      (eventually_gt_nhds (by show 1 - δ < ‖b‖; rw [hBn b hb]; linarith))
  let ν : ℂ × ℝ → ℂ := fun x => fderiv ℝ (f b) (‖x.1‖, x.2) (0, 1) • (Complex.I * x.1)
  refine ⟨_, (hstrip.and hr), ν, fun x hx => ?_, fun x hx hxc => ⟨fun hxC => ?_, fun h1 => ?_⟩⟩
  · have h0 : x.1 ≠ 0 := norm_pos_iff.1 (lt_trans (by linarith) hx.2)
    have h1 : ContDiffAt ℝ ∞ (fun x : ℂ × ℝ => (‖x.1‖, x.2)) x :=
      (contDiffAt_fst.norm ℝ h0).prodMk contDiffAt_snd
    have h2 : ContDiff ℝ ∞ fun y : ℝ × ℝ => fderiv ℝ (f b) y (0, 1) :=
      ((hf b hb).fderiv_right (by simp)).clm_apply contDiff_const
    exact ((h2.contDiffAt.comp x h1).smul (contDiffAt_const.mul contDiffAt_fst)).contDiffWithinAt
  · obtain ⟨z, t⟩ := x
    obtain ⟨hx1, hx2⟩ := hx
    dsimp only at hx1 hx2
    obtain ⟨hz1, ht⟩ := hxc
    rw [mem_closedBall_zero_iff] at hz1
    dsimp only at hz1 ht
    have hz0 : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith : (0 : ℝ) < ‖z‖).ne'
    have hzr : ‖z‖ ∈ Icc (1 - δ) 1 := ⟨hx2.le, hz1⟩
    have hzw : ‖z / ‖z‖‖ = 1 := by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (by exact_mod_cast hz0)]
    have hmul : (‖z‖ : ℂ) * (z / ‖z‖) = z := mul_div_cancel₀ z hz0
    have hstr : z = ‖z‖ * (b * Complex.exp (f b (‖z‖, t) * Complex.I)) := by
      obtain ⟨b', hb', e⟩ := (hfC ‖z‖ hzr t ht _ hzw).1 (by rwa [hmul])
      have e' : z = ‖z‖ * (b' * Complex.exp (f b' (‖z‖, t) * Complex.I)) := by rw [← e, hmul]
      by_cases h : b' = b
      · rwa [h] at e'
      · exact absurd e' (hx1 b' hb' h)
    let γ : ℝ → ℂ × ℝ := fun s =>
      (‖z‖ * (b * Complex.exp (f b (‖z‖, t + s) * Complex.I)), t + s)
    have hγ0 : γ 0 = (z, t) := by
      simp only [γ, add_zero]
      rw [← hstr]
    have hγC : ∀ s, t + s ∈ Icc (0 : ℝ) 1 → γ s ∈ C := fun s hs =>
      (hfC ‖z‖ hzr _ hs _ (by rw [norm_mul, hBn b hb, Complex.norm_exp_ofReal_mul_I, one_mul])).2
        ⟨b, hb, rfl⟩
    have hγ : HasDerivAt γ (ν (z, t), 1) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => (‖z‖, t + s)) ((0 : ℝ), (1 : ℝ)) 0 :=
        HasDerivAt.prodMk (hasDerivAt_const _ _) ((hasDerivAt_id _).const_add t)
      have h2 : HasDerivAt (fun s : ℝ => f b (‖z‖, t + s)) (fderiv ℝ (f b) (‖z‖, t) (0, 1)) 0 := by
        have h3 := (((hf b hb).differentiable (by simp)) (‖z‖, t + 0)).hasFDerivAt
        have h4 := h3.comp_hasDerivAt (0 : ℝ) h1
        rwa [add_zero] at h4
      have h3 := (((h2.ofReal_comp.mul_const Complex.I).cexp.const_mul b).const_mul (‖z‖ : ℂ))
      refine (HasDerivAt.prodMk h3 ((hasDerivAt_id (0 : ℝ)).const_add t)).congr_deriv
        (Prod.ext ?_ rfl)
      show _ = fderiv ℝ (f b) (‖z‖, t) (0, 1) • (Complex.I * z)
      rw [Complex.real_smul]
      simp only [add_zero]
      linear_combination (-(fderiv ℝ (f b) (‖z‖, t) (0, 1) : ℂ) * Complex.I) * hstr
    by_cases h1 : t = 1
    · rw [← neg_neg ((ν (z, t), 1) : ℂ × ℝ)]
      refine (StartsIn.isTangentTo ⟨fun s => γ (-s), by simpa using hγ0, ?_, ?_⟩ hxC).neg
      · filter_upwards [Ioc_mem_nhdsGT one_pos] with s hs
        exact hγC _ ⟨by linarith [hs.2], by linarith [hs.1]⟩
      · have h2 : HasDerivAt (fun s : ℝ => -s) (-1) 0 := hasDerivAt_neg 0
        have h3 : HasDerivAt γ (ν (z, t), 1) (-0) := by rwa [neg_zero]
        simpa [Function.comp_def] using (h3.scomp (0 : ℝ) h2).hasDerivWithinAt
    · refine StartsIn.isTangentTo ⟨γ, hγ0, ?_, hγ.hasDerivWithinAt⟩ hxC
      have h2 : 0 < 1 - t := sub_pos.2 (lt_of_le_of_ne ht.2 h1)
      filter_upwards [Ioc_mem_nhdsGT h2] with s hs
      exact hγC _ ⟨by linarith [hs.1, ht.1], by linarith [hs.2]⟩
  · have h2 : HasDerivAt (fun s : ℝ => f b (1, s)) (fderiv ℝ (f b) (1, x.2) (0, 1)) x.2 :=
      (((hf b hb).differentiable (by simp)) (1, x.2)).hasFDerivAt.comp_hasDerivAt x.2
        (HasDerivAt.prodMk (hasDerivAt_const _ _) (hasDerivAt_id _))
    have h3 : HasDerivWithinAt (fun s : ℝ => f b (1, s)) 0 (Icc 0 1) x.2 :=
      (hasDerivWithinAt_const _ _ (0 : ℝ)).congr (fun s hs => hf1 b hb s hs) (hf1 b hb _ hxc.2)
    show fderiv ℝ (f b) (‖x.1‖, x.2) (0, 1) • _ = (0 : ℂ)
    rw [h1, (uniqueDiffOn_Icc one_pos x.2 hxc.2).eq_deriv _ h2.hasDerivWithinAt h3, zero_smul]

/-- **The climbing field.**  Near the two discs the surface is transverse to the horizontal discs,
and a smooth field with vertical component `1` is tangent to it there and vertical on the side
wall. -/
theorem exists_climbing_field {B T₀ T₁ : Set ℂ} (hC : IsCobordism B T₀ T₁ C) :
    ∃ (ε : ℝ) (ν : ℂ × ℝ → ℂ), 0 < ε ∧ ε < 1 / 2 ∧ ContDiff ℝ ∞ ν ∧
      ∀ x ∈ solidCylinder, x.2 ≤ ε ∨ 1 - ε ≤ x.2 → (x ∈ C → IsHorizontallyRegular C x) ∧
        (x ∈ C → IsTangentTo C x (ν x, 1)) ∧ (‖x.1‖ = 1 → ν x = 0) := by
  obtain ⟨-, -, hCc, hCs, hCn, -, -, hw⟩ := id hC
  -- levels near the two discs
  have hlev : ∀ t₀ : ℝ, t₀ = 0 ∨ t₀ = 1 → ∀ᶠ t in 𝓝 t₀, ∀ z ∈ closedBall (0 : ℂ) 1,
      (z, t) ∈ C → IsHorizontallyRegular C (z, t) := fun t₀ ht₀ => by
    refine (isCompact_closedBall (0 : ℂ) 1).eventually_forall_of_forall_eventually fun z hz => ?_
    have h1 : (z, t₀) ∈ Cᶜ ∪ {q | IsHorizontallyRegular C q} := by
      by_cases h : (z, t₀) ∈ C
      · exact Or.inr
          (isHorizontallyRegular_of_isNeatSurface hCn h ht₀ (mem_closedBall_zero_iff.1 hz))
      · exact Or.inl h
    have h2 := (hCc.isClosed.isOpen_compl.union (isOpen_isHorizontallyRegular C)).mem_nhds h1
    have h3 : Tendsto (fun x : ℝ × ℂ => (x.2, x.1)) (𝓝 (t₀, z)) (𝓝 (z, t₀)) :=
      continuous_swap.tendsto (t₀, z)
    filter_upwards [h3 h2] with x hx hxC
    exact hx.resolve_left fun h => h hxC
  obtain ⟨ε₀, hε₀, h0⟩ := Metric.eventually_nhds_iff.1 (hlev 0 (Or.inl rfl))
  obtain ⟨ε₁, hε₁, h1⟩ := Metric.eventually_nhds_iff.1 (hlev 1 (Or.inr rfl))
  obtain ⟨ε, hε, hεε⟩ := exists_between (lt_min (lt_min hε₀ hε₁) (by norm_num : (0 : ℝ) < 1 / 2))
  rw [lt_min_iff, lt_min_iff] at hεε
  have hreg : ∀ x ∈ solidCylinder, x.2 ≤ ε ∨ 1 - ε ≤ x.2 → x ∈ C → IsHorizontallyRegular C x :=
    fun x hx ht => by
      rcases ht with ht | ht
      · refine h0 (y := x.2) ?_ x.1 hx.1
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.2.1]
        linarith
      · refine h1 (y := x.2) ?_ x.1 hx.1
        rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hx.2.2)]
        linarith
  let S : Set (ℂ × ℝ) := {x | x ∈ solidCylinder ∧ (x.2 ≤ ε ∨ 1 - ε ≤ x.2)}
  have hS : IsClosed S := ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc).isClosed.inter
    ((isClosed_le continuous_snd continuous_const).union
      (isClosed_le continuous_const continuous_snd))
  let F : ℂ × ℝ → Set ℂ := fun x =>
    {c | x ∈ S → (x ∈ C → IsTangentTo C x (c, 1)) ∧ (‖x.1‖ = 1 → c = 0)}
  have hconv : ∀ x, Convex ℝ (F x) := fun x c hc c' hc' a b ha hb hab hx => by
    refine ⟨fun hxC => convex_isTangentTo C x ((hc hx).1 hxC) ((hc' hx).1 hxC) ha hb hab,
      fun h => ?_⟩
    rw [(hc hx).2 h, (hc' hx).2 h, smul_zero, smul_zero, add_zero]
  have hloc : ∀ x, ∃ U ∈ 𝓝 x, ∃ g : ℂ × ℝ → ℂ, ContDiffOn ℝ ∞ g U ∧ ∀ y ∈ U, g y ∈ F y :=
    fun x => by
      by_cases hx : x ∈ S
      · obtain ⟨N, hN, ν, hν, h⟩ : HasLocalField C x := by
          by_cases hxC : x ∈ C
          · rcases (mem_closedBall_zero_iff.1 hx.1.1).eq_or_lt with h | h
            · exact hasLocalField_of_norm_eq_one hC hxC h
            · exact (hreg x hx.1 hx.2 hxC).hasLocalField h
          · exact hasLocalField_of_notMem hCc.isClosed hxC
        exact ⟨N, hN, ν, hν, fun y hy hyS => h y hy hyS.1⟩
      · exact ⟨Sᶜ, hS.isOpen_compl.mem_nhds hx, fun _ => 0, contDiffOn_const,
          fun y hy hyS => absurd hyS hy⟩
  obtain ⟨ν, hν⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := ⊤) 𝓘(ℝ, ℂ × ℝ) hconv
    fun x => (hloc x).imp fun U h => ⟨h.1, h.2.imp fun g hg => ⟨hg.1.contMDiffOn, hg.2⟩⟩
  exact ⟨ε, ν, hε, hεε.2, contMDiff_iff_contDiff.1 ν.contMDiff,
    fun x hx ht => ⟨hreg x hx ht, hν x ⟨hx, ht⟩⟩⟩

end ComparisonTheorems.WehrliEmbedded
