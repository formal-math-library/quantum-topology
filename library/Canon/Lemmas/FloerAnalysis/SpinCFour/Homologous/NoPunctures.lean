/-
Maps to the quaternions without zeros are joined to the constant map off a one-manifold.
-/
import Canon.Lemmas.FloerAnalysis.SpinCFour.Homologous.JoinedOff
import Canon.Lemmas.FloerAnalysis.SpinCFour.Homologous.LevelCurve
import Canon.Lemmas.FloerAnalysis.SpinCFour.Homologous.OneManifoldUnion
import Canon.Lemmas.FloerAnalysis.SpinCFour.Homologous.RegularValue
import Canon.Lemmas.Manifold.BoundarySqueeze
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Maps without zeros, off a one-manifold

A map of a compact oriented four-manifold to the quaternions without zeros, which is `1` off a
compact part of an open set `O`, is joined to the constant map `1` off an embedded one-manifold in
`O`: the preimage of a ray, for a smooth map near the given one and a regular ray.

## Main results

* `FloerAnalysis.exists_joinedOff_one`: the one-manifold, disjoint from a given one.
-/

open Function Set Filter
open scoped Quaternion Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

section Homotopy

variable {X : Type*} [TopologicalSpace X] {O C K : Set X} {q w : X → ℍ[ℝ]}

/-- Nearby maps are joined. -/
theorem joinedOff_of_norm_sub_lt (hw : Continuous w) (hq : Continuous q)
    (h : ∀ x, ‖q x - w x‖ < ‖w x‖) (hK : IsCompact K) (hKO : K ⊆ O) (h1 : ∀ x ∉ K, q x = w x) :
    JoinedOff O ∅ w q := by
  refine ⟨K, fun p => w p.2 + p.1 • (q p.2 - w p.2), hK, hKO, Continuous.continuousOn (by fun_prop),
    fun x _ => ⟨by simp, by simp, fun t ht => ⟨fun h0 => ?_, fun hx => by simp [h1 x hx]⟩⟩⟩
  have h2 : ‖w x‖ = ‖t • (q x - w x)‖ :=
    (congrArg norm (eq_neg_of_add_eq_zero_left h0)).trans (norm_neg _)
  rw [norm_smul, Real.norm_of_nonneg ht.1] at h2
  nlinarith [h x, ht.2, norm_nonneg (q x - w x)]

/-- A map that misses a ray is joined to the constant map `1`. -/
theorem joinedOff_one_of_segment (hq : ContinuousOn q Cᶜ) (hK : IsCompact K) (hKO : K ⊆ O)
    (h1 : ∀ x ∉ K, q x = 1) {c : ℍ[ℝ]} (hc : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • (1 : ℍ[ℝ]) + s • c ≠ 0)
    (h : ∀ x ∉ C, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • q x + s • c ≠ 0) : JoinedOff O C q 1 := by
  refine ⟨K, fun p => ((1 - p.1) • q p.2 + p.1 • c) * ((1 - p.1) • (1 : ℍ[ℝ]) + p.1 • c)⁻¹, hK, hKO,
    ?_, fun x hx => ⟨by simp, ?_, fun t ht => ⟨mul_ne_zero (h x hx t ht) (inv_ne_zero (hc t ht)),
      fun hxK => ?_⟩⟩⟩
  · have h2 : ContinuousOn (fun p : ℝ × X => q p.2) (Icc 0 1 ×ˢ Cᶜ) :=
      hq.comp continuousOn_snd fun p hp => hp.2
    exact (((by fun_prop : ContinuousOn (fun p : ℝ × X => 1 - p.1) _).smul h2).add
      (by fun_prop)).mul (ContinuousOn.inv₀ (by fun_prop) fun p hp => hc _ hp.1)
  · have h2 : c ≠ 0 := by simpa using hc 1 (by simp)
    simp [h2]
  · show ((1 - t) • q x + t • c) * _ = q x
    rw [h1 x hxK]
    exact mul_inv_cancel₀ (hc t ht)

/-- Small pushes keep two disjoint compact sets disjoint. -/
theorem exists_forall_notMem_of_disjoint [T2Space X] {ψ : ℝ → X → X} {τ : ℝ} (hτ : 0 < τ)
    (hψ : ContinuousOn (fun p : ℝ × X => ψ p.1 p.2) (Icc 0 τ ×ˢ univ)) (h0 : ∀ x, ψ 0 x = x)
    {A B : Set X} (hA : IsCompact A) (hB : IsClosed B) (hAB : Disjoint A B) :
    ∃ δ ∈ Ioc 0 τ, ∀ s ∈ Icc 0 δ, ∀ x ∈ A, ψ s x ∉ B := by
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ A, s ∈ Icc 0 τ → ψ s x ∉ B := by
    refine hA.eventually_forall_of_forall_eventually (P := fun s x => s ∈ Icc 0 τ → ψ s x ∉ B)
      fun x hx => ?_
    have h2 : ContinuousWithinAt (fun p : ℝ × X => ψ p.1 p.2) (Icc 0 τ ×ˢ univ) (0, x) :=
      hψ _ ⟨⟨le_rfl, hτ.le⟩, mem_univ x⟩
    have h3 : ψ 0 x ∈ Bᶜ := by
      rw [h0]
      exact disjoint_left.1 hAB hx
    filter_upwards [eventually_nhdsWithin_iff.1 (h2.eventually (hB.isOpen_compl.mem_nhds h3))]
      with p hp hpt
    exact hp ⟨hpt, mem_univ _⟩
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨min (ε / 2) τ, ⟨by positivity, min_le_right _ _⟩, fun s hs x hx => h2 ?_ x hx
    ⟨hs.1, hs.2.trans (min_le_right _ _)⟩⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
  linarith [hs.2.trans (min_le_left _ _)]

end Homotopy

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]

/-- The point where the ray through a quaternion with negative real part meets the space of
quaternions with real part `-1`. -/
def rayPoint (q : ℍ[ℝ]) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-q.imI / q.re, -q.imJ / q.re, -q.imK / q.re]

theorem contDiffOn_rayPoint : ContDiffOn ℝ ∞ rayPoint {q | q.re < 0} := by
  have h (i : Fin 4) : ContDiff ℝ ∞ fun q : ℍ[ℝ] => Quaternion.linearIsometryEquivTuple q i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
      Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv.contDiff
  have h0 : ∀ q ∈ {q : ℍ[ℝ] | q.re < 0}, q.re ≠ 0 := fun q hq => hq.ne
  refine contDiffOn_euclidean.2 fun i => ?_
  fin_cases i
  exacts [(h 1).neg.contDiffOn.div (h 0).contDiffOn h0,
    (h 2).neg.contDiffOn.div (h 0).contDiffOn h0, (h 3).neg.contDiffOn.div (h 0).contDiffOn h0]

variable {b : EuclideanSpace ℝ (Fin 3)}

variable (b) in
/-- The point opposite to `b`, with real part `1`. -/
def antipode : ℍ[ℝ] :=
  ⟨1, -b 0, -b 1, -b 2⟩

theorem re_neg_and_rayPoint_eq_iff {q : ℍ[ℝ]} (hq : q ≠ 0) :
    q.re < 0 ∧ rayPoint q = b ↔ q.re ≤ 0 ∧ q = q.re • antipode b := by
  have he : q = q.re • antipode b ↔ q.re = q.re * 1 ∧ q.imI = q.re * -b 0 ∧ q.imJ = q.re * -b 1 ∧
      q.imK = q.re * -b 2 := Quaternion.ext_iff
  refine ⟨fun ⟨h, hb⟩ => ⟨h.le, he.2 ?_⟩, fun ⟨h, h1⟩ => ?_⟩
  · subst hb
    simp [rayPoint, mul_div_cancel₀ _ h.ne]
  · have h0 : q.re ≠ 0 := fun h0 => hq (by rw [h1, h0, zero_smul])
    obtain ⟨-, h2, h3, h4⟩ := he.1 h1
    refine ⟨lt_of_le_of_ne h h0, ?_⟩
    ext i
    fin_cases i <;> simp [rayPoint, h2, h3, h4, h0]

theorem segment_ne_zero {q : ℍ[ℝ]} (hq : q ≠ 0) (h : ¬ (q.re < 0 ∧ rayPoint q = b)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (1 - s) • q + s • antipode b ≠ 0 := by
  intro he
  rw [re_neg_and_rayPoint_eq_iff hq] at h
  have h1 : (1 - s) * q.re + s * 1 = 0 := congrArg (·.re) he
  have h2 : 0 < 1 - s := lt_of_le_of_ne (by linarith [hs.2]) fun h2 => by
    rw [← h2] at h1
    linarith
  refine h ⟨by nlinarith [hs.1], smul_right_injective ℍ[ℝ] h2.ne' ?_⟩
  show (1 - s) • q = (1 - s) • q.re • antipode b
  rw [smul_smul, show (1 - s) * q.re = -s by linarith, neg_smul]
  exact eq_neg_of_add_eq_zero_left he

/-- **Maps without zeros** are joined to the constant map off a one-manifold, which may be chosen
disjoint from a given one. -/
theorem exists_joinedOff_one (oX : Manifold.Orientation (𝓡∂ 4) X) {O A : Set X} (hO : IsOpen O)
    (hA : IsEmbeddedOneManifold A) {w : X → ℍ[ℝ]} (hw : Continuous w) (h0 : ∀ x, w x ≠ 0)
    {K : Set X} (hK : IsCompact K) (hKO : K ⊆ O) (h1 : ∀ x ∉ K, w x = 1) :
    ∃ C ⊆ O, IsEmbeddedOneManifold C ∧ Disjoint A C ∧ JoinedOff O C w 1 := by
  -- a smooth map near `w`
  obtain ⟨f, hf, hfK⟩ := (show Continuous fun x => w x - 1 by fun_prop).exists_contMDiff_approx
    (𝓡∂ 4) ⊤ hw.norm fun x => norm_pos_iff.2 (h0 x)
  let g : X → ℍ[ℝ] := fun x => f x + 1
  have hg : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℍ[ℝ]) ∞ g := f.contMDiff.add contMDiff_const
  have hg1 : ∀ x ∉ K, g x = 1 := fun x hx => by
    have h2 : f x = 0 := by_contra fun h2 => hfK h2 (by simp [h1 x hx])
    simp [g, h2]
  have hgw : ∀ x, ‖g x - w x‖ < ‖w x‖ := fun x => by
    have h2 := hf x
    rwa [dist_eq_norm, sub_sub_eq_add_sub] at h2
  have hg0 : ∀ x, g x ≠ 0 := fun x h2 => by simpa [h2] using hgw x
  -- a regular ray
  let U : Set X := {x | (g x).re < 0}
  have hU : IsOpen U := isOpen_lt (Quaternion.continuous_re.comp hg.continuous) continuous_const
  have hG : ContMDiffOn (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (rayPoint ∘ g) U :=
    contDiffOn_rayPoint.contMDiffOn.comp hg.contMDiffOn fun x hx => hx
  obtain ⟨b, hb, hbA⟩ := exists_regular_value hA hU hG
  let Z : Set X := {x | x ∈ U ∧ (rayPoint ∘ g) x = b}
  have hZ : IsClosed Z := by
    have h2 : Z = {x | (g x).re ≤ 0} ∩ {x | g x = (g x).re • antipode b} :=
      ext fun x => re_neg_and_rayPoint_eq_iff (hg0 x)
    have h3 : Continuous fun x => (g x).re := Quaternion.continuous_re.comp hg.continuous
    rw [h2]
    exact (isClosed_le h3 continuous_const).inter
      (isClosed_eq hg.continuous (h3.smul continuous_const))
  -- small pushes away from the boundary
  obtain ⟨H, ψ, τ, hτ, hH, hHi, hψ, hψ0, hψt⟩ := Manifold.exists_boundary_squeeze (m := 3) X
  obtain ⟨K', hK', hKK', hK'O⟩ := exists_compact_between hK hO hKO
  obtain ⟨δ, hδ, hδK⟩ := exists_forall_notMem_of_disjoint hτ hψ hψ0
    isOpen_interior.isClosed_compl.isCompact hK.isClosed
    (disjoint_left.2 fun x hx hxK => hx (hKK' hxK))
  obtain ⟨ε, hε, hεA⟩ := exists_forall_notMem_of_disjoint hτ hψ hψ0 hA.isCompact hZ
    (disjoint_left.2 fun x hx hxZ => hbA x ⟨hx, hxZ.1⟩ hxZ.2)
  obtain ⟨t, ht, htC⟩ := exists_isEmbeddedOneManifold_preimage oX hU hZ hG (fun x => Iff.rfl) hb hH
    hHi (lt_min hδ.1 hε.1)
  have htδ : t ≤ δ := (ht.2.trans_le (min_le_left _ _)).le
  have htτ : t ≤ τ := htδ.trans hδ.2
  obtain ⟨h2, h3, h4, h5, h6⟩ := hψt t ⟨ht.1, htτ⟩
  have hgK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∉ K', g (ψ (s * t) x) = 1 := fun s hs x hx =>
    hg1 _ (hδK _ ⟨mul_nonneg hs.1 ht.1.le, by nlinarith [hs.2, ht.1]⟩ x fun h =>
      hx (interior_subset h))
  have hgt : ∀ x ∉ K', g (ψ t x) = 1 := by simpa using hgK 1 (by simp)
  refine ⟨ψ t ⁻¹' Z, fun x hx => hK'O (by_contra fun h => ?_), htC _ h2 h3 h4 h5 h6,
    disjoint_left.2 fun x hx hxZ => hεA t ⟨ht.1.le, (ht.2.trans_le (min_le_right _ _)).le⟩ x hx hxZ,
    ?_⟩
  · have h7 : (g (ψ t x)).re < 0 := hx.1
    rw [hgt x h] at h7
    exact absurd h7 (by simp)
  · have hwg : JoinedOff O ∅ w g := joinedOff_of_norm_sub_lt hw hg.continuous hgw hK hKO
      fun x hx => (hg1 x hx).trans (h1 x hx).symm
    have hgg : JoinedOff O ∅ g (g ∘ ψ t) := by
      refine ⟨K', fun p => g (ψ (p.1 * t) p.2), hK', hK'O, ?_, fun x _ => ⟨by simp [hψ0], by simp,
        fun s hs => ⟨hg0 _, fun hx => ?_⟩⟩⟩
      · exact hg.continuous.comp_continuousOn (hψ.comp (f := fun p : ℝ × X => (p.1 * t, p.2))
          (by fun_prop) fun p hp => ⟨⟨mul_nonneg hp.1.1 ht.1.le, by nlinarith [hp.1.2, ht.1]⟩,
            mem_univ _⟩)
      · exact (hgK s hs x hx).trans (hg1 x fun h => hx (interior_subset (hKK' h))).symm
    exact ((hwg.trans hgg).mono subset_rfl (empty_subset _)).trans (joinedOff_one_of_segment
      (hg.continuous.comp h2.continuous).continuousOn hK' hK'O hgt
      (fun s hs => segment_ne_zero (b := b) one_ne_zero (by simp) hs)
      fun x hx s hs => segment_ne_zero (hg0 _) hx hs)

end FloerAnalysis
