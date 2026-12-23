/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerBasisProof.Corners.Recognition.Double
import Canon.Lemmas.Skein.MullerBasisProof.Corners.Recognition.InnerMap
import Canon.Lemmas.Skein.MullerBasisProof.Corners.Recognition.Sides
import Canon.Lemmas.Skein.MullerBasisProof.Corners.Recognition.Spanning

/-!
# The disc between an arc and the detour through the depth of a cusp

A simple arc which is homotopic with fixed ends to a path around the fan of a cusp on the
boundary, which stays farther than `r` from the cusps and whose ends are in their order, makes a
simple closed null-homotopic curve with the detour at the depth `r`.  The disc it bounds meets
the boundary in the two runs of the detour and the small half-disc at the cusp in its circle.

## Main definitions and statements

* `Surface.IdealRealization.IsDetourDisc`: a disc between the arc and the detour.
* `Surface.IdealRealization.exists_isDetourDisc`: the disc.
* `Surface.IdealRealization.IsDetourDisc.norm_eq`: it meets the small half-disc in its circle.
-/

open scoped Manifold Topology unitInterval
open Set Metric Skein Skein.MullerBasisProof Canon

noncomputable section

namespace Surface.IdealRealization

universe u v

variable {F : Type u} {E : Type v} {side : F → Fin 3 → E}

/-- The disc `G` lies between the arc `γ` and the detour through the depth `r` of the cusp of
`ψ`: they make its rim, they meet at the ends of `γ` only, the detour is simple, its inside
misses the boundary, and `γ` stays farther than `r` from the cusps. -/
structure IsDetourDisc (ψ : EuclideanHalfSpace 2 → IdealRealization side) (c r : ℝ) (f₀ : F)
    (k₀ : Fin 3) (A : ℝ) (f₁ : F) (k₁ : Fin 3) (B : ℝ) (γ : ℝ → IdealRealization side)
    [Fact (SideLeTwo side)] (G : ℂ → IdealRealization side) : Prop where
  isDiscMap : IsDiscMap G
  rim : G '' sphere 0 1 = γ '' Icc 0 1 ∪ fanDetour ψ c r f₀ k₀ A f₁ k₁ B '' Icc (-3) 3
  meet : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-3 : ℝ) 3,
    γ s = fanDetour ψ c r f₀ k₀ A f₁ k₁ B t → s = 0 ∨ s = 1
  detour_injOn : InjOn (fanDetour ψ c r f₀ k₀ A f₁ k₁ B) (Icc (-3) 3)
  interior : ∀ z ∈ ball (0 : ℂ) 1, G z ∉ (𝓡∂ 2).boundary (IdealRealization side)
  lt_cuspRadius : ∀ s ∈ Icc (0 : ℝ) 1, r < cuspRadius side (γ s)

variable [Finite F] [Nonempty F] [hs : Fact (SideLeTwo side)] {c r A B : ℝ}
  {c₀ : (F ⊕ F) × Fin 3} {n : ℕ} {a : ℕ → F} {k : ℕ → Fin 3}
  {ψ : EuclideanHalfSpace 2 → IdealRealization side} {γ : ℝ → IdealRealization side}
  (h : IsBoundaryFan hs.out c₀ n a k) (hψ : IsCuspCorner (a 0) (k 0) c ψ) (hc : 0 < c)
  (hc' : c ≤ 1 / 16)

include h hψ hc hc' in
/-- **The disc between the arc and the detour.** -/
theorem exists_isDetourDisc (hr : 0 < r) (hr' : r ≤ c / 2) (hA : A ∈ Ioo r 1)
    (hB : B ∈ Ioo 0 (1 - r)) (hγi : InjOn γ (Icc 0 1))
    (hγb : ∀ s ∈ Icc (0 : ℝ) 1,
      (γ s ∈ (𝓡∂ 2).boundary (IdealRealization side) ↔ s = 0 ∨ s = 1))
    (hfar : ∀ s ∈ Icc (0 : ℝ) 1, r < cuspRadius side (γ s))
    (h0 : γ 0 = sidePt side (a 0) (k 0) A)
    (h1 : γ 1 = sidePt side (a (n - 1)) (k (n - 1) + 2) B)
    (hAB : (a 0, k 0) = (a (n - 1), k (n - 1) + 2) → A < B)
    {γ' : ℝ → IdealRealization side} (hγ' : IsFanPath side n a k γ')
    {g₀ g : C(I, IdealRealization side)} (hg₀ : ∀ s : I, g₀ s = γ s) (hg : ∀ s : I, g s = γ' s)
    (hh : g₀.HomotopicRel g {0, 1}) :
    ∃ G, IsDetourDisc ψ c r (a 0) (k 0) A (a (n - 1)) (k (n - 1) + 2) B γ G := by
  obtain ⟨hqc, hqb, hqi'⟩ := fanDetour_spec h hψ hc hc' hr hr' hA hB
  obtain ⟨-, hq₁, -⟩ := fanDetour_eq (A := A) (B := B) h hψ hc hc' hr hr'
  have hqi := hqi' hAB
  set q := fanDetour ψ c r (a 0) (k 0) A (a (n - 1)) (k (n - 1) + 2) B with hq
  have hmeet : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-3 : ℝ) 3, γ s = q t → s = 0 ∨ s = 1 := by
    intro s hs' t ht e
    by_cases hbt : 1 ≤ |t|
    · exact (hγb s hs').1 (e ▸ (hqb t ht).2 hbt)
    · obtain ⟨ha, hb⟩ := abs_lt.1 (not_le.1 hbt)
      have h2 := hfar s hs'
      rw [e, hq₁ t ⟨ha.le, hb.le⟩, (cuspArc_spec hψ h.first hc hc' hr hr' ⟨ha.le, hb.le⟩).1] at h2
      exact absurd h2 (lt_irrefl _)
  let g₁ : C(I, IdealRealization side) := ⟨fun s : I => q (detourTime s),
    hqc.comp_continuous (by unfold detourTime; fun_prop) fun s => (detourTime_spec s.2).1⟩
  have hends := ends_eq_of_homotopicRel hg₀ hg hh
  have hh₁ : g₀.HomotopicRel g₁ {0, 1} := hh.trans
    (fanDetour_homotopicRel h hψ hc hc' hr hr' hA hB hγ' (hends.1.trans h0) (hends.2.trans h1)
      hg fun _ => rfl)
  obtain ⟨Φ, hΦ, hΦi, hΦimg⟩ := exists_spanning_disc hh₁
    (fun s t e => Subtype.ext (hγi s.2 t.2 (by rw [← hg₀ s, ← hg₀ t, e])))
    (fun s t e => Subtype.ext (strictMono_detourTime.injective
      (hqi (detourTime_spec s.2).1 (detourTime_spec t.2).1 e)))
    (fun s t e => (hmeet s s.2 _ (detourTime_spec t.2).1 ((hg₀ s).symm.trans e)).imp
      (fun e => Subtype.ext e) fun e => Subtype.ext e)
  obtain ⟨G, hG, hGs, -, hGb⟩ := exists_discMap_of_spans hΦ hΦi
  refine ⟨G, hG, ?_, hmeet, hqi, hGb, hfar⟩
  have hrange₀ : range g₀ = γ '' Icc 0 1 := by
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s, s.2, (hg₀ s).symm⟩
    · rintro ⟨s, hs', rfl⟩
      exact ⟨⟨s, hs'⟩, hg₀ _⟩
  have hrange₁ : range g₁ = q '' Icc (-3) 3 := by
    rw [← image_detourTime, image_image]
    ext x
    exact ⟨fun ⟨s, e⟩ => ⟨s, s.2, e⟩, fun ⟨s, hs', e⟩ => ⟨⟨s, hs'⟩, e⟩⟩
  rw [hGs, hΦimg, hrange₀, hrange₁]

namespace IsDetourDisc

variable {G : ℂ → IdealRealization side}
  (hG : IsDetourDisc ψ c r (a 0) (k 0) A (a (n - 1)) (k (n - 1) + 2) B γ G)

omit [Finite F] [Nonempty F] in
include hG in
/-- The rim lies in the disc. -/
theorem rim_subset : γ '' Icc 0 1 ∪
    fanDetour ψ c r (a 0) (k 0) A (a (n - 1)) (k (n - 1) + 2) B '' Icc (-3) 3 ⊆
      G '' closedBall 0 1 :=
  hG.rim ▸ image_mono sphere_subset_closedBall

variable (hr : 0 < r) (hr' : r ≤ c / 2) (hA : A ∈ Ioo r 1) (hB : B ∈ Ioo 0 (1 - r))
  (hγb : ∀ s ∈ Icc (0 : ℝ) 1,
    (γ s ∈ (𝓡∂ 2).boundary (IdealRealization side) ↔ s = 0 ∨ s = 1))
  (h0 : γ 0 = sidePt side (a 0) (k 0) A)
  (h1 : γ 1 = sidePt side (a (n - 1)) (k (n - 1) + 2) B)

include h hψ hc hc' hG hr hr' hA hB hγb h0 h1 in
/-- The boundary points of the disc are those of the two runs of the detour. -/
theorem inter_boundary_subset :
    G '' closedBall 0 1 ∩ (𝓡∂ 2).boundary (IdealRealization side) ⊆
      endParts side a k n (Icc r A) (Icc B (1 - r)) := by
  rintro _ ⟨⟨w, hw, rfl⟩, hx⟩
  rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with hw' | hw'
  · exact absurd hx (hG.interior w (mem_ball_zero_iff.2 hw'))
  have hrimz : G w ∈ G '' sphere 0 1 := mem_image_of_mem G (mem_sphere_zero_iff_norm.2 hw')
  rw [hG.rim] at hrimz
  rcases hrimz with ⟨s, hs', e⟩ | ⟨t, ht, e⟩ <;> rw [← e] at hx ⊢
  · rcases (hγb s hs').1 hx with rfl | rfl
    · rw [h0]
      exact Or.inl (mem_image_of_mem _ ⟨hA.1.le, le_rfl⟩)
    · rw [h1]
      exact Or.inr (mem_image_of_mem _ ⟨le_rfl, hB.2.le⟩)
  · rw [← image_fanDetour_runs h hψ hc hc' hr hr' hA hB]
    exact mem_image_of_mem _ ⟨ht, ((fanDetour_spec h hψ hc hc' hr hr' hA hB).2.1 t ht).1 hx⟩

include h hψ hc hc' hG hr hr' in
/-- The arc is not in the small half-disc. -/
theorem arc_notMem {s : ℝ} (hs' : s ∈ Icc (0 : ℝ) 1) :
    γ s ∉ innerMap ψ c r '' innerPiece := by
  rintro ⟨z, hz, e⟩
  have h2 : cuspRadius side (innerMap ψ c r z) = 8 * r * ‖z‖ :=
    ((innerMap_spec hψ h.first hc hc' hr hr').2 z hz).2
  rw [e] at h2
  nlinarith [hG.lt_cuspRadius s hs', hz.2.2]

include h hψ hc hc' hG hr hr' in
/-- The circle of the small half-disc lies on the rim. -/
theorem circle_mem_rim {z : ℂ} (hz : z ∈ innerPiece) (e : ‖z‖ = 1 / 8) :
    ∃ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2),
      z = (1 / 8 : ℝ) * Complex.exp (θ * Complex.I) ∧
      innerMap ψ c r z = fanDetour ψ c r (a 0) (k 0) A (a (n - 1)) (k (n - 1) + 2) B
        (2 / Real.pi * θ) ∧ innerMap ψ c r z ∈ G '' sphere 0 1 := by
  have hθ := abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 hz.2.1)
  refine ⟨Complex.arg z, hθ, ?_⟩
  have hpi := Real.pi_pos
  have ht : 2 / Real.pi * Complex.arg z ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, div_mul_eq_mul_div, le_div_iff₀ hpi, div_le_iff₀ hpi]
    constructor <;> linarith [hθ.1, hθ.2]
  have hz' : z = (1 / 8 : ℝ) * Complex.exp (Complex.arg z * Complex.I) := by
    rw [← e]
    exact (Complex.norm_mul_exp_arg_mul_I z).symm
  have h2 : innerMap ψ c r z = fanDetour ψ c r (a 0) (k 0) A (a (n - 1)) (k (n - 1) + 2) B
      (2 / Real.pi * Complex.arg z) := by
    rw [(fanDetour_eq (A := A) (B := B) h hψ hc hc' hr hr').2.1 _ ht, ← innerMap_circle, ← hz']
  refine ⟨hz', h2, ?_⟩
  rw [hG.rim, h2]
  exact Or.inr (mem_image_of_mem _ ⟨by linarith [ht.1], by linarith [ht.2]⟩)

include h hψ hc hc' hG hr hr' hA hB in
/-- The disc meets the small half-disc in its circle only. -/
theorem norm_eq (hAB : (a 0, k 0) = (a (n - 1), k (n - 1) + 2) → A < B) {z : ℂ}
    (hz : z ∈ innerPiece) (hzD : innerMap ψ c r z ∈ G '' closedBall 0 1) : ‖z‖ = 1 / 8 := by
  refine le_antisymm hz.2.2 (not_lt.1 fun hlt => ?_)
  obtain ⟨-, hspec⟩ := innerMap_spec hψ h.first hc hc' hr hr'
  obtain ⟨w, hw, ew⟩ := hzD
  have hmid : γ (1 / 2) ∈ closure (G '' ball 0 1) := by
    obtain ⟨v, hv, ev⟩ : γ (1 / 2) ∈ G '' sphere 0 1 := by
      rw [hG.rim]
      exact Or.inl (mem_image_of_mem γ (by norm_num))
    rw [← ev]
    refine ((hG.isDiscMap.continuousOn v (sphere_subset_closedBall hv)).mono
      ball_subset_closedBall).mem_closure_image ?_
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact sphere_subset_closedBall hv
  have hout : Disjoint (G '' ball 0 1) (innerMap ψ c r '' innerPiece) := by
    refine disjoint_image_innerMap h hψ hc hr hr' hc'
      ((convex_ball (0 : ℂ) 1).isPreconnected.image G
        (hG.isDiscMap.continuousOn.mono ball_subset_closedBall))
      hmid (hG.arc_notMem h hψ hc hc' hr hr' (by norm_num)) ?_
    rintro y hy e ⟨u, hu, eu⟩
    obtain ⟨-, -, -, -, v, hv, ev⟩ := hG.circle_mem_rim h hψ hc hc' hr hr' hy e
    have := hG.isDiscMap.injOn (ball_subset_closedBall hu) (sphere_subset_closedBall hv)
      (eu.trans ev.symm)
    rw [this, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hv] at hu
    exact lt_irrefl _ hu
  rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with hw' | hw'
  · exact disjoint_left.1 hout ⟨w, mem_ball_zero_iff.2 hw', ew⟩ (mem_image_of_mem _ hz)
  have hrimz : innerMap ψ c r z ∈ G '' sphere 0 1 := ⟨w, mem_sphere_zero_iff_norm.2 hw', ew⟩
  rw [hG.rim] at hrimz
  rcases hrimz with ⟨s, hs', e⟩ | ⟨t, ht, e⟩
  · exact hG.arc_notMem h hψ hc hc' hr hr' hs' (e ▸ mem_image_of_mem _ hz)
  obtain ⟨-, hqb, -⟩ := fanDetour_spec h hψ hc hc' hr hr' hA hB
  by_cases hbt : 1 ≤ |t|
  · have hzb : z.re = 0 := (hspec z hz).1.1 (show innerMap ψ c r z ∈ _ from e ▸ (hqb t ht).2 hbt)
    obtain ⟨u, ⟨hu0, -⟩, hu, hcase⟩ := innerMap_axis h hψ hc hr hr' hc' hz hzb
    have hur : u < r := by rw [hu]; nlinarith
    have hmem : innerMap ψ c r z ∈ endParts side a k n (Ioo 0 r) (Ioo (1 - r) 1) := by
      rcases hcase with hc₁ | hc₁
      · exact Or.inl ⟨u, ⟨hu0, hur⟩, hc₁.symm⟩
      · exact Or.inr ⟨1 - u, ⟨by linarith, by linarith⟩, hc₁.symm⟩
    have hmem' : innerMap ψ c r z ∈ endParts side a k n (Icc r A) (Icc B (1 - r)) := by
      rw [← image_fanDetour_runs h hψ hc hc' hr hr' hA hB, ← e]
      exact mem_image_of_mem _ ⟨ht, hbt⟩
    refine disjoint_left.1 (disjoint_endParts h hAB ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) hmem hmem'
    · exact Ioo_subset_Ioo le_rfl (by linarith [hA.1, hA.2])
    · exact fun x hx => ⟨hr.trans_le hx.1, hx.2.trans_lt hA.2⟩
    · exact Ioo_subset_Ioo (by linarith [hA.1, hA.2]) le_rfl
    · exact fun x hx => ⟨hB.1.trans_le hx.1, by linarith [hx.2]⟩
    · rintro x (hx | hx)
      exacts [hx.2.le.trans hA.1.le, hx.2]
    · rintro x (hx | hx)
      exacts [(show B ≤ x by linarith [hx.1, hB.2]), hx.1]
    · exact disjoint_left.2 fun x hx hx' => absurd hx'.1 (not_le.2 hx.2)
    · exact disjoint_left.2 fun x hx hx' => absurd hx'.2 (not_le.2 hx.1)
  · obtain ⟨ha, hb⟩ := abs_lt.1 (not_le.1 hbt)
    have h2 : cuspRadius side (innerMap ψ c r z) = 8 * r * ‖z‖ := (hspec z hz).2
    rw [← e, (fanDetour_eq (A := A) (B := B) h hψ hc hc' hr hr').2.1 t ⟨ha.le, hb.le⟩,
      (cuspArc_spec hψ h.first hc hc' hr hr' ⟨ha.le, hb.le⟩).1] at h2
    nlinarith

end IsDetourDisc

end Surface.IdealRealization
