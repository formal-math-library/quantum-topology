/-
Round spheres in the cylinder.
-/
import Canon.BarNatan.EmbeddedCob3
import Canon.Lemmas.BarNatan.Underlying.ClosedComponent
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Models

/-!
# Round spheres in the cylinder

A round sphere added to a surface in the cylinder adds a closed component of genus zero to the
underlying cobordism, wherever the sphere lies.

## Main definitions and results

* `BarNatan.Underlying.roundSphere c r`: the sphere with centre `c` and radius `r`.
* `BarNatan.Underlying.IsUnderlying.union_roundSphere`: a sphere adds a component.
* `BarNatan.Underlying.isCobordism_union_roundSphere`: a cobordism together with a sphere off it is
  a cobordism.
-/

open Set Metric Topology Filter Function FurtherNotions AlgebraicTopology
open scoped ContDiff

noncomputable section

namespace BarNatan.Underlying

open CylinderCobordism EmbeddedCob3

/-- The round sphere with centre `c` and radius `r`. -/
def roundSphere (c : ℂ × ℝ) (r : ℝ) : Set (ℂ × ℝ) :=
  {p | ‖p.1 - c.1‖ ^ 2 + (p.2 - c.2) ^ 2 = r ^ 2}

/-- Round spheres are compact and connected, and their Euler characteristic is two. -/
theorem eulerCharacteristic_roundSphere (c : ℂ × ℝ) {r : ℝ} (hr : 0 < r) :
    IsCompact (roundSphere c r) ∧ IsConnected (roundSphere c r) ∧
      eulerCharacteristic (roundSphere c r) = 2 := by
  let e : ℂ × ℝ ≃ₜ ℂ × ℝ := (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addRight c)
  have h : e '' AnnularCobordism.sphere = roundSphere c r := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hq : ‖q.1‖ ^ 2 + q.2 ^ 2 = 1 := hq
      show ‖r • q.1 + c.1 - c.1‖ ^ 2 + (r * q.2 + c.2 - c.2) ^ 2 = r ^ 2
      rw [add_sub_cancel_right, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hr.le]
      linear_combination r ^ 2 * hq
    · intro hp
      have hp : ‖p.1 - c.1‖ ^ 2 + (p.2 - c.2) ^ 2 = r ^ 2 := hp
      refine ⟨r⁻¹ • (p - c), ?_, ?_⟩
      · show ‖r⁻¹ • (p.1 - c.1)‖ ^ 2 + (r⁻¹ * (p.2 - c.2)) ^ 2 = 1
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), mul_pow, mul_pow, ← mul_add, hp,
          ← mul_pow, inv_mul_cancel₀ hr.ne', one_pow]
      · show r • r⁻¹ • (p - c) + c = p
        rw [smul_inv_smul₀ hr.ne', sub_add_cancel]
  rw [← h, ← eulerCharacteristic_eq_of_homeomorph (e.isEmbedding.homeomorphImage _)]
  exact ⟨AnnularCobordism.isCompact_sphere.image e.continuous,
    AnnularCobordism.isConnected_sphere.image e e.continuous.continuousOn,
    AnnularCobordism.eulerCharacteristic_sphere⟩

section Add

variable {k : ℕ} {b : Fin k → ℂ} {S S' : Set ℂ} {C : Set (ℂ × ℝ)}
  {hb : StrictMono fun i => (b i).arg} {hS : IsSmoothing (range b) S}
  {hS' : IsSmoothing (range b) S'} {X : Cobordism (smoothing hb hS) (smoothing hb hS')}

/-- **A round sphere added to a surface** adds a closed component of genus zero, wherever it
lies. -/
theorem IsUnderlying.union_roundSphere (hX : IsUnderlying hb hS hS' C X)
    (hC : IsCobordism (range b) S' S C) {c : ℂ × ℝ} {r : ℝ} (hr : 0 < r)
    (hs : roundSphere c r ⊆ ball 0 1 ×ˢ Ioo 0 1) (hd : Disjoint C (roundSphere c r)) :
    IsUnderlying hb hS hS' (C ∪ roundSphere c r) (X.addClosed 0) := by
  obtain ⟨h1, h2, h3⟩ := eulerCharacteristic_roundSphere c hr
  exact hX.union hC h1 h2 hs hd (by simpa using h3)

end Add

/-- A compact set inside the cylinder does not come near the two discs. -/
theorem isVertical_of_subset {F : Set (ℂ × ℝ)} (hF : IsCompact F)
    (hs : F ⊆ ball 0 1 ×ˢ Ioo 0 1) : IsVertical F := by
  obtain ⟨δ, hδ, h⟩ := (hF.image continuous_snd).exists_thickening_subset_open isOpen_Ioo
    (image_subset_iff.2 fun p hp => (hs hp).2 : Prod.snd '' F ⊆ Ioo 0 1)
  have key : ∀ z t, (z, t) ∈ F → δ / 2 < t ∧ t < 1 - δ / 2 := fun z t hz => by
    have h1 : ∀ s, |s| < δ → t + s ∈ Ioo (0 : ℝ) 1 := fun s hs' =>
      h (mem_thickening_iff.2 ⟨t, ⟨_, hz, rfl⟩, by simpa [Real.dist_eq] using hs'⟩)
    have h2 := (h1 (-(δ / 2)) (by rw [abs_neg, abs_of_pos (half_pos hδ)]; linarith)).1
    have h3 := (h1 (δ / 2) (by rw [abs_of_pos (half_pos hδ)]; linarith)).2
    constructor <;> linarith
  refine ⟨δ / 2, half_pos hδ, fun z t => ⟨fun _ ht => iff_of_false (fun h => ?_) fun h => ?_,
    fun ht _ => iff_of_false (fun h => ?_) fun h => ?_⟩⟩
  · exact (key z t h).1.not_gt ht
  · linarith [(key z 0 h).1]
  · exact (key z t h).2.not_gt ht
  · linarith [(key z 1 h).2]

/-- A round sphere inside the cylinder, together with a surface off it, is a cobordism. -/
theorem isCobordism_union_roundSphere {B S S' : Set ℂ} {C : Set (ℂ × ℝ)} (hC : IsCobordism B S' S C)
    {c : ℂ × ℝ} {r : ℝ} (hr : 0 < r) (hs : roundSphere c r ⊆ ball 0 1 ×ˢ Ioo 0 1)
    (hd : Disjoint C (roundSphere c r)) : IsCobordism B S' S (C ∪ roundSphere c r) := by
  obtain ⟨hS', hS, hCc, hCs, hCn, h0, h1, hw⟩ := hC
  have hF := (eulerCharacteristic_roundSphere c hr).1
  have hFs : roundSphere c r ⊆ solidCylinder := hs.trans
    (prod_mono ball_subset_closedBall Ioo_subset_Icc_self)
  have hnot : ∀ {z : ℂ} {t : ℝ}, ‖z‖ = 1 ∨ t = 0 ∨ t = 1 → (z, t) ∉ roundSphere c r := by
    intro _ _ h hz
    obtain ⟨h2, h3, h4⟩ := hs hz
    have h2 := mem_ball_zero_iff.1 h2
    rcases h with h | rfl | rfl
    exacts [h2.ne h, lt_irrefl _ h3, lt_irrefl _ h4]
  refine ⟨hS', hS, hCc.union hF, union_subset hCs hFs, ?_, fun z => ?_, fun z => ?_,
    fun z t hz => ?_⟩
  · rintro p (hp | hp)
    · obtain ⟨U, g, hU, hpU, hg, hv, heq⟩ := hCn p hp
      refine ⟨U \ roundSphere c r, g, hU.sdiff hF.isClosed, ⟨hpU, disjoint_left.1 hd hp⟩, hg,
        fun q hq => hv q hq.1, ?_⟩
      ext q
      have h2 := Set.ext_iff.1 heq q
      constructor
      · rintro ⟨hq | hq, hqU⟩
        exacts [⟨hqU, (h2.1 ⟨hq, hqU.1⟩).2⟩, absurd hq hqU.2]
      · rintro ⟨hqU, hq⟩
        exact ⟨Or.inl (h2.2 ⟨hqU.1, hq⟩).1, hqU⟩
    · let g : ℂ × ℝ → ℝ := fun q => ‖q.1 - c.1‖ ^ 2 + (q.2 - c.2) ^ 2 - r ^ 2
      have hg : ContDiff ℝ ∞ g := (((contDiff_norm_sq ℝ).comp (contDiff_fst.sub contDiff_const)).add
        ((contDiff_snd.sub contDiff_const).pow 2)).sub contDiff_const
      refine ⟨(ball 0 1 ×ˢ Ioo 0 1 ∩ {q | 0 < g q + r ^ 2}) \ C, g, ((isOpen_ball.prod
        isOpen_Ioo).inter (isOpen_lt continuous_const (hg.continuous.add continuous_const))).sdiff
          hCc.isClosed, ⟨⟨hs hp, ?_⟩, disjoint_right.1 hd hp⟩, hg, fun q hq => ⟨q - c, ⟨fun h => ?_,
            fun h => ?_⟩, ?_⟩, ?_⟩
      · have hp : ‖p.1 - c.1‖ ^ 2 + (p.2 - c.2) ^ 2 = r ^ 2 := hp
        show 0 < ‖p.1 - c.1‖ ^ 2 + (p.2 - c.2) ^ 2 - r ^ 2 + r ^ 2
        rw [hp]
        nlinarith
      · exact absurd h (mem_ball_zero_iff.1 hq.1.1.1).ne
      · exact absurd h (not_or.2 ⟨hq.1.1.2.1.ne', hq.1.1.2.2.ne⟩)
      · have hray : HasDerivAt (fun s : ℝ => q + s • (q - c)) (q - c) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (q - c)).const_add q
        have h2 := HasFDerivAt.comp_hasDerivAt (l := g) (0 : ℝ)
          (by simpa using (hg.differentiable (by simp) q).hasFDerivAt) hray
        have h3 : HasDerivAt (fun s : ℝ => (1 + s) ^ 2 * (g q + r ^ 2) - r ^ 2)
            (2 * (g q + r ^ 2)) 0 := by
          simpa using ((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const
            (g q + r ^ 2)).sub_const (r ^ 2)
        have h4 : g ∘ (fun s : ℝ => q + s • (q - c)) =
            fun s : ℝ => (1 + s) ^ 2 * (g q + r ^ 2) - r ^ 2 := funext fun s => by
          have h5 : q.1 + s • (q.1 - c.1) - c.1 = (1 + s) • (q.1 - c.1) := by module
          show ‖q.1 + s • (q.1 - c.1) - c.1‖ ^ 2 + (q.2 + s * (q.2 - c.2) - c.2) ^ 2 - r ^ 2 = _
          rw [h5, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
          ring
        rw [h2.unique (h4 ▸ h3)]
        exact (mul_pos two_pos hq.1.2).ne'
      · ext q
        constructor
        · rintro ⟨hq | hq, hqU⟩
          exacts [absurd hq hqU.2, ⟨hqU, hFs hq, sub_eq_zero.2 hq⟩]
        · rintro ⟨hqU, -, hq⟩
          exact ⟨Or.inr (sub_eq_zero.1 hq), hqU⟩
  · rw [mem_union, or_iff_left (hnot (Or.inr (Or.inl rfl))), h0]
  · rw [mem_union, or_iff_left (hnot (Or.inr (Or.inr rfl))), h1]
  · rw [mem_union, or_iff_left (hnot (Or.inl hz)), hw z t hz]

end BarNatan.Underlying

end
