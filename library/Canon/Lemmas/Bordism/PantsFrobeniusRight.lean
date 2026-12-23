/-
The planar model of the whiskered composite of the reversed pair of pants and the pair of pants.
-/
import Canon.Lemmas.Bordism.PantsGluing

/-!
# The planar model of the right-hand side of the Frobenius relation

The Frobenius relation compares the pair of pants followed by the reversed pair of pants with
the composite `(S ◁ δ) ≫ α⁻¹ ≫ (μ ▷ S)`: a cylinder beside the reversed pair of pants, followed
by the pair of pants beside a cylinder.  This file gives the planar model of the second
composite.  The pair of pants is the closed unit disc with its two holes; the first cylinder
fills the first hole as a round annulus; the reversed pair of pants, in an inverted model whose
outer circle is its first outgoing circle, fills the second hole; and the second cylinder, in a
reflected model, fills the hole of the inverted model that carries the second outgoing circle.
The union is the closed unit disc with three round holes.

## Main results

* `PlanarDomain.whiskered_union_eq`: the union of the four placed regions.
* `PlanarDomain.isLocalDiffeomorph_sub_conj_polar_neg`: the reflected, conjugated polar collar
  is a local diffeomorphism; it is the bicollar of the seam between the inverted pair of pants
  and the reflected cylinder.
* `BordismB.IsGluing.exists_isPlanarEmbedding_whiskered_copants_pants`: every gluing of the two
  pieces has a planar embedding onto the closed unit disc with three round holes, with explicit
  collars, given an inverted planar model of the reversed pair of pants and a reflected planar
  model of the cylinder.
-/

open Set Filter Function
open scoped ContDiff Topology Manifold ComplexConjugate

noncomputable section

namespace PlanarDomain

/-- Membership in the image of a set under the placement `w ↦ b + w / c`. -/
theorem mem_image_add_div (b : ℂ) {c : ℂ} (hc : c ≠ 0) (S : Set ℂ) (z : ℂ) :
    z ∈ (fun w : ℂ => b + w / c) '' S ↔ c * (z - b) ∈ S := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    have e : c * (b + w / c - b) = w := by
      field_simp
      ring
    rwa [e]
  · intro h
    refine ⟨c * (z - b), h, ?_⟩
    change b + c * (z - b) / c = z
    field_simp
    ring

/-- The conjugate of a polar collar about the origin, divided by a real number, is the
conjugate of the polar collar of the divided radius. -/
theorem conj_polar_div (r c : ℝ) (p : ℝ × Circle) :
    conj (polar 0 r p) / (c : ℂ) = conj (polar 0 (r / c) p) := by
  simp only [polar, zero_add, map_mul, Complex.conj_ofReal]
  push_cast
  ring

/-- The reflected, conjugated polar collar `(t, w) ↦ b - conj (a + r κ(-t) w)` of a round
circle is a local diffeomorphism of the cylinder `ℝ × S¹` into the complex plane. -/
theorem isLocalDiffeomorph_sub_conj_polar_neg (b a : ℂ) {r : ℝ} (hr : 0 < r) :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × Circle => b - conj (polar a r (-q.1, q.2))) := by
  let e : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ :=
    { toFun := fun z => b - conj z
      invFun := fun z => conj (b - z)
      left_inv := fun z => by simp
      right_inv := fun z => by simp
      contMDiff_toFun := contMDiff_iff_contDiff.mpr
        (contDiff_const.sub Complex.conjCLE.contDiff)
      contMDiff_invFun := contMDiff_iff_contDiff.mpr
        (Complex.conjCLE.contDiff.comp (contDiff_const.sub contDiff_id)) }
  let ν : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
    { toFun := fun t => -t
      invFun := fun t => -t
      left_inv := fun t => neg_neg t
      right_inv := fun t => neg_neg t
      contMDiff_toFun := contMDiff_iff_contDiff.mpr contDiff_neg
      contMDiff_invFun := contMDiff_iff_contDiff.mpr contDiff_neg }
  intro q
  have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
      (ν.prodCongr (Diffeomorph.refl (𝓡 1) Circle ∞)) q :=
    (ν.prodCongr (Diffeomorph.refl (𝓡 1) Circle ∞)).isLocalDiffeomorph q
  have h2 := (h1.comp 𝓘(ℝ, ℂ) ℂ (isLocalDiffeomorph_polar a hr _)).comp 𝓘(ℝ, ℂ) ℂ
    (e.isLocalDiffeomorph _)
  exact h2

/-- **The planar model of the whiskered composite.**  The union of the standard pair of pants,
of an annulus in its first hole, of the inverted pair of pants placed in its second hole, and of
an annulus in the second hole of the latter, is the closed unit disc with three round holes. -/
theorem whiskered_union_eq :
    ((fun z : ℂ => -1 / 4 + z / 12) '' {z : ℂ | 1 / 12 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ∪
        (fun z : ℂ => 1 / 4 + z / 12) ''
          (Metric.closedBall 0 1 \ (Metric.ball 0 (1 / 12) ∪ Metric.ball (1 / 2) (1 / 12)))) ∪
      ({z : ℂ | ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z + 1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖} ∪
        (fun z : ℂ => 7 / 24 + z / 144) '' {z : ℂ | 1 / 12 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}) =
      Metric.closedBall 0 1 \ (Metric.ball (-1 / 4) (1 / 144) ∪
        (Metric.ball (1 / 4) (1 / 144) ∪ Metric.ball (7 / 24) (1 / 1728))) := by
  have hn12 : ∀ w : ℂ, ‖12 * w‖ = 12 * ‖w‖ := fun w => by
    rw [norm_mul]
    norm_num
  have hn144 : ∀ w : ℂ, ‖144 * w‖ = 144 * ‖w‖ := fun w => by
    rw [norm_mul]
    norm_num
  ext z
  have e₁ : z - -1 / 4 = z + 1 / 4 := by ring
  have e₂ : 12 * (z - 1 / 4) - 1 / 2 = 12 * (z - 7 / 24) := by ring
  have hz₁ : ‖z‖ ≤ ‖z + 1 / 4‖ + 1 / 4 := by
    have h := norm_sub_le (z + 1 / 4) (1 / 4 : ℂ)
    have h4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    rwa [add_sub_cancel_right, h4] at h
  have hz₂ : ‖z‖ ≤ ‖z - 1 / 4‖ + 1 / 4 := by
    have h := norm_add_le (z - 1 / 4) (1 / 4 : ℂ)
    have h4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    rwa [sub_add_cancel, h4] at h
  have htri : 1 / 2 ≤ ‖z + 1 / 4‖ + ‖z - 1 / 4‖ := by
    have h := norm_sub_le (z + 1 / 4) (z - 1 / 4)
    have e : z + 1 / 4 - (z - 1 / 4) = 1 / 2 := by ring
    have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rwa [e, h4] at h
  have hbc : ‖z - 1 / 4‖ ≤ ‖z - 7 / 24‖ + 1 / 24 := by
    have h := norm_add_le (z - 7 / 24) (1 / 24 : ℂ)
    have e : z - 7 / 24 + 1 / 24 = z - 1 / 4 := by ring
    have h4 : ‖(1 / 24 : ℂ)‖ = 1 / 24 := by norm_num
    rwa [e, h4] at h
  have hcb : ‖z - 7 / 24‖ ≤ ‖z - 1 / 4‖ + 1 / 24 := by
    have h := norm_sub_le (z - 1 / 4) (1 / 24 : ℂ)
    have e : z - 1 / 4 - 1 / 24 = z - 7 / 24 := by ring
    have h4 : ‖(1 / 24 : ℂ)‖ = 1 / 24 := by norm_num
    rwa [e, h4] at h
  have hsum : 1 / 24 ≤ ‖z - 1 / 4‖ + ‖z - 7 / 24‖ := by
    have h := norm_sub_le (z - 1 / 4) (z - 7 / 24)
    have e : z - 1 / 4 - (z - 7 / 24) = 1 / 24 := by ring
    have h4 : ‖(1 / 24 : ℂ)‖ = 1 / 24 := by norm_num
    rwa [e, h4] at h
  have h144 : (144 : ℂ) ≠ 0 := by norm_num
  simp only [mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, mem_image_add_div_twelve,
    mem_image_add_div (7 / 24) h144, mem_closedBall_zero_iff, Metric.mem_ball,
    dist_eq_norm, sub_zero, e₁, e₂, hn12, hn144, not_or, not_lt]
  constructor
  · rintro ((⟨h1, h2⟩ | ⟨h1, h2, h3⟩) | (⟨h1, h2, h3⟩ | ⟨h1, h2⟩))
    · exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · exact ⟨h1, by linarith, by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    by_cases ha : ‖z + 1 / 4‖ ≤ 1 / 12
    · exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
    · by_cases hb : ‖z - 1 / 4‖ ≤ 1 / 12
      · by_cases hc : ‖z - 7 / 24‖ ≤ 1 / 144
        · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
        · exact Or.inl (Or.inr ⟨by linarith, by linarith, by linarith [not_le.1 hc]⟩)
      · exact Or.inr (Or.inl ⟨h1, (not_le.1 ha).le, (not_le.1 hb).le⟩)

end PlanarDomain

namespace BordismB

section Whiskered

open PlanarDomain ClosedOrientedManifold

/-- **The planar model of the whiskered composite of the reversed pair of pants and the pair of
pants.**  Let `X` be a gluing of the disjoint union of a cylinder and the reversed pair of pants
with the disjoint union of the pair of pants and a cylinder, the three middle circles being
matched by the associativity of the disjoint union.  Suppose the reversed pair of pants has an
inverted planar model, the closed unit disc with round holes about `0` and `1 / 2` whose unit
circle is the first outgoing circle, and the cylinder a reflected planar model.  Then `X` has a
planar embedding whose image is the closed unit disc with three round holes, about `-1 / 4`,
`1 / 4` and `7 / 24`, with polar collars at the four boundary circles. -/
theorem IsGluing.exists_isPlanarEmbedding_whiskered_copants_pants
    {X : BordismB (circle.sum circle) (circle.sum circle)}
    {j₁ : ((cylinder circle).sum copants).carrier → X.carrier}
    {j₂ : ((pants.sum (cylinder circle)).relabelIn (sumAssoc circle circle circle).symm
      (preserves_sumAssoc circle circle circle).diffeomorph_symm).carrier → X.carrier}
    (h : IsGluing ((cylinder circle).sum copants)
      ((pants.sum (cylinder circle)).relabelIn (sumAssoc circle circle circle).symm
        (preserves_sumAssoc circle circle circle).diffeomorph_symm) X j₁ j₂)
    {ι' : copants.carrier → ℂ} (hι' : copants.IsPlanarEmbedding ι')
    (hr' : range ι' =
      Metric.closedBall 0 1 \ (Metric.ball 0 (1 / 12) ∪ Metric.ball (1 / 2) (1 / 12)))
    (hin' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Circle,
      Manifold.halfLineCoord p.1 < ε →
        ι' (copants.inCollar p) = polar 0 (1 / 12) (Manifold.halfLineCoord p.1, p.2))
    (hout₁' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Circle,
      Manifold.halfLineCoord p.1 < ε →
        ι' (copants.outCollar (p.1, Sum.inl p.2)) =
          polar 0 1 (-Manifold.halfLineCoord p.1, p.2))
    (hout₂' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Circle,
      Manifold.halfLineCoord p.1 < ε →
        ι' (copants.outCollar (p.1, Sum.inr p.2)) =
          1 / 2 - conj (polar 0 (1 / 12) (Manifold.halfLineCoord p.1, p.2)))
    {ιB : (cylinder circle).carrier → ℂ} (hιB : (cylinder circle).IsPlanarEmbedding ιB)
    (hrB : range ιB = {z : ℂ | 1 / 12 ≤ ‖z‖ ∧ ‖z‖ ≤ 1})
    (hinB : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Circle,
      Manifold.halfLineCoord p.1 < ε →
        ιB ((cylinder circle).inCollar p) =
          -conj (polar 0 1 (-Manifold.halfLineCoord p.1, p.2)))
    (houtB : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Circle,
      Manifold.halfLineCoord p.1 < ε →
        ιB ((cylinder circle).outCollar p) =
          -conj (polar 0 (1 / 12) (Manifold.halfLineCoord p.1, p.2))) :
    ∃ ι : X.carrier → ℂ, X.IsPlanarEmbedding ι ∧
      range ι = Metric.closedBall 0 1 \ (Metric.ball (-1 / 4) (1 / 144) ∪
        (Metric.ball (1 / 4) (1 / 144) ∪ Metric.ball (7 / 24) (1 / 1728))) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Circle, Manifold.halfLineCoord p.1 < ε →
        ι (X.inCollar (p.1, Sum.inl p.2)) =
          polar (-1 / 4) (1 / 144) (Manifold.halfLineCoord p.1, p.2)) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Circle, Manifold.halfLineCoord p.1 < ε →
        ι (X.inCollar (p.1, Sum.inr p.2)) =
          polar (1 / 4) (1 / 144) (Manifold.halfLineCoord p.1, p.2)) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Circle, Manifold.halfLineCoord p.1 < ε →
        ι (X.outCollar (p.1, Sum.inl p.2)) = polar 0 1 (-Manifold.halfLineCoord p.1, p.2)) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Circle, Manifold.halfLineCoord p.1 < ε →
        ι (X.outCollar (p.1, Sum.inr p.2)) =
          7 / 24 - conj (polar 0 (1 / 1728) (Manifold.halfLineCoord p.1, p.2)) := by
  obtain ⟨ιp, hp⟩ := pants_spec
  obtain ⟨ιc, hc, hcr, hcin, hcout⟩ :=
    exists_isPlanarEmbedding_cylinder (ρ₀ := 1 / 12) (by norm_num) (by norm_num)
  obtain ⟨ε₁, hε₁, hin'⟩ := hin'
  obtain ⟨ε₂, hε₂, hout₁'⟩ := hout₁'
  obtain ⟨ε₃, hε₃, hout₂'⟩ := hout₂'
  obtain ⟨ε₄, hε₄, hinB⟩ := hinB
  obtain ⟨ε₅, hε₅, houtB⟩ := houtB
  -- the three placements
  have hA₁ := PlaneDiffeo.isOrientedDiffeo_affineHomeomorph (0 : ℂ) (-1 / 4) (c := 1 / 12)
    (by norm_num)
  have hA₂ := PlaneDiffeo.isOrientedDiffeo_affineHomeomorph (0 : ℂ) (1 / 4) (c := 1 / 12)
    (by norm_num)
  have hA₃ := PlaneDiffeo.isOrientedDiffeo_affineHomeomorph (0 : ℂ) (7 / 24) (c := 1 / 144)
    (by norm_num)
  set A₁ := PlaneDiffeo.affineHomeomorph (0 : ℂ) (-1 / 4) (1 / 12) (by norm_num) with hA₁def
  set A₂ := PlaneDiffeo.affineHomeomorph (0 : ℂ) (1 / 4) (1 / 12) (by norm_num) with hA₂def
  set A₃ := PlaneDiffeo.affineHomeomorph (0 : ℂ) (7 / 24) (1 / 144) (by norm_num) with hA₃def
  have hA₁v : ∀ z, A₁ z = -1 / 4 + (1 / 12 : ℝ) • z := fun z => by
    rw [hA₁def, PlaneDiffeo.affineHomeomorph_apply, sub_zero]
  have hA₁c : ∀ z, A₁ z = -1 / 4 + z / 12 := fun z => by
    rw [hA₁v, Complex.real_smul]
    push_cast
    ring
  have hA₂c : ∀ z, A₂ z = 1 / 4 + z / 12 := fun z => by
    rw [hA₂def, PlaneDiffeo.affineHomeomorph_apply, sub_zero, Complex.real_smul]
    push_cast
    ring
  have hA₃c : ∀ z, A₃ z = 7 / 24 + z / 144 := fun z => by
    rw [hA₃def, PlaneDiffeo.affineHomeomorph_apply, sub_zero, Complex.real_smul]
    push_cast
    ring
  have hn12 : ∀ z : ℂ, ‖z / 12‖ = ‖z‖ / 12 := fun z => by
    rw [norm_div]
    norm_num
  have hn144 : ∀ z : ℂ, ‖z / 144‖ = ‖z‖ / 144 := fun z => by
    rw [norm_div]
    norm_num
  have hnA₁ : ∀ z, ‖A₁ z + 1 / 4‖ = ‖z‖ / 12 := fun z => by
    rw [hA₁c, ← hn12]
    congr 1
    ring
  have hnA₂ : ∀ z, ‖A₂ z - 1 / 4‖ = ‖z‖ / 12 := fun z => by
    rw [hA₂c, ← hn12]
    congr 1
    ring
  have hnA₃ : ∀ z, ‖A₃ z - 7 / 24‖ = ‖z‖ / 144 := fun z => by
    rw [hA₃c, ← hn144]
    congr 1
    ring
  -- where the four pieces lie
  have hcm : ∀ d, 1 / 12 ≤ ‖ιc d‖ ∧ ‖ιc d‖ ≤ 1 := fun d => by
    have h : ιc d ∈ {z : ℂ | 1 / 12 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := hcr ▸ mem_range_self d
    exact h
  have hBm : ∀ e, 1 / 12 ≤ ‖ιB e‖ ∧ ‖ιB e‖ ≤ 1 := fun e => by
    have h : ιB e ∈ {z : ℂ | 1 / 12 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := hrB ▸ mem_range_self e
    exact h
  have hpm : ∀ q, ‖ιp q‖ ≤ 1 ∧ 1 / 12 ≤ ‖ιp q + 1 / 4‖ ∧ 1 / 12 ≤ ‖ιp q - 1 / 4‖ := fun q => by
    have h : ιp q ∈ {z : ℂ | ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z + 1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖} :=
      hp.2.1 ▸ mem_range_self q
    exact h
  have hqm : ∀ c, ‖ι' c‖ ≤ 1 ∧ 1 / 12 ≤ ‖ι' c‖ ∧ 1 / 12 ≤ ‖ι' c - 1 / 2‖ := fun c => by
    have h : ι' c ∈ Metric.closedBall (0 : ℂ) 1 \
        (Metric.ball 0 (1 / 12) ∪ Metric.ball (1 / 2) (1 / 12)) := hr' ▸ mem_range_self c
    simp only [Set.mem_sdiff, mem_closedBall_zero_iff, mem_union, Metric.mem_ball, dist_eq_norm,
      sub_zero, not_or, not_lt] at h
    exact ⟨h.1, h.2.1, h.2.2⟩
  have htri : ∀ z : ℂ, 1 / 2 ≤ ‖z + 1 / 4‖ + ‖z - 1 / 4‖ := fun z => by
    have h := norm_sub_le (z + 1 / 4) (z - 1 / 4)
    have e : z + 1 / 4 - (z - 1 / 4) = 1 / 2 := by ring
    have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rwa [e, h4] at h
  have hbc : ∀ z : ℂ, ‖z - 1 / 4‖ ≤ ‖z - 7 / 24‖ + 1 / 24 := fun z => by
    have h := norm_add_le (z - 7 / 24) (1 / 24 : ℂ)
    have e : z - 7 / 24 + 1 / 24 = z - 1 / 4 := by ring
    have h4 : ‖(1 / 24 : ℂ)‖ = 1 / 24 := by norm_num
    rwa [e, h4] at h
  -- the two pieces are planar
  have hdisj₁ : Disjoint (range (A₁ ∘ ιc)) (range (A₂ ∘ ι')) := by
    rw [Set.disjoint_left]
    rintro _ ⟨d, rfl⟩ ⟨c, hc'⟩
    have h1 := hnA₁ (ιc d)
    have h2 := hnA₂ (ι' c)
    change A₂ (ι' c) = A₁ (ιc d) at hc'
    rw [hc'] at h2
    have := htri (A₁ (ιc d))
    have := (hcm d).2
    have := (hqm c).1
    linarith
  have hdisj₂ : Disjoint (range ιp) (range (A₃ ∘ ιB)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨q, rfl⟩ ⟨e, he⟩
    have h1 := hnA₃ (ιB e)
    change A₃ (ιB e) = ιp q at he
    rw [he] at h1
    have := hbc (ιp q)
    have := (hpm q).2.2
    have := (hBm e).2
    linarith
  have hs₁ := (hc.comp_isOrientedDiffeo hA₁).sum (hι'.comp_isOrientedDiffeo hA₂) hdisj₁
  have hs₂ : ((pants.sum (cylinder circle)).relabelIn (sumAssoc circle circle circle).symm
      (preserves_sumAssoc circle circle circle).diffeomorph_symm).IsPlanarEmbedding
        (Sum.elim ιp (A₃ ∘ ιB)) := hp.1.sum (hιB.comp_isOrientedDiffeo hA₃) hdisj₂
  have hcoord0 : Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 := by simp
  -- the collars of the pieces
  have cAo : ∀ (s : EuclideanHalfSpace 1) (w : circle.carrier), Manifold.halfLineCoord s ≤ 1 / 2 →
      ιc ((cylinder circle).outCollar (s, w)) = polar 0 1 (-Manifold.halfLineCoord s, w) :=
    fun s w hs => hcout (s, w) hs
  have cAi : ∀ (s : EuclideanHalfSpace 1) (w : circle.carrier), Manifold.halfLineCoord s ≤ 1 / 2 →
      ιc ((cylinder circle).inCollar (s, w)) = polar 0 (1 / 12) (Manifold.halfLineCoord s, w) :=
    fun s w hs => hcin (s, w) hs
  have qi : ∀ (s : EuclideanHalfSpace 1) (w : circle.carrier), Manifold.halfLineCoord s < ε₁ →
      ι' (copants.inCollar (s, w)) = polar 0 (1 / 12) (Manifold.halfLineCoord s, w) :=
    fun s w hs => hin' (s, w) hs
  have qo₁ : ∀ (s : EuclideanHalfSpace 1) (w : circle.carrier), Manifold.halfLineCoord s < ε₂ →
      ι' (copants.outCollar (s, Sum.inl w)) = polar 0 1 (-Manifold.halfLineCoord s, w) :=
    fun s w hs => hout₁' (s, w) hs
  have qo₂ : ∀ (s : EuclideanHalfSpace 1) (w : circle.carrier), Manifold.halfLineCoord s < ε₃ →
      ι' (copants.outCollar (s, Sum.inr w)) =
        1 / 2 - conj (polar 0 (1 / 12) (Manifold.halfLineCoord s, w)) :=
    fun s w hs => hout₂' (s, w) hs
  have pl : ∀ (s : EuclideanHalfSpace 1) (w : circle.carrier),
      ιp (pants.inCollar (s, Sum.inl w)) = polar (-1 / 4) (1 / 12) (Manifold.halfLineCoord s, w) :=
    fun s w => hp.inCollar_inl_eq_polar (s, w)
  have pr : ∀ (s : EuclideanHalfSpace 1) (w : circle.carrier),
      ιp (pants.inCollar (s, Sum.inr w)) = polar (1 / 4) (1 / 12) (Manifold.halfLineCoord s, w) :=
    fun s w => hp.inCollar_inr_eq_polar (s, w)
  have po : ∀ (s : EuclideanHalfSpace 1) (w : circle.carrier),
      ιp (pants.outCollar (s, w)) = polar 0 1 (-Manifold.halfLineCoord s, w) :=
    fun s w => hp.outCollar_eq_polar (s, w)
  have bi : ∀ (s : EuclideanHalfSpace 1) (w : circle.carrier), Manifold.halfLineCoord s < ε₄ →
      ιB ((cylinder circle).inCollar (s, w)) =
        -conj (polar 0 1 (-Manifold.halfLineCoord s, w)) :=
    fun s w hs => hinB (s, w) hs
  have bo : ∀ (s : EuclideanHalfSpace 1) (w : circle.carrier), Manifold.halfLineCoord s < ε₅ →
      ιB ((cylinder circle).outCollar (s, w)) =
        -conj (polar 0 (1 / 12) (Manifold.halfLineCoord s, w)) :=
    fun s w hs => houtB (s, w) hs
  -- placed collars
  have e₂₂ : ∀ q : ℝ × Circle, A₂ (1 / 2 - conj (polar 0 (1 / 12) q)) =
      7 / 24 - conj (polar 0 (1 / 144) q) := fun q => by
    have h := conj_polar_div (1 / 12) 12 q
    have e : (1 / 12 : ℝ) / 12 = 1 / 144 := by norm_num
    rw [e] at h
    rw [hA₂c, ← h]
    push_cast
    ring
  have e₃₁ : ∀ q : ℝ × Circle, A₃ (-conj (polar 0 1 q)) =
      7 / 24 - conj (polar 0 (1 / 144) q) := fun q => by
    have h := conj_polar_div 1 144 q
    rw [hA₃c, ← h]
    push_cast
    ring
  have e₃₂ : ∀ q : ℝ × Circle, A₃ (-conj (polar 0 (1 / 12) q)) =
      7 / 24 - conj (polar 0 (1 / 1728) q) := fun q => by
    have h := conj_polar_div (1 / 12) 144 q
    have e : (1 / 12 : ℝ) / 144 = 1 / 1728 := by norm_num
    rw [e] at h
    rw [hA₃c, ← h]
    push_cast
    ring
  have e₁₂ : ∀ q : ℝ × Circle, A₁ (polar 0 (1 / 12) q) = polar (-1 / 4) (1 / 144) q :=
    fun q => by
      rw [hA₁v, add_smul_polar]
      norm_num
  have e₂₁ : ∀ q : ℝ × Circle, A₂ (polar 0 (1 / 12) q) = polar (1 / 4) (1 / 144) q :=
    fun q => by
      rw [hA₂def, PlaneDiffeo.affineHomeomorph_apply, sub_zero, add_smul_polar]
      norm_num
  have e₁₁ : ∀ q : ℝ × Circle, A₁ (polar 0 1 q) = polar (-1 / 4) (1 / 12) q := fun q => by
    rw [hA₁v, add_smul_polar, mul_one]
  have e₂₀ : ∀ q : ℝ × Circle, A₂ (polar 0 1 q) = polar (1 / 4) (1 / 12) q := fun q => by
    rw [hA₂def, PlaneDiffeo.affineHomeomorph_apply, sub_zero, add_smul_polar, mul_one]
  -- the values of the collars at height `0`
  have cAo0 : ∀ w : circle.carrier,
      ιc ((cylinder circle).outCollar (Manifold.halfLineMk 0, w)) = (Subtype.val w : ℂ) :=
    fun w => by
      rw [cAo _ _ (by rw [hcoord0]; norm_num), hcoord0, neg_zero]
      exact (polar_zero_right 0 1 w).trans (by simp)
  have qo₁0 : ∀ w : circle.carrier,
      ι' (copants.outCollar (Manifold.halfLineMk 0, Sum.inl w)) = (Subtype.val w : ℂ) := fun w => by
    rw [qo₁ _ _ (by rw [hcoord0]; exact hε₂), hcoord0, neg_zero]
    exact (polar_zero_right 0 1 w).trans (by simp)
  have qo₂0 : ∀ w : circle.carrier,
      ι' (copants.outCollar (Manifold.halfLineMk 0, Sum.inr w)) =
        1 / 2 - conj (Subtype.val w : ℂ) / 12 :=
    fun w => by
      have e : polar 0 (1 / 12) ((0 : ℝ), w) = ((1 / 12 : ℝ) : ℂ) * (Subtype.val w : ℂ) :=
        (polar_zero_right 0 (1 / 12) w).trans (zero_add _)
      rw [qo₂ _ _ (by rw [hcoord0]; exact hε₃), hcoord0, e, map_mul, Complex.conj_ofReal]
      push_cast
      ring
  have pl0 : ∀ w : circle.carrier,
      ιp (pants.inCollar (Manifold.halfLineMk 0, Sum.inl w)) = -1 / 4 + (Subtype.val w : ℂ) / 12 :=
    fun w => by
      rw [pl, hcoord0]
      refine (polar_zero_right (-1 / 4) (1 / 12) w).trans ?_
      push_cast
      ring
  have pr0 : ∀ w : circle.carrier,
      ιp (pants.inCollar (Manifold.halfLineMk 0, Sum.inr w)) = 1 / 4 + (Subtype.val w : ℂ) / 12 :=
    fun w => by
      rw [pr, hcoord0]
      refine (polar_zero_right (1 / 4) (1 / 12) w).trans ?_
      push_cast
      ring
  have bi0 : ∀ w : circle.carrier,
      ιB ((cylinder circle).inCollar (Manifold.halfLineMk 0, w)) = -conj (Subtype.val w : ℂ) :=
    fun w => by
      have e : polar 0 1 ((0 : ℝ), w) = (Subtype.val w : ℂ) :=
        (polar_zero_right 0 1 w).trans (by simp)
      rw [bi _ _ (by rw [hcoord0]; exact hε₄), hcoord0, neg_zero, e]
  have hmeet : ∀ (w₁ : ((cylinder circle).sum copants).carrier)
      (w₂ : ((pants.sum (cylinder circle)).relabelIn (sumAssoc circle circle circle).symm
        (preserves_sumAssoc circle circle circle).diffeomorph_symm).carrier),
      Sum.elim (A₁ ∘ ιc) (A₂ ∘ ι') w₁ = Sum.elim ιp (A₃ ∘ ιB) w₂ ↔
        ∃ y : (circle.sum (circle.sum circle)).carrier,
          w₁ = ((cylinder circle).sum copants).outCollar (Manifold.halfLineMk 0, y) ∧
          w₂ = ((pants.sum (cylinder circle)).relabelIn (sumAssoc circle circle circle).symm
            (preserves_sumAssoc circle circle circle).diffeomorph_symm).inCollar
              (Manifold.halfLineMk 0, y) := by
    intro w₁ w₂
    constructor
    · intro hz
      rcases w₁ with d | c <;> rcases w₂ with q | e
      · change A₁ (ιc d) = ιp q at hz
        have h1 := hnA₁ (ιc d)
        have h2 := (hpm q).2.1
        rw [← hz] at h2
        have h3 : ‖ιc d‖ = 1 := le_antisymm (hcm d).2 (by linarith)
        let w : circle.carrier := (⟨ιc d, mem_sphere_zero_iff_norm.2 h3⟩ : Circle)
        refine ⟨Sum.inl w, congrArg Sum.inl (hc.1 ?_), congrArg Sum.inl (hp.1.1 ?_)⟩
        · exact (cAo0 w).symm
        · exact hz.symm.trans ((hA₁c _).trans (pl0 w).symm)
      · exfalso
        change A₁ (ιc d) = A₃ (ιB e) at hz
        have h1 := hnA₁ (ιc d)
        have h2 := hnA₃ (ιB e)
        rw [← hz] at h2
        have := htri (A₁ (ιc d))
        have := hbc (A₁ (ιc d))
        have := (hcm d).2
        have := (hBm e).2
        linarith
      · change A₂ (ι' c) = ιp q at hz
        have h1 := hnA₂ (ι' c)
        have h2 := (hpm q).2.2
        rw [← hz] at h2
        have h3 : ‖ι' c‖ = 1 := le_antisymm (hqm c).1 (by linarith)
        let w : circle.carrier := (⟨ι' c, mem_sphere_zero_iff_norm.2 h3⟩ : Circle)
        refine ⟨Sum.inr (Sum.inl w), congrArg Sum.inr (hι'.1 ?_), congrArg Sum.inl (hp.1.1 ?_)⟩
        · exact (qo₁0 w).symm
        · exact hz.symm.trans ((hA₂c _).trans (pr0 w).symm)
      · change A₂ (ι' c) = A₃ (ιB e) at hz
        rw [hA₂c, hA₃c] at hz
        have hz' : ι' c = 1 / 2 + ιB e / 12 := by linear_combination 12 * hz
        have h1 : ‖ι' c - 1 / 2‖ = ‖ιB e‖ / 12 := by
          rw [hz', ← hn12]
          congr 1
          ring
        have h2 := (hqm c).2.2
        have h3 : ‖ιB e‖ = 1 := le_antisymm (hBm e).2 (by linarith)
        have h4 : ‖-conj (ιB e)‖ = 1 := by
          rw [norm_neg, RCLike.norm_conj, h3]
        let w : circle.carrier := (⟨-conj (ιB e), mem_sphere_zero_iff_norm.2 h4⟩ : Circle)
        have hw : conj (Subtype.val w : ℂ) = -ιB e := by
          change conj (-conj (ιB e)) = -ιB e
          simp
        refine ⟨Sum.inr (Sum.inr w), congrArg Sum.inr (hι'.1 ?_), congrArg Sum.inr (hιB.1 ?_)⟩
        · refine Eq.trans ?_ (qo₂0 w).symm
          rw [hw, hz']
          ring
        · refine Eq.trans ?_ (bi0 w).symm
          rw [hw, neg_neg]
    · rintro ⟨y, rfl, rfl⟩
      rcases y with w | w | w
      · exact (congrArg A₁ (cAo0 w)).trans ((hA₁c _).trans (pl0 w).symm)
      · exact (congrArg A₂ (qo₁0 w)).trans ((hA₂c _).trans (pr0 w).symm)
      · change A₂ (ι' (copants.outCollar (Manifold.halfLineMk 0, Sum.inr w))) =
          A₃ (ιB ((cylinder circle).inCollar (Manifold.halfLineMk 0, w)))
        rw [qo₂0 w, bi0 w, hA₂c, hA₃c]
        ring
  have hbi : ∀ y : (circle.sum (circle.sum circle)).carrier,
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
        (bicollar ((cylinder circle).sum copants)
          ((pants.sum (cylinder circle)).relabelIn (sumAssoc circle circle circle).symm
            (preserves_sumAssoc circle circle circle).diffeomorph_symm)
          (Sum.elim (A₁ ∘ ιc) (A₂ ∘ ι')) (Sum.elim ιp (A₃ ∘ ιB))) (0, y) := by
    intro y
    rcases y with w | w | w
    · refine Manifold.isLocalDiffeomorphAt_of_comp_prodMap_id_inl ?_
      have hU : {q : ℝ × circle.carrier | -(1 / 2) < q.1} ∈ 𝓝 ((0 : ℝ), w) :=
        (isOpen_lt continuous_const continuous_fst).mem_nhds (by norm_num)
      have hev : (fun q : ℝ × circle.carrier => polar (-1 / 4) (1 / 12) q) =ᶠ[𝓝 ((0 : ℝ), w)]
          (fun q : ℝ × circle.carrier => bicollar ((cylinder circle).sum copants)
            ((pants.sum (cylinder circle)).relabelIn (sumAssoc circle circle circle).symm
              (preserves_sumAssoc circle circle circle).diffeomorph_symm)
            (Sum.elim (A₁ ∘ ιc) (A₂ ∘ ι')) (Sum.elim ιp (A₃ ∘ ιB)) (q.1, Sum.inl q.2)) := by
        filter_upwards [hU] with q hq
        obtain ⟨t, w'⟩ := q
        have hq' : -(1 / 2) < t := hq
        change polar (-1 / 4) (1 / 12) (t, w') = bicollar ((cylinder circle).sum copants)
          ((pants.sum (cylinder circle)).relabelIn (sumAssoc circle circle circle).symm
            (preserves_sumAssoc circle circle circle).diffeomorph_symm)
          (Sum.elim (A₁ ∘ ιc) (A₂ ∘ ι')) (Sum.elim ιp (A₃ ∘ ιB)) (t, Sum.inl w')
        unfold bicollar
        split_ifs with ht
        · change _ = A₁ (ιc ((cylinder circle).outCollar (Manifold.halfLineMk (-t), w')))
          have ht' : t ≤ 0 := ht
          have hcm' : Manifold.halfLineCoord (Manifold.halfLineMk (-t)) = -t :=
            Manifold.halfLineCoord_mk_of_nonneg (by linarith)
          rw [cAo _ _ (by rw [hcm']; linarith), hcm', neg_neg, e₁₁]
        · change _ = ιp (pants.inCollar (Manifold.halfLineMk t, Sum.inl w'))
          have ht' : ¬ t ≤ 0 := ht
          rw [pl, Manifold.halfLineCoord_mk_of_nonneg (by linarith [not_le.1 ht'])]
      exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (isLocalDiffeomorph_polar (-1 / 4) (by norm_num) (0, w)) hev
    · refine Manifold.isLocalDiffeomorphAt_of_comp_prodMap_id_inr ?_
      refine Manifold.isLocalDiffeomorphAt_of_comp_prodMap_id_inl ?_
      have hU : {q : ℝ × circle.carrier | -ε₂ < q.1} ∈ 𝓝 ((0 : ℝ), w) :=
        (isOpen_lt continuous_const continuous_fst).mem_nhds (by simpa using hε₂)
      have hev : (fun q : ℝ × circle.carrier => polar (1 / 4) (1 / 12) q) =ᶠ[𝓝 ((0 : ℝ), w)]
          (fun q : ℝ × circle.carrier => bicollar ((cylinder circle).sum copants)
            ((pants.sum (cylinder circle)).relabelIn (sumAssoc circle circle circle).symm
              (preserves_sumAssoc circle circle circle).diffeomorph_symm)
            (Sum.elim (A₁ ∘ ιc) (A₂ ∘ ι')) (Sum.elim ιp (A₃ ∘ ιB))
            (q.1, Sum.inr (Sum.inl q.2))) := by
        filter_upwards [hU] with q hq
        obtain ⟨t, w'⟩ := q
        have hq' : -ε₂ < t := hq
        change polar (1 / 4) (1 / 12) (t, w') = bicollar ((cylinder circle).sum copants)
          ((pants.sum (cylinder circle)).relabelIn (sumAssoc circle circle circle).symm
            (preserves_sumAssoc circle circle circle).diffeomorph_symm)
          (Sum.elim (A₁ ∘ ιc) (A₂ ∘ ι')) (Sum.elim ιp (A₃ ∘ ιB)) (t, Sum.inr (Sum.inl w'))
        unfold bicollar
        split_ifs with ht
        · change _ = A₂ (ι' (copants.outCollar (Manifold.halfLineMk (-t), Sum.inl w')))
          have ht' : t ≤ 0 := ht
          have hcm' : Manifold.halfLineCoord (Manifold.halfLineMk (-t)) = -t :=
            Manifold.halfLineCoord_mk_of_nonneg (by linarith)
          rw [qo₁ _ _ (by rw [hcm']; linarith), hcm', neg_neg, e₂₀]
        · change _ = ιp (pants.inCollar (Manifold.halfLineMk t, Sum.inr w'))
          have ht' : ¬ t ≤ 0 := ht
          rw [pr, Manifold.halfLineCoord_mk_of_nonneg (by linarith [not_le.1 ht'])]
      exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (isLocalDiffeomorph_polar (1 / 4) (by norm_num) (0, w)) hev
    · refine Manifold.isLocalDiffeomorphAt_of_comp_prodMap_id_inr ?_
      refine Manifold.isLocalDiffeomorphAt_of_comp_prodMap_id_inr ?_
      have hU : {q : ℝ × circle.carrier | -ε₃ < q.1 ∧ q.1 < ε₄} ∈ 𝓝 ((0 : ℝ), w) :=
        ((isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt continuous_fst continuous_const)).mem_nhds
            ⟨by simpa using hε₃, by simpa using hε₄⟩
      have hev : (fun q : ℝ × circle.carrier => 7 / 24 - conj (polar 0 (1 / 144) (-q.1, q.2)))
          =ᶠ[𝓝 ((0 : ℝ), w)]
          (fun q : ℝ × circle.carrier => bicollar ((cylinder circle).sum copants)
            ((pants.sum (cylinder circle)).relabelIn (sumAssoc circle circle circle).symm
              (preserves_sumAssoc circle circle circle).diffeomorph_symm)
            (Sum.elim (A₁ ∘ ιc) (A₂ ∘ ι')) (Sum.elim ιp (A₃ ∘ ιB))
            (q.1, Sum.inr (Sum.inr q.2))) := by
        filter_upwards [hU] with q hq
        obtain ⟨t, w'⟩ := q
        have hq' : -ε₃ < t ∧ t < ε₄ := hq
        change 7 / 24 - conj (polar 0 (1 / 144) (-t, w')) =
          bicollar ((cylinder circle).sum copants)
          ((pants.sum (cylinder circle)).relabelIn (sumAssoc circle circle circle).symm
            (preserves_sumAssoc circle circle circle).diffeomorph_symm)
          (Sum.elim (A₁ ∘ ιc) (A₂ ∘ ι')) (Sum.elim ιp (A₃ ∘ ιB)) (t, Sum.inr (Sum.inr w'))
        unfold bicollar
        split_ifs with ht
        · change _ = A₂ (ι' (copants.outCollar (Manifold.halfLineMk (-t), Sum.inr w')))
          have ht' : t ≤ 0 := ht
          have hcm' : Manifold.halfLineCoord (Manifold.halfLineMk (-t)) = -t :=
            Manifold.halfLineCoord_mk_of_nonneg (by linarith)
          rw [qo₂ _ _ (by rw [hcm']; linarith [hq'.1]), hcm', e₂₂]
        · change _ = A₃ (ιB ((cylinder circle).inCollar (Manifold.halfLineMk t, w')))
          have ht' : ¬ t ≤ 0 := ht
          have hcm' : Manifold.halfLineCoord (Manifold.halfLineMk t) = t :=
            Manifold.halfLineCoord_mk_of_nonneg (by linarith [not_le.1 ht'])
          rw [bi _ _ (by rw [hcm']; exact hq'.2), hcm', e₃₁]
      exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (isLocalDiffeomorph_sub_conj_polar_neg (7 / 24) 0 (by norm_num) (0, w)) hev
  obtain ⟨ι, hι, -, -, hrange, ⟨δ₁, hδ₁, hin⟩, ⟨δ₂, hδ₂, hout⟩⟩ :=
    h.exists_isPlanarEmbedding hs₁ hs₂ hmeet hbi
  refine ⟨ι, hι, ?_, ⟨min δ₁ (1 / 2), by positivity, fun p hp' => ?_⟩,
    ⟨min δ₁ ε₁, lt_min hδ₁ hε₁, fun p hp' => ?_⟩, ⟨δ₂, hδ₂, fun p hp' => ?_⟩,
    ⟨min δ₂ ε₅, lt_min hδ₂ hε₅, fun p hp' => ?_⟩⟩
  · have e₁ : (A₁ : ℂ → ℂ) = fun z : ℂ => -1 / 4 + z / 12 := funext hA₁c
    have e₂ : (A₂ : ℂ → ℂ) = fun z : ℂ => 1 / 4 + z / 12 := funext hA₂c
    have e₃ : (A₃ : ℂ → ℂ) = fun z : ℂ => 7 / 24 + z / 144 := funext hA₃c
    rw [hrange]
    change range (Sum.elim (A₁ ∘ ιc) (A₂ ∘ ι') :
        (cylinder circle).carrier ⊕ copants.carrier → ℂ) ∪
      range (Sum.elim ιp (A₃ ∘ ιB) : pants.carrier ⊕ (cylinder circle).carrier → ℂ) = _
    rw [Set.Sum.elim_range, Set.Sum.elim_range, Set.range_comp, Set.range_comp, Set.range_comp,
      hp.2.1, hcr, hr', hrB, e₁, e₂, e₃]
    exact whiskered_union_eq
  · obtain ⟨s, w⟩ := p
    have hs : Manifold.halfLineCoord s < min δ₁ (1 / 2) := hp'
    refine (hin (s, Sum.inl w) (lt_of_lt_of_le hs (min_le_left _ _))).trans ?_
    change A₁ (ιc ((cylinder circle).inCollar (s, w))) = _
    rw [cAi s w (le_of_lt (lt_of_lt_of_le hs (min_le_right _ _))), e₁₂]
  · obtain ⟨s, w⟩ := p
    have hs : Manifold.halfLineCoord s < min δ₁ ε₁ := hp'
    refine (hin (s, Sum.inr w) (lt_of_lt_of_le hs (min_le_left _ _))).trans ?_
    change A₂ (ι' (copants.inCollar (s, w))) = _
    rw [qi s w (lt_of_lt_of_le hs (min_le_right _ _)), e₂₁]
  · obtain ⟨s, w⟩ := p
    refine (hout (s, Sum.inl w) hp').trans ?_
    exact po s w
  · obtain ⟨s, w⟩ := p
    have hs : Manifold.halfLineCoord s < min δ₂ ε₅ := hp'
    refine (hout (s, Sum.inr w) (lt_of_lt_of_le hs (min_le_left _ _))).trans ?_
    change A₃ (ιB ((cylinder circle).outCollar (s, w))) = _
    rw [bo s w (lt_of_lt_of_le hs (min_le_right _ _)), e₃₂]

end Whiskered

end BordismB
