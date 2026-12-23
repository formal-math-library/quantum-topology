/-
Gluing planar bordisms into the legs of the pair of pants.
-/
import Canon.Lemmas.Bordism.GluingPlanar
import Canon.Lemmas.Bordism.PlanarModel
import Canon.Lemmas.Manifold.SumCollar
import Canon.Lemmas.PlanarDomain.Diffeo.Scale
import Canon.Lemmas.PlanarDomain.PolarDiffeo

/-!
# Gluing into the legs of the pair of pants

The standard pair of pants is the closed unit disc with two round holes of radius `1 / 12` about
`-1 / 4` and `1 / 4`.  A bordism into the circle with a planar embedding into the closed unit
disc, whose outgoing collar is the reflected polar collar of the unit circle, fits into a hole
after scaling by `1 / 12`.  This file shows that every gluing of two such bordisms with the pair
of pants is planar, and describes its image and its collars.

## Main results

* `PlanarDomain.pants_union_image_eq`: the union of the pair of pants with two scaled regions.
* `BordismB.IsGluing.exists_isPlanarEmbedding_legs`: the planar embedding of the gluing, for any
  standard model of the pair of pants, with its restrictions to the pieces.
* `BordismB.IsGluing.exists_isPlanarEmbedding_pants`: the planar embedding of the gluing with
  `BordismB.pants`.
-/

open Set Filter Function
open scoped ContDiff Topology Manifold

noncomputable section

namespace PlanarDomain

/-- Membership in the image of a set under the placement `w ↦ b + w / 12`. -/
theorem mem_image_add_div_twelve (b : ℂ) (S : Set ℂ) (z : ℂ) :
    z ∈ (fun w : ℂ => b + w / 12) '' S ↔ 12 * (z - b) ∈ S := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    have e : 12 * (b + w / 12 - b) = w := by ring
    rwa [e]
  · intro h
    exact ⟨12 * (z - b), h, by ring⟩

/-- The placement `w ↦ b + w / 12` carries the open disc of radius `ρ` about `c` to the open
disc of radius `ρ / 12` about `b + c / 12`. -/
theorem image_add_div_twelve_ball (b c : ℂ) (ρ : ℝ) :
    (fun w : ℂ => b + w / 12) '' Metric.ball c ρ = Metric.ball (b + c / 12) (ρ / 12) := by
  ext z
  rw [mem_image_add_div_twelve, Metric.mem_ball, Metric.mem_ball, dist_eq_norm, dist_eq_norm]
  have e : 12 * (z - b) - c = 12 * (z - (b + c / 12)) := by ring
  rw [e, norm_mul]
  norm_num
  constructor <;> intro h <;> linarith

/-- **Filling the holes of the pair of pants.**  The union of the standard pair of pants with
the complements in the closed unit disc of two sets `U₁`, `U₂` inside the open unit disc, scaled
by `1 / 12` into the two holes, is the complement in the closed unit disc of the two scaled
sets. -/
theorem pants_union_image_eq {U₁ U₂ : Set ℂ} (hU₁ : U₁ ⊆ Metric.ball 0 1)
    (hU₂ : U₂ ⊆ Metric.ball 0 1) :
    {z : ℂ | ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z + 1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖} ∪
        ((fun z : ℂ => -1 / 4 + z / 12) '' (Metric.closedBall 0 1 \ U₁) ∪
          (fun z : ℂ => 1 / 4 + z / 12) '' (Metric.closedBall 0 1 \ U₂)) =
      Metric.closedBall 0 1 \
        ((fun z : ℂ => -1 / 4 + z / 12) '' U₁ ∪ (fun z : ℂ => 1 / 4 + z / 12) '' U₂) := by
  have e₁ : ∀ z : ℂ, z - -1 / 4 = z + 1 / 4 := fun z => by ring
  have hn : ∀ w : ℂ, ‖12 * w‖ = 12 * ‖w‖ := fun w => by
    rw [norm_mul]
    norm_num
  have htri : ∀ z : ℂ, 1 / 2 ≤ ‖z + 1 / 4‖ + ‖z - 1 / 4‖ := fun z => by
    have h := norm_sub_le (z + 1 / 4) (z - 1 / 4)
    have e : z + 1 / 4 - (z - 1 / 4) = 1 / 2 := by ring
    have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [e, h4] at h
    exact h
  have hz₁ : ∀ z : ℂ, ‖z‖ ≤ ‖z + 1 / 4‖ + 1 / 4 := fun z => by
    have h := norm_sub_le (z + 1 / 4) (1 / 4 : ℂ)
    have h4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    rwa [add_sub_cancel_right, h4] at h
  have hz₂ : ∀ z : ℂ, ‖z‖ ≤ ‖z - 1 / 4‖ + 1 / 4 := fun z => by
    have h := norm_add_le (z - 1 / 4) (1 / 4 : ℂ)
    have h4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    rwa [sub_add_cancel, h4] at h
  ext z
  simp only [mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, mem_image_add_div_twelve, e₁,
    mem_closedBall_zero_iff, hn, not_or]
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨h1, fun h => ?_, fun h => ?_⟩
      · have := mem_ball_zero_iff.1 (hU₁ h)
        rw [hn] at this
        linarith
      · have := mem_ball_zero_iff.1 (hU₂ h)
        rw [hn] at this
        linarith
    · refine ⟨by linarith [hz₁ z], h2, fun h => ?_⟩
      have := mem_ball_zero_iff.1 (hU₂ h)
      rw [hn] at this
      linarith [htri z]
    · refine ⟨by linarith [hz₂ z], fun h => ?_, h2⟩
      have := mem_ball_zero_iff.1 (hU₁ h)
      rw [hn] at this
      linarith [htri z]
  · rintro ⟨h1, h2, h3⟩
    by_cases ha : ‖z + 1 / 4‖ ≤ 1 / 12
    · exact Or.inr (Or.inl ⟨by linarith, h2⟩)
    · by_cases hb : ‖z - 1 / 4‖ ≤ 1 / 12
      · exact Or.inr (Or.inr ⟨by linarith, h3⟩)
      · exact Or.inl ⟨h1, (not_le.1 ha).le, (not_le.1 hb).le⟩

end PlanarDomain

namespace BordismB

section PantsLegs

open PlanarDomain ClosedOrientedManifold

variable {M₁ M₂ : ClosedOrientedManifold 1} {W₁ : BordismB M₁ circle} {W₂ : BordismB M₂ circle}
  {X : BordismB (M₁.sum M₂) circle} {j₁ : (W₁.sum W₂).carrier → X.carrier}
  {j₂ : pants.carrier → X.carrier} {ι₁ : W₁.carrier → ℂ} {ι₂ : W₂.carrier → ℂ} {U₁ U₂ : Set ℂ}

/-- **Gluing planar bordisms into the legs of a standard pair of pants.**  Let `W₁` and `W₂` be
bordisms into the circle with planar embeddings into the closed unit disc, whose outgoing collars
are the reflected polar collar of the unit circle, and let `ιp` be a standard model of the pair of
pants `V`.  A gluing `X` of the disjoint union of `W₁` and `W₂` with `V` has a planar embedding
which is `ιp` on `V` and the placements of the two given ones, scaled by `1 / 12` to `-1 / 4` and
`1 / 4`, on `W₁` and `W₂`. -/
theorem IsGluing.exists_isPlanarEmbedding_legs {V : BordismB (circle.sum circle) circle}
    {ιp : V.carrier → ℂ} {j₁ : (W₁.sum W₂).carrier → X.carrier} {j₂ : V.carrier → X.carrier}
    (hp : IsStandardPants V ιp) (h : IsGluing (W₁.sum W₂) V X j₁ j₂)
    (h₁ : W₁.IsPlanarEmbedding ι₁) (h₂ : W₂.IsPlanarEmbedding ι₂)
    (hU₁ : U₁ ⊆ Metric.ball 0 1) (hU₂ : U₂ ⊆ Metric.ball 0 1)
    (hι₁ : range ι₁ = Metric.closedBall 0 1 \ U₁) (hι₂ : range ι₂ = Metric.closedBall 0 1 \ U₂)
    (ho₁ : ∀ p : EuclideanHalfSpace 1 × Circle, Manifold.halfLineCoord p.1 ≤ 1 / 2 →
      ι₁ (W₁.outCollar p) = polar 0 1 (-Manifold.halfLineCoord p.1, p.2))
    (ho₂ : ∀ p : EuclideanHalfSpace 1 × Circle, Manifold.halfLineCoord p.1 ≤ 1 / 2 →
      ι₂ (W₂.outCollar p) = polar 0 1 (-Manifold.halfLineCoord p.1, p.2)) :
    ∃ ι : X.carrier → ℂ, X.IsPlanarEmbedding ι ∧
      range ι = Metric.closedBall 0 1 \
        ((fun z : ℂ => -1 / 4 + z / 12) '' U₁ ∪ (fun z : ℂ => 1 / 4 + z / 12) '' U₂) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ (s : EuclideanHalfSpace 1) (x : M₁.carrier), s.1 0 < ε →
        ι (X.inCollar (s, Sum.inl x)) = -1 / 4 + ι₁ (W₁.inCollar (s, x)) / 12) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ (s : EuclideanHalfSpace 1) (x : M₂.carrier), s.1 0 < ε →
        ι (X.inCollar (s, Sum.inr x)) = 1 / 4 + ι₂ (W₂.inCollar (s, x)) / 12) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Circle, p.1.1 0 < ε →
        ι (X.outCollar p) = polar 0 1 (-Manifold.halfLineCoord p.1, p.2)) ∧
      (∀ w, ι (j₁ (Sum.inl w)) = -1 / 4 + ι₁ w / 12) ∧
      (∀ w, ι (j₁ (Sum.inr w)) = 1 / 4 + ι₂ w / 12) ∧ ∀ v, ι (j₂ v) = ιp v := by
  have hr₁ : ∀ w, ‖ι₁ w‖ ≤ 1 := fun w => by
    have h : ι₁ w ∈ Metric.closedBall (0 : ℂ) 1 \ U₁ := hι₁ ▸ mem_range_self w
    exact mem_closedBall_zero_iff.1 h.1
  have hr₂ : ∀ w, ‖ι₂ w‖ ≤ 1 := fun w => by
    have h : ι₂ w ∈ Metric.closedBall (0 : ℂ) 1 \ U₂ := hι₂ ▸ mem_range_self w
    exact mem_closedBall_zero_iff.1 h.1
  have hA₁ := PlaneDiffeo.isOrientedDiffeo_affineHomeomorph (0 : ℂ) (-1 / 4) (c := 1 / 12)
    (by norm_num)
  have hA₂ := PlaneDiffeo.isOrientedDiffeo_affineHomeomorph (0 : ℂ) (1 / 4) (c := 1 / 12)
    (by norm_num)
  set A₁ := PlaneDiffeo.affineHomeomorph (0 : ℂ) (-1 / 4) (1 / 12) (by norm_num) with hA₁def
  set A₂ := PlaneDiffeo.affineHomeomorph (0 : ℂ) (1 / 4) (1 / 12) (by norm_num) with hA₂def
  have hA₁v : ∀ z, A₁ z = -1 / 4 + (1 / 12 : ℝ) • z := fun z => by
    rw [hA₁def, PlaneDiffeo.affineHomeomorph_apply, sub_zero]
  have hA₂v : ∀ z, A₂ z = 1 / 4 + (1 / 12 : ℝ) • z := fun z => by
    rw [hA₂def, PlaneDiffeo.affineHomeomorph_apply, sub_zero]
  have hA₁c : ∀ z, A₁ z = -1 / 4 + z / 12 := fun z => by
    rw [hA₁v, Complex.real_smul]
    push_cast
    ring
  have hA₂c : ∀ z, A₂ z = 1 / 4 + z / 12 := fun z => by
    rw [hA₂v, Complex.real_smul]
    push_cast
    ring
  have hn12 : ∀ z : ℂ, ‖z / 12‖ = ‖z‖ / 12 := fun z => by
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
  have hpr : ∀ w, ‖ιp w‖ ≤ 1 ∧ 1 / 12 ≤ ‖ιp w + 1 / 4‖ ∧ 1 / 12 ≤ ‖ιp w - 1 / 4‖ := fun w => by
    have h : ιp w ∈ {z : ℂ | ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z + 1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖} :=
      hp.2.1 ▸ mem_range_self w
    exact h
  have hdisj : Disjoint (range (A₁ ∘ ι₁)) (range (A₂ ∘ ι₂)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨d, rfl⟩ ⟨c, hc⟩
    have h1 := hnA₁ (ι₁ d)
    have h2 := hnA₂ (ι₂ c)
    change A₂ (ι₂ c) = A₁ (ι₁ d) at hc
    rw [hc] at h2
    have h3 : ‖(1 / 2 : ℂ)‖ ≤ ‖A₁ (ι₁ d) + 1 / 4‖ + ‖A₁ (ι₁ d) - 1 / 4‖ := by
      have h := norm_sub_le (A₁ (ι₁ d) + 1 / 4) (A₁ (ι₁ d) - 1 / 4)
      have e : A₁ (ι₁ d) + 1 / 4 - (A₁ (ι₁ d) - 1 / 4) = 1 / 2 := by ring
      rwa [e] at h
    have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have := hr₁ d
    have := hr₂ c
    linarith
  have hs := (h₁.comp_isOrientedDiffeo hA₁).sum (h₂.comp_isOrientedDiffeo hA₂) hdisj
  have hcoord0 : Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 := by simp
  -- the collars, in polar form
  have hpl : ∀ (s : EuclideanHalfSpace 1) (w : circle.carrier),
      ιp (V.inCollar (s, Sum.inl w)) = polar (-1 / 4) (1 / 12) (Manifold.halfLineCoord s, w) :=
    fun s w => hp.inCollar_inl_eq_polar (s, w)
  have hpr2 : ∀ (s : EuclideanHalfSpace 1) (w : circle.carrier),
      ιp (V.inCollar (s, Sum.inr w)) = polar (1 / 4) (1 / 12) (Manifold.halfLineCoord s, w) :=
    fun s w => hp.inCollar_inr_eq_polar (s, w)
  have hpo : ∀ (s : EuclideanHalfSpace 1) (w : circle.carrier),
      ιp (V.outCollar (s, w)) = polar 0 1 (-Manifold.halfLineCoord s, w) :=
    fun s w => hp.outCollar_eq_polar (s, w)
  have ho₁' : ∀ (s : EuclideanHalfSpace 1) (w : circle.carrier), Manifold.halfLineCoord s ≤ 1 / 2 →
      ι₁ (W₁.outCollar (s, w)) = polar 0 1 (-Manifold.halfLineCoord s, w) :=
    fun s w hs => ho₁ (s, w) hs
  have ho₂' : ∀ (s : EuclideanHalfSpace 1) (w : circle.carrier), Manifold.halfLineCoord s ≤ 1 / 2 →
      ι₂ (W₂.outCollar (s, w)) = polar 0 1 (-Manifold.halfLineCoord s, w) :=
    fun s w hs => ho₂ (s, w) hs
  -- the values of the collars at height `0`
  have h10 : ∀ w : circle.carrier,
      ι₁ (W₁.outCollar (Manifold.halfLineMk 0, w)) = (Subtype.val w : ℂ) := fun w => by
    rw [ho₁' _ _ (by rw [hcoord0]; norm_num), hcoord0, neg_zero]
    exact (polar_zero_right 0 1 w).trans (by simp)
  have h20 : ∀ w : circle.carrier,
      ι₂ (W₂.outCollar (Manifold.halfLineMk 0, w)) = (Subtype.val w : ℂ) := fun w => by
    rw [ho₂' _ _ (by rw [hcoord0]; norm_num), hcoord0, neg_zero]
    exact (polar_zero_right 0 1 w).trans (by simp)
  have hpl0 : ∀ w : circle.carrier,
      ιp (V.inCollar (Manifold.halfLineMk 0, Sum.inl w)) = -1 / 4 + (Subtype.val w : ℂ) / 12 :=
    fun w => by
      rw [hpl, hcoord0]
      refine (polar_zero_right (-1 / 4) (1 / 12) w).trans ?_
      push_cast
      ring
  have hpr0 : ∀ w : circle.carrier,
      ιp (V.inCollar (Manifold.halfLineMk 0, Sum.inr w)) = 1 / 4 + (Subtype.val w : ℂ) / 12 :=
    fun w => by
      rw [hpr2, hcoord0]
      refine (polar_zero_right (1 / 4) (1 / 12) w).trans ?_
      push_cast
      ring
  have hmeet : ∀ (w₁ : (W₁.sum W₂).carrier) (w₂ : V.carrier),
      Sum.elim (A₁ ∘ ι₁) (A₂ ∘ ι₂) w₁ = ιp w₂ ↔ ∃ y : (circle.sum circle).carrier,
        w₁ = (W₁.sum W₂).outCollar (Manifold.halfLineMk 0, y) ∧
          w₂ = V.inCollar (Manifold.halfLineMk 0, y) := by
    intro w₁ w₂
    constructor
    · intro hz
      rcases w₁ with d | c
      · change A₁ (ι₁ d) = ιp w₂ at hz
        have h1 := hnA₁ (ι₁ d)
        have h2 := (hpr w₂).2.1
        rw [← hz] at h2
        have h3 : ‖ι₁ d‖ = 1 := le_antisymm (hr₁ d) (by linarith)
        let w : circle.carrier := (⟨ι₁ d, mem_sphere_zero_iff_norm.2 h3⟩ : Circle)
        refine ⟨Sum.inl w, congrArg Sum.inl (h₁.1 ?_), hp.1.1 ?_⟩
        · exact (h10 w).symm
        · exact hz.symm.trans ((hA₁c _).trans (hpl0 w).symm)
      · change A₂ (ι₂ c) = ιp w₂ at hz
        have h1 := hnA₂ (ι₂ c)
        have h2 := (hpr w₂).2.2
        rw [← hz] at h2
        have h3 : ‖ι₂ c‖ = 1 := le_antisymm (hr₂ c) (by linarith)
        let w : circle.carrier := (⟨ι₂ c, mem_sphere_zero_iff_norm.2 h3⟩ : Circle)
        refine ⟨Sum.inr w, congrArg Sum.inr (h₂.1 ?_), hp.1.1 ?_⟩
        · exact (h20 w).symm
        · exact hz.symm.trans ((hA₂c _).trans (hpr0 w).symm)
    · rintro ⟨y, rfl, rfl⟩
      rcases y with w | w
      · exact (congrArg A₁ (h10 w)).trans ((hA₁c _).trans (hpl0 w).symm)
      · exact (congrArg A₂ (h20 w)).trans ((hA₂c _).trans (hpr0 w).symm)
  have hbi : ∀ y : (circle.sum circle).carrier,
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
        (bicollar (W₁.sum W₂) V (Sum.elim (A₁ ∘ ι₁) (A₂ ∘ ι₂)) ιp) (0, y) := by
    have hU : ∀ w : circle.carrier,
        {q : ℝ × circle.carrier | -(1 / 2) < q.1} ∈ 𝓝 ((0 : ℝ), w) := fun w =>
      (isOpen_lt continuous_const continuous_fst).mem_nhds (by norm_num)
    intro y
    rcases y with w | w
    · refine Manifold.isLocalDiffeomorphAt_of_comp_prodMap_id_inl ?_
      have hev : (fun q : ℝ × circle.carrier => polar (-1 / 4) (1 / 12) q) =ᶠ[𝓝 ((0 : ℝ), w)]
          (fun q : ℝ × circle.carrier => bicollar (W₁.sum W₂) V
            (Sum.elim (A₁ ∘ ι₁) (A₂ ∘ ι₂)) ιp (q.1, Sum.inl q.2)) := by
        filter_upwards [hU w] with q hq
        obtain ⟨t, w'⟩ := q
        have hq' : -(1 / 2) < t := hq
        change polar (-1 / 4) (1 / 12) (t, w') = bicollar (W₁.sum W₂) V
          (Sum.elim (A₁ ∘ ι₁) (A₂ ∘ ι₂)) ιp (t, Sum.inl w')
        unfold bicollar
        split_ifs with ht
        · change _ = A₁ (ι₁ (W₁.outCollar (Manifold.halfLineMk (-t), w')))
          have ht' : t ≤ 0 := ht
          have hcm : Manifold.halfLineCoord (Manifold.halfLineMk (-t)) = -t :=
            Manifold.halfLineCoord_mk_of_nonneg (by linarith)
          rw [ho₁' _ _ (by rw [hcm]; linarith), hcm, neg_neg, hA₁v, add_smul_polar, mul_one]
        · change _ = ιp (V.inCollar (Manifold.halfLineMk t, Sum.inl w'))
          have ht' : ¬ t ≤ 0 := ht
          rw [hpl, Manifold.halfLineCoord_mk_of_nonneg (by linarith [not_le.1 ht'])]
      exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (isLocalDiffeomorph_polar (-1 / 4) (by norm_num) (0, w)) hev
    · refine Manifold.isLocalDiffeomorphAt_of_comp_prodMap_id_inr ?_
      have hev : (fun q : ℝ × circle.carrier => polar (1 / 4) (1 / 12) q) =ᶠ[𝓝 ((0 : ℝ), w)]
          (fun q : ℝ × circle.carrier => bicollar (W₁.sum W₂) V
            (Sum.elim (A₁ ∘ ι₁) (A₂ ∘ ι₂)) ιp (q.1, Sum.inr q.2)) := by
        filter_upwards [hU w] with q hq
        obtain ⟨t, w'⟩ := q
        have hq' : -(1 / 2) < t := hq
        change polar (1 / 4) (1 / 12) (t, w') = bicollar (W₁.sum W₂) V
          (Sum.elim (A₁ ∘ ι₁) (A₂ ∘ ι₂)) ιp (t, Sum.inr w')
        unfold bicollar
        split_ifs with ht
        · change _ = A₂ (ι₂ (W₂.outCollar (Manifold.halfLineMk (-t), w')))
          have ht' : t ≤ 0 := ht
          have hcm : Manifold.halfLineCoord (Manifold.halfLineMk (-t)) = -t :=
            Manifold.halfLineCoord_mk_of_nonneg (by linarith)
          rw [ho₂' _ _ (by rw [hcm]; linarith), hcm, neg_neg, hA₂v, add_smul_polar, mul_one]
        · change _ = ιp (V.inCollar (Manifold.halfLineMk t, Sum.inr w'))
          have ht' : ¬ t ≤ 0 := ht
          rw [hpr2, Manifold.halfLineCoord_mk_of_nonneg (by linarith [not_le.1 ht'])]
      exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (isLocalDiffeomorph_polar (1 / 4) (by norm_num) (0, w)) hev
  obtain ⟨ι, hι, hl, hr, hrange, ⟨ε₁, hε₁, hin⟩, ⟨ε₂, hε₂, hout⟩⟩ :=
    h.exists_isPlanarEmbedding hs hp.1 hmeet hbi
  refine ⟨ι, hι, ?_, ⟨ε₁, hε₁, fun s x hsx => ?_⟩, ⟨ε₁, hε₁, fun s x hsx => ?_⟩,
    ⟨ε₂, hε₂, fun p hp' => ?_⟩, fun w => (hl _).trans (hA₁c _), fun w => (hl _).trans (hA₂c _),
    hr⟩
  · have e₁ : (A₁ : ℂ → ℂ) = fun z : ℂ => -1 / 4 + z / 12 := funext hA₁c
    have e₂ : (A₂ : ℂ → ℂ) = fun z : ℂ => 1 / 4 + z / 12 := funext hA₂c
    rw [hrange]
    change range (Sum.elim (A₁ ∘ ι₁) (A₂ ∘ ι₂) : W₁.carrier ⊕ W₂.carrier → ℂ) ∪ range ιp = _
    rw [Set.Sum.elim_range, Set.range_comp, Set.range_comp, hp.2.1, Set.union_comm, e₁, e₂,
      hι₁, hι₂]
    exact pants_union_image_eq hU₁ hU₂
  · exact (hin (s, Sum.inl x) hsx).trans (hA₁c _)
  · exact (hin (s, Sum.inr x) hsx).trans (hA₂c _)
  · exact (hout p hp').trans (hpo p.1 p.2)

/-- **Gluing planar bordisms into the legs of the pair of pants.**  Let `W₁` and `W₂` be
bordisms into the circle with planar embeddings into the closed unit disc, whose outgoing collars
are the reflected polar collar of the unit circle.  A gluing `X` of their disjoint union with the
pair of pants has a planar embedding.  If the images of `W₁` and `W₂` are the complements in the
closed unit disc of `U₁` and `U₂`, its image is the complement of `U₁` scaled by `1 / 12` about
`-1 / 4` and of `U₂` scaled by `1 / 12` about `1 / 4`; its incoming collars are the scaled
incoming collars of `W₁` and `W₂`, and its outgoing collar is the reflected polar collar of the
unit circle. -/
theorem IsGluing.exists_isPlanarEmbedding_pants (h : IsGluing (W₁.sum W₂) pants X j₁ j₂)
    (h₁ : W₁.IsPlanarEmbedding ι₁) (h₂ : W₂.IsPlanarEmbedding ι₂)
    (hU₁ : U₁ ⊆ Metric.ball 0 1) (hU₂ : U₂ ⊆ Metric.ball 0 1)
    (hι₁ : range ι₁ = Metric.closedBall 0 1 \ U₁) (hι₂ : range ι₂ = Metric.closedBall 0 1 \ U₂)
    (ho₁ : ∀ p : EuclideanHalfSpace 1 × Circle, Manifold.halfLineCoord p.1 ≤ 1 / 2 →
      ι₁ (W₁.outCollar p) = polar 0 1 (-Manifold.halfLineCoord p.1, p.2))
    (ho₂ : ∀ p : EuclideanHalfSpace 1 × Circle, Manifold.halfLineCoord p.1 ≤ 1 / 2 →
      ι₂ (W₂.outCollar p) = polar 0 1 (-Manifold.halfLineCoord p.1, p.2)) :
    ∃ ι : X.carrier → ℂ, X.IsPlanarEmbedding ι ∧
      range ι = Metric.closedBall 0 1 \
        ((fun z : ℂ => -1 / 4 + z / 12) '' U₁ ∪ (fun z : ℂ => 1 / 4 + z / 12) '' U₂) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ (s : EuclideanHalfSpace 1) (x : M₁.carrier), s.1 0 < ε →
        ι (X.inCollar (s, Sum.inl x)) = -1 / 4 + ι₁ (W₁.inCollar (s, x)) / 12) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ (s : EuclideanHalfSpace 1) (x : M₂.carrier), s.1 0 < ε →
        ι (X.inCollar (s, Sum.inr x)) = 1 / 4 + ι₂ (W₂.inCollar (s, x)) / 12) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Circle, p.1.1 0 < ε →
        ι (X.outCollar p) = polar 0 1 (-Manifold.halfLineCoord p.1, p.2) := by
  obtain ⟨ιp, hp⟩ := pants_spec
  obtain ⟨ι, hι, hr, hi₁, hi₂, ho, -⟩ :=
    IsGluing.exists_isPlanarEmbedding_legs hp h h₁ h₂ hU₁ hU₂ hι₁ hι₂ ho₁ ho₂
  exact ⟨ι, hι, hr, hi₁, hi₂, ho⟩

end PantsLegs

end BordismB
