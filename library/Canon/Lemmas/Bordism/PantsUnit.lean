/-
The unit law of the pair of pants.
-/
import Canon.Bordism.Category
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.PlanarModel
import Canon.Lemmas.Bordism.SmoothDomain
import Canon.Lemmas.Manifold.SumCollar
import Canon.Lemmas.PlanarDomain.PolarDiffeo

/-!
# The unit law of the pair of pants

Capping the first leg of the pair of pants with the disc gives the cylinder over the circle:
in the bordism category, the disjoint union of the disc and the identity of the circle, followed
by the pair of pants, is the class of the cylinder whose incoming end is read through the
identification `∅ ⊔ S¹ ≃ S¹`.  A field theory therefore sends the disc to a left unit for the
multiplication that it attaches to the pair of pants.

The proof is carried out in the plane.  The pair of pants is the unit disc with two round holes;
the disc fills the first hole, a round annulus (a planar model of the cylinder) fills the second
one up to a smaller round hole, and a diffeomorphism of the plane moves that hole to the centre,
which turns the union into a round annulus about the origin, again a model of the cylinder.

## Main results

* `BordismB.exists_isGluing_disc_cylinder_pants`: the unit law as a gluing of bordisms.
* `BordismB.mk_disc_sum_cylinder_comp_mk_pants`: the unit law as an equation between morphisms.
-/

open Set Filter Function CategoryTheory
open scoped ContDiff Topology Manifold

noncomputable section

namespace BordismB

section UnitLaw

open PlanarDomain ClosedOrientedManifold

/-- **The unit law of the pair of pants.**  Capping the first leg of the pair of pants with the
disc gives the cylinder over the circle: the cylinder, its incoming end read through the
identification `∅ ⊔ S¹ ≃ S¹`, is a gluing of the disjoint union of the disc and the cylinder
with the pair of pants. -/
theorem exists_isGluing_disc_cylinder_pants :
    ∃ (j₁ : (disc.sum (cylinder circle)).carrier →
        ((cylinder circle).relabelIn (emptySum circle) (preserves_emptySum circle)).carrier)
      (j₂ : pants.carrier →
        ((cylinder circle).relabelIn (emptySum circle) (preserves_emptySum circle)).carrier),
      IsGluing (disc.sum (cylinder circle)) pants
        ((cylinder circle).relabelIn (emptySum circle) (preserves_emptySum circle)) j₁ j₂ := by
  obtain ⟨ιd, hd⟩ := disc_spec
  obtain ⟨ιp, hp⟩ := pants_spec
  obtain ⟨ιc, hc, hcr, hcin, hcout⟩ :=
    exists_isPlanarEmbedding_cylinder (ρ₀ := 1 / 8) (by norm_num) (by norm_num)
  obtain ⟨ιx, hx, hxr, hxin, hxout⟩ :=
    exists_isPlanarEmbedding_cylinder (ρ₀ := 1 / 96) (by norm_num) (by norm_num)
  obtain ⟨G, hG, hGin, hGout⟩ := PlaneDiffeo.exists_isOrientedDiffeo_translate (1 / 4 : ℂ)
    (-(1 / 4) : ℂ) (r := 1 / 48) (R := 1 / 2) (by norm_num) (by norm_num)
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
  -- the two placements in complex notation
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
  -- the images of the four embeddings
  have hdr : ∀ d, ‖ιd d‖ ≤ 1 := fun d => by
    have h : ιd d ∈ Metric.closedBall (0 : ℂ) 1 := hd.2.1 ▸ mem_range_self d
    simpa using h
  have hcr' : ∀ c, 1 / 8 ≤ ‖ιc c‖ ∧ ‖ιc c‖ ≤ 1 := fun c => by
    have h : ιc c ∈ {z : ℂ | 1 / 8 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := hcr ▸ mem_range_self c
    exact h
  have hpr : ∀ w, ‖ιp w‖ ≤ 1 ∧ 1 / 12 ≤ ‖ιp w + 1 / 4‖ ∧ 1 / 12 ≤ ‖ιp w - 1 / 4‖ := fun w => by
    have h : ιp w ∈ {z : ℂ | ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z + 1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖} :=
      hp.2.1 ▸ mem_range_self w
    exact h
  have hxr' : ∀ z, z ∈ range ιx ↔ 1 / 96 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 := fun z => by
    rw [hxr]
    exact Iff.rfl
  -- the ambient diffeomorphism
  have hGt : ∀ z : ℂ, ‖z - 1 / 4‖ ≤ 1 / 48 → G z = z - 1 / 4 := fun z hz => by
    rw [hGin z (by rw [dist_eq_norm]; exact hz)]
    ring
  have hGid : ∀ z : ℂ, 3 / 4 ≤ ‖z‖ → G z = z := fun z hz => by
    refine hGout z fun t ht => ?_
    have h1 : (1 / 4 : ℂ) + t • (-(1 / 4) : ℂ) = (((1 - t) / 4 : ℝ) : ℂ) := by
      rw [Complex.real_smul]
      push_cast
      ring
    have h2 : ‖(((1 - t) / 4 : ℝ) : ℂ)‖ ≤ 1 / 4 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2])]
      linarith [ht.1]
    rw [dist_eq_norm, h1]
    have h3 := norm_sub_norm_le z (((1 - t) / 4 : ℝ) : ℂ)
    linarith
  have hG1 : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖G z‖ ≤ 1 := fun z hz => by
    by_contra hcon
    have h1 : G (G z) = G z := hGid _ (by linarith [not_le.1 hcon])
    have h2 : G z = z := G.injective h1
    rw [h2] at hcon
    exact hcon hz
  have hG2 : ∀ z : ℂ, 1 / 96 ≤ ‖z - 1 / 4‖ → 1 / 96 ≤ ‖G z‖ := fun z hz => by
    by_contra hcon
    have hlt := not_le.1 hcon
    have h1 : G (G z + 1 / 4) = G z := by
      rw [hGt _ (by rw [add_sub_cancel_right]; linarith)]
      ring
    have h2 : G z + 1 / 4 = z := G.injective h1
    have h3 : ‖z - 1 / 4‖ = ‖G z‖ := by
      rw [← h2, add_sub_cancel_right]
      rw [h2]
    linarith
  have hdisj : Disjoint (range (A₁ ∘ ιd)) (range (A₂ ∘ ιc)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨d, rfl⟩ ⟨c, hc⟩
    have h1 := hnA₁ (ιd d)
    have h2 := hnA₂ (ιc c)
    change A₂ (ιc c) = A₁ (ιd d) at hc
    rw [hc] at h2
    have h3 : ‖(1 / 2 : ℂ)‖ ≤ ‖A₁ (ιd d) + 1 / 4‖ + ‖A₁ (ιd d) - 1 / 4‖ := by
      have h := norm_sub_le (A₁ (ιd d) + 1 / 4) (A₁ (ιd d) - 1 / 4)
      have e : A₁ (ιd d) + 1 / 4 - (A₁ (ιd d) - 1 / 4) = 1 / 2 := by ring
      rwa [e] at h
    have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have := hdr d
    have := (hcr' c).2
    linarith
  have h₁ := (hd.1.comp_isOrientedDiffeo hA₁).sum (hc.comp_isOrientedDiffeo hA₂) hdisj
  have hx' : ((cylinder circle).relabelIn (emptySum circle)
      (preserves_emptySum circle)).IsPlanarEmbedding ιx := hx
  have hcover : G '' range (Sum.elim (A₁ ∘ ιd) (A₂ ∘ ιc)) ∪ G '' range ιp = range ιx := by
    apply Subset.antisymm
    · rintro _ (⟨_, ⟨w | w, rfl⟩, rfl⟩ | ⟨_, ⟨w, rfl⟩, rfl⟩)
      · rw [hxr']
        change 1 / 96 ≤ ‖G (A₁ (ιd w))‖ ∧ ‖G (A₁ (ιd w))‖ ≤ 1
        have h1 := hnA₁ (ιd w)
        have h2 := hdr w
        have h3 : ‖(1 / 2 : ℂ)‖ ≤ ‖A₁ (ιd w) + 1 / 4‖ + ‖A₁ (ιd w) - 1 / 4‖ := by
          have h := norm_sub_le (A₁ (ιd w) + 1 / 4) (A₁ (ιd w) - 1 / 4)
          have e : A₁ (ιd w) + 1 / 4 - (A₁ (ιd w) - 1 / 4) = 1 / 2 := by ring
          rwa [e] at h
        have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        have h5 : ‖A₁ (ιd w)‖ ≤ ‖A₁ (ιd w) + 1 / 4‖ + ‖(1 / 4 : ℂ)‖ := by
          have h := norm_sub_le (A₁ (ιd w) + 1 / 4) (1 / 4 : ℂ)
          rwa [add_sub_cancel_right] at h
        have h6 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
        exact ⟨hG2 _ (by linarith), hG1 _ (by linarith)⟩
      · rw [hxr']
        change 1 / 96 ≤ ‖G (A₂ (ιc w))‖ ∧ ‖G (A₂ (ιc w))‖ ≤ 1
        have h1 := hnA₂ (ιc w)
        have h2 := hcr' w
        have h5 : ‖A₂ (ιc w)‖ ≤ ‖A₂ (ιc w) - 1 / 4‖ + ‖(1 / 4 : ℂ)‖ := by
          have h := norm_add_le (A₂ (ιc w) - 1 / 4) (1 / 4 : ℂ)
          rwa [sub_add_cancel] at h
        have h6 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
        exact ⟨hG2 _ (by linarith [h2.1]), hG1 _ (by linarith [h2.2])⟩
      · rw [hxr']
        have h2 := hpr w
        exact ⟨hG2 _ (by linarith [h2.2.2]), hG1 _ h2.1⟩
    · intro z hz
      rw [hxr'] at hz
      have hy1 : ‖G.symm z‖ ≤ 1 := by
        by_cases h : 3 / 4 ≤ ‖G.symm z‖
        · have h1 := hGid _ h
          rw [G.apply_symm_apply] at h1
          rw [← h1]
          exact hz.2
        · linarith [not_le.1 h]
      have hy2 : 1 / 96 ≤ ‖G.symm z - 1 / 4‖ := by
        by_contra hcon
        have hlt := not_le.1 hcon
        have h1 := hGt (G.symm z) (by linarith)
        rw [G.apply_symm_apply] at h1
        rw [← h1] at hlt
        linarith [hz.1]
      by_cases ha : ‖G.symm z + 1 / 4‖ ≤ 1 / 12
      · have hmem : 12 * (G.symm z + 1 / 4) ∈ range ιd := by
          rw [hd.2.1, mem_closedBall_zero_iff, norm_mul]
          norm_num
          linarith
        obtain ⟨d, hd'⟩ := hmem
        refine Or.inl ⟨G.symm z, ⟨Sum.inl d, ?_⟩, G.apply_symm_apply z⟩
        change A₁ (ιd d) = G.symm z
        rw [hA₁c, hd']
        ring
      · by_cases hb : ‖G.symm z - 1 / 4‖ ≤ 1 / 12
        · have hmem : 12 * (G.symm z - 1 / 4) ∈ range ιc := by
            rw [hcr]
            change 1 / 8 ≤ ‖12 * (G.symm z - 1 / 4)‖ ∧ ‖12 * (G.symm z - 1 / 4)‖ ≤ 1
            rw [norm_mul]
            norm_num
            constructor <;> linarith
          obtain ⟨c, hc'⟩ := hmem
          refine Or.inl ⟨G.symm z, ⟨Sum.inr c, ?_⟩, G.apply_symm_apply z⟩
          change A₂ (ιc c) = G.symm z
          rw [hA₂c, hc']
          ring
        · refine Or.inr ⟨G.symm z, ?_, G.apply_symm_apply z⟩
          rw [hp.2.1]
          exact ⟨hy1, (not_le.1 ha).le, (not_le.1 hb).le⟩
  have hcoord0 : Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 := by simp
  -- the collars, in polar form
  have hdo : ∀ (s : EuclideanHalfSpace 1) (w : circle.carrier),
      ιd (disc.outCollar (s, w)) = polar 0 1 (-Manifold.halfLineCoord s, w) :=
    fun s w => hd.outCollar_eq_polar (s, w)
  have hpl : ∀ (s : EuclideanHalfSpace 1) (w : circle.carrier),
      ιp (pants.inCollar (s, Sum.inl w)) = polar (-1 / 4) (1 / 12) (Manifold.halfLineCoord s, w) :=
    fun s w => hp.inCollar_inl_eq_polar (s, w)
  have hpr2 : ∀ (s : EuclideanHalfSpace 1) (w : circle.carrier),
      ιp (pants.inCollar (s, Sum.inr w)) = polar (1 / 4) (1 / 12) (Manifold.halfLineCoord s, w) :=
    fun s w => hp.inCollar_inr_eq_polar (s, w)
  have hpo : ∀ (s : EuclideanHalfSpace 1) (w : circle.carrier),
      ιp (pants.outCollar (s, w)) = polar 0 1 (-Manifold.halfLineCoord s, w) :=
    fun s w => hp.outCollar_eq_polar (s, w)
  have hci : ∀ (s : EuclideanHalfSpace 1) (w : circle.carrier), Manifold.halfLineCoord s ≤ 1 / 2 →
      ιc ((cylinder circle).inCollar (s, w)) = polar 0 (1 / 8) (Manifold.halfLineCoord s, w) :=
    fun s w h => hcin (s, w) h
  have hco : ∀ (s : EuclideanHalfSpace 1) (w : circle.carrier), Manifold.halfLineCoord s ≤ 1 / 2 →
      ιc ((cylinder circle).outCollar (s, w)) = polar 0 1 (-Manifold.halfLineCoord s, w) :=
    fun s w h => hcout (s, w) h
  have hxi : ∀ (s : EuclideanHalfSpace 1) (w : circle.carrier), Manifold.halfLineCoord s ≤ 1 / 2 →
      ιx ((cylinder circle).inCollar (s, w)) = polar 0 (1 / 96) (Manifold.halfLineCoord s, w) :=
    fun s w h => hxin (s, w) h
  have hxo : ∀ (s : EuclideanHalfSpace 1) (w : circle.carrier), Manifold.halfLineCoord s ≤ 1 / 2 →
      ιx ((cylinder circle).outCollar (s, w)) = polar 0 1 (-Manifold.halfLineCoord s, w) :=
    fun s w h => hxout (s, w) h
  -- the values of the collars at height `0`
  have hd0 : ∀ w : circle.carrier,
      ιd (disc.outCollar (Manifold.halfLineMk 0, w)) = (Subtype.val w : ℂ) := fun w => by
    rw [hdo, hcoord0, neg_zero]
    exact (polar_zero_right 0 1 w).trans (by simp)
  have hc0 : ∀ w : circle.carrier,
      ιc ((cylinder circle).outCollar (Manifold.halfLineMk 0, w)) = (Subtype.val w : ℂ) :=
    fun w => by
      rw [hco _ _ (by rw [hcoord0]; norm_num), hcoord0, neg_zero]
      exact (polar_zero_right 0 1 w).trans (by simp)
  have hpl0 : ∀ w : circle.carrier,
      ιp (pants.inCollar (Manifold.halfLineMk 0, Sum.inl w)) = -1 / 4 + (Subtype.val w : ℂ) / 12 :=
    fun w => by
      rw [hpl, hcoord0]
      refine (polar_zero_right (-1 / 4) (1 / 12) w).trans ?_
      push_cast
      ring
  have hpr0 : ∀ w : circle.carrier,
      ιp (pants.inCollar (Manifold.halfLineMk 0, Sum.inr w)) = 1 / 4 + (Subtype.val w : ℂ) / 12 :=
    fun w => by
      rw [hpr2, hcoord0]
      refine (polar_zero_right (1 / 4) (1 / 12) w).trans ?_
      push_cast
      ring
  have hmeet : ∀ (w₁ : (disc.sum (cylinder circle)).carrier) (w₂ : pants.carrier),
      G (Sum.elim (A₁ ∘ ιd) (A₂ ∘ ιc) w₁) = G (ιp w₂) ↔ ∃ y : (circle.sum circle).carrier,
        w₁ = (disc.sum (cylinder circle)).outCollar (Manifold.halfLineMk 0, y) ∧
          w₂ = pants.inCollar (Manifold.halfLineMk 0, y) := by
    intro w₁ w₂
    constructor
    · intro hG'
      have hz := G.injective hG'
      rcases w₁ with d | c
      · change A₁ (ιd d) = ιp w₂ at hz
        have h1 := hnA₁ (ιd d)
        have h2 := (hpr w₂).2.1
        rw [← hz] at h2
        have h3 : ‖ιd d‖ = 1 := le_antisymm (hdr d) (by linarith)
        let w : circle.carrier := (⟨ιd d, mem_sphere_zero_iff_norm.2 h3⟩ : Circle)
        refine ⟨Sum.inl w, congrArg Sum.inl (hd.1.1 ?_), hp.1.1 ?_⟩
        · exact (hd0 w).symm
        · exact hz.symm.trans ((hA₁c _).trans (hpl0 w).symm)
      · change A₂ (ιc c) = ιp w₂ at hz
        have h1 := hnA₂ (ιc c)
        have h2 := (hpr w₂).2.2
        rw [← hz] at h2
        have h3 : ‖ιc c‖ = 1 := le_antisymm (hcr' c).2 (by linarith)
        let w : circle.carrier := (⟨ιc c, mem_sphere_zero_iff_norm.2 h3⟩ : Circle)
        refine ⟨Sum.inr w, congrArg Sum.inr (hc.1 ?_), hp.1.1 ?_⟩
        · exact (hc0 w).symm
        · exact hz.symm.trans ((hA₂c _).trans (hpr0 w).symm)
    · rintro ⟨y, rfl, rfl⟩
      rcases y with w | w
      · exact congrArg G ((congrArg A₁ (hd0 w)).trans ((hA₁c _).trans (hpl0 w).symm))
      · exact congrArg G ((congrArg A₂ (hc0 w)).trans ((hA₂c _).trans (hpr0 w).symm))
  have hbi : ∀ y : (circle.sum circle).carrier,
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
        (bicollar (disc.sum (cylinder circle)) pants
          (fun w => G (Sum.elim (A₁ ∘ ιd) (A₂ ∘ ιc) w)) (fun w => G (ιp w))) (0, y) := by
    have hGp : ∀ (a : ℂ) (w : circle.carrier),
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
          (fun q : ℝ × circle.carrier => G (polar a (1 / 12) q)) (0, w) := fun a w =>
      (isLocalDiffeomorph_polar a (by norm_num) (0, w)).comp 𝓘(ℝ, ℂ) ℂ
        (hG.isLocalDiffeomorph _)
    intro y
    rcases y with w | w
    · refine Manifold.isLocalDiffeomorphAt_of_comp_prodMap_id_inl ?_
      have hev : (fun q : ℝ × circle.carrier => G (polar (-1 / 4) (1 / 12) q)) =ᶠ[𝓝 ((0 : ℝ), w)]
          (fun q : ℝ × circle.carrier => bicollar (disc.sum (cylinder circle)) pants
            (fun w => G (Sum.elim (A₁ ∘ ιd) (A₂ ∘ ιc) w)) (fun w => G (ιp w))
            (q.1, Sum.inl q.2)) := by
        refine Eventually.of_forall fun q => ?_
        obtain ⟨t, w'⟩ := q
        change G (polar (-1 / 4) (1 / 12) (t, w')) = bicollar (disc.sum (cylinder circle)) pants
          (fun w => G (Sum.elim (A₁ ∘ ιd) (A₂ ∘ ιc) w)) (fun w => G (ιp w)) (t, Sum.inl w')
        unfold bicollar
        split_ifs with ht
        · change _ = G (A₁ (ιd (disc.outCollar (Manifold.halfLineMk (-t), w'))))
          have ht' : t ≤ 0 := ht
          rw [hdo, Manifold.halfLineCoord_mk_of_nonneg (by linarith), neg_neg,
            hA₁v, add_smul_polar, mul_one]
        · change _ = G (ιp (pants.inCollar (Manifold.halfLineMk t, Sum.inl w')))
          have ht' : ¬ t ≤ 0 := ht
          rw [hpl, Manifold.halfLineCoord_mk_of_nonneg (by linarith [not_le.1 ht'])]
      exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hGp _ w) hev
    · refine Manifold.isLocalDiffeomorphAt_of_comp_prodMap_id_inr ?_
      have hev : (fun q : ℝ × circle.carrier => G (polar (1 / 4) (1 / 12) q)) =ᶠ[𝓝 ((0 : ℝ), w)]
          (fun q : ℝ × circle.carrier => bicollar (disc.sum (cylinder circle)) pants
            (fun w => G (Sum.elim (A₁ ∘ ιd) (A₂ ∘ ιc) w)) (fun w => G (ιp w))
            (q.1, Sum.inr q.2)) := by
        have hU : {q : ℝ × circle.carrier | -(1 / 2) < q.1} ∈ 𝓝 ((0 : ℝ), w) :=
          (isOpen_lt continuous_const continuous_fst).mem_nhds (by norm_num)
        filter_upwards [hU] with q hq
        obtain ⟨t, w'⟩ := q
        have hq' : -(1 / 2) < t := hq
        change G (polar (1 / 4) (1 / 12) (t, w')) = bicollar (disc.sum (cylinder circle)) pants
          (fun w => G (Sum.elim (A₁ ∘ ιd) (A₂ ∘ ιc) w)) (fun w => G (ιp w)) (t, Sum.inr w')
        unfold bicollar
        split_ifs with ht
        · change _ = G (A₂ (ιc ((cylinder circle).outCollar (Manifold.halfLineMk (-t), w'))))
          have ht' : t ≤ 0 := ht
          have hcm : Manifold.halfLineCoord (Manifold.halfLineMk (-t)) = -t :=
            Manifold.halfLineCoord_mk_of_nonneg (by linarith)
          rw [hco _ _ (by rw [hcm]; linarith), hcm, neg_neg, hA₂v, add_smul_polar, mul_one]
        · change _ = G (ιp (pants.inCollar (Manifold.halfLineMk t, Sum.inr w')))
          have ht' : ¬ t ≤ 0 := ht
          rw [hpr2, Manifold.halfLineCoord_mk_of_nonneg (by linarith [not_le.1 ht'])]
      exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hGp _ w) hev
  have hκ : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → 1 ≤ kappa t ∧ kappa t ≤ 3 / 2 := fun t ht _ =>
    ⟨one_le_kappa_iff.2 ht, (kappa_lt t).le⟩
  have hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × ((empty 1).sum circle).carrier,
      p.1.1 0 < ε → G (Sum.elim (A₁ ∘ ιd) (A₂ ∘ ιc) ((disc.sum (cylinder circle)).inCollar p)) =
        ιx (((cylinder circle).relabelIn (emptySum circle) (preserves_emptySum circle)).inCollar
          p) := by
    refine ⟨1 / 2, by norm_num, ?_⟩
    rintro ⟨s, e | w⟩ hs
    · exact isEmptyElim e
    · have hs' : Manifold.halfLineCoord s ≤ 1 / 2 := le_of_lt hs
      change G (A₂ (ιc ((cylinder circle).inCollar (s, w)))) =
        ιx ((cylinder circle).inCollar (s, w))
      rw [hci _ _ hs', hxi _ _ hs', hA₂v, add_smul_polar]
      have hk := hκ _ (Manifold.halfLineCoord_nonneg s) hs'
      have e1 : polar (1 / 4) (1 / 12 * (1 / 8)) (Manifold.halfLineCoord s, w) - 1 / 4 =
          polar 0 (1 / 96) (Manifold.halfLineCoord s, w) := by
        simp only [polar]
        push_cast
        ring
      rw [hGt, e1]
      rw [e1, ← sub_zero (polar 0 (1 / 96) (Manifold.halfLineCoord s, w)),
        norm_polar_sub 0 (by norm_num)]
      nlinarith [hk.1, hk.2]
  have hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × circle.carrier, p.1.1 0 < ε →
      G (ιp (pants.outCollar p)) =
        ιx (((cylinder circle).relabelIn (emptySum circle) (preserves_emptySum circle)).outCollar
          p) := by
    refine ⟨1 / 2, by norm_num, ?_⟩
    rintro ⟨s, w⟩ hs
    have hs' : Manifold.halfLineCoord s ≤ 1 / 2 := le_of_lt hs
    change G (ιp (pants.outCollar (s, w))) = ιx ((cylinder circle).outCollar (s, w))
    rw [hpo, hxo _ _ hs']
    refine hGid _ ?_
    rw [← sub_zero (polar 0 1 (-Manifold.halfLineCoord s, w)), norm_polar_sub 0 one_pos, one_mul,
      kappa_neg]
    have hk : kappa (Manifold.halfLineCoord s) ≤ kappa 1 :=
      kappa_strictMono.monotone (by linarith)
    have hk1 : kappa 1 = 5 / 4 := by
      simp only [kappa, Real.arctan_one]
      field_simp
      ring
    linarith
  obtain ⟨j₁, j₂, h, -, -⟩ := IsGluing.exists_of_isSmoothDomain (m := 1)
    (W₁ := disc.sum (cylinder circle)) (W₂ := pants)
    (X := (cylinder circle).relabelIn (emptySum circle) (preserves_emptySum circle))
    complexOrientation h₁.isSmoothDomain hp.1.isSmoothDomain hx'.isSmoothDomain h₁.preserves
    hp.1.preserves hx'.preserves hG hG hcover hmeet hbi hin hout
  exact ⟨j₁, j₂, h⟩

/-- **The unit law of the pair of pants**, in the bordism category: the disjoint union of the
disc and the cylinder over the circle, followed by the pair of pants, is the class of the
cylinder over the circle, its incoming end read through the identification `∅ ⊔ S¹ ≃ S¹`. -/
theorem mk_disc_sum_cylinder_comp_mk_pants :
    (Hom.mk (disc.sum (cylinder circle)) ≫ Hom.mk pants :
        (ClosedOrientedManifold.empty 1).sum circle ⟶ circle) =
      Hom.mk ((cylinder circle).relabelIn (ClosedOrientedManifold.emptySum circle)
        (ClosedOrientedManifold.preserves_emptySum circle)) := by
  obtain ⟨j₁, j₂, h⟩ := exists_isGluing_disc_cylinder_pants
  exact Hom.mk_comp_mk_eq_of_isGluing h

end UnitLaw

end BordismB
