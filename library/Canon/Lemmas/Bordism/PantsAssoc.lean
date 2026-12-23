/-
Associativity of the pair of pants.
-/
import Canon.Bordism.Glue
import Canon.Bordism.Monoidal
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.PantsGluing
import Canon.Lemmas.PlanarDomain.Diffeo.Shift

/-!
# Associativity of the pair of pants

Gluing a pair of pants into the first leg of the pair of pants gives the same bordism, up to
equivalence, as gluing it into the second leg: both are the closed unit disc with three round
holes, and a diffeomorphism of the plane which shifts the three holes along the real axis carries
one onto the other.  A field theory therefore attaches an associative multiplication to the pair
of pants.

## Main results

* `BordismB.IsGluing.equiv_relabelIn_sumAssoc_of_pants`: associativity as an equivalence between
  gluings.
* `BordismB.mk_pants_whiskerRight_comp_mk_pants`: associativity as an equation between morphisms
  of the monoidal bordism category.
-/

open Set Filter Function CategoryTheory MonoidalCategory
open scoped ContDiff Topology Manifold

noncomputable section

namespace BordismB

section Associativity

open PlanarDomain ClosedOrientedManifold

/-- **Associativity of the pair of pants**, on gluings: a gluing of the pair of pants with a
pair of pants on its first leg and a cylinder on its second leg is equivalent to a gluing of the
pair of pants with a cylinder on its first leg and a pair of pants on its second leg, the
incoming ends being matched by the associativity of the disjoint union. -/
theorem IsGluing.equiv_relabelIn_sumAssoc_of_pants
    {X₁ : BordismB ((circle.sum circle).sum circle) circle}
    {X₂ : BordismB (circle.sum (circle.sum circle)) circle}
    {j₁ : (pants.sum (cylinder circle)).carrier → X₁.carrier} {j₂ : pants.carrier → X₁.carrier}
    {k₁ : ((cylinder circle).sum pants).carrier → X₂.carrier} {k₂ : pants.carrier → X₂.carrier}
    (h₁ : IsGluing (pants.sum (cylinder circle)) pants X₁ j₁ j₂)
    (h₂ : IsGluing ((cylinder circle).sum pants) pants X₂ k₁ k₂) :
    X₁.Equiv (X₂.relabelIn (sumAssoc circle circle circle)
      (preserves_sumAssoc circle circle circle)) := by
  obtain ⟨ιp, hp⟩ := pants_spec
  obtain ⟨ιc, hc, hcr, hcin, hcout⟩ :=
    exists_isPlanarEmbedding_cylinder (ρ₀ := 1 / 12) (by norm_num) (by norm_num)
  -- the images of the pieces, as complements of round holes in the closed unit disc
  have hpU : range ιp = Metric.closedBall 0 1 \
      (Metric.ball (-1 / 4) (1 / 12) ∪ Metric.ball (1 / 4) (1 / 12)) := by
    rw [hp.2.1]
    ext z
    have e : z - -1 / 4 = z + 1 / 4 := by ring
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, mem_closedBall_zero_iff, mem_union,
      Metric.mem_ball, dist_eq_norm, not_or, not_lt, e]
  have hcU : range ιc = Metric.closedBall 0 1 \ Metric.ball 0 (1 / 12) := by
    rw [hcr]
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff,
      not_lt]
    exact and_comm
  have hUp : Metric.ball (-1 / 4 : ℂ) (1 / 12) ∪ Metric.ball (1 / 4) (1 / 12) ⊆
      Metric.ball 0 1 := by
    rintro z (hz | hz)
    · rw [Metric.mem_ball, dist_eq_norm] at hz
      rw [mem_ball_zero_iff]
      have h := norm_add_le (z - -1 / 4) (-1 / 4 : ℂ)
      have h4 : ‖(-1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
      rw [sub_add_cancel, h4] at h
      linarith
    · rw [Metric.mem_ball, dist_eq_norm] at hz
      rw [mem_ball_zero_iff]
      have h := norm_add_le (z - 1 / 4) (1 / 4 : ℂ)
      have h4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
      rw [sub_add_cancel, h4] at h
      linarith
  have hUc : Metric.ball (0 : ℂ) (1 / 12) ⊆ Metric.ball 0 1 :=
    Metric.ball_subset_ball (by norm_num)
  obtain ⟨ι₁, hι₁, hr₁, ⟨ε₁, hε₁, hin₁l⟩, ⟨ε₁', hε₁', hin₁r⟩, ⟨δ₁, hδ₁, hout₁⟩⟩ :=
    h₁.exists_isPlanarEmbedding_pants hp.1 hc hUp hUc hpU hcU
      (fun p _ => hp.outCollar_eq_polar p) hcout
  obtain ⟨ι₂, hι₂, hr₂, ⟨ε₂, hε₂, hin₂l⟩, ⟨ε₂', hε₂', hin₂r⟩, ⟨δ₂, hδ₂, hout₂⟩⟩ :=
    h₂.exists_isPlanarEmbedding_pants hc hp.1 hUc hUp hcU hpU hcout
      (fun p _ => hp.outCollar_eq_polar p)
  obtain ⟨F, hF, hFa, hFb, hFc, hFo⟩ := PlaneDiffeo.exists_isOrientedDiffeo_shift
  have hι₂' : (X₂.relabelIn (sumAssoc circle circle circle)
      (preserves_sumAssoc circle circle circle)).IsPlanarEmbedding ι₂ := hι₂
  -- the collars of the pieces, in polar form
  have hpl : ∀ (s : EuclideanHalfSpace 1) (w : circle.carrier),
      ιp (pants.inCollar (s, Sum.inl w)) = polar (-1 / 4) (1 / 12) (Manifold.halfLineCoord s, w) :=
    fun s w => hp.inCollar_inl_eq_polar (s, w)
  have hpr : ∀ (s : EuclideanHalfSpace 1) (w : circle.carrier),
      ιp (pants.inCollar (s, Sum.inr w)) = polar (1 / 4) (1 / 12) (Manifold.halfLineCoord s, w) :=
    fun s w => hp.inCollar_inr_eq_polar (s, w)
  have hci : ∀ (s : EuclideanHalfSpace 1) (w : circle.carrier), Manifold.halfLineCoord s ≤ 1 / 2 →
      ιc ((cylinder circle).inCollar (s, w)) = polar 0 (1 / 12) (Manifold.halfLineCoord s, w) :=
    fun s w h => hcin (s, w) h
  -- scaled polar collars
  have hsc : ∀ (b a : ℂ) (t : ℝ) (w : circle.carrier),
      b + polar a (1 / 12) (t, w) / 12 = polar (b + a / 12) (1 / 144) (t, w) := fun b a t w => by
    simp only [polar]
    push_cast
    ring
  have hball : ∀ (c : ℂ) (t : ℝ) (w : circle.carrier),
      ‖polar c (1 / 144) (t, w) - c‖ ≤ 1 / 96 := fun c t w => by
    rw [norm_polar_sub c (by norm_num)]
    linarith [kappa_lt t]
  have hball' : ∀ (c c' : ℂ) (t : ℝ) (w : circle.carrier), c = c' →
      ‖polar c (1 / 144) (t, w) - c'‖ ≤ 1 / 96 := fun c c' t w h => h ▸ hball c t w
  have htr : ∀ (c v : ℂ) (t : ℝ) (w : circle.carrier),
      polar c (1 / 144) (t, w) + v = polar (c + v) (1 / 144) (t, w) := fun c v t w => by
    simp only [polar]
    ring
  refine Equiv.of_isSmoothDomain complexOrientation hι₁.isSmoothDomain hι₂'.isSmoothDomain
    hι₁.preserves hι₂'.preserves hF ?_ ?_ ?_
  · refine Eq.trans ?_ hr₂.symm
    have e1 : (-1 / 4 + -1 / 4 / 12 : ℂ) = -13 / 48 := by norm_num
    have e2 : (-1 / 4 + 1 / 4 / 12 : ℂ) = -11 / 48 := by norm_num
    have e3 : (1 / 4 + 0 / 12 : ℂ) = 1 / 4 := by norm_num
    have e4 : (-1 / 4 + 0 / 12 : ℂ) = -13 / 48 + 1 / 48 := by norm_num
    have e5 : (1 / 4 + -1 / 4 / 12 : ℂ) = -11 / 48 + 11 / 24 := by norm_num
    have e6 : (1 / 4 + 1 / 4 / 12 : ℂ) = 1 / 4 + 1 / 48 := by norm_num
    have e7 : (1 / 12 / 12 : ℝ) = 1 / 144 := by norm_num
    rw [hr₁, image_union, image_union, image_add_div_twelve_ball, image_add_div_twelve_ball,
      image_add_div_twelve_ball, image_add_div_twelve_ball, image_add_div_twelve_ball,
      image_add_div_twelve_ball, Set.image_sdiff F.injective,
      PlaneDiffeo.image_closedBall_of_fix (R := 1 / 2) (by norm_num) hFo, image_union,
      image_union, e1, e2, e3, e4, e5, e6, e7,
      PlaneDiffeo.image_ball_of_translate hFa (by norm_num),
      PlaneDiffeo.image_ball_of_translate hFb (by norm_num),
      PlaneDiffeo.image_ball_of_translate hFc (by norm_num), union_assoc]
  · refine ⟨min (min ε₁ ε₁') (min (min ε₂ ε₂') (1 / 2)), by positivity, ?_⟩
    rintro ⟨s, (w | w) | w⟩ hs
    · have hs1 : s.1 0 < ε₁ := lt_of_lt_of_le hs ((min_le_left _ _).trans (min_le_left _ _))
      have hs2 : s.1 0 < ε₂ := lt_of_lt_of_le hs
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
      have hs3 : Manifold.halfLineCoord s ≤ 1 / 2 := le_of_lt (lt_of_lt_of_le hs
        ((min_le_right _ _).trans (min_le_right _ _)))
      have e : ι₁ (X₁.inCollar (s, Sum.inl (Sum.inl w))) =
          polar (-13 / 48) (1 / 144) (Manifold.halfLineCoord s, w) := by
        rw [hin₁l s (Sum.inl w) hs1, hpl, hsc]
        congr 1
        norm_num
      have e' : ι₂ (X₂.inCollar (s, Sum.inl w)) =
          polar (-1 / 4) (1 / 144) (Manifold.halfLineCoord s, w) := by
        rw [hin₂l s w hs2, hci s w hs3, hsc]
        congr 1
        norm_num
      change F (ι₁ (X₁.inCollar (s, Sum.inl (Sum.inl w)))) = ι₂ (X₂.inCollar (s, Sum.inl w))
      rw [e, e', hFa _ (hball _ _ _), htr]
      congr 1
      norm_num
    · have hs1 : s.1 0 < ε₁ := lt_of_lt_of_le hs ((min_le_left _ _).trans (min_le_left _ _))
      have hs2 : s.1 0 < ε₂' := lt_of_lt_of_le hs
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
      have e : ι₁ (X₁.inCollar (s, Sum.inl (Sum.inr w))) =
          polar (-11 / 48) (1 / 144) (Manifold.halfLineCoord s, w) := by
        rw [hin₁l s (Sum.inr w) hs1, hpr, hsc]
        congr 1
        norm_num
      have e' : ι₂ (X₂.inCollar (s, Sum.inr (Sum.inl w))) =
          polar (11 / 48) (1 / 144) (Manifold.halfLineCoord s, w) := by
        rw [hin₂r s (Sum.inl w) hs2, hpl, hsc]
        congr 1
        norm_num
      change F (ι₁ (X₁.inCollar (s, Sum.inl (Sum.inr w)))) =
        ι₂ (X₂.inCollar (s, Sum.inr (Sum.inl w)))
      rw [e, e', hFb _ (hball _ _ _), htr]
      congr 1
      norm_num
    · have hs1 : s.1 0 < ε₁' := lt_of_lt_of_le hs ((min_le_left _ _).trans (min_le_right _ _))
      have hs2 : s.1 0 < ε₂' := lt_of_lt_of_le hs
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
      have hs3 : Manifold.halfLineCoord s ≤ 1 / 2 := le_of_lt (lt_of_lt_of_le hs
        ((min_le_right _ _).trans (min_le_right _ _)))
      have e : ι₁ (X₁.inCollar (s, Sum.inr w)) =
          polar (1 / 4) (1 / 144) (Manifold.halfLineCoord s, w) := by
        rw [hin₁r s w hs1, hci s w hs3, hsc]
        congr 1
        norm_num
      have e' : ι₂ (X₂.inCollar (s, Sum.inr (Sum.inr w))) =
          polar (13 / 48) (1 / 144) (Manifold.halfLineCoord s, w) := by
        rw [hin₂r s (Sum.inr w) hs2, hpr, hsc]
        congr 1
        norm_num
      change F (ι₁ (X₁.inCollar (s, Sum.inr w))) = ι₂ (X₂.inCollar (s, Sum.inr (Sum.inr w)))
      rw [e, e', hFc _ (hball _ _ _), htr]
      congr 1
      norm_num
  · refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
    rintro ⟨s, w⟩ hs
    change F (ι₁ (X₁.outCollar (s, w))) = ι₂ (X₂.outCollar (s, w))
    have e₁ : ι₁ (X₁.outCollar (s, w)) = polar 0 1 (-Manifold.halfLineCoord s, w) :=
      hout₁ (s, w) (lt_of_lt_of_le hs (min_le_left _ _))
    have e₂ : ι₂ (X₂.outCollar (s, w)) = polar 0 1 (-Manifold.halfLineCoord s, w) :=
      hout₂ (s, w) (lt_of_lt_of_le hs (min_le_right _ _))
    rw [e₁, e₂]
    refine hFo _ ?_
    rw [← sub_zero (polar 0 1 (-Manifold.halfLineCoord s, w)), norm_polar_sub 0 one_pos, one_mul]
    exact (half_lt_kappa _).le

/-- **Associativity of the pair of pants** in the monoidal bordism category: multiplying the
first two of three circles and then the result with the third is, up to the associativity
isomorphism, multiplying the last two and then the first with the result. -/
theorem mk_pants_whiskerRight_comp_mk_pants :
    ((Hom.mk pants : circle ⊗ circle ⟶ circle) ▷ circle) ≫
        (Hom.mk pants : circle ⊗ circle ⟶ circle) =
      (α_ circle circle circle).hom ≫ (circle ◁ (Hom.mk pants : circle ⊗ circle ⟶ circle)) ≫
        (Hom.mk pants : circle ⊗ circle ⟶ circle) := by
  obtain ⟨X₁, j₁, j₂, h₁⟩ := exists_isGluing (pants.sum (cylinder circle)) pants
  obtain ⟨X₂, k₁, k₂, h₂⟩ := exists_isGluing ((cylinder circle).sum pants) pants
  have e₁ : ((Hom.mk pants : circle ⊗ circle ⟶ circle) ▷ circle) ≫
      (Hom.mk pants : circle ⊗ circle ⟶ circle) = Hom.mk X₁ :=
    Hom.mk_comp_mk_eq_of_isGluing h₁
  have e₂ : (circle ◁ (Hom.mk pants : circle ⊗ circle ⟶ circle)) ≫
      (Hom.mk pants : circle ⊗ circle ⟶ circle) = Hom.mk X₂ :=
    Hom.mk_comp_mk_eq_of_isGluing h₂
  rw [e₁, e₂]
  exact (Hom.mk_eq_mk (h₁.equiv_relabelIn_sumAssoc_of_pants h₂)).trans
    (Hom.ofDiffeo_comp_mk X₂ (sumAssoc circle circle circle)
      (preserves_sumAssoc circle circle circle)).symm

end Associativity

end BordismB
