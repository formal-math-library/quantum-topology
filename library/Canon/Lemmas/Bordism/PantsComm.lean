/-
Commutativity of the pair of pants.
-/
import Canon.Bordism.Monoidal
import Canon.Lemmas.Bordism.PantsUnit
import Canon.Lemmas.PlanarDomain.Diffeo.Swap

/-!
# Commutativity of the pair of pants

Exchanging the two legs of the pair of pants gives an equivalent bordism: in the bordism
category, the braiding of two circles followed by the pair of pants is the pair of pants.  A
field theory therefore attaches a commutative multiplication to the pair of pants.

The pair of pants is the unit disc of the plane with two round holes, and a diffeomorphism of
the plane exchanges the two holes by translations and fixes a neighbourhood of the outer circle
(`PlaneDiffeo.exists_isOrientedDiffeo_swap`).

Together with the unit law of `Canon.Lemmas.Bordism.PantsUnit`, commutativity gives the unit law
on the other side.

## Main results

* `BordismB.relabelIn_sumComm_pants_equiv`: commutativity as an equivalence of bordisms.
* `BordismB.braiding_hom_comp_mk_pants`: commutativity as an equation between morphisms.
* `BordismB.mk_disc_whiskerRight_comp_mk_pants`, `BordismB.whiskerLeft_mk_disc_comp_mk_pants`:
  the two unit laws as equations between morphisms of the monoidal bordism category.
-/

open Set Filter Function CategoryTheory MonoidalCategory
open scoped ContDiff Topology Manifold

noncomputable section

namespace PlanarDomain

/-- The reflected radial profile `t ↦ κ(-t)` is close to `1` near `0`. -/
theorem exists_forall_lt_kappa_neg {c : ℝ} (hc : c < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 ≤ t → t < ε → c < kappa (-t) := by
  have hcont : ContinuousAt (fun t : ℝ => kappa (-t)) 0 :=
    ((contDiff_kappa (n := 0)).continuous.comp continuous_neg).continuousAt
  obtain ⟨ε, hε, h⟩ := Metric.continuousAt_iff.1 hcont (1 - c) (by linarith)
  refine ⟨ε, hε, fun t ht htε => ?_⟩
  have h1 := h (x := t) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht]; exact htε)
  rw [Real.dist_eq, neg_zero, kappa_zero] at h1
  have h2 := (abs_lt.1 h1).1
  linarith

end PlanarDomain

namespace BordismB

section Commutativity

open PlanarDomain ClosedOrientedManifold

/-- **The pair of pants is commutative.**  Exchanging the two legs of the pair of pants gives an
equivalent bordism. -/
theorem relabelIn_sumComm_pants_equiv :
    (pants.relabelIn (sumComm circle circle) (preserves_sumComm circle circle)).Equiv pants := by
  obtain ⟨ιp, hp⟩ := pants_spec
  obtain ⟨F, hF, hFl, hFr, hFid⟩ := PlaneDiffeo.exists_isOrientedDiffeo_swap
  have hp' : (pants.relabelIn (sumComm circle circle)
      (preserves_sumComm circle circle)).IsPlanarEmbedding ιp := hp.1
  have hpl : ∀ (s : EuclideanHalfSpace 1) (w : circle.carrier),
      ιp (pants.inCollar (s, Sum.inl w)) = polar (-1 / 4) (1 / 12) (Manifold.halfLineCoord s, w) :=
    fun s w => hp.inCollar_inl_eq_polar (s, w)
  have hpr : ∀ (s : EuclideanHalfSpace 1) (w : circle.carrier),
      ιp (pants.inCollar (s, Sum.inr w)) = polar (1 / 4) (1 / 12) (Manifold.halfLineCoord s, w) :=
    fun s w => hp.inCollar_inr_eq_polar (s, w)
  have hpo : ∀ (s : EuclideanHalfSpace 1) (w : circle.carrier),
      ιp (pants.outCollar (s, w)) = polar 0 1 (-Manifold.halfLineCoord s, w) :=
    fun s w => hp.outCollar_eq_polar (s, w)
  -- the diffeomorphism preserves the three conditions defining the region
  have hK1 : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖F z‖ ≤ 1 := fun z hz => by
    by_contra hcon
    have h1 : F (F z) = F z := hFid _ (by linarith [not_le.1 hcon])
    rw [F.injective h1] at hcon
    exact hcon hz
  have hK2 : ∀ z : ℂ, 1 / 12 ≤ ‖z - 1 / 4‖ → 1 / 12 ≤ ‖F z + 1 / 4‖ := fun z hz => by
    by_contra hcon
    have hlt := not_le.1 hcon
    have e : F z + 1 / 2 - 1 / 4 = F z + 1 / 4 := by ring
    have h1 : F (F z + 1 / 2) = F z := by
      rw [hFr _ (by rw [e]; linarith)]
      ring
    have h2 : F z + 1 / 2 = z := F.injective h1
    rw [← h2, e] at hz
    linarith
  have hK3 : ∀ z : ℂ, 1 / 12 ≤ ‖z + 1 / 4‖ → 1 / 12 ≤ ‖F z - 1 / 4‖ := fun z hz => by
    by_contra hcon
    have hlt := not_le.1 hcon
    have e : F z - 1 / 2 + 1 / 4 = F z - 1 / 4 := by ring
    have h1 : F (F z - 1 / 2) = F z := by
      rw [hFl _ (by rw [e]; linarith)]
      ring
    have h2 : F z - 1 / 2 = z := F.injective h1
    rw [← h2, e] at hz
    linarith
  have hrange : F '' range ιp = range ιp := by
    rw [hp.2.1]
    apply Subset.antisymm
    · rintro _ ⟨z, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨hK1 z h1, hK2 z h3, hK3 z h2⟩
    · rintro z ⟨h1, h2, h3⟩
      refine ⟨F.symm z, ⟨?_, ?_, ?_⟩, F.apply_symm_apply z⟩
      · by_cases h : 13 / 16 ≤ ‖F.symm z‖
        · have h4 := hFid _ h
          rw [F.apply_symm_apply] at h4
          rw [← h4]
          exact h1
        · linarith [not_le.1 h]
      · by_contra hcon
        have h4 := hFl (F.symm z) (by linarith [not_le.1 hcon])
        rw [F.apply_symm_apply] at h4
        have e : z - 1 / 4 = F.symm z + 1 / 4 := by linear_combination h4
        rw [e] at h3
        exact hcon h3
      · by_contra hcon
        have h4 := hFr (F.symm z) (by linarith [not_le.1 hcon])
        rw [F.apply_symm_apply] at h4
        have e : z + 1 / 4 = F.symm z - 1 / 4 := by linear_combination h4
        rw [e] at h2
        exact hcon h2
  refine Equiv.of_isSmoothDomain complexOrientation hp'.isSmoothDomain hp.1.isSmoothDomain
    hp'.preserves hp.1.preserves hF hrange ?_ ?_
  · refine ⟨1, one_pos, ?_⟩
    rintro ⟨s, w | w⟩ -
    · change F (ιp (pants.inCollar (s, Sum.inr w))) = ιp (pants.inCollar (s, Sum.inl w))
      rw [hpr, hpl, hFr]
      · simp only [polar]
        ring
      · rw [norm_polar_sub (1 / 4) (by norm_num)]
        linarith [kappa_lt (Manifold.halfLineCoord s)]
    · change F (ιp (pants.inCollar (s, Sum.inl w))) = ιp (pants.inCollar (s, Sum.inr w))
      rw [hpr, hpl, hFl]
      · simp only [polar]
        ring
      · have e : polar (-1 / 4) (1 / 12) (Manifold.halfLineCoord s, w) + 1 / 4 =
            polar (-1 / 4) (1 / 12) (Manifold.halfLineCoord s, w) - (-1 / 4) := by ring
        rw [e, norm_polar_sub (-1 / 4) (by norm_num)]
        linarith [kappa_lt (Manifold.halfLineCoord s)]
  · obtain ⟨ε, hε, h⟩ := exists_forall_lt_kappa_neg (c := 13 / 16) (by norm_num)
    refine ⟨ε, hε, ?_⟩
    rintro ⟨s, w⟩ hs
    change F (ιp (pants.outCollar (s, w))) = ιp (pants.outCollar (s, w))
    rw [hpo]
    refine hFid _ ?_
    rw [← sub_zero (polar 0 1 (-Manifold.halfLineCoord s, w)), norm_polar_sub 0 one_pos, one_mul]
    exact (h _ (Manifold.halfLineCoord_nonneg s) hs).le

/-- **Commutativity of the pair of pants** in the bordism category: the braiding of two circles
followed by the pair of pants is the pair of pants. -/
theorem braiding_hom_comp_mk_pants :
    (β_ circle circle).hom ≫ (Hom.mk pants : circle ⊗ circle ⟶ circle) = Hom.mk pants :=
  (Hom.ofDiffeo_comp_mk pants (sumComm circle circle) (preserves_sumComm circle circle)).trans
    (Hom.mk_eq_mk relabelIn_sumComm_pants_equiv)

/-- **The left unit law of the pair of pants** in the monoidal bordism category: the disc on the
first leg, followed by the pair of pants, is the left unit isomorphism of the circle. -/
theorem mk_disc_whiskerRight_comp_mk_pants :
    ((Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ▷ circle) ≫
      (Hom.mk pants : circle ⊗ circle ⟶ circle) = (λ_ circle).hom :=
  mk_disc_sum_cylinder_comp_mk_pants.trans (Hom.mk_eq_mk
    (ofDiffeo_equiv_relabelIn_cylinder (emptySum circle) (preserves_emptySum circle)).symm)

/-- **The right unit law of the pair of pants** in the monoidal bordism category: the disc on
the second leg, followed by the pair of pants, is the right unit isomorphism of the circle. -/
theorem whiskerLeft_mk_disc_comp_mk_pants :
    (circle ◁ (Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle)) ≫
      (Hom.mk pants : circle ⊗ circle ⟶ circle) = (ρ_ circle).hom := by
  rw [← braiding_hom_comp_mk_pants, ← Category.assoc, BraidedCategory.braiding_naturality_right,
    Category.assoc, mk_disc_whiskerRight_comp_mk_pants, braiding_leftUnitor]

end Commutativity

end BordismB
