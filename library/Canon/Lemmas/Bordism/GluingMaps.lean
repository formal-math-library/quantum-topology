/-
The inclusions of the two pieces of a gluing of bordisms as smooth maps.
-/
import Canon.Lemmas.Bordism.GluingFields
import Canon.Lemmas.Bordism.GluingPlanar
import Canon.Lemmas.Bordism.GluingUnique

/-!
# The two inclusions into a gluing

The inclusions of the two pieces of a gluing of bordisms are smooth and immersed, also at the
points of the seam, where they are the bicollar read in the collars.  A point of a piece goes to
a boundary point of the gluing exactly when it is a boundary point off the seam.

## Main results

* `BordismB.IsGluing.contMDiff_bicollar`: the bicollar is smooth.
* `BordismB.IsGluing.contMDiff_left`, `BordismB.IsGluing.contMDiff_right`: the inclusions are
  smooth.
* `BordismB.IsGluing.injective_mfderiv_left`, `BordismB.IsGluing.injective_mfderiv_right`: the
  inclusions are immersions.
* `BordismB.IsGluing.left_mem_boundary_iff`, `BordismB.IsGluing.right_mem_boundary_iff`: the
  boundary points.
-/

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- The coordinate of the half line is an immersion. -/
theorem injective_mfderiv_halfLineCoord (p : EuclideanHalfSpace 1) :
    Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) halfLineCoord p) := by
  have hh : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ halfLineMk (Ici 0) := by
    rw [contMDiffOn_iff_halfLineCoord_comp]
    exact contMDiffOn_id.congr fun t ht => halfLineCoord_mk_of_nonneg ht
  have hcomp : (mfderivWithin (𝓡∂ 1) (𝓡∂ 1) (halfLineMk ∘ halfLineCoord) univ p) =
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 1) halfLineMk (Ici 0) (halfLineCoord p)).comp
        (mfderivWithin (𝓡∂ 1) 𝓘(ℝ, ℝ) halfLineCoord univ p) :=
    mfderivWithin_comp p ((hh _ (halfLineCoord_nonneg p)).mdifferentiableWithinAt (by simp))
      ((contMDiff_halfLineCoord (n := ∞)).mdifferentiableAt (by simp)).mdifferentiableWithinAt
      (fun q _ => halfLineCoord_nonneg q) (uniqueMDiffWithinAt_univ _)
  rw [mfderivWithin_univ, mfderivWithin_univ] at hcomp
  have hid : halfLineMk ∘ halfLineCoord = id := funext fun q => halfLineMk_coord q
  rw [hid, mfderiv_id] at hcomp
  intro v w hvw
  have h := congrArg (fun L => L v) hcomp
  have h' := congrArg (fun L => L w) hcomp
  exact h.trans ((congrArg (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 1) halfLineMk (Ici 0) (halfLineCoord p))
    hvw).trans h'.symm)

end Manifold

namespace BordismB

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

namespace IsGluing

/-- The bicollar at a height `x ≤ 0` lies in the first piece. -/
theorem bicollar_of_nonpos {x : ℝ} (hx : x ≤ 0) (y : N.carrier) :
    bicollar W₁ W₂ j₁ j₂ (x, y) = j₁ (W₁.outCollar (halfLineMk (-x), y)) :=
  if_pos hx

variable (h : IsGluing W₁ W₂ X j₁ j₂)
include h

/-- The bicollar at a height `x ≥ 0` lies in the second piece. -/
theorem bicollar_of_nonneg {x : ℝ} (hx : 0 ≤ x) (y : N.carrier) :
    bicollar W₁ W₂ j₁ j₂ (x, y) = j₂ (W₂.inCollar (halfLineMk x, y)) := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [bicollar_of_nonpos le_rfl, neg_zero]
    exact (h.eq_iff _ _).2 ⟨y, rfl, rfl⟩
  · exact if_neg (not_le.2 hx)

omit h in
/-- The first inclusion in the out-collar is the bicollar. -/
theorem comp_outCollar_eq : j₁ ∘ W₁.outCollar = bicollar W₁ W₂ j₁ j₂ ∘
    fun p : EuclideanHalfSpace 1 × N.carrier => (-halfLineCoord p.1, p.2) := by
  funext p
  rw [comp_apply, comp_apply, bicollar_of_nonpos (neg_nonpos.2 (halfLineCoord_nonneg p.1)),
    neg_neg, halfLineMk_coord]

/-- The second inclusion in the in-collar is the bicollar. -/
theorem comp_inCollar_eq : j₂ ∘ W₂.inCollar = bicollar W₁ W₂ j₁ j₂ ∘
    fun p : EuclideanHalfSpace 1 × N.carrier => (halfLineCoord p.1, p.2) := by
  funext p
  rw [comp_apply, comp_apply, h.bicollar_of_nonneg (halfLineCoord_nonneg p.1), halfLineMk_coord]

/-- **The inclusion of the first piece of a gluing is smooth**, also at the points of the seam:
there it is the bicollar of the seam, read in the out-collar of the first piece. -/
theorem contMDiff_left : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₁ := by
  intro w
  by_cases hw : w ∈ W₁.outCollar '' {p | p.1.1 0 = 0}
  · obtain ⟨y, rfl⟩ := (mem_outSeam_iff W₁ w).1 hw
    refine contMDiffAt_of_comp_isLocalDiffeomorphAt
      (W₁.isLocalDiffeomorph_outCollar (halfLineMk 0, y)) ?_
    rw [comp_outCollar_eq]
    have hρ : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
        (fun p : EuclideanHalfSpace 1 × N.carrier => (-halfLineCoord p.1, p.2)) :=
      (contMDiff_halfLineCoord.comp contMDiff_fst).neg.prodMk contMDiff_snd
    refine ContMDiffAt.comp (halfLineMk 0, y) ?_ (hρ _)
    have h1 : ((-halfLineCoord (halfLineMk 0), y) : ℝ × N.carrier) = (0, y) := by simp
    rw [h1]
    exact (h.isLocalDiffeomorphAt_bicollar y).contMDiffAt
  · exact (h.isLocalDiffeomorphAt_left w hw).contMDiffAt

/-- **The inclusion of the second piece of a gluing is smooth**, also at the points of the
seam. -/
theorem contMDiff_right : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₂ := by
  intro w
  by_cases hw : w ∈ W₂.inCollar '' {p | p.1.1 0 = 0}
  · obtain ⟨y, rfl⟩ := (mem_inSeam_iff W₂ w).1 hw
    refine contMDiffAt_of_comp_isLocalDiffeomorphAt
      (W₂.isLocalDiffeomorph_inCollar (halfLineMk 0, y)) ?_
    rw [h.comp_inCollar_eq]
    have hρ : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
        (fun p : EuclideanHalfSpace 1 × N.carrier => (halfLineCoord p.1, p.2)) :=
      (contMDiff_halfLineCoord.comp contMDiff_fst).prodMk contMDiff_snd
    refine ContMDiffAt.comp (halfLineMk 0, y) ?_ (hρ _)
    have h1 : ((halfLineCoord (halfLineMk 0), y) : ℝ × N.carrier) = (0, y) := by simp
    rw [h1]
    exact (h.isLocalDiffeomorphAt_bicollar y).contMDiffAt
  · exact (h.isLocalDiffeomorphAt_right w hw).contMDiffAt

/-- **The bicollar is smooth.** -/
theorem contMDiff_bicollar :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ (bicollar W₁ W₂ j₁ j₂) := by
  rintro ⟨x, y⟩
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hs : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
        (fun q : ℝ × N.carrier => j₁ (W₁.outCollar (halfLineMk (-q.1), q.2))) (Iio 0 ×ˢ univ) := by
      refine (h.contMDiff_left.comp W₁.isLocalDiffeomorph_outCollar.contMDiff).comp_contMDiffOn
        (ContMDiffOn.prodMk ?_ contMDiff_snd.contMDiffOn)
      rw [contMDiffOn_iff_halfLineCoord_comp]
      exact (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓡 m)).neg.contMDiffOn.congr fun q hq =>
        halfLineCoord_mk_of_nonneg (neg_nonneg.2 (le_of_lt hq.1))
    refine (hs.contMDiffAt ((isOpen_Iio.prod isOpen_univ).mem_nhds
      (show ((x, y) : ℝ × N.carrier) ∈ Iio 0 ×ˢ univ from ⟨hx, mem_univ y⟩)))
      |>.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Iio.prod isOpen_univ).mem_nhds
      (show ((x, y) : ℝ × N.carrier) ∈ Iio 0 ×ˢ univ from ⟨hx, mem_univ y⟩)] with q hq
    exact bicollar_of_nonpos (le_of_lt hq.1) q.2
  · exact (h.isLocalDiffeomorphAt_bicollar y).contMDiffAt
  · have hs : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
        (fun q : ℝ × N.carrier => j₂ (W₂.inCollar (halfLineMk q.1, q.2))) (Ioi 0 ×ˢ univ) := by
      refine (h.contMDiff_right.comp W₂.isLocalDiffeomorph_inCollar.contMDiff).comp_contMDiffOn
        (ContMDiffOn.prodMk ?_ contMDiff_snd.contMDiffOn)
      rw [contMDiffOn_iff_halfLineCoord_comp]
      exact (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓡 m)).contMDiffOn.congr fun q hq =>
        halfLineCoord_mk_of_nonneg (le_of_lt hq.1)
    refine (hs.contMDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      (show ((x, y) : ℝ × N.carrier) ∈ Ioi 0 ×ˢ univ from ⟨hx, mem_univ y⟩)))
      |>.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Ioi.prod isOpen_univ).mem_nhds
      (show ((x, y) : ℝ × N.carrier) ∈ Ioi 0 ×ˢ univ from ⟨hx, mem_univ y⟩)] with q hq
    exact h.bicollar_of_nonneg (le_of_lt hq.1) q.2

/-- The bicollar read in a half-line coordinate, scaled by a nonzero factor, is an immersion at
the points of the seam. -/
theorem injective_mfderiv_bicollar_comp {σ : ℝ} (hσ : σ ≠ 0) (y : N.carrier) :
    Injective (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) (bicollar W₁ W₂ j₁ j₂ ∘
      fun p : EuclideanHalfSpace 1 × N.carrier => (σ * halfLineCoord p.1, p.2))
        (halfLineMk 0, y)) := by
  have hp : ((σ * halfLineCoord (halfLineMk 0), y) : ℝ × N.carrier) = (0, y) := by simp
  have hB : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ (bicollar W₁ W₂ j₁ j₂)
      (σ * halfLineCoord (halfLineMk 0), y) := hp ▸ h.isLocalDiffeomorphAt_bicollar y
  have h1 : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, ℝ)
      (fun p : EuclideanHalfSpace 1 × N.carrier => σ * halfLineCoord p.1) (halfLineMk 0, y) :=
    ((contDiff_const.mul contDiff_id).contMDiff.comp
      ((contMDiff_halfLineCoord (n := ∞)).comp contMDiff_fst)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡 m)
      (Prod.snd : EuclideanHalfSpace 1 × N.carrier → N.carrier) (halfLineMk 0, y) :=
    mdifferentiableAt_snd
  rw [mfderiv_comp (halfLineMk 0, y)
    (f := fun p : EuclideanHalfSpace 1 × N.carrier => (σ * halfLineCoord p.1, p.2))
    (hB.mdifferentiableAt (by simp)) (h1.prodMk h2)]
  refine (hB.mfderivToContinuousLinearEquiv (by simp)).injective.comp ?_
  have hscal : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, ℝ)
      (fun p : EuclideanHalfSpace 1 × N.carrier => σ * halfLineCoord p.1) (halfLineMk 0, y)
      ((σ • ContinuousLinearMap.id ℝ ℝ).comp
        ((mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) halfLineCoord (halfLineMk 0)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin m))))) :=
    (hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id _).const_mul σ)).comp _
      ((((contMDiff_halfLineCoord (n := ∞)).mdifferentiableAt (by simp)).hasMFDerivAt).comp _
        (hasMFDerivAt_fst _))
  rw [(hscal.prodMk (hasMFDerivAt_snd _)).mfderiv]
  obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ,
      L = mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) halfLineCoord (halfLineMk 0) := ⟨_, rfl⟩
  have hLi : Injective L := hL ▸ injective_mfderiv_halfLineCoord (halfLineMk 0)
  intro v w hvw
  have e : ((σ * L (v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m)).1,
      (v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m)).2) : ℝ × EuclideanSpace ℝ (Fin m)) =
      (σ * L (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m)).1,
      (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m)).2) := by
    subst hL
    exact hvw
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  exact Prod.ext (α := EuclideanSpace ℝ (Fin 1)) (β := EuclideanSpace ℝ (Fin m))
    (hLi (mul_left_cancel₀ hσ e1)) e2

/-- **The inclusion of the first piece is an immersion.** -/
theorem injective_mfderiv_left (w : W₁.carrier) :
    Injective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j₁ w) := by
  by_cases hw : w ∈ W₁.outCollar '' {p | p.1.1 0 = 0}
  · obtain ⟨y, rfl⟩ := (mem_outSeam_iff W₁ w).1 hw
    have hc := W₁.isLocalDiffeomorph_outCollar (halfLineMk 0, y)
    intro v v' hvv'
    obtain ⟨v₀, rfl⟩ := (hc.mfderivToContinuousLinearEquiv (by simp)).surjective v
    obtain ⟨v₁, rfl⟩ := (hc.mfderivToContinuousLinearEquiv (by simp)).surjective v'
    refine congrArg _ (h.injective_mfderiv_bicollar_comp (neg_ne_zero.2 one_ne_zero) y ?_)
    have he : j₁ ∘ W₁.outCollar = bicollar W₁ W₂ j₁ j₂ ∘
        fun p : EuclideanHalfSpace 1 × N.carrier => (-1 * halfLineCoord p.1, p.2) := by
      simp only [neg_one_mul]
      exact comp_outCollar_eq
    rw [← he, mfderiv_comp _ (h.contMDiff_left.mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp))]
    exact hvv'
  · exact ((h.isLocalDiffeomorphAt_left w hw).mfderivToContinuousLinearEquiv (by simp)).injective

/-- **The inclusion of the second piece is an immersion.** -/
theorem injective_mfderiv_right (w : W₂.carrier) :
    Injective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j₂ w) := by
  by_cases hw : w ∈ W₂.inCollar '' {p | p.1.1 0 = 0}
  · obtain ⟨y, rfl⟩ := (mem_inSeam_iff W₂ w).1 hw
    have hc := W₂.isLocalDiffeomorph_inCollar (halfLineMk 0, y)
    intro v v' hvv'
    obtain ⟨v₀, rfl⟩ := (hc.mfderivToContinuousLinearEquiv (by simp)).surjective v
    obtain ⟨v₁, rfl⟩ := (hc.mfderivToContinuousLinearEquiv (by simp)).surjective v'
    refine congrArg _ (h.injective_mfderiv_bicollar_comp one_ne_zero y ?_)
    have he : j₂ ∘ W₂.inCollar = bicollar W₁ W₂ j₁ j₂ ∘
        fun p : EuclideanHalfSpace 1 × N.carrier => (1 * halfLineCoord p.1, p.2) := by
      simp only [h.comp_inCollar_eq, one_mul]
    rw [← he, mfderiv_comp _ (h.contMDiff_right.mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp))]
    exact hvv'
  · exact ((h.isLocalDiffeomorphAt_right w hw).mfderivToContinuousLinearEquiv (by simp)).injective

/-- A point of the seam is an interior point of the gluing. -/
theorem isInteriorPoint_seam (y : N.carrier) :
    (𝓡∂ (m + 1)).IsInteriorPoint (j₁ (W₁.outCollar (halfLineMk 0, y))) :=
  isInteriorPoint_seam_of_bicollar (h.isLocalDiffeomorphAt_bicollar y)

/-- **Boundary points of the first piece**: the boundary points off the seam. -/
theorem left_mem_boundary_iff (w : W₁.carrier) :
    j₁ w ∈ (𝓡∂ (m + 1)).boundary X.carrier ↔
      w ∈ (𝓡∂ (m + 1)).boundary W₁.carrier ∧ w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} := by
  by_cases hw : w ∈ W₁.outCollar '' {p | p.1.1 0 = 0}
  · obtain ⟨y, rfl⟩ := (mem_outSeam_iff W₁ w).1 hw
    refine iff_of_false (fun hb => ?_) fun hb => hb.2 hw
    exact ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 (h.isInteriorPoint_seam y) hb
  · have hiff := (h.isLocalDiffeomorphAt_left w hw).isInteriorPoint_iff (by simp)
    rw [and_iff_left hw]
    change (𝓡∂ (m + 1)).IsBoundaryPoint (j₁ w) ↔ (𝓡∂ (m + 1)).IsBoundaryPoint w
    rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
      ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint, hiff]

/-- **Boundary points of the second piece**: the boundary points off the seam. -/
theorem right_mem_boundary_iff (w : W₂.carrier) :
    j₂ w ∈ (𝓡∂ (m + 1)).boundary X.carrier ↔
      w ∈ (𝓡∂ (m + 1)).boundary W₂.carrier ∧ w ∉ W₂.inCollar '' {p | p.1.1 0 = 0} := by
  by_cases hw : w ∈ W₂.inCollar '' {p | p.1.1 0 = 0}
  · obtain ⟨y, rfl⟩ := (mem_inSeam_iff W₂ w).1 hw
    refine iff_of_false (fun hb => ?_) fun hb => hb.2 hw
    rw [← (h.eq_iff _ _).2 ⟨y, rfl, rfl⟩] at hb
    exact ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 (h.isInteriorPoint_seam y) hb
  · have hiff := (h.isLocalDiffeomorphAt_right w hw).isInteriorPoint_iff (by simp)
    rw [and_iff_left hw]
    change (𝓡∂ (m + 1)).IsBoundaryPoint (j₂ w) ↔ (𝓡∂ (m + 1)).IsBoundaryPoint w
    rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
      ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint, hiff]

end IsGluing

end BordismB
