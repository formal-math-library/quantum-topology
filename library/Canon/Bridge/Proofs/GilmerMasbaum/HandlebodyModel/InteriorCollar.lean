/-
The collar of a bordism seen in a model of its interior.
-/
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.StandardPair

/-!
# The collar of a filling in a model of its interior

Where the standard handlebodies are mapped onto the interior of a bordism from the empty surface,
preserving orientation, the collar of the boundary of the bordism gives a collar of the boundary
of the handlebodies.

## Main definitions

* `Canon.InteriorModel.IsModel`: such a map;
* `Canon.InteriorModel.collar`: the collar.

## Main results

* `Canon.InteriorModel.IsModel.isBoundaryCollar`.
-/

noncomputable section

open Set Function Topology
open Canon.Manifold
open scoped Manifold ContDiff

namespace Canon.InteriorModel

variable {genera : List ℕ} {S : ClosedOrientedManifold 2}
  {X : Bordism (ClosedOrientedManifold.empty 2) S}

/-- A map of the standard handlebodies onto the interior of a bordism that is a diffeomorphism
there and preserves orientation. -/
structure IsModel (X : Bordism (ClosedOrientedManifold.empty 2) S)
    (j : standardHandlebodyUnion genera → X.carrier) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ j
  injective : Injective j
  range_eq : range j = (collarModel 2).interior X.carrier
  isOrientationPreserving :
    IsOrientationPreserving (standardHandlebodyOrientation genera) X.orientation j

/-- A point of the collar of a filling is on the boundary exactly at height zero. -/
theorem outCollar_mem_interior_iff (X : Bordism (ClosedOrientedManifold.empty 2) S)
    (y : S.carrier) (t : EuclideanHalfSpace 1) :
    X.outCollar (y, t) ∈ (collarModel 2).interior X.carrier ↔ 0 < halfLineCoord t := by
  have h : X.outCollar (y, t) ∈ (collarModel 2).boundary X.carrier ↔ t = 0 := by
    rw [X.boundary_eq, Set.eq_empty_of_isEmpty {p : (ClosedOrientedManifold.empty 2).Collar |
      p.2 = 0}, image_empty, empty_union,
      X.isOpenEmbedding_outCollar.injective.mem_set_image]
    exact Iff.rfl
  rw [← ModelWithCorners.compl_boundary, mem_compl_iff, h, (halfLineCoord_nonneg t).lt_iff_ne']
  exact not_congr halfLineCoord_eq_zero.symm

/-- A point of the interior read at a point of the standard handlebodies. -/
def back [Nonempty (standardHandlebodyUnion genera)]
    (j : standardHandlebodyUnion genera → X.carrier) : X.carrier → standardHandlebodyUnion genera :=
  invFun j

/-- The coordinate of a height: zero at the top, infinity at the bottom. -/
def ratio (u : ℝ) : ℝ := (1 - u) / u

theorem ratio_pos (u : openUnitInterval) : 0 < ratio u :=
  div_pos (sub_pos.2 u.2.2) u.2.1

theorem ratio_height (s : ℝ) : ratio (StandardPair.height s) = Real.exp s := by
  show (1 - Real.sigmoid (-s)) / Real.sigmoid (-s) = _
  rw [Real.sigmoid_def, neg_neg]
  field_simp
  ring

theorem ratio_lt_iff {u v : openUnitInterval} : ratio u < ratio v ↔ v < u := by
  show (1 - (u : ℝ)) / u < (1 - v) / v ↔ (v : ℝ) < u
  rw [div_lt_div_iff₀ u.2.1 v.2.1]
  constructor <;> intro h <;> nlinarith

theorem ratio_injective {u v : openUnitInterval} (h : ratio u = ratio v) : u = v := by
  rcases lt_trichotomy u v with h' | h' | h'
  · exact absurd h (ratio_lt_iff.2 h').ne'
  · exact h'
  · exact absurd h (ratio_lt_iff.2 h').ne

theorem exists_ratio_eq {ε : ℝ} (hε : 0 < ε) : ∃ u : openUnitInterval, ratio u = ε :=
  ⟨⟨1 / (1 + ε), div_pos one_pos (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩,
    show (1 - 1 / (1 + ε)) / (1 / (1 + ε)) = ε by field_simp; ring⟩

/-- The point of the collar of the bordism at the coordinate of a height. -/
def collarPoint (q : S.carrier × openUnitInterval) : S.Collar :=
  (q.1, halfLineMk (ratio q.2))

theorem halfLineCoord_collarPoint (q : S.carrier × openUnitInterval) :
    halfLineCoord (collarPoint q).2 = ratio q.2 :=
  (halfLineCoord_mk _).trans (max_eq_left (ratio_pos _).le)

theorem contMDiff_collarPoint :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (collarModel 2) ∞ (collarPoint (S := S)) := fun q => by
  have hr : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun u : openUnitInterval => ratio u) q.2 :=
    ContMDiffAt.comp q.2 (g := ratio) (f := (Subtype.val : openUnitInterval → ℝ))
      ((contDiffAt_const.sub contDiffAt_id).div contDiffAt_id q.2.2.1.ne').contMDiffAt
      contMDiff_subtype_val.contMDiffAt
  exact contMDiffAt_fst.prodMk
    (((Manifold.isLocalDiffeomorphAt_halfLineMk (ratio_pos q.2)).contMDiffAt.comp q.2 hr).comp q
      contMDiffAt_snd)

theorem isOrientationPreserving_collarPoint :
    IsOrientationPreserving (Skein.thickeningOrientation S.orientation) (-S.collarOrientation)
      (collarPoint (S := S)) := fun q => by
  have hv := ManifoldOrientation.real.isOrientationPreserving_restrict openUnitInterval
  have hr : IsOrientationPreserving Skein.heightOrientation (-ManifoldOrientation.real)
      (fun u : openUnitInterval => ratio u) := fun u => by
    have hd : HasDerivAt ratio (-1 / ((u : ℝ) ^ 2)) u := by
      have := ((hasDerivAt_id (u : ℝ)).const_sub 1).div (hasDerivAt_id (u : ℝ)) u.2.1.ne'
      refine this.congr_deriv ?_
      simp only [id]
      ring
    exact PreservesOrientationAt.comp (g := ratio) (f := (Subtype.val : openUnitInterval → ℝ))
      (preservesOrientationAt_line_of_deriv_neg
        (by rw [hd.deriv]; exact div_neg_of_neg_of_pos (by norm_num) (pow_pos u.2.1 2)))
      (hv u) hd.differentiableAt.mdifferentiableAt
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
  have hrs : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun u : openUnitInterval => ratio u) := fun u =>
    ContMDiffAt.comp u (g := ratio) (f := (Subtype.val : openUnitInterval → ℝ))
      ((contDiffAt_const.sub contDiffAt_id).div contDiffAt_id u.2.1.ne').contMDiffAt
      contMDiff_subtype_val.contMDiffAt
  have hp : PreservesOrientationAt (Skein.thickeningOrientation S.orientation)
      (-(S.orientation.prod ManifoldOrientation.real))
      (Prod.map id fun u : openUnitInterval => ratio u) q := by
    rw [Skein.thickeningOrientation, ManifoldOrientation.neg_prod_right]
    exact (isOrientationPreserving_id S.orientation).prodMap hr mdifferentiable_id
      (hrs.mdifferentiable (by simp)) q
  refine PreservesOrientationAt.of_comp_left
    (g := Prod.map (id : S.carrier → S.carrier) halfLineCoord)
    (o'' := -(S.orientation.prod ManifoldOrientation.real))
    (preservesOrientationAt_neg_neg_iff.2
      (Manifold.CollaredDomain.isOrientationPreserving_map_halfLineCoord _))
    (hp.congr (.of_forall fun z => Prod.ext rfl (halfLineCoord_collarPoint z)))
    (mdifferentiableAt_id.prodMap
      ((contMDiff_halfLineCoord (n := 1)).mdifferentiableAt one_ne_zero))
    ((contMDiff_collarPoint q).mdifferentiableAt (by simp))

variable [Nonempty (standardHandlebodyUnion genera)]

/-- The collar of the handlebodies read from that of the bordism, upper ends at the boundary. -/
def collar (j : standardHandlebodyUnion genera → X.carrier)
    (q : S.carrier × openUnitInterval) : standardHandlebodyUnion genera :=
  back j (X.outCollar (collarPoint q))

namespace IsModel

variable {j : standardHandlebodyUnion genera → X.carrier} (hj : IsModel X j)
include hj

theorem back_apply (x : standardHandlebodyUnion genera) : back j (j x) = x :=
  leftInverse_invFun hj.injective x

theorem apply_back {z : X.carrier} (hz : z ∈ (collarModel 2).interior X.carrier) :
    j (back j z) = z :=
  invFun_eq (by rw [← hj.range_eq] at hz; exact hz)

theorem apply_collar (q : S.carrier × openUnitInterval) :
    j (collar j q) = X.outCollar (collarPoint q) :=
  hj.apply_back ((outCollar_mem_interior_iff X _ _).2
    ((halfLineCoord_collarPoint q).symm ▸ ratio_pos q.2))

theorem contMDiff_collar : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (collar j) := fun q => by
  have hz : X.outCollar (collarPoint q) ∈ (collarModel 2).interior X.carrier := by
    rw [← hj.apply_collar q, ← hj.range_eq]
    exact mem_range_self _
  have hb : ContMDiffAt (collarModel 2) (𝓡 3) ∞ (back j) (j (collar j q)) := by
    have h := hj.isLocalDiffeomorph (collar j q)
    exact (h.of_comp_right (((Diffeomorph.refl (𝓡 3) _ ∞).isLocalDiffeomorph _
      ).congr_of_eventuallyEq (.of_forall hj.back_apply))).contMDiffAt
  rw [hj.apply_collar q] at hb
  exact hb.comp q ((X.isLocalDiffeomorph_outCollar _).contMDiffAt.comp q
    (contMDiff_collarPoint q))

theorem isOrientationPreserving_collar :
    IsOrientationPreserving (Skein.thickeningOrientation S.orientation)
      (standardHandlebodyOrientation genera) (collar j) := fun q => by
  have h : PreservesOrientationAt (Skein.thickeningOrientation S.orientation) X.orientation
      (X.outCollar ∘ collarPoint) q := by
    have h' : PreservesOrientationAt (-S.collarOrientation) X.orientation X.outCollar
        (collarPoint q) := by
      have := preservesOrientationAt_neg_neg_iff.2
        (X.isOrientationReversing_outCollar (collarPoint q))
      rwa [neg_neg] at this
    exact h'.comp (isOrientationPreserving_collarPoint q)
      ((X.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp))
      ((contMDiff_collarPoint q).mdifferentiableAt (by simp))
  exact PreservesOrientationAt.of_comp_left (g := j) (hj.isOrientationPreserving _)
    (h.congr (.of_forall fun z => hj.apply_collar z))
    ((hj.isLocalDiffeomorph _).mdifferentiableAt (by simp))
    ((hj.contMDiff_collar q).mdifferentiableAt (by simp))

theorem injective_collar : Injective (collar j) := fun q q' h => by
  have h' := congrArg j h
  rw [hj.apply_collar, hj.apply_collar] at h'
  have e := X.isOpenEmbedding_outCollar.injective h'
  refine Prod.ext (congrArg Prod.fst e :) (ratio_injective ?_)
  rw [← halfLineCoord_collarPoint, ← halfLineCoord_collarPoint, e]

/-- A point of the interior is in the collar above a height exactly when its coordinate in the
collar of the bordism is below that of the height. -/
theorem image_collar_Ioi (t : openUnitInterval) :
    collar j '' (univ ×ˢ Ioi t) =
      j ⁻¹' (X.outCollar '' {p | halfLineCoord p.2 < ratio t}) := by
  ext w
  constructor
  · rintro ⟨q, ⟨-, hq⟩, rfl⟩
    exact ⟨collarPoint q, (halfLineCoord_collarPoint q).trans_lt (ratio_lt_iff.2 hq),
      (hj.apply_collar q).symm⟩
  · rintro ⟨p, hp, hpw⟩
    have hi : 0 < halfLineCoord p.2 := (outCollar_mem_interior_iff X p.1 p.2).1 (by
      rw [Prod.mk.eta, hpw, ← hj.range_eq]
      exact mem_range_self w)
    obtain ⟨u, hu⟩ := exists_ratio_eq hi
    refine ⟨(p.1, u), ⟨mem_univ _, ratio_lt_iff.1 (hu.trans_lt hp)⟩, hj.injective ?_⟩
    rw [hj.apply_collar, ← hpw]
    exact congrArg X.outCollar (Prod.ext rfl (halfLineCoord_injective
      ((halfLineCoord_collarPoint _).trans hu)))

/-- The collar read from the bordism is a collar of the boundary of the handlebodies. -/
theorem isBoundaryCollar :
    IsBoundaryCollar (Skein.thickeningOrientation S.orientation)
      (standardHandlebodyOrientation genera) (collar j) where
  contMDiff := hj.contMDiff_collar
  bijective_mfderiv q := (hj.isOrientationPreserving_collar q).bijective
  isOpenEmbedding := (isLocalDiffeomorph_of_bijective_mfderiv hj.contMDiff_collar
    fun q => (hj.isOrientationPreserving_collar q).bijective).isOpenEmbedding hj.injective_collar
  isOrientationPreserving := hj.isOrientationPreserving_collar
  isCompact_compl t := by
    have hopen : IsOpen (X.outCollar '' {p | halfLineCoord p.2 < ratio t}) :=
      X.isOpenEmbedding_outCollar.isOpenMap _
        (isOpen_lt (continuous_halfLineCoord.comp continuous_snd) continuous_const)
    have he : IsEmbedding j :=
      (hj.isLocalDiffeomorph.isOpenEmbedding hj.injective).isEmbedding
    rw [hj.image_collar_Ioi t, ← preimage_compl, he.isCompact_iff, image_preimage_eq_inter_range,
      inter_eq_left.2 ?_]
    · exact hopen.isClosed_compl.isCompact
    · rw [hj.range_eq]
      refine fun z hz => by_contra fun hb => hz ?_
      have hb' : z ∈ (collarModel 2).boundary X.carrier := by
        rwa [← ModelWithCorners.compl_interior]
      rw [X.boundary_eq] at hb'
      rcases hb' with ⟨p, -, -⟩ | ⟨p, hp, rfl⟩
      · exact isEmptyElim p
      · refine mem_image_of_mem _ ?_
        show halfLineCoord p.2 < ratio t
        rw [halfLineCoord_eq_zero.2 hp]
        exact ratio_pos t
  exists_disjoint K hK := by
    let V : openUnitInterval → Set X.carrier := fun t =>
      (X.outCollar '' {p | halfLineCoord p.2 ≤ ratio t})ᶜ
    have hV : ∀ t, IsOpen (V t) := fun t => by
      refine IsCompact.isClosed ?_ |>.isOpen_compl
      refine IsCompact.image (((isCompact_univ (X := S.carrier)).prod
        ((isCompact_Icc (a := (0 : ℝ)) (b := ratio t)).image continuous_halfLineMk)
          ).of_isClosed_subset
        (isClosed_le (continuous_halfLineCoord.comp continuous_snd) continuous_const)
        fun p hp => ⟨mem_univ _, halfLineCoord p.2, ⟨halfLineCoord_nonneg _, hp⟩,
          halfLineMk_coord _⟩) X.isOpenEmbedding_outCollar.continuous
    have hcov : j '' K ⊆ ⋃ t, V t := by
      rintro _ ⟨w, -, rfl⟩
      by_cases hw : j w ∈ range X.outCollar
      · obtain ⟨p, hp⟩ := hw
        have hi : 0 < halfLineCoord p.2 := (outCollar_mem_interior_iff X p.1 p.2).1 (by
          rw [Prod.mk.eta, hp, ← hj.range_eq]
          exact mem_range_self w)
        obtain ⟨u, hu⟩ := exists_ratio_eq (half_pos hi)
        refine mem_iUnion.2 ⟨u, ?_⟩
        rintro ⟨q, hq, hqw⟩
        obtain rfl := X.isOpenEmbedding_outCollar.injective (hqw.trans hp.symm)
        have hq' : halfLineCoord q.2 ≤ ratio u := hq
        linarith
      · exact mem_iUnion.2 ⟨⟨1 / 2, by norm_num, by norm_num⟩,
          fun ⟨q, _, hq⟩ => hw ⟨q, hq⟩⟩
    have : Nonempty openUnitInterval := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
    obtain ⟨t, ht⟩ := (hK.image hj.isLocalDiffeomorph.contMDiff.continuous).elim_directed_cover
      V hV hcov (Monotone.directed_le fun t t' htt => compl_subset_compl.2 (image_mono
        fun p (hp : halfLineCoord p.2 ≤ ratio t') => hp.trans (not_lt.1 fun h =>
          (ratio_lt_iff.1 h).not_ge htt)))
    refine ⟨t, disjoint_left.2 fun w hw hw' => ?_⟩
    rw [hj.image_collar_Ioi t] at hw'
    obtain ⟨p, hp, hpw⟩ := hw'
    exact ht (mem_image_of_mem j hw) ⟨p, (show halfLineCoord p.2 ≤ ratio t from le_of_lt hp), hpw⟩

end IsModel

end Canon.InteriorModel

end
