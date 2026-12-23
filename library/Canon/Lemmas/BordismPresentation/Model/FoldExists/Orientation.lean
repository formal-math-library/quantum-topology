/-
The orientation of the space of a fold.
-/
import Canon.Lemmas.BordismPresentation.Model.FoldExists.Carrier
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.ProdMap

/-!
# The orientation of the space of a fold

The gluing maps of a fold preserve the product orientations: they do so in the straight parts of
the U-turns, and the band over each point of an end is connected.  Hence the space of a fold has
an orientation which restricts to the product orientations of the three pieces.

## Main results

* `BordismPresentation.Fold.preservesAt_inShift`, `BordismPresentation.Fold.preservesAt_outShift`.
* `BordismPresentation.Fold.foldOrientation`, with `preserves_foldIn`,
  `preserves_foldMid`.
-/

open Set Filter Topology Function BordismB
open Manifold (halfLineMk halfLineCoord OpenGluing isLocalDiffeomorph_subtype_val)
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Fold

variable {m : ℕ} {M N : ClosedOrientedManifold m} (S : BordismB M N)

/-- The product orientation of the square pieces. -/
abbrev squareOrientation (Y : ClosedOrientedManifold m) :
    Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (m + 1)))
      (Icc (0 : ℝ) 1 × (BordismB.cylinder Y).carrier) :=
  (Manifold.Orientation.icc 0 1).prod (BordismB.cylinder Y).orientation

/-- The point of the square piece with given height and complementary radius over a point. -/
def bandPoint {Y : ClosedOrientedManifold m} (x : Y.carrier) (y : ℝ × ℝ) :
    Icc (0 : ℝ) 1 × (BordismB.cylinder Y).carrier :=
  (projIcc 0 1 zero_le_one (bendInv y).1,
    (cylinderDiffeomorph Y).symm (projIcc 0 1 zero_le_one (bendInv y).2, x))

/-- The band over a point of an end is connected. -/
theorem isPreconnected_band (Y : ClosedOrientedManifold m) (x : Y.carrier) :
    IsPreconnected {q : Icc (0 : ℝ) 1 × (BordismB.cylinder Y).carrier |
      squarePos q ∈ bendBand ∧ squareBase q = x} := by
  set D : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Ioo (1 / 4) (7 / 16)
  have hD : D ⊆ bendMap '' bendBand := fun y hy => by
    obtain ⟨z, -, hR, hh⟩ := exists_bendMap_eq hy.1 (R := 1 / 2 - y.2)
      (by linarith [hy.2.2]) (by linarith [hy.2.1])
    exact ⟨z, ⟨by rw [hR]; linarith [hy.2.2], by rw [hR]; linarith [hy.2.1]⟩,
      Prod.ext hh (by simp [bendMap, hR])⟩
  have himage : {q : Icc (0 : ℝ) 1 × (BordismB.cylinder Y).carrier |
      squarePos q ∈ bendBand ∧ squareBase q = x} = bandPoint x '' D := by
    ext q
    constructor
    · rintro ⟨hq, rfl⟩
      refine ⟨bendMap (squarePos q), ⟨bendHeight_mem (squarePos_mem q).1.1 (squarePos_mem q).1.2,
        show 1 / 2 - bendRadius _ ∈ Ioo _ _ from ⟨by linarith [hq.2], by linarith [hq.1]⟩⟩, ?_⟩
      rw [bandPoint, bendInv_bendMap hq]
      simp only [squarePos, projIcc_val]
      exact Prod.ext rfl ((cylinderDiffeomorph Y).symm_apply_apply q.2)
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨h₁, h₂, h₃⟩ := bendInv_mem_square (hD hy) hy.1
      refine ⟨?_, by simp [bandPoint, squareBase]⟩
      have he : squarePos (bandPoint x y) = bendInv y := by
        simp [bandPoint, squarePos, projIcc_of_mem _ h₂.1, projIcc_of_mem _ h₂.2]
      rw [he]
      exact h₁
  rw [himage]
  refine (isPreconnected_Icc.prod isPreconnected_Ioo).image _ ?_
  have hc : ContinuousOn bendInv D := isOpen_image_bendMap.2.continuousOn.mono hD
  exact (continuous_projIcc.comp_continuousOn (continuous_fst.comp_continuousOn hc)).prodMk
    ((cylinderDiffeomorph Y).symm.continuous.comp_continuousOn
      ((continuous_projIcc.comp_continuousOn (continuous_snd.comp_continuousOn hc)).prodMk
        continuousOn_const))

theorem preservesAt_inShift {q : Icc (0 : ℝ) 1 × (BordismB.cylinder M).carrier}
    (hq : squarePos q ∈ bendBand) :
    (squareOrientation M).PreservesAt ((Manifold.Orientation.icc 0 1).prod S.orientation)
      (inShift S) q := by
  set j : Icc (0 : ℝ) 1 × (EuclideanHalfSpace 1 × M.carrier) →
      Icc (0 : ℝ) 1 × (BordismB.cylinder M).carrier := Prod.map id (BordismB.cylinder M).inCollar
  set w : Icc (0 : ℝ) 1 × (EuclideanHalfSpace 1 × M.carrier) :=
    (⟨1, right_mem_Icc.2 zero_le_one⟩, (halfLineMk (3 / 2), squareBase q)) with hw
  have hpos : ∀ u, squarePos (j u) = ((u.1 : ℝ), collarProfile (halfLineCoord u.2.1)) := fun u =>
    Prod.ext rfl (cylinderInCollar_fst u.2)
  have hpw : squarePos (j w) = (1, 3 / 8) := by
    rw [hpos, hw, Manifold.halfLineCoord_mk_of_nonneg (by norm_num)]
    norm_num [collarProfile]
  have hband : squarePos (j w) ∈ bendBand := by
    rw [hpw, bendBand, mem_ofPred_eq, bendRadius_of_le (by norm_num)]
    norm_num [abs_of_nonpos]
  refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
    (by simp) (isPreconnected_band M (squareBase q))
    (fun p hp => isLocalDiffeomorphAt_inShift S hp.1) (x₀ := j w)
    ⟨hband, show (cylinderInCollar M.carrier w.2).2 = _ from rfl⟩ ?_ ⟨hq, rfl⟩
  have hd : MDifferentiableAt ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡 m))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) j w :=
    mdifferentiableAt_id.prodMap
      ((BordismB.cylinder M).isLocalDiffeomorph_inCollar.mdifferentiable (by simp) _)
  refine Manifold.Orientation.PreservesAt.of_comp_right
    (o := (Manifold.Orientation.icc 0 1).prod (halfLine.prod M.orientation))
    (Manifold.Orientation.PreservesAt.prodMap ((Manifold.Orientation.icc 0 1).preservesAt_id _)
      ((BordismB.cylinder M).preserves_inCollar _) mdifferentiableAt_id
      ((BordismB.cylinder M).isLocalDiffeomorph_inCollar.mdifferentiable (by simp) _)) ?_
    ((isLocalDiffeomorphAt_inShift S hband).mdifferentiableAt (by simp)) hd
  refine (Manifold.Orientation.PreservesAt.prodMap (f := id) (g := S.inCollar)
    ((Manifold.Orientation.icc 0 1).preservesAt_id _) (S.preserves_inCollar _) mdifferentiableAt_id
    (S.isLocalDiffeomorph_inCollar.mdifferentiable (by simp) _)).congr_of_eventuallyEq ?_
  have hopen : IsOpen {z : ℝ × ℝ | 7 / 8 < z.1 ∧ z.2 < 1 / 2} :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_snd continuous_const)
  have hcj : Continuous j :=
    continuous_id.prodMap (BordismB.cylinder M).isLocalDiffeomorph_inCollar.contMDiff.continuous
  filter_upwards [(hopen.preimage (continuous_squarePos.comp hcj)).mem_nhds
    (show _ ∈ _ by rw [mem_preimage, comp_apply, hpw]; norm_num)] with u hu
  obtain ⟨hu₁, hu₂⟩ : 7 / 8 < (squarePos (j u)).1 ∧ (squarePos (j u)).2 < 1 / 2 := hu
  show (u.1, S.inCollar u.2) = inShift S (j u)
  rw [inShift, bendHeight_of_le_of_lt hu₁.le hu₂, inTime, bendRadius_of_le hu₁.le,
    abs_of_neg (by linarith), hpos]
  have hu0 := Manifold.halfLineCoord_nonneg u.2.1
  rw [show 1 / 2 - -(collarProfile (halfLineCoord u.2.1) - 1 / 2) =
    collarProfile (halfLineCoord u.2.1) by ring, projIcc_val,
    collarProfileInv_collarProfile (by linarith), Manifold.halfLineMk_coord]
  rfl

/-- The position in the segment used for the outgoing collar coordinate on the left. -/
def outSlot (t : EuclideanHalfSpace 1) : Icc (0 : ℝ) 1 :=
  projIcc 0 1 zero_le_one (1 / 2 - Real.arctan (halfLineCoord t) / Real.pi)

theorem coe_outSlot (t : EuclideanHalfSpace 1) :
    (outSlot t : ℝ) = 1 / 2 - Real.arctan (halfLineCoord t) / Real.pi := by
  refine congrArg Subtype.val (projIcc_of_mem _ ?_)
  have h₀ : 0 ≤ Real.arctan (halfLineCoord t) := by
    rw [← Real.arctan_zero]
    exact Real.arctan_strictMono.monotone (Manifold.halfLineCoord_nonneg t)
  have h₁ := Real.arctan_lt_pi_div_two (halfLineCoord t)
  have h₂ : Real.arctan (halfLineCoord t) / Real.pi ≤ 1 / 2 := by
    rw [div_le_iff₀ Real.pi_pos]; linarith
  constructor <;> linarith [div_nonneg h₀ Real.pi_pos.le]

theorem contMDiff_outSlot : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ outSlot := fun t => by
  have hs : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞
      (fun s => 1 / 2 - Real.arctan (halfLineCoord s) / Real.pi) :=
    (contDiff_const.sub (Real.contDiff_arctan.div_const _)).contMDiff.comp
      Manifold.contMDiff_halfLineCoord
  exact isRealCoord_unit.contMDiffAt_of_coord _ _ t
    (continuous_projIcc.comp hs.continuous).continuousAt
    ((hs t).congr_of_eventuallyEq (Eventually.of_forall coe_outSlot))

theorem preservesAt_outShift {q : Icc (0 : ℝ) 1 × (BordismB.cylinder N).carrier}
    (hq : squarePos q ∈ bendBand) :
    (squareOrientation N).PreservesAt ((Manifold.Orientation.icc 0 1).prod S.orientation)
      (outShift S) q := by
  have hπ := Real.pi_pos
  set c : EuclideanHalfSpace 1 × N.carrier → (BordismB.cylinder N).carrier :=
    fun p => (cylinderDiffeomorph N).symm (Prod.map outSlot id p)
  set j : Icc (0 : ℝ) 1 × (EuclideanHalfSpace 1 × N.carrier) →
      Icc (0 : ℝ) 1 × (BordismB.cylinder N).carrier := Prod.map id c
  set w : Icc (0 : ℝ) 1 × (EuclideanHalfSpace 1 × N.carrier) :=
    (⟨1, right_mem_Icc.2 zero_le_one⟩, (halfLineMk (Real.tan (Real.pi / 8)), squareBase q)) with hw
  have hpos : ∀ u, squarePos (j u) =
      ((u.1 : ℝ), 1 / 2 - Real.arctan (halfLineCoord u.2.1) / Real.pi) := fun u =>
    Prod.ext rfl (coe_outSlot u.2.1)
  have hpw : squarePos (j w) = (1, 3 / 8) := by
    rw [hpos, hw, Manifold.halfLineCoord_mk_of_nonneg
      (Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith)).le,
      Real.arctan_tan (by linarith) (by linarith)]
    refine Prod.ext rfl ?_
    field_simp
    ring
  have hband : squarePos (j w) ∈ bendBand := by
    rw [hpw, bendBand, mem_ofPred_eq, bendRadius_of_le (by norm_num)]
    norm_num [abs_of_nonpos]
  refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
    (by simp) (isPreconnected_band N (squareBase q))
    (fun p hp => isLocalDiffeomorphAt_outShift S hp.1) (x₀ := j w)
    ⟨hband, rfl⟩ ?_ ⟨hq, rfl⟩
  have hm : ∀ p, MDifferentiableAt ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m))
      (Prod.map outSlot (id : N.carrier → N.carrier)) p := fun p =>
    ((contMDiff_outSlot.mdifferentiable (by simp)) p.1).prodMap mdifferentiableAt_id
  have hc : ∀ p, (halfLine.prod (-N.orientation)).PreservesAt
      (BordismB.cylinder N).orientation c p := by
    intro p
    refine (Manifold.ModelChange.preservesAt_equiv_comp_iff _ _ (hm p)).2 ?_
    rw [← Manifold.Orientation.neg_prod_neg (Manifold.Orientation.icc 0 1) N.orientation]
    refine Manifold.Orientation.PreservesAt.prodMap ?_ ((-N.orientation).preservesAt_id _)
      ((contMDiff_outSlot.mdifferentiable (by simp)) p.1) mdifferentiableAt_id
    exact Manifold.Orientation.preservesAt_neg_icc_of_hasDerivAt_neg coe_outSlot
      (((Real.hasDerivAt_arctan _).div_const _).const_sub _)
      (neg_neg_iff_pos.2 (by positivity))
  have hcd : ∀ p, MDifferentiableAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c p := fun p =>
    ((cylinderDiffeomorph N).symm.mdifferentiable (by simp) _).comp p (hm p)
  refine Manifold.Orientation.PreservesAt.of_comp_right
    (o := (Manifold.Orientation.icc 0 1).prod (halfLine.prod (-N.orientation)))
    (Manifold.Orientation.PreservesAt.prodMap ((Manifold.Orientation.icc 0 1).preservesAt_id _)
      (hc _) mdifferentiableAt_id (hcd _)) ?_
    ((isLocalDiffeomorphAt_outShift S hband).mdifferentiableAt (by simp))
    (mdifferentiableAt_id.prodMap (hcd _))
  have hS : (halfLine.prod (-N.orientation)).Preserves S.orientation S.outCollar := by
    rw [Manifold.Orientation.prod_neg, Manifold.Orientation.neg_preserves_iff]
    exact S.reverses_outCollar
  refine (Manifold.Orientation.PreservesAt.prodMap (f := id) (g := S.outCollar)
    ((Manifold.Orientation.icc 0 1).preservesAt_id _) (hS _) mdifferentiableAt_id
    (S.isLocalDiffeomorph_outCollar.mdifferentiable (by simp) _)).congr_of_eventuallyEq ?_
  have hopen : IsOpen {z : ℝ × ℝ | 7 / 8 < z.1 ∧ z.2 < 1 / 2} :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_snd continuous_const)
  have hcj : Continuous j := continuous_id.prodMap
    ((cylinderDiffeomorph N).symm.continuous.comp
      (contMDiff_outSlot.continuous.prodMap continuous_id))
  filter_upwards [(hopen.preimage (continuous_squarePos.comp hcj)).mem_nhds
    (show _ ∈ _ by rw [mem_preimage, comp_apply, hpw]; norm_num)] with u hu
  obtain ⟨hu₁, hu₂⟩ : 7 / 8 < (squarePos (j u)).1 ∧ (squarePos (j u)).2 < 1 / 2 := hu
  show (u.1, S.outCollar u.2) = outShift S (j u)
  rw [outShift, bendHeight_of_le_of_lt hu₁.le hu₂, outTime, bendRadius_of_le hu₁.le,
    abs_of_neg (by linarith), hpos]
  rw [show Real.pi * -(1 / 2 - Real.arctan (halfLineCoord u.2.1) / Real.pi - 1 / 2) =
    Real.arctan (halfLineCoord u.2.1) by field_simp; ring, projIcc_val, Real.tan_arctan,
    Manifold.halfLineMk_coord]
  rfl

/-- A map into the middle piece which is given on an open piece by an orientation-preserving
map preserves orientation. -/
theorem preservesAt_into_foldCore {Y : ClosedOrientedManifold m}
    {U : TopologicalSpace.Opens (Icc (0 : ℝ) 1 × (BordismB.cylinder Y).carrier)}
    {f : U → foldCore S} {g : Icc (0 : ℝ) 1 × (BordismB.cylinder Y).carrier →
      Icc (0 : ℝ) 1 × S.carrier} {q : U}
    (hg : (squareOrientation Y).PreservesAt ((Manifold.Orientation.icc 0 1).prod S.orientation)
      g q.1)
    (hgd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) g q.1)
    (hfd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) f q)
    (h : ∀ᶠ p in 𝓝 q, (f p).1 = g p.1) :
    ((squareOrientation Y).restrictOpens U).PreservesAt
      (((Manifold.Orientation.icc 0 1).prod S.orientation).restrictOpens (foldCore S)) f q := by
  refine Manifold.Orientation.PreservesAt.of_comp_left
    (((Manifold.Orientation.icc 0 1).prod S.orientation).restrictOpens_preserves (foldCore S) (f q))
    ?_ ((isLocalDiffeomorph_subtype_val (n := 1) (foldCore S) (f q)).mdifferentiableAt one_ne_zero)
    hfd
  refine (Manifold.Orientation.PreservesAt.comp hg
    ((squareOrientation Y).restrictOpens_preserves U q) hgd
    ((isLocalDiffeomorph_subtype_val (n := 1) U q).mdifferentiableAt one_ne_zero)
    ).congr_of_eventuallyEq ?_
  filter_upwards [h] with p hp
  exact hp.symm

/-- The orientation of the two square pieces. -/
abbrev endsOrientation :
    Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (m + 1))) (FoldEnds M N) :=
  ((squareOrientation M).restrictOpens (foldInEnd M)).sum
    ((squareOrientation N).restrictOpens (foldOutEnd N))

theorem preservesAt_endShift :
    ∀ x ∈ endBand M N, (endsOrientation (M := M) (N := N)).PreservesAt
      (((Manifold.Orientation.icc 0 1).prod S.orientation).restrictOpens (foldCore S))
      (endShift S) x := by
  rintro (q | q) hq
  · refine (Manifold.Orientation.preservesAt_comp_inl_iff _ _ _ _ q).1 ?_
    refine preservesAt_into_foldCore S (preservesAt_inShift S hq)
      ((isLocalDiffeomorphAt_inShift S hq).mdifferentiableAt (by simp))
      ((isLocalDiffeomorphAt_comp_inl_iff.2 (isLocalDiffeomorphAt_endShift S _ hq)
        ).mdifferentiableAt (by simp)) ?_
    filter_upwards [(isOpen_bendBand.preimage
      (continuous_squarePos.comp continuous_subtype_val)).mem_nhds hq] with p hp
    exact endShift_inl S hp
  · refine (Manifold.Orientation.preservesAt_comp_inr_iff _ _ _ _ q).1 ?_
    refine preservesAt_into_foldCore S (preservesAt_outShift S hq)
      ((isLocalDiffeomorphAt_outShift S hq).mdifferentiableAt (by simp))
      ((isLocalDiffeomorphAt_comp_inr_iff.2 (isLocalDiffeomorphAt_endShift S _ hq)
        ).mdifferentiableAt (by simp)) ?_
    filter_upwards [(isOpen_bendBand.preimage
      (continuous_squarePos.comp continuous_subtype_val)).mem_nhds hq] with p hp
    exact endShift_inr S hp

variable [Nonempty (M.carrier ⊕ N.carrier)]

theorem exists_foldOrientation :
    ∃ o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (m + 1))) (FoldSpace S),
      (endsOrientation (M := M) (N := N)).Preserves o (foldGluing S).inl ∧
      (((Manifold.Orientation.icc 0 1).prod S.orientation).restrictOpens (foldCore S)).Preserves o
        (foldMid S) :=
  OpenGluing.exists_orientation
    ⟨fun x hx => ((isSmooth_foldGluing S).1 x hx).of_le (by simp),
      fun y hy => ((isSmooth_foldGluing S).2 y hy).of_le (by simp)⟩
    _ _ fun x hx => by
      rw [foldGluing_σ]
      exact preservesAt_endShift S x (by rw [← foldGluing_U S]; exact hx)

/-- The orientation of the space of a fold. -/
def foldOrientation : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (m + 1))) (FoldSpace S) :=
  (exists_foldOrientation S).choose

theorem preserves_foldMid :
    (((Manifold.Orientation.icc 0 1).prod S.orientation).restrictOpens (foldCore S)).Preserves
      (foldOrientation S) (foldMid S) :=
  (exists_foldOrientation S).choose_spec.2

theorem preserves_foldIn :
    ((squareOrientation M).restrictOpens (foldInEnd M)).Preserves (foldOrientation S) (foldIn S) :=
  fun q => (Manifold.Orientation.preservesAt_comp_inl_iff _ _ _ _ q).2
    ((exists_foldOrientation S).choose_spec.1 (Sum.inl q))

end BordismPresentation.Fold
