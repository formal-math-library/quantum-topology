/-
The space of a fold, glued from its pieces.
-/
import Canon.Bordism.TwoCylinder
import Canon.Lemmas.BordismPresentation.Model.FoldExists.Pieces
import Canon.Lemmas.Manifold.OpenGluing
import Canon.Lemmas.Manifold.OpensDiffeomorph

/-!
# The space of a fold

The pieces of `FoldExists/Pieces.lean` are glued along the band of radii between `1/16` and
`1/4`; the result is a compact Hausdorff manifold with corners which contains the three pieces as
open submanifolds.  It is formed for bordisms with a non-empty end.

## Main definitions

* `BordismPresentation.Fold.FoldSpace S`: the glued space.
* `BordismPresentation.Fold.foldIn`, `BordismPresentation.Fold.foldOut`,
  `BordismPresentation.Fold.foldMid`: the three open inclusions.

## Main results

* `BordismPresentation.Fold.foldMid_eq_foldIn_iff`, `foldMid_eq_foldOut_iff`: what is glued.
* `BordismPresentation.Fold.boundary_foldSpace`: the boundary.
-/

open Set Filter Topology Function BordismB
open Manifold (halfLineMk halfLineCoord OpenGluing isLocalDiffeomorph_subtype_val)
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Fold

variable {m : ℕ} {M N : ClosedOrientedManifold m} (S : BordismB M N)

variable (M N) in
/-- The two square pieces side by side. -/
abbrev FoldEnds : Type := foldInEnd M ⊕ foldOutEnd N

/-- The position in the square of a point of a square piece. -/
def endPos : FoldEnds M N → ℝ × ℝ :=
  Sum.elim (fun q => squarePos q.1) (fun q => squarePos q.1)

theorem continuous_endPos : Continuous (endPos (M := M) (N := N)) :=
  continuous_sum_dom.2 ⟨continuous_squarePos.comp continuous_subtype_val,
    continuous_squarePos.comp continuous_subtype_val⟩

theorem collarProfile_one : collarProfile 1 = 1 / 3 := by norm_num [collarProfile]

/-- A point of the incoming collar of profile above `1/4` lies in the middle piece. -/
theorem inCollar_mem_foldCore {p : EuclideanHalfSpace 1 × M.carrier}
    (hp : 1 / 4 < collarProfile (halfLineCoord p.1)) (s : Icc (0 : ℝ) 1) :
    (s, S.inCollar p) ∈ foldCore S := by
  show S.inCollar p ∉ inCap S ∪ outCap S
  rintro (⟨p', hp', h⟩ | ⟨p', -, h⟩)
  · rw [S.injective_inCollar h] at hp'
    exact (not_le.2 hp) hp'
  · exact Set.disjoint_left.1 S.disjoint_range ⟨p, rfl⟩ ⟨p', h⟩

/-- A point of the outgoing collar with arctangent above `π / 16` lies in the middle piece. -/
theorem outCollar_mem_foldCore {p : EuclideanHalfSpace 1 × N.carrier}
    (hp : Real.pi / 16 < Real.arctan (halfLineCoord p.1)) (s : Icc (0 : ℝ) 1) :
    (s, S.outCollar p) ∈ foldCore S := by
  show S.outCollar p ∉ inCap S ∪ outCap S
  rintro (⟨p', -, h⟩ | ⟨p', hp', h⟩)
  · exact Set.disjoint_left.1 S.disjoint_range ⟨p', h⟩ ⟨p, rfl⟩
  · rw [S.injective_outCollar h] at hp'
    exact (not_le.2 hp) hp'

theorem inShift_mem_foldCore {q : Icc (0 : ℝ) 1 × (BordismB.cylinder M).carrier}
    (hq : squarePos q ∈ bendBand) : inShift S q ∈ foldCore S :=
  inCollar_mem_foldCore S (by
    rw [Manifold.halfLineCoord_mk_of_nonneg (inTime_nonneg (bendRadius_pos_of_mem hq)
      (by linarith [hq.2])), collarProfile_inTime (bendRadius_pos_of_mem hq)]
    linarith [hq.2]) _

theorem outShift_mem_foldCore {q : Icc (0 : ℝ) 1 × (BordismB.cylinder N).carrier}
    (hq : squarePos q ∈ bendBand) : outShift S q ∈ foldCore S :=
  outCollar_mem_foldCore S (by
    rw [Manifold.halfLineCoord_mk_of_nonneg (outTime_pos (bendRadius_pos_of_mem hq)
      (by linarith [hq.2])).le, arctan_outTime (by linarith [hq.2])]
    nlinarith [Real.pi_pos, hq.1]) _

open Classical in
/-- The gluing map, extended by arbitrary values outside the band. -/
def endShift : FoldEnds M N → foldCore S :=
  Sum.elim
    (fun q => if h : squarePos q.1 ∈ bendBand then ⟨inShift S q.1, inShift_mem_foldCore S h⟩
      else ⟨(q.1.1, S.inCollar (halfLineMk 1, squareBase q.1)), inCollar_mem_foldCore S (by
        rw [Manifold.halfLineCoord_mk_of_nonneg zero_le_one, collarProfile_one]
        norm_num) _⟩)
    (fun q => if h : squarePos q.1 ∈ bendBand then ⟨outShift S q.1, outShift_mem_foldCore S h⟩
      else ⟨(q.1.1, S.outCollar (halfLineMk 1, squareBase q.1)), outCollar_mem_foldCore S (by
        rw [Manifold.halfLineCoord_mk_of_nonneg zero_le_one, Real.arctan_one]
        linarith [Real.pi_pos]) _⟩)

theorem endShift_inl {q : foldInEnd M} (hq : squarePos q.1 ∈ bendBand) :
    (endShift S (Sum.inl q) : Icc (0 : ℝ) 1 × S.carrier) = inShift S q.1 := by
  simp [endShift, hq]

theorem endShift_inr {q : foldOutEnd N} (hq : squarePos q.1 ∈ bendBand) :
    (endShift S (Sum.inr q) : Icc (0 : ℝ) 1 × S.carrier) = outShift S q.1 := by
  simp [endShift, hq]

variable (M N) in
/-- The band in the square pieces. -/
def endBand : TopologicalSpace.Opens (FoldEnds M N) :=
  ⟨endPos ⁻¹' bendBand, isOpen_bendBand.preimage continuous_endPos⟩

theorem injOn_endShift : InjOn (endShift S) (endBand M N) := by
  rintro (q | q) hq (q' | q') hq' h <;> replace h := congrArg Subtype.val h
  · rw [endShift_inl S hq, endShift_inl S hq'] at h
    exact congrArg Sum.inl (Subtype.ext (injOn_inShift S hq hq' h))
  · rw [endShift_inl S hq, endShift_inr S hq'] at h
    exact (Set.disjoint_left.1 S.disjoint_range ⟨_, congrArg Prod.snd h⟩ ⟨_, rfl⟩).elim
  · rw [endShift_inr S hq, endShift_inl S hq'] at h
    exact (Set.disjoint_left.1 S.disjoint_range ⟨_, rfl⟩ ⟨_, congrArg Prod.snd h⟩).elim
  · rw [endShift_inr S hq, endShift_inr S hq'] at h
    exact congrArg Sum.inr (Subtype.ext (injOn_outShift S hq hq' h))

/-- A map into the middle piece which is given on an open piece by a local diffeomorphism is a
local diffeomorphism. -/
theorem isLocalDiffeomorphAt_into_foldCore {Y : ClosedOrientedManifold m}
    {U : TopologicalSpace.Opens (Icc (0 : ℝ) 1 × (BordismB.cylinder Y).carrier)}
    {f : U → foldCore S} {g : Icc (0 : ℝ) 1 × (BordismB.cylinder Y).carrier →
      Icc (0 : ℝ) 1 × S.carrier} {q : U}
    (hg : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ g q.1)
    (h : ∀ᶠ p in 𝓝 q, (f p).1 = g p.1) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ f q := by
  have h₁ : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (Subtype.val ∘ f) q := by
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_subtype_val U q) hg) ?_
    filter_upwards [h] with p hp
    exact hp.symm
  exact Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
    (isLocalDiffeomorph_subtype_val (foldCore S) (f q)) h₁
    (Topology.IsInducing.subtypeVal.continuousAt_iff.2 h₁.contMDiffAt.continuousAt)

theorem isLocalDiffeomorphAt_endShift :
    ∀ x ∈ endBand M N, IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1)))
      ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ (endShift S) x := by
  rintro (q | q) hq
  · refine isLocalDiffeomorphAt_comp_inl_iff.1 (isLocalDiffeomorphAt_into_foldCore S
      (isLocalDiffeomorphAt_inShift S hq) ?_)
    filter_upwards [(isOpen_bendBand.preimage
      (continuous_squarePos.comp continuous_subtype_val)).mem_nhds hq] with p hp
    exact endShift_inl S hp
  · refine isLocalDiffeomorphAt_comp_inr_iff.1 (isLocalDiffeomorphAt_into_foldCore S
      (isLocalDiffeomorphAt_outShift S hq) ?_)
    filter_upwards [(isOpen_bendBand.preimage
      (continuous_squarePos.comp continuous_subtype_val)).mem_nhds hq] with p hp
    exact endShift_inr S hp

variable [Nonempty (M.carrier ⊕ N.carrier)]

instance : Nonempty (FoldEnds M N) := by
  rcases ‹Nonempty (M.carrier ⊕ N.carrier)› with ⟨x | y⟩
  · refine ⟨Sum.inl ⟨(⟨0, left_mem_Icc.2 zero_le_one⟩, (cylinderDiffeomorph M).symm
      (⟨0, left_mem_Icc.2 zero_le_one⟩, x)), ?_⟩⟩
    show 1 / 16 < bendRadius (squarePos _)
    refine lt_of_lt_of_le (by norm_num) (le_of_not_gt fun h : bendRadius _ < 1 / 4 => ?_)
    exact absurd (five_eighths_lt_of_bendRadius_lt h) (by norm_num [squarePos])
  · refine ⟨Sum.inr ⟨(⟨1, right_mem_Icc.2 zero_le_one⟩, (cylinderDiffeomorph N).symm
      (⟨1 / 2, by norm_num, by norm_num⟩, y)), ?_⟩⟩
    show bendRadius (squarePos _) < 1 / 4
    rw [bendRadius_of_le (by norm_num [squarePos])]
    simp [squarePos]

/-- The gluing data of a fold. -/
def foldGluing : OpenGluing (FoldEnds M N) (foldCore S) :=
  (OpenGluing.exists_of_isLocalDiffeomorphAt (endBand M N) (endShift S) (injOn_endShift S)
    (isLocalDiffeomorphAt_endShift S)).choose

theorem foldGluing_U : (foldGluing S).U = endBand M N :=
  (OpenGluing.exists_of_isLocalDiffeomorphAt (endBand M N) (endShift S) (injOn_endShift S)
    (isLocalDiffeomorphAt_endShift S)).choose_spec.1

theorem foldGluing_V : ((foldGluing S).V : Set (foldCore S)) = endShift S '' endBand M N :=
  (OpenGluing.exists_of_isLocalDiffeomorphAt (endBand M N) (endShift S) (injOn_endShift S)
    (isLocalDiffeomorphAt_endShift S)).choose_spec.2.1

theorem foldGluing_σ : (foldGluing S).σ = endShift S :=
  (OpenGluing.exists_of_isLocalDiffeomorphAt (endBand M N) (endShift S) (injOn_endShift S)
    (isLocalDiffeomorphAt_endShift S)).choose_spec.2.2.1

theorem isSmooth_foldGluing : (foldGluing S).IsSmooth ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ :=
  (OpenGluing.exists_of_isLocalDiffeomorphAt (endBand M N) (endShift S) (injOn_endShift S)
    (isLocalDiffeomorphAt_endShift S)).choose_spec.2.2.2

/-- The space of the fold. -/
abbrev FoldSpace : Type := (foldGluing S).Space

instance : IsManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ (FoldSpace S) :=
  OpenGluing.isManifold (isSmooth_foldGluing S)

/-- The inclusion of the piece over the incoming end. -/
def foldIn (q : foldInEnd M) : FoldSpace S := (foldGluing S).inl (Sum.inl q)

/-- The inclusion of the piece over the outgoing end. -/
def foldOut (q : foldOutEnd N) : FoldSpace S := (foldGluing S).inl (Sum.inr q)

/-- The inclusion of the middle piece. -/
def foldMid (p : foldCore S) : FoldSpace S := (foldGluing S).inr p

theorem isOpenEmbedding_foldIn : IsOpenEmbedding (foldIn S) :=
  (foldGluing S).isOpenEmbedding_inl.comp IsOpenEmbedding.inl

theorem isOpenEmbedding_foldOut : IsOpenEmbedding (foldOut S) :=
  (foldGluing S).isOpenEmbedding_inl.comp IsOpenEmbedding.inr

theorem isOpenEmbedding_foldMid : IsOpenEmbedding (foldMid S) :=
  (foldGluing S).isOpenEmbedding_inr

theorem isLocalDiffeomorph_foldIn :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ (foldIn S) :=
  fun q => isLocalDiffeomorphAt_comp_inl_iff.2
    (OpenGluing.isLocalDiffeomorphAt_inl (isSmooth_foldGluing S) (Sum.inl q))

theorem isLocalDiffeomorph_foldOut :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ (foldOut S) :=
  fun q => isLocalDiffeomorphAt_comp_inr_iff.2
    (OpenGluing.isLocalDiffeomorphAt_inl (isSmooth_foldGluing S) (Sum.inr q))

theorem isLocalDiffeomorph_foldMid :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ (foldMid S) :=
  fun q => OpenGluing.isLocalDiffeomorphAt_inr (isSmooth_foldGluing S) q

/-- Every point lies in one of the three pieces. -/
theorem exists_foldIn_or_foldOut_or_foldMid (z : FoldSpace S) :
    (∃ q, foldIn S q = z) ∨ (∃ q, foldOut S q = z) ∨ ∃ p, foldMid S p = z := by
  obtain ⟨(q | q) | p, rfl⟩ := (foldGluing S).surjective_proj z
  · exact Or.inl ⟨q, rfl⟩
  · exact Or.inr (Or.inl ⟨q, rfl⟩)
  · exact Or.inr (Or.inr ⟨p, rfl⟩)

theorem foldIn_ne_foldOut (q : foldInEnd M) (q' : foldOutEnd N) :
    foldIn S q ≠ foldOut S q' := fun h => Sum.inl_ne_inr ((foldGluing S).inl_injective h)

theorem foldMid_eq_foldIn_iff {p : foldCore S} {q : foldInEnd M} :
    foldMid S p = foldIn S q ↔ squarePos q.1 ∈ bendBand ∧ p.1 = inShift S q.1 := by
  rw [eq_comm, foldMid, foldIn, OpenGluing.inl_eq_inr_iff, foldGluing_U, foldGluing_σ]
  refine and_congr_right fun hq => ?_
  rw [← Subtype.coe_inj, endShift_inl S hq, eq_comm]

theorem foldMid_eq_foldOut_iff {p : foldCore S} {q : foldOutEnd N} :
    foldMid S p = foldOut S q ↔ squarePos q.1 ∈ bendBand ∧ p.1 = outShift S q.1 := by
  rw [eq_comm, foldMid, foldOut, OpenGluing.inl_eq_inr_iff, foldGluing_U, foldGluing_σ]
  refine and_congr_right fun hq => ?_
  rw [← Subtype.coe_inj, endShift_inr S hq, eq_comm]

omit [Nonempty (M.carrier ⊕ N.carrier)] in
/-- A point of the square pieces given by height and radius. -/
theorem exists_square_point (Y : ClosedOrientedManifold m) (s : Icc (0 : ℝ) 1) (x : Y.carrier)
    {R : ℝ} (hR : 0 < R) (hR' : R < 1 / 4) :
    ∃ q : Icc (0 : ℝ) 1 × (BordismB.cylinder Y).carrier,
      bendRadius (squarePos q) = R ∧ bendHeight (squarePos q) = s ∧ squareBase q = x := by
  obtain ⟨z, hv, hz, hh⟩ := exists_bendMap_eq s.2 hR hR'
  have hw := quarter_lt_of_bendRadius_lt (hz.trans_lt hR')
  refine ⟨(⟨z.1, hv⟩, (cylinderDiffeomorph Y).symm
    (⟨z.2, by linarith [hw.1], by linarith [hw.2]⟩, x)), ?_, ?_, ?_⟩ <;>
    simp [squarePos, squareBase, hz, hh]

/-- A middle point in the incoming band is glued to the piece over the incoming end. -/
theorem exists_foldIn_eq_foldMid {c : foldCore S} {p : EuclideanHalfSpace 1 × M.carrier}
    (hc : c.1.2 = S.inCollar p) (hp : collarProfile (halfLineCoord p.1) < 7 / 16) :
    ∃ q : foldInEnd M, foldMid S c = foldIn S q ∧
      bendRadius (squarePos q.1) = 1 / 2 - collarProfile (halfLineCoord p.1) := by
  have hp' : 1 / 4 < collarProfile (halfLineCoord p.1) := by
    by_contra! h
    exact c.2 (Or.inl ⟨p, h, hc.symm⟩)
  obtain ⟨q, hR, hh, hx⟩ := exists_square_point M c.1.1 p.2
    (R := 1 / 2 - collarProfile (halfLineCoord p.1)) (by linarith) (by linarith)
  have hband : squarePos q ∈ bendBand := ⟨by rw [hR]; linarith, by rw [hR]; linarith⟩
  refine ⟨⟨q, hband.1⟩, (foldMid_eq_foldIn_iff S).2 ⟨hband, ?_⟩, hR⟩
  refine Prod.ext ?_ ?_
  · rw [inShift, hh, projIcc_val]
  · show c.1.2 = S.inCollar (halfLineMk (inTime (squarePos q)), squareBase q)
    rw [hc, inTime, hR, sub_sub_cancel,
      collarProfileInv_collarProfile (by linarith [Manifold.halfLineCoord_nonneg p.1]),
      Manifold.halfLineMk_coord, hx]

/-- A middle point in the outgoing band is glued to the piece over the outgoing end. -/
theorem exists_foldOut_eq_foldMid {c : foldCore S} {p : EuclideanHalfSpace 1 × N.carrier}
    (hc : c.1.2 = S.outCollar p) (hp : Real.arctan (halfLineCoord p.1) < Real.pi / 4) :
    ∃ q : foldOutEnd N, foldMid S c = foldOut S q ∧
      bendRadius (squarePos q.1) = Real.arctan (halfLineCoord p.1) / Real.pi := by
  have hπ := Real.pi_pos
  have hp' : Real.pi / 16 < Real.arctan (halfLineCoord p.1) := by
    by_contra! h
    exact c.2 (Or.inr ⟨p, h, hc.symm⟩)
  obtain ⟨q, hR, hh, hx⟩ := exists_square_point N c.1.1 p.2
    (R := Real.arctan (halfLineCoord p.1) / Real.pi) (div_pos (by linarith) hπ)
    (by rw [div_lt_iff₀ hπ]; linarith)
  have hband : squarePos q ∈ bendBand :=
    ⟨by rw [hR, lt_div_iff₀ hπ]; linarith, by rw [hR, div_lt_iff₀ hπ]; linarith⟩
  refine ⟨⟨q, hband.2⟩, (foldMid_eq_foldOut_iff S).2 ⟨hband, ?_⟩, hR⟩
  refine Prod.ext ?_ ?_
  · rw [outShift, hh, projIcc_val]
  · show c.1.2 = S.outCollar (halfLineMk (outTime (squarePos q)), squareBase q)
    rw [hc, outTime, hR, mul_div_cancel₀ _ hπ.ne', Real.tan_arctan, Manifold.halfLineMk_coord, hx]

/-- The space of a fold is Hausdorff. -/
instance : T2Space (FoldSpace S) := by
  have hπ := Real.pi_pos
  refine (foldGluing S).t2Space fun x y hx hy => ?_
  rw [foldGluing_U] at hx
  have hy' : ∀ z ∈ endBand M N, endShift S z ≠ y := fun z hz h => hy (by
    rw [← SetLike.mem_coe, foldGluing_V]
    exact ⟨z, hz, h⟩)
  rcases x with q | q
  · have hxR : 1 / 4 ≤ bendRadius (squarePos q.1) := not_lt.1 fun h => hx ⟨q.2, h⟩
    set B : Set S.carrier := S.inCollar '' {p | collarProfile (halfLineCoord p.1) ≤ 5 / 16}
    have hB : IsClosed B := by
      refine IsCompact.isClosed
        (IsCompact.image ?_ S.isLocalDiffeomorph_inCollar.contMDiff.continuous)
      convert isCompact_setOf_halfLineCoord_le M.carrier (5 / 6) using 1
      ext p
      have ht := Manifold.halfLineCoord_nonneg p.1
      show halfLineCoord p.1 / (1 + 2 * halfLineCoord p.1) ≤ 5 / 16 ↔ _
      rw [div_le_iff₀ (by linarith)]
      constructor <;> intro h <;> simp only [mem_ofPred_eq] at * <;> linarith
    refine ⟨endPos ⁻¹' {z | 3 / 16 < bendRadius z} ∩ range Sum.inl, Subtype.val ⁻¹' (univ ×ˢ Bᶜ),
      ((isOpen_lt continuous_const continuous_bendRadius).preimage continuous_endPos).inter
        isOpen_range_inl,
      (isOpen_univ.prod hB.isOpen_compl).preimage continuous_subtype_val,
      ⟨show 3 / 16 < bendRadius (squarePos q.1) by linarith, ⟨q, rfl⟩⟩, ⟨trivial, ?_⟩, ?_⟩
    · rintro ⟨p, hp, h⟩
      obtain ⟨q', hq', hR⟩ := exists_foldIn_eq_foldMid S h.symm
        (show collarProfile (halfLineCoord p.1) < 7 / 16 by
          linarith [show collarProfile (halfLineCoord p.1) ≤ 5 / 16 from hp])
      obtain ⟨hband, hval⟩ := (foldMid_eq_foldIn_iff S).1 hq'
      exact hy' (Sum.inl q') hband (Subtype.ext ((endShift_inl S hband).trans hval.symm))
    · rintro _ ⟨hR, q', rfl⟩ hband hmem
      rw [foldGluing_U] at hband
      rw [foldGluing_σ, mem_preimage, endShift_inl S hband] at hmem
      refine hmem.2 ⟨_, ?_, rfl⟩
      show collarProfile _ ≤ 5 / 16
      have h1 : 3 / 16 < bendRadius (squarePos q'.1) := hR
      have hb : squarePos q'.1 ∈ bendBand := hband
      rw [Manifold.halfLineCoord_mk_of_nonneg (inTime_nonneg (bendRadius_pos_of_mem hb)
        (by linarith [hb.2])), collarProfile_inTime (bendRadius_pos_of_mem hb)]
      linarith
  · have hxR : bendRadius (squarePos q.1) ≤ 1 / 16 := not_lt.1 fun h => hx ⟨h, q.2⟩
    set B : Set S.carrier := S.outCollar '' {p | Real.arctan (halfLineCoord p.1) ≤ Real.pi / 8}
    have hB : IsClosed B := by
      refine IsCompact.isClosed
        (IsCompact.image ?_ S.isLocalDiffeomorph_outCollar.contMDiff.continuous)
      simp only [arctan_le_iff_le_tan (a := Real.pi / 8) (by linarith) (by linarith)]
      exact isCompact_setOf_halfLineCoord_le _ _
    refine ⟨endPos ⁻¹' {z | bendRadius z < 1 / 8} ∩ range Sum.inr, Subtype.val ⁻¹' (univ ×ˢ Bᶜ),
      ((isOpen_lt continuous_bendRadius continuous_const).preimage continuous_endPos).inter
        isOpen_range_inr,
      (isOpen_univ.prod hB.isOpen_compl).preimage continuous_subtype_val,
      ⟨show bendRadius (squarePos q.1) < 1 / 8 by linarith, ⟨q, rfl⟩⟩, ⟨trivial, ?_⟩, ?_⟩
    · rintro ⟨p, hp, h⟩
      obtain ⟨q', hq', hR⟩ := exists_foldOut_eq_foldMid S h.symm
        (show Real.arctan (halfLineCoord p.1) < Real.pi / 4 by
          linarith [show Real.arctan (halfLineCoord p.1) ≤ Real.pi / 8 from hp])
      obtain ⟨hband, hval⟩ := (foldMid_eq_foldOut_iff S).1 hq'
      exact hy' (Sum.inr q') hband (Subtype.ext ((endShift_inr S hband).trans hval.symm))
    · rintro _ ⟨hR, q', rfl⟩ hband hmem
      rw [foldGluing_U] at hband
      rw [foldGluing_σ, mem_preimage, endShift_inr S hband] at hmem
      refine hmem.2 ⟨_, ?_, rfl⟩
      show Real.arctan _ ≤ Real.pi / 8
      have h1 : bendRadius (squarePos q'.1) < 1 / 8 := hR
      have hb : squarePos q'.1 ∈ bendBand := hband
      rw [Manifold.halfLineCoord_mk_of_nonneg (outTime_pos (bendRadius_pos_of_mem hb)
        (by linarith)).le, arctan_outTime (by linarith)]
      nlinarith

omit [Nonempty (M.carrier ⊕ N.carrier)] in
/-- A part of a square piece cut out by a closed condition inside its radii is compact. -/
theorem isCompact_preimage_radius {Y : ClosedOrientedManifold m}
    {U : TopologicalSpace.Opens (Icc (0 : ℝ) 1 × (BordismB.cylinder Y).carrier)} {C : Set ℝ}
    (hC : IsClosed C) (hU : ∀ q, bendRadius (squarePos q) ∈ C → q ∈ U) :
    IsCompact {q : U | bendRadius (squarePos q.1) ∈ C} := by
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  have h : (Subtype.val : U → _) '' {q : U | bendRadius (squarePos q.1) ∈ C} =
      {q | bendRadius (squarePos q) ∈ C} := by
    ext q
    exact ⟨fun ⟨q', h, e⟩ => e ▸ h, fun h => ⟨⟨q, hU q h⟩, h, rfl⟩⟩
  convert (hC.preimage (continuous_bendRadius.comp continuous_squarePos)).isCompact using 1
  exact h

/-- The space of a fold is compact. -/
instance : CompactSpace (FoldSpace S) := by
  have hπ := Real.pi_pos
  set A : Set S.carrier := S.inCollar '' {p | collarProfile (halfLineCoord p.1) < 5 / 16} ∪
    S.outCollar '' {p | Real.arctan (halfLineCoord p.1) < 3 * Real.pi / 16}
  have hA : IsOpen A := by
    refine ((S.isOpenEmbedding_inCollar.isOpenMap _ ?_)).union
      (S.isOpenEmbedding_outCollar.isOpenMap _ (isOpen_lt ((Real.continuous_arctan.comp
        Manifold.continuous_halfLineCoord).comp continuous_fst) continuous_const))
    have hc : ContinuousOn collarProfile (Ioi (-(1 / 2) : ℝ)) :=
      contDiffOn_collarProfile.continuousOn
    exact isOpen_lt ((hc.comp_continuous Manifold.continuous_halfLineCoord fun t =>
      show -(1 / 2 : ℝ) < halfLineCoord t by linarith [Manifold.halfLineCoord_nonneg t]).comp
        continuous_fst) continuous_const
  have hcore : ∀ p : Icc (0 : ℝ) 1 × S.carrier, p.2 ∉ A → p ∈ foldCore S := by
    rintro p hp (⟨p', h, e⟩ | ⟨p', h, e⟩)
    · exact hp (Or.inl ⟨p', show collarProfile _ < 5 / 16 by
        linarith [show collarProfile (halfLineCoord p'.1) ≤ 1 / 4 from h], e⟩)
    · exact hp (Or.inr ⟨p', show Real.arctan _ < 3 * Real.pi / 16 by
        linarith [show Real.arctan (halfLineCoord p'.1) ≤ Real.pi / 16 from h], e⟩)
  have h₂ : IsCompact {c : foldCore S | c.1.2 ∉ A} := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    have h : (Subtype.val : foldCore S → _) '' {c | c.1.2 ∉ A} = {p | p.2 ∉ A} := by
      ext p
      exact ⟨fun ⟨c, h, e⟩ => e ▸ h, fun h => ⟨⟨p, hcore p h⟩, h, rfl⟩⟩
    convert (hA.isClosed_compl.preimage continuous_snd).isCompact using 1
    · exact h
    · infer_instance
  have h₁ : IsCompact (Sum.inl '' {q : foldInEnd M | bendRadius (squarePos q.1) ∈ Ici (3 / 16)} ∪
      Sum.inr '' {q : foldOutEnd N | bendRadius (squarePos q.1) ∈ Iic (3 / 16)} :
      Set (FoldEnds M N)) :=
    ((isCompact_preimage_radius (C := Ici (3 / 16)) isClosed_Ici
      fun q (h : 3 / 16 ≤ bendRadius (squarePos q)) =>
      show 1 / 16 < bendRadius _ by linarith).image continuous_inl).union
      ((isCompact_preimage_radius (C := Iic (3 / 16)) isClosed_Iic
        fun q (h : bendRadius (squarePos q) ≤ 3 / 16) =>
        show bendRadius _ < 1 / 4 by linarith).image continuous_inr)
  refine (foldGluing S).compactSpace h₁ h₂ (fun x => ?_) (fun c => ?_)
  · rw [foldGluing_U, foldGluing_σ]
    rcases x with q | q
    · rcases le_or_gt (3 / 16) (bendRadius (squarePos q.1)) with h | h
      · exact Or.inl (Or.inl ⟨q, h, rfl⟩)
      have hb : squarePos q.1 ∈ bendBand := ⟨q.2, by linarith⟩
      refine Or.inr ⟨hb, ?_⟩
      show (endShift S (Sum.inl q)).1.2 ∉ A
      rw [endShift_inl S hb]
      rintro (⟨p, hp, e⟩ | ⟨p, -, e⟩)
      · rw [S.injective_inCollar e] at hp
        simp only [mem_ofPred_eq, Manifold.halfLineCoord_mk_of_nonneg
          (inTime_nonneg (bendRadius_pos_of_mem hb) (by linarith)),
          collarProfile_inTime (bendRadius_pos_of_mem hb)] at hp
        linarith
      · exact Set.disjoint_left.1 S.disjoint_range ⟨_, rfl⟩ ⟨p, e⟩
    · rcases le_or_gt (bendRadius (squarePos q.1)) (3 / 16) with h | h
      · exact Or.inl (Or.inr ⟨q, h, rfl⟩)
      have hb : squarePos q.1 ∈ bendBand := ⟨by linarith, q.2⟩
      refine Or.inr ⟨hb, ?_⟩
      show (endShift S (Sum.inr q)).1.2 ∉ A
      rw [endShift_inr S hb]
      rintro (⟨p, -, e⟩ | ⟨p, hp, e⟩)
      · exact Set.disjoint_left.1 S.disjoint_range ⟨p, e⟩ ⟨_, rfl⟩
      · rw [S.injective_outCollar e] at hp
        simp only [mem_ofPred_eq, Manifold.halfLineCoord_mk_of_nonneg
          (outTime_pos (bendRadius_pos_of_mem hb) (by linarith [q.2, hb.2])).le,
          arctan_outTime (show bendRadius (squarePos q.1) < 1 / 2 by linarith [hb.2])] at hp
        nlinarith
  · by_cases hc : c.1.2 ∈ A
    · refine Or.inr ?_
      have key : ∀ z ∈ endBand M N, endShift S z = c →
          c ∈ (foldGluing S).V ∧ (foldGluing S).τ c = z := by
        intro z hz hzc
        have hz' : z ∈ (foldGluing S).U := by rw [foldGluing_U]; exact hz
        have hσ : (foldGluing S).σ z = c := by rw [foldGluing_σ]; exact hzc
        rw [← hσ]
        exact ⟨(foldGluing S).σ_mem z hz', (foldGluing S).τ_σ z hz'⟩
      rcases hc with ⟨p, hp, e⟩ | ⟨p, hp, e⟩
      · have hp' : collarProfile (halfLineCoord p.1) < 5 / 16 := hp
        obtain ⟨q, hq, hR⟩ := exists_foldIn_eq_foldMid S e.symm (by linarith)
        obtain ⟨hband, hval⟩ := (foldMid_eq_foldIn_iff S).1 hq
        obtain ⟨hV, hτ⟩ := key (Sum.inl q) hband
          (Subtype.ext ((endShift_inl S hband).trans hval.symm))
        exact ⟨hV, hτ ▸ Or.inl ⟨q, show 3 / 16 ≤ bendRadius (squarePos q.1) by linarith, rfl⟩⟩
      · have hp' : Real.arctan (halfLineCoord p.1) < 3 * Real.pi / 16 := hp
        obtain ⟨q, hq, hR⟩ := exists_foldOut_eq_foldMid S e.symm (by linarith)
        obtain ⟨hband, hval⟩ := (foldMid_eq_foldOut_iff S).1 hq
        obtain ⟨hV, hτ⟩ := key (Sum.inr q) hband
          (Subtype.ext ((endShift_inr S hband).trans hval.symm))
        exact ⟨hV, hτ ▸ Or.inr ⟨q, show bendRadius (squarePos q.1) ≤ 3 / 16 by
          rw [hR, div_le_iff₀ hπ]; linarith, rfl⟩⟩
    · exact Or.inl hc

/-- The boundary of the space of a fold: the boundaries of the three pieces. -/
theorem boundary_foldSpace :
    ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary (FoldSpace S) =
      foldIn S '' ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary (foldInEnd M) ∪
        foldOut S '' ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary (foldOutEnd N) ∪
          foldMid S '' ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary (foldCore S) := by
  rw [OpenGluing.boundary_eq (isSmooth_foldGluing S) (by simp),
    ModelWithCorners.boundary_disjointUnion, image_union, image_image, image_image]
  rfl

end BordismPresentation.Fold
