/-
The pieces of a fold and the maps by which they are glued.
-/
import Canon.Bordism.Cylinder
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.BordismPresentation.Model.FoldExists.Bend
import Canon.Lemmas.BordismPresentation.Model.FoldExists.PlaneProduct
import Canon.Lemmas.Manifold.CircleExp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The pieces of a fold

For a bordism `S` from `M` to `N` the fold is glued from three pieces: the product of the segment
with the part of `S` away from its ends, and the parts of the products of the square with `M` and
with `N` outside, resp. inside, a U-turn around the middle of the upper edge.  On the band of
radii between `1/16` and `1/4` a point of either square piece becomes the point of the product
with the height of the U-turn and the collar coordinate of its radius.

## Main definitions

* `BordismPresentation.Fold.squarePos`, `BordismPresentation.Fold.squareBase`: the coordinates
  of the square pieces.
* `BordismPresentation.Fold.foldInEnd`, `BordismPresentation.Fold.foldOutEnd`,
  `BordismPresentation.Fold.foldCore`: the three pieces.
* `BordismPresentation.Fold.inShift`, `BordismPresentation.Fold.outShift`: the gluing maps.

## Main results

* `BordismPresentation.Fold.isLocalDiffeomorphAt_inShift`,
  `BordismPresentation.Fold.isLocalDiffeomorphAt_outShift`: on the band they are local
  diffeomorphisms; `injOn_inShift`, `injOn_outShift`: they are injective there.
-/

open Set Filter Topology Function BordismB
open Manifold (halfLineMk halfLineCoord)
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Fold

/-! ### The band of the U-turns -/

/-- The band of radii between `1/16` and `1/4`. -/
def bendBand : Set (ℝ × ℝ) := {z | 1 / 16 < bendRadius z ∧ bendRadius z < 1 / 4}

theorem isOpen_bendBand : IsOpen bendBand :=
  (isOpen_lt continuous_const continuous_bendRadius).inter
    (isOpen_lt continuous_bendRadius continuous_const)

theorem bendRadius_pos_of_mem {z : ℝ × ℝ} (hz : z ∈ bendBand) : 0 < bendRadius z := by
  linarith [hz.1]

theorem injOn_bendMap : InjOn bendMap bendBand := fun _ hz _ _ h =>
  bendMap_injective (bendRadius_pos_of_mem hz) hz.2 h

/-- The inverse of the U-turn coordinates on the band. -/
def bendInv : ℝ × ℝ → ℝ × ℝ := invFunOn bendMap bendBand

theorem bendInv_bendMap {z : ℝ × ℝ} (hz : z ∈ bendBand) : bendInv (bendMap z) = z :=
  injOn_bendMap.leftInvOn_invFunOn hz

/-- The U-turn coordinates map the band onto an open set with a smooth inverse. -/
theorem isOpen_image_bendMap :
    IsOpen (bendMap '' bendBand) ∧ ContDiffOn ℝ ∞ bendInv (bendMap '' bendBand) := by
  have key : ∀ z ∈ bendBand, bendMap '' bendBand ∈ 𝓝 (bendMap z) ∧
      ContDiffAt ℝ ∞ bendInv (bendMap z) := by
    intro z hz
    have hsmooth := contDiffAt_bendMap (bendRadius_pos_of_mem hz)
    let L := (LinearMap.equivOfDetNeZero (fderiv ℝ bendMap z).toLinearMap
      (det_fderiv_bendMap_pos (bendRadius_pos_of_mem hz) hz.2).ne').toContinuousLinearEquiv
    have hL : HasFDerivAt bendMap (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) z :=
      (hsmooth.differentiableAt (by simp)).hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun _ => rfl)
    set e := hsmooth.toOpenPartialHomeomorph bendMap hL (by simp)
    have hze : z ∈ e.source := hsmooth.mem_toOpenPartialHomeomorph_source hL (by simp)
    have hinv : ∀ᶠ y in 𝓝 (bendMap z), e.symm y ∈ bendBand ∧ bendMap (e.symm y) = y := by
      have h1 : ∀ᶠ y in 𝓝 (e z), e.symm y ∈ bendBand :=
        (e.continuousAt_symm (e.map_source hze)).eventually
          (by rw [e.left_inv hze]; exact isOpen_bendBand.mem_nhds hz)
      filter_upwards [h1, e.open_target.mem_nhds (e.map_source hze)] with y hy hy'
      exact ⟨hy, e.right_inv hy'⟩
    refine ⟨mem_of_superset hinv fun y hy => ⟨e.symm y, hy.1, hy.2⟩, ?_⟩
    have hes : ContDiffAt ℝ ∞ e.symm (bendMap z) := by
      refine e.contDiffAt_symm (f₀' := L) (e.map_source hze) ?_ ?_
      · show HasFDerivAt e (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (e.symm (e z))
        rw [e.left_inv hze]
        exact hL
      · show ContDiffAt ℝ ∞ e (e.symm (e z))
        rw [e.left_inv hze]
        exact hsmooth
    refine hes.congr_of_eventuallyEq ?_
    filter_upwards [hinv] with y hy
    rw [show bendInv y = bendInv (bendMap (e.symm y)) by rw [hy.2], bendInv_bendMap hy.1]
  refine ⟨isOpen_iff_mem_nhds.2 ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (key z hz).1
  · rintro _ ⟨z, hz, rfl⟩
    exact (key z hz).2.contDiffWithinAt

/-- A value of the coordinates with height in `[0, 1]` is taken in the square. -/
theorem bendInv_mem_square {y : ℝ × ℝ} (hy : y ∈ bendMap '' bendBand)
    (hs : y.1 ∈ Icc (0 : ℝ) 1) :
    bendInv y ∈ bendBand ∧ bendInv y ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
      bendMap (bendInv y) = y := by
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨z', hv, hR, hh⟩ := exists_bendMap_eq hs (bendRadius_pos_of_mem hz) hz.2
  have hzz' : z = z' := bendMap_injective (bendRadius_pos_of_mem hz) hz.2
    (Prod.ext hh.symm (by simp only [bendMap, hR]))
  subst hzz'
  rw [bendInv_bendMap hz]
  have hw := quarter_lt_of_bendRadius_lt hz.2
  exact ⟨hz, ⟨hv, by constructor <;> linarith [hw.1, hw.2]⟩, rfl⟩

/-! ### Time in the two collars -/

/-- The collar coordinate of a radius at the incoming end. -/
def inTime (z : ℝ × ℝ) : ℝ := collarProfileInv (1 / 2 - bendRadius z)

/-- The collar coordinate of a radius at the outgoing end. -/
def outTime (z : ℝ × ℝ) : ℝ := Real.tan (Real.pi * bendRadius z)

theorem collarProfile_inTime {z : ℝ × ℝ} (hz : 0 < bendRadius z) :
    collarProfile (inTime z) = 1 / 2 - bendRadius z :=
  collarProfile_collarProfileInv (by linarith)

theorem inTime_nonneg {z : ℝ × ℝ} (hz : 0 < bendRadius z) (hz' : bendRadius z ≤ 1 / 2) :
    0 ≤ inTime z :=
  collarProfileInv_nonneg (by linarith) (by linarith)

theorem arctan_outTime {z : ℝ × ℝ} (hz' : bendRadius z < 1 / 2) :
    Real.arctan (outTime z) = Real.pi * bendRadius z := by
  have hπ := Real.pi_pos
  exact Real.arctan_tan (by nlinarith [bendRadius_nonneg z]) (by nlinarith)

theorem outTime_pos {z : ℝ × ℝ} (hz : 0 < bendRadius z) (hz' : bendRadius z < 1 / 2) :
    0 < outTime z := by
  have hπ := Real.pi_pos
  exact Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by nlinarith)

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-! ### The pieces -/

/-- The position in the square of a point of the product of the square with `M`. -/
def squarePos (q : Icc (0 : ℝ) 1 × (BordismB.cylinder M).carrier) : ℝ × ℝ :=
  ((q.1 : ℝ), ((cylinderDiffeomorph M q.2).1 : ℝ))

/-- The point of `M` of a point of the product of the square with `M`. -/
def squareBase (q : Icc (0 : ℝ) 1 × (BordismB.cylinder M).carrier) : M.carrier :=
  (cylinderDiffeomorph M q.2).2

theorem continuous_squarePos : Continuous (squarePos (M := M)) :=
  (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp (continuous_fst.comp
      ((cylinderDiffeomorph M).continuous.comp continuous_snd)))

theorem squarePos_mem (q : Icc (0 : ℝ) 1 × (BordismB.cylinder M).carrier) :
    squarePos q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
  ⟨q.1.2, (cylinderDiffeomorph M q.2).1.2⟩

theorem square_ext {q q' : Icc (0 : ℝ) 1 × (BordismB.cylinder M).carrier}
    (h : squarePos q = squarePos q') (h' : squareBase q = squareBase q') : q = q' := by
  refine Prod.ext (Subtype.ext (congrArg Prod.fst h)) ((cylinderDiffeomorph M).injective ?_)
  exact Prod.ext (Subtype.ext (congrArg Prod.snd h)) h'

variable (M N) in
/-- The piece over the incoming end: the square outside the U-turn of radius `1/16`, times `M`. -/
def foldInEnd : TopologicalSpace.Opens (Icc (0 : ℝ) 1 × (BordismB.cylinder M).carrier) :=
  ⟨{q | 1 / 16 < bendRadius (squarePos q)},
    isOpen_lt continuous_const (continuous_bendRadius.comp continuous_squarePos)⟩

variable (N) in
/-- The piece over the outgoing end: the square inside the U-turn of radius `1/4`, times `N`. -/
def foldOutEnd : TopologicalSpace.Opens (Icc (0 : ℝ) 1 × (BordismB.cylinder N).carrier) :=
  ⟨{q | bendRadius (squarePos q) < 1 / 4},
    isOpen_lt (continuous_bendRadius.comp continuous_squarePos) continuous_const⟩

variable (S : BordismB M N)

/-- The part of the incoming collar which belongs to the square piece alone. -/
def inCap : Set S.carrier :=
  S.inCollar '' {p | collarProfile (halfLineCoord p.1) ≤ 1 / 4}

/-- The part of the outgoing collar which belongs to the square piece alone. -/
def outCap : Set S.carrier :=
  S.outCollar '' {p | Real.arctan (halfLineCoord p.1) ≤ Real.pi / 16}

/-- An initial part of the product of the half line with a compact space is compact. -/
theorem isCompact_setOf_halfLineCoord_le (X : Type) [TopologicalSpace X] [CompactSpace X] (a : ℝ) :
    IsCompact {p : EuclideanHalfSpace 1 × X | halfLineCoord p.1 ≤ a} := by
  have h : {p : EuclideanHalfSpace 1 × X | halfLineCoord p.1 ≤ a} =
      (halfLineMk '' Icc 0 a) ×ˢ univ := by
    ext p
    simp only [mem_ofPred_eq, mem_prod, mem_univ, and_true, mem_image]
    exact ⟨fun hp => ⟨halfLineCoord p.1, ⟨Manifold.halfLineCoord_nonneg p.1, hp⟩,
      Manifold.halfLineMk_coord p.1⟩, fun ⟨t, ht, h⟩ => by
        rw [← h, Manifold.halfLineCoord_mk_of_nonneg ht.1]; exact ht.2⟩
  rw [h]
  exact (isCompact_Icc.image Manifold.continuous_halfLineMk).prod isCompact_univ

theorem collarProfile_le_quarter_iff {t : ℝ} (ht : 0 ≤ t) :
    collarProfile t ≤ 1 / 4 ↔ t ≤ 1 / 2 := by
  rw [collarProfile, div_le_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

theorem arctan_le_iff_le_tan {t a : ℝ} (ha : -(Real.pi / 2) < a) (ha' : a < Real.pi / 2) :
    Real.arctan t ≤ a ↔ t ≤ Real.tan a := by
  conv_lhs => rw [← Real.arctan_tan ha ha']
  exact Real.arctan_strictMono.le_iff_le

theorem isClosed_inCap : IsClosed (inCap S) := by
  refine IsCompact.isClosed (IsCompact.image ?_ S.isLocalDiffeomorph_inCollar.contMDiff.continuous)
  simp only [collarProfile_le_quarter_iff (Manifold.halfLineCoord_nonneg _)]
  exact isCompact_setOf_halfLineCoord_le _ _

theorem isClosed_outCap : IsClosed (outCap S) := by
  refine IsCompact.isClosed (IsCompact.image ?_ S.isLocalDiffeomorph_outCollar.contMDiff.continuous)
  simp only [arctan_le_iff_le_tan (a := Real.pi / 16) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])]
  exact isCompact_setOf_halfLineCoord_le _ _

/-- The middle piece: the segment times the part of `S` outside the two caps. -/
def foldCore : TopologicalSpace.Opens (Icc (0 : ℝ) 1 × S.carrier) :=
  ⟨{q | q.2 ∉ inCap S ∪ outCap S},
    ((isClosed_inCap S).union (isClosed_outCap S)).isOpen_compl.preimage continuous_snd⟩

/-- The gluing map of the incoming end. -/
def inShift (q : Icc (0 : ℝ) 1 × (BordismB.cylinder M).carrier) : Icc (0 : ℝ) 1 × S.carrier :=
  (projIcc 0 1 zero_le_one (bendHeight (squarePos q)),
    S.inCollar (halfLineMk (inTime (squarePos q)), squareBase q))

/-- The gluing map of the outgoing end. -/
def outShift (q : Icc (0 : ℝ) 1 × (BordismB.cylinder N).carrier) : Icc (0 : ℝ) 1 × S.carrier :=
  (projIcc 0 1 zero_le_one (bendHeight (squarePos q)),
    S.outCollar (halfLineMk (outTime (squarePos q)), squareBase q))

theorem injOn_inShift : InjOn (inShift S) {q | squarePos q ∈ bendBand} := by
  intro q hq q' hq' h
  have h₁ := congrArg (fun a : Icc (0 : ℝ) 1 × S.carrier => (a.1 : ℝ)) h
  obtain ⟨h₂, h₃⟩ := Prod.ext_iff.1 (S.injective_inCollar (congrArg Prod.snd h))
  simp only [inShift, projIcc_of_mem _ (bendHeight_mem (squarePos_mem q).1.1 (squarePos_mem q).1.2),
    projIcc_of_mem _ (bendHeight_mem (squarePos_mem q').1.1 (squarePos_mem q').1.2)] at h₁
  have hR := congrArg (fun t => collarProfile (halfLineCoord t)) h₂
  simp only [Manifold.halfLineCoord_mk_of_nonneg (inTime_nonneg (bendRadius_pos_of_mem hq)
      (by linarith [hq.2])),
    Manifold.halfLineCoord_mk_of_nonneg (inTime_nonneg (bendRadius_pos_of_mem hq')
      (by linarith [hq'.2])), collarProfile_inTime (bendRadius_pos_of_mem hq),
    collarProfile_inTime (bendRadius_pos_of_mem hq')] at hR
  exact square_ext (injOn_bendMap hq hq' (Prod.ext h₁ hR)) h₃

theorem injOn_outShift : InjOn (outShift S) {q | squarePos q ∈ bendBand} := by
  intro q hq q' hq' h
  have h₁ := congrArg (fun a : Icc (0 : ℝ) 1 × S.carrier => (a.1 : ℝ)) h
  obtain ⟨h₂, h₃⟩ := Prod.ext_iff.1 (S.injective_outCollar (congrArg Prod.snd h))
  simp only [outShift,
    projIcc_of_mem _ (bendHeight_mem (squarePos_mem q).1.1 (squarePos_mem q).1.2),
    projIcc_of_mem _ (bendHeight_mem (squarePos_mem q').1.1 (squarePos_mem q').1.2)] at h₁
  have hR := congrArg (fun t => Real.arctan (halfLineCoord t)) h₂
  simp only [Manifold.halfLineCoord_mk_of_nonneg (outTime_pos (bendRadius_pos_of_mem hq)
      (by linarith [hq.2])).le,
    Manifold.halfLineCoord_mk_of_nonneg (outTime_pos (bendRadius_pos_of_mem hq')
      (by linarith [hq'.2])).le,
    arctan_outTime (show bendRadius (squarePos q) < 1 / 2 by linarith [hq.2]),
    arctan_outTime (show bendRadius (squarePos q') < 1 / 2 by linarith [hq'.2])] at hR
  have hR' := mul_left_cancel₀ Real.pi_ne_zero hR
  exact square_ext (injOn_bendMap hq hq' (Prod.ext h₁ (by simp only [bendMap, hR']))) h₃

/-- The segment has the standard real coordinate. -/
theorem isRealCoord_unit :
    Manifold.IsRealCoord (𝓡∂ 1) (Subtype.val : Icc (0 : ℝ) 1 → ℝ)
      (projIcc 0 1 zero_le_one) (Icc 0 1) :=
  Manifold.isRealCoord_Icc

/-- A map given by the U-turn coordinates and a change of the radial coordinate is a local
diffeomorphism on the band. -/
theorem isLocalDiffeomorphAt_shift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W]
    [ChartedSpace H W] {c : EuclideanHalfSpace 1 × M.carrier → W}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) I ∞ c) {g gi : ℝ → ℝ} {A B : Set ℝ}
    (hA : IsOpen A) (hB : IsOpen B) (hg : ContDiffOn ℝ ∞ g A) (hgi : ContDiffOn ℝ ∞ gi B)
    (hgA : ∀ r ∈ A, g r ∈ B ∧ 0 ≤ g r) (hgiB : ∀ t ∈ B, 0 ≤ t → gi t ∈ A)
    (hl : ∀ r ∈ A, gi (g r) = r) (hr : ∀ t ∈ B, 0 ≤ t → g (gi t) = t)
    {q : Icc (0 : ℝ) 1 × (BordismB.cylinder M).carrier} (hq : squarePos q ∈ bendBand)
    (hqA : 1 / 2 - bendRadius (squarePos q) ∈ A) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod I) ∞
      (fun p => (projIcc 0 1 zero_le_one (bendHeight (squarePos p)),
        c (halfLineMk (g (1 / 2 - bendRadius (squarePos p))), squareBase p))) q := by
  set U : Set (ℝ × ℝ) := bendBand ∩ bendMap ⁻¹' (univ ×ˢ A)
  set V : Set (ℝ × ℝ) := (univ ×ˢ B) ∩ (fun y => (y.1, gi y.2)) ⁻¹' (bendMap '' bendBand)
  have hcont : ContinuousOn bendMap bendBand := fun z hz =>
    (contDiffAt_bendMap (bendRadius_pos_of_mem hz)).continuousAt.continuousWithinAt
  have hsm : ContDiffOn ℝ ∞ bendMap bendBand := fun z hz =>
    (contDiffAt_bendMap (bendRadius_pos_of_mem hz)).contDiffWithinAt
  have hU : IsOpen U := hcont.isOpen_inter_preimage isOpen_bendBand (isOpen_univ.prod hA)
  have hgi' : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ => (y.1, gi y.2)) (univ ×ˢ B) :=
    contDiff_fst.contDiffOn.prodMk (hgi.comp contDiff_snd.contDiffOn fun y hy => hy.2)
  have hV : IsOpen V :=
    hgi'.continuousOn.isOpen_inter_preimage (isOpen_univ.prod hB) isOpen_image_bendMap.1
  have hφ : ContDiffOn ℝ ∞ (fun z => ((bendMap z).1, g (bendMap z).2)) U :=
    (contDiff_fst.comp_contDiffOn (hsm.mono inter_subset_left)).prodMk
      (hg.comp (contDiff_snd.comp_contDiffOn (hsm.mono inter_subset_left)) fun z hz => hz.2.2)
  have hψ : ContDiffOn ℝ ∞ (fun y => bendInv (y.1, gi y.2)) V :=
    isOpen_image_bendMap.2.comp (hgi'.mono inter_subset_left) fun y hy => hy.2
  have hplane := isRealCoord_unit.isLocalDiffeomorphAt_plane (I := 𝓡 m) (N := M.carrier)
    isRealCoord_unit isRealCoord_unit Manifold.isRealCoord_halfLine hU hV hφ hψ
    (fun z hz hzJ => ⟨⟨⟨trivial, (hgA _ hz.2.2).1⟩, by
        show ((bendMap z).1, gi (g (bendMap z).2)) ∈ bendMap '' bendBand
        rw [hl _ hz.2.2]
        exact ⟨z, hz.1, rfl⟩⟩, bendHeight_mem hzJ.1.1 hzJ.1.2, (hgA _ hz.2.2).2⟩)
    (fun y hy hyJ => by
      obtain ⟨h₁, h₂, h₃⟩ := bendInv_mem_square hy.2 hyJ.1
      refine ⟨⟨h₁, ?_⟩, h₂⟩
      show bendMap (bendInv (y.1, gi y.2)) ∈ univ ×ˢ A
      rw [h₃]
      exact ⟨trivial, hgiB _ hy.1.2 hyJ.2⟩)
    (fun z hz _ => by
      show bendInv ((bendMap z).1, gi (g (bendMap z).2)) = z
      rw [hl _ hz.2.2, Prod.mk.eta, bendInv_bendMap hz.1])
    (fun y hy hyJ => by
      show ((bendMap (bendInv (y.1, gi y.2))).1, g (bendMap (bendInv (y.1, gi y.2))).2) = y
      rw [(bendInv_mem_square hy.2 hyJ.1).2.2]
      exact Prod.ext rfl (hr _ hy.1.2 hyJ.2))
    (p := (q.1, cylinderDiffeomorph M q.2)) ⟨hq, trivial, hqA⟩
  exact IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod I) (Icc (0 : ℝ) 1 × W)
    (IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡 m))) _
      (IsLocalDiffeomorph.prodMap (Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).isLocalDiffeomorph
        (cylinderDiffeomorph M).isLocalDiffeomorph q) hplane)
    (IsLocalDiffeomorph.prodMap (Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).isLocalDiffeomorph
      hc _)

theorem isLocalDiffeomorphAt_inShift {q : Icc (0 : ℝ) 1 × (BordismB.cylinder M).carrier}
    (hq : squarePos q ∈ bendBand) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (inShift S) q :=
  isLocalDiffeomorphAt_shift S.isLocalDiffeomorph_inCollar (g := collarProfileInv)
    (gi := collarProfile) (A := Ioo 0 (1 / 2)) (B := Ioi 0) isOpen_Ioo isOpen_Ioi
    (contDiffOn_collarProfileInv.mono fun _ hr => hr.2)
    (contDiffOn_collarProfile.mono fun t (ht : 0 < t) => show -(1 / 2) < t by linarith)
    (fun r hr => ⟨show 0 < r / (1 - 2 * r) from div_pos hr.1 (by linarith [hr.2]),
      collarProfileInv_nonneg hr.1.le hr.2⟩)
    (fun t ht ht0 => ⟨div_pos ht (by linarith), collarProfile_lt_half ht0⟩)
    (fun r hr => collarProfile_collarProfileInv hr.2)
    (fun t ht _ => collarProfileInv_collarProfile (by linarith [show (0 : ℝ) < t from ht]))
    hq ⟨by linarith [hq.2], by linarith [hq.1]⟩

theorem isLocalDiffeomorphAt_outShift {q : Icc (0 : ℝ) 1 × (BordismB.cylinder N).carrier}
    (hq : squarePos q ∈ bendBand) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (outShift S) q := by
  have hπ := Real.pi_pos
  have h := isLocalDiffeomorphAt_shift S.isLocalDiffeomorph_outCollar
    (g := fun r => Real.tan (Real.pi * (1 / 2 - r)))
    (gi := fun t => 1 / 2 - Real.arctan t / Real.pi)
    (A := Ioo 0 (1 / 2)) (B := Ioi 0) isOpen_Ioo isOpen_Ioi
    (fun r hr => ((Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo
      ⟨by simp only [id]; nlinarith [hr.1, hr.2],
        by simp only [id]; nlinarith [hr.1, hr.2]⟩).ne').comp
      r
      ((contDiff_const.mul (contDiff_const.sub contDiff_id)).contDiffAt)).contDiffWithinAt)
    (contDiff_const.sub (Real.contDiff_arctan.div_const _)).contDiffOn
    (fun r hr => ?_) (fun t ht _ => ?_) (fun r hr => ?_) (fun t ht _ => ?_) hq
    ⟨by linarith [hq.2], by linarith [hq.1]⟩
  · have hfun : (fun p => (projIcc 0 1 zero_le_one (bendHeight (squarePos p)),
        S.outCollar (halfLineMk (Real.tan (Real.pi * (1 / 2 - (1 / 2 - bendRadius (squarePos p))))),
          squareBase p))) = outShift S := by
      funext p
      simp only [sub_sub_cancel]
      rfl
    exact hfun ▸ h
  · have h₁ := Real.tan_pos_of_pos_of_lt_pi_div_two (x := Real.pi * (1 / 2 - r))
      (by nlinarith [hr.2]) (by nlinarith [hr.1])
    exact ⟨h₁, h₁.le⟩
  · have h₁ : 0 < Real.arctan t := by
      rw [← Real.arctan_zero]
      exact Real.arctan_strictMono ht
    have h₂ := Real.arctan_lt_pi_div_two t
    have h₃ : Real.arctan t / Real.pi < 1 / 2 := by rw [div_lt_iff₀ hπ]; linarith
    exact ⟨by linarith, by linarith [div_pos h₁ hπ]⟩
  · show 1 / 2 - Real.arctan (Real.tan (Real.pi * (1 / 2 - r))) / Real.pi = r
    rw [Real.arctan_tan (by nlinarith [hr.2]) (by nlinarith [hr.1])]
    field_simp
    ring
  · show Real.tan (Real.pi * (1 / 2 - (1 / 2 - Real.arctan t / Real.pi))) = t
    rw [sub_sub_cancel, mul_div_cancel₀ _ hπ.ne', Real.tan_arctan]

end BordismPresentation.Fold
