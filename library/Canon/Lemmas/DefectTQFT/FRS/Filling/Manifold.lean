/-
Every double bounds a connecting manifold.
-/
import Canon.Bordism.Empty
import Canon.Lemmas.Bordism.GluingPlanar
import Canon.Lemmas.Bordism.Unoriented.TwoFaces
import Canon.Lemmas.DefectTQFT.FRS.Lift
import Canon.Lemmas.DefectTQFT.Manifold.CollarSign
import Canon.Lemmas.DefectTQFT.Manifold.RegionCollar
import Canon.Lemmas.DefectTQFT.Manifold.RegionLift
import Canon.Lemmas.Manifold.CollaredDomain
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.HalfSpaceProdReal
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.OpenGluing
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Pullback

/-!
# Connecting manifolds exist

The region `t² ≤ h` of `X × ℝ` is glued from its open part and a collar of the double.  Its
orientation is that of `X × ℝ`, for which the collar, entering the region, reverses the
orientation of the half line times the double.

## Main definitions

* `DefectTQFT.FRS.IsDoubling oX η S ι`: a closed surface embedded as the level `t² = η`.

## Main results

* `DefectTQFT.FRS.IsDoubling.exists_regionBordism`,
  `DefectTQFT.FRS.Double.exists_connectingManifold`
-/

open CategoryTheory MonoidalCategory Set Filter DGGPR Manifold
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- The closed oriented surface `S` is embedded by `ι` as the level `t² = η` in `X × ℝ`, for a
regular equation `η` of the boundary, oriented as `oX` above and oppositely below. -/
structure IsDoubling {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
    [IsManifold (𝓡∂ 2) ∞ X] (oX : Manifold.Orientation (𝓡∂ 2) X) (η : X → ℝ)
    (S : BordismB.ClosedOrientedManifold 2) (ι : C(S.carrier, X × ℝ)) : Prop where
  isBoundaryDefining : IsBoundaryDefining η
  contMDiff_incl : ContMDiff (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ ι
  injective_incl : Function.Injective ι
  injective_mfderiv_incl : ∀ s, Function.Injective (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ι s)
  range_incl : range ι = {p : X × ℝ | p.2 ^ 2 = η p.1}
  upper_orientation : ∀ s, 0 < (ι s).2 →
    S.orientation.PreservesAt oX (fun y => (ι y).1) s
  lower_orientation : ∀ s, (ι s).2 < 0 →
    S.orientation.PreservesAt (-oX) (fun y => (ι y).1) s

section Sheet

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X] [IsManifold (𝓡∂ 2) ∞ X]
  {oX : Manifold.Orientation (𝓡∂ 2) X} {η : X → ℝ}
  {S : BordismB.ClosedOrientedManifold 2} {ι : C(S.carrier, X × ℝ)}

omit [T2Space X] [CompactSpace X] in
/-- A collar of the level `t² = η` which enters the region reverses the product orientations over
a sheet which is oriented as `oX` if it is the upper one and oppositely if it is the lower. -/
theorem preservesAt_neg_collar_of_sheet (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ η)
    (hι : ContMDiff (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ ι) (hlevel : ∀ s, (ι s).2 ^ 2 = η (ι s).1)
    {c : EuclideanHalfSpace 1 × S.carrier → X × ℝ}
    (hc : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ c)
    (hc0 : ∀ y, c (halfLineMk 0, y) = ι y)
    (hrate : ∀ y, 0 < halfLineRate (I := 𝓡 2) (regionFun η ∘ c) (halfLineMk 0, y))
    {y : S.carrier} (hside : (0 < (ι y).2 ∧ S.orientation.PreservesAt oX (fun z => (ι z).1) y) ∨
      ((ι y).2 < 0 ∧ S.orientation.PreservesAt (-oX) (fun z => (ι z).1) y)) :
    (BordismB.halfLine.prod S.orientation).PreservesAt
      (-(oX.prod realLine)) c (halfLineMk 0, y) := by
  set J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)
  set t : ℝ := (ι y).2 with ht
  set x : X := (ι y).1
  have hy : t ≠ 0 := hside.elim (fun h => h.1.ne') fun h => h.1.ne
  let L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderiv ((𝓡∂ 1).prod (𝓡 2)) J c (halfLineMk 0, y)
  let di : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderiv (𝓡 2) J ι y
  let P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (ι z).1) y
  let dη : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) η x
  have hdi := (hι.mdifferentiableAt (by simp) (x := y)).hasMFDerivAt
  have hfst : HasMFDerivAt J (𝓡∂ 2) (Prod.fst : X × ℝ → X) (ι y)
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) :=
    hasMFDerivAt_fst (ι y)
  have hP : ∀ w, (di w).1 = P w := fun w =>
    (congrArg (fun T => T w) (hfst.comp y hdi).mfderiv).symm
  have hFd : HasMFDerivAt J 𝓘(ℝ, ℝ) (regionFun η) (ι y)
      (dη.comp (ContinuousLinearMap.fst ℝ _ ℝ) -
        (2 * t) • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) := by
    have h1 := (hs.mdifferentiableAt (by simp) (x := x)).hasMFDerivAt.comp (ι y) hfst
    have h2 : HasMFDerivAt J 𝓘(ℝ, ℝ) (Prod.snd : X × ℝ → ℝ) (ι y)
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) :=
      hasMFDerivAt_snd (ι y)
    refine (h1.sub (h2.mul h2)).congr_mfderiv ?_ |>.congr_of_eventuallyEq
      (Eventually.of_forall fun q => ?_)
    · refine ContinuousLinearMap.ext fun v => ?_
      show dη v.1 - (t • v.2 + t • v.2) = dη v.1 - (2 * t) • v.2
      simp only [smul_eq_mul]
      ring
    · show η q.1 - q.2 ^ 2 = η q.1 - q.2 * q.2
      rw [pow_two]
  -- on the double the height is the square of `t`
  have hτ : ∀ w, (di w).2 = dη (P w) / (2 * t) := fun w => by
    have h1 := (hFd.comp y hdi).mfderiv
    rw [show regionFun η ∘ ι = fun _ => (0 : ℝ) from funext fun z => by
      simp [regionFun, hlevel z], mfderiv_const] at h1
    have h2 : (0 : ℝ) = dη (di w).1 - (2 * t) * (di w).2 := congrArg (fun T => T w) h1
    rw [hP] at h2
    field_simp
    linarith
  have hLw : ∀ w, L (0, w) = di w := fun w => by
    refine (mfderiv_prod_eq_add_apply (p := (halfLineMk 0, y))
      (v := ((0, w) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)))
      (hc.mdifferentiableAt (by simp))).trans ?_
    rw [show (fun z => c (halfLineMk 0, z)) = ι from funext hc0]
    exact (congrArg (· + _) (map_zero _)).trans (zero_add _)
  have hrate' : 0 < dη (L (EuclideanSpace.single 0 1, 0)).1 -
      (2 * t) * (L (EuclideanSpace.single 0 1, 0)).2 := by
    have h1 : HasMFDerivAt J 𝓘(ℝ, ℝ) (regionFun η) (c (halfLineMk 0, y)) _ :=
      (hc0 y).symm ▸ hFd
    have h2 := hrate y
    unfold halfLineRate at h2
    rw [(h1.comp _ (hc.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv] at h2
    exact h2
  set ℓ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := ((2 * t)⁻¹ • dη).toLinearMap with hℓ
  have hw : ∀ w, L (0, w) = (P w, ℓ (P w)) := fun w => by
    rw [hLw]
    refine Prod.ext (hP w) ?_
    rw [hτ, div_eq_inv_mul]
    rfl
  -- the two sides of the sheet
  have hκ : (L (EuclideanSpace.single 0 1, 0)).2 - ℓ (L (EuclideanSpace.single 0 1, 0)).1 =
      -(dη (L (EuclideanSpace.single 0 1, 0)).1 -
        (2 * t) * (L (EuclideanSpace.single 0 1, 0)).2) / (2 * t) := by
    show _ - (2 * t)⁻¹ * dη _ = _
    field_simp
    ring
  show CarriesOrientation (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))
    (E' := EuclideanSpace ℝ (Fin 2) × ℝ) _
    ((-(oX.prod realLine)).toFun (c (halfLineMk 0, y))) L
  rw [hc0]
  rcases hside with ⟨hgt, hpos⟩ | ⟨hlt, hneg⟩
  rotate_left
  · rw [← Orientation.neg_prod, Orientation.prod_toFun]
    refine carriesOrientation_collar hneg ℓ hw rfl (Or.inr ⟨?_, rfl⟩)
    rw [hκ]
    exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  · rw [← Orientation.prod_neg, Orientation.prod_toFun]
    refine carriesOrientation_collar hpos ℓ hw rfl (Or.inl ⟨?_, rfl⟩)
    rw [hκ]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)

end Sheet

namespace IsDoubling

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X] [IsManifold (𝓡∂ 2) ∞ X]
  {oX : Manifold.Orientation (𝓡∂ 2) X} {η : X → ℝ}
  {S : BordismB.ClosedOrientedManifold 2} {ι : C(S.carrier, X × ℝ)} (D : IsDoubling oX η S ι)
include D

omit [T2Space X] [CompactSpace X] in
/-- The points of the double are on the level `t² = h`. -/
theorem incl_level (s : S.carrier) : (ι s).2 ^ 2 = η (ι s).1 :=
  (D.range_incl ▸ mem_range_self s : ι s ∈ {p : X × ℝ | p.2 ^ 2 = η p.1})

/-- The open part of the connecting region. -/
def openRegion : TopologicalSpace.Opens (X × ℝ) :=
  ⟨{q | 0 < regionFun η q},
    isOpen_lt continuous_const (contMDiff_regionFun D.isBoundaryDefining.contMDiff).continuous⟩

omit [T2Space X] [CompactSpace X] in
/-- Over a sheet the collar reverses the product orientations. -/
theorem preservesAt_neg_collar
    {c : EuclideanHalfSpace 1 × S.carrier → X × ℝ}
    (hc : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ c)
    (hc0 : ∀ y, c (halfLineMk 0, y) = ι y)
    (hrate : ∀ y, 0 < halfLineRate (I := 𝓡 2) (regionFun η ∘ c) (halfLineMk 0, y))
    {y : S.carrier} (hy : (ι y).2 ≠ 0) :
    (BordismB.halfLine.prod S.orientation).PreservesAt
      (-(oX.prod realLine)) c (halfLineMk 0, y) :=
  preservesAt_neg_collar_of_sheet D.isBoundaryDefining.contMDiff D.contMDiff_incl D.incl_level
    hc hc0 hrate ((lt_or_gt_of_ne hy).elim (fun h => Or.inr ⟨h, D.lower_orientation y h⟩)
      fun h => Or.inl ⟨h, D.upper_orientation y h⟩)

omit [CompactSpace X] in
/-- A neighbourhood of the double lies, within the region, in the first unit of the collar. -/
theorem exists_isOpen_collar
    {c : EuclideanHalfSpace 1 × S.carrier → X × ℝ}
    (hc : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ c)
    (hbij : ∀ p, Function.Bijective
      (mfderiv ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c p))
    (hc0 : ∀ y, c (halfLineMk 0, y) = ι y) (hnn : ∀ p, 0 ≤ regionFun η (c p))
    (hrate : ∀ y, 0 < halfLineRate (I := 𝓡 2) (regionFun η ∘ c) (halfLineMk 0, y)) :
    ∃ O : Set (X × ℝ), IsOpen O ∧ range ι ⊆ O ∧
      O ∩ {q | 0 ≤ regionFun η q} ⊆ c '' {p | halfLineCoord p.1 < 1} := by
  set T := c '' {p | halfLineCoord p.1 < 1}
  refine ⟨interior (T ∪ {q | 0 ≤ regionFun η q}ᶜ), isOpen_interior, ?_, fun q hq => ?_⟩
  · rintro _ ⟨y, rfl⟩
    have hbot : ∀ z, regionFun η (c (halfLineMk 0, z)) = 0 := fun z => by
      rw [hc0, regionFun, D.incl_level, sub_self]
    have hV : {p : EuclideanHalfSpace 1 × S.carrier | halfLineCoord p.1 < 1} ∈
        𝓝 (halfLineMk 0, y) :=
      (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const).mem_nhds
        (show halfLineCoord (halfLineMk 0) < 1 by simp)
    have h1 := image_mem_nhdsWithin_region D.isBoundaryDefining.contMDiff hc hbot hnn hrate y
      (hbij _) hV
    rw [hc0] at h1
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [mem_nhdsWithin_iff_eventually.1 h1] with q hq
    exact or_iff_not_imp_right.2 fun h => hq (not_not.1 h)
  · exact (interior_subset hq.1).resolve_right fun h => h hq.2

omit [T2Space X] in
/-- The part of the region outside an open set which contains the double is compact in the open
part. -/
theorem isCompact_openRegion_diff {O : Set (X × ℝ)} (hO : IsOpen O)
    (hsub : range ι ⊆ O) : IsCompact {q : D.openRegion | (q : X × ℝ) ∉ O} := by
  obtain ⟨B, hB⟩ := (isCompact_univ.image D.isBoundaryDefining.contMDiff.continuous).bddAbove
  have hcl : IsClosed ({q : X × ℝ | 0 ≤ regionFun η q} \ O) :=
    (isClosed_le continuous_const
      (contMDiff_regionFun D.isBoundaryDefining.contMDiff).continuous).sdiff hO
  have hK : IsCompact ({q : X × ℝ | 0 ≤ regionFun η q} \ O) := by
    refine ((isCompact_univ (X := X)).prod
      (isCompact_Icc (a := -(B + 1)) (b := B + 1))).of_isClosed_subset hcl fun q hq =>
        ⟨trivial, ?_⟩
    have h1 : q.2 ^ 2 ≤ η q.1 := sub_nonneg.1 hq.1
    have h2 : η q.1 ≤ B := hB (mem_image_of_mem _ (mem_univ q.1))
    constructor <;> nlinarith
  have hpos : {q : X × ℝ | 0 ≤ regionFun η q} \ O ⊆ D.openRegion := fun q hq => by
    refine lt_of_le_of_ne (show 0 ≤ regionFun η q from hq.1) fun h => hq.2 (hsub ?_)
    rw [D.range_incl]
    exact (sub_eq_zero.1 h.symm).symm
  rw [Subtype.isCompact_iff]
  convert hK using 1
  ext q
  exact ⟨fun ⟨z, hz, hzq⟩ => hzq ▸ ⟨(show 0 < regionFun η z.1 from z.2).le, hz⟩,
    fun h => ⟨⟨q, hpos h⟩, h.2, rfl⟩⟩

omit [T2Space X] [CompactSpace X] in
/-- The collar reverses the product orientations everywhere. -/
theorem preservesAt_neg_collar_all
    {c : EuclideanHalfSpace 1 × S.carrier → X × ℝ}
    (hc : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ c)
    (hbij : ∀ p, Function.Bijective
      (mfderiv ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c p))
    (hc0 : ∀ y, c (halfLineMk 0, y) = ι y)
    (hrate : ∀ y, 0 < halfLineRate (I := 𝓡 2) (regionFun η ∘ c) (halfLineMk 0, y))
    (p : EuclideanHalfSpace 1 × S.carrier) :
    (BordismB.halfLine.prod S.orientation).PreservesAt
      (-(oX.prod realLine)) c p := by
  have hbottom : (BordismB.halfLine.prod S.orientation).PreservesAt
      (-(oX.prod realLine)) c (halfLineMk 0, p.2) := by
    refine Orientation.preservesAt_of_mem_closure ((hc _).of_le (by simp)) (hbij _) ?_
    refine map_mem_closure (f := fun y => (halfLineMk 0, y)) (by fun_prop)
      (HalfSpace.dense_setOf_snd_ne_zero D.isBoundaryDefining.contMDiff
        (fun y => (D.isBoundaryDefining.eq_zero_iff y).1) D.isBoundaryDefining.mfderiv_ne_zero
        D.contMDiff_incl D.injective_mfderiv_incl D.incl_level p.2)
      fun y hy => D.preservesAt_neg_collar hc hc0 hrate hy
  have hU : IsPreconnected ((fun t => (halfLineMk t, p.2)) '' Ici (0 : ℝ)) :=
    isPreconnected_Ici.image _ (continuous_halfLineMk.prodMk continuous_const).continuousOn
  exact hbottom.of_isPreconnected hU (fun x _ => (hc x).of_le (by simp)) (fun x _ => hbij x)
    ⟨0, self_mem_Ici, rfl⟩ ⟨halfLineCoord p.1, halfLineCoord_nonneg _, by simp⟩

/-- A collar of the double in the region is, through the embedding, the outgoing collar of a
connecting manifold, glued from the collar and the open part of the region. -/
theorem exists_connectingManifold_of_collar {c : EuclideanHalfSpace 1 × S.carrier → X × ℝ}
    (hc : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ c) (hcinj : Function.Injective c)
    (hcbij : ∀ p, Function.Bijective
      (mfderiv ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c p))
    (hc0 : ∀ y, c (halfLineMk 0, y) = ι y)
    (hcpos : ∀ p, 0 < halfLineCoord p.1 → 0 < regionFun η (c p))
    (hrate : ∀ y, 0 < halfLineRate (I := 𝓡 2) (regionFun η ∘ c) (halfLineMk 0, y)) :
    ∃ (W : BordismB (BordismB.ClosedOrientedManifold.empty 2) S)
      (e : W.carrier → X × ℝ), ContMDiff (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ e ∧
        Function.Injective e ∧ W.orientation.Preserves (oX.prod realLine) e ∧
        range e = {p : X × ℝ | p.2 ^ 2 ≤ η p.1} ∧ (∀ s, e (W.outEnd s) = ι s) ∧
        ∀ p, e (W.outCollar p) = c p := by
  obtain hS | hS := isEmpty_or_nonempty S.carrier
  · have : IsEmpty X := ⟨fun x => by
      obtain ⟨s, -⟩ : (x, Real.sqrt (η x)) ∈ range ι := by
        rw [D.range_incl]
        exact Real.sq_sqrt (D.isBoundaryDefining.nonneg x)
      exact hS.elim s⟩
    let _ : ChartedSpace (EuclideanHalfSpace (2 + 1)) Empty := ChartedSpace.empty _ _
    exact ⟨{ carrier := Empty
             orientation := Orientation.ofIsEmpty
             inCollar := isEmptyElim
             outCollar := isEmptyElim
             isLocalDiffeomorph_inCollar := fun p => isEmptyElim p
             injective_inCollar := fun p => isEmptyElim p
             preserves_inCollar := fun p => isEmptyElim p
             isLocalDiffeomorph_outCollar := fun p => isEmptyElim p
             injective_outCollar := fun p => isEmptyElim p
             reverses_outCollar := fun p => isEmptyElim p
             disjoint_range := by simp [range_eq_empty]
             boundary_eq := ext fun z => Empty.elim z },
      fun z => Empty.elim z, fun z => Empty.elim z, fun z => Empty.elim z,
      fun z => Empty.elim z, Subsingleton.elim _ _, fun s => isEmptyElim s, fun p => isEmptyElim p⟩
  let Cyl := ProdOverHalfSpace 2 (EuclideanHalfSpace 1 × S.carrier)
  let toC := ProdOverHalfSpace.diffeomorph 2
    (EuclideanHalfSpace 1 × S.carrier) ∞
  let toR := HalfSpaceProdRealOverHalfSpace.diffeomorph (finSumFinEquiv (m := 2) (n := 1)) rfl
    D.openRegion ∞
  let Reg := HalfSpaceProdRealOverHalfSpace (finSumFinEquiv (m := 2) (n := 1)) rfl D.openRegion
  have : IsManifold (𝓡∂ (2 + 1)) ∞ Reg :=
    HalfSpaceProdRealOverHalfSpace.instIsManifold (finSumFinEquiv (m := 2) (n := 1)) rfl _
  have hbot : ∀ p : EuclideanHalfSpace 1 × S.carrier,
      halfLineCoord p.1 = 0 → p = (halfLineMk 0, p.2) := fun p hp =>
    Prod.ext (halfLine_ext (by simp [hp])) rfl
  have hpos_iff : ∀ p, 0 < regionFun η (c p) → 0 < halfLineCoord p.1 := fun p hp => by
    refine (halfLineCoord_nonneg p.1).lt_of_ne fun h => hp.ne' ?_
    rw [hbot p h.symm, hc0, regionFun, D.incl_level, sub_self]
  have hnn : ∀ p, 0 ≤ regionFun η (c p) := fun p => by
    rcases (halfLineCoord_nonneg p.1).eq_or_lt with h | h
    · rw [hbot p h.symm, hc0, regionFun, D.incl_level, sub_self]
    · exact (hcpos p h).le
  let g : EuclideanHalfSpace 1 × S.carrier → D.openRegion := fun p =>
    if h : 0 < regionFun η (c p) then ⟨c p, h⟩
    else ⟨c (halfLineMk 1, p.2), hcpos _ (by simp)⟩
  let σ : Cyl → Reg := fun z => toR (g (toC.symm z))
  let U : TopologicalSpace.Opens Cyl := ⟨{z | 0 < halfLineCoord (toC.symm z).1},
    isOpen_lt continuous_const
      (continuous_halfLineCoord.comp (continuous_fst.comp toC.symm.continuous))⟩
  let j : Reg → X × ℝ := fun q => (toR.symm q).1
  have hjinj : Function.Injective j := Subtype.val_injective.comp toR.symm.injective
  have hjloc : ∀ q, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ j q := fun q =>
    (toR.symm.isLocalDiffeomorph q).comp _ _ (isLocalDiffeomorph_subtype_val _ _)
  have hjσ : ∀ z ∈ U, j (σ z) = c (toC.symm z) := fun z hz => by
    simp only [j, σ, g, Diffeomorph.symm_apply_apply, dif_pos (hcpos _ hz)]
  let i : Cyl → X × ℝ := c ∘ toC.symm
  have hi : ContMDiff (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ i := hc.comp toC.symm.contMDiff
  have hibij : ∀ z, Function.Bijective
      (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) i z) := fun z => by
    rw [mfderiv_comp z (hc.mdifferentiableAt (by simp)) (toC.symm.mdifferentiable (by simp) z),
      ContinuousLinearMap.coe_comp]
    exact (hcbij _).comp (toC.symm.mfderivToContinuousLinearEquiv (by simp) z).bijective
  have hσ : ∀ z ∈ U, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ σ z := fun z hz => by
    refine isLocalDiffeomorphAt_of_comp_left hjinj (hjloc _)
      (isLocalDiffeomorphAt_congr_of_eventuallyEq (f := i)
        (isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) ?_
          (Eventually.of_forall fun y => hi y) (hibij z))
        ((U.isOpen.eventually_mem hz).mono fun y hy => (hjσ y hy).symm))
    show (𝓡∂ (2 + 1)).IsInteriorPoint z
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    intro hb
    have h1 : toC.symm z ∈ ((𝓡∂ 1).prod (𝓡 2)).boundary _ :=
      toC.symm.image_boundary (by simp) ▸ mem_image_of_mem _ hb
    rw [mem_boundary_halfLine_prod_iff, ModelWithCorners.Boundaryless.boundary_eq_empty] at h1
    exact (hz : 0 < halfLineCoord (toC.symm z).1).ne' (h1.resolve_right fun h => h)
  obtain ⟨Gl, hGU, -, hGσ, hG⟩ := OpenGluing.exists_of_isLocalDiffeomorphAt U σ
    (fun z hz z' hz' h => toC.symm.injective
      (hcinj ((hjσ z hz).symm.trans ((congrArg j h).trans (hjσ z' hz'))))) hσ
  have : IsManifold (𝓡∂ (2 + 1)) ∞ Gl.Space := OpenGluing.isManifold hG
  let e : Gl.Space → X × ℝ := fun z => Sum.elim i (fun y => j y.1) z.val
  have hel : ∀ x, e (Gl.inl x) = i x := fun x => rfl
  have her : ∀ y, e (Gl.inr y) = j y := fun y => by
    by_cases hy : y ∈ Gl.V
    · rw [Gl.inr_of_mem hy, hel]
      have h1 : Gl.τ y ∈ U := hGU ▸ Gl.τ_mem y hy
      exact ((hjσ _ h1).symm.trans (congrArg j (hGσ ▸ Gl.σ_τ y hy : σ (Gl.τ y) = y)))
    · rw [Gl.inr_of_notMem hy]
      rfl
  have heinj : Function.Injective e := by
    have key : ∀ x y, y ∉ Gl.V → i x ≠ j y := fun x y hy h => hy <| by
      have hx : x ∈ U :=
        hpos_iff _ (by rw [show c (toC.symm x) = j y from h]; exact (toR.symm y).2)
      have h2 : σ x = y := hjinj ((hjσ x hx).trans h)
      exact h2 ▸ hGσ ▸ Gl.σ_mem x (hGU.symm ▸ hx)
    rintro ⟨x | y⟩ ⟨x' | y'⟩ h
    · exact congrArg _ (congrArg Sum.inl (toC.symm.injective (hcinj h)))
    · exact (key x y'.1 y'.2 h).elim
    · exact (key x' y.1 y.2 h.symm).elim
    · exact congrArg _ (congrArg Sum.inr (Subtype.ext (hjinj h)))
  have hlocal : ∀ z, ContMDiffAt (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ e z ∧
      Function.Bijective (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e z) := fun z => by
    obtain ⟨x | y, rfl⟩ := Gl.surjective_proj z
    · show ContMDiffAt _ _ ∞ e (Gl.inl x) ∧ Function.Bijective (mfderiv _ _ e (Gl.inl x))
      have hs : ContMDiffAt (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ e (Gl.inl x) :=
        contMDiffAt_of_comp_isLocalDiffeomorphAt (Gl.isLocalDiffeomorphAt_inl hG x) (hi x)
      exact ⟨hs, bijective_mfderiv_of_comp_isLocalDiffeomorphAt
        (Gl.isLocalDiffeomorphAt_inl hG x) (by simp) (hs.mdifferentiableAt (by simp)) (hibij x)⟩
    · show ContMDiffAt _ _ ∞ e (Gl.inr y) ∧ Function.Bijective (mfderiv _ _ e (Gl.inr y))
      have her' : e ∘ Gl.inr = j := funext her
      have hs : ContMDiffAt (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ e (Gl.inr y) :=
        contMDiffAt_of_comp_isLocalDiffeomorphAt (Gl.isLocalDiffeomorphAt_inr hG y)
          (her' ▸ (hjloc y).contMDiffAt)
      refine ⟨hs, bijective_mfderiv_of_comp_isLocalDiffeomorphAt
        (Gl.isLocalDiffeomorphAt_inr hG y) (by simp) (hs.mdifferentiableAt (by simp)) ?_⟩
      rw [her']
      exact ((hjloc y).mfderivToContinuousLinearEquiv (by simp)).bijective
  have he : ContMDiff (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ e := fun z => (hlocal z).1
  have : T2Space Gl.Space := .of_injective_continuous heinj he.continuous
  obtain ⟨O, hO, hOsub, hOc⟩ := D.exists_isOpen_collar hc hcbij hc0 hnn hrate
  have : CompactSpace Gl.Space := by
    refine Gl.compactSpace (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image
      continuous_halfLineMk).prod isCompact_univ |>.image toC.continuous)
      ((D.isCompact_openRegion_diff hO hOsub).image toR.continuous) (fun x => ?_) fun y => ?_
    · rcases le_or_gt (halfLineCoord (toC.symm x).1) 1 with h | h
      · exact Or.inl ⟨toC.symm x, ⟨⟨_, ⟨halfLineCoord_nonneg _, h⟩, halfLineMk_coord _⟩,
          mem_univ _⟩, toC.apply_symm_apply x⟩
      · have hx : x ∈ U := zero_lt_one.trans h
        refine Or.inr ⟨hGU.symm ▸ hx, toR.symm (σ x), fun hxO => ?_,
          hGσ.symm ▸ toR.apply_symm_apply _⟩
        rw [show ((toR.symm (σ x) : D.openRegion) : X × ℝ) = _ from hjσ x hx] at hxO
        obtain ⟨p, hp, hpx⟩ := hOc ⟨hxO, hnn _⟩
        exact h.not_gt (hcinj hpx ▸ hp)
    · by_cases hy : j y ∈ O
      · obtain ⟨p, hp, hpy⟩ := hOc ⟨hy,
          (show 0 < regionFun η (j y) from (toR.symm y).2).le⟩
        have hu : toC p ∈ U := by
          show 0 < halfLineCoord (toC.symm (toC p)).1
          rw [toC.symm_apply_apply]
          exact hpos_iff p (hpy ▸ (toR.symm y).2)
        have h2 : σ (toC p) = y := hjinj ((hjσ _ hu).trans (by simpa using hpy))
        have h3 : y ∈ Gl.V := h2 ▸ hGσ ▸ Gl.σ_mem _ (hGU.symm ▸ hu)
        refine Or.inr ⟨h3, ?_⟩
        rw [← h2, ← hGσ, Gl.τ_σ _ (hGU.symm ▸ hu)]
        exact mem_image_of_mem _ ⟨⟨_, ⟨halfLineCoord_nonneg _, hp.le⟩, halfLineMk_coord _⟩,
          mem_univ _⟩
      · exact Or.inl ⟨toR.symm y, hy, toR.apply_symm_apply y⟩
  let o := (oX.prod realLine).comap e (he.of_le (by simp)) fun z => (hlocal z).2
  have ho := Orientation.preserves_comap (oX.prod realLine) e (he.of_le (by simp))
    fun z => (hlocal z).2
  have hout : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ (Gl.inl ∘ toC) :=
    (OpenGluing.contMDiff_inl hG).comp toC.contMDiff
  have heout : e ∘ (Gl.inl ∘ toC) = c := funext fun p => by simp [Function.comp_def, hel, i]
  let W : BordismB (BordismB.ClosedOrientedManifold.empty 2) S :=
    { carrier := Gl.Space
      orientation := o
      inCollar := isEmptyElim
      outCollar := Gl.inl ∘ toC
      isLocalDiffeomorph_inCollar := fun p => isEmptyElim p
      injective_inCollar := fun p => isEmptyElim p
      preserves_inCollar := fun p => isEmptyElim p
      isLocalDiffeomorph_outCollar := fun p =>
        (toC.isLocalDiffeomorph p).comp _ _ (Gl.isLocalDiffeomorphAt_inl hG _)
      injective_outCollar := Gl.inl_injective.comp toC.injective
      reverses_outCollar := fun p => Orientation.PreservesAt.of_comp_left (g := e)
        (Orientation.preservesAt_neg_neg_iff.2 (ho _))
        (heout.symm ▸ D.preservesAt_neg_collar_all hc hcbij hc0 hrate p)
        (he.mdifferentiableAt (by simp)) (hout.mdifferentiableAt (by simp))
      disjoint_range := by simp [range_eq_empty]
      boundary_eq := by
        have h1 : ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary D.openRegion = ∅ := eq_empty_of_forall_notMem
          fun q hq => by
            rw [ModelWithCorners.boundary_open, mem_preimage,
              ModelWithCorners.boundary_of_boundaryless_right] at hq
            have h2 : η q.1.1 = 0 :=
              (D.isBoundaryDefining.eq_zero_iff _).2 hq.1
            have h3 : 0 < regionFun η q.1 := q.2
            rw [regionFun, h2] at h3
            nlinarith
        have hR : (𝓡∂ (2 + 1)).boundary Reg = ∅ :=
          (toR.image_boundary (by simp)).symm.trans (by rw [h1, image_empty])
        have hC : (𝓡∂ (2 + 1)).boundary Cyl = toC '' {p | p.1.1 0 = 0} := by
          refine (toC.image_boundary (by simp)).symm.trans (congrArg (toC '' ·) ?_)
          ext p
          rw [mem_boundary_halfLine_prod_iff, ModelWithCorners.Boundaryless.boundary_eq_empty]
          exact or_iff_left fun h => h
        rw [OpenGluing.boundary_eq hG (by simp), hR, hC, image_empty, union_empty, image_image,
          eq_empty_of_forall_notMem (s := isEmptyElim '' _) fun _ ⟨p, _, _⟩ => isEmptyElim p.2,
          empty_union]
        rfl }
  refine ⟨W, e, he, heinj, ho, ?_, fun s => ?_, fun p => congrFun heout p⟩
  · refine Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨z, rfl⟩
      obtain ⟨x | y, rfl⟩ := Gl.surjective_proj z
      · exact sub_nonneg.1 (hnn (toC.symm x))
      · show (e (Gl.inr y)).2 ^ 2 ≤ η (e (Gl.inr y)).1
        rw [her]
        exact sub_nonneg.1 (toR.symm y).2.le
    · rcases (show q.2 ^ 2 ≤ η q.1 from hq).eq_or_lt with h | h
      · obtain ⟨s, rfl⟩ : q ∈ range ι := D.range_incl ▸ h
        exact ⟨Gl.inl (toC (halfLineMk 0, s)), by simp [hel, i, hc0]⟩
      · exact ⟨Gl.inr (toR ⟨q, sub_pos.2 h⟩), by simp [her, j]⟩
  · show e (Gl.inl (toC (_, s))) = _
    rw [← hc0]
    simp only [hel, i, Function.comp_apply, Diffeomorph.symm_apply_apply]

/-- **Connecting manifolds exist**: every doubling bounds the region between its sheets. -/
theorem exists_regionBordism :
    ∃ (W : BordismB (BordismB.ClosedOrientedManifold.empty 2) S)
      (e : W.carrier → X × ℝ), ContMDiff (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ e ∧
        Function.Injective e ∧ W.orientation.Preserves (oX.prod realLine) e ∧
        range e = {p : X × ℝ | p.2 ^ 2 ≤ η p.1} ∧ ∀ s, e (W.outEnd s) = ι s := by
  obtain ⟨c, hc, hcinj, hcbij, hc0, hcpos, hrate⟩ := exists_regionCollar
    D.isBoundaryDefining.contMDiff D.isBoundaryDefining.nonneg D.isBoundaryDefining.eq_zero_iff
    D.isBoundaryDefining.mfderiv_ne_zero D.contMDiff_incl D.injective_incl
    D.injective_mfderiv_incl D.incl_level
  obtain ⟨W, e, he, hinj, ho, hr, hout, -⟩ :=
    D.exists_connectingManifold_of_collar hc hcinj hcbij hc0 hcpos hrate
  exact ⟨W, e, he, hinj, ho, hr, hout⟩

end IsDoubling

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} (D : Double X)

/-- A double is a doubling of its world sheet. -/
theorem Double.isDoubling :
    IsDoubling X.orientation D.height D.surface.surface D.incl :=
  ⟨D.isBoundaryDefining, D.contMDiff_incl, D.injective_incl, D.injective_mfderiv_incl,
    D.range_incl, D.upper_orientation, D.lower_orientation⟩

/-- **Connecting manifolds exist**: every double bounds one. -/
theorem Double.exists_connectingManifold [RightRigidCategory C] :
    ∃ (W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface)
      (e : W.carrier → X.carrier × ℝ), D.IsConnectingManifold W e := by
  obtain ⟨W, e, he, hinj, ho, hr, hout⟩ := D.isDoubling.exists_regionBordism
  exact ⟨W, e, ⟨he, hinj, ho, hr, hout⟩⟩

end DefectTQFT.FRS

end
