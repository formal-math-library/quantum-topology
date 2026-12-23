/-
A turn of a collar of a closed surface is a Dehn twist about a level of the collar.
-/
import Canon.Lemmas.BordismPresentation.Generation.Proofs.ClosedMappingClass
import Canon.Lemmas.BordismPresentation.Generation.Twists.SeamTwist
import Canon.Lemmas.Manifold.CollarSqueeze
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Surface.TorusOrientation

/-!
# Collar turns as Dehn twists

For the profile `BordismPresentation.twistCollarProfile`, which is the profile of the standard
twist of the annulus read downwards between a quarter and three quarters of
`BordismPresentation.collarWidth`, a turn of a collar in a closed surface is a Dehn twist about
the middle level, or the inverse of one, according to the side on which the collar lies.

## Main definitions

* `BordismPresentation.twistCollarProfile`: the profile.
* `BordismPresentation.collarBand`: the band of a collar swept by the annulus.

## Main results

* `BordismPresentation.isCollarProfile_twistCollarProfile`: it is a profile of a collar twist.
* `BordismPresentation.exists_isDehnTwist_of_collarTurn_signed`: which of the turn and its
  inverse is a Dehn twist about the middle level.
* `BordismPresentation.exists_isDehnTwist_of_collarTurn`: one of them is.
-/

open Set
open scoped Manifold ContDiff Topology
open Manifold (halfLineCoord halfLineMk lineOrientation)

noncomputable section

namespace BordismPresentation

open BordismB

/-- The height in a collar of the height `u` of the annulus. -/
def annulusHeight (u : ℝ) : ℝ :=
  3 * collarWidth / 4 - collarWidth / 2 * u

/-- The standard profile of the twist of the annulus, read downwards in a collar. -/
def twistCollarProfile (t : ℝ) : ℝ :=
  Surface.AnnulusTwist.profile ((3 * collarWidth / 4 - t) / (collarWidth / 2))

/-- The profile at the height of a height of the annulus is the standard profile. -/
theorem twistCollarProfile_annulusHeight (u : ℝ) :
    twistCollarProfile (annulusHeight u) = Surface.AnnulusTwist.profile u := by
  rw [twistCollarProfile, annulusHeight]
  congr 1
  rw [sub_sub_cancel, mul_div_cancel_left₀ _ (half_pos collarWidth_mem.1).ne']

/-- The heights of the annulus lie strictly inside the collar. -/
theorem annulusHeight_pos {u : ℝ} (hu : u < 3 / 2) : 0 < annulusHeight u := by
  have h := collarWidth_mem.1
  rw [annulusHeight]
  nlinarith

/-- The profile read downwards is a profile of a twist inside the collar. -/
theorem isCollarProfile_twistCollarProfile : IsCollarProfile twistCollarProfile := by
  have h := collarWidth_mem.1
  refine ⟨Surface.AnnulusTwist.contDiff_profile.comp
    ((contDiff_const.sub contDiff_id).div_const _), 5 * collarWidth / 12, 7 * collarWidth / 12,
    by linarith, by linarith, by linarith, fun t ht => ?_, fun t ht => ?_⟩
  · refine Surface.AnnulusTwist.profile_of_ge ?_
    rw [le_div_iff₀ (half_pos h)]
    linarith
  · refine Surface.AnnulusTwist.profile_of_le ?_
    rw [div_le_iff₀ (half_pos h)]
    linarith

variable {M N : ClosedOrientedManifold 1} [IsEmpty M.carrier] [IsEmpty N.carrier]
  {S : BordismB M N}

/-- The parameter of a collar of a circle by the annulus, downwards. -/
def collarBand (x : Circle × ℝ) : EuclideanHalfSpace 1 × Circle :=
  (halfLineMk (annulusHeight x.2), x.1)

/-- Below the height `3 / 2` the band is a local diffeomorphism into the inside of the collar. -/
theorem isLocalDiffeomorphAt_collarBand {x : Circle × ℝ} (hx : x.2 < 3 / 2) :
    IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod (𝓡 1)) ∞ collarBand x ∧
      0 < halfLineCoord (collarBand x).1 := by
  have hd : collarWidth / 2 ≠ 0 := (half_pos collarWidth_mem.1).ne'
  let Ψ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ).prod (𝓡 1)⟯ (ℝ × Circle) :=
    (Diffeomorph.prodComm (𝓡 1) 𝓘(ℝ, ℝ) Circle ℝ ∞).trans
      (((ContinuousLinearEquiv.smulLeft (Units.mk0 _ hd) : ℝ ≃L[ℝ] ℝ).toDiffeomorph).prodCongr
        (Diffeomorph.refl (𝓡 1) Circle ∞))
  have hx' : collarWidth / 2 * x.2 < 3 * collarWidth / 4 := by nlinarith [collarWidth_mem.1]
  refine ⟨(Ψ.isLocalDiffeomorph x).comp (K := (𝓡∂ 1).prod (𝓡 1))
    (P := EuclideanHalfSpace 1 × Circle)
    (Manifold.isLocalDiffeomorphAt_prod_halfLineMk_sub (J := 𝓡 1) (N := Circle)
      (a := 3 * collarWidth / 4) (p := Ψ x) hx'), ?_⟩
  rw [collarBand, Manifold.halfLineCoord_mk_of_nonneg (annulusHeight_pos hx).le]
  exact annulusHeight_pos hx

/-- **A turn of a collar with its handedness**: on a closed surface an isomorphism which turns an
injective collar of a circle by the standard profile has the class of a Dehn twist about the
middle level when the band of the collar preserves orientation, and the class of the inverse of
one when it reverses it. -/
theorem exists_isDehnTwist_of_collarTurn_signed {c : EuclideanHalfSpace 1 × Circle → S.carrier}
    (hc : Function.Injective c)
    (hloc : ∀ q, 0 < halfLineCoord q.1 →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c q)
    {p : CollarDiffeo S S} (hp : IsCollarTurn c twistCollarProfile p) :
    ∃ q : CollarDiffeo S S,
      (q = p ∧ (Surface.circleOrientation.prod lineOrientation).PreservesAt S.orientation
          (c ∘ collarBand) (1, 0) ∨
        q = p.symm ∧ (Surface.circleOrientation.prod lineOrientation).PreservesAt (-S.orientation)
          (c ∘ collarBand) (1, 0)) ∧
      Surface.IsDehnTwist S.orientation ∅
        (range fun z : Circle => c (halfLineMk (collarWidth / 2), z))
        (QuotientGroup.mk (toMember q)) := by
  have hw := collarWidth_mem.1
  let k : Circle × ℝ → S.carrier := fun x => c (halfLineMk (annulusHeight x.2), x.1)
  let A : Set (Circle × ℝ) := univ ×ˢ Iio (3 / 2)
  have hA : IsOpen A := isOpen_univ.prod isOpen_Iio
  have hAc : IsPreconnected A := isPreconnected_univ.prod isPreconnected_Iio
  have hd : collarWidth / 2 ≠ 0 := by linarith
  have hk : ∀ x ∈ A, IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ k x := fun x hx =>
    (isLocalDiffeomorphAt_collarBand hx.2).1.comp (K := 𝓡∂ 2) (P := S.carrier)
      (hloc _ (isLocalDiffeomorphAt_collarBand hx.2).2)
  have hsm : ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ k A := fun x hx =>
    (hk x hx).contMDiffAt.contMDiffWithinAt
  have hmid : ((1 : Circle), (0 : ℝ)) ∈ A := ⟨mem_univ _, by norm_num⟩
  let inv' : Circle × ℝ → Circle × ℝ := Prod.map (fun z => z⁻¹) id
  have hinv' : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ inv' :=
    (contMDiff_inv (𝓡 1) ∞).prodMap contMDiff_id
  -- the annulus, with the sign of the turn
  obtain ⟨j, hj, hjA, hjp⟩ : ∃ j : Circle → Circle,
      ((∀ z, j z = z) ∧ (Surface.circleOrientation.prod lineOrientation).PreservesAt
          S.orientation k (1, 0) ∨
        (∀ z, j z = z⁻¹) ∧ (Surface.circleOrientation.prod lineOrientation).PreservesAt
          (-S.orientation) k (1, 0)) ∧ ContMDiff (𝓡 1) (𝓡 1) ∞ j ∧
      ∀ x ∈ A, (Surface.circleOrientation.prod lineOrientation).PreservesAt S.orientation
        (k ∘ Prod.map j id) x := by
    have hspread : ∀ o : Manifold.Orientation (𝓡∂ 2) S.carrier,
        (Surface.circleOrientation.prod lineOrientation).PreservesAt o k (1, 0) →
        ∀ x ∈ A, (Surface.circleOrientation.prod lineOrientation).PreservesAt o k x :=
      fun o h x hx => Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
        (n := ∞) (by simp) hAc hk hmid h hx
    rcases Manifold.Orientation.preservesAt_or_neg
        (Surface.circleOrientation.prod lineOrientation) S.orientation
        (((hk _ hmid).mfderivToContinuousLinearEquiv (by simp)).bijective) with h | h
    · exact ⟨id, Or.inl ⟨fun _ => rfl, h⟩, contMDiff_id, hspread _ h⟩
    · refine ⟨fun z => z⁻¹, Or.inr ⟨fun _ => rfl, h⟩, contMDiff_inv (𝓡 1) ∞, fun x hx => ?_⟩
      have h2 : (-(Surface.circleOrientation.prod lineOrientation)).PreservesAt S.orientation k
          (inv' x) := (hspread _ h (inv' x) ⟨mem_univ _, hx.2⟩).of_neg_right
      have hrev : (Surface.circleOrientation.prod lineOrientation).Preserves
          (-(Surface.circleOrientation.prod lineOrientation)) inv' := by
        rw [← Manifold.Orientation.neg_prod]
        exact Manifold.Orientation.Preserves.prodMap Surface.reverses_circleOrientation_inv
          (Manifold.Orientation.Preserves.id _) ((contMDiff_inv (𝓡 1) ∞).mdifferentiable (by simp))
          mdifferentiable_id
      exact h2.comp (hrev x) ((hk (inv' x) ⟨mem_univ _, hx.2⟩).mdifferentiableAt (by simp))
        (hinv'.mdifferentiableAt (by simp))
  let k' : Circle × ℝ → S.carrier := k ∘ Prod.map j id
  let e : Circle × Icc (0 : ℝ) 1 → S.carrier := fun x => k' (x.1, x.2)
  have hIcc : ∀ x : Circle × Icc (0 : ℝ) 1, (x.1, (x.2 : ℝ)) ∈ A := fun x =>
    ⟨mem_univ _, lt_of_le_of_lt x.2.2.2 (by norm_num)⟩
  have hval : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
      fun x : Circle × Icc (0 : ℝ) 1 => (x.1, (x.2 : ℝ)) :=
    contMDiff_fst.prodMk (contMDiff_subtypeVal_Icc.comp contMDiff_snd)
  have hk'sm : ∀ x ∈ A, ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ k' x := fun x hx =>
    ((hsm.contMDiffAt (hA.mem_nhds (x := (j x.1, x.2)) ⟨mem_univ _, hx.2⟩)).comp x
      ((hjA.prodMap contMDiff_id) x))
  have hesm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ e := fun x =>
    (hk'sm _ (hIcc x)).comp (f := fun x : Circle × Icc (0 : ℝ) 1 => (x.1, (x.2 : ℝ))) x (hval x)
  have hep : (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves
      S.orientation e := fun x =>
    Manifold.Orientation.PreservesAt.comp (g := k')
      (f := fun x : Circle × Icc (0 : ℝ) 1 => (x.1, (x.2 : ℝ))) (hjp _ (hIcc x))
      (Manifold.Orientation.Preserves.prodMap (Manifold.Orientation.Preserves.id _)
        Manifold.Orientation.preserves_subtypeVal_Icc mdifferentiable_id
        (contMDiff_subtypeVal_Icc.mdifferentiable (n := ∞) (by simp)) x)
      ((hk'sm _ (hIcc x)).mdifferentiableAt (by simp)) (hval.mdifferentiableAt (by simp))
  have hjinj : Function.Injective j := by
    rcases hj with ⟨h, -⟩ | ⟨h, -⟩ <;> intro a b hab <;> simpa [h] using hab
  have hheight : ∀ x : Icc (0 : ℝ) 1, 0 ≤ annulusHeight x := fun x =>
    (annulusHeight_pos (lt_of_le_of_lt x.2.2 (by norm_num))).le
  have heinj : Function.Injective e := fun x y h => by
    have h1 := Prod.ext_iff.1 (hc h)
    refine Prod.ext (hjinj h1.2) (Subtype.ext ?_)
    have h2 : annulusHeight x.2 = annulusHeight y.2 := by
      rw [← Manifold.halfLineCoord_mk_of_nonneg (hheight x.2),
        ← Manifold.halfLineCoord_mk_of_nonneg (hheight y.2)]
      exact congrArg halfLineCoord h1.1
    rw [annulusHeight, annulusHeight] at h2
    exact mul_left_cancel₀ hd (by linarith)
  have hjsurj : Function.Surjective j := fun z => by
    rcases hj with ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨z, h z⟩
    · exact ⟨z⁻¹, by rw [h, inv_inv]⟩
  -- outside the annulus the turn is the identity
  have hout : ∀ y, y ∉ range e → p y = y := fun y hy => by
    by_cases hyc : y ∈ range c
    · obtain ⟨⟨t, w⟩, rfl⟩ := hyc
      rw [hp.1]
      have : Circle.exp (2 * Real.pi * twistCollarProfile (halfLineCoord t)) = 1 := by
        by_cases h0 : (3 * collarWidth / 4 - halfLineCoord t) / (collarWidth / 2) ≤ 0
        · rw [twistCollarProfile, Surface.AnnulusTwist.profile_of_le (by linarith), mul_zero,
            Circle.exp_zero]
        by_cases h1 : 1 ≤ (3 * collarWidth / 4 - halfLineCoord t) / (collarWidth / 2)
        · rw [twistCollarProfile, Surface.AnnulusTwist.profile_of_ge (by linarith), mul_one,
            Circle.exp_two_pi]
        obtain ⟨z, hz⟩ := hjsurj w
        refine absurd ⟨(z, ⟨_, (not_le.1 h0).le, (not_le.1 h1).le⟩), ?_⟩ hy
        change c (halfLineMk (annulusHeight _), j z) = c (t, w)
        rw [hz, annulusHeight]
        simp only [Prod.map_snd, id_eq]
        rw [mul_div_cancel₀ _ hd, sub_sub_cancel, Manifold.halfLineMk_coord]
      rw [this, one_mul]
    · exact hp.2 y hyc
  have hrange : e '' {x | (x.2 : ℝ) = 1 / 2} =
      range fun z : Circle => c (halfLineMk (collarWidth / 2), z) := by
    have hh : annulusHeight (1 / 2) = collarWidth / 2 := by
      rw [annulusHeight]
      ring
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨j x.1, ?_⟩
      change _ = c (halfLineMk (annulusHeight (x.2 : ℝ)), j x.1)
      rw [show (x.2 : ℝ) = 1 / 2 from hx, hh]
    · rintro ⟨w, rfl⟩
      obtain ⟨z, hz⟩ := hjsurj w
      refine ⟨(z, ⟨1 / 2, by norm_num⟩), rfl, ?_⟩
      change c (halfLineMk (annulusHeight (1 / 2)), j z) = _
      rw [hz, hh]
  have hturn : ∀ (z : Circle) (u : Icc (0 : ℝ) 1), p (e (z, u)) =
      c (halfLineMk (annulusHeight u),
        Circle.exp (2 * Real.pi * Surface.AnnulusTwist.profile u) * j z) := fun z u => by
    change p (c (halfLineMk (annulusHeight u), j z)) = _
    rw [hp.1, Manifold.halfLineCoord_mk_of_nonneg (hheight u), twistCollarProfile_annulusHeight]
  rcases hj with ⟨h, hs⟩ | ⟨h, hs⟩
  · refine ⟨p, Or.inl ⟨rfl, hs⟩, e, toMember p,
      (hesm.continuous.isClosedEmbedding heinj).isEmbedding, hesm, hep, disjoint_empty _, hrange,
      fun x => ?_, hout, rfl⟩
    change p (e x) = _
    rw [hturn x.1 x.2, h, Surface.AnnulusTwist.twist_apply]
    change _ = c (_, j _)
    rw [h, mul_one, mul_comm (Circle.exp _)]
    rfl
  · refine ⟨p.symm, Or.inr ⟨rfl, hs⟩, e, toMember p.symm,
      (hesm.continuous.isClosedEmbedding heinj).isEmbedding, hesm, hep, disjoint_empty _, hrange,
      fun x => ?_, fun y hy => ?_, rfl⟩
    · change p.symm (e x) = _
      apply p.toDiffeomorph.injective
      change p (p.symm (e x)) = p (e _)
      rw [CollarDiffeo.apply_symm_apply, Surface.AnnulusTwist.twist_apply]
      refine Eq.trans ?_ (hturn _ _).symm
      change c (_, j x.1) = c (_, _ * j (x.1 * _))
      rw [h, h, mul_one, mul_inv, ← mul_assoc, mul_comm _ x.1⁻¹, mul_assoc, mul_inv_cancel,
        mul_one]
      rfl
    · change p.symm y = y
      conv_lhs => rw [← hout y hy]
      exact CollarDiffeo.symm_apply_apply p y

/-- **A turn of a collar is a Dehn twist**: on a closed surface an isomorphism which turns an
injective collar of a circle by the standard profile, or its inverse, has the mapping class of a
Dehn twist about the middle level of the collar. -/
theorem exists_isDehnTwist_of_collarTurn {c : EuclideanHalfSpace 1 × Circle → S.carrier}
    (hc : Function.Injective c)
    (hloc : ∀ q, 0 < halfLineCoord q.1 →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c q)
    {p : CollarDiffeo S S} (hp : IsCollarTurn c twistCollarProfile p) :
    ∃ q : CollarDiffeo S S, (q = p ∨ q = p.symm) ∧
      Surface.IsDehnTwist S.orientation ∅
        (range fun z : Circle => c (halfLineMk (collarWidth / 2), z))
        (QuotientGroup.mk (toMember q)) :=
  let ⟨q, hq, h⟩ := exists_isDehnTwist_of_collarTurn_signed hc hloc hp
  ⟨q, hq.imp And.left And.left, h⟩

end BordismPresentation
