import Canon.Lemmas.CobordismLow.Profiles
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Cut
import Canon.Other.Proofs.TQFT.Extended.VerticalComp
import Canon.Other.Proofs.TQFT.Extended.Bicategory

/-!
# Squeezing oriented 2-bordisms before the end

A class of oriented 2-bordisms between two bordisms that are sheets from a time before the length
of the first has a representative which is the sheet from such a time on: a representative is
pushed back in time.

## Main results

* `CobordismLow.exists_rep_agreeOn_afterTime`.
-/

open Set Filter Topology CategoryTheory
open scoped ContDiff

noncomputable section

namespace CobordismLow

open Canon (SurfaceAmbient BordismAmbient heightTime planeProd planeJacobianDet)

/-- A shear of the plane in time whose inverse has positive slope has a positive Jacobian. -/
theorem planeJacobianDet_pos_of_fst_eq {θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hθ : ContDiff ℝ ∞ θ)
    (hθ' : ContDiff ℝ ∞ θ.symm) (hfst : ∀ p, (θ p).1 = p.1)
    (hslope : ∀ p, 0 < (fderiv ℝ θ.symm p (0, 1)).2) (x : ℝ × ℝ) : 0 < planeJacobianDet θ x := by
  have h1 : ∀ y v, (fderiv ℝ θ y v).1 = v.1 := fun y v ↦ by
    have h := ((hθ.differentiable (by simp) y).hasFDerivAt).fst
    have h2 : HasFDerivAt (fun z ↦ (θ z).1) (ContinuousLinearMap.fst ℝ ℝ ℝ) y := by
      simp only [hfst]
      exact hasFDerivAt_fst
    exact DFunLike.congr_fun (h.unique h2) v
  have hcomp := (hθ'.differentiable (by simp) (θ x)).hasFDerivAt.comp x
    (hθ.differentiable (by simp) x).hasFDerivAt
  have hid : HasFDerivAt (θ.symm ∘ θ) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) x :=
    (hasFDerivAt_id x).congr_of_eventuallyEq (Eventually.of_forall θ.symm_apply_apply)
  have hv := congrArg Prod.snd (DFunLike.congr_fun (hcomp.unique hid) (0, 1))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', id_eq] at hv
  have hw : fderiv ℝ θ x (0, 1) = (fderiv ℝ θ x (0, 1)).2 • ((0, 1) : ℝ × ℝ) := by
    refine Prod.ext ?_ ?_
    · rw [h1]
      simp
    · simp
  rw [hw, map_smul, Prod.smul_snd, smul_eq_mul] at hv
  have hpos := hslope (θ x)
  simp only [planeJacobianDet, h1, one_mul, mul_zero, sub_zero]
  nlinarith

/-- A plane diffeomorphism carries a set meeting the products over compact sets in compact sets to
one of the same kind. -/
theorem isCompact_transport_inter {S : Canon.SignedSubmanifold ℤˣ 2 SurfaceAmbient}
    (hS : ∀ K : Set (ℝ × ℝ), IsCompact K → IsCompact (S.carrier ∩ heightTime ⁻¹' K))
    {θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hθ : ContDiff ℝ ∞ θ) (hθ' : ContDiff ℝ ∞ θ.symm)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    IsCompact ((S.transport (planeProd BordismAmbient θ.symm) (Canon.contDiff_planeProd hθ')
      (Canon.contDiff_planeProd_symm hθ)).carrier ∩ heightTime ⁻¹' K) := by
  convert (hS _ (hK.image θ.continuous)).image
    (planeProd BordismAmbient θ.symm).continuous using 1
  ext q
  constructor
  · rintro ⟨hq, hqK⟩
    exact ⟨_, ⟨(Canon.SignedSubmanifold.mem_transport _ _ _ _ q).1 hq, _, hqK, rfl⟩,
      (planeProd BordismAmbient θ.symm).apply_symm_apply q⟩
  · rintro ⟨r, ⟨hr, x, hx, hxr⟩, rfl⟩
    refine ⟨(Canon.SignedSubmanifold.mem_transport _ _ _ _ _).2 (by simpa using hr), ?_⟩
    change (((θ.symm (r.1, r.2.1)).1, (θ.symm (r.1, r.2.1)).2) : ℝ × ℝ) ∈ K
    rw [show ((r.1, r.2.1) : ℝ × ℝ) = θ x from hxr.symm, θ.symm_apply_apply]
    exact hx

/-- A homeomorphism of the plane still outside a strip of heights and before and after two times
has a still inverse far out. -/
theorem symm_eq_self_of_far {θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {u v t₀ t₁ : ℝ}
    (hout : ∀ p : ℝ × ℝ, p.1 < u ∨ v < p.1 → θ p = p) (hbefore : ∀ p : ℝ × ℝ, p.2 ≤ t₀ → θ p = p)
    (hafter : ∀ p : ℝ × ℝ, t₁ ≤ p.2 → θ p = p) {p : ℝ × ℝ}
    (h : max (max |u| |v|) (max |t₀| |t₁|) < |p.1| ∨
      max (max |u| |v|) (max |t₀| |t₁|) < |p.2|) : θ.symm p = p := by
  rw [θ.symm_apply_eq]
  rcases h with h | h
  · refine (hout p ?_).symm
    by_contra h'
    simp only [not_or, not_lt] at h'
    exact absurd ((abs_le_max_abs_abs h'.1 h'.2).trans (le_max_left _ _)) (not_le.2 h)
  · rcases le_total 0 p.2 with h0 | h0
    · rw [abs_of_nonneg h0] at h
      refine (hafter p ?_).symm
      linarith [le_abs_self t₁, le_max_right |t₀| |t₁|,
        le_max_right (max |u| |v|) (max |t₀| |t₁|)]
    · rw [abs_of_nonpos h0] at h
      refine (hbefore p ?_).symm
      linarith [neg_abs_le t₀, le_max_left |t₀| |t₁|,
        le_max_right (max |u| |v|) (max |t₀| |t₁|)]

/-- A class between bordisms which are sheets from a time before the length of the source has a
representative which is the sheet from such a time on. -/
theorem exists_rep_agreeOn_afterTime {X Y : Canon.BordismPoints ℤˣ} {M N : Canon.MooreBordism X Y}
    (hlen : N.length = M.length) (hL : 0 < M.length) (x : M ⟶ N) :
    ∃ (S : Canon.TwoBordism M N) (η : ℝ), 0 < η ∧ Canon.TwoCell.mk S = x ∧
      Canon.SignedSubmanifold.AgreeOn {q : SurfaceAmbient | M.length - η < q.2.1} S.toSubmanifold
        Y.sheet := by
  obtain ⟨S, rfl⟩ := Canon.TwoCell.exists_rep x
  obtain ⟨δM, hδM, -, hMY⟩ := M.exists_collar
  obtain ⟨δN, hδN, -, hNY⟩ := N.exists_collar
  obtain ⟨a, ha⟩ := S.exists_bottom
  obtain ⟨b, hb⟩ := S.exists_top
  obtain ⟨δ, hδ, hSX⟩ := S.exists_left
  obtain ⟨R, hR⟩ := S.exists_right
  set L := M.length
  set ζ := min (min δM δN) (L / 2)
  have hζ : 0 < ζ := lt_min (lt_min hδM hδN) (half_pos hL)
  have hζM : ζ ≤ δM := (min_le_left _ _).trans (min_le_left _ _)
  have hζN : ζ ≤ δN := (min_le_left _ _).trans (min_le_right _ _)
  have hζL : ζ ≤ L / 2 := min_le_right _ _
  obtain ⟨β, hβ, hβ1, hβl, hβr, hβ01⟩ := exists_bump (a' := min a b - 1) (a := min a b)
    (b := max a b) (b' := max a b + 1) (by linarith) (by linarith)
  set D := |R| + |L| + 1
  have hD : 0 ≤ D := by positivity
  obtain ⟨θ, R', hθ, hθ', hfst, hzero, hbefore, hmove, hafter, hslope, hle⟩ :=
    exists_timeSlide (δ := fun s ↦ D * β s) (a := fun _ ↦ L - ζ) (contDiff_const.mul hβ)
      contDiff_const (D := D) (w := ζ / 2) (R := max R (L - ζ / 2))
      (fun s ↦ mul_nonneg hD (hβ01 s).1) (fun s ↦ mul_le_of_le_one_right hD (hβ01 s).2)
      (half_pos hζ) fun _ ↦ le_trans (by linarith) (le_max_right R (L - ζ / 2))
  -- the pushed back surface
  set A := S.toSubmanifold.transport (planeProd BordismAmbient θ.symm)
    (Canon.contDiff_planeProd hθ') (Canon.contDiff_planeProd_symm hθ)
  have hpt : ∀ q : SurfaceAmbient, (planeProd BordismAmbient θ.symm).symm q =
      ((θ (q.1, q.2.1)).1, ((θ (q.1, q.2.1)).2, q.2.2)) := fun q ↦ rfl
  have hsheet : ∀ (Z : Canon.BordismPoints ℤˣ) (U : Set SurfaceAmbient), IsOpen U →
      Canon.SignedSubmanifold.AgreeOn U S.toSubmanifold Z.sheet →
      Canon.SignedSubmanifold.AgreeOn ((planeProd BordismAmbient θ.symm).symm ⁻¹' U) A
        Z.sheet := by
    intro Z U _ h
    have e := h.transport (planeProd BordismAmbient θ.symm) (Canon.contDiff_planeProd hθ')
      (Canon.contDiff_planeProd_symm hθ)
    rwa [show Z.sheet.transport (planeProd BordismAmbient θ.symm) (Canon.contDiff_planeProd hθ')
        (Canon.contDiff_planeProd_symm hθ) = Z.sheet from
      Canon.SignedSubmanifold.transport_planeProd_sheet Z.toSubmanifold hθ' hθ
        fun x ↦ by simpa using planeJacobianDet_pos_of_fst_eq hθ hθ' hfst hslope x] at e
  have hself : ∀ U : Set SurfaceAmbient, IsOpen U → (∀ q ∈ U, θ (q.1, q.2.1) = (q.1, q.2.1)) →
      Canon.SignedSubmanifold.AgreeOn U A S.toSubmanifold := fun U hU h ↦
    Canon.SignedSubmanifold.agreeOn_transport_self _ _ _ hU fun q hq ↦ by rw [hpt, h q hq]
  -- behind the cut the pushed back surface is the sheet
  set W : Set SurfaceAmbient := {q | R < q.2.1} ∪
    ({q | q.1 < a ∨ b < q.1} ∩ {q | L - ζ < q.2.1})
  have hs : Continuous fun q : SurfaceAmbient ↦ q.1 := continuous_fst
  have ht : Continuous fun q : SurfaceAmbient ↦ q.2.1 := continuous_fst.comp continuous_snd
  have hW : IsOpen W := (isOpen_lt continuous_const ht).union
    (((isOpen_lt hs continuous_const).union (isOpen_lt continuous_const hs)).inter
      (isOpen_lt continuous_const ht))
  have hSW : Canon.SignedSubmanifold.AgreeOn W S.toSubmanifold Y.sheet := by
    rintro q (hq | ⟨hqs | hqs, hqt⟩)
    · exact hR q ⟨trivial, hq, trivial⟩
    · exact ((ha.mono inter_subset_left).trans
        ((hMY.cylinder (isOpen_Ioi.prod isOpen_univ)).mono inter_subset_right)) q
          ⟨⟨hqs, trivial⟩, trivial, show L - δM < q.2.1 by linarith [show L - ζ < q.2.1 from hqt],
            trivial⟩
    · exact ((hb.mono inter_subset_left).trans
        ((hNY.cylinder (isOpen_Ioi.prod isOpen_univ)).mono inter_subset_right)) q
          ⟨⟨hqs, trivial⟩, trivial, show N.length - δN < q.2.1 by
            linarith [show L - ζ < q.2.1 from hqt], trivial⟩
  have hη : Canon.SignedSubmanifold.AgreeOn {q : SurfaceAmbient | L - ζ / 2 < q.2.1} A Y.sheet :=
    (hsheet Y W hW hSW).mono fun q (hq : L - ζ / 2 < q.2.1) ↦ by
      rw [mem_preimage, hpt]
      have hge := (hle (q.1, q.2.1)).1
      by_cases hs' : q.1 < a ∨ b < q.1
      · refine Or.inr ⟨?_, show L - ζ < (θ (q.1, q.2.1)).2 by linarith⟩
        simpa [hfst] using hs'
      refine Or.inl (show R < (θ (q.1, q.2.1)).2 from ?_)
      rcases le_or_gt q.2.1 (max R (L - ζ / 2)) with h | h
      · have hb' := hβ1 q.1 ⟨(min_le_left a b).trans (le_of_not_gt fun h' ↦ hs' (.inl h')),
          (le_of_not_gt fun h' ↦ hs' (.inr h')).trans (le_max_right a b)⟩
        rw [hmove (q.1, q.2.1) (show L - ζ + ζ / 2 ≤ q.2.1 by linarith) h]
        simp only [hb', mul_one, D]
        linarith [le_abs_self R, neg_abs_le L, le_abs_self L]
      · linarith [le_max_left R (L - ζ / 2)]
  have hout : ∀ q : SurfaceAmbient, q.1 < min a b - 1 ∨ max a b + 1 < q.1 →
      θ (q.1, q.2.1) = (q.1, q.2.1) := fun q hq ↦ hzero _ (by
    change D * β q.1 = 0
    rcases hq with hq | hq
    · rw [hβl _ hq.le, mul_zero]
    · rw [hβr _ hq.le, mul_zero])
  let S' : Canon.TwoBordism M N :=
    { toSubmanifold := A
      isCompact_inter := fun K hK ↦ isCompact_transport_inter S.isCompact_inter hθ hθ' hK
      exists_bottom := ⟨min a b - 1, (hself _ (isOpen_Iio.prod isOpen_univ) fun q hq ↦
        hout q (.inl hq.1)).trans (ha.mono fun q hq ↦
          ⟨show q.1 < a by linarith [min_le_left a b, show q.1 < min a b - 1 from hq.1], trivial⟩)⟩
      exists_top := ⟨max a b + 1, (hself _ (isOpen_Ioi.prod isOpen_univ) fun q hq ↦
        hout q (.inr hq.1)).trans (hb.mono fun q hq ↦
          ⟨show b < q.1 by linarith [le_max_right a b, show max a b + 1 < q.1 from hq.1], trivial⟩)⟩
      exists_left := ⟨min δ (L - ζ), lt_min hδ (by linarith),
        (hself _ (isOpen_univ.prod (isOpen_Iio.prod isOpen_univ)) fun q hq ↦
          hbefore _ (hq.2.1.le.trans (min_le_right _ _))).trans (hSX.mono fun q hq ↦
            ⟨trivial, show q.2.1 < δ from (show q.2.1 < min δ (L - ζ) from hq.2.1).trans_le
              (min_le_left _ _), trivial⟩)⟩
      exists_right := ⟨L - ζ / 2, hη.mono fun q hq ↦ hq.2.1⟩ }
  refine ⟨S', ζ / 2, half_pos hζ, Canon.TwoCell.mk_eq_mk_iff.2 ⟨max (max
    |min a b - 1| |max a b + 1|)
    (max |L - ζ| |R'|), ?_⟩, hη⟩
  refine Canon.SignedSubmanifold.IsDiffeomorphicRel.symm
    (Canon.SignedSubmanifold.isDiffeomorphicRel_transport _ _ _ fun q hq ↦ ?_)
  rw [Canon.planeProd_apply]
  have hfix : θ.symm (q.1, q.2.1) = (q.1, q.2.1) :=
    symm_eq_self_of_far (fun p hp ↦ hout (p.1, (p.2, 0)) hp) hbefore hafter hq
  rw [hfix]

end CobordismLow
