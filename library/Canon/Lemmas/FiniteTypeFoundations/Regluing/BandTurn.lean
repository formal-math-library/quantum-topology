/-
The turn of a twist model: the band times a level interval, rotated by the phase.
-/
import Canon.Lemmas.FiniteTypeFoundations.Regluing.BandPhase
import Canon.Lemmas.FiniteTypeFoundations.Regluing.Basic
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Mathlib.Analysis.Complex.ReImTopology

/-!
# The turn along a band in a bicollar

A band of the splitting surface times the levels in `[-1, 0]` is a solid box in the first piece.
Rotating the band direction by the phase over the point of the rectangle is, off the middle circle
at level `-1/2`, a self-homeomorphism of the first piece which is the twist on the surface, and
which is smooth and orientation preserving inside when the box is smoothly embedded.

## Main definitions

* `bandMap b c`: the box read on `Circle × ℂ`;
* `bandTurn b c k`: the turn.

## Main results

* `bandTurn_neg_bandTurn`, `bandTurn_surface`, `continuousOn_bandTurn`, `bijOn_bandTurn`,
  `contMDiffAt_bandTurn`, `preservesAt_bandTurn`.
-/

open Set Filter Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace FiniteTypeFoundations.Regluing

/-- The coordinate centred at the knot of a point `s + i t` of the band rectangle. -/
def rectCoord (w : ℂ) : ℂ := ⟨w.im + 1 / 2, 1 / 2 - w.re⟩

/-- The point of the band rectangle with given centred coordinate. -/
def rectPoint (v : ℂ) : ℂ := ⟨1 / 2 - v.im, v.re - 1 / 2⟩

/-- The middle of the band rectangle. -/
def rectCentre : ℂ := ⟨1 / 2, -1 / 2⟩

@[simp]
theorem rectCoord_rectPoint (v : ℂ) : rectCoord (rectPoint v) = v := by
  refine Complex.ext ?_ ?_ <;> simp [rectCoord, rectPoint]

@[simp]
theorem rectPoint_rectCoord (w : ℂ) : rectPoint (rectCoord w) = w := by
  refine Complex.ext ?_ ?_ <;> simp [rectCoord, rectPoint]

/-- The centred coordinate vanishes at the middle only. -/
theorem rectCoord_eq_zero_iff (w : ℂ) : rectCoord w = 0 ↔ w = rectCentre := by
  rw [← (Function.LeftInverse.injective rectPoint_rectCoord).eq_iff
    (a := w) (b := rectCentre)]
  norm_num [rectCoord, rectCentre, Complex.ext_iff]

/-- The centred coordinate is smooth. -/
theorem contDiff_rectCoord : ContDiff ℝ ∞ rectCoord :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    (f := fun w : ℂ => (w.im + 1 / 2, 1 / 2 - w.re))
    ((Complex.imCLM.contDiff.add contDiff_const).prodMk
      (contDiff_const.sub Complex.reCLM.contDiff))

/-- The point with given centred coordinate depends smoothly on it. -/
theorem contDiff_rectPoint : ContDiff ℝ ∞ rectPoint :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    (f := fun v : ℂ => (1 / 2 - v.im, v.re - 1 / 2))
    ((contDiff_const.sub Complex.imCLM.contDiff).prodMk
      (Complex.reCLM.contDiff.sub contDiff_const))

/-- The rotation of the band direction by the phase. -/
def bandRot (k : ℤ) (p : Circle × ℂ) : Circle × ℂ :=
  (p.1 * bandPhase k (rectCoord p.2), p.2)

/-- The rotation by the opposite number of turns is inverse. -/
theorem bandRot_neg_bandRot (k : ℤ) (p : Circle × ℂ) : bandRot (-k) (bandRot k p) = p := by
  simp [bandRot, bandPhase_neg, mul_assoc]

/-- Off the middle circle the rotation is smooth. -/
theorem contMDiffAt_bandRot (k : ℤ) {p : Circle × ℂ} (hp : p.2 ≠ rectCentre) :
    ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (bandRot k) p :=
  (contMDiff_fst.contMDiffAt.mul
    ((contMDiffAt_bandPhase k fun h => hp ((rectCoord_eq_zero_iff _).1 h)).comp p
      (contDiff_rectCoord.contMDiff.comp contMDiff_snd).contMDiffAt)).prodMk
    contMDiff_snd.contMDiffAt

/-- The middle circle does not move. -/
theorem bandRot_centre (k : ℤ) (z : Circle) : bandRot k (z, rectCentre) = (z, rectCentre) := by
  simp [bandRot, (rectCoord_eq_zero_iff _).2 rfl, bandPhase_of_norm_sq_le]

/-- The closed box. -/
def closedBox : Set (Circle × ℂ) := univ ×ˢ (Icc (0 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 0)

/-- The open box. -/
def openBox : Set (Circle × ℂ) := univ ×ˢ (Ioo (0 : ℝ) 1 ×ℂ Ioo (-1 : ℝ) 0)

/-- The part of the closed box outside which the rotation is the identity. -/
def turnBox : Set (Circle × ℂ) :=
  univ ×ˢ (Icc (1 / 10 : ℝ) (9 / 10) ×ℂ Icc (-(9 / 10) : ℝ) 0)

/-- The open box lies in the closed one. -/
theorem openBox_subset : openBox ⊆ closedBox :=
  fun _ h => ⟨h.1, Ioo_subset_Icc_self h.2.1, Ioo_subset_Icc_self h.2.2⟩

/-- The moved part lies in the closed box. -/
theorem turnBox_subset : turnBox ⊆ closedBox := fun _ ⟨_, hs, ht⟩ =>
  ⟨mem_univ _, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ⟨by linarith [ht.1], ht.2⟩⟩

/-- The open box is open. -/
theorem isOpen_openBox : IsOpen openBox := isOpen_univ.prod (isOpen_Ioo.reProdIm isOpen_Ioo)

/-- The rotation keeps the closed box. -/
theorem bandRot_mem_closedBox (k : ℤ) {p : Circle × ℂ} (hp : p ∈ closedBox) :
    bandRot k p ∈ closedBox := ⟨mem_univ _, hp.2⟩

/-- Outside the moved part the rotation is the identity. -/
theorem bandRot_eq_self (k : ℤ) {p : Circle × ℂ} (hp : p.2.im ≤ 0) (h : p ∉ turnBox) :
    bandRot k p = p := by
  have h' : ¬ ((1 / 10 ≤ p.2.re ∧ p.2.re ≤ 9 / 10) ∧ -(9 / 10) ≤ p.2.im) := fun e =>
    h ⟨mem_univ _, e.1, e.2, hp⟩
  rw [bandRot, bandPhase_eq_one k (show (rectCoord p.2).re ≤ 1 / 2 by simp [rectCoord, hp])]
  · simp
  · simp only [rectCoord]
    by_contra! hc
    exact h' ⟨⟨by linarith [hc.1], by linarith [hc.2.1]⟩, by linarith [hc.2.2]⟩

variable {M : Type} {H₁ H₂ : Set M}

/-- The band times the levels of a bicollar, read on `Circle × ℂ` at the points `(z, s + i t)`. -/
def bandMap (b : Circle × Icc (0 : ℝ) 1 → ↥(H₁ ∩ H₂)) (c : ↥(H₁ ∩ H₂) × ℝ → M)
    (p : Circle × ℂ) : M :=
  c (b (p.1, projIcc 0 1 zero_le_one p.2.re), p.2.im)

open scoped Classical in
/-- The turn: the rotation on the box, the identity elsewhere. -/
def bandTurn (b : Circle × Icc (0 : ℝ) 1 → ↥(H₁ ∩ H₂)) (c : ↥(H₁ ∩ H₂) × ℝ → M) (k : ℤ)
    (x : M) : M :=
  if x ∈ bandMap b c '' closedBox then
    bandMap b c (bandRot k (Function.invFunOn (bandMap b c) closedBox x))
  else x

/-- The middle circle of the box, the knot of the model. -/
def bandKnot (b : Circle × Icc (0 : ℝ) 1 → ↥(H₁ ∩ H₂)) (c : ↥(H₁ ∩ H₂) × ℝ → M) : Set M :=
  bandMap b c '' (univ ×ˢ {rectCentre})

variable [TopologicalSpace M] {b : Circle × Icc (0 : ℝ) 1 → ↥(H₁ ∩ H₂)}
  {c : ↥(H₁ ∩ H₂) × ℝ → M}

section Embedded

variable (hc : IsBicollar H₁ H₂ c) (hb : IsEmbedding b)
include hc hb

/-- The box is continuously parametrised. -/
theorem continuous_bandMap : Continuous (bandMap b c) :=
  hc.isOpenEmbedding.continuous.comp ((hb.continuous.comp (continuous_fst.prodMk
    (continuous_projIcc.comp (Complex.continuous_re.comp continuous_snd)))).prodMk
    (Complex.continuous_im.comp continuous_snd))

/-- The box is injectively parametrised. -/
theorem injOn_bandMap : InjOn (bandMap b c) closedBox := by
  rintro ⟨z, w⟩ ⟨-, hw, -⟩ ⟨z', w'⟩ ⟨-, hw', -⟩ e
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (hc.isOpenEmbedding.injective e)
  obtain ⟨e₃, e₄⟩ := Prod.ext_iff.1 (hb.injective e₁)
  rw [projIcc_of_mem _ hw, projIcc_of_mem _ hw', Subtype.mk.injEq] at e₄
  exact Prod.ext e₃ (Complex.ext e₄ e₂)

/-- On the box the turn is the rotation. -/
theorem bandTurn_bandMap (k : ℤ) {p : Circle × ℂ} (hp : p ∈ closedBox) :
    bandTurn b c k (bandMap b c p) = bandMap b c (bandRot k p) := by
  rw [bandTurn, if_pos (mem_image_of_mem _ hp),
    (injOn_bandMap hc hb).leftInvOn_invFunOn hp]

/-- Off the moved part of the box the turn is the identity. -/
theorem bandTurn_eq_self (k : ℤ) {x : M} (h : x ∉ bandMap b c '' turnBox) :
    bandTurn b c k x = x := by
  by_cases hx : x ∈ bandMap b c '' closedBox
  · obtain ⟨p, hp, rfl⟩ := hx
    rw [bandTurn_bandMap hc hb k hp,
      bandRot_eq_self k hp.2.2.2 fun hs => h (mem_image_of_mem _ hs)]
  · exact if_neg hx

/-- The turn by the opposite number of turns is inverse. -/
theorem bandTurn_neg_bandTurn (k : ℤ) (x : M) : bandTurn b c (-k) (bandTurn b c k x) = x := by
  by_cases hx : x ∈ bandMap b c '' closedBox
  · obtain ⟨p, hp, rfl⟩ := hx
    rw [bandTurn_bandMap hc hb k hp, bandTurn_bandMap hc hb _ (bandRot_mem_closedBox k hp),
      bandRot_neg_bandRot]
  · have h : ∀ m, bandTurn b c m x = x := fun m => if_neg hx
    rw [h, h]

/-- The middle circle is fixed. -/
theorem bandTurn_bandKnot (k : ℤ) {x : M} (hx : x ∈ bandKnot b c) : bandTurn b c k x = x := by
  obtain ⟨⟨z, w⟩, ⟨-, rfl : w = rectCentre⟩, rfl⟩ := hx
  rw [bandTurn_bandMap hc hb k ⟨mem_univ _, by norm_num [rectCentre, Complex.reProdIm]⟩,
    bandRot_centre]

omit hb in
/-- The box lies in the first piece. -/
theorem bandMap_mem {p : Circle × ℂ} (hp : p.2.im ≤ 0) : bandMap b c p ∈ H₁ :=
  (hc.mem_fst_iff _ _).2 hp

omit hb in
/-- The negative levels of the box lie inside the first piece. -/
theorem bandMap_mem_interior {p : Circle × ℂ} (hp : p.2.im < 0) :
    bandMap b c p ∈ interior H₁ := by
  refine interior_maximal ?_ (hc.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Iio))
    (mem_image_of_mem c ⟨mem_univ _, hp⟩)
  rintro _ ⟨q, hq, rfl⟩
  exact (hc.mem_fst_iff _ _).2 (mem_Iio.1 hq.2).le

omit hb in
/-- A point of the bicollar inside the first piece has negative level. -/
theorem im_neg_of_mem_interior {p : Circle × ℂ} (hp : bandMap b c p ∈ interior H₁) :
    p.2.im < 0 := by
  let f : ℝ → M := fun t => c (b (p.1, projIcc 0 1 zero_le_one p.2.re), t)
  have h : p.2.im ∈ interior (f ⁻¹' H₁) :=
    preimage_interior_subset_interior_preimage
      (hc.isOpenEmbedding.continuous.comp (Continuous.prodMk_right _)) hp
  rw [show f ⁻¹' H₁ = Iic 0 from Set.ext fun t => hc.mem_fst_iff _ _, interior_Iic] at h
  exact h

/-- The turn keeps the first piece. -/
theorem bandTurn_mem (k : ℤ) {x : M} (hx : x ∈ H₁) : bandTurn b c k x ∈ H₁ := by
  by_cases h : x ∈ bandMap b c '' closedBox
  · obtain ⟨p, hp, rfl⟩ := h
    rw [bandTurn_bandMap hc hb k hp]
    exact bandMap_mem hc hp.2.2.2
  · rwa [show bandTurn b c k x = x from if_neg h]

/-- The turn keeps the inside of the first piece. -/
theorem bandTurn_mem_interior (k : ℤ) {x : M} (hx : x ∈ interior H₁) :
    bandTurn b c k x ∈ interior H₁ := by
  by_cases h : x ∈ bandMap b c '' closedBox
  · obtain ⟨p, hp, rfl⟩ := h
    rw [bandTurn_bandMap hc hb k hp]
    exact bandMap_mem_interior hc (im_neg_of_mem_interior hc (p := p) hx)
  · rwa [show bandTurn b c k x = x from if_neg h]

/-- The turn keeps the complement of the middle circle. -/
theorem bandTurn_notMem_bandKnot (k : ℤ) {x : M} (hx : x ∉ bandKnot b c) :
    bandTurn b c k x ∉ bandKnot b c := fun h => hx <| by
  have h' := bandTurn_bandKnot hc hb (-k) h
  rw [bandTurn_neg_bandTurn hc hb] at h'
  exact h'.symm ▸ h

/-- The turn is a bijection of the first piece off the middle circle. -/
theorem bijOn_bandTurn (k : ℤ) :
    BijOn (bandTurn b c k) (H₁ \ bandKnot b c) (H₁ \ bandKnot b c) := by
  have hm : ∀ m, MapsTo (bandTurn b c m) (H₁ \ bandKnot b c) (H₁ \ bandKnot b c) :=
    fun m _ hx => ⟨bandTurn_mem hc hb m hx.1, bandTurn_notMem_bandKnot hc hb m hx.2⟩
  refine InvOn.bijOn ⟨fun x _ => bandTurn_neg_bandTurn hc hb k x, fun x _ => ?_⟩ (hm k) (hm (-k))
  simpa using bandTurn_neg_bandTurn hc hb (-k) x

/-- On the surface the turn is the twist of the band. -/
theorem bandTurn_surface {k : ℤˣ} {τ : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)} (hτ : IsTwistBand b k τ)
    (x : ↥(H₁ ∩ H₂)) : bandTurn b c k x = τ x := by
  by_cases hx : x ∈ range b
  · obtain ⟨⟨z, s⟩, rfl⟩ := hx
    have e : ∀ z, (b (z, s) : M) = bandMap b c (z, ⟨s, 0⟩) := fun z => by
      rw [bandMap, show projIcc 0 1 zero_le_one ((⟨s, 0⟩ : ℂ).re) = s from projIcc_val _ s,
        hc.apply_zero]
    rw [hτ.apply_band, e, bandTurn_bandMap hc hb k (p := (z, (⟨s, 0⟩ : ℂ))) ⟨mem_univ _, s.2, by norm_num⟩,
      Surface.AnnulusTwist.twist_apply, e, bandRot]
    congr 3
    rw [rectCoord, ← bandPhase_top (k : ℤ)]
    norm_num
  · rw [hτ.apply_of_notMem x hx]
    refine bandTurn_eq_self hc hb _ fun ⟨p, _, hp⟩ => hx ?_
    rw [bandMap, ← hc.apply_zero x] at hp
    exact ⟨_, (Prod.ext_iff.1 (hc.isOpenEmbedding.injective hp)).1⟩

variable [T2Space M]

/-- The moved part of the box is closed. -/
theorem isClosed_image_turnBox : IsClosed (bandMap b c '' turnBox) :=
  ((isCompact_univ.prod (isCompact_Icc.reProdIm isCompact_Icc)).image
    (continuous_bandMap hc hb)).isClosed

/-- The middle circle is closed. -/
theorem isClosed_bandKnot : IsClosed (bandKnot b c) :=
  ((isCompact_univ.prod isCompact_singleton).image (continuous_bandMap hc hb)).isClosed

/-- Off the moved part the turn is the identity nearby. -/
theorem bandTurn_eventuallyEq_id (k : ℤ) {x : M} (h : x ∉ bandMap b c '' turnBox) :
    bandTurn b c k =ᶠ[𝓝 x] id := by
  filter_upwards [(isClosed_image_turnBox hc hb).isOpen_compl.mem_nhds h] with y hy
  exact bandTurn_eq_self hc hb k hy

/-- Off the middle circle the turn is continuous in the first piece. -/
theorem continuousOn_bandTurn (hband : IsOpen (b '' {p | (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1})) (k : ℤ) :
    ContinuousOn (bandTurn b c k) (H₁ \ bandKnot b c) := by
  set F := bandMap b c
  have hF := continuous_bandMap hc hb
  have hK : IsCompact (closedBox : Set (Circle × ℂ)) :=
    isCompact_univ.prod (isCompact_Icc.reProdIm isCompact_Icc)
  have : CompactSpace (closedBox : Set (Circle × ℂ)) := isCompact_iff_compactSpace.1 hK
  have hFr : IsClosedEmbedding ((closedBox : Set (Circle × ℂ)).domRestrict F) :=
    (hF.comp continuous_subtype_val).isClosedEmbedding
      (injOn_iff_injective.1 (injOn_bandMap hc hb))
  let A := F '' closedBox
  let O := c '' ((b '' {p | (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1}) ×ˢ Ioi (-1))
  have hO : IsOpen O := hc.isOpenEmbedding.isOpenMap _ (hband.prod isOpen_Ioi)
  have hOA : ∀ x ∈ H₁, x ∈ O → x ∈ A := by
    rintro _ hx ⟨⟨y, t⟩, ⟨⟨⟨z, s⟩, hs, rfl⟩, ht⟩, rfl⟩
    refine ⟨(z, ⟨s, t⟩), ⟨mem_univ _, s.2, (mem_Ioi.1 ht).le, (hc.mem_fst_iff _ _).1 hx⟩, ?_⟩
    simp [F, bandMap]
  have hturnO : F '' turnBox ⊆ O := by
    rintro _ ⟨⟨z, w⟩, ⟨-, hs, ht⟩, rfl⟩
    refine ⟨(b (z, projIcc 0 1 zero_le_one w.re), w.im), ⟨⟨_, ?_, rfl⟩, ?_⟩, rfl⟩
    · show (projIcc 0 1 zero_le_one w.re : ℝ) ∈ Ioo (0 : ℝ) 1
      rw [projIcc_of_mem _ (show w.re ∈ Icc (0 : ℝ) 1 from
        ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · exact mem_Ioi.2 (by linarith [ht.1])
  have hAcont : ContinuousOn (bandTurn b c k) (A \ bandKnot b c) := by
    have hAeq : A \ bandKnot b c =
        (closedBox : Set (Circle × ℂ)).domRestrict F '' {q | q.1.2 ≠ rectCentre} := by
      ext x
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hx⟩
        exact ⟨⟨p, hp⟩, fun e => hx ⟨p, ⟨mem_univ _, e⟩, rfl⟩, rfl⟩
      · rintro ⟨⟨p, hp⟩, hne, rfl⟩
        refine ⟨mem_image_of_mem F hp, fun ⟨p', ⟨_, hp'⟩, e⟩ => hne ?_⟩
        have hp'' : p' ∈ closedBox := ⟨mem_univ _, by
          rw [mem_singleton_iff.1 hp']
          norm_num [rectCentre, Complex.reProdIm]⟩
        exact (congrArg Prod.snd (injOn_bandMap hc hb hp'' hp e)).symm.trans hp'
    rw [hAeq, hFr.isEmbedding.isInducing.continuousOn_image_iff]
    refine ContinuousOn.congr (f := fun q : (closedBox : Set (Circle × ℂ)) => F (bandRot k (q : Circle × ℂ))) (fun q hq => ?_) fun q _ =>
      bandTurn_bandMap hc hb k q.2
    exact ((hF.continuousAt.comp (contMDiffAt_bandRot k hq).continuousAt).comp
      continuous_subtype_val.continuousAt).continuousWithinAt
  intro x hx
  refine (ContinuousWithinAt.union (s := A \ bandKnot b c) (t := Oᶜ) ?_ ?_).mono
    fun y hy => ?_
  · by_cases hxA : x ∈ A
    · exact hAcont x ⟨hxA, hx.2⟩
    · exact continuousWithinAt_of_notMem_closure fun h => hxA
        ((((hK.image hF).isClosed).closure_subset_iff.2 sdiff_subset) h)
  · by_cases hxO : x ∈ O
    · exact continuousWithinAt_of_notMem_closure fun h => by
        rw [hO.isClosed_compl.closure_eq] at h
        exact h hxO
    · exact (continuousAt_id.congr
        (bandTurn_eventuallyEq_id hc hb k fun h => hxO (hturnO h)).symm).continuousWithinAt
  · by_cases hyO : y ∈ O
    · exact Or.inl ⟨hOA y hy.1 hyO, hy.2⟩
    · exact Or.inr hyO

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  (hs : ∀ p ∈ (univ ×ˢ (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 0) : Set (Circle × (ℝ × ℝ))),
    IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) (𝓡 3) ∞
      (fun q => c (b (q.1, projIcc 0 1 zero_le_one q.2.1), q.2.2)) p)
include hs

omit hc hb [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The smooth box read on `Circle × ℂ`. -/
theorem isLocalDiffeomorphAt_bandMap {p : Circle × ℂ} (hp : p ∈ openBox) :
    IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (bandMap b c) p :=
  (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.1)
    (Complex.equivRealProdCLM.toDiffeomorph.isLocalDiffeomorph p.2)).comp (K := 𝓡 3) (P := M)
      (g := fun q : Circle × (ℝ × ℝ) => c (b (q.1, projIcc 0 1 zero_le_one q.2.1), q.2.2))
      (hs (p.1, (p.2.re, p.2.im)) ⟨mem_univ _, hp.2⟩)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The turn is smooth inside the first piece off the middle circle. -/
theorem contMDiffAt_bandTurn (k : ℤ) {x : M} (hx : x ∈ interior H₁ \ bandKnot b c) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (bandTurn b c k) x := by
  by_cases h : x ∈ bandMap b c '' turnBox
  · obtain ⟨p, hp, rfl⟩ := h
    have ht := im_neg_of_mem_interior hc hx.1
    have hpo : p ∈ openBox := ⟨mem_univ _, ⟨by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩,
      ⟨by linarith [hp.2.2.1], ht⟩⟩
    have hp0 : p.2 ≠ rectCentre := fun e => hx.2 ⟨p, ⟨mem_univ _, e⟩, rfl⟩
    have hl := isLocalDiffeomorphAt_bandMap hs hpo
    have hinv : hl.localInverse (bandMap b c p) = p :=
      hl.localInverse_left_inv hl.localInverse_mem_target
    have hsm : ContMDiffAt (𝓡 3) (𝓡 3) ∞
        (bandMap b c ∘ bandRot k ∘ hl.localInverse) (bandMap b c p) := by
      have hrp : bandRot k p ∈ openBox := ⟨mem_univ _, hpo.2⟩
      refine (ContMDiffAt.comp_of_eq (isLocalDiffeomorphAt_bandMap hs hrp).contMDiffAt
        ((contMDiffAt_bandRot k hp0).comp_of_eq (hl.contmdiffOn_localInverse.contMDiffAt
          (hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source)) hinv) ?_)
      rw [Function.comp_apply, hinv]
    refine hsm.congr_of_eventuallyEq ?_
    have hcont : ContinuousAt hl.localInverse (bandMap b c p) :=
      (hl.contmdiffOn_localInverse.contMDiffAt
        (hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source)).continuousAt
    filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source,
      hcont.preimage_mem_nhds (by rw [hinv]; exact isOpen_openBox.mem_nhds hpo)] with y hy hy'
    conv_lhs => rw [← hl.localInverse_right_inv hy]
    exact bandTurn_bandMap hc hb k (openBox_subset hy')
  · exact contMDiffAt_id.congr_of_eventuallyEq (bandTurn_eventuallyEq_id hc hb k h)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The turn is a local diffeomorphism inside the first piece off the middle circle. -/
theorem isLocalDiffeomorphAt_bandTurn (k : ℤ) {x : M} (hx : x ∈ interior H₁ \ bandKnot b c) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (bandTurn b c k) x :=
  ⟨{ toFun := bandTurn b c k
     invFun := bandTurn b c (-k)
     source := interior H₁ \ bandKnot b c
     target := interior H₁ \ bandKnot b c
     map_source' := fun _ h =>
       ⟨bandTurn_mem_interior hc hb _ h.1, bandTurn_notMem_bandKnot hc hb _ h.2⟩
     map_target' := fun _ h =>
       ⟨bandTurn_mem_interior hc hb _ h.1, bandTurn_notMem_bandKnot hc hb _ h.2⟩
     left_inv' := fun y _ => bandTurn_neg_bandTurn hc hb k y
     right_inv' := fun y _ => by simpa using bandTurn_neg_bandTurn hc hb (-k) y
     open_source := isOpen_interior.sdiff (isClosed_bandKnot hc hb)
     open_target := isOpen_interior.sdiff (isClosed_bandKnot hc hb)
     contMDiffOn_toFun := fun _ h => (contMDiffAt_bandTurn hc hb hs k h).contMDiffWithinAt
     contMDiffOn_invFun := fun _ h => (contMDiffAt_bandTurn hc hb hs (-k) h).contMDiffWithinAt },
    hx, fun _ _ => rfl⟩

/-- The turn keeps every orientation inside the first piece off the middle circle. -/
theorem preservesAt_bandTurn (oM : Manifold.Orientation (𝓡 3) M) (k : ℤ) {x : M}
    (hx : x ∈ interior H₁ \ bandKnot b c) : oM.PreservesAt oM (bandTurn b c k) x := by
  have hid : ∀ y, y ∉ bandMap b c '' turnBox → oM.PreservesAt oM (bandTurn b c k) y := fun y hy =>
    (oM.preservesAt_id y).congr_of_eventuallyEq (bandTurn_eventuallyEq_id hc hb k hy).symm
  by_cases h : x ∈ bandMap b c '' turnBox
  · obtain ⟨⟨z, w⟩, hp, rfl⟩ := h
    have ht : w.im < 0 := im_neg_of_mem_interior hc hx.1
    have hw : w ≠ rectCentre := fun e => hx.2 ⟨(z, w), ⟨mem_univ _, e⟩, rfl⟩
    obtain ⟨J, hJ, hJ01, hwJ, s, hsJ, hsout, hmid⟩ : ∃ J : Set ℝ, IsPreconnected J ∧
        J ⊆ Ioo (0 : ℝ) 1 ∧ w.re ∈ J ∧ ∃ s, s ∈ J ∧ (s < 1 / 10 ∨ 9 / 10 < s) ∧
          ∀ s' ∈ J, (⟨s', w.im⟩ : ℂ) ≠ rectCentre := by
      have hre : w.re ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩
      by_cases hi : w.im = -1 / 2
      · have hne : w.re ≠ 1 / 2 := fun e => hw (Complex.ext e hi)
        rcases lt_or_gt_of_ne hne with hl | hl
        · exact ⟨Ioo 0 (1 / 2), isPreconnected_Ioo, Ioo_subset_Ioo le_rfl (by norm_num),
            ⟨hre.1, hl⟩, 1 / 20, by norm_num, Or.inl (by norm_num),
            fun s' hs' e => hs'.2.ne (congrArg Complex.re e)⟩
        · exact ⟨Ioo (1 / 2) 1, isPreconnected_Ioo, Ioo_subset_Ioo (by norm_num) le_rfl,
            ⟨hl, hre.2⟩, 19 / 20, by norm_num, Or.inr (by norm_num),
            fun s' hs' e => hs'.1.ne' (congrArg Complex.re e)⟩
      · exact ⟨Ioo 0 1, isPreconnected_Ioo, subset_rfl, hre, 1 / 20, by norm_num,
          Or.inl (by norm_num), fun s' _ e => hi (congrArg Complex.im e)⟩
    have hti : w.im ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith [hp.2.2.1], ht⟩
    let γ : ℝ → M := fun s' => bandMap b c (z, ⟨s', w.im⟩)
    have hγc : Continuous γ := (continuous_bandMap hc hb).comp (continuous_const.prodMk
      (Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)))
    have hγ : ∀ s' ∈ J, γ s' ∈ interior H₁ \ bandKnot b c := fun s' hs' =>
      ⟨bandMap_mem_interior hc ht, fun ⟨q, ⟨_, hq⟩, e⟩ => hmid s' hs' <| by
        have hq' : q ∈ closedBox := ⟨mem_univ _, by
          rw [mem_singleton_iff.1 hq]
          norm_num [rectCentre, Complex.reProdIm]⟩
        have e' := injOn_bandMap hc hb hq'
          (openBox_subset (a := (z, (⟨s', w.im⟩ : ℂ))) ⟨mem_univ _, hJ01 hs', hti⟩) e
        exact (congrArg Prod.snd e').symm.trans hq⟩
    have h₀ : oM.PreservesAt oM (bandTurn b c k) (γ s) := hid _ fun ⟨q, hq, e⟩ => by
      have e' := congrArg (fun r : Circle × ℂ => r.2.re)
        (injOn_bandMap hc hb (turnBox_subset hq)
          (openBox_subset (a := (z, (⟨s, w.im⟩ : ℂ))) ⟨mem_univ _, hJ01 hsJ, hti⟩) e)
      simp only at e'
      rcases hsout with hs' | hs' <;> linarith [hq.2.1.1, hq.2.1.2]
    exact h₀.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      (hJ.image γ hγc.continuousOn)
      (by rintro _ ⟨s', hs', rfl⟩; exact isLocalDiffeomorphAt_bandTurn hc hb hs k (hγ s' hs'))
      ⟨s, hsJ, rfl⟩ ⟨w.re, hwJ, rfl⟩
  · exact hid x h

end Embedded

end FiniteTypeFoundations.Regluing
