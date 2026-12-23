/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Tangle.CarrierInvariance
import Canon.Lemmas.Tangle.IsotopyExtension
import Canon.Lemmas.Tangle.JunctionPull
import Canon.Lemmas.Tangle.MorseFamily
import Canon.Lemmas.Tangle.OfStrands
import Canon.Lemmas.Tangle.RigidCollar

/-!
# Isotopy of tangles and isotopy of the box

The page calls two tangles in one box fixed-end isotopic when a boundary-fixing isotopy of the box
carries one to the other, and isotopic when this happens after a rescaling of a box.  The library
speaks of smooth families of tangles with fixed end points instead.  For tangles none of whose
arcs is tangent to a face of the box at an end point the relations are the same.  An isotopy of the
box keeps this property, a family of tangles need not: a strand that arrives tangentially on the
bottom face belongs to the family of a vertical strand, and no isotopy of the box relates the two.

## Main definitions

* `Checks.TangleBoxIsotopy.HasTransverseEnds`: no arc is tangent to a face at an end point.
* `Checks.TangleBoxIsotopy.IsBoxIsotopic`: a boundary-fixing isotopy of the box carries one tangle
  to the other.

## Main results

* `Checks.TangleBoxIsotopy.fixedEndIsotopic_iff_isBoxIsotopic`
* `Checks.TangleBoxIsotopy.isotopicB_iff_exists_isBoxIsotopic`
* `Checks.TangleBoxIsotopy.exists_fixedEndIsotopic_not_isBoxIsotopic`

## See more

* S. Chmutov, S. Duzhin, J. Mostovoy, *Introduction to Vassiliev knot invariants*, §1.7.1
-/

open Set TangleB
open scoped ContDiff

namespace Checks.TangleBoxIsotopy

variable {a c : ℕ}

/-- No arc of the tangle is tangent to the top or the bottom face of the box at an end point. -/
def HasTransverseEnds (T : TangleB a c) : Prop :=
  ∀ i, (deriv (T.arc i) 0).2.2 ≠ 0 ∧ (deriv (T.arc i) 1).2.2 ≠ 0

/-- The last stage of a boundary-fixing isotopy of the box of `T` carries `T` to `T'`, up to an
orientation-preserving change of parametrisation.  The stages of the isotopy are diffeomorphisms
of space that preserve the box. -/
def IsBoxIsotopic (T T' : TangleB a c) : Prop :=
  ∃ H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
    IsotopyExtension.IsAmbientIsotopyRel (closedBox T.width T.height) H ∧
    ∃ T₁ : TangleB a c, T₁.width = T.width ∧ T₁.height = T.height ∧
      (∀ i t, T₁.arc i t = H 1 (T.arc i t)) ∧ (∀ j t, T₁.circle j t = H 1 (T.circle j t)) ∧
      T₁.IsReparam T'

/-- Tangles related by an isotopy of the box are fixed-end isotopic. -/
theorem IsBoxIsotopic.fixedEndIsotopic {T T' : TangleB a c} (h : IsBoxIsotopic T T') :
    T.FixedEndIsotopic T' := by
  obtain ⟨H, hH, T₁, hw, hh, harc, hcirc, hre⟩ := h
  exact fixedEndIsotopic_of_isAmbientIsotopyRel_of_isReparam T T₁ T' H hH hw hh harc hcirc hre

/-- A change of parametrisation is the constant isotopy of the box. -/
theorem isBoxIsotopic_of_isReparam {T T' : TangleB a c} (h : T.IsReparam T') :
    IsBoxIsotopic T T' :=
  ⟨fun _ x => x, IsotopyExtension.IsAmbientIsotopyRel.refl _, T, rfl, rfl, fun _ _ => rfl,
    fun _ _ => rfl, h⟩

/-- Isotopies of the box can be run one after the other. -/
theorem IsBoxIsotopic.trans {T T' T'' : TangleB a c} (h : IsBoxIsotopic T T')
    (h' : IsBoxIsotopic T' T'') : IsBoxIsotopic T T'' := by
  obtain ⟨H, hH, T₁, hw, hh, harc, hcirc, hre⟩ := h
  obtain ⟨H', hH', T₁', hw', hh', harc', hcirc', hre'⟩ := h'
  have ew : T.width = T'.width := hw.symm.trans hre.fixedEndIsotopic.width_eq
  have eh : T.height = T'.height := hh.symm.trans hre.fixedEndIsotopic.height_eq
  rw [← ew, ← eh] at hH'
  have hc := hH.comp hH'
  refine ⟨fun u x => H' u (H u x), hc, T.stageImage _ hc 1, rfl, rfl, fun _ _ => rfl,
    fun _ _ => rfl, IsReparam.trans ?_ hre'⟩
  refine hre.of_comp (H' 1) (ew.trans hw'.symm) (eh.trans hh'.symm) (fun i t => ?_) (fun j t => ?_)
    (fun i t _ => harc' i t) hcirc'
  · rw [harc]
    rfl
  · rw [hcirc]
    rfl

/-- Isotopies of the box can be run backwards. -/
theorem IsBoxIsotopic.symm {T T' : TangleB a c} (h : IsBoxIsotopic T T') :
    IsBoxIsotopic T' T := by
  obtain ⟨H, hH, T₁, hw, hh, harc, hcirc, hre⟩ := h
  obtain ⟨K, hK, hKH⟩ := hH.exists_reverse
  have ew : T.width = T'.width := hw.symm.trans hre.fixedEndIsotopic.width_eq
  have eh : T.height = T'.height := hh.symm.trans hre.fixedEndIsotopic.height_eq
  rw [ew, eh] at hK
  refine ⟨K, hK, T'.stageImage K hK 1, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  refine hre.symm.of_comp (K 1) ew.symm eh.symm (fun _ _ => rfl) (fun _ _ => rfl)
    (fun i t _ => ?_) (fun j t => ?_)
  · rw [harc, hKH]
  · rw [hcirc, hKH]

/-- Tangency to the faces does not depend on the parametrisation. -/
theorem HasTransverseEnds.of_isReparam {T T' : TangleB a c} (h : T.IsReparam T')
    (hT : HasTransverseEnds T) : HasTransverseEnds T' := by
  obtain ⟨σ, τ, φ, ψ, hre⟩ := h
  intro k
  obtain ⟨i, rfl⟩ := σ.surjective k
  rw [hre.deriv_arc_eq i ⟨le_rfl, zero_le_one⟩, hre.deriv_arc_eq i ⟨zero_le_one, le_rfl⟩,
    hre.arc_zero, hre.arc_one]
  exact ⟨mul_ne_zero ((hre.arc_diffeo i).deriv_pos 0).ne' (hT i).1,
    mul_ne_zero ((hre.arc_diffeo i).deriv_pos 1).ne' (hT i).2⟩

/-- An isotopy of the box that fixes its boundary does not make an arc tangent to a face. -/
theorem IsBoxIsotopic.hasTransverseEnds {T T' : TangleB a c} (h : IsBoxIsotopic T T')
    (hT : HasTransverseEnds T) : HasTransverseEnds T' := by
  obtain ⟨H, hH, T₁, -, -, harc, -, hre⟩ := h
  have key : ∀ i t, T.arc i t ∈ endLines T.width T.height → (deriv (T.arc i) t).2.2 ≠ 0 →
      (deriv (T₁.arc i) t).2.2 ≠ 0 := by
    intro i t hp hv
    have e : T₁.arc i = (T.stageImage H hH 1).arc i := funext fun t => harc i t
    rw [e, T.deriv_stageImage_arc H hH 1 i t]
    exact fderiv_snd_snd_ne_zero T.height_pos hp
      ((contDiff_stage_of_isAmbientIsotopyRel hH 1).differentiable (by simp) _)
      (hH.2.2 1).2.1 (fderiv_stage_injective_of_isAmbientIsotopyRel hH 1 _) hv
  exact HasTransverseEnds.of_isReparam hre fun i =>
    ⟨key i 0 (T.arc_zero_mem i) (hT i).1, key i 1 (T.arc_one_mem i) (hT i).2⟩

/-- Arcs that are vertical near their end points are not tangent to the faces there. -/
theorem hasTransverseEnds_of_hasVerticalEnds {T : TangleB a c} (hT : T.HasVerticalEnds) :
    HasTransverseEnds T := by
  intro i
  obtain ⟨ε, hε, h⟩ := hT i
  refine ⟨fun h0 => T.arc_deriv_ne_zero i 0 ⟨le_rfl, zero_le_one⟩ ?_,
    fun h0 => T.arc_deriv_ne_zero i 1 ⟨zero_le_one, le_rfl⟩ ?_⟩
  · obtain ⟨h1, h2⟩ := h 0 (Or.inl ⟨le_rfl, hε.le⟩)
    exact Prod.ext h1 (Prod.ext h2 h0)
  · obtain ⟨h1, h2⟩ := h 1 (Or.inr ⟨by linarith, le_rfl⟩)
    exact Prod.ext h1 (Prod.ext h2 h0)

/-- A tangle with transverse ends is carried by an isotopy of the box to a tangle whose arcs are
vertical near their end points. -/
theorem exists_isBoxIsotopic_hasVerticalEnds {T : TangleB a c} (hT : HasTransverseEnds T) :
    ∃ T' : TangleB a c, IsBoxIsotopic T T' ∧ T'.HasVerticalEnds := by
  obtain ⟨ρ, hρ, hsep⟩ := exists_pull_radius T hT
  obtain ⟨r₀, hr₀, hd⟩ := exists_pos_forall_le_dist_of_injective T.endPoint_injective
  obtain ⟨r, hr, h1, h2⟩ : ∃ r : ℝ, 0 < r ∧ 6 * r ≤ r₀ ∧ 3 * r ≤ ρ :=
    ⟨min (r₀ / 6) (ρ / 3), by positivity, by linarith [min_le_left (r₀ / 6) (ρ / 3)],
      by linarith [min_le_right (r₀ / 6) (ρ / 3)]⟩
  obtain ⟨H, hH⟩ := exists_isPull T.endPoint hr fun e e' hne => h1.trans (hd e e' hne)
  have hend : ∀ i, (∃ e, T.arc i 0 = T.endPoint e) ∧ ∃ e, T.arc i 1 = T.endPoint e :=
    fun i => ⟨⟨(i, false), (T.endPoint_false i).symm⟩, (i, true), (T.endPoint_true i).symm⟩
  have hbox : ∀ e, (T.endPoint e).1 ∈ Ioo 0 T.width ∧ (T.endPoint e).2.1 ∈ Ioo (-1 : ℝ) 1 := by
    intro e
    obtain ⟨x0, x1, y, -⟩ := T.endPoint_mem_endLines e
    rw [y]
    exact ⟨⟨x0, x1⟩, by norm_num, by norm_num⟩
  have hc : ∀ u ∈ Icc (0 : ℝ) 1, T.IsCarriedBy (H u) := fun u hu =>
    hH.isCarriedBy T hbox hend
      (fun e q hq q' hq' hd hd' => (hsep e).1 q hq q' hq' (hd.trans_le h2) (hd'.trans_le h2))
      (fun e q hq hd => (hsep e).2 q hq (hd.trans_le h2)) hu
  have hσ : ∀ s : ℝ, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hjoint : ∀ γ : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ γ →
      ContDiff ℝ ∞ fun p : ℝ × ℝ => H (Real.smoothTransition p.1) (γ p.2) := fun γ hγ =>
    hH.contDiff.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      (hγ.comp contDiff_snd))
  refine ⟨(hc 1 ⟨zero_le_one, le_rfl⟩).image,
    (exists_transverse_family_iff_exists_isAmbientIsotopyRel T _ hT).1
      ⟨fun s => (hc _ (hσ s)).image, ⟨fun _ => rfl, fun _ => rfl,
        fun i => hjoint _ (T.arc_contDiff i), fun j => hjoint _ (T.circle_contDiff j)⟩,
        fun s i => ?_, fun s i => ?_, ?_, ?_⟩, hH.hasVerticalEnds_image hend _⟩
  · simp only [IsCarriedBy.image_arc, (hc _ (hσ s)).arc_zero, (hc _ (hσ s)).arc_one,
      (hc _ (hσ 0)).arc_zero, (hc _ (hσ 0)).arc_one, and_self]
  · rw [IsCarriedBy.deriv_image_arc, IsCarriedBy.deriv_image_arc, hH.fderiv_snd_snd,
      hH.fderiv_snd_snd]
    exact hT i
  · refine isReparam_of_eqOn rfl rfl (fun i t _ => ?_) (fun j t => ?_)
    · rw [IsCarriedBy.image_arc, Real.smoothTransition.zero, hH.zero]
    · rw [IsCarriedBy.image_circle, Real.smoothTransition.zero, hH.zero]
  · refine isReparam_of_eqOn rfl rfl (fun i t _ => ?_) (fun j t => ?_)
    · rw [IsCarriedBy.image_arc, IsCarriedBy.image_arc, Real.smoothTransition.one]
    · rw [IsCarriedBy.image_circle, IsCarriedBy.image_circle, Real.smoothTransition.one]

/-- **Fixed-end isotopy is isotopy of the box.**  Two tangles in one box, none of whose arcs is
tangent to a face at an end point, are fixed-end isotopic exactly when a boundary-fixing isotopy
of the box carries the first to the second.  The members of the family in between may have arcs
tangent to the faces. -/
theorem fixedEndIsotopic_iff_isBoxIsotopic {T T' : TangleB a c} (hT : HasTransverseEnds T)
    (hT' : HasTransverseEnds T') : T.FixedEndIsotopic T' ↔ IsBoxIsotopic T T' := by
  refine ⟨fun h => ?_, IsBoxIsotopic.fixedEndIsotopic⟩
  obtain ⟨S, hS, hv⟩ := exists_isBoxIsotopic_hasVerticalEnds hT
  obtain ⟨S', hS', hv'⟩ := exists_isBoxIsotopic_hasVerticalEnds hT'
  refine hS.trans (IsBoxIsotopic.trans ?_ hS'.symm)
  obtain ⟨F, hF, hE, h0, h1⟩ := (hS.fixedEndIsotopic.symm.trans h).trans hS'.fixedEndIsotopic
  obtain ⟨G, hG, hGE, hG0, hG1, η, ζ, hcol⟩ := exists_isCollared_family hF hE
    (h0.hasVerticalEnds hv) (h1.symm.hasVerticalEnds hv')
  refine (exists_transverse_family_iff_exists_isAmbientIsotopyRel S S'
    (hasTransverseEnds_of_hasVerticalEnds hv)).1 ⟨G, hG, hGE, fun s =>
      hasTransverseEnds_of_hasVerticalEnds (hcol.hasVerticalEnds s), ?_, ?_⟩
  · rwa [hG0 0 le_rfl]
  · rwa [hG1 1 le_rfl]

/-- A rescaling `(x, y, z) ↦ (f x, y, g z)` of the box does not make an arc tangent to a face. -/
theorem HasTransverseEnds.of_isRescaling {T T' : TangleB a c} (h : T.IsRescaling T')
    (hT : HasTransverseEnds T) : HasTransverseEnds T' := by
  obtain ⟨f, g, hf, hg, -, -, -, -, harc, -⟩ := h
  have key : ∀ i t, (deriv (T.arc i) t).2.2 ≠ 0 → (deriv (T'.arc i) t).2.2 ≠ 0 := by
    intro i t h0
    have hd := hasDerivAt_coords
      ((T.arc_contDiff i).differentiable (by simp)).differentiableAt.hasDerivAt (t := t)
    have hd' := hasDerivAt_coords
      ((T'.arc_contDiff i).differentiable (by simp)).differentiableAt.hasDerivAt (t := t)
    have e : (fun t => (T'.arc i t).2.2) = g ∘ fun t => (T.arc i t).2.2 :=
      funext fun t => by rw [harc]; rfl
    have h1 := (hg.hasDerivAt (T.arc i t).2.2).comp t hd.2.2
    rw [← e] at h1
    rw [hd'.2.2.unique h1]
    exact mul_ne_zero (hg.deriv_pos _).ne' h0
  exact fun i => ⟨key i 0 (hT i).1, key i 1 (hT i).2⟩

/-- **Isotopy of tangles.**  Two tangles, none of whose arcs is tangent to a face at an end point,
are isotopic exactly when, after a rescaling of their boxes, a boundary-fixing isotopy of the box
carries one to the other. -/
theorem isotopicB_iff_exists_isBoxIsotopic {T T' : TangleB a c} (hT : HasTransverseEnds T)
    (hT' : HasTransverseEnds T') : T.IsotopicB T' ↔
      ∃ S S' : TangleB a c, T.IsRescaling S ∧ T'.IsRescaling S' ∧ IsBoxIsotopic S S' := by
  constructor
  · intro h
    obtain ⟨S, hS, hiso⟩ := h.exists_rescaling
    have hid : T'.IsRescaling T' := ⟨fun x => x, fun x => x, isIncrDiffeo_id, isIncrDiffeo_id, rfl,
      rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    exact ⟨S, T', hS, hid, (fixedEndIsotopic_iff_isBoxIsotopic (.of_isRescaling hS hT) hT').1 hiso⟩
  · rintro ⟨S, S', hS, hS', h⟩
    exact (hS.isotopic.trans h.fixedEndIsotopic.isotopic).trans hS'.isotopic.symm

/-! ### A strand that is tangent to a face -/

/-- The curve from `(1/2, 0, 0)` to `(1/2, 0, 1)` that leaves the bottom face vertically for
`l = 0` and tangentially for `l = 1`. -/
noncomputable def bendCurve (l t : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + l * (t * (1 - t)), 0, (1 - l) * t + l * t ^ 2)

/-- The velocity of the curve. -/
theorem deriv_bendCurve (l t : ℝ) :
    deriv (bendCurve l) t = (l * (1 - 2 * t), 0, 1 - l + 2 * l * t) := by
  have h1 : HasDerivAt (fun t : ℝ => 1 / 2 + l * (t * (1 - t))) (l * (1 - 2 * t)) t := by
    have := (((hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_sub 1)).const_mul l).const_add
      (1 / 2)
    exact this.congr_deriv (by ring)
  have h3 : HasDerivAt (fun t : ℝ => (1 - l) * t + l * t ^ 2) (1 - l + 2 * l * t) t := by
    have := ((hasDerivAt_id' t).const_mul (1 - l)).add ((hasDerivAt_pow 2 t).const_mul l)
    exact this.congr_deriv (by norm_num; ring)
  exact (h1.prodMk ((hasDerivAt_const t 0).prodMk h3)).deriv

/-- The height along the curve is strictly increasing on the unit interval. -/
theorem bendCurve_height_strictMonoOn {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (fun t => (bendCurve l t).2.2) (Icc 0 1) := by
  intro s hs t ht hst
  show (1 - l) * s + l * s ^ 2 < (1 - l) * t + l * t ^ 2
  have h : (1 - l) * t + l * t ^ 2 - ((1 - l) * s + l * s ^ 2) =
      (t - s) * (1 - l + l * (t + s)) := by ring
  have h2 : 0 < 1 - l + l * (t + s) := by
    rcases hl.2.lt_or_eq with h1 | h1
    · nlinarith [mul_nonneg hl.1 (add_nonneg ht.1 hs.1)]
    · rw [h1]
      linarith [hs.1]
  nlinarith [mul_pos (sub_pos.2 hst) h2]

/-- The strand along the curve, in the box of width and height `1`. -/
noncomputable def bendStrand (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1) : TangleB 1 0 :=
  ofStrands 1 1 one_pos one_pos (fun _ => bendCurve l)
    (fun _ => by
      unfold bendCurve
      fun_prop)
    (fun _ t ht h0 => by
      rw [deriv_bendCurve] at h0
      have h1 : l * (1 - 2 * t) = 0 := congrArg Prod.fst h0
      have h2 : 1 - l + 2 * l * t = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
      nlinarith [hl.1, hl.2])
    (fun i i' s hs t ht h => ⟨Subsingleton.elim i i',
      (bendCurve_height_strictMonoOn hl).injOn hs ht (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h)⟩)
    (fun _ t ht => by
      have hm := bendCurve_height_strictMonoOn hl
      have h0 := hm ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
      have h1 := hm ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht.2
      simp only [bendCurve] at h0 h1
      have h2 : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.2 ht.2)
      have h3 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * t - 1)]
      refine ⟨?_, ?_, by norm_num [bendCurve], by norm_num [bendCurve], ?_, ?_⟩ <;>
        simp only [bendCurve]
      · nlinarith [hl.1]
      · nlinarith [hl.1, hl.2]
      · linarith
      · linarith)
    (fun _ => by norm_num [bendCurve, endLines])
    (fun _ => by norm_num [bendCurve, endLines])

/-- **A family of tangles can make a strand tangent to a face, an isotopy of the box cannot.**
The vertical strand over `(1/2, 0)` is fixed-end isotopic to a strand that leaves the bottom face
tangentially, but no boundary-fixing isotopy of the box carries the one to the other. -/
theorem exists_fixedEndIsotopic_not_isBoxIsotopic :
    ∃ T T' : TangleB 1 0, (∀ t, T.arc 0 t = (1 / 2, 0, t)) ∧
      (∀ t, T'.arc 0 t = (1 / 2 + t * (1 - t), 0, t ^ 2)) ∧ T.FixedEndIsotopic T' ∧
      ¬ IsBoxIsotopic T T' := by
  have hσ : ∀ s : ℝ, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  refine ⟨bendStrand 0 ⟨le_rfl, zero_le_one⟩, bendStrand 1 ⟨zero_le_one, le_rfl⟩, fun t => ?_,
    fun t => ?_, ⟨fun s => bendStrand _ (hσ s), ⟨fun _ => rfl, fun _ => rfl, fun i => ?_,
      fun j => j.elim0⟩, fun s i => ?_, ?_, ?_⟩, fun h => ?_⟩
  · show bendCurve 0 t = _
    simp [bendCurve]
  · show bendCurve 1 t = _
    simp [bendCurve]
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ => bendCurve (Real.smoothTransition p.1) p.2
    have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    unfold bendCurve
    fun_prop
  · show bendCurve _ 0 = bendCurve _ 0 ∧ bendCurve _ 1 = bendCurve _ 1
    simp [bendCurve]
  · refine isReparam_of_eqOn rfl rfl (fun i t _ => ?_) fun j => j.elim0
    show bendCurve (Real.smoothTransition 0) t = bendCurve 0 t
    rw [Real.smoothTransition.zero]
  · refine isReparam_of_eqOn rfl rfl (fun i t _ => ?_) fun j => j.elim0
    show bendCurve 1 t = bendCurve (Real.smoothTransition 1) t
    rw [Real.smoothTransition.one]
  · refine (h.hasTransverseEnds (fun i => ?_) 0).1 ?_
    · show (deriv (bendCurve 0) 0).2.2 ≠ 0 ∧ (deriv (bendCurve 0) 1).2.2 ≠ 0
      simp [deriv_bendCurve]
    · show (deriv (bendCurve 1) 0).2.2 = 0
      simp [deriv_bendCurve]

end Checks.TangleBoxIsotopy
