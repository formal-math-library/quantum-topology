/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Tangle.IsotopyExtension
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Isotopies of a box by homeomorphisms

An isotopy of the box of a tangle that fixes the boundary of the box, through homeomorphisms of
space.  No stage needs to be smooth, so such an isotopy can lift an arc that is tangent to a face
of the box off this face.

## Main definitions

* `Checks.TangleBoxIsotopy.IsContinuousIsotopyRel`: isotopies of a set that fix its boundary.

## Main results

* `Checks.TangleBoxIsotopy.IsContinuousIsotopyRel.comp`,
  `Checks.TangleBoxIsotopy.IsContinuousIsotopyRel.exists_reverse`: isotopies can be run one after
  the other and backwards.
* `Checks.TangleBoxIsotopy.isContinuousIsotopyRel_vertical`: vertical motions of the box.
* `Checks.TangleBoxIsotopy.exists_continuous_inverse`: continuous families of inverses.
-/

open Set TangleB
open scoped ContDiff

namespace Checks.TangleBoxIsotopy

variable {a c : ℕ}

/-- An isotopy of the subset `B` of space that fixes the boundary of `B`: homeomorphisms `H u` of
space, jointly continuous in the time `u` and the point, that start at the identity, map `B` onto
itself and fix the frontier of `B` pointwise. -/
def IsContinuousIsotopyRel (B : Set (ℝ × ℝ × ℝ)) (H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop :=
  Continuous (fun p : ℝ × (ℝ × ℝ × ℝ) => H p.1 p.2) ∧ (∀ x, H 0 x = x) ∧
    ∀ u, IsHomeomorph (H u) ∧ H u '' B = B ∧ ∀ x ∈ frontier B, H u x = x

/-- Isotopies can be run one after the other, each with its own clock. -/
theorem IsContinuousIsotopyRel.comp {B : Set (ℝ × ℝ × ℝ)} {H H' : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hH : IsContinuousIsotopyRel B H) (hH' : IsContinuousIsotopyRel B H') {ρ ρ' : ℝ → ℝ}
    (hρ : Continuous ρ) (hρ' : Continuous ρ') (h0 : ρ 0 = 0) (h0' : ρ' 0 = 0) :
    IsContinuousIsotopyRel B fun u x => H' (ρ' u) (H (ρ u) x) := by
  refine ⟨hH'.1.comp ((hρ'.comp continuous_fst).prodMk
    (hH.1.comp ((hρ.comp continuous_fst).prodMk continuous_snd))), fun x => ?_,
    fun u => ⟨(hH'.2.2 _).1.comp (hH.2.2 _).1, ?_, fun x hx => ?_⟩⟩
  · beta_reduce
    rw [h0, h0', hH.2.1, hH'.2.1]
  · rw [← image_image (H' (ρ' u)) (H (ρ u)), (hH.2.2 _).2.1, (hH'.2.2 _).2.1]
  · beta_reduce
    rw [(hH.2.2 _).2.2 x hx, (hH'.2.2 _).2.2 x hx]

/-- An isotopy can be run backwards. -/
theorem IsContinuousIsotopyRel.exists_reverse {B : Set (ℝ × ℝ × ℝ)}
    {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hH : IsContinuousIsotopyRel B H) :
    ∃ K, IsContinuousIsotopyRel B K ∧ ∀ u x, K u (H 1 x) = H (1 - u) x := by
  obtain ⟨e, he⟩ : ∃ e : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ), ⇑e = H 1 :=
    ⟨(hH.2.2 1).1.homeomorph _, rfl⟩
  have hinv : ∀ x, e.symm (H 1 x) = x := fun x => by rw [← he, e.symm_apply_apply]
  refine ⟨fun u x => H (1 - u) (e.symm x), ⟨hH.1.comp ((continuous_const.sub continuous_fst).prodMk
    (e.symm.continuous.comp continuous_snd)), fun x => ?_,
    fun u => ⟨(hH.2.2 _).1.comp e.symm.isHomeomorph, ?_, fun x hx => ?_⟩⟩, fun u x => ?_⟩
  · beta_reduce
    rw [sub_zero, ← he, e.apply_symm_apply]
  · have h1 : e.symm '' B = B := by
      conv_lhs => rw [← (hH.2.2 1).2.1]
      rw [image_image, image_congr fun x _ => hinv x, image_id']
    rw [← image_image (H (1 - u)) e.symm, h1, (hH.2.2 _).2.1]
  · have h1 : e.symm x = x := by
      conv_lhs => rw [← (hH.2.2 1).2.2 x hx]
      exact hinv x
    beta_reduce
    rw [h1, (hH.2.2 _).2.2 x hx]
  · beta_reduce
    rw [hinv]

/-- An ambient isotopy relative to a set is in particular an isotopy by homeomorphisms. -/
theorem isContinuousIsotopyRel_of_isAmbientIsotopyRel {B : Set (ℝ × ℝ × ℝ)}
    {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hH : IsotopyExtension.IsAmbientIsotopyRel B H) :
    IsContinuousIsotopyRel B H := by
  refine ⟨hH.1.continuous, hH.2.1, fun u => ?_⟩
  obtain ⟨⟨K, hK, hl, hr⟩, hfix, hB, hBc⟩ := hH.2.2 u
  refine ⟨Homeomorph.isHomeomorph ⟨⟨H u, K, hl, hr⟩,
    (contDiff_stage_of_isAmbientIsotopyRel hH u).continuous, hK.continuous⟩, ?_, hfix⟩
  refine (image_subset_iff.2 hB).antisymm fun x hx => ⟨K x, ?_, hr x⟩
  by_contra hcon
  have := hBc hcon
  rw [hr x] at this
  exact this hx

/-- A continuous function that vanishes outside the open box and decreases slowly along vertical
lines moves the points of the box up and down by homeomorphisms. -/
theorem isContinuousIsotopyRel_vertical {w h : ℝ} {b : ℝ × ℝ × ℝ → ℝ} (hb : Continuous b)
    (h0 : ∀ p ∉ openBox w h, b p = 0) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ < 1)
    (hmono : ∀ (p : ℝ × ℝ × ℝ) (z : ℝ), p.2.2 ≤ z → b p - b (p.1, p.2.1, z) ≤ κ * (z - p.2.2))
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) (hρ0 : ρ 0 = 0) (hρI : ∀ u, ρ u ∈ Icc (0 : ℝ) 1) :
    IsContinuousIsotopyRel (closedBox w h) fun u p => (p.1, p.2.1, p.2.2 + ρ u * b p) := by
  refine ⟨by fun_prop, fun x => by beta_reduce; rw [hρ0, zero_mul, add_zero], fun u => ?_⟩
  beta_reduce
  obtain ⟨hr0, hr1⟩ := hρI u
  obtain ⟨r, hr⟩ : ∃ r, r = ρ u := ⟨_, rfl⟩
  rw [← hr] at hr0 hr1 ⊢
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, Ψ = fun p => (p.1, p.2.1, p.2.2 + r * b p) :=
    ⟨_, rfl⟩
  rw [← hΨ]
  have hΨp : ∀ p, Ψ p = (p.1, p.2.1, p.2.2 + r * b p) := fun p => by rw [hΨ]
  have hcont : Continuous Ψ := by rw [hΨ]; fun_prop
  have hfix : ∀ p ∉ openBox w h, Ψ p = p := fun p hp => by
    rw [hΨp, h0 p hp, mul_zero, add_zero]
  have hlt : ∀ (p : ℝ × ℝ × ℝ) (z : ℝ), p.2.2 < z →
      p.2.2 + r * b p < z + r * b (p.1, p.2.1, z) := by
    intro p z hz
    have h1 := hmono p z hz.le
    have h2 : r * (b p - b (p.1, p.2.1, z)) ≤ r * (κ * (z - p.2.2)) :=
      mul_le_mul_of_nonneg_left h1 hr0
    have h3 : r * (κ * (z - p.2.2)) ≤ 1 * (κ * (z - p.2.2)) :=
      mul_le_mul_of_nonneg_right hr1 (mul_nonneg hκ0 (sub_nonneg.2 hz.le))
    nlinarith
  have hinj : Function.Injective Ψ := by
    intro p q hpq
    rw [hΨp, hΨp] at hpq
    obtain ⟨e1, e23⟩ := Prod.mk.inj hpq
    obtain ⟨e2, e3⟩ := Prod.mk.inj e23
    have hq : q = (p.1, p.2.1, q.2.2) := by rw [e1, e2]
    have hp : p = (q.1, q.2.1, p.2.2) := by rw [← e1, ← e2]
    rcases lt_trichotomy p.2.2 q.2.2 with hl | hl | hl
    · have := hlt p q.2.2 hl
      rw [← hq] at this
      exact absurd e3 this.ne
    · rw [hq, ← hl]
    · have := hlt q p.2.2 hl
      rw [← hp] at this
      exact absurd e3 this.ne'
  have hsurj : ∀ q ∈ openBox w h, ∃ p ∈ openBox w h, Ψ p = q := by
    intro q hq
    have hh : 0 ≤ h := (hq.2.2.2.2.1.trans hq.2.2.2.2.2).le
    have hbot : ((q.1, q.2.1, 0) : ℝ × ℝ × ℝ) ∉ openBox w h := fun hc => lt_irrefl _ hc.2.2.2.2.1
    have htop : ((q.1, q.2.1, h) : ℝ × ℝ × ℝ) ∉ openBox w h := fun hc => lt_irrefl _ hc.2.2.2.2.2
    have hf : ContinuousOn (fun z : ℝ => z + r * b (q.1, q.2.1, z)) (Icc 0 h) := by
      refine Continuous.continuousOn ?_
      fun_prop
    have hmem : q.2.2 ∈ Icc ((0 : ℝ) + r * b (q.1, q.2.1, 0)) (h + r * b (q.1, q.2.1, h)) := by
      rw [h0 _ hbot, h0 _ htop, mul_zero, add_zero, add_zero]
      exact ⟨hq.2.2.2.2.1.le, hq.2.2.2.2.2.le⟩
    obtain ⟨z, hz, hzq⟩ := intermediate_value_Icc hh hf hmem
    have e : Ψ (q.1, q.2.1, z) = q := by
      rw [hΨp]
      exact Prod.ext rfl (Prod.ext rfl hzq)
    refine ⟨(q.1, q.2.1, z), ?_, e⟩
    by_contra hc
    rw [hfix _ hc] at e
    exact hc (by rw [e]; exact hq)
  have himage : Ψ '' closedBox w h = closedBox w h := by
    refine Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨p, hp, rfl⟩
      by_cases hpo : p ∈ openBox w h
      · by_contra hc
        have h1 : Ψ p ∉ openBox w h := fun h2 => hc (openBox_subset_closedBox w h h2)
        have h2 : Ψ p = p := hinj (hfix _ h1)
        exact h1 (by rw [h2]; exact hpo)
      · rwa [hfix p hpo]
    · by_cases hqo : q ∈ openBox w h
      · obtain ⟨p, hp, hpq⟩ := hsurj q hqo
        exact ⟨p, openBox_subset_closedBox w h hp, hpq⟩
      · exact ⟨q, hq, hfix q hqo⟩
  refine ⟨isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨hcont, fun C hC => ?_, hinj,
    fun q => ?_⟩, himage, fun x hx => (hΨp x).symm.trans (hfix x ?_)⟩
  · have e : Ψ '' C = Ψ '' (C ∩ closedBox w h) ∪ C \ openBox w h := by
      refine Subset.antisymm ?_ (union_subset (image_mono inter_subset_left) fun q hq =>
        ⟨q, hq.1, hfix q hq.2⟩)
      rintro _ ⟨p, hp, rfl⟩
      by_cases hpo : p ∈ openBox w h
      · exact Or.inl ⟨p, ⟨hp, openBox_subset_closedBox w h hpo⟩, rfl⟩
      · rw [hfix p hpo]
        exact Or.inr ⟨hp, hpo⟩
    rw [e]
    refine IsClosed.union ?_ (hC.sdiff ?_)
    · exact (((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_left hC).image
        hcont).isClosed
    · rw [← interior_closedBox]
      exact isOpen_interior
  · by_cases hqo : q ∈ openBox w h
    · obtain ⟨p, -, hpq⟩ := hsurj q hqo
      exact ⟨p, hpq⟩
    · exact ⟨q, hfix q hqo⟩
  · rw [frontier_closedBox] at hx
    exact hx.2

/-- The inverses of a continuous family of bijections of space that are the identity outside a
compact set form a continuous family. -/
theorem exists_continuous_inverse {B : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hB : Continuous fun q : ℝ × (ℝ × ℝ × ℝ) => B q.1 q.2) (hb : ∀ u, Function.Bijective (B u))
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (hfix : ∀ u, ∀ x ∉ K, B u x = x) :
    ∃ I : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, Continuous (fun q : ℝ × (ℝ × ℝ × ℝ) => I q.1 q.2) ∧
      (∀ u x, I u (B u x) = x) ∧ ∀ u x, B u (I u x) = x := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ × (ℝ × ℝ × ℝ) → ℝ × (ℝ × ℝ × ℝ), ∀ q, Φ q = (q.1, B q.1 q.2) :=
    ⟨_, fun _ => rfl⟩
  have hc : Continuous Φ := by
    rw [funext hΦ]
    exact continuous_fst.prodMk hB
  have hprop : IsProperMap Φ := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hc, fun Q hQ => ?_⟩
    refine ((hQ.image continuous_fst).prod ((hQ.image continuous_snd).union hK)).of_isClosed_subset
      (hQ.isClosed.preimage hc) fun q hq => ⟨?_, ?_⟩
    · exact ⟨Φ q, hq, by rw [hΦ]⟩
    · by_cases h : q.2 ∈ K
      · exact Or.inr h
      · exact Or.inl ⟨Φ q, hq, by rw [hΦ]; exact hfix _ _ h⟩
  have hbij : Function.Bijective Φ := by
    refine ⟨fun q q' h => ?_, fun q => ?_⟩
    · rw [hΦ, hΦ] at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      rw [h1] at h2
      exact Prod.ext h1 ((hb _).1 h2)
    · obtain ⟨x, hx⟩ := (hb q.1).2 q.2
      exact ⟨(q.1, x), by rw [hΦ]; exact Prod.ext rfl hx⟩
  have hhom : IsHomeomorph Φ :=
    isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨hc, hprop.isClosedMap, hbij⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ × (ℝ × ℝ × ℝ) ≃ₜ ℝ × (ℝ × ℝ × ℝ), ⇑e = Φ := ⟨hhom.homeomorph _, rfl⟩
  have h1 : ∀ u x, e.symm (u, B u x) = (u, x) := fun u x => by
    rw [e.symm_apply_eq, he, hΦ]
  refine ⟨fun u x => (e.symm (u, x)).2, continuous_snd.comp e.symm.continuous, fun u x => ?_,
    fun u x => ?_⟩
  · beta_reduce
    rw [h1]
  · obtain ⟨y, rfl⟩ := (hb u).2 x
    beta_reduce
    rw [h1]

/-- The end points of the arcs of tangles that follow maps of space fixing the boundary of the box
do not move. -/
theorem hasFixedEnds_of_forall_eq {F : ℝ → TangleB a c} {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hH : ∀ u, IsHomeomorph (H u) ∧
      H u '' closedBox (F 0).width (F 0).height = closedBox (F 0).width (F 0).height ∧
      ∀ x ∈ frontier (closedBox (F 0).width (F 0).height), H u x = x)
    (harc : ∀ u i, ∀ t ∈ Icc (0 : ℝ) 1, (F u).arc i t = H u ((F 0).arc i t)) : HasFixedEnds F := by
  have hfix : ∀ u, ∀ x ∈ endLines (F 0).width (F 0).height, H u x = x := fun u x hx =>
    (hH u).2.2 x (endLines_subset_frontier (F 0).height_pos hx)
  exact fun u i => ⟨by rw [harc u i 0 ⟨le_rfl, zero_le_one⟩, hfix u _ ((F 0).arc_zero_mem i)],
    by rw [harc u i 1 ⟨zero_le_one, le_rfl⟩, hfix u _ ((F 0).arc_one_mem i)]⟩

end Checks.TangleBoxIsotopy
