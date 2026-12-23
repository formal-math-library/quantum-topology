/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Inverse
import Canon.DefectTQFT.Proofs.PL.Main
import Canon.DefectTQFT.Proofs.PL.Transfer
import Canon.Lemmas.DefectTQFT.PL.RelativeChains
import Canon.Other.Proofs.Lemmas.Manifold.PL.ConeExtension
import Canon.Other.Proofs.Lemmas.Manifold.PL.SquareHemisphere

/-!
# Coneable discs

A piecewise linear homeomorphism that keeps the vertices of the boundary gives a common
subdivision.  A complex with piecewise affine coordinates on a hemisphere, whose points on the
equator are those supported in `P`, is so joined to the cone on its part in `P`: it is coneable.

## Main definitions

* `FieldTheoryResults.RelTop.conePart`: the cone on the part in `P` of a complex.

## Main results

* `FieldTheoryResults.RelTop.haveCommonSubdivision_of_plHomeomorph`: the common subdivision.
* `FieldTheoryResults.RelTop.exists_coneCoordinates`: coordinates on the hemisphere for the cone.
* `FieldTheoryResults.RelTop.isConeable_of_hemisphere`: coneable discs.
-/

open Finset Pachner DefectTQFT
open Canon (IsPiecewiseAffineOn IsPiecewiseAffineBijOn geometricRealization closedSimplex
  squareGauge coneOver)
open Canon.Stellar (baseFaces)
open scoped Classical

noncomputable section

namespace FieldTheoryResults.RelTop

variable {α β V : Type*} [Fintype α] [Fintype β] [DecidableEq V] [Infinite V] {P : Finset V}
  {L : AbstractSimplicialComplex α} {K : AbstractSimplicialComplex β}

/-- **A piecewise linear homeomorphism with equal supports at the boundary gives a common
subdivision.** -/
theorem haveCommonSubdivision_of_plHomeomorph (φ : α ↪ V) (ψ : β ↪ V)
    (g : Canon.PLHomeomorph L K)
    (hagree : ∀ x ∈ geometricRealization L,
      (univ.filter (x · ≠ 0)).image φ ⊆ P ∨ (univ.filter (g.toFun x · ≠ 0)).image ψ ⊆ P →
        (univ.filter (x · ≠ 0)).image φ = (univ.filter (g.toFun x · ≠ 0)).image ψ) :
    HaveCommonSubdivision P (rename φ (baseFaces L)) (rename ψ (baseFaces K)) := by
  obtain ⟨A, car, car', ι, ι', p, hι, hι', hA, hA', hpos⟩ :=
    exists_positionedSubdivision (P := P) φ ψ g
  refine ⟨A, car, car', ι, ι', hι, hι', hA, hA', fun x hx hor => ?_⟩
  rw [hpos.car_eq x hx, hpos.car'_eq x hx] at hor ⊢
  exact hagree _ (hpos.mem_realization x hx) hor

/-- A closed simplex is compact. -/
theorem isCompact_closedSimplex {ι : Type*} [Fintype ι] (s : Finset ι) :
    IsCompact (closedSimplex s) := by
  refine (isCompact_stdSimplex ℝ ι).of_isClosed_subset ?_ fun x hx => hx.1
  have : closedSimplex s = stdSimplex ℝ ι ∩ ⋂ v ∈ {v | v ∉ s}, {x | x v = 0} := by
    ext x
    simp [closedSimplex]
  rw [this]
  exact (isClosed_stdSimplex ℝ ι).inter
    (isClosed_biInter fun v _ => isClosed_eq (continuous_apply v) continuous_const)

omit [Infinite V] in
/-- A piecewise affine bijection on a realisation can be turned round. -/
theorem exists_symm_realization {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F]
    {t : Set F} {f : (α → ℝ) → F}
    (hf : IsPiecewiseAffineBijOn f (geometricRealization L) t) :
    ∃ g, IsPiecewiseAffineBijOn g t (geometricRealization L) ∧
      Set.InvOn g f (geometricRealization L) t := by
  have hconv : ∀ s : Finset α, Convex ℝ (closedSimplex s) := fun s x hx y hy a b ha hb hab =>
    ⟨convex_stdSimplex ℝ α hx.1 hy.1 ha hb hab, fun v hv => by simp [hx.2 v hv, hy.2 v hv]⟩
  have : Finite L.faces := Finite.of_injective _ Subtype.val_injective
  refine Canon.Ends.exists_symm (C := fun s : L.faces => closedSimplex (s : Finset α))
    (fun s => hconv _) (fun s => isCompact_closedSimplex _) ?_ hf
  rw [geometricRealization, Set.biUnion_eq_iUnion]

variable (φ : α ↪ V) (P L)

/-- The cone on the part in `P` of a complex. -/
def conePart : AbstractSimplicialComplex (Option {i // φ i ∈ P}) where
  faces := {s | s.Nonempty ∧ (eraseNone s).map (Function.Embedding.subtype _) ∈ baseFaces L}
  isRelLowerSet_faces := fun {s} hs => ⟨hs.1, fun t hts ht => ⟨ht, by
    refine (isFiniteComplex_of_isComplex
      (PreAbstractSimplicialComplex.isComplex_baseFaces L)).mem_of_subset hs.2 ?_
    exact Finset.map_subset_map.2 fun x hx => mem_eraseNone.2 (hts (mem_eraseNone.1 hx))⟩⟩
  singleton_mem := fun v => ⟨singleton_nonempty v, by
    cases v with
    | none => exact Or.inl (by ext; simp)
    | some i =>
      rw [show eraseNone {(some i : Option {i // φ i ∈ P})} = {i} by ext; simp, map_singleton]
      exact Or.inr (L.singleton_mem _)⟩

/-- A point of the part in `P` as a point of the complex, with zeros elsewhere. -/
def extendPart : (Option {i // φ i ∈ P} → ℝ) →L[ℝ] α → ℝ :=
  ContinuousLinearMap.pi fun i =>
    if h : φ i ∈ P then ContinuousLinearMap.proj (some ⟨i, h⟩) else 0

/-- The base of the cone on the part in `P`. -/
def coneBase : Set (Option {i // φ i ∈ P} → ℝ) :=
  {y ∈ geometricRealization (conePart P L φ) | y none = 0}

/-- The tip of the cone on the part in `P`. -/
def coneTip : Option {i // φ i ∈ P} → ℝ := fun o => o.elim 1 fun _ => 0

variable {φ P L}

omit [Infinite V] [Fintype α] in
theorem extendPart_apply (y : Option {i // φ i ∈ P} → ℝ) (j : α) :
    extendPart P φ y j = if h : φ j ∈ P then y (some ⟨j, h⟩) else 0 := by
  simp only [extendPart, ContinuousLinearMap.pi_apply]
  split_ifs <;> simp

omit [Infinite V] [Fintype α] in
theorem extendPart_apply_coe (y : Option {i // φ i ∈ P} → ℝ) (j : {i // φ i ∈ P}) :
    extendPart P φ y j.1 = y (some j) := by
  rw [extendPart_apply, dif_pos j.2]

omit [Infinite V] in
theorem image_support_extendPart_subset (y : Option {i // φ i ∈ P} → ℝ) :
    (univ.filter (extendPart P φ y · ≠ 0)).image φ ⊆ P := fun w hw => by
  obtain ⟨j, hj, rfl⟩ := mem_image.1 hw
  by_contra hP
  exact (mem_filter.1 hj).2 (by rw [extendPart_apply, dif_neg hP])

omit [Infinite V] in
theorem sum_eq_none_add_sum_extendPart (y : Option {i // φ i ∈ P} → ℝ) :
    ∑ o, y o = y none + ∑ j, extendPart P φ y j := by
  rw [Fintype.sum_option]
  congr 1
  exact Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
    (fun j hj => by rw [extendPart_apply, dif_neg fun h => hj ⟨⟨j, h⟩, rfl⟩])
    fun j => (extendPart_apply_coe y j).symm

omit [Infinite V] [DecidableEq V] in
theorem mem_baseFaces_conePart (s : Finset (Option {i // φ i ∈ P})) :
    s ∈ baseFaces (conePart P L φ) ↔
      (eraseNone s).map (Function.Embedding.subtype _) ∈ baseFaces L := by
  refine ⟨?_, fun h => s.eq_empty_or_nonempty.imp id fun hs => ⟨hs, h⟩⟩
  rintro (rfl | hs)
  exacts [Or.inl (by ext; simp), hs.2]

omit [Infinite V] in
/-- Renamed, it is the cone on the part in `P`. -/
theorem rename_conePart {d : V} (hd : d ∉ univ.image φ) (ψ : Option {i // φ i ∈ P} ↪ V)
    (hnone : ψ none = d) (hsome : ∀ i, ψ (some i) = φ i.1) :
    rename ψ (baseFaces (conePart P L φ)) = coneOn d (boundaryPart P (rename φ (baseFaces L))) := by
  have key : ∀ s : Finset (Option {i // φ i ∈ P}), (s.image ψ).erase d =
      ((eraseNone s).map (Function.Embedding.subtype _)).image φ := fun s => by
    ext w
    simp only [mem_erase, mem_image, mem_map, mem_eraseNone]
    constructor
    · rintro ⟨hne, (_ | i), hi, rfl⟩
      exacts [absurd hnone hne, ⟨i.1, ⟨i, hi, rfl⟩, (hsome i).symm⟩]
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨fun e => hd (e ▸ mem_image_of_mem φ (mem_univ _)), some i, hi, hsome i⟩
  ext t
  rw [mem_coneOn, mem_boundaryPart]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [key]
    refine ⟨⟨_, (mem_baseFaces_conePart s).1 hs, rfl⟩, fun w hw => ?_⟩
    simp only [mem_image, mem_map] at hw
    obtain ⟨_, ⟨i, -, rfl⟩, rfl⟩ := hw
    exact i.2
  · rintro ⟨⟨u, hu, hut : u.image φ = t.erase d⟩, htP⟩
    let s : Finset (Option {i // φ i ∈ P}) := univ.filter fun o => ψ o ∈ t
    have hst : s.image ψ = t := by
      ext w
      simp only [s, mem_image, mem_filter, mem_univ, true_and]
      refine ⟨fun ⟨o, ho, e⟩ => e ▸ ho, fun hw => ?_⟩
      rcases eq_or_ne w d with rfl | hne
      · exact ⟨none, hnone ▸ hw, hnone⟩
      · obtain ⟨i, -, rfl⟩ := mem_image.1 (hut.ge (mem_erase.2 ⟨hne, hw⟩))
        exact ⟨some ⟨i, htP (mem_erase.2 ⟨hne, hw⟩)⟩, (hsome _).symm ▸ hw, hsome _⟩
    refine ⟨s, (mem_baseFaces_conePart s).2 ?_, hst⟩
    have e : ((eraseNone s).map (Function.Embedding.subtype _)).image φ = u.image φ := by
      rw [← key, hst, hut]
    rwa [image_injective φ.injective e]

omit [Infinite V] in
theorem extendPart_mem {y : Option {i // φ i ∈ P} → ℝ} (hy : y ∈ coneBase P L φ) :
    extendPart P φ y ∈ geometricRealization L := by
  obtain ⟨hy, hy0⟩ := hy
  obtain ⟨s, hs, ⟨hpos, hone⟩, hsupp⟩ := Set.mem_iUnion₂.1 hy
  have hne : ((eraseNone s).map (Function.Embedding.subtype _)).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, map_eq_empty] at h
    have : ∑ o, y o = 0 := sum_eq_zero fun o _ => by
      cases o with
      | none => exact hy0
      | some j => exact hsupp _ fun hj => by simpa [h] using mem_eraseNone.2 hj
    linarith
  refine Set.mem_iUnion₂.2 ⟨_, hs.2.resolve_left hne.ne_empty, ⟨fun j => ?_, ?_⟩, fun j hj => ?_⟩
  · rw [extendPart_apply]
    split_ifs with h
    exacts [hpos _, le_rfl]
  · have := sum_eq_none_add_sum_extendPart y
    linarith
  · rw [extendPart_apply]
    split_ifs with h
    · exact hsupp _ fun h' => hj (mem_map.2 ⟨⟨j, h⟩, mem_eraseNone.2 h', rfl⟩)
    · rfl

omit [Infinite V] in
/-- A point supported in `P` comes from the base of the cone. -/
theorem exists_coneBase_eq {x : α → ℝ} (hx : x ∈ geometricRealization L)
    (hP : (univ.filter (x · ≠ 0)).image φ ⊆ P) :
    ∃ y ∈ coneBase P L φ, extendPart P φ y = x := by
  let y : Option {i // φ i ∈ P} → ℝ := fun o => o.elim 0 fun j => x j.1
  obtain ⟨s, hs, ⟨hpos, hone⟩, hsupp⟩ := Set.mem_iUnion₂.1 hx
  have hfl : extendPart P φ y = x := funext fun j => by
    rw [extendPart_apply]
    split_ifs with h
    · rfl
    · by_contra hx'
      exact h (hP (mem_image_of_mem φ (mem_filter.2 ⟨mem_univ j, Ne.symm hx'⟩)))
  have hsum : ∑ o, y o = 1 := by
    rw [sum_eq_none_add_sum_extendPart, hfl]
    simp [y, hone]
  let s' : Finset (Option {i // φ i ∈ P}) := univ.filter fun o => y o ≠ 0
  refine ⟨y, ⟨Set.mem_iUnion₂.2 ⟨s', ⟨?_, ?_⟩, ⟨fun o => ?_, hsum⟩, fun o ho => ?_⟩, rfl⟩, hfl⟩
  · by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    have : ∑ o, y o = 0 := sum_eq_zero fun o _ => by
      by_contra ho
      exact notMem_empty o (hn ▸ mem_filter.2 ⟨mem_univ o, ho⟩)
    linarith
  · refine (isFiniteComplex_of_isComplex
      (PreAbstractSimplicialComplex.isComplex_baseFaces L)).mem_of_subset (Or.inr hs) ?_
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_map.1 hj
    by_contra h
    exact (mem_filter.1 (mem_eraseNone.1 hi)).2 (hsupp _ h)
  · cases o with
    | none => exact le_rfl
    | some j => exact hpos _
  · by_contra h
    exact ho (mem_filter.2 ⟨mem_univ o, h⟩)

omit [Infinite V] in
theorem isCompact_coneBase : IsCompact (coneBase P L φ) := by
  have : IsCompact (geometricRealization (conePart P L φ)) := by
    refine (Set.toFinite (conePart P L φ).faces).isCompact_biUnion fun s _ => ?_
    exact isCompact_closedSimplex s
  exact this.inter_right (isClosed_eq (continuous_apply none) continuous_const)

omit [Infinite V] in
/-- The realisation of the cone is the cone from the tip over its base. -/
theorem coneOver_coneBase (hne : (coneBase P L φ).Nonempty) :
    coneOver (coneTip P φ) (coneBase P L φ) = geometricRealization (conePart P L φ) := by
  refine Set.Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨⟨y, s⟩, ⟨⟨hy, hy0⟩, hs⟩, rfl⟩
    obtain ⟨u, hu, hyu, hsupp⟩ := Set.mem_iUnion₂.1 hy
    refine Set.mem_iUnion₂.2 ⟨insert none u, ⟨insert_nonempty _ _, ?_⟩, ?_, fun o ho => ?_⟩
    · rw [show eraseNone (insert none u) = eraseNone u by ext; simp]
      exact hu.2
    · have htip : coneTip P φ ∈ stdSimplex ℝ (Option {i // φ i ∈ P}) :=
        ⟨fun o => by cases o <;> simp [coneTip], by rw [Fintype.sum_option]; simp [coneTip]⟩
      exact (convex_stdSimplex ℝ _).add_smul_sub_mem htip hyu hs
    · obtain ⟨ho1, ho2⟩ : o ≠ none ∧ o ∉ u := by simpa [not_or] using ho
      cases o with
      | none => exact absurd rfl ho1
      | some j =>
        show coneTip P φ (some j) + s * (y (some j) - coneTip P φ (some j)) = 0
        rw [show y (some j) = 0 from hsupp _ ho2]
        simp [coneTip]
  · obtain ⟨u, hu, ⟨hpos, hone⟩, hsupp⟩ := Set.mem_iUnion₂.1 hy
    rw [Fintype.sum_option] at hone
    have hs0 : 0 ≤ 1 - y none := by
      have : 0 ≤ ∑ j : {i // φ i ∈ P}, y (some j) := sum_nonneg fun j _ => hpos _
      linarith
    rcases hs0.eq_or_lt with h0 | hs
    · obtain ⟨b, hb⟩ := hne
      refine ⟨(b, 0), ⟨hb, le_rfl, zero_le_one⟩, ?_⟩
      show coneTip P φ + (0 : ℝ) • (b - coneTip P φ) = y
      funext o
      cases o with
      | none => simp [coneTip]; linarith
      | some j =>
        have := (sum_eq_zero_iff_of_nonneg fun j _ => hpos _).1
          (show ∑ j : {i // φ i ∈ P}, y (some j) = 0 by linarith) j (mem_univ j)
        simp [coneTip, this]
    set r := 1 - y none with hr
    let y' : Option {i // φ i ∈ P} → ℝ := fun o => o.elim 0 fun j => y (some j) / r
    have hy'sum : ∑ o, y' o = 1 := by
      rw [Fintype.sum_option]
      simp only [y', Option.elim_none, Option.elim_some, zero_add, ← Finset.sum_div]
      rw [show ∑ j : {i // φ i ∈ P}, y (some j) = r by linarith, div_self hs.ne']
    refine ⟨(y', r), ⟨⟨Set.mem_iUnion₂.2 ⟨u, hu, ⟨fun o => ?_, hy'sum⟩, fun o ho => ?_⟩, rfl⟩,
      hs.le, by linarith [hpos none]⟩, ?_⟩
    · cases o with
      | none => exact le_rfl
      | some j => exact div_nonneg (hpos _) hs.le
    · cases o with
      | none => rfl
      | some j => simp [y', hsupp _ ho]
    · show coneTip P φ + r • (y' - coneTip P φ) = y
      funext o
      cases o with
      | none => simp [y', coneTip, r]
      | some j => simp [y', coneTip]; field_simp

/-- A point of the segment from the pole to a point of the equator. -/
theorem pole_add_smul {w : Fin 3 → ℝ} (hw : w 0 = 0) (s : ℝ) :
    ![1, 0, 0] + s • (w - ![1, 0, 0]) = ![1 - s, s * w 1, s * w 2] := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  fin_cases i <;> simp [hw, sub_eq_add_neg]

/-- The segments from the pole to the equator lie on the square sphere. -/
theorem squareGauge_pole_segment {w : Fin 3 → ℝ} (h0 : w 0 = 0) (h1 : squareGauge w = 1) {c : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    squareGauge (![1 - c, c * w 1, c * w 2] : Fin 3 → ℝ) = 1 := by
  have e : (![(![1 - c, c * w 1, c * w 2] : Fin 3 → ℝ) 1,
      (![1 - c, c * w 1, c * w 2] : Fin 3 → ℝ) 2]) = c • ![w 1, w 2] :=
    funext fun i => by fin_cases i <;> simp
  rw [squareGauge, e, norm_smul, show ‖![w 1, w 2]‖ = 1 by simpa [squareGauge, h0] using h1,
    Real.norm_eq_abs, abs_of_nonneg hc.1]
  simp [abs_of_nonneg (sub_nonneg.2 hc.2)]

omit [Infinite V] in
/-- Coordinates on the hemisphere give such coordinates on the cone, equal on the base. -/
theorem exists_coneCoordinates {f : (α → ℝ) → Fin 3 → ℝ}
    (hf : IsPiecewiseAffineBijOn f (geometricRealization L) {y | squareGauge y = 1 ∧ 0 ≤ y 0})
    (hzero : ∀ x ∈ geometricRealization L, f x 0 = 0 ↔ (univ.filter (x · ≠ 0)).image φ ⊆ P) :
    ∃ h, IsPiecewiseAffineBijOn h (geometricRealization (conePart P L φ))
        {y | squareGauge y = 1 ∧ 0 ≤ y 0} ∧
      ∀ y ∈ coneBase P L φ, h y = f (extendPart P φ y) := by
  have hne : (coneBase P L φ).Nonempty := by
    have hg : squareGauge (![0, 1, 0] : Fin 3 → ℝ) = 1 := by
      have h1 : (![(![0, 1, 0] : Fin 3 → ℝ) 1, (![0, 1, 0] : Fin 3 → ℝ) 2]) = Pi.single 0 1 :=
        funext fun i => by fin_cases i <;> simp
      rw [squareGauge, h1]
      simp [Pi.norm_single]
    obtain ⟨x, hx, hfx⟩ := hf.bijOn.surjOn (show (![0, 1, 0] : Fin 3 → ℝ) ∈ _ from ⟨hg, le_rfl⟩)
    obtain ⟨y, hy, -⟩ := exists_coneBase_eq hx ((hzero x hx).1 (by rw [hfx]; rfl))
    exact ⟨y, hy⟩
  have hfP : IsPiecewiseAffineOn (f ∘ extendPart P φ) (coneBase P L φ) :=
    hf.isPiecewiseAffineOn.comp (Canon.isPiecewiseAffineOn_continuousAffineMap
      (extendPart P φ).toContinuousAffineMap _) fun y hy => extendPart_mem hy
  let ℓ : (Option {i // φ i ∈ P} → ℝ) →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ _ 1 -
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option {i // φ i ∈ P} => ℝ)
      none).toContinuousAffineMap
  have hℓ : ∀ y, ℓ y = 1 - y none := fun y => by simp [ℓ]
  have hnone : ∀ y ∈ coneBase P L φ, ∀ s : ℝ,
      (coneTip P φ + s • (y - coneTip P φ)) none = 1 - s := fun y hy s => by
    simp [coneTip, hy.2]
    ring
  obtain ⟨h, hh, hval⟩ := Canon.exists_isPiecewiseAffineOn_coneOver isCompact_coneBase hfP
    (coneTip P φ) (![1, 0, 0] : Fin 3 → ℝ) (Λ := {ℓ}) (Set.finite_singleton ℓ)
    (fun y hy => ⟨ℓ, rfl, by simp [hℓ, coneTip], by rw [hℓ, hy.2, sub_zero]⟩)
    (fun y hy z hz s hs t ht e => by
      have hst : s = t := by
        have h1 := congrFun e none
        rw [hnone y hy, hnone z hz] at h1
        linarith
      subst hst
      exact ⟨sub_left_injective (smul_right_injective _ hs.1.ne' (add_left_cancel e)), rfl⟩)
  have heq : ∀ y ∈ coneBase P L φ, f (extendPart P φ y) 0 = 0 := fun y hy =>
    (hzero _ (extendPart_mem hy)).2 (image_support_extendPart_subset y)
  refine ⟨h, coneOver_coneBase hne ▸ ⟨hh, ?_, ?_, ?_⟩, fun y hy => ?_⟩
  · rintro _ ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩
    rw [hval y hy s hs, Function.comp_apply, pole_add_smul (heq y hy)]
    exact ⟨squareGauge_pole_segment (heq y hy) (hf.bijOn.mapsTo (extendPart_mem hy)).1 hs,
      sub_nonneg.2 hs.2⟩
  · rintro _ ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩ _ ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩ e
    simp only at e ⊢
    rw [hval y hy s hs, hval z hz t ht, Function.comp_apply, Function.comp_apply] at e
    have hst : s = t := by
      have := congrFun e 0
      rw [pole_add_smul (heq y hy), pole_add_smul (heq z hz)] at this
      simpa using this
    subst hst
    rcases hs.1.eq_or_lt with rfl | hs0
    · simp
    · have h1 : f (extendPart P φ y) = f (extendPart P φ z) :=
        sub_left_injective (smul_right_injective _ hs0.ne' (add_left_cancel e))
      have h2 := hf.bijOn.injOn (extendPart_mem hy) (extendPart_mem hz) h1
      obtain rfl : y = z := funext fun o => by
        cases o with
        | none => exact hy.2.trans hz.2.symm
        | some j => rw [← extendPart_apply_coe y, ← extendPart_apply_coe z, h2]
      rfl
  · rintro x ⟨hx1, hx0⟩
    have hn : ‖![x 1, x 2]‖ = 1 - x 0 := by
      rw [squareGauge, abs_of_nonneg hx0] at hx1
      linarith
    have hnn := norm_nonneg ![x 1, x 2]
    rcases (show (0 : ℝ) ≤ 1 - x 0 by linarith).eq_or_lt with h0 | hs
    · have hz : (![x 1, x 2] : Fin 2 → ℝ) = 0 := norm_eq_zero.1 (by linarith)
      obtain ⟨b, hb⟩ := hne
      refine ⟨coneTip P φ + (0 : ℝ) • (b - coneTip P φ),
        Canon.add_smul_mem_coneOver hb (by simp), ?_⟩
      rw [hval b hb 0 (by simp), zero_smul, add_zero]
      funext i
      fin_cases i
      · simp; linarith
      · simpa using (congrFun hz 0).symm
      · simpa using (congrFun hz 1).symm
    · set r := 1 - x 0 with hr
      have hw : squareGauge (![0, x 1 / r, x 2 / r] : Fin 3 → ℝ) = 1 := by
        have e : (![(![0, x 1 / r, x 2 / r] : Fin 3 → ℝ) 1,
            (![0, x 1 / r, x 2 / r] : Fin 3 → ℝ) 2]) = r⁻¹ • ![x 1, x 2] :=
          funext fun i => by fin_cases i <;> simp [div_eq_inv_mul]
        rw [squareGauge, e, norm_smul, hn, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs)]
        simp [hs.ne']
      obtain ⟨z, hz, hzw⟩ := hf.bijOn.surjOn (show (![0, x 1 / r, x 2 / r] : Fin 3 → ℝ) ∈ _ from
        ⟨hw, le_rfl⟩)
      obtain ⟨b, hb, hzb⟩ := exists_coneBase_eq hz ((hzero z hz).1 (by rw [hzw]; rfl))
      refine ⟨coneTip P φ + r • (b - coneTip P φ),
        Canon.add_smul_mem_coneOver hb ⟨hs.le, by linarith⟩, ?_⟩
      rw [hval _ hb r ⟨hs.le, by linarith⟩, Function.comp_apply, hzb, hzw, pole_add_smul rfl]
      funext i
      fin_cases i
      · simp [r]
      · simpa using mul_div_cancel₀ (x 1) hs.ne'
      · simpa using mul_div_cancel₀ (x 2) hs.ne'
  · have := hval y hy 1 ⟨zero_le_one, le_rfl⟩
    rwa [one_smul, add_sub_cancel, one_smul, add_sub_cancel] at this

/-- **A complex with coordinates on a hemisphere is coneable over its part on the equator.** -/
theorem isConeable_of_hemisphere (φ : α ↪ V) {f : (α → ℝ) → Fin 3 → ℝ}
    (hf : IsPiecewiseAffineBijOn f (geometricRealization L) {y | squareGauge y = 1 ∧ 0 ≤ y 0})
    (hzero : ∀ x ∈ geometricRealization L, f x 0 = 0 ↔ (univ.filter (x · ≠ 0)).image φ ⊆ P) :
    IsConeable P (rename φ (baseFaces L)) := by
  obtain ⟨d, hd⟩ := exists_notMem (P ∪ univ.image φ)
  rw [mem_union, not_or] at hd
  obtain ⟨hdP, hdφ⟩ := hd
  let ψ : Option {i // φ i ∈ P} ↪ V := ⟨fun o => o.elim d fun i => φ i.1, by
    rintro (_ | i) (_ | j) h
    exacts [rfl, absurd (mem_image.2 ⟨j.1, mem_univ _, h.symm⟩) hdφ,
      absurd (mem_image.2 ⟨i.1, mem_univ _, h⟩) hdφ, congrArg some (Subtype.ext (φ.injective h))]⟩
  obtain ⟨h, hbij, hbase⟩ := exists_coneCoordinates hf hzero
  obtain ⟨hi, hhi, hhinv⟩ := exists_symm_realization hbij
  obtain ⟨fi, hfi, hfinv⟩ := exists_symm_realization hf
  let g : Canon.PLHomeomorph L (conePart P L φ) :=
    { toFun := hi ∘ f
      invFun := fi ∘ h
      mapsTo := hhi.bijOn.mapsTo.comp hf.bijOn.mapsTo
      mapsTo_inv := hfi.bijOn.mapsTo.comp hbij.bijOn.mapsTo
      leftInvOn := fun x hx => by
        show fi (h (hi (f x))) = x
        rw [hhinv.2 (hf.bijOn.mapsTo hx), hfinv.1 hx]
      rightInvOn := fun y hy => by
        show hi (f (fi (h y))) = y
        rw [hfinv.2 (hbij.bijOn.mapsTo hy), hhinv.1 hy]
      isPiecewiseAffineOn := hhi.isPiecewiseAffineOn.comp hf.isPiecewiseAffineOn hf.bijOn.mapsTo
      isPiecewiseAffineOn_inv :=
        hfi.isPiecewiseAffineOn.comp hbij.isPiecewiseAffineOn hbij.bijOn.mapsTo }
  have hsub : HaveCommonSubdivision P (rename φ (baseFaces L))
      (rename ψ (baseFaces (conePart P L φ))) := by
    refine haveCommonSubdivision_of_plHomeomorph φ ψ g fun x hx hor => ?_
    have hxP : (univ.filter (x · ≠ 0)).image φ ⊆ P := by
      refine hor.elim id fun hy => ?_
      have hgB : hi (f x) ∈ coneBase P L φ := ⟨g.mapsTo hx, by
        by_contra hne
        exact hdP (hy (mem_image.2 ⟨none, mem_filter.2 ⟨mem_univ _, hne⟩, rfl⟩))⟩
      have e : f x = f (extendPart P φ (hi (f x))) := by
        rw [← hbase _ hgB, hhinv.2 (hf.bijOn.mapsTo hx)]
      rw [hf.bijOn.injOn hx (extendPart_mem hgB) e]
      exact image_support_extendPart_subset _
    obtain ⟨y, hy, hyx⟩ := exists_coneBase_eq hx hxP
    have hg : g.toFun x = y := by
      show hi (f x) = y
      conv_lhs => rw [← hyx, ← hbase _ hy]
      exact hhinv.1 hy.1
    rw [hg, ← hyx]
    ext w
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hjP : φ j ∈ P := by
        by_contra hjP
        exact hj (by rw [extendPart_apply, dif_neg hjP])
      exact ⟨some ⟨j, hjP⟩, by rwa [← extendPart_apply_coe y ⟨j, hjP⟩], rfl⟩
    · rintro ⟨(_ | j), hj, rfl⟩
      exacts [absurd hy.2 hj, ⟨j.1, by rwa [extendPart_apply_coe], rfl⟩]
  rw [rename_conePart hdφ ψ rfl fun _ => rfl] at hsub
  exact hsub.isConeable hdP
    ((isFiniteComplex_of_isComplex (PreAbstractSimplicialComplex.isComplex_baseFaces L)).rename φ)

end FieldTheoryResults.RelTop

end
