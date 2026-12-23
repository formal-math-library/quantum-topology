/-
Heights that agree with a given one near the boundary, their fields and splitting sets.
-/
import Canon.Bridge.Proofs.Sutured.EndFlow.InteriorModel
import Canon.Lemmas.Manifold.MorseInvariance
import Canon.Other.Proofs.Lemmas.Manifold.Morse.Existence
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.PseudoGradient

/-!
# Morse heights relative to the boundary

A boundary pair is a height with a field tangent to the boundary along which it increases near
the boundary, the field vanishing on the boundary exactly at the two ends.  Heights and fields
that agree with it near the boundary are compared through splitting sets in the model of the
interior: the lower side of a cut that outside a compact set has the sign of the given height.

## Main definitions

* `Sutured.Moves.IsBoundaryPair ι v₀ g`: the height and field near the boundary.
* `Sutured.Moves.IsRelFunction ι g f`: a Morse height equal to `g` near the boundary.
* `Sutured.Moves.IsRelField ι v₀ f v`: a pseudo-gradient of `f` equal to `v₀` near the boundary.
* `Sutured.Moves.IsRelSplittingSet ι v₀ g f U`: the lower side of a cut of such a field.

## Main results

* `Sutured.Moves.IsRelFunction.finite_critical`: there are finitely many critical points.
* `Sutured.Moves.IsRelField.convexComb`: the fields of one height form a convex set.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.Moves

open Canon EndFlow

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {P : Type u} [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M}
  {v₀ v w : M → EuclideanSpace ℝ (Fin 3)} {g f : M → ℝ}

/-- A height with a field as they are near the boundary: the field is tangent to the boundary and
vanishes there exactly at the ends, and near the boundary the height increases along it. -/
structure IsBoundaryPair (ι : P → M) (v₀ : M → EuclideanSpace ℝ (Fin 3)) (g : M → ℝ) : Prop where
  /-- The map is a model of the interior. -/
  isInteriorModel : IsInteriorModel (n := 3) ι
  /-- The field is smooth. -/
  contMDiff_field : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
    fun q => (⟨q, v₀ q⟩ : TangentBundle (𝓡∂ 3) M)
  /-- The height is smooth. -/
  contMDiff_height : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g
  /-- The height is between the ends. -/
  abs_le : ∀ q, |g q| ≤ 1
  /-- The field is tangent to the boundary. -/
  tangent : ∀ q, (𝓡∂ 3).IsBoundaryPoint q → v₀ q 0 = 0
  /-- On the boundary the field vanishes exactly at the ends. -/
  eq_zero_iff : ∀ q, (𝓡∂ 3).IsBoundaryPoint q → (v₀ q = 0 ↔ |g q| = 1)
  /-- On the boundary the height increases along the field. -/
  increases_boundary : ∀ q, (𝓡∂ 3).IsBoundaryPoint q → v₀ q ≠ 0 →
    0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q (v₀ q))
  /-- In the interior near the boundary the height increases along the field. -/
  eventually_increases : ∀ᶠ y in cocompact P,
    0 < differential (𝓡 3) 𝓘(ℝ, ℝ) (g ∘ ι) y (pullField ι v₀ y)

/-- A height that is `g` near the boundary, strictly between the ends in the interior and a Morse
function there. -/
structure IsRelFunction (ι : P → M) (g f : M → ℝ) : Prop where
  /-- The height is smooth. -/
  contMDiff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f
  /-- Near the boundary it is the given height. -/
  eventuallyEq : f =ᶠ[𝓝ˢ ((𝓡∂ 3).boundary M)] g
  /-- In the interior it is strictly between the ends. -/
  abs_lt : ∀ y, |f (ι y)| < 1
  /-- In the interior it is a Morse function. -/
  isMorse : IsMorseFunction (𝓡 3) (f ∘ ι)

/-- A field that is the given one near the boundary and in the interior a pseudo-gradient. -/
structure IsRelField (ι : P → M) (v₀ : M → EuclideanSpace ℝ (Fin 3)) (f : M → ℝ)
    (v : M → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The field is smooth. -/
  contMDiff : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
    fun q => (⟨q, v q⟩ : TangentBundle (𝓡∂ 3) M)
  /-- Near the boundary it is the given field. -/
  eventuallyEq : v =ᶠ[𝓝ˢ ((𝓡∂ 3).boundary M)] v₀
  /-- In the interior it is a pseudo-gradient of the height. -/
  isPseudoGradient : IsPseudoGradient (f ∘ ι) (pullField ι v)

/-- Outside a compact set `h` has the sign of the given height. -/
def HasStandardEnd (ι : P → M) (g : M → ℝ) (h : P → ℝ) : Prop :=
  ∀ᶠ y in cocompact P, (h y < 0 ↔ g (ι y) < 0) ∧ (h y = 0 ↔ g (ι y) = 0)

/-- `U` is the lower side of a cut with standard end of a field of `f`, with the critical points
of index at most one, and only these, below it. -/
def IsRelSplittingSet (ι : P → M) (v₀ : M → EuclideanSpace ℝ (Fin 3)) (g f : M → ℝ) (U : Set P) :
    Prop :=
  ∃ v h, IsRelField ι v₀ f v ∧ IsSplitting (f ∘ ι) (pullField ι v) h ∧ HasStandardEnd ι g h ∧
    {y | h y < 0} = U

omit [IsManifold (𝓡 3) ∞ P] [IsManifold (𝓡∂ 3) ∞ M] in
/-- What holds near the boundary holds on the model outside a compact set. -/
theorem eventually_cocompact_of_boundary [CompactSpace M] (hι : IsInteriorModel (n := 3) ι) {p : M → Prop}
    (hp : ∀ᶠ q in 𝓝ˢ ((𝓡∂ 3).boundary M), p q) : ∀ᶠ y in cocompact P, p (ι y) := by
  obtain ⟨U, hU, hbU, hUp⟩ := mem_nhdsSet_iff_exists.1 hp
  have hK : IsCompact (ι ⁻¹' Uᶜ) := by
    refine hι.isOpenEmbedding.isInducing.isCompact_preimage' hU.isClosed_compl.isCompact
      fun q hq => ?_
    rw [hι.range_eq, ← ModelWithCorners.compl_boundary]
    exact fun hb => hq (hbU hb)
  exact mem_cocompact.2 ⟨_, hK, fun y hy => hUp (not_not.1 hy)⟩

namespace IsBoundaryPair

variable [CompactSpace M] (hB : IsBoundaryPair ι v₀ g)
include hB

omit [IsManifold (𝓡 3) ∞ P] in
/-- Near the boundary a height with the given germ increases along the given field. -/
theorem eventually_pos (hf : f =ᶠ[𝓝ˢ ((𝓡∂ 3).boundary M)] g) :
    ∀ᶠ y in cocompact P, 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) (f ∘ ι) y (pullField ι v₀ y) := by
  obtain ⟨U, hU, hbU, hfg⟩ := mem_nhdsSet_iff_exists.1 hf
  filter_upwards [hB.eventually_increases,
    eventually_cocompact_of_boundary hB.isInteriorModel (hU.mem_nhdsSet.2 hbU)] with y hy hyU
  have he : f ∘ ι =ᶠ[𝓝 y] g ∘ ι := by
    filter_upwards [(hU.preimage hB.isInteriorModel.contMDiff.continuous).mem_nhds hyU] with z hz
    exact hfg hz
  rwa [differential, he.mfderiv_eq]

omit [IsManifold (𝓡 3) ∞ P] in
/-- A height with the given germ has no critical point near the boundary. -/
theorem eventually_not_critical (hf : f =ᶠ[𝓝ˢ ((𝓡∂ 3).boundary M)] g) :
    ∀ᶠ y in cocompact P, ¬IsCriticalPoint (𝓡 3) (f ∘ ι) y :=
  (hB.eventually_pos hf).mono fun y hy hc => by
    rw [differential, hc.2] at hy
    exact lt_irrefl (0 : ℝ) hy

end IsBoundaryPair

/-- A relative Morse height has finitely many critical points. -/
theorem IsRelFunction.finite_critical [CompactSpace M] (hB : IsBoundaryPair ι v₀ g)
    (hf : IsRelFunction ι g f) : {y | IsCriticalPoint (𝓡 3) (f ∘ ι) y}.Finite := by
  obtain ⟨K, hK, hKc⟩ := mem_cocompact.1 (hB.eventually_not_critical hf.eventuallyEq)
  have hcf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f ∘ ι) := hf.isMorse.1
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover
    (fun x => {y | IsCriticalPoint (𝓡 3) (f ∘ ι) y → y = x}) fun x _ => by
      by_cases hx : IsCriticalPoint (𝓡 3) (f ∘ ι) x
      · have := (hf.isMorse.2 x hx).eventually_not_isCriticalPoint hcf
        rw [eventually_nhdsWithin_iff] at this
        exact this.mono fun y hy hc => by_contra fun hne => hy hne hc
      · have := ((continuous_const.prodMk continuous_id).tendsto x).eventually
          (eventually_not_isCriticalPoint (F := fun _ : ℝ => f ∘ ι) (hcf.comp contMDiff_snd)
            BoundarylessManifold.isInteriorPoint (p := (0 : ℝ)) hx)
        exact this.mono fun y hy hc => absurd hc hy
  refine t.finite_toSet.subset fun y hy => ?_
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (ht (by_contra fun h => hKc h hy))
  exact (hxy hy).symm ▸ hx

namespace IsRelField

/-- The field is tangent to the boundary. -/
theorem tangent (hB : IsBoundaryPair ι v₀ g) (hv : IsRelField ι v₀ f v) (q : M)
    (hq : (𝓡∂ 3).IsBoundaryPoint q) : v q 0 = 0 := by
  rw [show v q = v₀ q from hv.eventuallyEq.self_of_nhdsSet hq]
  exact hB.tangent q hq

/-- The pulled field is the given one outside a compact set. -/
theorem eventually_eq [CompactSpace M] (hι : IsInteriorModel (n := 3) ι) (hv : IsRelField ι v₀ f v) :
    ∀ᶠ y in cocompact P, pullField ι v y = pullField ι v₀ y :=
  (eventually_cocompact_of_boundary hι hv.eventuallyEq).mono fun _ hy => hι.pullField_congr hy

/-- The fields of one height form a convex set. -/
theorem convexComb (hι : IsInteriorModel (n := 3) ι) (hv : IsRelField ι v₀ f v)
    (hw : IsRelField ι v₀ f w) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    IsRelField ι v₀ f fun q => (1 - u) • v q + u • w q where
  contMDiff := hv.contMDiff.const_smul_section.add_section hw.contMDiff.const_smul_section
  eventuallyEq := by
    filter_upwards [hv.eventuallyEq, hw.eventuallyEq] with q hq hq'
    rw [hq, hq']
    module
  isPseudoGradient := by
    convert hv.isPseudoGradient.convexComb hw.isPseudoGradient h0 h1 using 2 with y
    apply hι.injective_mfderiv y
    refine (hι.mfderiv_pullField _ y).trans ?_
    refine Eq.trans ?_ (map_add _ _ _).symm
    refine congrArg₂ (· + ·) (Eq.trans ?_ (map_smul _ _ _).symm) (Eq.trans ?_ (map_smul _ _ _).symm)
    · exact congrArg ((1 - u) • ·) (hι.mfderiv_pullField v y).symm
    · exact congrArg (u • ·) (hι.mfderiv_pullField w y).symm

end IsRelField

end Sutured.Moves
