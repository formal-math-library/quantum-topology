/-
Lemmas only: the curves of one class in an open subset, with values in the skein.
-/
import Canon.Lemmas.BareCurves.Path.TotalSeries
import Canon.Lemmas.BareCurves.Value.AddedCurve
import Canon.Lemmas.BareCurves.Value.LocalValue
import Canon.Lemmas.BareCurves.Value.OpenClasses
import Canon.Lemmas.BareCurves.Value.SkeinSum

/-!
# The curves of one class in an open subset

If the curves of one class are those of one area, then the value of the curves of this class that
lie in an open subset is the value of the curves of this area there.

## Main definition

* `BareCurves.IsTermFunction B T`: the function `T` of curves gives the terms of the count.

## Main results

* `BareCurves.IsValue.isValueIn`: the value of the curves of one class in an open subset.
* `BareCurves.IsTotalSeries.isSkeinValueIn`: the value of all curves.
* `BareCurves.IsBraneSeries.isSkeinValueIn`: the value of the curves without closed components.

This file contains definitions for lemmas only.
-/

open AlgebraicTopology Manifold Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {F : Set ℂ}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}

section Class

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop} {i : M → X}
  (h : IsAdmissiblePath closes σ (fun _ => J) i) (hX : IsSmoothRetract 𝓘(ℝ, E) X)
  (hM : IsSmoothRetract (𝓡 3) M) {U : Set X} (hU : IsOpen U) (hU0 : U.Nonempty)
  (hU' : IsCompact (closure U)) {a : ℝ}
  (hcurves : ∃ K ⊆ U, IsCompact K ∧ ∀ u : BareMap (range i), u.IsHolomorphic (fun _ => J) →
    (∀ p, u.toFun p ∈ closure U) → area u σ = a → ∀ p, u.toFun p ∈ K)
  {A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2}
  (hA : ∀ u : BareMap (range i), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun →
    ∀ A', HasClass (range i) u.toFun A' → (area u σ = a ↔ A' = A))
  {v : ∀ m : M, TangentSpace (𝓡 3) m} (C : FourChain J i o v)

include h hX hM hU hU0 hU' hcurves hA

/-- **The curves of one class in an open subset**: let `x` be the value for the class `A` of a
function that agrees with `g` at the curves in the subset `U`, and vanishes at the others.  Then `x`
is the value of `g` in `U`. -/
theorem IsValue.isValueIn {V : Type*} [AddCommGroup V] [Module ℚ V] {n : ℤ}
    (hgood : ∀ ε > 0, ∃ Λ : StaticFamily σ J (range i), Λ.IsSmall ε ∧
      ∀ u ∈ Λ.solutions {A} n (), IsGood closes C Λ () u)
    {g : BareMap (range i) → V} (hg : IsCurveValueIn closes σ (fun _ => J) i U fun q => g q.2)
    (hg0 : ∀ u, eulerCharacteristic u.carrier < n → g u = 0) {f : BareMap (range i) → V}
    (hf : ∃ ε > 0, ∀ (u : BareMap (range i)) (J' : u.carrier → EndoField E X),
      (∀ p, IsWithin σ J ε (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p))) → u.IsHolomorphic J' →
      n ≤ eulerCharacteristic u.carrier → HasClass (range i) u.toFun A → IsClean E u →
      IsEdgeHolomorphic J u.toFun → C.IsTransverse u.toFun →
        ((∀ p, u.toFun p ∈ U) → f u = g u) ∧ (f u ≠ 0 → ∀ p, u.toFun p ∈ U))
    {x : V} (hx : IsValue closes {A} n σ J f x) : IsValueIn closes σ J i U a n g x := by
  obtain ⟨ε₀, hε₀, hf⟩ := hf
  obtain ⟨K, hKU, hK, hc⟩ := hcurves
  obtain ⟨x', hx'⟩ := exists_isValueIn (n := n) h hX hM hU hU0 hU' hK hKU
    (fun _ _ u hu huU _ hua => hc u hu huU hua) (T := fun q => g q.2) (fun _ _ => hg)
    fun q => hg0 q.2
  replace hx' : IsValueIn closes σ J i U a n g x' := hx' 0 ⟨le_rfl, zero_le_one⟩
  suffices h1 : x = x' from h1 ▸ @hx'
  obtain ⟨X', _, _, _, M', _, _, _, o', closes', σ', J', i', φ, ψ, hφ, hp⟩ :=
    exists_isOpenPart_of_isOpen h hU
  have h1 := (hp 0).sum_eq (s := {A}) (f := fun _ => f) (x := fun _ => x) (fun ε hε => ?_)
    (fun A' hA' => Finset.mem_singleton.1 hA' ▸ hx) (hx' (hp 0) hφ)
  · rwa [Finset.sum_singleton] at h1
  obtain ⟨Λ, hΛ, h2⟩ := hgood _ (lt_min hε hε₀)
  have hw {η : ℝ} (h3 : min ε ε₀ ≤ η) (u : BareMap (range i)) (l p x) :
      IsWithin σ J η x (Λ.branch () u l p x) (J x) :=
    isWithin_mono (h.isTamed 0) (lt_min hε hε₀).le h3 (hΛ () u l p x)
  have h4 (u) (hu : u ∈ Λ.solutions {A} n ()) :
      ((∀ p, u.toFun p ∈ U) → f u = g u) ∧ (f u ≠ 0 → ∀ p, u.toFun p ∈ U) := by
    obtain ⟨⟨l, hl⟩, hn, A', rfl, hu'⟩ := id hu
    exact hf u _ (fun p => hw (min_le_right _ _) u l p _) hl hn hu' (h2 u hu).1
      (isEdgeHolomorphic_of_mem_solutions (fun _ _ => rfl) hu) (h2 u hu).2.1
  refine ⟨Λ, fun t u l p x => hw (min_le_left _ _) u l p x, fun u hu => ?_,
    fun A' hA' u hu hne => ?_, fun u hn ⟨k, hk⟩ A' hA' => ?_⟩
  · rw [Finset.coe_singleton] at hu
    exact ⟨(h2 u hu).1, (h2 u hu).2.2⟩
  · rw [Finset.mem_singleton.1 hA'] at hu
    exact hφ ▸ (h4 u hu).2 hne
  · have hu := ((hp 0).isHolomorphic_push_iff.1 hk).1
    have hu' : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ ((hp 0).push u).toFun := hk.1
    have hcl (u v : BareMap (range i)) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun)
        (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun) (A) (h3 : HasClass (range i) u.toFun A)
        (h4 : HasClass (range i) v.toFun A) : area u σ = area v σ :=
      area_eq_of_hasClass hX hM h.isLagrangianEmbedding hu hv h3 h4
    refine ⟨?_, fun h5 => ?_⟩
    · rw [(hp 0).exists_mem_areaClass_iff hcl a hu, exists_mem_areaClass_iff hcl a hu',
        hA _ hu' A' hA', Finset.mem_singleton]
    · obtain rfl := Finset.mem_singleton.1 h5
      exact ((h4 _ ⟨⟨k, hk⟩, hn, A', rfl, hA'⟩).1 fun p => hφ.subset (mem_range_self _)).symm

/-- **The curves of one class in an open subset**, with values in the skein: let `x` be the value
for the class `A` of functions that agree with `T` at the curves in the subset `U`, and vanish at
the others.  Then `x` is the value of `T` in `U`. -/
theorem isSkeinValueIn_of_forall {T : BareMap (range i) → CountSkein F}
    (hT : IsCurveValue (fun _ => J) i o fun q => T q.2)
    (hT0 : ∀ u, T u ∈ orderSubgroup F (-eulerCharacteristic u.carrier))
    (hgood : ∀ n, ∀ ε > 0, ∃ Λ : StaticFamily σ J (range i), Λ.IsSmall ε ∧
      ∀ u ∈ Λ.solutions {A} n (), IsGood closes C Λ () u) {x : CompletedSkein F}
    (hx : ∀ (n : ℤ) (y : CountSkein F), x.1 (1 - n) = y → ∃ f : BareMap (range i) → CountSkein F,
      (∃ ε > 0, ∀ (u : BareMap (range i)) (J' : u.carrier → EndoField E X),
        (∀ p, IsWithin σ J ε (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p))) →
        u.IsHolomorphic J' → n ≤ eulerCharacteristic u.carrier → HasClass (range i) u.toFun A →
        IsClean E u → IsEdgeHolomorphic J u.toFun → C.IsTransverse u.toFun →
          ((∀ p, u.toFun p ∈ U) → f u = T u) ∧ (f u ≠ 0 → ∀ p, u.toFun p ∈ U)) ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℚ V] (π : CountSkein F →+ V),
        (∀ y ∈ orderSubgroup F (1 - n), π y = 0) →
          IsValue closes {A} n σ J (fun u => π (f u)) (π y)) :
    IsSkeinValueIn closes σ J i U a T x := by
  intro n V _ _ π hπ y hy
  obtain ⟨f, ⟨ε, hε, hf⟩, hf'⟩ := hx n y hy
  refine (hf' V π hπ).isValueIn h hX hM hU hU0 hU' hcurves hA C (hgood n)
    ((hT.map π).isCurveValueIn U) (fun u hu => hπ _ (orderSubgroup_antitone F (by omega) (hT0 u)))
    ⟨ε, hε, fun u J' h1 h2 h3 h4 h5 h6 h7 => ?_⟩
  obtain ⟨h8, h9⟩ := hf u J' h1 h2 h3 h4 h5 h6 h7
  exact ⟨fun hu => congrArg π (h8 hu), fun hu => h9 fun h0 => hu (by rw [h0, map_zero])⟩

end Class

variable [ConnectedSpace (thickening F)] {i : thickening F → X}
  {p₀ : OrientedFrameBundle (thickeningOrientation F)} {𝔰 : SpinStructureB _ p₀}

/-- The function `T` of curves gives **the terms of the count** for the brane `B`, where a closed
component of genus `g` has the sign `(-1) ^ (g - 1)`. -/
structure IsTermFunction (B : Brane J i 𝔰) (T : BareMap (range i) → CountSkein F) : Prop where
  isCurveValue : IsCurveValue (fun _ => J) i (thickeningOrientation F) fun q => T q.2
  mem_orderSubgroup : ∀ u, T u ∈ orderSubgroup F (-eulerCharacteristic u.carrier)
  eq_smul : ∀ hJ u, IsClean E u → IsEdgeHolomorphic J u.toFun → B.chain.IsTransverse u.toFun →
    ∀ D, IsBoundaryLink i B.field u.toFun D →
      T u = (∏ᶠ K : ConnectedComponents u.carrier, closedSign (Quotient.out K)) •
        (HahnSeries.single (-eulerCharacteristic u.carrier)
          (LaurentPolynomial.T (B.chain.linkingNumber hJ u.toFun)) : Scalars) • linkClass D

variable {B : Brane J i 𝔰} {T : BareMap (range i) → CountSkein F} (hT : IsTermFunction B T)
  (h : IsAdmissiblePath (spinTest 𝔰) σ (fun _ => J) i) (hX : IsSmoothRetract 𝓘(ℝ, E) X)
  (hM : IsSmoothRetract (𝓡 3) (thickening F)) {U : Set X} (hU : IsOpen U) (hU0 : U.Nonempty)
  (hU' : IsCompact (closure U)) {a : ℝ}
  (hcurves : ∃ K ⊆ U, IsCompact K ∧ ∀ u : BareMap (range i), u.IsHolomorphic (fun _ => J) →
    (∀ p, u.toFun p ∈ closure U) → area u σ = a → ∀ p, u.toFun p ∈ K)
  {A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2}
  (hA : ∀ u : BareMap (range i), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun →
    ∀ A', HasClass (range i) u.toFun A' → (area u σ = a ↔ A' = A))
  (hgood : ∀ n, ∀ ε > 0, ∃ Λ : StaticFamily σ J (range i), Λ.IsSmall ε ∧
    ∀ u ∈ Λ.solutions {A} n (), IsGood (spinTest 𝔰) B.chain Λ () u)
  {hJ : IsAlmostComplexStructure J} {x : CompletedSkein F}

include hT h hX hM hU hU0 hU' hcurves hA hgood

/-- **The value of all curves** of a class, if they lie in the open subset `U`. -/
theorem IsTotalSeries.isSkeinValueIn (hx : IsTotalSeries B σ hJ A x)
    (hmem : ∀ n : ℤ, ∃ ε > 0, ∀ (u : BareMap (range i)) (J' : u.carrier → EndoField E X),
      (∀ p, IsWithin σ J ε (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p))) → u.IsHolomorphic J' →
        n ≤ eulerCharacteristic u.carrier → HasClass (range i) u.toFun A → ∀ p, u.toFun p ∈ U) :
    IsSkeinValueIn (spinTest 𝔰) σ J i U a T x := by
  refine isSkeinValueIn_of_forall h hX hM hU hU0 hU' hcurves hA B.chain hT.isCurveValue
    hT.mem_orderSubgroup hgood fun n y hy => ?_
  obtain ⟨f, hf, hf'⟩ := (hx n y).2 hy
  obtain ⟨ε, hε, h1⟩ := hmem n
  refine ⟨f, ⟨ε, hε, fun u J' h2 h3 h4 h5 h6 h7 h8 =>
    ⟨fun _ => ?_, fun _ => h1 u J' h2 h3 h4 h5⟩⟩, hf'⟩
  obtain ⟨D, hD⟩ := B.exists_isBoundaryLink ⟨isImmersion_of_injective_mfderiv (by simp)
    h.isLagrangianEmbedding.1.contMDiff h.isLagrangianEmbedding.1.injective_mfderiv,
      h.isLagrangianEmbedding.1.isEmbedding⟩ h8 h6.2.1.injOn
  exact (hf u h6 h7 h8 D hD).trans (hT.eq_smul hJ u h6 h7 h8 D hD).symm

/-- **The value of the curves without closed components** of a class, if these are the curves of the
class in the open subset `U`. -/
theorem IsBraneSeries.isSkeinValueIn (hx : IsBraneSeries B σ hJ A x)
    (hmem : ∀ n : ℤ, ∃ ε > 0, ∀ (u : BareMap (range i)) (J' : u.carrier → EndoField E X),
      (∀ p, IsWithin σ J ε (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p))) → u.IsHolomorphic J' →
        n ≤ eulerCharacteristic u.carrier → HasClass (range i) u.toFun A →
          (u ∈ BareMap.reduced (range i) ↔ ∀ p, u.toFun p ∈ U)) :
    IsSkeinValueIn (spinTest 𝔰) σ J i U a T x := by
  refine isSkeinValueIn_of_forall h hX hM hU hU0 hU' hcurves hA B.chain hT.isCurveValue
    hT.mem_orderSubgroup hgood fun n y hy => ?_
  obtain ⟨f, ⟨ε₀, hε₀, hf⟩, hf'⟩ := (hx n y).2 hy
  obtain ⟨ε, hε, h1⟩ := hmem n
  have h0 := lt_min hε hε₀
  refine ⟨f, ⟨_, h0, fun u J' h2 h3 h4 h5 h6 h7 h8 => ?_⟩, hf'⟩
  have hw {η : ℝ} (h3 : min ε ε₀ ≤ η) (p) := isWithin_mono (h.isTamed 0) h0.le h3 (h2 p)
  have h9 := h1 u J' (hw (min_le_left _ _)) h3 h4 h5
  obtain ⟨h10, h11⟩ := hf u J' (hw (min_le_right _ _)) h3 h4 h5 h6 h7 h8
  refine ⟨fun hu => ?_, fun hu => h9.1 (not_not.1 fun hr => hu (h11 hr))⟩
  have hr := h9.2 hu
  obtain ⟨D, hD⟩ := B.exists_isBoundaryLink ⟨isImmersion_of_injective_mfderiv (by simp)
    h.isLagrangianEmbedding.1.contMDiff h.isLagrangianEmbedding.1.injective_mfderiv,
      h.isLagrangianEmbedding.1.isEmbedding⟩ h8 h6.2.1.injOn
  rw [h10 hr D hD, hT.eq_smul hJ u h6 h7 h8 D hD,
    show ∏ᶠ K : ConnectedComponents u.carrier, closedSign (Quotient.out K) = 1 from
      finprod_eq_one_of_forall_eq_one fun _ => if_pos (hr _), one_smul]

end BareCurves
