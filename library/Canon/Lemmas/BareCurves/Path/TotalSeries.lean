/-
The skein-valued count of all curves, closed components included, does not change along a Lagrangian
path.
-/
import Canon.Lemmas.BareCurves.Path.BraneSeries

/-!
# Skein-valued counts of all curves along a Lagrangian path

The contributions of all curves of one class to the skein-valued count, those with closed components
included, have a value in the completed skein.  It is the same at all times of a Lagrangian path in
the resolved conifold, also if closed curves pass the threefold in between.  A closed component of
genus `g` counts with the sign `(-1) ^ (g - 1)`.

## Main definitions

* `BareCurves.IsTotalValue B σ hJ A n y`: the value of the terms of all curves.
* `BareCurves.IsTotalSeries B σ hJ A x`: the values for all powers of `z`, as one element `x` of the
  completed skein.

## Main results

* `BareCurves.IsLagrangianPath.exists_isTotalSeries`: **the value is the same at all times.**
-/

open AlgebraicTopology ConifoldTransition Manifold Set SkeinCount
open Homfly (Annulus.region)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

section Definition

variable {J : EndoField E X} {F : Set ℂ} [ConnectedSpace (thickening F)] {i : thickening F → X}
  {p₀ : OrientedFrameBundle (thickeningOrientation F)} {𝔰 : SpinStructureB _ p₀}
  (B : Brane J i 𝔰) (σ : SymplecticForm 𝓘(ℝ, E) X) (hJ : IsAlmostComplexStructure J)

/-- Up to the power `z ^ (1 - n)` the element `y` of the skein is the value of a function `f` of the
curves of the class `A`, which is the term `± z ^ (-χ) a ^ (u · C) ⟨∂u⟩` of the count for all curves
`u` that are transverse to the brane.  The sign is the product of the signs `(-1) ^ (g - 1)` of the
closed components. -/
def IsTotalValue (A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2) (n : ℤ)
    (y : CountSkein F) : Prop :=
  ∃ f : BareMap (range i) → CountSkein F,
    (∀ u : BareMap (range i), IsClean E u → IsEdgeHolomorphic J u.toFun →
      B.chain.IsTransverse u.toFun → ∀ D, IsBoundaryLink i B.field u.toFun D →
        f u = (∏ᶠ K : ConnectedComponents u.carrier, closedSign (Quotient.out K)) •
          (HahnSeries.single (-eulerCharacteristic u.carrier)
            (LaurentPolynomial.T (B.chain.linkingNumber hJ u.toFun)) : Scalars) • linkClass D) ∧
    ∀ (V : Type) [AddCommGroup V] [Module ℚ V] (π : CountSkein F →+ V),
      (∀ x ∈ orderSubgroup F (1 - n), π x = 0) →
        IsValue (spinTest 𝔰) {A} n σ J (fun u => π (f u)) (π y)

/-- The element `x` of the completed skein is **the value of the terms of all curves** of the class
`A`: up to each power of `z` its representatives are the values in the sense of
`BareCurves.IsTotalValue`. -/
def IsTotalSeries (A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)
    (x : CompletedSkein F) : Prop :=
  ∀ n y, IsTotalValue B σ hJ A n y ↔ x.1 (1 - n) = (y : CountSkein F)

variable {B σ hJ} {A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2} {n : ℤ}
  {y y' : CountSkein F}

/-- The value of the terms of all curves is known up to a power of `z` only. -/
theorem IsTotalValue.of_sub_mem (h : IsTotalValue B σ hJ A n y)
    (hy : y - y' ∈ orderSubgroup F (1 - n)) : IsTotalValue B σ hJ A n y' := by
  obtain ⟨f, hf, h⟩ := h
  refine ⟨f, hf, fun V _ _ π hπ => ?_⟩
  have h1 := hπ _ hy
  rw [map_sub, sub_eq_zero] at h1
  exact h1 ▸ h V π hπ

/-- The value of the terms of all curves is unique up to the power of `z`. -/
theorem IsTotalValue.sub_mem (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
    (hgood : ∀ ε > 0, ∃ Λ : StaticFamily σ J (range i), Λ.IsSmall ε ∧
      ∀ u ∈ Λ.solutions {A} n (), IsGood (spinTest 𝔰) B.chain Λ () u)
    (h : IsTotalValue B σ hJ A n y) (h' : IsTotalValue B σ hJ A n y') :
    y - y' ∈ orderSubgroup F (1 - n) := by
  obtain ⟨f, hf, hy⟩ := h
  obtain ⟨f', hf', hy'⟩ := h'
  obtain ⟨V, _, _, π, -, hπ⟩ := exists_addMonoidHom_orderSubgroup F (1 - n)
  rw [← hπ, map_sub, sub_eq_zero]
  refine (hy V π fun x hx => (hπ x).2 hx).eq_of_frequently (hy' V π fun x hx => (hπ x).2 hx)
    fun δ hδ => ?_
  obtain ⟨Λ, h1, h2⟩ := hgood _ hδ
  refine ⟨Λ, h1, fun u hu => ⟨(h2 u hu).1, (h2 u hu).2.2⟩, fun u hu => congrArg π ?_⟩
  have h3 := isEdgeHolomorphic_of_mem_solutions (fun _ _ => rfl) hu
  obtain ⟨D, hD⟩ := B.exists_isBoundaryLink hi (h2 u hu).2.1 (h2 u hu).1.2.1.injOn
  rw [hf u (h2 u hu).1 h3 (h2 u hu).2.1 D hD, hf' u (h2 u hu).1 h3 (h2 u hu).2.1 D hD]

/-- The values for all powers of `z` are one element of the completed skein. -/
theorem isTotalSeries_of_forall (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
    (hgood : ∀ n, ∀ ε > 0, ∃ Λ : StaticFamily σ J (range i), Λ.IsSmall ε ∧
      ∀ u ∈ Λ.solutions {A} n (), IsGood (spinTest 𝔰) B.chain Λ () u)
    {y : ℤ → CountSkein F} (hy : ∀ n, IsTotalValue B σ hJ A n (y n)) {x : CompletedSkein F}
    (hx : ∀ n, x.1 (1 - n) = (y n : CountSkein F)) : IsTotalSeries B σ hJ A x := fun n y' => by
  rw [hx, QuotientAddGroup.eq_iff_sub_mem]
  exact ⟨fun h => (hy n).sub_mem hi (hgood n) h, (hy n).of_sub_mem⟩

/-- The value of the terms of all curves is unique. -/
theorem IsTotalSeries.iff_eq {x x' : CompletedSkein F} (h : IsTotalSeries B σ hJ A x) :
    IsTotalSeries B σ hJ A x' ↔ x' = x := by
  refine ⟨fun h' => Subtype.ext (funext fun N => ?_), fun h' => h' ▸ h⟩
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (x.1 N)
  have h1 := (h' (1 - N) y).1 ((h (1 - N) y).2 (by rw [sub_sub_cancel]; exact hy.symm))
  rw [sub_sub_cancel] at h1
  exact h1.trans hy

end Definition

variable {i : thickening Annulus.region → X} {e : ℝ → X → Coord}
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X} (h : IsLagrangianPath i e σ J)
  (he : ∀ t, IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ (e t) ∧ range (e t) = resolvedConifold)
  {p₀ : OrientedFrameBundle (thickeningOrientation Annulus.region)} {𝔰 : SpinStructureB _ p₀}
  (hc : IsClosed (range i)) {t₀ : ℝ} {Ω₀ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ}
  (hΩ : IsRealVolumeForm (J t₀) i Ω₀)

include h he hc hΩ

/-- **The skein-valued count of all curves along a Lagrangian path**: the value of the terms of all
curves of one class, closed components included, exists and is the same at all times. -/
theorem IsLagrangianPath.exists_isTotalSeries {B : ∀ t, Brane (J t) i 𝔰} (hB : IsDeformation B)
    (A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2) :
    ∃ x : CompletedSkein Annulus.region, ∀ t ∈ Icc (0 : ℝ) 1, ∀ hJ,
      IsTotalSeries (B t) (σ t) hJ A x := by
  have := (he 0).1.isEmbedding.t2Space
  have := (he 0).1.isEmbedding.secondCountableTopology
  have hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i :=
    FurtherNotions.MathlibLinks.isEmbeddedSubmanifold_iff.1 (h.isLagrangianEmbedding 0).1
  obtain ⟨room, hr, hrs, hro⟩ :=
    exists_room (he 0).1 (he 0).2 h.isSmoothFamily h.isAlmostComplexStructure
  obtain ⟨T, hT, hT1, hT2, -⟩ := exists_isCurveValue hi hc h.isSmoothFamily
    h.isAlmostComplexStructure h.isTamed h.isLagrangianEmbedding hr hrs hro B hB (b := 0)
    (fun _ _ _ _ _ _ _ _ => rfl) fun _ _ _ => HahnSeries.coeff_zero
  obtain ⟨x, y, hx, hy⟩ := h.exists_isValue he hc hΩ hT hT1 A
  refine ⟨x, fun t ht hJ => isTotalSeries_of_forall (y := y) hi (fun n ε hε => ?_) (fun n =>
    ⟨fun u => T (t, u), fun u hu hu' hu'' D hD => (hT2 t u hu hu' hu'').1 (fun _ _ => rfl) D hD,
      fun V _ _ π hπ => hy n V π hπ t ht⟩) hx⟩
  obtain ⟨K', -, h1⟩ := h.exists_isGood he hc hΩ (finite_singleton A) ht (B t)
  obtain ⟨Λ, h2, -, h3⟩ := h1 n ε hε
  exact ⟨Λ, h2, h3⟩

end BareCurves
