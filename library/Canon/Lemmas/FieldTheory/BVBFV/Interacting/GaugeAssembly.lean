/-
Gauge equivalence of two states from a family that joins them.
-/
import Canon.FieldTheory.BVBFV.GaugeEquivalence
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Formal
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.PathExponential
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.SortingSign

/-!
# Gauge equivalence from a family in the time

The path ordered exponential of an operator on functionals of composite boundary fields conjugates
the boundary operators at the two ends of a family with `dΩ/dt = [τ, Ω]`; if a family of states
satisfies `dψ/dt = (τ ⊗ 1 + c) ψ + (ħ² Δ + Ω) ξ`, its values at the two ends are gauge equivalent.

## Main definitions

* `BVBFV.wordSymmetricSubmodule`: functionals symmetric in the letters, over any ring.
* `BVBFV.timeFunctionals`: the families on which the transport is used.
* `BVBFV.extendTime`: an operator family on boundary variables, extended to residual ones.

## Main results

* `BVBFV.apply_eq_sortingSign_mul_filter`: a formal functional on a list sorted in two classes.
* `BVBFV.isBoundaryConjugation_pathExponential`: the conjugation.
* `BVBFV.areGaugeEquivalent_of_family`: the equivalence of the ends.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Polynomial

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

section Filter

variable {W : GradedSpace} {R : Type*} [CommRing R] [Algebra ℝ R]

/-- **Two classes of entries**: a formal functional on a list is its value on the list with the
entries of the first class moved to the front, with the sign of that move. -/
theorem apply_eq_sortingSign_mul_filter {f : List W.Point → R}
    (hf : f ∈ formalFunctionals W R) (c : W.Point → Bool) (l : List W.Point) :
    f l = (((sortingSign (l.map fun x =>
        (W.degree x.1, if c x then (0 : ℕ) else 1))) : ℤˣ) : ℤ) *
      f (l.filter c ++ l.filter fun x => !c x) := by
  induction l generalizing f with
  | nil => simp [sortingSign, sortingParity]
  | cons x l ih =>
    rw [show f (x :: l) = insertion x f l from rfl, ih (insertion_mem hf x), List.map_cons,
      sortingSign_cons]
    cases hc : c x with
    | true =>
      simp [crossParity, hc, insertion]
    | false =>
      have hmove := formalFunctionals_perm_cons hf (l.filter c) (l.filter fun y => !c y) x
      have hcross : crossParity [(W.degree x.1, (1 : ℕ))]
          (l.map fun y => (W.degree y.1, if c y then (0 : ℕ) else 1)) =
          W.degree x.1 * W.listDegree (l.filter c) := by
        simp [crossParity, GradedSpace.listDegree, List.filter_map, Function.comp_def]
      simp only [List.filter_cons, hc, Bool.not_false, Bool.false_eq_true, if_false, if_true,
        Units.val_mul, Int.cast_mul, insertion, hcross, hmove]
      have hsq := koszulSign_mul_self (R := R) (W.degree x.1) (W.listDegree (l.filter c))
      simp only [koszulSign, mul_comm (W.listDegree (l.filter c))] at hsq ⊢
      linear_combination (-((((sortingSign (l.map fun y =>
        (W.degree y.1, if c y then (0 : ℕ) else 1))) : ℤˣ) : ℤ) : R) *
          f (x :: (l.filter c ++ l.filter fun y => !c y))) * hsq

end Filter

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} (G : GaugeData n M N)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The functionals symmetric in the letters of composite fields, with values in any ring. -/
def wordSymmetricSubmodule (R : Type*) [CommRing R] :
    Submodule R (List (G.variables ι).Point → R) where
  carrier := {F | ∀ (pre post : List (G.variables ι).Point) (inA : Bool) (u v : List ι) (a b : ι)
    (q : ℕ) (α : sideForms n N (bif inA then G.aPart else G.aPartᶜ) q),
    F (pre ++ ⟨Sum.inr (inA, ⟨u ++ a :: b :: v, by simp⟩, q), α⟩ :: post) =
      koszulSign R (if inA then (n : ℤ) - 1 else 1) (if inA then (n : ℤ) - 1 else 1) *
        F (pre ++ ⟨Sum.inr (inA, ⟨u ++ b :: a :: v, by simp⟩, q), α⟩ :: post)}
  add_mem' {F F'} h h' pre post inA u v a b q α := by
    simp only [Pi.add_apply, h pre post inA u v a b q α, h' pre post inA u v a b q α, mul_add]
  zero_mem' pre post inA u v a b q α := by simp
  smul_mem' r F h pre post inA u v a b q α := by
    simp only [Pi.smul_apply, smul_eq_mul, h pre post inA u v a b q α]
    ring

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Additive maps of the values keep the symmetry in the letters. -/
theorem comp_mem_wordSymmetricSubmodule {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+ R')
    {F : List (G.variables ι).Point → R} (hF : F ∈ wordSymmetricSubmodule G R) :
    φ ∘ F ∈ wordSymmetricSubmodule G R' := by
  intro pre post inA u v a b q α
  simp only [Function.comp_apply, hF pre post inA u v a b q α, koszulSign, ← zsmul_eq_mul,
    map_zsmul]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The symmetry in the letters passes to the limits of the orders. -/
theorem mem_wordSymmetricSubmodule_of_eqUpTo {B : Type*} [CommRing B]
    {F : List (G.variables ι).Point → PowerSeries B}
    (h : ∀ k, ∃ F' ∈ wordSymmetricSubmodule G (PowerSeries B), EqUpTo k F' F) :
    F ∈ wordSymmetricSubmodule G (PowerSeries B) := by
  intro pre post inA u v a b q α
  refine PowerSeries.ext fun k => ?_
  obtain ⟨F', hF', e⟩ := h (k + 1)
  simp only [koszulSign, ← zsmul_eq_mul, map_zsmul, ← e _ k k.lt_succ_self,
    hF' pre post inA u v a b q α]

/-- The families of formal word-symmetric functionals. -/
abbrev timeFunctionals (ι : Type) (G : GaugeData n M N) :
    Submodule (PowerSeries (LaurentPolynomial ℂ)[X])
      (List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]) :=
  formalFunctionals (G.variables ι) (PowerSeries (LaurentPolynomial ℂ)[X]) ⊓
    wordSymmetricSubmodule G (PowerSeries (LaurentPolynomial ℂ)[X])

variable {G}
variable {Z : (List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]) →ₗ[
  PowerSeries (LaurentPolynomial ℂ)[X]]
  (List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X])}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- An operator that keeps the families keeps them under the transport. -/
theorem isPathInvariant_timeFunctionals
    (h : ∀ F ∈ timeFunctionals ι G, Z F ∈ timeFunctionals ι G) :
    IsPathInvariant Z (timeFunctionals ι G) where
  map_mem := h
  integral_mem _ hF := ⟨comp_mem_formalFunctionals timeIntegral timeIntegral_smul hF.1,
    comp_mem_wordSymmetricSubmodule G timeIntegral hF.2⟩
  closed _ hF := ⟨mem_formalFunctionals_of_eqUpTo fun k =>
      let ⟨F', hF', e⟩ := hF k; ⟨F', hF'.1, e⟩,
    mem_wordSymmetricSubmodule_of_eqUpTo G fun k => let ⟨F', hF', e⟩ := hF k; ⟨F', hF'.2, e⟩⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The same within one degree. -/
theorem isPathInvariant_timeFunctionals_inf {m : ℤ}
    (h : ∀ F ∈ timeFunctionals ι G, Z F ∈ timeFunctionals ι G)
    (hdeg : ∀ F ∈ timeFunctionals ι G, HasDegree m F → HasDegree m (Z F)) :
    IsPathInvariant Z (timeFunctionals ι G ⊓
      degreeSubmodule (G.variables ι) (PowerSeries (LaurentPolynomial ℂ)[X]) m) where
  map_mem _ hF := ⟨h _ hF.1, hdeg _ hF.1 hF.2⟩
  integral_mem _ hF := ⟨(isPathInvariant_timeFunctionals h).integral_mem _ hF.1, fun l hl => by
    simp [hF.2 l hl]⟩
  closed _ hF := ⟨(isPathInvariant_timeFunctionals h).closed _ fun k =>
      let ⟨F', hF', e⟩ := hF k; ⟨F', hF'.1, e⟩,
    hasDegree_of_eqUpTo fun k => let ⟨F', hF', e⟩ := hF k; ⟨F', hF'.2, e⟩⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A functional that does not depend on the time is such a family. -/
theorem constTime_mem_timeFunctionals {F : List (G.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (G.variables ι) StateRing) (hw : IsWordSymmetric G F) :
    constTime ∘ F ∈ timeFunctionals ι G :=
  ⟨comp_mem_formalFunctionals constTime.toAddMonoidHom constTime_smul hF,
    comp_mem_wordSymmetricSubmodule G constTime.toAddMonoidHom hw⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A family at one time is a formal word-symmetric functional. -/
theorem evalTime_mem {F : List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]}
    (hF : F ∈ timeFunctionals ι G) (t : LaurentPolynomial ℂ) :
    evalTime t ∘ F ∈ formalFunctionals (G.variables ι) StateRing ∧
      IsWordSymmetric G (evalTime t ∘ F) :=
  ⟨comp_mem_formalFunctionals (evalTime t).toAddMonoidHom (evalTime_smul t) hF.1,
    comp_mem_wordSymmetricSubmodule G (evalTime t).toAddMonoidHom hF.2⟩

variable [T2Space N] [CompactSpace N] [Fintype ι] (V : Interaction n M ι)
  (η : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ)
  (oN : Manifold.Orientation (𝓡 n) N)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
/-- **The path ordered exponential conjugates the boundary operators** at the ends of a family
`X` with `dX/dt = [Z, X]`. -/
theorem isBoundaryConjugation_pathExponential
    {Z X : (List ((G.boundaryData η).variables ι).Point →
        PowerSeries (LaurentPolynomial ℂ)[X]) →ₗ[PowerSeries (LaurentPolynomial ℂ)[X]]
      (List ((G.boundaryData η).variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X])}
    (hZ : ∀ F l, PowerSeries.constantCoeff (Z F l) = 0)
    (hmap : ∀ F ∈ timeFunctionals ι (G.boundaryData η),
      Z F ∈ timeFunctionals ι (G.boundaryData η))
    (hdeg : ∀ m, ∀ F ∈ timeFunctionals ι (G.boundaryData η), HasDegree m F → HasDegree m (Z F))
    (hX : ∀ F ∈ timeFunctionals ι (G.boundaryData η),
      timeDeriv ∘ X F - X (timeDeriv ∘ F) = Z (X F) - X (Z F))
    (h₀ : ∀ F ∈ timeFunctionals ι (G.boundaryData η),
      evalTime 0 ∘ X F = boundaryOperator V (G.boundaryData G.eta) oN (evalTime 0 ∘ F))
    (h₁ : ∀ F ∈ timeFunctionals ι (G.boundaryData η),
      evalTime 1 ∘ X F = boundaryOperator V (G.boundaryData η) oN (evalTime 1 ∘ F)) :
    IsBoundaryConjugation G η V oN (pathExponential Z) := by
  intro F hF hw
  have hc := constTime_mem_timeFunctionals hF hw
  have hP := isPathInvariant_timeFunctionals hmap
  have hmem := evalTime_mem (flatSection_mem hZ hP hc) 1
  refine ⟨hmem.1, hmem.2, fun F' _ _ => pathExponential_add hZ F F',
    fun a => pathExponential_smul hZ a F, fun m hm l hl => ?_,
    coeff_zero_pathExponential hZ F,
    pathExponential_intertwine hZ hP hX h₀ h₁ hc⟩
  have hflat := (flatSection_mem hZ (isPathInvariant_timeFunctionals_inf hmap (hdeg m))
    (F := F) ⟨hc, fun l hl => by simp [hm l hl]⟩).2 l hl
  simp [pathExponential, hflat]

/-- The residual entries of a list, with new boundary entries in front. -/
def withResidualTail (l : List (G.variables ι).Point)
    (b : List ((G.boundaryData η).variables ι).Point) : List (G.variables ι).Point :=
  b.map (boundaryInclusion G η) ++ l.filter fun x => (boundaryPart? G η x).isNone

/-- The sign of moving the boundary entries of a list to the front. -/
def boundarySortingSign (l : List (G.variables ι).Point) : ℤ :=
  ((sortingSign (l.map fun x => ((G.variables ι).degree x.1,
    if (boundaryPart? G η x).isSome then (0 : ℕ) else 1)) : ℤˣ) : ℤ)

/-- An operator family on boundary variables extended to residual ones, as
`BVBFV.extendToResidual`. -/
def extendTime
    (Z : (List ((G.boundaryData η).variables ι).Point →
        PowerSeries (LaurentPolynomial ℂ)[X]) →ₗ[PowerSeries (LaurentPolynomial ℂ)[X]]
      (List ((G.boundaryData η).variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X])) :
    (List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]) →ₗ[
      PowerSeries (LaurentPolynomial ℂ)[X]]
      (List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]) where
  toFun F l := (boundarySortingSign η l : PowerSeries (LaurentPolynomial ℂ)[X]) *
    Z (F ∘ withResidualTail η l) (l.filterMap (boundaryPart? G η))
  map_add' F F' := funext fun l => by
    show _ * Z ((F ∘ withResidualTail η l) + (F' ∘ withResidualTail η l)) _ = _
    rw [map_add, Pi.add_apply, mul_add]
    rfl
  map_smul' a F := funext fun l => by
    show _ * Z (a • (F ∘ withResidualTail η l)) _ = _
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
    rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] [Fintype ι] in
/-- The boundary entries of a list, in their place among all variables. -/
theorem map_boundaryInclusion_filterMap (l : List (G.variables ι).Point) :
    (l.filterMap (boundaryPart? G η)).map (boundaryInclusion G η) =
      l.filter fun x => (boundaryPart? G η x).isSome := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rcases x with ⟨_ | c, α⟩
    · simp [List.filterMap_cons, boundaryPart?, ih]
    · simp [boundaryPart?, boundaryInclusion, ih]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] [Fintype ι] in
/-- A boundary variable among all variables is that boundary variable. -/
theorem boundaryPart_boundaryInclusion (x : ((G.boundaryData η).variables ι).Point) :
    boundaryPart? G η (boundaryInclusion G η x) = some x := by
  rcases x with ⟨⟨_, _, r⟩ | c, α⟩
  · exact (r : Empty).elim
  · rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] [Fintype ι] in
/-- A list with its residual tail is sorted. -/
theorem boundarySortingSign_withResidualTail (l : List (G.variables ι).Point)
    (b : List ((G.boundaryData η).variables ι).Point) :
    boundarySortingSign η (withResidualTail η l b) = 1 := by
  rw [boundarySortingSign, sortingSign_eq_one, Units.val_one]
  rw [List.pairwise_map, withResidualTail, List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    exact List.pairwise_of_forall fun x y => by simp [boundaryPart_boundaryInclusion]
  · refine List.Pairwise.imp_of_mem (R := fun _ _ => True) ?_ (List.pairwise_of_forall fun _ _ =>
      trivial)
    intro x y hx hy _
    simp [Option.isNone_iff_eq_none.1 (List.mem_filter.1 hx).2,
      Option.isNone_iff_eq_none.1 (List.mem_filter.1 hy).2]
  · intro x hx y _
    obtain ⟨x', _, rfl⟩ := List.mem_map.1 hx
    simp [boundaryPart_boundaryInclusion]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] [Fintype ι] in
/-- The boundary entries of a list with a residual tail are the new ones. -/
theorem filterMap_withResidualTail (l : List (G.variables ι).Point)
    (b : List ((G.boundaryData η).variables ι).Point) :
    (withResidualTail η l b).filterMap (boundaryPart? G η) = b := by
  rw [withResidualTail, List.filterMap_append, List.filterMap_map]
  have h₂ : (l.filter fun x => (boundaryPart? G η x).isNone).filterMap (boundaryPart? G η) = [] :=
    List.filterMap_eq_nil_iff.2 fun x hx =>
      Option.isNone_iff_eq_none.1 (List.mem_filter.1 hx).2
  simp [h₂, boundaryPart_boundaryInclusion]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] [Fintype ι] in
/-- The residual tail is kept. -/
theorem withResidualTail_withResidualTail (l : List (G.variables ι).Point)
    (b : List ((G.boundaryData η).variables ι).Point) :
    withResidualTail η (withResidualTail η l b) = withResidualTail η l := by
  funext b'
  simp [withResidualTail, List.filter_map, Function.comp_def, boundaryPart_boundaryInclusion,
    List.filter_filter]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The ends of a family are gauge equivalent**: `Ψ` and `Ψ'` are the values of `ψ` at times
zero and one, `dψ/dt = (Z ⊗ 1 + c) ψ + M ξ`, the families `X` and `M` are transported by `Z` and
are `Ω` and `ħ² Δ + Ω` at the ends. -/
theorem areGaugeEquivalent_of_family
    {Z X : (List ((G.boundaryData η).variables ι).Point →
        PowerSeries (LaurentPolynomial ℂ)[X]) →ₗ[PowerSeries (LaurentPolynomial ℂ)[X]]
      (List ((G.boundaryData η).variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X])}
    (hZ : ∀ F l, PowerSeries.constantCoeff (Z F l) = 0)
    (hmap : ∀ F ∈ timeFunctionals ι (G.boundaryData η),
      Z F ∈ timeFunctionals ι (G.boundaryData η))
    (hdeg : ∀ m, ∀ F ∈ timeFunctionals ι (G.boundaryData η), HasDegree m F → HasDegree m (Z F))
    (hX : ∀ F ∈ timeFunctionals ι (G.boundaryData η),
      timeDeriv ∘ X F - X (timeDeriv ∘ F) = Z (X F) - X (Z F))
    (h₀ : ∀ F ∈ timeFunctionals ι (G.boundaryData η),
      evalTime 0 ∘ X F = boundaryOperator V (G.boundaryData G.eta) oN (evalTime 0 ∘ F))
    (h₁ : ∀ F ∈ timeFunctionals ι (G.boundaryData η),
      evalTime 1 ∘ X F = boundaryOperator V (G.boundaryData η) oN (evalTime 1 ∘ F))
    (hext : ∀ F ∈ timeFunctionals ι G, extendTime η Z F ∈ timeFunctionals ι G)
    (hextdeg : ∀ F ∈ timeFunctionals ι G, HasDegree (-1) F →
      HasDegree (-1) (extendTime η Z F))
    {c : PowerSeries (LaurentPolynomial ℂ)[X]} (hc : PowerSeries.constantCoeff c = 0)
    {M' : (List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]) →ₗ[
      PowerSeries (LaurentPolynomial ℂ)[X]]
      (List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X])}
    (hM : ∀ F ∈ timeFunctionals ι G, timeDeriv ∘ M' F - M' (timeDeriv ∘ F) =
      extendTime η Z (M' F) - M' (extendTime η Z F))
    (hM₁ : ∀ F ∈ timeFunctionals ι G,
      evalTime 1 ∘ M' F = masterOperator V { G with eta := η } oN (evalTime 1 ∘ F))
    {ψ ξ : List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]}
    (hξ : ξ ∈ timeFunctionals ι G) (hξdeg : HasDegree (-1) ξ)
    (hψ : timeDeriv ∘ ψ = extendTime η Z ψ + c • ψ + M' ξ)
    {Ψ Ψ' : List (G.variables ι).Point → StateRing}
    (hΨ : Ψ ∈ formalFunctionals (G.variables ι) StateRing)
    (hψ₀ : evalTime 0 ∘ ψ = Ψ) (hψ₁ : evalTime 1 ∘ ψ = Ψ') :
    AreGaugeEquivalent G η V oN Ψ Ψ' := by
  set P : Submodule (PowerSeries (LaurentPolynomial ℂ)[X])
      (List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]) :=
    timeFunctionals ι G ⊓
      degreeSubmodule (G.variables ι) (PowerSeries (LaurentPolynomial ℂ)[X]) (-1)
  set Zc : (List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]) →ₗ[
      PowerSeries (LaurentPolynomial ℂ)[X]]
      (List (G.variables ι).Point → PowerSeries (LaurentPolynomial ℂ)[X]) :=
    extendTime η Z + c • LinearMap.id
  have hZ' : ∀ F l, PowerSeries.constantCoeff (extendTime η Z F l) = 0 := fun F l => by
    simp [extendTime, hZ]
  have hZc : ∀ F l, PowerSeries.constantCoeff (Zc F l) = 0 := fun F l => by
    simp [Zc, hZ', hc]
  have hP := isPathInvariant_timeFunctionals_inf hext hextdeg
  have hPc : IsPathInvariant Zc P :=
    ⟨fun F hF => add_mem (hP.map_mem F hF) (P.smul_mem c hF), hP.integral_mem, hP.closed⟩
  have hMc : ∀ F ∈ P, timeDeriv ∘ M' F - M' (timeDeriv ∘ F) = Zc (M' F) - M' (Zc F) :=
    fun F hF => by
      simp only [Zc, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add,
        map_smul]
      rw [hM F hF.1]
      abel
  obtain ⟨η', hη', he⟩ := exists_evalTime_one_eq hZc hPc hMc (ξ := ξ) ⟨hξ, hξdeg⟩
    (hψ.trans (by simp [Zc]))
  rw [hψ₁, hψ₀, pathExponential_add_const hZ' hc] at he
  obtain ⟨z, hz⟩ := isUnit_timeExp hc
  set a : StateRing := ↑z⁻¹
  have hmem := P.smul_mem (constTime a) hη'
  have hu : ∀ l, pathExponential (extendTime η Z) Ψ l =
      extendToResidual G η (pathExponential Z) Ψ l := by
    intro l
    refine pathExponential_extend (Z := Z) hZ (s := boundarySortingSign η)
      (p := fun l => l.filterMap (boundaryPart? G η)) (τ := withResidualTail η)
      (fun F l => rfl) (fun l b => boundarySortingSign_withResidualTail η l b)
      (fun l b => filterMap_withResidualTail η l b)
      (fun l b => withResidualTail_withResidualTail η l b) (fun l => ?_) l
    rw [apply_eq_sortingSign_mul_filter hΨ (fun x => (boundaryPart? G η x).isSome) l,
      withResidualTail, map_boundaryInclusion_filterMap]
    simp [boundarySortingSign]
  have hdegree : HasDegree (-1) (evalTime 1 ∘ (constTime a • η')) := fun l hl => by
    simp [hη'.2 l hl]
  refine ⟨pathExponential Z, a, evalTime 1 ∘ (constTime a • η'),
    isBoundaryConjugation_pathExponential V η oN hZ hmap hdeg hX h₀ h₁, Units.isUnit _,
    (evalTime_mem hmem.1 1).1, (evalTime_mem hmem.1 1).2, hdegree, ?_⟩
  rw [← hM₁ _ hmem.1, map_smul, he]
  funext l
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Function.comp_apply,
    map_mul, evalTime_constTime, ← hz, hu]
  rw [mul_add, ← mul_assoc, Units.inv_mul, one_mul]
  ring

end BVBFV
