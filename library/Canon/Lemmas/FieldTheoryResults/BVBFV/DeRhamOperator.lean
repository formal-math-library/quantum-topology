/-
The operator of the de Rham differential on the states of bounded order.
-/
import Canon.FieldTheoryResults.BVBFV.BoundedOrder
import Canon.FieldTheoryResults.BVBFV.DeRhamField
import Canon.Lemmas.FieldTheory.BVBFV.ClosureDerivation
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.FieldLeibniz
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.StateSums
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualImage
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.Equivalence
import Canon.Lemmas.FieldTheoryResults.BVBFV.NoVertices

/-!
# The de Rham differential on states

The derivation of the composite fields by their de Rham differential takes states of bounded order
to such states: it keeps the symmetry in the letters, and by Stokes' theorem its kernels are again
integrals over configuration spaces.

## Main definitions

* `FieldTheoryResults.BVBFV.deRhamOperator`: the operator `Ω₀`.

## Main results

* `FieldTheoryResults.BVBFV.fieldDerivation_mem_boundedOrderStates`
* `FieldTheoryResults.BVBFV.derivation_deRhamField`: the two forms of the derivation agree.
* `FieldTheoryResults.BVBFV.isFormalImage_deRhamOperator`: without vertices `Ω` is `Ω₀`.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open QuantisationTheory.BVBFV

section States

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}
  {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}

/-- The derivation of the fields multiplies with the same factor as the functional when the word of
a field is replaced by one of the same length. -/
theorem derivation_fieldMap_replace (hA : IsClopen aPart) (κ : LaurentSeries ℂ) {inA : Bool}
    {w w' : {I : List ι // I ≠ []}} (hw : w.1.length = w'.1.length)
    (hF : ∀ pre post q α, F (pre ++ ⟨Sum.inr (inA, w, q), α⟩ :: post) =
      κ * F (pre ++ ⟨Sum.inr (inA, w', q), α⟩ :: post))
    (pre post : List (compositeSpace n N ι ρ aPart deg).Point) (q : ℕ)
    (α : sideForms n N (bif inA then aPart else aPartᶜ) q) :
    derivation (fieldMap ι ρ deg hA) F (pre ++ ⟨Sum.inr (inA, w, q), α⟩ :: post) =
      κ * derivation (fieldMap ι ρ deg hA) F (pre ++ ⟨Sum.inr (inA, w', q), α⟩ :: post) := by
  have hdeg : (compositeSpace n N ι ρ aPart deg).degree (Sum.inr (inA, w, q)) =
      (compositeSpace n N ι ρ aPart deg).degree (Sum.inr (inA, w', q)) := by
    simp only [compositeSpace, hw]
  induction pre generalizing F with
  | nil =>
    have h1 : insertion (⟨Sum.inr (inA, w, q), α⟩ : (compositeSpace n N ι ρ aPart deg).Point) F =
        κ • insertion (⟨Sum.inr (inA, w', q), α⟩ : (compositeSpace n N ι ρ aPart deg).Point) F :=
      funext fun l => hF [] l q α
    rw [List.nil_append, List.nil_append, derivation_cons, derivation_cons, h1, derivation_smul,
      hdeg, Pi.smul_apply, smul_eq_mul, mul_add, mul_left_comm κ]
    refine congrArg (· + _) ?_
    have h2 : ∀ v : {I : List ι // I ≠ []}, v.1.length = w'.1.length →
        (fieldMap ι ρ deg hA).apply
          (⟨Sum.inr (inA, v, q), α⟩ : (compositeSpace n N ι ρ aPart deg).Point) =
        [⟨Sum.inr (inA, v, q + 1), signedDerivative (bif inA then aPart else aPartᶜ)
          (compositeDegree n inA w'.1.length - q) q α⟩] := fun v hv => by
      rw [← hv]
      rfl
    rw [h2 w hw, h2 w' rfl, List.map_singleton, List.map_singleton, List.sum_singleton,
      List.sum_singleton]
    exact hF [] post (q + 1) _
  | cons y pre ih =>
    have h1 := ih (F := insertion y F) fun pre' post' q' α' => hF (y :: pre') post' q' α'
    rw [List.cons_append, List.cons_append, derivation_cons, derivation_cons, h1, mul_add,
      mul_left_comm κ, ← List.sum_map_mul_left]
    exact congrArg (· + _)
      (congrArg List.sum (List.map_congr_left fun z _ => hF (z :: pre) post q α))

/-- The derivation of the fields keeps the symmetry in the letters. -/
theorem isLetterSymmetric_fieldDerivation (hA : IsClopen aPart) (hF : IsLetterSymmetric F) :
    IsLetterSymmetric (fieldDerivation F) := by
  rw [fieldDerivation_eq_derivation_fieldMap hA]
  exact fun pre post inA u v a b q α => derivation_fieldMap_replace hA _ (by simp)
    (fun pre post q α => hF pre post inA u v a b q α) pre post q α

/-- The derivation of the fields keeps the order of perturbation theory. -/
theorem coeff_fieldDerivation_eq_zero {c : ℤ}
    (hc : ∀ l e, 2 * e + listWeight l < c → (F l).coeff e = 0)
    {l : List (compositeSpace n N ι ρ aPart deg).Point} {e : ℤ} (he : 2 * e + listWeight l < c) :
    (fieldDerivation F l).coeff e = 0 := by
  have h0 : fieldDerivation (0 : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ) =
      0 := left_eq_add.1 ((congrArg fieldDerivation (add_zero (0 : List
        (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ)).symm).trans
          (fieldDerivation_add 0 0))
  rw [coeff_fieldDerivation_congr (G := 0) l fun m hm => hc m e (by rw [hm]; exact he), h0]
  rfl

variable [T2Space N] [CompactSpace N] {oN : Manifold.Orientation (𝓡 n) N}

/-- **The de Rham differential of a state of bounded order is one.** -/
theorem fieldDerivation_mem_boundedOrderStates (hA : IsClopen aPart)
    (hF : F ∈ boundedOrderStates ι ρ aPart deg oN) :
    fieldDerivation F ∈ boundedOrderStates ι ρ aPart deg oN := by
  obtain ⟨⟨hF₁, hF₂, hF₃⟩, c, hc⟩ := hF
  refine ⟨⟨?_, isLetterSymmetric_fieldDerivation hA hF₂, fun r k w => ?_⟩, c, fun l e he => ?_⟩
  · rw [fieldDerivation_eq_derivation_fieldMap hA]
    exact derivation_mem _ hF₁
  · obtain ⟨⟨e₀, he⟩, hs⟩ := hF₃ r k w
    refine ⟨⟨e₀, fun e hlt q β => ?_⟩, fun e => ?_⟩
    · rw [orderCoefficient_fieldDerivation, show orderCoefficient F r w e = fun _ _ => 0 from
        funext₂ (he e hlt)]
      simp [functionDerivation, replaceField]
    · rw [orderCoefficient_fieldDerivation]
      exact (isConfigurationSum_functionDerivation hA (hs e)).const_mul _
  · exact coeff_fieldDerivation_eq_zero hc he

end States

section Operator

variable {n : ℕ} {P : PolarisedManifold n} {ι ρ : Type} {deg : ρ → ℕ}

/-- The signed differential as a linear map. -/
theorem signedDeriv_eq {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] {s : Set N} (hs : IsClosed s) (r : ℤ) (q : ℕ) (α : sideForms n N s q) :
    signedDeriv hs r q α = signedDerivative s r q α := by
  refine Subtype.ext (funext fun y => ?_)
  rw [signedDerivative_apply hs]
  exact (Int.cast_smul_eq_zsmul ℝ _ _).symm

/-- The derivation by the de Rham differential is the derivation of the fields. -/
theorem derivation_deRhamField
    {F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → LaurentSeries ℂ}
    (hF : F ∈ formalFunctionals (compositeSpace n P.N ι ρ P.aPart deg) (LaurentSeries ℂ)) :
    (deRhamField P ι ρ deg).derivation F = fieldDerivation F := by
  funext l
  rw [fieldDerivation_eq_derivation_fieldMap P.isClopen_aPart]
  induction l generalizing F with
  | nil => rfl
  | cons x l ih =>
    rw [GradedLinearMap.derivation, derivation_cons]
    have h := ih (insertion_mem hF x)
    refine congrArg₂ (· + ·) ?_ (congrArg (_ * ·) h)
    obtain ⟨z | ⟨inA, I, q⟩, α⟩ := x
    · exact DFinsupp.sum_zero_index
    · refine (DFinsupp.sum_single_index ?_).trans (Eq.trans ?_ List.sum_singleton.symm)
      · exact apply_zero_cons hF _ _
      · exact congrArg (fun β => F (⟨Sum.inr (inA, I, q + 1), β⟩ :: l)) (signedDeriv_eq _ _ q α)

variable (P ι deg) in
/-- **The operator `Ω₀`** on the states of bounded order. -/
def deRhamOperator :
    Module.End (LaurentSeries ℂ) (boundedOrderStates ι ρ P.aPart deg P.boundaryOrientation) where
  toFun F := ⟨(HahnSeries.single 1 ((-1) ^ (n + 1) * Complex.I) : LaurentSeries ℂ) •
      fieldDerivation F.1,
    Submodule.smul_mem _ _ (fieldDerivation_mem_boundedOrderStates P.isClopen_aPart F.2)⟩
  map_add' F G := Subtype.ext ((congrArg _ (fieldDerivation_add F.1 G.1)).trans (smul_add _ _ _))
  map_smul' z F := Subtype.ext ((congrArg _ (fieldDerivation_smul z F.1)).trans (smul_comm _ _ _))

/-- A derivation commutes with an additive map of the values. -/
theorem _root_.BVBFV.GradedLinearMap.derivation_comp {W : GradedSpace.{0}} {R S : Type*}
    [CommRing R] [CommRing S] {s : ℤ} (L : GradedLinearMap W W s) (φ : R →+ S)
    (F : List W.Point → R) (l : List W.Point) :
    L.derivation (fun l => φ (F l)) l = φ (L.derivation F l) := by
  induction l generalizing F with
  | nil => exact (map_zero φ).symm
  | cons x l ih =>
    rw [GradedLinearMap.derivation, GradedLinearMap.derivation, map_add, ih fun k => F (x :: k)]
    refine congrArg₂ (· + ·) (map_sum φ _ _).symm ?_
    simp only [koszulSign, ← zsmul_eq_mul, map_zsmul]

/-- **Without vertices the boundary operator on series in `ħ`** is `(-1) ^ d i ħ` times the
derivation of the fields by their differential. -/
theorem isFormalImage_boundaryOperator_free (W : ResidualSpace P)
    (F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → LaurentSeries ℂ) :
    IsFormalImage (W.boundaryOperator (freeTheory P ι)) F
      ((HahnSeries.single 1 ((-1) ^ (n + 1) * Complex.I) : LaurentSeries ℂ) •
        (deRhamField P ι ρ deg).derivation F) := by
  set c : ℂ := (-1) ^ (n + 1) * Complex.I
  set G := (deRhamField P ι ρ deg).derivation F
  have hval : ∀ l (e : ℤ) (p : ℤ × ℕ), (PowerSeries.coeff p.2 (W.boundaryOperator (freeTheory P ι)
      (orderPart F p.1) l)).coeff e = if p = (e - 1, 0) then c * (G l).coeff (e - 1) else 0 := by
    rintro l e ⟨p, K⟩
    let φ : LaurentSeries ℂ →+ StateRing :=
      { toFun := fun z => constantCoefficient (z.coeff p) p
        map_zero' := by simp [constantCoefficient, hbarMonomial]
        map_add' := fun x y => by simp [constantCoefficient, hbarMonomial, add_mul] }
    have h : W.boundaryOperator (freeTheory P ι) (orderPart F p) l =
        constantCoefficient (c * (G l).coeff p) (1 + p) := by
      rw [← constantCoefficient_mul, ResidualSpace.boundaryOperator, perturbationOperator_free,
        add_zero]
      exact congrArg (_ * ·) ((deRhamField P ι ρ deg).derivation_comp φ F l)
    rw [h, coeff_coeff_constantCoefficient]
    refine ite_congr (propext ⟨fun ⟨hK, he⟩ => Prod.ext (eq_sub_of_add_eq' he.symm) hK,
      fun h => ?_⟩) (fun h => ?_) fun _ => rfl
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      exact ⟨h2, (add_eq_of_eq_sub' h1).symm⟩
    · rw [show p = e - 1 from congrArg Prod.fst h]
  intro l e
  refine ⟨(Set.finite_singleton (e - 1, 0)).subset fun p hp => by_contra fun h =>
    hp ((hval l e p).trans (if_neg h)), ?_⟩
  rw [finsum_eq_single _ (e - 1, 0) fun p hp => (hval l e p).trans (if_neg hp), hval, if_pos rfl]
  exact HahnSeries.coeff_single_mul

/-- **Without vertices `Ω` is the operator `Ω₀`.** -/
theorem isFormalImage_deRhamOperator (W : ResidualSpace P)
    (F : boundedOrderStates ι ρ P.aPart deg P.boundaryOrientation) :
    IsFormalImage (W.boundaryOperator (freeTheory P ι)) F.1 (deRhamOperator P ι deg F).1 :=
  (congrArg (IsFormalImage _ F.1 <| _ • ·) (derivation_deRhamField F.2.1.1)).mp
    (isFormalImage_boundaryOperator_free W F.1)

end Operator

end FieldTheoryResults.BVBFV
