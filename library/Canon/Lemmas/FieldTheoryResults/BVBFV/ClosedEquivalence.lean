/-
Equivalent states on closed manifolds.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.StateSums
import Canon.Lemmas.QuantisationTheory.BVBFV.Interpolation
import Canon.Lemmas.FieldTheoryResults.BVBFV.OperatorExamples
import Canon.Lemmas.FieldTheoryResults.BVBFV.SideForm
import Canon.FieldTheoryResults.BVBFV.Conjugation

/-!
# Equivalent states on closed manifolds

On a closed manifold there are no boundary fields, and only zero generates changes of data.  So two
closed states of bounded order are equivalent if and only if they differ by an exact term `ħ² Δ ξ`.
The derivative of a path of states is exact at every time.  On lists of a given length and at a
given power of `ħ` exact terms form a finite-dimensional space, so the difference of the ends is
exact there, and the terms of all lengths and powers are those of one state.

## Main results

* `Supplements.eq_zero_of_isGenerator`: only zero generates changes of data.
* `Supplements.areEquivalentStates_iff_exact`: **equivalent states differ by an exact term.**

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements

open BVBFV FieldTheoryResults.BVBFV

section Paths

/-- **A path whose derivative stays in a subspace** of finitely many coordinates joins points that
differ by a vector of this subspace. -/
theorem sub_mem_of_hasDerivWithinAt {X : Type*} [Finite X] {S : Submodule ℂ (X → ℂ)}
    {f f' : ℝ → X → ℂ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, HasDerivWithinAt (f · x) (f' t x) (Icc 0 1) t)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, f' t ∈ S) : f 1 - f 0 ∈ S := by
  by_contra h
  have := Fintype.ofFinite X
  obtain ⟨g, hg, hgS⟩ := Submodule.exists_le_ker_of_notMem h
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => g (f t)) 0 (Icc 0 1) t := fun t ht =>
    (((LinearMap.toContinuousLinearMap g).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (hasDerivWithinAt_pi.2 (hf t ht))).congr_deriv (LinearMap.mem_ker.1 (hgS (hS t ht)))
  have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
    (fun _ _ => norm_zero.le) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  rw [zero_mul, norm_le_zero_iff, ← map_sub] at this
  exact hg this

end Paths

section Coefficients

variable {W : GradedSpace.{0}}

/-- The coefficient of `ħ ^ e` of a functional on the lists of length `m`. -/
def coefficientPart (F : List W.Point → LaurentSeries ℂ) (m : ℕ) (e : ℤ) : List W.Point → ℂ :=
  fun l => if l.length = m then (F l).coeff e else 0

/-- Coefficients of formal functionals are formal. -/
theorem coefficientPart_mem {F : List W.Point → LaurentSeries ℂ}
    (hF : F ∈ formalFunctions W (LaurentSeries ℂ)) (m : ℕ) (e : ℤ) :
    coefficientPart F m e ∈ formalFunctions W ℂ := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · simp only [coefficientPart, List.length_append, List.length_cons, hF.1 pre post i v v',
      HahnSeries.coeff_add]
    split_ifs
    exacts [rfl, (add_zero 0).symm]
  · simp only [coefficientPart, List.length_append, List.length_cons, hF.2.1 pre post i c v,
      Algebra.smul_def c (F _), PointFunctional.coeff_algebraMap_mul]
    split_ifs
    exacts [(Complex.real_smul (x := c)).symm, (smul_zero c).symm]
  · simp only [coefficientPart, List.length_append, List.length_cons, hF.2.2 pre post x y,
      QuantisationTheory.BVBFV.coeff_koszulSign_mul]
    split_ifs
    exacts [rfl, (mul_zero _).symm]

/-- The functional with given coefficients on the lists of each length. -/
def ofCoefficients (g : ℕ → ℤ → List W.Point → ℂ) (hg : ∀ m, BddBelow {e | g m e ≠ 0}) :
    List W.Point → LaurentSeries ℂ := fun l =>
  HahnSeries.ofSuppBddBelow (fun e => g l.length e l)
    ((hg l.length).mono fun e he (h : g l.length e = 0) => he (congrFun h l))

/-- A functional with formal coefficients is formal. -/
theorem ofCoefficients_mem {g : ℕ → ℤ → List W.Point → ℂ} {hg : ∀ m, BddBelow {e | g m e ≠ 0}}
    (h : ∀ m e, g m e ∈ formalFunctions W ℂ) :
    ofCoefficients g hg ∈ formalFunctions W (LaurentSeries ℂ) := by
  have hl : ∀ (pre post : List W.Point) (x : W.Point) (e : ℤ),
      (ofCoefficients g hg (pre ++ x :: post)).coeff e =
        g (pre.length + (post.length + 1)) e (pre ++ x :: post) := fun pre post x e => by
    rw [ofCoefficients, HahnSeries.coeff_ofSuppBddBelow, List.length_append, List.length_cons]
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩ <;> ext e
  · rw [HahnSeries.coeff_add, hl, hl, hl, (h _ e).1]
  · rw [Algebra.smul_def, PointFunctional.coeff_algebraMap_mul, hl, hl, (h _ e).2.1,
      Complex.real_smul]
  · rw [QuantisationTheory.BVBFV.coeff_koszulSign_mul, hl, hl, (h _ e).2.2, List.length_cons]
    rfl

end Coefficients

section Closed

variable {n : ℕ} {P : PolarisedManifold n} [IsEmpty P.N] {ι ρ : Type} {deg : ρ → ℕ}

/-- On a closed manifold only zero generates changes of data. -/
theorem eq_zero_of_isGenerator {T : StateOperator P ι deg} (h : IsGenerator T) : T = 0 := by
  classical
  have hd : ∀ F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → LaurentSeries ℂ,
      (deRhamField P ι ρ deg).derivation F = 0 := fun F => by
    funext l
    induction l generalizing F with
    | nil => rfl
    | cons x l ih =>
      have hx : (deRhamField P ι ρ deg).toFun x.1 x.2 = 0 := by
        obtain ⟨_ | _, _⟩ := x
        · rfl
        · exact (congrArg _ (Subtype.ext (funext fun y => isEmptyElim y))).trans (map_zero _)
      rw [GradedLinearMap.derivation, ih, Pi.zero_apply, mul_zero, add_zero,
        GradedLinearMap.sumImage, hx]
      exact DFinsupp.sum_zero_index
  refine NonUnitalAlgebra.mem_bot.1 ((NonUnitalAlgebra.adjoin_le (S := ⊥) ?_) h)
  rintro S (hS | ⟨α, z, inA, J, L, hS⟩) <;>
    refine NonUnitalAlgebra.mem_bot.2 (LinearMap.ext fun F => Subtype.ext ?_)
  · rw [hS, hd, smul_zero]
    rfl
  · have hv : ∀ (inA : Bool) (J : List ι)
        (σ : LaurentSeries ℂ × SideForm n P.N (bif inA then P.aPart else P.aPartᶜ)) rest,
        valueAtField P.boundaryOrientation inA J σ F.1 rest = 0 := by
      rintro inA J ⟨c, k, α⟩ rest
      obtain rfl : α = 0 := Subtype.ext (funext fun y => isEmptyElim y)
      exact valueAtField_zero_form _ inA J c k fun hJ => field_zero F.2.1.1 ..
    funext l
    ext e
    rw [(hS F l e).2]
    exact finsum_eq_zero_of_forall_eq_zero fun a => by
      simp [simpleOperator, multipliedValue, hv]

section Functionals

variable {R : Type} [CommRing R] [Algebra ℝ R]
  {F G : List (compositeSpace n P.N ι ρ P.aPart deg).Point → R}

/-- On a closed manifold the weight of a list counts its variables, unless formal functions vanish
there. -/
theorem listWeight_eq_length (hF : F ∈ formalFunctions (compositeSpace n P.N ι ρ P.aPart deg) R)
    {l : List (compositeSpace n P.N ι ρ P.aPart deg).Point} (hl : F l ≠ 0) :
    listWeight l = l.length := by
  have h : ∀ x ∈ l, ∃ r, x.1 = Sum.inl r := fun x hx => by
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hx
    obtain ⟨r | c, α⟩ := x
    exacts [⟨r, rfl⟩, absurd (apply_field_of_isEmpty hF pre post c α) hl]
  rw [listWeight, List.map_congr_left (g := fun _ => (1 : ℤ)) fun x hx => by
    obtain ⟨r, hr⟩ := h x hx
    rw [hr, Sum.elim_inl]]
  simp

omit [IsEmpty P.N] in
/-- The BV Laplacian of a formal function is one. -/
theorem coordinateLaplacian_mem [Fintype ι] [Fintype ρ]
    (hF : F ∈ formalFunctions (compositeSpace n P.N ι ρ P.aPart deg) R) :
    coordinateLaplacian F ∈ formalFunctions (compositeSpace n P.N ι ρ P.aPart deg) R := by
  have h : coordinateLaplacian F = ∑ i : ι, ∑ r : ρ, koszulSign R 1 (1 + n * (1 - deg r)) •
      fun l => F (⟨Sum.inl (false, i, r), (1 : ℝ)⟩ :: ⟨Sum.inl (true, i, r), (1 : ℝ)⟩ :: l) := by
    funext l
    simp [coordinateLaplacian, Finset.sum_apply]
  rw [h]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _
    ⟨fun pre => hF.1 (_ :: _ :: pre), fun pre => hF.2.1 (_ :: _ :: pre),
      fun pre => hF.2.2 (_ :: _ :: pre)⟩

/-- **On a closed manifold formal functions are determined by their values on unit vectors.** -/
theorem eq_of_unitVectors (hF : F ∈ formalFunctions (compositeSpace n P.N ι ρ P.aPart deg) R)
    (hG : G ∈ formalFunctions (compositeSpace n P.N ι ρ P.aPart deg) R) {m : ℕ}
    (h : ∀ x : List (Bool × ι × ρ), x.length = m → F (x.map fun r => residualVariable (r, 1)) =
      G (x.map fun r => residualVariable (r, 1)))
    {l : List (compositeSpace n P.N ι ρ P.aPart deg).Point} (hl : l.length = m) : F l = G l := by
  suffices key : ∀ (post : List (compositeSpace n P.N ι ρ P.aPart deg).Point)
      (x : List (Bool × ι × ρ)), x.length + post.length = m →
      F ((x.map fun r => residualVariable (r, 1)) ++ post) =
        G ((x.map fun r => residualVariable (r, 1)) ++ post) from key l [] (by simpa using hl)
  intro post
  induction post with
  | nil => simpa using h
  | cons y post ih =>
    intro x hx
    obtain ⟨r | c, v⟩ := y
    · have h1 := ih (x ++ [r]) (by simpa [add_assoc, add_comm 1] using hx)
      rw [List.map_append, List.append_assoc] at h1
      have h2 := fun {F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → R} (hF : F ∈
          formalFunctions (compositeSpace n P.N ι ρ P.aPart deg) R) => hF.2.1
        (x.map fun r => residualVariable (r, 1)) post (Sum.inl r) v (1 : ℝ)
      rw [show v = (show ℝ from v) • (1 : ℝ) from (mul_one (show ℝ from v)).symm]
      exact (h2 hF).trans ((congrArg _ h1).trans (h2 hG).symm)
    · rw [apply_field_of_isEmpty hF, apply_field_of_isEmpty hG]

end Functionals

/-- **On a closed manifold the formal functionals of bounded order are states.** -/
theorem mem_boundedOrderStates
    {F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → LaurentSeries ℂ}
    (hF : F ∈ formalFunctions (compositeSpace n P.N ι ρ P.aPart deg) (LaurentSeries ℂ)) {c : ℤ}
    (hc : ∀ l e, 2 * e + listWeight l < c → (F l).coeff e = 0) :
    F ∈ boundedOrderStates ι ρ P.aPart deg P.boundaryOrientation := by
  refine ⟨⟨hF, fun pre post inA u v a b q α => ?_, fun r k w => ?_⟩, c, hc⟩
  · exact (apply_field_of_isEmpty hF pre post (inA, ⟨u ++ a :: b :: v, by simp⟩, q) α).trans
      (mul_eq_zero_of_right _
        (apply_field_of_isEmpty hF pre post (inA, ⟨u ++ b :: a :: v, by simp⟩, q) α)).symm
  rcases k with _ | k
  · have h : ∀ e, orderCoefficient F r w e =
        fun _ _ => (F (r.map residualVariable)).coeff e * 1 := fun e => by
      funext q β
      simp [orderCoefficient, variableList]
    refine ⟨⟨(F (r.map residualVariable)).order, fun e he q β => ?_⟩, fun e => ?_⟩
    · rw [h, HahnSeries.coeff_eq_zero_of_lt_order he, zero_mul]
    · rw [h]
      refine IsConfigurationSum.const_mul ?_ _
      have h1 := ((QuantisationTheory.BVBFV.one_mem_stateSpace (aPart := P.aPart)
        (oN := P.boundaryOrientation)).2.2 [] 0 w).2 0
      rwa [show orderCoefficient one [] w 0 = fun _ _ => 1 by
        funext q β
        simp [orderCoefficient, variableList, one]] at h1
  · have h : ∀ e, orderCoefficient F r w e = fun _ _ => 0 := fun e => by
      funext q β
      rw [orderCoefficient, variableList, List.ofFn_succ]
      exact congrArg (HahnSeries.coeff · e) (apply_field_of_isEmpty hF _ _ _ (β 0))
    exact ⟨⟨0, fun e _ q β => by rw [h]⟩, fun e => h e ▸ isConfigurationSum_zero _ w⟩

section Exact

variable [Fintype ι] [Fintype ρ]

omit [IsEmpty P.N] in
/-- The coefficients of the BV Laplacian. -/
theorem coeff_coordinateLaplacian
    (F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → LaurentSeries ℂ)
    (l : List (compositeSpace n P.N ι ρ P.aPart deg).Point) (e : ℤ) :
    (coordinateLaplacian F l).coeff e =
      coordinateLaplacian (coefficientPart F (l.length + 2) e) l := by
  simp [coordinateLaplacian, coefficientPart, HahnSeries.coeff_sum,
    QuantisationTheory.BVBFV.coeff_koszulSign_mul]

variable
  {ψ χ : ℝ → boundedOrderStates ι ρ P.aPart deg P.boundaryOrientation}
  (hψ : ∀ t ∈ Icc (0 : ℝ) 1, HasDegree (-1) (χ t).1 ∧ HasFunctionalDerivAt (fun s => (ψ s).1)
    (HahnSeries.single (2 : ℤ) (1 : ℂ) • coordinateLaplacian (χ t).1) t)

include hψ in
/-- On lists of one length and at one power of `ħ` the ends of a path with exact derivatives differ
by an exact term. -/
theorem exists_exact_coefficient (m : ℕ) (e : ℤ) :
    ∃ ξ ∈ formalFunctions (compositeSpace n P.N ι ρ P.aPart deg) ℂ, HasDegree (-1) ξ ∧
      ∀ l, l.length = m → coordinateLaplacian ξ l = ((ψ 1 - ψ 0).1 l).coeff (e + 2) := by
  let Δ : (List (compositeSpace n P.N ι ρ P.aPart deg).Point → ℂ) →ₗ[ℂ]
      {x : List (Bool × ι × ρ) // x.length = m} → ℂ :=
    { toFun := fun ξ x => coordinateLaplacian ξ (x.1.map fun r => residualVariable (r, 1))
      map_add' := fun F G => funext fun x => by
        simp [coordinateLaplacian, mul_add, Finset.sum_add_distrib]
      map_smul' := fun z F => funext fun x => by
        simp [coordinateLaplacian, Finset.mul_sum, mul_left_comm] }
  let S : Submodule ℂ (List (compositeSpace n P.N ι ρ P.aPart deg).Point → ℂ) :=
    { carrier := {ξ | HasDegree (-1) ξ}
      add_mem' := fun h h' l hl => by rw [Pi.add_apply, h l hl, h' l hl, add_zero]
      zero_mem' := fun l _ => rfl
      smul_mem' := fun z F h l hl => by rw [Pi.smul_apply, h l hl, smul_zero] }
  have : Finite {x : List (Bool × ι × ρ) // x.length = m} :=
    inferInstanceAs (Finite (List.Vector _ m))
  have key := sub_mem_of_hasDerivWithinAt
    (f := fun t x => ((ψ t).1 (x.1.map fun r => residualVariable (r, 1))).coeff (e + 2))
    (f' := fun t => Δ (coefficientPart (χ t).1 (m + 2) e))
    (S := (formalFunctions (compositeSpace n P.N ι ρ P.aPart deg) ℂ ⊓ S).map Δ)
    (fun t ht x => ((hψ t ht).2 _ (e + 2)).congr_deriv (by
      rw [Pi.smul_apply, smul_eq_mul, HahnSeries.coeff_single_mul, one_mul, add_sub_cancel_right,
        coeff_coordinateLaplacian, List.length_map, x.2]
      rfl)) fun t ht => Submodule.mem_map_of_mem ⟨coefficientPart_mem (χ t).2.1.1 _ _,
        fun l hl => by rw [coefficientPart, (hψ t ht).1 l hl, HahnSeries.coeff_zero, ite_self]⟩
  obtain ⟨ξ, ⟨hξ, hd⟩, h⟩ := key
  refine ⟨ξ, hξ, hd, fun l hl => ?_⟩
  refine (eq_of_unitVectors (coordinateLaplacian_mem hξ)
    (coefficientPart_mem (ψ 1 - ψ 0).2.1.1 m (e + 2)) (fun x hx => ?_) hl).trans (if_pos hl)
  refine (congrFun h ⟨x, hx⟩).trans (Eq.trans ?_ (if_pos (by simpa using hx)).symm)
  exact (HahnSeries.coeff_sub ..).symm

include hψ in
/-- **The ends of a path with exact derivatives differ by an exact term.** -/
theorem exists_exact : ∃ ξ : boundedOrderStates ι ρ P.aPart deg P.boundaryOrientation,
    HasDegree (-1) ξ.1 ∧
      (ψ 1 - ψ 0).1 = HahnSeries.single (2 : ℤ) (1 : ℂ) • coordinateLaplacian ξ.1 := by
  obtain ⟨hδ, c, hc⟩ := (ψ 1 - ψ 0).2
  have h : ∀ (m : ℕ) (e : ℤ), ∃ ξ ∈ formalFunctions (compositeSpace n P.N ι ρ P.aPart deg) ℂ,
      HasDegree (-1) ξ ∧ (∀ l, l.length + 2 = m →
        coordinateLaplacian ξ l = ((ψ 1 - ψ 0).1 l).coeff (e + 2)) ∧
          (2 * e + m + 2 < c → ξ = 0) := by
    intro m e
    by_cases hm : 2 ≤ m ∧ c ≤ 2 * e + m + 2
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm.1
      obtain ⟨ξ, hξ, hd, h⟩ := exists_exact_coefficient hψ k e
      exact ⟨ξ, hξ, hd, fun l hl => h l (by omega), fun h => absurd hm.2 (not_le.2 h)⟩
    · refine ⟨0, Submodule.zero_mem _, fun _ _ => rfl, fun l hl => ?_, fun _ => rfl⟩
      by_contra hne
      have h1 : ((ψ 1 - ψ 0).1 l).coeff (e + 2) ≠ 0 := fun h => hne (by
        rw [h]
        simp [coordinateLaplacian])
      have h2 := listWeight_eq_length hδ.1 (l := l) fun h => h1 (by rw [h]; rfl)
      exact h1 (hc l _ (by omega))
  choose g hg hd hΔ h0 using h
  have hb : ∀ m, BddBelow {e | g m e ≠ 0} := fun m => ⟨(c - m - 2) / 2, fun e he => by
    by_contra hlt
    exact he (h0 m e (by omega))⟩
  refine ⟨⟨ofCoefficients g hb, mem_boundedOrderStates (ofCoefficients_mem hg) (c := c - 2)
    fun l e he => ?_⟩, fun l hl => ?_, funext fun l => ?_⟩
  · by_contra hne
    have h1 := listWeight_eq_length (ofCoefficients_mem hg (hg := hb)) (l := l) fun h => hne (by
      rw [h]; rfl)
    exact hne (congrFun (h0 l.length e (by omega)) l)
  · ext e
    exact hd l.length e l hl
  · ext e
    have h1 := hΔ (l.length + 2) (e - 2) l rfl
    rw [sub_add_cancel] at h1
    rw [Pi.smul_apply, smul_eq_mul, HahnSeries.coeff_single_mul, one_mul, ← h1,
      coeff_coordinateLaplacian]
    simp only [coordinateLaplacian, coefficientPart, List.length_cons, if_pos]
    rfl

end Exact

/-- On a closed manifold the boundary operator maps every state to zero. -/
theorem isFormalImage_boundaryOperator_iff {W : ResidualSpace P}
    {V : BFLikeTheory n P.M (1 : ι → ℤ)}
    {F F' : List (compositeSpace n P.N ι ρ P.aPart deg).Point → LaurentSeries ℂ}
    (hF : F ∈ formalFunctions (compositeSpace n P.N ι ρ P.aPart deg) (LaurentSeries ℂ)) :
    IsFormalImage (W.boundaryOperator V) F F' ↔ F' = 0 := by
  have h := fun e => W.boundaryOperator_of_isEmpty V (ResidualStates.orderPart_mem hF e)
  refine ⟨fun h' => funext fun l => ?_, fun h' l e => ?_⟩
  · ext e
    rw [(h' l e).2]
    simp [h]
  · simp [h, h']

variable [Fintype ι] {V : BFLikeTheory n P.M (1 : ι → ℤ)} {W₀ W : ResidualSpace P}
  {φ φ' : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}

/-- **On a closed manifold two states are equivalent if and only if they are closed and differ by an
exact term** `ħ² Δ ξ`. -/
theorem areEquivalentStates_iff_exact : AreEquivalentStates V W₀ W φ φ' ↔
    ∃ ψ ψ' ξ : boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation,
      ψ.1 = φ ∧ ψ'.1 = φ' ∧ coordinateLaplacian φ = 0 ∧ coordinateLaplacian φ' = 0 ∧
        HasDegree (-1) ξ.1 ∧
          φ' - φ = HahnSeries.single (2 : ℤ) (1 : ℂ) • coordinateLaplacian ξ.1 := by
  have hs : HahnSeries.single (2 : ℤ) (1 : ℂ) ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  constructor
  · rintro ⟨Ω, τ, ψ, χ, hΩ, -, hc, rfl, rfl, hψ⟩
    have hτ := fun t ht => eq_zero_of_isGenerator (hc t ht).1
    have h0 : ∀ t ∈ Icc (0 : ℝ) 1, Ω t = 0 := fun t ht => by
      refine LinearMap.ext fun F => Subtype.ext (funext fun l => ?_)
      ext e
      have h1 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
        (f := fun t => ((Ω t F).1 l).coeff e) (f' := fun _ => 0)
        (fun s hs => ((hc s hs).2.2.2.2 F l e).congr_deriv (by simp [hτ s hs]))
        (fun _ _ => norm_zero.le) (left_mem_Icc.2 zero_le_one) ht
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h1
      rw [h1, (isFormalImage_boundaryOperator_iff F.2.1.1).1 (hΩ F)]
      rfl
    have hl : ∀ t ∈ Icc (0 : ℝ) 1, coordinateLaplacian (ψ t).1 = 0 := fun t ht => by
      have h1 := (hψ t ht).1
      dsimp only at h1
      rw [h0 t ht] at h1
      exact (smul_eq_zero.1 ((add_zero _).symm.trans h1)).resolve_left hs
    obtain ⟨ξ, hd, hξ⟩ := exists_exact (ψ := ψ) (χ := χ) fun t ht => ⟨(hψ t ht).2.1, by
      have h1 := (hψ t ht).2.2
      dsimp only at h1
      rw [h0 t ht, hτ t ht] at h1
      simpa using h1⟩
    exact ⟨ψ 0, ψ 1, ξ, rfl, rfl, hl 0 (left_mem_Icc.2 zero_le_one),
      hl 1 (right_mem_Icc.2 zero_le_one), hd, hξ⟩
  · rintro ⟨ψ, ψ', ξ, rfl, rfl, h, h', hd, hξ⟩
    have hΩ := fun (U : ResidualSpace P) (F : boundedOrderStates ι W.Res P.aPart W.deg
      P.boundaryOrientation) =>
        (isFormalImage_boundaryOperator_iff (W := U) (V := V) (F' := 0) F.2.1.1).2 rfl
    refine ⟨fun _ => 0, fun _ => 0, fun t => (HahnSeries.single 0 ((1 - t : ℝ) : ℂ) :
        LaurentSeries ℂ) • ψ + (HahnSeries.single 0 (t : ℂ) : LaurentSeries ℂ) • ψ', fun _ => ξ,
      hΩ W₀, hΩ W, fun t _ => ⟨zero_mem _, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl,
        fun _ _ _ _ _ _ => rfl, fun F l e => ?_⟩, by simp, by simp,
      fun t ht => ⟨?_, hd, fun l e => ?_⟩⟩
    · simpa using hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (0 : ℂ)
    · refine (add_zero _).trans (smul_eq_zero_of_right _ ?_)
      refine (coordinateLaplacian_add (_ • ψ.1) (_ • ψ'.1)).trans ?_
      rw [coordinateLaplacian_smul, coordinateLaplacian_smul, h, h', smul_zero, smul_zero, add_zero]
    · have h1 : ((HahnSeries.single (2 : ℤ) (1 : ℂ) • coordinateLaplacian ξ.1 + 0 - 0) l).coeff e =
          -1 * (ψ.1 l).coeff e + 1 * (ψ'.1 l).coeff e := by
        rw [add_zero, sub_zero, ← hξ, neg_one_mul, one_mul, neg_add_eq_sub]
        exact HahnSeries.coeff_sub ..
      have h2 : ∀ s : ℝ, ((((HahnSeries.single 0 ((1 - s : ℝ) : ℂ) : LaurentSeries ℂ) • ψ +
          (HahnSeries.single 0 (s : ℂ) : LaurentSeries ℂ) • ψ').1 l).coeff e) =
            (1 - (s : ℂ)) * (ψ.1 l).coeff e + (s : ℂ) * (ψ'.1 l).coeff e := fun s => by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
        refine (HahnSeries.coeff_add ..).trans (congrArg₂ _ ?_ ?_) <;>
          exact HahnSeries.coeff_single_zero_mul ..
      have h3 := Complex.ofRealCLM.hasDerivWithinAt (x := t) (s := Icc (0 : ℝ) 1)
      refine HasDerivWithinAt.congr_deriv (.congr (((h3.const_sub 1).mul_const _).add
        (h3.mul_const _)) (fun s _ => h2 s) (h2 t)) (Eq.trans ?_ h1.symm)
      simp

end Closed

end Supplements
