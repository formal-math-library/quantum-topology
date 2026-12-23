/-
Integrals along a seam of sums over graphs with marked variables.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Family
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.ManyFields
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamExponent.FrontVariable
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamExponent.Transfer
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamExponent.Twist

/-!
# Marked sums integrated along a seam

The sums over the graphs of two pieces in which given variables lie in no component have Gaussian
integrals along the seam, for any residual fields of the pieces.  A residual coordinate of the first
piece in front becomes one more marked variable, meets another variable, or passes through the seam
and becomes a field of the second piece; such a field in front is marked or meets another variable.

## Main definitions

* `BVBFV.markedIntegral`: the integral of the sums with marked variables.

## Main results

* `BVBFV.isBiformal_markedIntegral`: without marks it is formal in each list.
* `BVBFV.markedIntegral_cons_residual`: **a residual coordinate of the first piece in front.**
* `BVBFV.markedIntegral_cons_field`: **a field of the second piece in front.**

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {ι : Type}

section Piece

variable {P : PolarisedManifold n} (W : ResidualSpace P) (V : Interaction n P.M ι)

/-- Sums over graphs with marked variables are integrals of boundary fields with regular factors. -/
theorem isSingleExpansion_markedSum {inA : Bool} {A : Set P.N}
    (hA : A ⊆ bif inA then P.aPart else P.aPartᶜ) (Y a : List (W.gaugeData.variables ι).Point)
    {k : ℕ} (i : Fin k → ι) (K : ℕ) :
    IsSingleExpansion W.gaugeData A (fieldCoeff (fieldSeries (deg := W.deg) inA
      (markedSum P.orientation P.boundaryOrientation V Y) a) i K) :=
  ⟨K, _, hasSeamExpansion_markedSum W hA i Y a, fun _ _ _ _ => rfl⟩

/-- They vanish at each order on many fields in one part of the boundary. -/
theorem exists_forall_coeff_markedSum_eq_zero (inA : Bool)
    (Y a : List (W.gaugeData.variables ι).Point) (K : ℕ) :
    ∃ m, ∀ k, m < k → ∀ (i : Fin k → ι) (p : Fin k → Fin (n + 1)) β, ∀ K' ≤ K,
      PowerSeries.coeff K' (fieldSeries (deg := W.deg) inA
        (markedSum P.orientation P.boundaryOrientation V Y) a k i p β) = 0 := by
  refine ⟨K * maxArity V + ((Y ++ a).map (sideWeight (!inA))).sum +
    (Y ++ a).countP isResidualVariable, fun k hk i p β K' hK => ?_⟩
  have h0 : ((sideVariables W.deg inA i β).map
      (sideWeight (G := W.gaugeData) !inA)).sum = 0 := by
    rw [sideVariables, List.map_ofFn, List.sum_ofFn]
    simp [sideWeight, CompositeIndex.block?]
  have h1 : (sideVariables W.deg inA i β).countP (isResidualVariable (G := W.gaugeData)) = 0 :=
    List.countP_eq_zero.2 (List.forall_mem_ofFn_iff.2 fun r => by
      simp [isResidualVariable, CompositeIndex.block?])
  have h2 : (sideVariables W.deg inA i β).countP (isLetterVariable (G := W.gaugeData) inA) = k :=
    (List.countP_eq_length.2 (List.forall_mem_ofFn_iff.2 fun r => by
      simp [isLetterVariable, CompositeIndex.block?])).trans (List.length_ofFn ..)
  have h3 := Nat.mul_le_mul_right (maxArity V) hK
  refine coeff_markedSum_eq_zero_of_manyLetters inA _ _ ?_
  simp only [List.map_append, List.sum_append, List.countP_append, h0, h1, h2] at hk ⊢
  omega

end Piece

section LeafPairs

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {N : Type}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  [T2Space N] [CompactSpace N] {D : GaugeData n M N} {oN : Manifold.Orientation (𝓡 n) N}

/-- Variables that form a component together have even total degree. -/
theorem even_of_leafPairing_ne_zero (hdeg : ∀ r, D.deg r ≤ n + 1) {x z : (D.variables ι).Point}
    (h : leafPairing oN x z ≠ 0) :
    Even ((D.variables ι).degree x.1 + (D.variables ι).degree z.1) := by
  by_contra ho
  have h1 := leafPairing_parity oN hdeg 1 x z
  rw [koszulSign, one_mul, Int.negOnePow_odd _ (Int.not_even_iff_odd.1 ho)] at h1
  refine h ((smul_eq_zero.1 (?_ : (2 : ℝ) • leafPairing oN x z = 0)).resolve_left two_ne_zero)
  rw [two_smul]
  nth_rw 1 [← h1]
  simp

/-- A product with the pairs of a variable, as a combination with numbers. -/
theorem exists_coeff_leafPairing (y : (D.variables ι).Point) (a : List (D.variables ι).Point) :
    ∃ x : Fin a.length → LaurentPolynomial ℂ, ∀ (j : Fin a.length) (X : StateRing),
      koszulSign StateRing ((D.variables ι).listDegree (a.take j))
          ((D.variables ι).degree (a.get j).1) * (leafPairing oN y (a.get j) * X) =
        PowerSeries.C (x j) * X := by
  refine ⟨fun j => koszulSign _ ((D.variables ι).listDegree (a.take j))
    ((D.variables ι).degree (a.get j).1) * hbarMonomial (leafValue oN y (a.get j)) (-1),
      fun j X => ?_⟩
  rw [leafPairing_eq_constantCoefficient, constantCoefficient, map_mul, mul_assoc]
  simp [koszulSign]

end LeafPairs

variable {M₁ M₂ M : PolarisedManifold n}

/-- Forms of a degree above the dimension do not meet fields on the seam. -/
theorem slotSeries_eq_zero [DecidableEq ι] {G : BoundaryGluing M₂ M₁ M} {p : ℕ} (hp : n < p)
    (i₀ : ι) (χ : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin p]→L[ℝ] ℝ) (v : FieldSeries M₂ ι false) :
    slotSeries i₀ χ v = 0 := by
  funext k i q β
  cases k with
  | zero => rfl
  | succ k =>
    refine Finset.sum_eq_zero fun r _ => ?_
    split_ifs
    · rw [slotNumber, Manifold.integral, dif_neg (by rw [finrank_euclideanSpace_fin]; omega)]
      simp [constantCoefficient, hbarMonomial]
    · rfl

variable (G : BoundaryGluing M₂ M₁ M) (W₂ : ResidualSpace M₂)
  (W₁ : ResidualSpace M₁) (V₂ : Interaction n M₂.M ι) (V₁ : Interaction n M₁.M ι) [Fintype ι]

section Marked

variable (P a : List (W₂.gaugeData.variables ι).Point) (Q c : List (W₁.gaugeData.variables ι).Point)

/-- The sums over graphs with marked variables can be integrated along the seam. -/
theorem exists_isSeamIntegral_markedSum :
    ∃ w, IsSeamIntegral (deg₂ := W₂.deg) (deg₁ := W₁.deg) G
      (markedSum M₂.orientation M₂.boundaryOrientation V₂ P)
      (markedSum M₁.orientation M₁.boundaryOrientation V₁ Q) a c w :=
  (exists_isFieldIntegral (gd₂ := W₂.gaugeData) (gd₁ := W₁.gaugeData) rfl W₂.smooth_propagator
    rfl W₁.smooth_propagator (fun _ i K => Submodule.subset_span (isSingleExpansion_markedSum W₂ V₂
      (inA := false) G.seam₁_spec.2.2.2.2 P a i K)) (fun _ i K => Submodule.subset_span
        (isSingleExpansion_markedSum W₁ V₁ (inA := true) G.seam₂_spec.2.2.2.2 Q c i K))
    (fun K => (exists_forall_coeff_markedSum_eq_zero W₂ V₂ false P a K).imp fun _ h k hk i p β _ =>
      h k hk i p β) _).imp fun _ => isSeamIntegral_iff.2

/-- The integral along the seam of the sums over graphs with the marked variables `P` and `Q`. -/
def markedIntegral (P : List (W₂.gaugeData.variables ι).Point)
    (Q : List (W₁.gaugeData.variables ι).Point) (a : List (W₂.gaugeData.variables ι).Point)
    (c : List (W₁.gaugeData.variables ι).Point) : StateRing :=
  (exists_isSeamIntegral_markedSum G W₂ W₁ V₂ V₁ P a Q c).choose

theorem isSeamIntegral_markedIntegral :
    IsSeamIntegral (deg₂ := W₂.deg) (deg₁ := W₁.deg) G
      (markedSum M₂.orientation M₂.boundaryOrientation V₂ P)
      (markedSum M₁.orientation M₁.boundaryOrientation V₁ Q) a c
      (markedIntegral G W₂ W₁ V₂ V₁ P Q a c) :=
  (exists_isSeamIntegral_markedSum G W₂ W₁ V₂ V₁ P a Q c).choose_spec

theorem isFieldIntegral_markedIntegral :
    IsFieldIntegral G
      (fieldSeries (deg := W₂.deg) false (markedSum M₂.orientation M₂.boundaryOrientation V₂ P) a)
      (fieldSeries (deg := W₁.deg) true (markedSum M₁.orientation M₁.boundaryOrientation V₁ Q) c)
      ((W₂.gaugeData.variables ι).listDegree a) (markedIntegral G W₂ W₁ V₂ V₁ P Q a c) :=
  isSeamIntegral_iff.1 (isSeamIntegral_markedIntegral G W₂ W₁ V₂ V₁ P a Q c)

end Marked

/-- Without marks it is formal in each list. -/
theorem isBiformal_markedIntegral : IsBiformal (markedIntegral G W₂ W₁ V₂ V₁ [] []) := by
  refine isBiformal_of_isSeamIntegral ?_ ?_ fun a c =>
    isSeamIntegral_markedIntegral G W₂ W₁ V₂ V₁ [] a [] c
  · rw [markedSum_nil_eq_feynmanState]
    exact feynmanState_mem_formalFunctionals W₂.deg_le (feynmanStateConverges W₂ V₂)
  · rw [markedSum_nil_eq_feynmanState]
    exact feynmanState_mem_formalFunctionals W₁.deg_le (feynmanStateConverges W₁ V₁)

section Front

variable {G} {v₂ u₂ s₂ : FieldSeries M₂ ι false} {v₁ u₁ s₁ : FieldSeries M₁ ι true}
  {w w' : StateRing} {d : ℤ} {W₂ W₁}

/-- The integral of zero. -/
theorem isFieldIntegral_zero_left (h₁ : HasKernelsRight G v₁) : IsFieldIntegral G 0 v₁ d 0 := by
  simpa using IsFieldIntegral.sum_left (G := G) (v₂ := 0) (d := d) (∅ : Finset Unit) 0
    (v := fun _ => 0) (d' := fun _ => d) (w := 0) (by simp) (by simp) h₁ fun _ _ _ _ _ => rfl

/-- The integral of a sum of functions of fields `𝔹`. -/
theorem IsFieldIntegral.add_left (hu : IsFieldIntegral G u₂ v₁ d w)
    (hs : IsFieldIntegral G s₂ v₁ d w')
    (hv : ∀ k i q β, (∀ r, ∀ z ∉ range G.seam₁, (β r).1 z = 0) →
      v₂ k i q β = u₂ k i q β + s₂ k i q β) : IsFieldIntegral G v₂ v₁ d (w + w') := by
  have h := IsFieldIntegral.sum_left (G := G) (v₂ := v₂) (d := d) Finset.univ (fun _ : Bool => 1)
    (v := fun b => cond b u₂ s₂) (d' := fun _ => d) (w := fun b => cond b w w')
    (fun b _ => by cases b <;> assumption) (by simp) hu.hasKernelsRight fun k i q β hβ => by
      simp [hv k i q β hβ]
  simpa using h

/-- The integral of a sum of functions of fields `𝔸`. -/
theorem IsFieldIntegral.add_right (hu : IsFieldIntegral G v₂ u₁ d w)
    (hs : IsFieldIntegral G v₂ s₁ d w')
    (hv : ∀ k i q β, (∀ r, ∀ z ∉ range G.seam₂, (β r).1 z = 0) →
      v₁ k i q β = u₁ k i q β + s₁ k i q β) : IsFieldIntegral G v₂ v₁ d (w + w') := by
  have h := IsFieldIntegral.sum_right (G := G) (v₁ := v₁) (d := d) Finset.univ (fun _ : Bool => 1)
    (v := fun b => cond b u₁ s₁) (w := fun b => cond b w w')
    (fun b _ => by cases b <;> assumption) hu.hasKernelsLeft hu.exists_isSeamBound
    fun k i q β hβ => by simp [hv k i q β hβ]
  simpa using h

/-- A variable in front of a function of fields `𝔹`: the variable alone, and its pairs with the
other variables. -/
theorem IsFieldIntegral.front_left (y : (W₂.gaugeData.variables ι).Point)
    (a : List (W₂.gaugeData.variables ι).Point)
    {t₂ : List (W₂.gaugeData.variables ι).Point → FieldSeries M₂ ι false}
    {t : List (W₂.gaugeData.variables ι).Point → StateRing}
    (hu : IsFieldIntegral G u₂ v₁ ((W₂.gaugeData.variables ι).listDegree a) w)
    (hs : IsFieldIntegral G s₂ v₁ ((W₂.gaugeData.variables ι).listDegree (y :: a)) w')
    (ht : ∀ b, IsFieldIntegral G (t₂ b) v₁ ((W₂.gaugeData.variables ι).listDegree b) (t b))
    (hv : ∀ k i q β, (∀ r, ∀ z ∉ range G.seam₁, (β r).1 z = 0) → v₂ k i q β =
      koszulSign StateRing ((W₂.gaugeData.variables ι).degree y.1)
          (∑ r, (1 + n + (q r : ℕ) : ℤ)) * u₂ k i q β + s₂ k i q β +
        ∑ j : Fin a.length, koszulSign StateRing ((W₂.gaugeData.variables ι).listDegree (a.take j))
            ((W₂.gaugeData.variables ι).degree (a.get j).1) *
          (leafPairing M₂.boundaryOrientation y (a.get j) * t₂ (a.eraseIdx j) k i q β)) :
    IsFieldIntegral G v₂ v₁ ((W₂.gaugeData.variables ι).listDegree (y :: a))
      (w + w' + mul (linearPart (leafPairing M₂.boundaryOrientation y)) t a) := by
  classical
  obtain ⟨x, hx⟩ := exists_coeff_leafPairing (oN := M₂.boundaryOrientation) y a
  let S := Finset.univ.filter fun j => leafPairing M₂.boundaryOrientation y (a.get j) ≠ 0
  have hS : ∀ X : Fin a.length → StateRing, ∑ j : Fin a.length,
      koszulSign StateRing ((W₂.gaugeData.variables ι).listDegree (a.take j))
        ((W₂.gaugeData.variables ι).degree (a.get j).1) *
          (leafPairing M₂.boundaryOrientation y (a.get j) * X j) =
        ∑ j ∈ S, PowerSeries.C (x j) * X j := fun X => by
    simp only [← hx]
    refine (Finset.sum_filter_of_ne
      (p := fun j => leafPairing M₂.boundaryOrientation y (a.get j) ≠ 0) fun j _ h h0 => h ?_).symm
    rw [h0, zero_mul, mul_zero]
  have h0 := IsFieldIntegral.sum_left (d := (W₂.gaugeData.variables ι).listDegree (y :: a)) S x
    (fun j _ => ht (a.eraseIdx j)) (fun j hj => ?_) hu.hasKernelsRight fun _ _ _ _ _ => rfl
  · rw [mul_entry_apply (φ := linearPart (leafPairing M₂.boundaryOrientation y)) rfl
      fun _ _ _ => rfl]
    have h := hu.twist_left ((W₂.gaugeData.variables ι).degree y.1)
    have h' := (add_comm _ _).trans (listDegree_cons y a).symm ▸ h
    refine (h'.add_left hs fun _ _ _ _ _ => rfl).add_left
      ((hS fun j => t (a.eraseIdx j)).symm ▸ h0) fun k i q β hβ => ?_
    rw [hv k i q β hβ, hS]
  · obtain ⟨b, hb⟩ := even_of_leafPairing_ne_zero W₂.deg_le (Finset.mem_filter.1 hj).2
    have hp := ((List.getElem_cons_eraseIdx_perm j.2).map
      fun x => (W₂.gaugeData.variables ι).degree x.1).sum_eq
    refine ⟨-b, ?_⟩
    rw [listDegree_cons, GradedSpace.listDegree, GradedSpace.listDegree, ← hp, List.map_cons,
      List.sum_cons]
    linear_combination -hb

/-- A variable in front of a function of fields `𝔸`: the variable alone, and its pairs with the
other variables. -/
theorem IsFieldIntegral.front_right (x : (W₁.gaugeData.variables ι).Point)
    (c : List (W₁.gaugeData.variables ι).Point)
    {t₁ : List (W₁.gaugeData.variables ι).Point → FieldSeries M₁ ι true}
    {t : List (W₁.gaugeData.variables ι).Point → StateRing} {d D : ℤ}
    (hu : IsFieldIntegral G v₂ u₁ d w) (ht : ∀ b, IsFieldIntegral G v₂ (t₁ b) d (t b))
    (hD : ∀ k i q β, (∀ r, ∀ z ∉ range G.seam₁, (β r).1 z = 0) →
      ((∑ r, (1 + n + (q r : ℕ)) : ℤ) : ZMod 2) ≠ D → v₂ k i q β = 0)
    (hv : ∀ k i q β, (∀ r, ∀ z ∉ range G.seam₂, (β r).1 z = 0) → v₁ k i q β =
      koszulSign StateRing ((W₁.gaugeData.variables ι).degree x.1)
          (∑ r, (1 + (q r : ℕ) : ℤ)) * u₁ k i q β +
        ∑ j : Fin c.length, koszulSign StateRing ((W₁.gaugeData.variables ι).listDegree (c.take j))
            ((W₁.gaugeData.variables ι).degree (c.get j).1) *
          (leafPairing M₁.boundaryOrientation x (c.get j) * t₁ (c.eraseIdx j) k i q β)) :
    IsFieldIntegral G v₂ v₁ d (koszulSign StateRing D ((W₁.gaugeData.variables ι).degree x.1) * w +
      mul (linearPart (leafPairing M₁.boundaryOrientation x)) t c) := by
  obtain ⟨z, hz⟩ := exists_coeff_leafPairing (oN := M₁.boundaryOrientation) x c
  have h0 := IsFieldIntegral.sum_right (G := G) (d := d) Finset.univ z
    (fun j _ => ht (c.eraseIdx j)) hu.hasKernelsLeft hu.exists_isSeamBound fun _ _ _ _ _ => rfl
  rw [mul_entry_apply (φ := linearPart (leafPairing M₁.boundaryOrientation x)) rfl
    fun _ _ _ => rfl, koszulSign_comm]
  refine (hu.twist_right _ D hD).add_right
    ((Finset.sum_congr rfl fun j _ => (hz j _).symm) ▸ h0) fun k i q β hβ => ?_
  rw [hv k i q β hβ]
  simp only [hz]

end Front

variable {G W₂ W₁ V₂ V₁}

section Rules

variable (P a : List (W₂.gaugeData.variables ι).Point) (Q c : List (W₁.gaugeData.variables ι).Point)

/-- **A residual coordinate of the first piece in front** is in no component, or meets a field on
the seam, which is then a field of the other piece, or meets another variable. -/
theorem markedIntegral_cons_residual [DecidableEq ι] (hn : n ≠ 0) (inA : Bool) (i₀ : ι) (s : W₂.Res)
    (v : ℝ) (hs : W₂.deg s ≤ n) (α : formsOn M₁ (range G.seam₂) (W₂.deg s))
    (hα : Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ α.1 = residualOnSeam G W₂ s v) :
    markedIntegral G W₂ W₁ V₂ V₁ P Q (⟨Sum.inl (inA, i₀, s), v⟩ :: a) c =
      markedIntegral G W₂ W₁ V₂ V₁ (P ++ [⟨Sum.inl (inA, i₀, s), v⟩]) Q a c +
        (if inA then koszulSign StateRing (1 - W₂.deg s) ((W₂.gaugeData.variables ι).listDegree a) *
          markedIntegral G W₂ W₁ V₂ V₁ P Q a (seamField G W₁.deg i₀ α :: c) else 0) +
        outerLeft (leafPairing M₂.boundaryOrientation ⟨Sum.inl (inA, i₀, s), v⟩)
          (markedIntegral G W₂ W₁ V₂ V₁ P Q) a c := by
  have hw := isFieldIntegral_markedIntegral G W₂ W₁ V₂ V₁
  refine (isSeamIntegral_markedIntegral G W₂ W₁ V₂ V₁ P _ Q c).eq (isSeamIntegral_iff.2
    (IsFieldIntegral.front_left _ a (hw _ a Q c) ?_ (fun b => hw P b Q c)
      fun k i q β hβ => fieldSeries_markedSum_cons_residual hn P a inA i₀ s v i q β hβ))
  cases inA with
  | false => exact isFieldIntegral_zero_left (hw P a Q c).hasKernelsRight
  | true =>
    have h := IsFieldIntegral.slot (gd₂ := W₂.gaugeData) (gd₁ := W₁.gaugeData) hn rfl
      W₂.smooth_propagator rfl W₁.smooth_propagator (movesToFront_markedSum W₁.deg_le Q) hs α i₀
      (fun _ i K => isSingleExpansion_markedSum W₂ V₂ (inA := false) G.seam₁_spec.2.2.2.2 P a i K)
      (fun _ i K => isSingleExpansion_markedSum W₁ V₁ (inA := true) G.seam₂_spec.2.2.2.2 Q c i K)
      (fun _ i K => isSingleExpansion_markedSum W₁ V₁ (inA := true) G.seam₂_spec.2.2.2.2 Q _ i K)
      (hw P a Q _)
    rw [hα] at h
    rw [if_pos rfl, listDegree_cons]
    exact h

/-- A residual coordinate whose form has a degree above the dimension of the seam meets no field
there. -/
theorem markedIntegral_cons_residual_of_lt [DecidableEq ι] (hn : n ≠ 0) (inA : Bool) (i₀ : ι)
    (s : W₂.Res) (v : ℝ) (hs : n < W₂.deg s) :
    markedIntegral G W₂ W₁ V₂ V₁ P Q (⟨Sum.inl (inA, i₀, s), v⟩ :: a) c =
      markedIntegral G W₂ W₁ V₂ V₁ (P ++ [⟨Sum.inl (inA, i₀, s), v⟩]) Q a c +
        outerLeft (leafPairing M₂.boundaryOrientation ⟨Sum.inl (inA, i₀, s), v⟩)
          (markedIntegral G W₂ W₁ V₂ V₁ P Q) a c := by
  have hw := isFieldIntegral_markedIntegral G W₂ W₁ V₂ V₁
  rw [← add_zero (markedIntegral G W₂ W₁ V₂ V₁ (P ++ _) Q a c)]
  refine (isSeamIntegral_markedIntegral G W₂ W₁ V₂ V₁ P _ Q c).eq (isSeamIntegral_iff.2
    (IsFieldIntegral.front_left _ a (hw _ a Q c)
      (isFieldIntegral_zero_left (hw P a Q c).hasKernelsRight) (fun b => hw P b Q c)
      fun k i q β hβ => ?_))
  rw [fieldSeries_markedSum_cons_residual hn P a inA i₀ s v i q β hβ, slotSeries_eq_zero hs]
  split_ifs <;> rfl

/-- **A field of the second piece in front** is in no component or meets another variable. -/
theorem markedIntegral_cons_field (hn : n ≠ 0) (x : (W₁.gaugeData.variables ι).Point)
    (hx : isResidualVariable x = false) :
    markedIntegral G W₂ W₁ V₂ V₁ P Q a (x :: c) =
      koszulSign StateRing ((W₂.gaugeData.variables ι).listDegree P +
          (W₂.gaugeData.variables ι).listDegree a) ((W₁.gaugeData.variables ι).degree x.1) *
        markedIntegral G W₂ W₁ V₂ V₁ P (Q ++ [x]) a c +
      mul (linearPart (leafPairing M₁.boundaryOrientation x))
        (markedIntegral G W₂ W₁ V₂ V₁ P Q a) c := by
  have hw := isFieldIntegral_markedIntegral G W₂ W₁ V₂ V₁
  refine (isSeamIntegral_markedIntegral G W₂ W₁ V₂ V₁ P a Q _).eq (isSeamIntegral_iff.2
    (IsFieldIntegral.front_right x c (hw P a (Q ++ [x]) c) (fun b => hw P a Q b)
      (fun k i q β hβ h => markedSum_eq_zero_of_listDegree_ne W₂.deg_le fun h0 => h ?_)
      fun k i q β _ => fieldSeries_markedSum_cons_field hn true Q c hx i q β))
  have h1 : (W₂.gaugeData.variables ι).listDegree (sideVariables W₂.deg false i β ++ a) =
      ∑ r, ((n : ℤ) - 1 - (q r : ℕ)) + (W₂.gaugeData.variables ι).listDegree a := by
    simp only [GradedSpace.listDegree, List.map_append, List.sum_append, sideVariables,
      List.map_ofFn, List.sum_ofFn]
    refine congrArg (· + _) (Finset.sum_congr rfl fun r _ => ?_)
    show compositeDegree n false 1 - ((q r : ℕ) : ℤ) = _
    simp [compositeDegree]
  have h2 : ∑ r, (1 + n + (q r : ℕ) : ℤ) = 2 * (k * n) +
      ((W₂.gaugeData.variables ι).listDegree P + (W₂.gaugeData.variables ι).listDegree a) := by
    rw [h1] at h0
    have h3 : ∑ r, (1 + n + (q r : ℕ) : ℤ) + ∑ r, ((n : ℤ) - 1 - (q r : ℕ)) = k * (2 * n) := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun r _ => show _ = (2 * n : ℤ) by ring]
      simp
    linear_combination h3 - h0
  rw [h2, Int.cast_add, Int.cast_mul]
  simp [show (2 : ZMod 2) = 0 from rfl]

end Rules

end BVBFV
