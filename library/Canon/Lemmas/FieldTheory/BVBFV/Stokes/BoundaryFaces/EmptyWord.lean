/-
Outer graphs without insertions at the point of collapse.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.FirstPointIntegral
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.OuterGraphs
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights

/-!
# Collapses without external fields

An outer graph without numbered insertions is a graph on the other variables.  Its signed product
with a form at the first boundary point integrates to the integral of the form times that of the
integrand of the graph, and on a boundary of dimension zero the other points avoid that point.

## Main definitions

* `BVBFV.restJoins`: an outer graph without numbered insertions as a graph.

## Main results

* `BVBFV.sum_outerGraphs_empty`: sums over such outer graphs.
* `BVBFV.configurationIntegral_outerFaceIntegrand_empty`: **the product**, and
  `BVBFV.configurationIntegral_outerFaceIntegrand_empty_of_dim_zero` in dimension zero.

This file contains lemmas and auxiliary definitions only.
-/

open Function Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {o : ℕ} {τ : Fin o → V.Monomial} {R : List (G.variables ι).Point}

/-- An outer graph without numbered insertions as a graph. -/
def restJoins (P : Fin 0 ⊕ HalfEdge V G τ R → (Fin 0 ⊕ HalfEdge V G τ R) ⊕ Fin R.length) :
    HalfEdge V G τ R → HalfEdge V G τ R ⊕ Fin R.length :=
  fun g => (P (Sum.inr g)).map (Sum.elim Fin.elim0 id) id

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- An outer graph without numbered insertions by its graph. -/
theorem apply_inr_eq_restJoins
    (P : Fin 0 ⊕ HalfEdge V G τ R → (Fin 0 ⊕ HalfEdge V G τ R) ⊕ Fin R.length)
    (g : HalfEdge V G τ R) : P (Sum.inr g) = (restJoins P g).map Sum.inr id := by
  show P (Sum.inr g) = ((P (Sum.inr g)).map (Sum.elim Fin.elim0 id) id).map Sum.inr id
  rcases P (Sum.inr g) with (i | g') | a
  · exact i.elim0
  · rfl
  · rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **Outer graphs without numbered insertions are graphs.** -/
theorem isOuterGraph_empty_iff (w : Fin 0 → ι ⊕ ι)
    (P : Fin 0 ⊕ HalfEdge V G τ R → (Fin 0 ⊕ HalfEdge V G τ R) ⊕ Fin R.length) :
    IsOuterGraph w P ↔ IsGraph V G τ R (restJoins P) := by
  have hP := apply_inr_eq_restJoins P
  constructor
  · intro h
    refine ⟨fun g g' hg => ?_, fun g a hg => ?_, fun a ha => ?_⟩
    · obtain ⟨hb, hf, -, hv⟩ := h.1 (Sum.inr g) (Sum.inr g') (by rw [hP, hg]; rfl)
      refine ⟨?_, hf, fun u u' hu hu' => hv u u' (congrArg Sum.inr hu) (congrArg Sum.inr hu')⟩
      show (P (Sum.inr g')).map (Sum.elim Fin.elim0 id) id = _
      rw [hb]
      rfl
    · exact h.2.1 (Sum.inr g) a (by rw [hP, hg]; rfl)
    · obtain ⟨c, hc, huniq⟩ := h.2.2 a ha
      rcases c with i | g
      · exact i.elim0
      refine ⟨g, by simp [restJoins, hc], fun g' hg' => ?_⟩
      exact Sum.inr_injective (huniq (Sum.inr g') (show P (Sum.inr g') = _ by rw [hP, hg']; rfl))
  · intro h
    refine ⟨fun c c' hc => ?_, fun c a hc => ?_, fun a ha => ?_⟩
    · rcases c with i | g
      · exact i.elim0
      rcases c' with i | g'
      · exact i.elim0
      obtain ⟨hb, hf, hv⟩ := h.1 g g' (by simp [restJoins, hc])
      exact ⟨by rw [hP, hb]; rfl, hf, fun s _ _ _ => s.elim0, fun u u' hu hu' =>
        hv u u' (Sum.inr_injective hu) (Sum.inr_injective hu')⟩
    · rcases c with i | g
      · exact i.elim0
      exact h.2.1 g a (by simp [restJoins, hc])
    · obtain ⟨g, hg, huniq⟩ := h.2.2 a ha
      refine ⟨Sum.inr g, show P (Sum.inr g) = _ by rw [hP, hg]; rfl, fun c hc => ?_⟩
      rcases c with i | g'
      · exact i.elim0
      exact congrArg Sum.inr (huniq g' (by simp [restJoins, hc]))

open Classical in
omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Sums over outer graphs without numbered insertions. -/
theorem sum_outerGraphs_empty (w : Fin 0 → ι ⊕ ι) {A : Type*} [AddCommMonoid A]
    (F : (HalfEdge V G τ R → HalfEdge V G τ R ⊕ Fin R.length) → A) :
    ∑ P ∈ Finset.univ.filter (IsOuterGraph (τ' := τ) (l := R) w), F (restJoins P) =
      ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ R), F Γ := by
  refine Finset.sum_bij' (fun P _ => restJoins P)
    (fun Γ _ c => (Γ (Sum.elim Fin.elim0 id c)).map Sum.inr id) (fun P hP => ?_) (fun Γ hΓ => ?_)
    (fun P _ => ?_) (fun Γ _ => ?_) fun P _ => rfl
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
    exact (isOuterGraph_empty_iff w P).1 hP
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hΓ ⊢
    refine (isOuterGraph_empty_iff w _).2 ?_
    convert hΓ using 1
    funext g
    simp only [restJoins, Sum.elim_inr, id]
    cases Γ g <;> rfl
  · funext c
    rcases c with i | g
    · exact i.elim0
    · exact (apply_inr_eq_restJoins P g).symm
  · funext g
    simp only [restJoins, Sum.elim_inr, id]
    cases Γ g <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The edges of an outer graph without numbered insertions. -/
theorem outerEdgeCount_empty
    (P : Fin 0 ⊕ HalfEdge V G τ R → (Fin 0 ⊕ HalfEdge V G τ R) ⊕ Fin R.length) :
    outerEdgeCount P = edgeCount V G τ R (restJoins P) := by
  rw [outerEdgeCount, edgeCount]
  congr 1
  refine Finset.card_bij' (fun c _ => Sum.elim Fin.elim0 id c) (fun g _ => Sum.inr g) ?_ ?_ ?_ ?_
  · intro c hc
    rcases c with i | g
    · exact i.elim0
    · simpa [restJoins] using hc
  · intro g hg
    simpa [restJoins] using hg
  · intro c _
    rcases c with i | g
    · exact i.elim0
    · rfl
  · intro g _
    rfl

variable {w : Fin 0 → ι ⊕ ι}
  (P : Fin 0 ⊕ HalfEdge V G τ R → (Fin 0 ⊕ HalfEdge V G τ R) ⊕ Fin R.length)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The slots of an outer graph without numbered insertions. -/
theorem outerFactorSlots_empty :
    outerFactorSlots w P = (graphSlots V G τ R (restJoins P)).map (Sum.map id Sum.inr) := by
  simp only [outerFactorSlots, graphSlots, outerInsertionList, List.map_append, List.map_map,
    List.finRange_zero, List.map_nil, List.nil_append, List.filter_map]
  congr 2
  refine List.filter_congr fun g _ => ?_
  simp only [comp_apply, outerHasFactor, HalfEdge.hasFactor, restJoins, Sum.isLeft_map]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The factor at a slot of an outer graph without numbered insertions. -/
theorem collapsedForm_empty (x : Fin o → M) (y : Fin (boundaryCount G R + 1) → N)
    (z : GraphSlot V G τ R) :
    collapsedForm P x y (Sum.map id Sum.inr z) =
      (slotHom (restJoins P) x (Fin.tail y) z).comp (configurationTail n o (boundaryCount G R)) := by
  rcases z with (i | b) | g
  · rfl
  · rfl
  · show collapsedJoinForm x y (Sum.inr g) (P (Sum.inr g)) =
      HomForm.comp (V := ConfigurationVector n o (boundaryCount G R))
        ⟨insertionDegree (restJoins P g), insertionFormAt x (Fin.tail y) g (restJoins P g)⟩ _
    rw [apply_inr_eq_restJoins P g]
    rcases restJoins P g with g' | a
    · rcases g with g | g <;> rcases g' with g' | g' <;> rfl
    · rcases g with g | g <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The data at a slot of an outer graph without numbered insertions. -/
theorem outerData_empty (z : GraphSlot V G τ R) :
    outerData P (Sum.map id Sum.inr z) = slotData (restJoins P) z := by
  rcases z with (i | b) | g
  · rfl
  · rfl
  · simp only [Sum.map_inr, outerData, outerDegree, outerVariable, slotData, slotDegree,
      slotPosition, insertionDegree, apply_inr_eq_restJoins P g]
    cases restJoins P g <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The sign of the order of an outer graph without numbered insertions. -/
theorem outerActionSign_empty :
    outerActionSign w P = sortingSign (actionOrder V G τ R (HalfEdge.rank (restJoins P))) := by
  rw [outerActionSign, actionOrder_eq_keyed]
  congr 1
  simp only [keyed, outerActionSlots, List.finRange_zero, List.map_nil, List.append_nil,
    List.map_map]
  refine List.map_congr_left fun z _ => ?_
  rcases z with (i | b) | g
  · rfl
  · rfl
  · refine Prod.ext rfl ?_
    simp only [comp_apply, Sum.map_inr, outerItemKey, slotKey, outerRank, HalfEdge.rank,
      apply_inr_eq_restJoins P g]
    have hf : slotField w (Sum.inr g : Fin 0 ⊕ HalfEdge V G τ R) = g.field := rfl
    rw [hf]
    rcases restJoins P g with g' | a <;> rcases g.field with i | i <;>
      simp [outerPlace]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Forms of degree above the dimension vanish. -/
theorem eq_zero_of_dimension_lt {o m q : ℕ} (h : o * (n + 1) + m * n < q)
    (a : ConfigurationVector n o m [⋀^Fin q]→L[ℝ] ℝ) : a = 0 := by
  refine ContinuousAlternatingMap.ext fun v => a.toAlternatingMap.map_linearDependent v
    fun hli => ?_
  have h1 := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at h1
  simp [finrank_prod, finrank_pi_fintype] at h1
  omega

variable {x : Fin o → M} {y : Fin (boundaryCount G R + 1) → N}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A signed product with a form of the wrong degree vanishes. -/
theorem outerFaceIntegrand_empty_of_ne {q : ℕ} (hq : q ≠ n)
    (σ : (z : N) → TangentSpace (𝓡 n) z [⋀^Fin q]→L[ℝ] ℝ)
    (v : Fin (o * (n + 1) + (boundaryCount G R + 1) * n) →
      ConfigurationVector n o (boundaryCount G R + 1)) :
    outerFaceIntegrand w P σ x y v = 0 := by
  refine mul_eq_zero_of_right _ ?_
  simp only [outerFactorSlots_empty, List.map_map, Function.comp_def, collapsedForm_empty]
  set B := (graphSlots V G τ R (restJoins P)).map (slotHom (restJoins P) x (Fin.tail y))
  rw [show ((graphSlots V G τ R (restJoins P)).map fun z =>
      (slotHom (restJoins P) x (Fin.tail y) z).comp (configurationTail n o (boundaryCount G R))) =
      B.map (fun f => f.comp (configurationTail n o (boundaryCount G R))) by
    simp [B, Function.comp_def]]
  rcases Nat.lt_or_gt_of_ne hq with hlt | hgt
  · by_cases hd : degreeSum (B.map fun f => f.comp (configurationTail n o (boundaryCount G R))) +
        q = o * (n + 1) + (boundaryCount G R + 1) * n
    · set B' := B.map fun f => f.comp (configurationTail n o (boundaryCount G R)) with hB'
      have hB : wedgeForm (degreeSum B') B' = 0 := by
        refine ContinuousAlternatingMap.ext fun u => ?_
        have hdim : o * (n + 1) + boundaryCount G R * n < degreeSum B' := by nlinarith
        rw [wedgeForm_apply]
        simp only [B', wedgeValue_map_comp]
        rw [← wedgeForm_apply, eq_zero_of_dimension_lt hdim (wedgeForm (degreeSum B') B)]
        rfl
      rw [wedgeValue_congr_cast _ hd, ← wedgeForm_apply,
        wedgeForm_append B' _ rfl (show degreeSum [(⟨q, _⟩ :
          HomForm (ConfigurationVector n o (boundaryCount G R + 1)))] = q by simp [degreeSum]),
        hB, ← zero_smul ℝ (0 : ConfigurationVector n o (boundaryCount G R + 1)
          [⋀^Fin (degreeSum B')]→L[ℝ] ℝ), Manifold.WedgeAlgebra.wedgeAt_smul_left, zero_smul]
      rfl
    · refine wedgeValue_of_degreeSum_ne ?_ _
      rw [degreeSum_append]
      simpa [degreeSum] using hd
  · refine wedgeValue_eq_zero_of_mem (q := q) (List.mem_append_right _ (List.mem_singleton.2
      (congrArg (Sigma.mk q) (ContinuousAlternatingMap.ext fun u => ?_)))) _
    refine ((show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from σ (y 0)).toAlternatingMap
      |>.map_linearDependent (fun i => boundaryProjection n 0 (u i)) fun hli => ?_).symm
    have h1 := hli.fintype_card_le_finrank
    simp at h1
    omega

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The signed product with a form of top degree** is the product with the integrand. -/
theorem outerFaceIntegrand_empty (hdeg : ∀ t, G.deg t ≤ n + 1) (hP : IsOuterGraph w P)
    (σ : (z : N) → TangentSpace (𝓡 n) z [⋀^Fin n]→L[ℝ] ℝ) (x : Fin o → M)
    (y : Fin (boundaryCount G R + 1) → N)
    (v : Fin (o * (n + 1) + (boundaryCount G R + 1) * n) →
      ConfigurationVector n o (boundaryCount G R + 1)) :
    outerFaceIntegrand w P σ x y v =
      (-1) ^ (boundaryCount G R * n * n) * (signValue (graphSign (restJoins P)) * wedgeValue
        [(⟨_, (wedgeForm (o * (n + 1) + boundaryCount G R * n)
            ((graphSlots V G τ R (restJoins P)).map
              (slotHom (restJoins P) x (Fin.tail y)))).compContinuousLinearMap
              (configurationTail n o (boundaryCount G R))⟩ :
            HomForm (ConfigurationVector n o (boundaryCount G R + 1))),
          ⟨n, (show EuclideanSpace ℝ (Fin n) [⋀^Fin n]→L[ℝ] ℝ from σ (y 0)).compContinuousLinearMap
            (boundaryProjection n 0)⟩] v) := by
  set Γ := restJoins P
  have hΓ : IsGraph V G τ R Γ := (isOuterGraph_empty_iff w P).1 hP
  set B := (graphSlots V G τ R Γ).map (slotHom Γ x (Fin.tail y))
  set T := configurationTail n o (boundaryCount G R)
  have hlist : (outerFactorSlots w P).map (collapsedForm P x y) = B.map (fun f => f.comp T) := by
    simp [outerFactorSlots_empty, B, T, Γ, Function.comp_def, collapsedForm_empty]
  set q₀ := o * (n + 1) + boundaryCount G R * n
  set s : HomForm (ConfigurationVector n o (boundaryCount G R + 1)) :=
    ⟨n, (show EuclideanSpace ℝ (Fin n) [⋀^Fin n]→L[ℝ] ℝ from σ (y 0)).compContinuousLinearMap
      (boundaryProjection n 0)⟩
  rw [outerFaceIntegrand, hlist]
  by_cases hd : degreeSum B = q₀
  swap
  · rw [wedgeValue_of_degreeSum_ne ?_, show wedgeForm q₀ B = 0 from dif_neg hd]
    · have h0 : wedgeValue [(⟨q₀, (0 : ConfigurationVector n o (boundaryCount G R) [⋀^Fin q₀]→L[ℝ] ℝ
          ).compContinuousLinearMap T⟩ : HomForm _), s] v = 0 :=
        wedgeValue_eq_zero_of_mem (q := q₀) (List.mem_cons.2 (Or.inl (congrArg (Sigma.mk q₀)
          (ContinuousAlternatingMap.ext fun u => rfl)))) v
      rw [h0]
      simp
    · rw [degreeSum_append, degreeSum_map_comp]
      simp only [degreeSum, Nat.add_zero]
      intro h
      exact hd (by simp only [q₀]; linarith)
  have hw : wedgeValue (B.map (fun f => f.comp T) ++ [s]) v =
      wedgeValue [(⟨q₀, (wedgeForm q₀ B).compContinuousLinearMap T⟩ : HomForm _), s] v := by
    have hd' : degreeSum (B.map fun f => f.comp T) = q₀ := by rw [degreeSum_map_comp, hd]
    have h1 : wedgeForm q₀ (B.map fun f => f.comp T) = (wedgeForm q₀ B).compContinuousLinearMap T :=
      ContinuousAlternatingMap.ext fun u => by
        rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, wedgeForm_apply,
          wedgeForm_apply, wedgeValue_map_comp]
    have hD : q₀ + n = o * (n + 1) + (boundaryCount G R + 1) * n := by simp only [q₀]; ring
    rw [wedgeValue_congr_cast _ hD, wedgeValue_congr_cast _ hD, ← wedgeForm_apply,
      wedgeForm_append _ _ hd' (show degreeSum [s] = n from Nat.add_zero n), h1,
      ← wedgeForm_apply, ← wedgeForm_singleton ((wedgeForm q₀ B).compContinuousLinearMap T),
      ← wedgeForm_append [(⟨q₀, (wedgeForm q₀ B).compContinuousLinearMap T⟩ : HomForm _)] [s]
        (Nat.add_zero q₀) (Nat.add_zero n)]
    simp only [wedgeForm_singleton, List.singleton_append]
  rw [hw, ← mul_assoc]
  congr 1
  -- the sign
  set data := (graphSlots V G τ R Γ).map (slotData Γ)
  have hdata : (outerFactorSlots w P).map (outerData P) = data := by
    simp [outerFactorSlots_empty, data, Γ, Function.comp_def, outerData_empty]
  have heven : Even (degreeTotal (dataItems data)) := by
    have h := ListSplit.even_group hΓ hdeg x (Fin.tail y) (graphSlots V G τ R Γ) fun _ h => h
    rw [((flatMap_slotBlock_perm hΓ).map slotItemDegree).sum_eq, sum_actionSlots] at h
    have hsum : (data.map Prod.fst).sum = (q₀ : ℤ) := by
      rw [← hd, natCast_degreeSum]
      simp [data, B, Function.comp_def, slotData, slotHom]
    rw [hsum] at h
    have := h.neg
    simpa [q₀] using this
  have hdim : ∀ D : ℤ, dataSign D data = dataSign 0 data := fun D => by
    rw [dataSign_dim, Int.negOnePow_even _ (heven.mul_left D), one_mul]
  rw [outerProductSign, graphSign, outerActionSign_empty, shiftedOuterData, hdata, dataSign_append,
    dataSign_map_key _ _ (fun a b h => Nat.add_lt_add_right h 1), hdim,
    hdim (configurationDimension n o (boundaryCount G R) : ℤ)]
  have h0 : ∀ l : List (ℤ × ℕ), crossParity l [((0 : ℤ), (0 : ℕ))] = 0 := fun l => by
    refine List.sum_eq_zero fun z hz => ?_
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hz
    simp [List.filter_cons, apply_ite]
  simp [dataSign, dataItems, degreeTotal, h0, signValue_mul]
  rw [show (boundaryCount G R : ℤ) * n * n = ((boundaryCount G R * n * n : ℕ) : ℤ) by push_cast; rfl,
    show crossParity [((0 : ℤ), (0 : ℕ))] ([] : List (ℤ × ℕ)) = 0 from rfl]
  simp [signValue, Int.negOnePow_def, Γ]
  ring_nf
  rw [show (boundaryCount G R : ℤ) * (n : ℤ) ^ 2 = ((boundaryCount G R * n ^ 2 : ℕ) : ℤ) by
    push_cast; rfl, zpow_natCast]
  push_cast
  ring

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N)

variable {oM oN} in
/-- The product of the forms of an integrable graph is integrable. -/
theorem isConfigurationIntegrable_wedgeForm_slotHom
    {Γ : HalfEdge V G τ R → HalfEdge V G τ R ⊕ Fin R.length} (hΓ : IsGraph V G τ R Γ)
    (h : IsConfigurationIntegrable oM oN (graphIntegrand V G τ R Γ)) :
    IsConfigurationIntegrable oM oN fun x ys v =>
      ((wedgeForm _ ((graphSlots V G τ R Γ).map (slotHom Γ x ys)) v : ℝ) : ℂ) := by
  convert h.mul_left ((signValue (graphSign Γ) : ℝ) : ℂ) using 4 with x ys v
  have hs := congrArg (fun r : ℝ => (r : ℂ)) (signValue_mul_self (graphSign Γ))
  rw [graphIntegrand_eq_graphSign _ hΓ, wedgeForm_apply]
  simp only [signValue, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_one] at hs ⊢
  rw [← mul_assoc, hs, one_mul]

/-- **The integral is a product.** -/
theorem configurationIntegral_outerFaceIntegrand_empty (hdeg : ∀ t, G.deg t ≤ n + 1)
    (hn : n ≠ 0) (hP : IsOuterGraph w P)
    (hint : IsConfigurationIntegrable oM oN (graphIntegrand V G τ R (restJoins P))) {q : ℕ}
    {σ : (z : N) → TangentSpace (𝓡 n) z [⋀^Fin q]→L[ℝ] ℝ}
    (hσ : Manifold.ContinuousInCharts (𝓡 n) σ) :
    configurationIntegral oM oN (fun x y v => (outerFaceIntegrand w P σ x y v : ℂ)) =
      ((Manifold.integral (𝓡 n) oN σ : ℝ) : ℂ) *
        configurationIntegral oM oN (graphIntegrand V G τ R (restJoins P)) := by
  rcases eq_or_ne q n with rfl | hq
  swap
  · simp only [outerFaceIntegrand_empty_of_ne P hq σ]
    rw [show Manifold.integral (𝓡 n) oN σ = 0 from dif_neg (by simpa using hq)]
    simp [Supplements.configurationIntegral_zero]
  have hΦ := isConfigurationIntegrable_wedgeForm_slotHom ((isOuterGraph_empty_iff w P).1 hP) hint
  simp only [outerFaceIntegrand_empty P hdeg hP σ, Complex.ofReal_mul]
  rw [configurationIntegral_mul_left, configurationIntegral_mul_left,
    configurationIntegral_firstPoint oM oN hn (Φ := fun x ys => wedgeForm _
      ((graphSlots V G τ R (restJoins P)).map (slotHom (restJoins P) x ys))) hΦ
      (isConfigurationIntegrable_firstPointProduct oM oN hσ hΦ),
    show graphIntegrand V G τ R (restJoins P) = fun x ys v =>
      ((signValue (graphSign (restJoins P)) : ℝ) : ℂ) *
        ((wedgeForm _ ((graphSlots V G τ R (restJoins P)).map (slotHom (restJoins P) x ys)) v : ℝ) :
          ℂ) from funext fun x => funext fun ys => funext fun v => by
      rw [graphIntegrand_eq_graphSign _ ((isOuterGraph_empty_iff w P).1 hP), wedgeForm_apply]
      simp [signValue],
    configurationIntegral_mul_left]
  push_cast
  set e := boundaryCount G R * _ * _
  have he : ((-1 : ℂ) ^ e) * (-1 : ℂ) ^ e = 1 := by rw [← pow_add, Even.neg_one_pow ⟨e, rfl⟩]
  linear_combination ((signValue (graphSign (restJoins P)) : ℝ) : ℂ) *
    ((Manifold.integral _ oN σ : ℝ) : ℂ) * configurationIntegral oM oN (fun x ys v =>
      ((wedgeForm _ ((graphSlots V G τ R (restJoins P)).map (slotHom (restJoins P) x ys)) v : ℝ) :
          ℂ)) * he

open Classical in
/-- **In dimension zero** the other points avoid the point of collapse. -/
theorem configurationIntegral_outerFaceIntegrand_empty_of_dim_zero
    (hdeg : ∀ t, G.deg t ≤ n + 1) (hn : n = 0) (hP : IsOuterGraph w P)
    (hint : IsConfigurationIntegrable oM oN (graphIntegrand V G τ R (restJoins P))) {q : ℕ}
    {σ : (z : N) → TangentSpace (𝓡 n) z [⋀^Fin q]→L[ℝ] ℝ}
    (hσ : Manifold.ContinuousInCharts (𝓡 n) σ) :
    configurationIntegral oM oN (fun x y v => (outerFaceIntegrand w P σ x y v : ℂ)) =
      ∑ᶠ y : N, ((Manifold.integral (𝓡 n) oN (fun z => if z = y then σ z else 0) : ℝ) : ℂ) *
        configurationIntegral oM oN (fun x ys v =>
          if y ∈ Set.range ys then 0 else graphIntegrand V G τ R (restJoins P) x ys v) := by
  rcases eq_or_ne q n with rfl | hq
  swap
  · simp only [outerFaceIntegrand_empty_of_ne P hq σ]
    have h : ∀ f : (z : N) → TangentSpace (𝓡 n) z [⋀^Fin q]→L[ℝ] ℝ,
        Manifold.integral (𝓡 n) oN f = 0 := fun f => dif_neg (by simpa using hq)
    simp [h, Supplements.configurationIntegral_zero]
  subst hn
  have hΦ := isConfigurationIntegrable_wedgeForm_slotHom ((isOuterGraph_empty_iff w P).1 hP) hint
  simp only [outerFaceIntegrand_empty P hdeg hP σ, Complex.ofReal_mul]
  rw [configurationIntegral_mul_left, configurationIntegral_mul_left,
    configurationIntegral_firstPoint_of_dim_zero oM oN rfl (Φ := fun x ys => wedgeForm _
      ((graphSlots V G τ R (restJoins P)).map (slotHom (restJoins P) x ys))) hΦ
      (isConfigurationIntegrable_firstPointProduct oM oN hσ hΦ),
    show ∀ (c : ℂ) (f : N → ℂ), c * ∑ᶠ y, f y = ∑ᶠ y, c * f y from
      fun c f => smul_finsum c f,
    show ∀ (c : ℂ) (f : N → ℂ), c * ∑ᶠ y, f y = ∑ᶠ y, c * f y from
      fun c f => smul_finsum c f]
  refine finsum_congr fun z => ?_
  simp only [Nat.mul_zero, pow_zero, Complex.ofReal_one, one_mul]
  rw [mul_left_comm, ← configurationIntegral_mul_left]
  congr 1
  refine congrArg (configurationIntegral oM oN)
    (funext fun x => funext fun ys => funext fun v => ?_)
  rw [graphIntegrand_eq_graphSign _ ((isOuterGraph_empty_iff w P).1 hP), wedgeForm_apply]
  split_ifs <;> simp [signValue]

end BVBFV
