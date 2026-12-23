/-
The values of the forms of collapsing subgraphs.
-/
import Canon.Lemmas.Manifold.LocalCohomology.Duality
import Canon.Lemmas.FieldTheoryResults.BVBFV.CollapseStar
import Canon.FieldTheoryResults.BVBFV.SideForm

/-!
# Values of the forms of collapsing subgraphs

## Main results

* `ResidualSpace.collapseForm_apply`: the value of the form as an integral.
* `ResidualSpace.collapseForm_star`: the form of a vertex whose joined fields go to one boundary
  field each.
-/

open scoped Manifold ContDiff
open MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

section SideForm

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {s : Set N}

/-- Forms on a part of the boundary are equal if their degrees and values are. -/
theorem SideForm.ext_of_apply {σ τ : SideForm n N s} (h : σ.1 = τ.1)
    (hv : ∀ y (w : Fin τ.1 → EuclideanSpace ℝ (Fin n)), σ.2.1 y (w ∘ Fin.cast h) = τ.2.1 y w) :
    σ = τ := by
  obtain ⟨p, α⟩ := σ
  obtain ⟨q, β⟩ := τ
  obtain rfl : p = q := h
  exact congrArg _ (Subtype.ext (funext fun y => ContinuousAlternatingMap.ext (hv y)))

/-- **The product with a locally constant function** on the part. -/
theorem SideForm.wedge_const {σ : SideForm n N s} (h : σ.1 = 0) {a : ℝ}
    (hσ : ∀ y ∈ s, ∀ w, σ.2.1 y w = a) {q : ℕ} (β : sideForms n N s q) :
    (⟨σ.1 + q, _, wedgeForms_mem_sideForms σ.2 β.2.1⟩ : SideForm n N s) = ⟨q, a • β⟩ := by
  obtain ⟨d, α⟩ := σ
  obtain rfl : d = 0 := h
  refine SideForm.ext_of_apply (Nat.zero_add q) fun y w => ?_
  refine (Manifold.LocalCohomology.wedgeAt_degree_zero (E := EuclideanSpace ℝ (Fin n)) (α.1 y)
    (β.1 y) _).trans ?_
  by_cases hy : y ∈ s
  · exact congrArg (· * β.1 y w) (hσ y hy _)
  · rw [show β.1 y = 0 from β.2.2 y hy, show (a • β).1 y = 0 from (a • β).2.2 y hy]
    exact mul_zero _

/-- **A locally constant function in front of a composite field** multiplies its form. -/
theorem timesField_of_const {R : Type} [Ring R] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}
    {inA : Bool} {σ : SideForm n N (bif inA then aPart else aPartᶜ)} (h : σ.1 = 0) {a : ℝ}
    (hσ : ∀ y ∈ (bif inA then aPart else aPartᶜ), ∀ w, σ.2.1 y w = a) (r : R)
    (I : {I : List ι // I ≠ []}) {q : ℕ} (β : sideForms n N (bif inA then aPart else aPartᶜ) q) :
    timesField (r, σ) (⟨Sum.inr (inA, I, q), β⟩ : (compositeSpace n N ι ρ aPart deg).Point) =
      (r, ⟨q, a • β⟩) :=
  Prod.ext ((congrArg (r * koszulSign R · _) (congrArg Nat.cast h)).trans (by simp [koszulSign]))
    (SideForm.wedge_const h hσ β)

end SideForm

variable {n : ℕ} {ι : Type} {P : PolarisedManifold n} {V : BFLikeTheory n P.M (1 : ι → ℤ)}
  {inA : Bool} {k m : ℕ} {I : Fin m → List ι}

/-- **The value of the form of a collapsing subgraph** on `w` is the integral of that of the product
on `w` and the frame of the fibre. -/
theorem ResidualSpace.collapseForm_apply (W : ResidualSpace P) (Γ : CollapsingGraph V inA k I)
    {y : P.N} (hy : y ∈ (bif inA then P.aPart else P.aPartᶜ))
    (w : Fin Γ.formDegree → EuclideanSpace ℝ (Fin n)) :
    W.collapseForm Γ y w = ((Γ.sign : ℤ) : ℝ) * relativeSign P.boundaryOrientation y (k + m) *
      ∫ u in relativeDomain m, wedgeValue (W.collapseFactors Γ y u)
        (Fin.append (fun i => (w i, (0 : ConfigurationVector n k m)))
          fun i => ((0 : EuclideanSpace ℝ (Fin n)), relativeFrame i)) := by
  obtain ⟨U, -, hU, J, -, h⟩ := exists_collapseIntegral (W := W) Γ y Γ.formDegree
  have hint := (h y (mem_extChartAt_source _) hU).1
  have h1 : W.collapseForm Γ y =
      (((Γ.sign : ℤ) : ℝ) * relativeSign P.boundaryOrientation y (k + m)) •
        show EuclideanSpace ℝ (Fin n) [⋀^Fin Γ.formDegree]→L[ℝ] ℝ from
          ∫ u in relativeDomain m, fibreContraction Γ.formDegree relativeFrame
            (W.collapseFactors Γ y u) := if_pos hy
  rw [h1]
  refine congrArg (_ * ·) (((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ℝ
    w).integral_comp_comm hint).symm.trans ?_)
  exact integral_congr_ae (ae_of_all _ fun u => fibreContraction_apply _ _ w)

/-- The coefficients of the bulk vertices at the point `y` of the boundary. -/
def CollapsingGraph.boundaryCoefficients (Γ : CollapsingGraph V inA k I) (y : P.N) :
    List (HomForm (EuclideanSpace ℝ (Fin n))) :=
  (List.finRange (k + 1)).map fun v => ⟨V.coeffDegree (Γ.monomial v),
    Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (V.coeff (Γ.monomial v)) y⟩

theorem CollapsingGraph.degreeSum_boundaryCoefficients (Γ : CollapsingGraph V inA k I) (y : P.N) :
    degreeSum (Γ.boundaryCoefficients y) = ∑ v, V.coeffDegree (Γ.monomial v) :=
  (degreeSum_map_mk (V := EuclideanSpace ℝ (Fin n)) _ _ _).trans (Fin.sum_univ_def _).symm

/-- The factors of the form are the coefficients on the boundary and the limiting propagators. -/
theorem ResidualSpace.collapseFactors_eq (W : ResidualSpace P) (Γ : CollapsingGraph V inA k I)
    (y : P.N) (u : ConfigurationVector n k m) :
    W.collapseFactors Γ y u = (Γ.boundaryCoefficients y).map
      (·.comp (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n k m))) ++
        Γ.edges.map fun e => ⟨n, W.limitingPropagator y e.1.vertex e.2.vertex u⟩ := by
  rw [CollapsingGraph.boundaryCoefficients, List.map_map]
  rfl

/-- The product with a form of degree zero on the right. -/
theorem wedgeAt_degree_zero_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}
    (a : E [⋀^Fin q]→L[ℝ] ℝ) (b : E [⋀^Fin 0]→L[ℝ] ℝ) (v : Fin (q + 0) → E) :
    Manifold.wedgeAt a b v = a v * b ![] := by
  rw [Manifold.WedgeAlgebra.wedgeAt_comm, Manifold.LocalCohomology.wedgeAt_degree_zero, mul_zero,
    pow_zero, one_smul, mul_comm]
  rfl

/-- **The form of a vertex with as many edges as boundary fields** is that of its coefficient times
the integral of the propagators. -/
theorem _root_.Supplements.BVBFV.collapseForm_of_length (W : ResidualSpace P)
    (Γ : CollapsingGraph V inA 0 I) (hlen : Γ.edges.length = m) {y : P.N}
    (hy : y ∈ (bif inA then P.aPart else P.aPartᶜ))
    (w : Fin Γ.formDegree → EuclideanSpace ℝ (Fin n)) :
    W.collapseForm Γ y w = ((Γ.sign : ℤ) : ℝ) *
      (relativeSign P.boundaryOrientation y m * ∫ u in relativeDomain m,
        wedgeValue (Γ.edges.map fun e => (⟨n, W.limitingPropagator y e.1.vertex e.2.vertex u⟩ :
          HomForm (CollapseSpace n 0 m))) fun i => (0, relativeFrame i)) *
      wedgeValue (Γ.boundaryCoefficients y) w := by
  set A : ConfigurationVector n 0 m → List (HomForm (CollapseSpace n 0 m)) := fun u =>
    Γ.edges.map fun e => ⟨n, W.limitingPropagator y e.1.vertex e.2.vertex u⟩
  have hq : degreeSum (Γ.boundaryCoefficients y) + 0 = Γ.formDegree := by
    rw [Γ.degreeSum_boundaryCoefficients, CollapsingGraph.formDegree, hlen,
      CollapsingGraph.fibreDim]
    omega
  have h1 : ∀ u, wedgeValue (W.collapseFactors Γ y u)
      (Fin.append (fun i => (w i, (0 : ConfigurationVector n 0 m)))
        fun i => ((0 : EuclideanSpace ℝ (Fin n)), relativeFrame i)) =
      wedgeValue (Γ.boundaryCoefficients y) w *
        wedgeValue (A u) (fun i => ((0 : EuclideanSpace ℝ (Fin n)), relativeFrame i)) := fun u => by
    have h := wedgeValue_append_frame (Γ.boundaryCoefficients y) (A u)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) hq w
      (relativeFrame (n := n) (k' := 0) (m := m))
    have hA : (A u).map (·.comp (((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).comp
        (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _))) = A u :=
      (List.map_congr_left fun a _ => rfl).trans (List.map_id _)
    rw [hA] at h
    rw [W.collapseFactors_eq, h, wedgeAt_degree_zero_right, wedgeForm_apply,
      ← wedgeValue_congr_cast (Γ.boundaryCoefficients y) (by omega) w]
    refine congrArg (_ * ·) ((fibreContraction_apply _ _ _).trans ?_)
    rw [wedgeValue_congr_cast _ (Nat.zero_add _).symm]
    refine congrArg _ (funext fun i => ?_)
    rw [Function.comp_apply, show Fin.cast (Nat.zero_add _).symm i = Fin.natAdd 0 i from
      Fin.ext (Nat.zero_add _).symm, Fin.append_right]
  rw [W.collapseForm_apply Γ hy]
  simp only [h1]
  rw [integral_const_mul, Nat.zero_add]
  ring

/-- **A vertex whose joined fields go to one boundary field each has the form of its coefficient**,
up to sign: the propagators integrate to one. -/
theorem ResidualSpace.collapseForm_star (W : ResidualSpace P) (Γ : CollapsingGraph V inA 0 I)
    (hn : n ≠ 0 ∨ m ≤ 1)
    (hΓ : Γ.edges.map (fun e =>
        bif inA then (e.1.vertex, e.2.vertex) else (e.2.vertex, e.1.vertex)) =
      (List.finRange m).map fun b => (Sum.inl 0, Sum.inr b))
    {y : P.N} (hy : y ∈ (bif inA then P.aPart else P.aPartᶜ))
    (w : Fin Γ.formDegree → EuclideanSpace ℝ (Fin n)) :
    W.collapseForm Γ y w = ((Γ.sign : ℤ) : ℝ) * (bif inA then (-1) ^ ((n + 1) * m) else 1) *
      wedgeValue (Γ.boundaryCoefficients y) w := by
  rw [Supplements.BVBFV.collapseForm_of_length W Γ (by simpa using congrArg List.length hΓ) hy]
  refine congrArg (· * _) (congrArg (_ * ·) ?_)
  have h := fun f : (Fin (0 + 1) ⊕ Fin m) × (Fin (0 + 1) ⊕ Fin m) → HomForm (CollapseSpace n 0 m) =>
    List.map_map.symm.trans ((congrArg (List.map f) hΓ).trans List.map_map)
  cases inA
  · simp_rw [show ∀ u, (Γ.edges.map fun e => (⟨n, W.limitingPropagator y e.1.vertex e.2.vertex u⟩ :
        HomForm (CollapseSpace n 0 m))) = (List.finRange m).map fun b =>
          ⟨n, W.limitingPropagator y (Sum.inr b) (Sum.inl 0) u⟩ from
      fun u => h fun p => ⟨n, W.limitingPropagator y p.2 p.1 u⟩]
    exact W.integral_star_of_mem_bPart hn hy
  · simp_rw [show ∀ u, (Γ.edges.map fun e => (⟨n, W.limitingPropagator y e.1.vertex e.2.vertex u⟩ :
        HomForm (CollapseSpace n 0 m))) = (List.finRange m).map fun b =>
          ⟨n, W.limitingPropagator y (Sum.inl 0) (Sum.inr b) u⟩ from
      fun u => h fun p => ⟨n, W.limitingPropagator y p.1 p.2 u⟩]
    exact W.integral_star_of_mem_aPart hn hy

end FieldTheoryResults.BVBFV
