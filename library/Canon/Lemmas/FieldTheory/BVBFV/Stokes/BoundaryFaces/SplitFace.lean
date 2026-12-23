/-
The boundary faces of the graphs on a split list.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.CollapsedValue
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.MasterFaces
import Canon.Lemmas.FieldTheory.BVBFV.Faces.Smooth

/-!
# The faces of the graphs for one splitting of the vertices

For a splitting of the bulk vertices and of the variables the faces of all graphs, with the
constants of the de Rham operator, add up to minus the constants of the boundary operator at the
collapsing subgraphs times the outer graphs.

## Main definitions

* `BVBFV.clusterFaceValue`: the face of a graph at a cluster with the sign of the differential.
* `BVBFV.ListSplit.collapseFactor`: the constant of a term of the boundary operator.

## Main results

* `BVBFV.ListSplit.signedFace_glue`: the face with all signs.
* `BVBFV.ListSplit.sum_clusterFaceValue`: **the faces of one splitting.**

This file contains lemmas and auxiliary definitions only.
-/

open Function Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {G : GaugeData n P.M P.N} {ι : Type}
  {V : Interaction n P.M ι}

/-- The face of a graph at a cluster: the integral with the sign of the differential. -/
def clusterFaceValue {K : ℕ} {τ : Fin K → V.Monomial} {l : List (G.variables ι).Point}
    {k' o m' mOut : ℕ} (σ : Fin (k' + 1) ⊕ Fin o ≃ Fin K)
    (π : Fin m' ⊕ Fin mOut ≃ Fin (boundaryCount G l))
    (Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) : ℂ :=
  (((graphSign Γ * ((configurationDimension n K (boundaryCount G l) : ℤ) +
      (G.variables ι).listDegree l).negOnePow : ℤˣ) : ℤ) : ℂ) *
    configurationIntegral P.orientation P.boundaryOrientation fun x' y' w =>
      (boundaryClusterFace G σ π P.boundaryOrientation
        (fun x y => (graphFactors V G τ l Γ x y).map Prod.fst) x' y' w : ℂ)

/-- Distinct points with the bulk ones inside are distinct in the manifold. -/
theorem injective_configurationPoint_of_isInteriorPoint (hincl : G.incl = P.incl) {o m : ℕ}
    {x : Fin o → P.M} {y : Fin m → P.N} (hx : Injective x) (hy : Injective y)
    (hint : ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) :
    Injective (configurationPoint G.incl x y) := by
  rw [hincl]
  exact hx.sumElim ((injective_incl P).comp hy) fun v b e =>
    ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).mp (hint v)
      (e ▸ isBoundaryPoint_incl P (y b))

section Empty

variable {o r : ℕ} {τ : Fin o → V.Monomial} {R : List (G.variables ι).Point} {w : Fin r → ι ⊕ ι}
  (Po : Fin r ⊕ HalfEdge V G τ R → (Fin r ⊕ HalfEdge V G τ R) ⊕ Fin R.length) {q : ℕ}

/-- The signed product is additive in the form. -/
theorem outerFaceIntegrand_add (σ₁ σ₂ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ)
    (x : Fin o → P.M) (y : Fin (boundaryCount G R + 1) → P.N)
    (v : Fin (o * (n + 1) + (boundaryCount G R + 1) * n) →
      ConfigurationVector n o (boundaryCount G R + 1)) :
    outerFaceIntegrand w Po σ₁ x y v + outerFaceIntegrand w Po σ₂ x y v =
      outerFaceIntegrand w Po (fun z => σ₁ z + σ₂ z) x y v := by
  simp only [outerFaceIntegrand, ← mul_add]
  rw [← wedgeValue_add]
  rfl

/-- An integral of smooth forms is additive. -/
theorem integral_add_of_smooth {σ₁ σ₂ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ}
    (h₁ : Manifold.IsSmoothForm (𝓡 n) σ₁) (h₂ : Manifold.IsSmoothForm (𝓡 n) σ₂) :
    Manifold.integral (𝓡 n) P.boundaryOrientation (fun z => σ₁ z + σ₂ z) =
      Manifold.integral (𝓡 n) P.boundaryOrientation σ₁ +
        Manifold.integral (𝓡 n) P.boundaryOrientation σ₂ := by
  by_cases h : q = finrank ℝ (EuclideanSpace ℝ (Fin n))
  · exact Manifold.integral_add_of_continuousInCharts (𝓡 n) _ h₁.continuousInCharts
      h₂.continuousInCharts h
  · simp only [Manifold.integral, dif_neg h, add_zero]

/-- **Without external fields the integral is additive in the form.** -/
theorem configurationIntegral_outerFaceIntegrand_add (hdeg : ∀ t, G.deg t ≤ n + 1)
    (hconv : FeynmanStateConverges V G P.orientation P.boundaryOrientation) (hr : r = 0)
    (hP : IsOuterGraph w Po) {σ₁ σ₂ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ}
    (h₁ : Manifold.IsSmoothForm (𝓡 n) σ₁) (h₂ : Manifold.IsSmoothForm (𝓡 n) σ₂) :
    configurationIntegral P.orientation P.boundaryOrientation (fun x y v =>
        ((outerFaceIntegrand w Po σ₁ x y v + outerFaceIntegrand w Po σ₂ x y v : ℝ) : ℂ)) =
      configurationIntegral P.orientation P.boundaryOrientation
          (fun x y v => (outerFaceIntegrand w Po σ₁ x y v : ℂ)) +
        configurationIntegral P.orientation P.boundaryOrientation
          (fun x y v => (outerFaceIntegrand w Po σ₂ x y v : ℂ)) := by
  subst hr
  have hint := hconv o τ R _ ((isOuterGraph_empty_iff w Po).1 hP)
  have h : Manifold.ContinuousInCharts (𝓡 n) fun z => σ₁ z + σ₂ z :=
    (h₁.add h₂).continuousInCharts
  simp only [outerFaceIntegrand_add]
  by_cases hn : n = 0
  · have := finite_of_dim_zero (N := P.N) hn
    have := Fintype.ofFinite P.N
    rw [configurationIntegral_outerFaceIntegrand_empty_of_dim_zero Po P.orientation
        P.boundaryOrientation hdeg hn hP hint h,
      configurationIntegral_outerFaceIntegrand_empty_of_dim_zero Po P.orientation
        P.boundaryOrientation hdeg hn hP hint h₁.continuousInCharts,
      configurationIntegral_outerFaceIntegrand_empty_of_dim_zero Po P.orientation
        P.boundaryOrientation hdeg hn hP hint h₂.continuousInCharts]
    simp only [finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    classical
    rw [← add_mul, ← Complex.ofReal_add, ← integral_add_of_smooth (isSmoothForm_of_dim_zero hn _)
      (isSmoothForm_of_dim_zero hn _)]
    congr 4
    funext y
    split_ifs <;> simp
  · rw [configurationIntegral_outerFaceIntegrand_empty Po P.orientation P.boundaryOrientation hdeg
        hn hP hint h, configurationIntegral_outerFaceIntegrand_empty Po P.orientation
        P.boundaryOrientation hdeg hn hP hint h₁.continuousInCharts,
      configurationIntegral_outerFaceIntegrand_empty Po P.orientation P.boundaryOrientation hdeg hn
        hP hint h₂.continuousInCharts, integral_add_of_smooth h₁ h₂]
    push_cast
    ring

end Empty

namespace ListSplit

variable {S R l : List (G.variables ι).Point} (L : ListSplit S R l) {k' o K : ℕ}
  (e : Fin (k' + 1) ⊕ Fin o ≃ Fin K) {τ : Fin K → V.Monomial}

include L in
/-- The degree of a split list is that of its parts. -/
theorem listDegree_eq_parameterTotal :
    (G.variables ι).listDegree l = parameterTotal S + parameterTotal R := by
  have h : ∀ T : List (G.variables ι).Point, parameterTotal T =
      ∑ c : Fin T.length, (G.variables ι).degree (T.get c).1 := fun T => by
    simp only [parameterTotal, degreeTotal, List.map_map, Fin.sum_univ_def]
    rfl
  have hl : (G.variables ι).listDegree l = ∑ c : Fin l.length, (G.variables ι).degree (l.get c).1 := by
    rw [GradedSpace.listDegree, Fin.sum_univ_def]
    congr 1
    conv_lhs => rw [← List.map_get_finRange l, List.map_map]
    rfl
  rw [hl, h, h, ← (Equiv.ofBijective _ L.bijective).sum_comp fun c =>
    (G.variables ι).degree (l.get c).1, Fintype.sum_sum_type]
  congr 1 <;> refine Finset.sum_congr rfl fun c _ => ?_
  · exact congrArg (fun p : (G.variables ι).Point => (G.variables ι).degree p.1)
      (L.inner.get_position c)
  · exact congrArg (fun p : (G.variables ι).Point => (G.variables ι).degree p.1)
      (L.outer.get_position c)

variable {Q : L.InnerEdge e τ → Option (L.InnerEdge e τ)}
  (P' : Fin (externalCount Q) ⊕ L.OuterEdge e τ →
    (Fin (externalCount Q) ⊕ L.OuterEdge e τ) ⊕ Fin R.length)

open Classical in
/-- **The face of a glued graph with all signs.** -/
theorem signedFace_glue (hG : IsStokesGaugeData P G) (hB : IsBoundaryAdapted P G)
    (hS : ∀ c, (CompositeIndex.block? (S.get c).1).isSome) (hQ : IsJoining V G _ S Q)
    (hP' : IsOuterGraph (externalFields Q) P') (x' : Fin o → P.M)
    (y' : Fin (boundaryCount G R + 1) → P.N)
    (hinj : Injective (configurationPoint G.incl x' y'))
    (w : Fin (o * (n + 1) + (boundaryCount G R + 1) * n) →
      ConfigurationVector n o (boundaryCount G R + 1)) :
    signValue (graphSign (L.glue e Q P') * ((configurationDimension n K (boundaryCount G l) : ℤ) +
          (G.variables ι).listDegree l).negOnePow) *
        boundaryClusterFace G e L.vertexEquiv P.boundaryOrientation
          (fun x y => (graphFactors V G τ l (L.glue e Q P') x y).map Prod.fst) x' y' w =
      signValue ((n : ℤ).negOnePow * L.collapseSign Q) *
        ∑ inA : Bool,
          if (∀ x ∈ S, ∃ J, CompositeIndex.block? x.1 = some (inA, J)) ∧
              IsCollapsedGraph V G _ S inA Q then
            outerFaceIntegrand (externalFields Q) P'
              (boundaryFaceForm V G S (fun i => τ ((e ∘ Sum.inl) i)) Q P.boundaryOrientation inA)
              x' y' w
          else 0 := by
  set τi : Fin (k' + 1) → V.Monomial := fun i => τ ((e ∘ Sum.inl) i)
  set q := boundaryFaceDegree V G S τi Q with hq
  set f := k' * (n + 1) + boundaryCount G S * n
  set D := (configurationDimension n K (boundaryCount G l) : ℤ)
  rw [mul_comm (graphSign _), signValue_mul, mul_assoc,
    L.graphSign_mul_boundaryClusterFace_glue e P' hG hB P.boundaryOrientation hS hQ hP' x' y'
      hinj w, ← mul_assoc, ← signValue_mul, ← mul_assoc, ← Int.negOnePow_add]
  by_cases hdg : f ≤ internalDegree V G τi S Q ∧
      degreeSum (L.collapsedProduct e P' x' y') + q = o * (n + 1) + (boundaryCount G R + 1) * n
  · obtain ⟨hle, hd⟩ := hdg
    have hin : L.innerTotal e Q =
        q + ((k' : ℤ) * ((n : ℤ) + 1) + (boundaryCount G S : ℤ) * n) := by
      rw [← L.internalDegree_eq_innerTotal e Q hQ (G.incl (y' 0)) (y' 0)]
      have h : q + f = internalDegree V G τi S Q := by
        rw [hq, boundaryFaceDegree]; exact Nat.sub_add_cancel hle
      exact_mod_cast h.symm
    have hout : L.outerTotal e P' + q =
        (o : ℤ) * ((n : ℤ) + 1) + ((boundaryCount G R : ℤ) + 1) * n := by
      rw [← L.degreeSum_collapsedProduct e P' x' y']
      exact_mod_cast hd
    obtain ⟨⟨a, ha⟩, b, hb⟩ := L.even_balance e P' hS hQ hP' hG.deg_le (fun _ => G.incl (y' 0))
      fun _ => y' 0
    congr 3
    refine Int.negOnePow_eq_iff _ _ |>.2 ?_
    rw [L.listDegree_eq_parameterTotal]
    refine ⟨D + 1 - a - b, ?_⟩
    linarith
  · refine (mul_eq_zero_of_right _ ?_).trans (mul_eq_zero_of_right _ ?_).symm <;>
    · refine Finset.sum_eq_zero fun inA _ => ?_
      split_ifs
      swap
      · rfl
      refine mul_eq_zero_of_right _ ?_
      by_cases hle : f ≤ internalDegree V G τi S Q
      · refine wedgeValue_of_degreeSum_ne ?_ _
        rw [degreeSum_append]
        intro h'
        exact hdg ⟨hle, by simpa [degreeSum, collapsedProduct, q, τi] using h'⟩
      · refine wedgeValue_eq_zero_of_mem (q := q) ?_ _
        rw [show boundaryFaceForm V G S τi Q P.boundaryOrientation inA (y' 0) = 0 from
          if_neg fun h => hle h.2]
        exact List.mem_append_right _ (List.mem_singleton.2 (congrArg (Sigma.mk q)
          (ContinuousAlternatingMap.ext fun v => rfl)))

open Classical in
/-- The integral of the face of a glued graph. -/
theorem clusterFaceValue_glue (hG : IsStokesGaugeData P G) (hB : IsBoundaryAdapted P G)
    (hS : ∀ c, (CompositeIndex.block? (S.get c).1).isSome) (hQ : IsJoining V G _ S Q)
    (hP' : IsOuterGraph (externalFields Q) P') :
    clusterFaceValue e L.vertexEquiv (L.glue e Q P') =
      ((((n : ℤ).negOnePow * L.collapseSign Q : ℤˣ) : ℤ) : ℂ) *
        ∑ inA : Bool,
          if (∀ x ∈ S, ∃ J, CompositeIndex.block? x.1 = some (inA, J)) ∧
              IsCollapsedGraph V G _ S inA Q then
            configurationIntegral P.orientation P.boundaryOrientation fun x y v =>
              (outerFaceIntegrand (externalFields Q) P'
                (boundaryFaceForm V G S (fun i => τ ((e ∘ Sum.inl) i)) Q P.boundaryOrientation inA)
                x y v : ℂ)
          else 0 := by
  set τi : Fin (k' + 1) → V.Monomial := fun i => τ ((e ∘ Sum.inl) i)
  set σ := fun inA => boundaryFaceForm V G S τi Q P.boundaryOrientation inA with hσdef
  set c : Bool → Prop := fun inA => (∀ x ∈ S, ∃ J, CompositeIndex.block? x.1 = some (inA, J)) ∧
    IsCollapsedGraph V G τi S inA Q
  have hsum : configurationIntegral P.orientation P.boundaryOrientation (fun x y v =>
      ((∑ inA : Bool, if c inA then outerFaceIntegrand (externalFields Q) P' (σ inA) x y v else 0 :
        ℝ) : ℂ)) =
      ∑ inA : Bool, if c inA then configurationIntegral P.orientation P.boundaryOrientation
        (fun x y v => (outerFaceIntegrand (externalFields Q) P' (σ inA) x y v : ℂ)) else 0 := by
    simp only [Fintype.sum_bool]
    by_cases h1 : c true <;> by_cases h0 : c false <;>
      simp only [h1, h0, if_true, if_false, add_zero, zero_add]
    · have hr : externalCount Q = 0 := by
        by_contra hne
        obtain ⟨h, hh⟩ : ∃ h, Q h = none :=
          ⟨_, (externalEquiv Q ⟨0, Nat.pos_of_ne_zero hne⟩).2⟩
        obtain ⟨i, hi⟩ := h1.2.2 h hh
        obtain ⟨j, hj⟩ := h0.2.2 h hh
        simp [hi] at hj
      have hsm : ∀ inA, c inA → Manifold.IsSmoothForm (𝓡 n) (σ inA) := fun inA h =>
        (boundaryFacesAreSmooth_of_isSmoothOnTwoPoints V hG.incl_eq hG.smooth_eta
          hG.isClopen_aPart P.boundaryOrientation inA k' τi S Q h.1 h.2).2.1
      exact configurationIntegral_outerFaceIntegrand_add P' hG.deg_le
        (hG.feynmanStateConverges V) hr hP' (hsm _ h1) (hsm _ h0)
    · simp [Supplements.configurationIntegral_zero]
  rw [clusterFaceValue, ← configurationIntegral_mul_left, ← hsum, ← configurationIntegral_mul_left]
  refine (configurationIntegral_congr fun x y hx hy hi v => ?_).2
  have h := L.signedFace_glue e P' hG hB hS hQ hP' x y
    (injective_configurationPoint_of_isInteriorPoint hG.incl_eq hx hy hi) v
  have h' := congrArg (fun t : ℝ => (t : ℂ)) h
  simp only [Complex.ofReal_mul, signValue, Complex.ofReal_intCast] at h'
  exact h'

/-- The constant of the term of the boundary operator at a collapsing subgraph. -/
def collapseFactor {τi : Fin (k' + 1) → V.Monomial}
    (Q : HalfEdge V G τi S → Option (HalfEdge V G τi S)) (inA : Bool) : LaurentPolynomial ℂ :=
  hbarMonomial (((L.collapseSign Q : ℤ) : ℂ) * Complex.I * Complex.I ^ (k' + 1) *
      (∏ b, blockConstant n (blockAt G S b).1 (blockAt G S b).2.length) *
      ((-1) ^ (n + 1) * Complex.I) ^ internalEdgeCount V G τi S Q *
      (blockConstant n inA (externalCount Q))⁻¹)
    (1 + (internalEdgeCount V G τi S Q : ℤ) - ((k' : ℤ) + 1) -
      (∑ b, ((blockAt G S b).2.length : ℤ)) + externalCount Q)

open Classical in
/-- **The faces of one splitting.** -/
theorem sum_clusterFaceValue (hG : IsStokesGaugeData P G) (hB : IsBoundaryAdapted P G)
    (hS : ∀ c, (CompositeIndex.block? (S.get c).1).isSome) :
    ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
        hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant Γ *
          clusterFaceValue e L.vertexEquiv Γ) (graphExponent Γ + 1) =
      - ∑ inA : Bool,
        if (∀ x ∈ S, ∃ J, CompositeIndex.block? x.1 = some (inA, J)) then
          ∑ Q ∈ Finset.univ.filter (IsCollapsedGraph V G (fun i => τ ((e ∘ Sum.inl) i)) S inA),
            L.collapseFactor Q inA *
              outerGraphSum P.orientation P.boundaryOrientation
                (fun i => τ ((e ∘ Sum.inr) i)) (externalFields Q) inA
                (boundaryFaceForm V G S (fun i => τ ((e ∘ Sum.inl) i)) Q P.boundaryOrientation inA)
                R
        else 0 := by
  rw [L.sum_graphs e hS]
  have hrhs : ∀ (inA : Bool)
      (F : (L.InnerEdge e τ → Option (L.InnerEdge e τ)) → LaurentPolynomial ℂ),
      (if (∀ x ∈ S, ∃ J, CompositeIndex.block? x.1 = some (inA, J)) then
        ∑ Q ∈ Finset.univ.filter (IsCollapsedGraph V G (fun i => τ ((e ∘ Sum.inl) i)) S inA), F Q
      else 0) =
      ∑ Q ∈ Finset.univ.filter (IsJoining V G (fun i => τ ((e ∘ Sum.inl) i)) S),
        if (∀ x ∈ S, ∃ J, CompositeIndex.block? x.1 = some (inA, J)) ∧
          IsCollapsedGraph V G _ S inA Q then F Q else 0 := by
    intro inA F
    rw [← Finset.sum_filter, Finset.filter_filter]
    split_ifs with h
    · exact Finset.sum_congr (Finset.filter_congr fun Q _ => ⟨fun hc => ⟨hc.1, h, hc⟩, fun hc => hc.2.2⟩)
        fun _ _ => rfl
    · rw [Finset.filter_eq_empty_iff.2 fun Q _ hc => h hc.2.1, Finset.sum_empty]
  simp only [hrhs]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun Q hQ => ?_
  have hQ' : IsJoining V G (fun i => τ ((e ∘ Sum.inl) i)) S Q := (Finset.mem_filter.1 hQ).2
  simp only [outerGraphSum, Finset.mul_sum, Finset.ite_sum_zero]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun P' hP => ?_
  rw [L.clusterFaceValue_glue e P' hG hB hS hQ' (Finset.mem_filter.1 hP).2, Finset.mul_sum,
    Finset.mul_sum, hbarMonomial_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun inA _ => ?_
  split_ifs
  swap
  · simp [hbarMonomial_zero]
  rw [collapseFactor, hbarMonomial_mul, ← neg_one_smul ℂ (hbarMonomial _ _), smul_hbarMonomial]
  have hb : blockConstant n inA (externalCount Q) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ (by norm_num))
    split_ifs <;> simp [Complex.I_ne_zero]
  have hK := bulk_count e
  have hI : Complex.I ^ K = Complex.I ^ (k' + 1) * Complex.I ^ o := by
    rw [← pow_add]
    congr 1
    omega
  rw [graphConstant, graphExponent, L.edgeCount_glue e P' hQ',
    L.prod_blockAt fun z => blockConstant n z.1 z.2.length,
    L.sum_blockAt fun z => (z.2.length : ℤ), hI, hK]
  congr 1
  · simp only [Units.val_mul, Int.coe_negOnePow_natCast, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, pow_add, pow_one]
    field_simp
    ring_nf
    simp [mul_comm n 2, pow_mul]
  · push_cast
    ring

end ListSplit

end BVBFV
