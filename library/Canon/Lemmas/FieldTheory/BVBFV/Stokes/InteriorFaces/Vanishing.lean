/-
The faces of all graphs at one collapse in the interior.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.OuterGraphs
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.ClusterTotal
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.HiddenIntegrable
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FaceInduction

/-!
# The interior faces of all graphs, pointwise

At a configuration with the cluster collapsed at an interior point, the signed face of a glued
graph is a combination, with coefficients of the outer graph alone, of the fibre integrals of the
cluster.  So the faces of all graphs add up to zero, as those of all clusters with given external
fields do.

## Main results

* `BVBFV.edgeCount_glueGraph`: the edges of a glued graph.
* `BVBFV.graphSign_mul_interiorClusterFace_glue`: the signed face.
* `BVBFV.sum_interiorClusterFace_eq_zero`: **the faces of all graphs vanish in total.**

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

section Edges

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {K j o r : ℕ} {l : List (G.variables ι).Point}
  (e : Fin (j + 2) ⊕ Fin o ≃ Fin K) {τ : Fin K → V.Monomial}
  {Q : HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point) →
    Option (HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point))}

/-- **The edges of a glued graph** are the internal and the outer ones. -/
theorem edgeCount_glueGraph [IsManifold (𝓡∂ (n + 1)) ∞ M] (s : {g // Q g = none} ≃ Fin r)
    (P' : Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l →
      (Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l) ⊕ Fin l.length)
    (hQ : IsJoining V G _ ([] : List (G.variables ι).Point) Q) :
    edgeCount V G τ l (glueGraph e s P') =
      internalEdgeCount V G (fun i => τ (e (Sum.inl i))) [] Q + outerEdgeCount P' := by
  classical
  have heven : 2 ∣ (Finset.univ.filter fun g => (Q g).isSome).card := by
    rw [← ZMod.natCast_eq_zero_iff, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_involution (fun g _ => (Q g).getD g) (fun g _ => by decide)
      (fun g hg _ he => ?_) (fun g hg => ?_) fun g hg => ?_
    all_goals obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.1 (Finset.mem_filter.1 hg).2
    · rw [hg', Option.getD_some] at he
      subst he
      rcases (hQ _ _ hg').2.1 with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩ <;> rw [h1] at h2 <;> simp at h2
    · simpa [hg'] using congrArg Option.isSome (hQ g g' hg').1
    · simp [hg', (hQ g g' hg').1]
  rw [edgeCount, internalEdgeCount, outerEdgeCount, ← Nat.add_div_of_dvd_right heven]
  congr 1
  have hset : (Finset.univ.filter fun h => (glueGraph e s P' h).isLeft) =
      (Finset.univ.filter fun g => (Q g).isSome).image (clusterInsertion e (l := l)) ∪
        (Finset.univ.filter fun c => (P' c).isLeft).image (slotInsertion e s) := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    rcases slot_or_internal e s h with ⟨c, rfl⟩ | ⟨g, g', rfl, hg⟩
    · rw [glueGraph_slotInsertion]
      refine ⟨fun hc => Or.inr ⟨c, by simpa using hc, rfl⟩, ?_⟩
      rintro (⟨g, hg, hgc⟩ | ⟨c', hc', hcc⟩)
      · obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.1 hg
        exact absurd hgc.symm (slotInsertion_ne_internal e s hg')
      · obtain rfl := injective_slotInsertion e s hcc
        simpa using hc'
    · exact ⟨fun _ => Or.inl ⟨g, by simp [hg], rfl⟩, fun _ => by simp [glueGraph_internal e s hg]⟩
  rw [hset, Finset.card_union_of_disjoint, Finset.card_image_of_injective,
    Finset.card_image_of_injective]
  · exact injective_slotInsertion e s
  · exact (insertionSplit e).injective.comp Sum.inl_injective
  · rw [Finset.disjoint_left]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro _ ⟨g, hg, rfl⟩ ⟨c, -, hc⟩
    obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.1 hg
    exact slotInsertion_ne_internal e s hg' hc

end Edges

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N} {K j o : ℕ} {l : List (G.variables ι).Point}

/-- The product at the slots with the sign of the graph is the signed product of the factors. -/
theorem graphSign_mul_wedgeValue_slots {k : ℕ} {τ : Fin k → V.Monomial}
    {Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hΓ : IsGraph V G τ l Γ)
    (x : Fin k → P.M) (y : Fin (boundaryCount G l) → P.N) {D : ℕ}
    (v : Fin D → ConfigurationVector n k (boundaryCount G l)) :
    signValue (graphSign Γ) * wedgeValue ((graphSlots V G τ l Γ).map (slotHom Γ x y)) v =
      signValue (sortingSign (actionOrder V G τ l (HalfEdge.rank Γ))) *
        signedProduct (graphFactors V G τ l Γ x y)
          (configurationDimension n k (boundaryCount G l)) v := by
  rw [signedProduct, parameterSign_eq_dataSign, graphSign, signValue_mul,
    graphFactors_eq_map_slots Γ (block_eq_none_of_isGraph hΓ) x y, List.map_map, List.map_map,
    mul_assoc]
  rfl

variable (e : Fin (j + 2) ⊕ Fin o ≃ Fin K)

/-- **The signed face of a glued graph**: the sign of the outer graph times that of the cluster
times a combination of the fibre integrals of the cluster. -/
theorem graphSign_mul_interiorClusterFace_glue (hG : IsStokesGaugeData P G)
    {τ : Fin K → V.Monomial} {r : ℕ}
    {Q : HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point) →
      Option (HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point))}
    (s : {g // Q g = none} ≃ Fin r) {w : Fin r → ι ⊕ ι}
    {P' : Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l →
      (Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l) ⊕ Fin l.length}
    (hQ : IsJoining V G _ ([] : List (G.variables ι).Point) Q)
    (hw : ∀ g, w (s g) = g.1.field) (hP' : IsOuterGraph w P')
    {x' : Fin (o + 1) → P.M} {y : Fin (boundaryCount G l) → P.N}
    (hx : Function.Injective x') (hy : Function.Injective y)
    (hint : ∀ i, (𝓡∂ (n + 1)).IsInteriorPoint (x' i))
    (v : Fin ((o + 1) * (n + 1) + boundaryCount G l * n) →
      ConfigurationVector n (o + 1) (boundaryCount G l)) {C : ℝ}
    (hC : ∀ L, interiorClusterFace e P.orientation L x' y v = C *
      ((∫ u in interiorDomain (n := n) (j := j) 1, limUnder (𝓝[>] 0) fun t =>
          wedgeValue (L (interiorClusterPoints e x' 1 t u) y)
            (interiorClusterDeriv e (x' 0) 1 t u ∘
              Fin.append (fun i => (v i, 0)) fun i => (0, interiorFrame n j i))) -
        ∫ u in interiorDomain (n := n) (j := j) (-1), limUnder (𝓝[>] 0) fun t =>
          wedgeValue (L (interiorClusterPoints e x' (-1) t u) y)
            (interiorClusterDeriv e (x' 0) (-1) t u ∘
              Fin.append (fun i => (v i, 0)) fun i => (0, interiorFrame n j i))))
    {q : ℕ} {coef : (Fin q → Fin (n + 1)) → ℝ}
    (hc : IsFaceCoefficient j (outerForms w P' x' y) v q coef) :
    signValue (graphSign (glueGraph e s P')) *
        interiorClusterFace e P.orientation (valueList G (graphPointFactors (glueGraph e s P')))
          x' y v =
      ∑ i, C * signValue (outerSign e w P' (configurationDimension n K (boundaryCount G l))) *
        coef i * (signValue (clusterSign e s) *
          hiddenFaceIntegral V G (fun i => τ (e (Sum.inl i))) Q (x' 0)
            (fun a => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i a))) := by
  have hΓ := isGraph_glueGraph e s hQ hw hP'
  set σg := signValue (graphSign (glueGraph e s P'))
  set σo := signValue (outerSign e w P' (configurationDimension n K (boundaryCount G l)))
  set σc := signValue (clusterSign e s)
  let H : ℝ → (Fin q → Fin (n + 1)) → ConfigurationVector n j 1 → ℝ := fun ε i u =>
    limUnder (𝓝[>] 0) fun t => hiddenFaceIntegrand V G (fun i => τ (e (Sum.inl i))) Q (x' 0) ε
      (fun a => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i a)) t u
  have hpart : ∀ ε : ℝ, σg * (∫ u in interiorDomain (n := n) (j := j) ε, limUnder (𝓝[>] 0) fun t =>
      wedgeValue (valueList G (graphPointFactors (glueGraph e s P'))
          (interiorClusterPoints e x' ε t u) y)
        (interiorClusterDeriv e (x' 0) ε t u ∘
          Fin.append (fun i => (v i, 0)) fun i => (0, interiorFrame n j i))) =
      σo * σc * ∑ i, coef i * ∫ u in interiorDomain ε, H ε i u := by
    intro ε
    simp only [Finset.mul_sum, ← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ =>
      ((integrableOn_hiddenFace hG.incl_eq hG.smooth_eta hQ (hint 0) ε i).const_mul
        (coef i)).const_mul (σo * σc)]
    refine setIntegral_congr_fun (isOpen_interiorSliceDomain ε).measurableSet fun u hu => ?_
    have h := (tendsto_signedProduct_cluster e s hG.incl_eq hG.smooth_eta
      (fun a => hG.isSmoothForm_residualFieldForm a) hQ hw hP' hG.deg_le hx hy hint hu v
      (configurationDimension n K (boundaryCount G l)) hc).const_mul σg
    have hg : ∀ t : ℝ, σg * (signValue (sortingSign (actionOrder V G τ l
        (HalfEdge.rank (glueGraph e s P')))) *
          signedProduct (graphFactors V G τ l (glueGraph e s P')
            (interiorClusterPoints e x' ε t u) y) (configurationDimension n K (boundaryCount G l))
            (interiorClusterDeriv e (x' 0) ε t u ∘
              Fin.append (fun i => (v i, 0)) fun i => (0, interiorFrame n j i))) =
        wedgeValue (valueList G (graphPointFactors (glueGraph e s P'))
            (interiorClusterPoints e x' ε t u) y)
          (interiorClusterDeriv e (x' 0) ε t u ∘
            Fin.append (fun i => (v i, 0)) fun i => (0, interiorFrame n j i)) := fun t => by
      rw [← graphSign_mul_wedgeValue_slots hΓ, ← mul_assoc, signValue_mul_self, one_mul,
        valueList, map_value_graphPointFactors]
    rw [(h.congr hg).limUnder_eq, ← mul_assoc, signValue_mul_self, one_mul, signValue_mul,
      Finset.mul_sum]
  rw [hC, mul_left_comm, mul_sub, hpart, hpart, ← mul_sub, ← Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hiddenFaceIntegral, H]
  ring

variable [Fintype ι] [DecidableEq ι]

open Classical in
/-- **The interior faces of all graphs at one configuration add up to zero**, if the hidden faces of
this number of vertices do. -/
theorem sum_interiorClusterFace_eq_zero (hG : IsStokesGaugeData P G)
    (hhidden : ∀ (w : List (ι ⊕ ι)) (x : P.M), (𝓡∂ (n + 1)).IsInteriorPoint x →
      ∀ (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))), hiddenFaceTotal V G j w x v = 0)
    {x' : Fin (o + 1) → P.M}
    (hsingle : ∀ (q : ℕ) (i : Fin q → Fin (n + 1)) (w : List (ι ⊕ ι)),
      (∑ τ'' : Fin (0 + 2) → V.Monomial,
        ∑ Q ∈ Finset.univ.filter (fun Q => IsJoining V G τ'' ([] : List (G.variables ι).Point) Q ∧
            internalEdgeCount V G τ'' [] Q < 2),
          ∑ σ : {h // Q h = none} → Fin w.length,
            if Function.Bijective σ ∧ ∀ h, w.get (σ h) = h.1.field then
              clusterTerm V G τ'' Q σ (x' 0) i
            else 0) = 0)
    {y : Fin (boundaryCount G l) → P.N} (hx : Function.Injective x') (hy : Function.Injective y)
    (hint : ∀ i, (𝓡∂ (n + 1)).IsInteriorPoint (x' i))
    (v : Fin ((o + 1) * (n + 1) + boundaryCount G l * n) →
      ConfigurationVector n (o + 1) (boundaryCount G l)) :
    ∑ τ : Fin K → V.Monomial, ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
      hbarMonomial (((-1) ^ (n + 1) * Complex.I) ^ edgeCount V G τ l Γ *
        ((signValue (graphSign Γ) * interiorClusterFace e P.orientation
          (valueList G (graphPointFactors Γ)) x' y v : ℝ) : ℂ)) (edgeCount V G τ l Γ) = 0 := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ L, interiorClusterFace e P.orientation L x' y v = C *
      ((∫ u in interiorDomain (n := n) (j := j) 1, limUnder (𝓝[>] 0) fun t =>
          wedgeValue (L (interiorClusterPoints e x' 1 t u) y)
            (interiorClusterDeriv e (x' 0) 1 t u ∘
              Fin.append (fun i => (v i, 0)) fun i => (0, interiorFrame n j i))) -
        ∫ u in interiorDomain (n := n) (j := j) (-1), limUnder (𝓝[>] 0) fun t =>
          wedgeValue (L (interiorClusterPoints e x' (-1) t u) y)
            (interiorClusterDeriv e (x' 0) (-1) t u ∘
              Fin.append (fun i => (v i, 0)) fun i => (0, interiorFrame n j i))) :=
    ⟨_, fun L => rfl⟩
  have hcoef : ∀ (τ' : Fin o → V.Monomial) (r : ℕ) (w : Fin r → ι ⊕ ι)
      (P' : Fin r ⊕ HalfEdge V G τ' l → (Fin r ⊕ HalfEdge V G τ' l) ⊕ Fin l.length),
      ∃ q coef, IsFaceCoefficient j (outerForms w P' x' y) v q coef :=
    fun τ' r w P' => exists_isFaceCoefficient _ _ _
  choose q coef hc using hcoef
  -- the factor of an outer graph and that of the clusters
  let mono : ∀ (τ' : Fin o → V.Monomial) (r : ℕ) (w : Fin r → ι ⊕ ι)
      (P' : Fin r ⊕ HalfEdge V G τ' l → (Fin r ⊕ HalfEdge V G τ' l) ⊕ Fin l.length),
      (Fin (q τ' r w P') → Fin (n + 1)) → LaurentPolynomial ℂ := fun τ' r w P' i =>
    hbarMonomial (((-1) ^ (n + 1) * Complex.I) ^ outerEdgeCount P' *
      ((C * signValue (outerSign e w P' (configurationDimension n K (boundaryCount G l))) *
        coef τ' r w P' i : ℝ) : ℂ)) (outerEdgeCount P')
  let total : (Fin (j + 2) → V.Monomial) → ∀ (r : ℕ), (Fin r → ι ⊕ ι) → ∀ {q : ℕ},
      (Fin q → Fin (n + 1)) → LaurentPolynomial ℂ := fun τ'' r w {_} i =>
    ∑ Q ∈ Finset.univ.filter (IsJoining V G τ'' ([] : List (G.variables ι).Point)),
      ∑ s : {h // Q h = none} ≃ Fin r,
        if ∀ g, w (s g) = g.1.field then clusterTerm V G τ'' Q s (x' 0) i else 0
  let size : (Fin (j + 2) → V.Monomial) → ℕ := fun τ'' =>
    Fintype.card (HalfEdge V G τ'' ([] : List (G.variables ι).Point)) + 1
  let parts : (Fin (j + 2) → V.Monomial) → (Fin o → V.Monomial) → LaurentPolynomial ℂ :=
    fun τ'' τ' => ∑ r ∈ Finset.range (Finset.univ.sup size), (r.factorial : ℂ)⁻¹ •
      ∑ w : Fin r → ι ⊕ ι, ∑ P' ∈ Finset.univ.filter (IsOuterGraph (τ' := τ') (l := l) w),
        ∑ i, mono τ' r w P' i * total τ'' r w i
  have hsplit : ∀ τ : Fin K → V.Monomial, ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
      hbarMonomial (((-1) ^ (n + 1) * Complex.I) ^ edgeCount V G τ l Γ *
        ((signValue (graphSign Γ) * interiorClusterFace e P.orientation
          (valueList G (graphPointFactors Γ)) x' y v : ℝ) : ℂ)) (edgeCount V G τ l Γ) =
      parts (fun i => τ (e (Sum.inl i))) (fun i => τ (e (Sum.inr i))) := by
    intro τ
    rw [sum_graphs_eq_sum_parts e]
    have hsub : Finset.range (size fun i => τ (e (Sum.inl i))) ⊆
        Finset.range (Finset.univ.sup size) :=
      Finset.range_subset_range.2 (Finset.le_sup (Finset.mem_univ _))
    refine Eq.trans ?_ (Finset.sum_subset hsub fun r _ hr => ?_)
    · refine Finset.sum_congr rfl fun r _ => congrArg ((r.factorial : ℂ)⁻¹ • ·) ?_
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun P' hP' => ?_
      simp only [total, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ (α := Fin (q _ r w P') → Fin (n + 1)))]
      refine Finset.sum_congr rfl fun Q hQ => ?_
      rw [Finset.sum_comm (s := Finset.univ (α := Fin (q _ r w P') → Fin (n + 1)))]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hw : ∀ g, w (s g) = g.1.field
      · simp only [if_pos hw]
        rw [edgeCount_glueGraph e s P' (Finset.mem_filter.1 hQ).2,
          graphSign_mul_interiorClusterFace_glue e hG s (Finset.mem_filter.1 hQ).2 hw
            (Finset.mem_filter.1 hP').2 hx hy hint v hC (hc _ r w P'),
          Complex.ofReal_sum, Finset.mul_sum, hbarMonomial_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [mono, clusterTerm, hbarMonomial_mul]
        rw [pow_add, Nat.cast_add, add_comm ((internalEdgeCount _ _ _ _ _ : ℕ) : ℤ)]
        simp only [clusterSign, signValue, Complex.ofReal_mul, Complex.ofReal_intCast]
        refine congrArg₂ hbarMonomial ?_ rfl
        ring
      · simp only [if_neg hw, mul_zero, Finset.sum_const_zero]
    · have hempty : ∀ Q : HalfEdge V G (fun i => τ (e (Sum.inl i)))
          ([] : List (G.variables ι).Point) → Option (HalfEdge V G (fun i => τ (e (Sum.inl i)))
            ([] : List (G.variables ι).Point)), IsEmpty ({h // Q h = none} ≃ Fin r) := fun Q =>
        ⟨fun s => hr (Finset.mem_range.2 (Nat.lt_succ_of_le (by
          simpa using (Fintype.card_congr s).symm.le.trans (Fintype.card_subtype_le _))))⟩
      simp [total]
  rw [Finset.sum_congr rfl fun τ _ => hsplit τ,
    Fintype.sum_equiv ((Equiv.arrowCongr e.symm (Equiv.refl V.Monomial)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _))
      (fun τ => parts (fun i => τ (e (Sum.inl i))) (fun i => τ (e (Sum.inr i))))
      (fun z => parts z.1 z.2) fun τ => rfl,
    Fintype.sum_prod_type_right]
  refine Finset.sum_eq_zero fun τ' _ => ?_
  simp only [parts]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [← Finset.smul_sum, Finset.sum_comm, Finset.sum_eq_zero fun w _ => ?_, smul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun P' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.mul_sum, sum_clusterTerm_eq_zero hhidden (hint 0) i (hsingle _ i) w, mul_zero]

end BVBFV
