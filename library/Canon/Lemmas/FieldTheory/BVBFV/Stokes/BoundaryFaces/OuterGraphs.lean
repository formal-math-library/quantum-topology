/-
Outer graphs as graphs with a composite field in front.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.FaceIntegrand
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Relabel

/-!
# Outer graphs and the new composite field

The integrals of the integrands of outer graphs with a form at the first boundary point, where the
numbered insertions are, are those of the graphs on the list with the composite field of that form
put in front.

## Main definitions

* `BVBFV.collapsedPoint`: the composite field of a collapse.
* `BVBFV.outerEdgeCount`: the edges of an outer graph.

## Main results

* `BVBFV.ListSplit.edgeCount_glue`: the edges of a glued graph.
* `BVBFV.sum_graphs_collapsedPoint`: **the graphs with the new field by outer graphs.**

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}

/-- The number of edges of an outer graph. -/
def outerEdgeCount {o r : ℕ} {τ : Fin o → V.Monomial} {R : List (G.variables ι).Point}
    (P : Fin r ⊕ HalfEdge V G τ R → (Fin r ⊕ HalfEdge V G τ R) ⊕ Fin R.length) : ℕ :=
  (Finset.univ.filter fun c => (P c).isLeft).card / 2

/-- The composite field of a collapse. -/
def collapsedPoint (inA : Bool) (J : List ι) (hJ : J ≠ []) {q : ℕ}
    (σ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ)
    (hσ : σ ∈ sideForms n N (bif inA then G.aPart else G.aPartᶜ) q) : (G.variables ι).Point :=
  ⟨Sum.inr (inA, ⟨J, hJ⟩, q),
    (⟨σ, hσ⟩ : sideForms n N (bif inA then G.aPart else G.aPartᶜ) q)⟩

namespace ListSplit

variable {S R l : List (G.variables ι).Point} (L : ListSplit S R l) {a o K : ℕ}
  (e : Fin a ⊕ Fin o ≃ Fin K) {τ : Fin K → V.Monomial}
  {Q : L.InnerEdge e τ → Option (L.InnerEdge e τ)}
  (P' : Fin (externalCount Q) ⊕ L.OuterEdge e τ →
    (Fin (externalCount Q) ⊕ L.OuterEdge e τ) ⊕ Fin R.length)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The edges of a glued graph** are the internal and the outer ones. -/
theorem edgeCount_glue (hQ : IsJoining V G _ S Q) :
    edgeCount V G τ l (L.glue e Q P') =
      internalEdgeCount V G (fun i => τ ((e ∘ Sum.inl) i)) S Q + outerEdgeCount P' := by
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
  have hset : (Finset.univ.filter fun h => (L.glue e Q P' h).isLeft) =
      (Finset.univ.filter fun g => (Q g).isSome).image (L.innerInsertion e) ∪
        (Finset.univ.filter fun c => (P' c).isLeft).image (L.slotInsertion e Q) := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hh
      rcases L.slot_or_internal e Q h with ⟨c, rfl⟩ | ⟨g, g', rfl, hg⟩
      · rw [glue_slotInsertion] at hh
        exact Or.inr ⟨c, by simpa using hh, rfl⟩
      · exact Or.inl ⟨g, by simp [hg], rfl⟩
    · rintro (⟨g, hg, rfl⟩ | ⟨c, hc, rfl⟩)
      · obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.1 hg
        rw [glue_internal L e hg']
        rfl
      · simpa [glue_slotInsertion] using hc
  rw [hset, Finset.card_union_of_disjoint, Finset.card_image_of_injective,
    Finset.card_image_of_injective]
  · exact L.injective_slotInsertion e
  · exact L.inner.injective_insertion (e.injective.comp Sum.inl_injective)
  · rw [Finset.disjoint_left]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro _ ⟨g, hg, rfl⟩ ⟨c, -, hc⟩
    rcases c with i | g'
    · rw [L.inner.injective_insertion (e.injective.comp Sum.inl_injective) hc.symm,
        (externalEquiv Q i).2] at hg
      simp at hg
    · have h := congrArg (L.insertionEquiv e).symm hc
      rw [symm_innerInsertion, show L.slotInsertion e Q (Sum.inr g') = L.outerInsertion e g' from rfl,
        symm_outerInsertion] at h
      simp at h

end ListSplit

open Classical in
omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Sums over outer graphs do not see the name of the number of external insertions. -/
theorem sum_outerGraphs_congr {o : ℕ} {τ : Fin o → V.Monomial} {R : List (G.variables ι).Point}
    {A : Type*} [AddCommMonoid A]
    (F : ∀ {r : ℕ} (_ : Fin r → ι ⊕ ι),
      (Fin r ⊕ HalfEdge V G τ R → (Fin r ⊕ HalfEdge V G τ R) ⊕ Fin R.length) → A)
    {r r' : ℕ} {w : Fin r → ι ⊕ ι} {w' : Fin r' → ι ⊕ ι} (h : List.ofFn w = List.ofFn w') :
    ∑ P ∈ Finset.univ.filter (IsOuterGraph (τ' := τ) (l := R) w), F w P =
      ∑ P ∈ Finset.univ.filter (IsOuterGraph (τ' := τ) (l := R) w'), F w' P := by
  cases List.ofFn_inj'.1 h
  rfl

section Front

variable {x₀ : (G.variables ι).Point} {R : List (G.variables ι).Point} {inA : Bool} {J : List ι}
  (hb : CompositeIndex.block? x₀.1 = some (inA, J))

include hb

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The boundary vertices with a composite field in front. -/
theorem boundaryPositions_cons :
    boundaryPositions G (x₀ :: R) = (0 : Fin (R.length + 1)) :: (boundaryPositions G R).map Fin.succ := by
  show (List.finRange (R.length + 1)).filter _ = _
  rw [List.finRange_succ, List.filter_cons_of_pos (by simp [hb]), List.filter_map]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Their number. -/
theorem boundaryCount_cons : boundaryCount G (x₀ :: R) = boundaryCount G R + 1 := by
  rw [boundaryCount, boundaryPositions_cons hb]
  simp [boundaryCount]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The place of the first vertex. -/
theorem vertex_cons_inner (b : Fin (boundaryCount G [x₀])) :
    Fin.cast (boundaryCount_cons hb) ((ListSplit.cons x₀ R).inner.vertex b) = 0 := by
  have h := (ListSplit.cons x₀ R).inner.get_vertex b
  refine Fin.ext ?_
  show ((ListSplit.cons x₀ R).inner.vertex b).1 = 0
  refine congrArg Fin.val ((List.nodup_iff_injective_get.1
    ((List.nodup_finRange _).filter _)) (h.trans (?_ : _ = (boundaryPositions G (x₀ :: R)).get
      ⟨0, by rw [boundaryPositions_cons hb]; exact Nat.succ_pos _⟩)))
  simp [List.get_eq_getElem, boundaryPositions_cons hb]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The places of the other vertices. -/
theorem vertex_cons_outer (b : Fin (boundaryCount G R)) :
    Fin.cast (boundaryCount_cons hb) ((ListSplit.cons x₀ R).outer.vertex b) = b.succ := by
  have h := (ListSplit.cons x₀ R).outer.get_vertex b
  refine Fin.ext ?_
  show ((ListSplit.cons x₀ R).outer.vertex b).1 = b.1 + 1
  refine congrArg Fin.val ((List.nodup_iff_injective_get.1
    ((List.nodup_finRange _).filter _)) (h.trans (?_ : _ = (boundaryPositions G (x₀ :: R)).get
      ⟨b.1 + 1, by
        rw [boundaryPositions_cons hb]
        exact Nat.succ_lt_succ (b.2.trans_eq (List.length_map _).symm)⟩)))
  simp [List.get_eq_getElem, boundaryPositions_cons hb]
  rfl

variable {o : ℕ} {τ : Fin o → V.Monomial}
  {Q : (ListSplit.cons x₀ R).InnerEdge (noCluster o) τ →
      Option ((ListSplit.cons x₀ R).InnerEdge (noCluster o) τ)}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The point of a slot and its differential, the first vertex renamed. -/
theorem point_slotInsertion_cons (x : Fin o → M) (y : Fin (boundaryCount G R + 1) → N)
    (c : Fin (externalCount Q) ⊕ (ListSplit.cons x₀ R).OuterEdge (noCluster o) τ) :
    ((ListSplit.cons x₀ R).slotInsertion (noCluster o) Q c).point x
        (y ∘ Fin.cast (boundaryCount_cons hb)) = configurationPoint G.incl x y (collapsedVertex c) ∧
      ((ListSplit.cons x₀ R).slotInsertion (noCluster o) Q c).pointDeriv
          (y ∘ Fin.cast (boundaryCount_cons hb)) =
        (configurationPointDeriv G.incl y (collapsedVertex c)).comp
          (configurationCast n o (boundaryCount_cons hb)) := by
  have key : ∀ (p : Fin (boundaryCount G (x₀ :: R))) (p' : Fin (boundaryCount G R + 1)),
      Fin.cast (boundaryCount_cons hb) p = p' →
      G.incl ((y ∘ Fin.cast (boundaryCount_cons hb)) p) =
          configurationPoint G.incl x y (Sum.inr p') ∧
        (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
          mfderiv (𝓡 n) (𝓡∂ (n + 1)) G.incl ((y ∘ Fin.cast (boundaryCount_cons hb)) p)).comp
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => EuclideanSpace ℝ (Fin n)) p).comp
              (ContinuousLinearMap.snd ℝ (Fin o → EuclideanSpace ℝ (Fin (n + 1))) _)) =
          (configurationPointDeriv G.incl y (Sum.inr p')).comp
            (configurationCast n o (boundaryCount_cons hb)) := by
    intro p p' h
    subst h
    exact ⟨rfl, ContinuousLinearMap.ext fun z => rfl⟩
  rcases c with i | g
  · rcases hg : (externalEquiv Q i).1 with g | g
    · exact g.1.elim0
    · simp only [ListSplit.slotInsertion, Sum.elim_inl, hg, ListSplit.innerInsertion,
        VariableEmbedding.insertion]
      exact key _ _ (vertex_cons_inner hb (R := R) g.1)
  · rcases g with g | g
    · exact ⟨rfl, ContinuousLinearMap.ext fun z => rfl⟩
    · exact key _ _ (vertex_cons_outer hb (R := R) g.1)

variable (P' : Fin (externalCount Q) ⊕ (ListSplit.cons x₀ R).OuterEdge (noCluster o) τ →
    (Fin (externalCount Q) ⊕ (ListSplit.cons x₀ R).OuterEdge (noCluster o) τ) ⊕ Fin R.length)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The factor of an outer slot of a graph with a composite field in front. -/
theorem slotHom_cons_outer (x : Fin o → M) (y : Fin (boundaryCount G R + 1) → N)
    (z : OuterSlot V G (externalCount Q) (fun i => τ ((noCluster o ∘ Sum.inr) i)) R) :
    slotHom ((ListSplit.cons x₀ R).glue (noCluster o) Q P') x
        (y ∘ Fin.cast (boundaryCount_cons hb))
        ((ListSplit.cons x₀ R).outerPlaceMap (noCluster o) Q z) =
      (collapsedForm P' x y z).comp (configurationCast n o (boundaryCount_cons hb)) := by
  rcases z with (i | b) | c
  · rfl
  · have h0 := vertex_cons_outer hb (R := R) b
    have hd : boundaryProjection n ((ListSplit.cons x₀ R).outer.vertex b) =
        (boundaryProjection n b.succ).comp
          (configurationCast n o (boundaryCount_cons (R := R) hb)) := by
      refine ContinuousLinearMap.ext fun z => ?_
      simp [configurationCast, ← h0]
    have h := mk_boundaryFieldForm_congr (G := G) (l := x₀ :: R) (l' := R)
      (b := (ListSplit.cons x₀ R).outer.vertex b) (b' := b)
      (by rw [VariableEmbedding.get_vertex, VariableEmbedding.get_position]) (y b.succ)
      ((boundaryProjection n b.succ).comp
        (configurationCast n o (boundaryCount_cons (R := R) hb)))
    refine Eq.trans ?_ h
    show (⟨_, (show EuclideanSpace ℝ (Fin n) [⋀^Fin _]→L[ℝ] ℝ from
      boundaryFieldForm ((ListSplit.cons x₀ R).outer.vertex b)
        (y (Fin.cast (boundaryCount_cons hb) ((ListSplit.cons x₀ R).outer.vertex b))))
      |>.compContinuousLinearMap (boundaryProjection n ((ListSplit.cons x₀ R).outer.vertex b))⟩ :
        HomForm _) = _
    rw [h0, hd]
  · obtain ⟨hp, hd⟩ := point_slotInsertion_cons hb x y c
    refine Eq.trans (congrArg (fun q => (⟨insertionDegree q, insertionFormAt x
      (y ∘ Fin.cast (boundaryCount_cons hb))
      ((ListSplit.cons x₀ R).slotInsertion (noCluster o) Q c) q⟩ :
        HomForm (ConfigurationVector n o (boundaryCount G (x₀ :: R)))))
      (ListSplit.glue_slotInsertion (ListSplit.cons x₀ R) (noCluster o) c)) ?_
    show _ = (collapsedJoinForm x y c (P' c)).comp _
    rcases P' c with c' | a
    · obtain ⟨hp', hd'⟩ := point_slotInsertion_cons hb x y c'
      refine sigma_comp_congr
        (a := (⟨n, (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
          [⋀^Fin n]→L[ℝ] ℝ from G.eta
            (((ListSplit.cons x₀ R).slotInsertion (noCluster o) Q c).point x
              (y ∘ Fin.cast (boundaryCount_cons hb)),
            ((ListSplit.cons x₀ R).slotInsertion (noCluster o) Q c').point x
              (y ∘ Fin.cast (boundaryCount_cons hb))))⟩ :
          HomForm (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))))
        (b := (⟨n, (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
          [⋀^Fin n]→L[ℝ] ℝ from G.eta (configurationPoint G.incl x y (collapsedVertex c),
            configurationPoint G.incl x y (collapsedVertex c')))⟩ :
          HomForm (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))))
        (L' := ((configurationPointDeriv G.incl y (collapsedVertex c)).prod
          (configurationPointDeriv G.incl y (collapsedVertex c'))).comp
            (configurationCast n o (boundaryCount_cons hb)))
        (congrArg₂ (fun p q : M => (⟨n, (show (EuclideanSpace ℝ (Fin (n + 1)) ×
          EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ from G.eta (p, q))⟩ :
            HomForm (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))))) hp hp') ?_
      refine ContinuousLinearMap.ext fun z => ?_
      rw [hd, hd']
      rfl
    · refine Eq.trans (mk_residualFieldForm_congr
        ((ListSplit.cons x₀ R).outer.get_position a) _ _) ?_
      exact sigma_comp_congr
        (a := (⟨variableFormDegree G (R.get a).1, (show EuclideanSpace ℝ (Fin (n + 1))
          [⋀^Fin (variableFormDegree G (R.get a).1)]→L[ℝ] ℝ from residualFieldForm a
            (((ListSplit.cons x₀ R).slotInsertion (noCluster o) Q c).point x
              (y ∘ Fin.cast (boundaryCount_cons hb))))⟩ :
          HomForm (EuclideanSpace ℝ (Fin (n + 1)))))
        (b := (⟨variableFormDegree G (R.get a).1, (show EuclideanSpace ℝ (Fin (n + 1))
          [⋀^Fin (variableFormDegree G (R.get a).1)]→L[ℝ] ℝ from residualFieldForm a
            (configurationPoint G.incl x y (collapsedVertex c)))⟩ :
          HomForm (EuclideanSpace ℝ (Fin (n + 1)))))
        (L' := (configurationPointDeriv G.incl y (collapsedVertex c)).comp
          (configurationCast n o (boundaryCount_cons hb)))
        (congrArg (fun p : M => (⟨variableFormDegree G (R.get a).1,
          (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (variableFormDegree G (R.get a).1)]→L[ℝ] ℝ
            from residualFieldForm a p)⟩ : HomForm (EuclideanSpace ℝ (Fin (n + 1))))) hp) hd

end Front

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N)

open Classical in
/-- **The graphs with the new field in front** are the outer graphs. -/
theorem sum_graphs_collapsedPoint (hdeg : ∀ t, G.deg t ≤ n + 1) (inA : Bool) (J : List ι)
    (hJ : J ≠ []) {q : ℕ} (σ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ)
    (hσ : σ ∈ sideForms n N (bif inA then G.aPart else G.aPartᶜ) q)
    (R : List (G.variables ι).Point) {o r : ℕ} (τ : Fin o → V.Monomial) (w : Fin r → ι ⊕ ι)
    (hw : List.ofFn w = J.map fun i => if inA then Sum.inr i else Sum.inl i)
    {A : Type*} [AddCommMonoid A] (φ : ℕ → ℂ → A) :
    ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ (collapsedPoint inA J hJ σ hσ :: R)),
        φ (edgeCount V G τ (collapsedPoint inA J hJ σ hσ :: R) Γ)
          (configurationIntegral oM oN
            (graphIntegrand V G τ (collapsedPoint inA J hJ σ hσ :: R) Γ)) =
      ∑ P' ∈ Finset.univ.filter (IsOuterGraph (τ' := τ) (l := R) w),
        φ (outerEdgeCount P')
          (configurationIntegral oM oN
            fun x y v => (outerFaceIntegrand w P' σ x y v : ℂ)) := by
  set x₀ := collapsedPoint inA J hJ σ hσ
  have hb : CompositeIndex.block? x₀.1 = some (inA, J) := rfl
  let Q : (ListSplit.cons x₀ R).InnerEdge (noCluster o) τ →
      Option ((ListSplit.cons x₀ R).InnerEdge (noCluster o) τ) := fun _ => none
  have hQ : IsJoining V G _ [x₀] Q := fun g _ h => by simp [Q] at h
  have hS : ∀ c, (CompositeIndex.block? ([x₀].get c).1).isSome := fun c => by
    rw [show [x₀].get c = x₀ from List.mem_singleton.1 (List.get_mem [x₀] c)]
    rfl
  have hofn : List.ofFn (externalFields Q) = List.ofFn w := by
    rw [hw, ← externals_single (V := V) (τ₀ := fun i => τ ((noCluster o ∘ Sum.inl) i)) hb]
    exact List.ofFn_getElem_eq_map _ HalfEdge.field
  refine Eq.trans ?_ (sum_outerGraphs_congr (fun {r} w P' => φ (outerEdgeCount P')
    (configurationIntegral oM oN fun x y v => (outerFaceIntegrand w P' σ x y v : ℂ))) hofn)
  rw [sum_graphs_cons hb]
  refine Finset.sum_congr rfl fun P' hP => ?_
  have hP' : IsOuterGraph (externalFields Q) P' := by
    exact ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).1 hP).2
  have hedge : internalEdgeCount V G (fun i => τ ((noCluster o ∘ Sum.inl) i)) [x₀] Q = 0 := by
    simp [internalEdgeCount, Q]
  rw [(ListSplit.cons x₀ R).edgeCount_glue (noCluster o) P' hQ, hedge, Nat.zero_add]
  congr 1
  rw [← configurationIntegral_cast oM oN (boundaryCount_cons (R := R) hb)]
  refine congrArg (configurationIntegral oM oN) (funext fun x => funext fun y => funext fun v => ?_)
  rw [(ListSplit.cons x₀ R).graphIntegrand_glue (noCluster o) P' hS hQ hP' hdeg x y v,
    glueSign_cons hb (q := q) rfl (fun _ => rfl) P' hP']
  simp only [outerFaceIntegrand]
  rw [Complex.ofReal_mul]
  congr 1
  congr 1
  set y₁ := y ∘ Fin.cast (boundaryCount_cons (R := R) hb).symm
  have hy : y = y₁ ∘ Fin.cast (boundaryCount_cons (R := R) hb) := by
    funext b
    simp [y₁]
  rw [← wedgeValue_map_comp, ← wedgeValue_congr_cast]
  conv_lhs => rw [hy]
  rw [List.map_append, ListSplit.glueSlots, List.map_append]
  congr 2
  · simp only [List.map_map]
    exact List.map_congr_left fun z _ => slotHom_cons_outer hb P' x y₁ z
  · have hcount := boundaryCount_single (G := G) hb
    have hslots : subgraphFactorSlots Q =
        (List.finRange (boundaryCount G [x₀])).map fun b => Sum.inl (Sum.inr b) := by
      simp [subgraphFactorSlots, Q, isInternalHead]
    rw [hslots, List.map_map, List.map_map]
    refine List.ext_getElem (by simp [hcount]) fun i h1 h2 => ?_
    simp only [List.length_map, List.length_singleton] at h2
    obtain rfl : i = 0 := by omega
    simp only [List.getElem_map, comp_apply, List.getElem_singleton]
    set b := (List.finRange (boundaryCount G [x₀]))[0]
    have h0 := vertex_cons_inner hb (R := R) b
    have hget : (x₀ :: R).get ((boundaryPositions G (x₀ :: R)).get
        ((ListSplit.cons x₀ R).inner.vertex b)) = x₀ := by
      rw [VariableEmbedding.get_vertex, VariableEmbedding.get_position]
      exact List.mem_singleton.1 (List.get_mem [x₀] _)
    have hd : boundaryProjection n ((ListSplit.cons x₀ R).inner.vertex b) =
        (boundaryProjection n 0).comp
          (configurationCast n o (boundaryCount_cons (R := R) hb)) := by
      refine ContinuousLinearMap.ext fun z => ?_
      simp [configurationCast, ← h0]
    refine Eq.trans (mk_castDegree_comp
      (boundaryForm (G := G) ((boundaryPositions G (x₀ :: R)).get
        ((ListSplit.cons x₀ R).inner.vertex b))
        ((y₁ ∘ Fin.cast (boundaryCount_cons (R := R) hb))
          ((ListSplit.cons x₀ R).inner.vertex b)))
      (boundaryForm_degree (isSome_block_boundaryPositions _) _)
      (boundaryProjection n ((ListSplit.cons x₀ R).inner.vertex b))) ?_
    rw [comp_apply, h0, hd]
    unfold boundaryForm
    rw [hget]
    rfl

end BVBFV
