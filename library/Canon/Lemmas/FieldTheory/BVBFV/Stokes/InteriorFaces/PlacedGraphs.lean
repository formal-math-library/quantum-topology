/-
The faces in the interior of the graphs with given edges and leaves.
-/
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.Vanishing
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.MasterFaces
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.StratumIntegrable
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.GraphFaces

/-!
# The faces in the interior of the graphs with given edges and leaves

The half-edges of a graph carry components of the fields, and its vertices monomials.  Without these
labels a graph consists of its edges between the vertices and the places of its residual fields.
The faces where more than two of its vertices meet at an interior point vanish in the sum over all
labels if, at every point of collapse, those of the collapsing graphs do.

## Main definitions

* `BVBFV.IsPlacedGraph`: the graph has given edges and residual fields at given vertices.

## Main results

* `BVBFV.isPlacedGraph_glueGraph`: the edges and leaves of a glued graph are those of its parts.
* `BVBFV.sum_placed_graphFaceValue_eq_zero`: **the faces of the graphs with given edges and
  leaves.**

This file contains lemmas and auxiliary definitions only.
-/

open Function Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

open QuantisationTheory.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {K j o r : ℕ} {l : List (G.variables ι).Point} {τ : Fin K → V.Monomial}

/-- The number of edges of a graph from a vertex, where their `A`-ends are, to another one. -/
def edgesBetween (Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (a b : Fin K ⊕ Fin (boundaryCount G l)) : ℕ :=
  (Finset.univ.filter fun h => h.vertex = a ∧ h.field.isLeft ∧
    (Γ h).map HalfEdge.vertex id = Sum.inl b).card

/-- The graph has the edges `E` between its vertices and the residual fields at the vertices
`place`. -/
def IsPlacedGraph (E : Fin K ⊕ Fin (boundaryCount G l) → Fin K ⊕ Fin (boundaryCount G l) → ℕ)
    (place : {c : Fin l.length // CompositeIndex.block? (l.get c).1 = none} →
      Fin K ⊕ Fin (boundaryCount G l))
    (Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) : Prop :=
  (∀ a b, edgesBetween Γ a b = E a b) ∧ ∀ h c, Γ h = Sum.inr c.1 → h.vertex = place c

section Gluing

variable (e : Fin (j + 2) ⊕ Fin o ≃ Fin K) {τ' : Fin o → V.Monomial}

/-- The vertex of a slot if the external insertions of the cluster are at the vertices `p`. -/
def slotPlace (p : Fin r → Fin (j + 2)) :
    Fin r ⊕ HalfEdge V G τ' l → Fin K ⊕ Fin (boundaryCount G l) :=
  Sum.elim (fun i => Sum.inl (e (Sum.inl (p i)))) fun g => g.vertex.map (fun i => e (Sum.inr i)) id

/-- The edges of a cluster among all vertices. -/
def innerEdges {m : ℕ} (D : Fin (j + 2) → Fin (j + 2) → ℕ) : Fin K ⊕ Fin m → Fin K ⊕ Fin m → ℕ
  | Sum.inl a, Sum.inl b => (e.symm a).elim (fun u => (e.symm b).elim (D u) fun _ => 0) fun _ => 0
  | _, _ => 0

/-- The edges outside a cluster. -/
def outerEdges (w : Fin r → ι ⊕ ι)
    (P' : Fin r ⊕ HalfEdge V G τ' l → (Fin r ⊕ HalfEdge V G τ' l) ⊕ Fin l.length)
    (p : Fin r → Fin (j + 2)) (a b : Fin K ⊕ Fin (boundaryCount G l)) : ℕ :=
  (Finset.univ.filter fun c => slotPlace e p c = a ∧ (slotField w c).isLeft ∧
    (P' c).map (slotPlace e p) id = Sum.inl b).card

variable {e}
  {Q : HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point) →
    Option (HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point))}
  (s : {g // Q g = none} ≃ Fin r)
  {P' : Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l →
    (Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l) ⊕ Fin l.length}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The vertex of an insertion of the cluster. -/
theorem vertex_clusterInsertion_eq
    (g : HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point)) :
    (clusterInsertion e (l := l) g).vertex = Sum.inl (e (Sum.inl (collapseVertex V G g))) := by
  rcases g with g | g
  exacts [rfl, g.1.elim0]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The vertex of a slot. -/
theorem vertex_slotInsertion (c : Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l) :
    (slotInsertion e s c).vertex = slotPlace e (fun i => collapseVertex V G (s.symm i).1) c := by
  rcases c with i | g | g
  exacts [vertex_clusterInsertion_eq _, rfl, rfl]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The edges of a glued graph** by their vertices. -/
theorem edgesBetween_glueGraph {w : Fin r → ι ⊕ ι} (hw : ∀ g, w (s g) = g.1.field)
    (a b : Fin K ⊕ Fin (boundaryCount G l)) :
    edgesBetween (glueGraph e s P') a b = innerEdges e (edgeMatrix Q) a b +
      outerEdges e w P' (fun i => collapseVertex V G (s.symm i).1) a b := by
  classical
  have hset : (Finset.univ.filter fun h => h.vertex = a ∧ h.field.isLeft ∧
        (glueGraph e s P' h).map HalfEdge.vertex id = Sum.inl b) =
      (Finset.univ.filter fun g => Sum.inl (e (Sum.inl (collapseVertex V G g))) = a ∧
        g.field.isLeft ∧ ∃ g', Q g = some g' ∧ Sum.inl (e (Sum.inl (collapseVertex V G g'))) =
          b).image (clusterInsertion e (l := l)) ∪
        (Finset.univ.filter fun c => slotPlace e (fun i => collapseVertex V G (s.symm i).1) c = a ∧
          (slotField w c).isLeft ∧
            (P' c).map (slotPlace e fun i => collapseVertex V G (s.symm i).1) id =
              Sum.inl b).image (slotInsertion e s) := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    rcases slot_or_internal e s h with ⟨c, rfl⟩ | ⟨g, g', rfl, hg⟩
    · have hmap : ((glueGraph e s P') (slotInsertion e s c)).map HalfEdge.vertex id =
          (P' c).map (slotPlace e fun i => collapseVertex V G (s.symm i).1) id := by
        rw [glueGraph_slotInsertion]
        rcases P' c with c' | a
        exacts [congrArg Sum.inl (vertex_slotInsertion s c'), rfl]
      rw [hmap, vertex_slotInsertion, field_slotInsertion e s hw]
      refine ⟨fun hc => Or.inr ⟨c, hc, rfl⟩, ?_⟩
      rintro (⟨g, ⟨-, -, g', hg, -⟩, hgc⟩ | ⟨c', hc', hcc⟩)
      · exact absurd hgc.symm (slotInsertion_ne_internal e s hg)
      · obtain rfl := injective_slotInsertion e s hcc
        exact hc'
    · rw [glueGraph_internal e s hg, vertex_clusterInsertion_eq, field_clusterInsertion,
        Sum.map_inl, Sum.inl.injEq, vertex_clusterInsertion_eq]
      refine ⟨fun h => Or.inl ⟨g, ⟨h.1, h.2.1, g', hg, h.2.2⟩, rfl⟩, ?_⟩
      rintro (⟨g₁, ⟨h1, h2, g₂, hg₂, h3⟩, he⟩ | ⟨c, -, hc⟩)
      · obtain rfl : g₁ = g := ((insertionSplit e).injective.comp Sum.inl_injective) he
        rw [hg, Option.some_inj] at hg₂
        exact ⟨h1, h2, hg₂ ▸ h3⟩
      · exact absurd hc (slotInsertion_ne_internal e s hg)
  rw [edgesBetween, hset, Finset.card_union_of_disjoint, Finset.card_image_of_injective,
    Finset.card_image_of_injective]
  · refine congrArg (· + _) ?_
    rcases a with a | a
    · rcases b with b | b
      · obtain ⟨u | u, rfl⟩ := e.surjective a <;> obtain ⟨u' | u', rfl⟩ := e.surjective b
        · simp [innerEdges, edgeMatrix]
        all_goals simp [innerEdges]
      · simp [innerEdges]
    · simp [innerEdges]
  · exact injective_slotInsertion e s
  · exact (insertionSplit e).injective.comp Sum.inl_injective
  · rw [Finset.disjoint_left]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro _ ⟨g, ⟨-, -, g', hg, -⟩, rfl⟩ ⟨c, -, hc⟩
    exact slotInsertion_ne_internal e s hg hc

variable (e) in
/-- The condition that a glued graph has the edges `E` and the residual fields at `place`, in terms
of the edges `D` of the cluster and the vertices `p` of its external insertions. -/
def IsPlacedSplit (w : Fin r → ι ⊕ ι)
    (P' : Fin r ⊕ HalfEdge V G τ' l → (Fin r ⊕ HalfEdge V G τ' l) ⊕ Fin l.length)
    (E : Fin K ⊕ Fin (boundaryCount G l) → Fin K ⊕ Fin (boundaryCount G l) → ℕ)
    (place : {c : Fin l.length // CompositeIndex.block? (l.get c).1 = none} →
      Fin K ⊕ Fin (boundaryCount G l)) (D : Fin (j + 2) → Fin (j + 2) → ℕ)
    (p : Fin r → Fin (j + 2)) : Prop :=
  (∀ a b, innerEdges e D a b + outerEdges e w P' p a b = E a b) ∧
    ∀ c a, P' c = Sum.inr a.1 → slotPlace e p c = place a

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The edges and leaves of a glued graph depend on those of its parts. -/
theorem isPlacedGraph_glueGraph {w : Fin r → ι ⊕ ι} (hw : ∀ g, w (s g) = g.1.field)
    {E : Fin K ⊕ Fin (boundaryCount G l) → Fin K ⊕ Fin (boundaryCount G l) → ℕ}
    {place : {c : Fin l.length // CompositeIndex.block? (l.get c).1 = none} →
      Fin K ⊕ Fin (boundaryCount G l)} :
    IsPlacedGraph E place (glueGraph e s P') ↔ IsPlacedSplit e w P' E place (edgeMatrix Q)
      fun i => collapseVertex V G (s.symm i).1 := by
  refine and_congr (forall₂_congr fun a b => by rw [edgesBetween_glueGraph s hw])
    ⟨fun h c a hc => ?_, fun h h' a hh => ?_⟩
  · rw [← vertex_slotInsertion]
    exact h _ a (by simp [hc])
  · rcases slot_or_internal e s h' with ⟨c, rfl⟩ | ⟨g, g', rfl, hg⟩
    · rw [vertex_slotInsertion]
      refine h c a ?_
      rw [glueGraph_slotInsertion] at hh
      rcases hc : P' c with c' | a' <;> rw [hc] at hh
      · exact absurd hh Sum.inl_ne_inr
      · exact congrArg Sum.inr (Sum.inr_injective hh)
    · rw [glueGraph_internal e s hg] at hh
      exact absurd hh Sum.inl_ne_inr

end Gluing

open Classical in
/-- If the sums over the fibres of a map vanish, so do those over the preimages of all sets. -/
theorem sum_filter_eq_zero_of_fibres {T Y R : Type*} [AddCommMonoid R] (S : Finset T) (F : T → R)
    (g : T → Y) (h : ∀ y, ∑ t ∈ S with g t = y, F t = 0) (C : Y → Prop) :
    ∑ t ∈ S with C (g t), F t = 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) fun t ht =>
    Finset.mem_image_of_mem g (Finset.mem_filter.1 ht).1]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [Finset.filter_filter]
  by_cases hy : C y
  · refine (Finset.sum_congr (Finset.filter_congr fun t _ => ?_) fun _ _ => rfl).trans (h y)
    exact and_iff_right_of_imp fun ht => ht ▸ hy
  · exact Finset.sum_eq_zero fun t ht =>
      absurd ((Finset.mem_filter.1 ht).2.2 ▸ (Finset.mem_filter.1 ht).2.1) hy

variable [Fintype ι] [DecidableEq ι]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
open Classical in
/-- **The clusters with given external fields cancel** also if their edges and the vertices of their
external insertions are restricted in any way, provided that those of each graph do. -/
theorem sum_clusters_eq_zero {x : M} {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (n + 1)))
    (w : Fin r → ι ⊕ ι) (h : ∀ (D : Fin (j + 2) → Fin (j + 2) → ℕ)
      (place : Fin (List.ofFn w).length → Fin (j + 2)),
      collapsedGraphTotal V G j D (List.ofFn w) place x v = 0)
    (C : (Fin (j + 2) → Fin (j + 2) → ℕ) → (Fin r → Fin (j + 2)) → Prop) :
    ∑ τ : Fin (j + 2) → V.Monomial,
      ∑ Q ∈ Finset.univ.filter (IsJoining V G τ ([] : List (G.variables ι).Point)),
        ∑ s : {g // Q g = none} ≃ Fin r,
          (if (∀ g, w (s g) = g.1.field) ∧
              C (edgeMatrix Q) (fun i => collapseVertex V G (s.symm i).1) then
            signValue (sortingSign (actionOrder V G τ ([] : List (G.variables ι).Point)
              (collapsedRank V G τ [] Q fun h => if hh : Q h = none then (s ⟨h, hh⟩).1 else 0))) *
              hiddenFaceIntegral V G τ Q x v
          else 0) = 0 := by
  have hlen : (List.ofFn w).length = r := List.length_ofFn
  let S : Finset (Σ τ : Fin (j + 2) → V.Monomial,
      Σ Q : HalfEdge V G τ ([] : List (G.variables ι).Point) →
        Option (HalfEdge V G τ ([] : List (G.variables ι).Point)), {g // Q g = none} ≃ Fin r) :=
    Finset.univ.sigma fun τ => (Finset.univ.filter
      (IsJoining V G τ ([] : List (G.variables ι).Point))).sigma fun Q =>
        Finset.univ.filter fun s => ∀ g, w (s g) = g.1.field
  let total : ((Fin (j + 2) → Fin (j + 2) → ℕ) × (Fin r → Fin (j + 2)) → Prop) → ℝ := fun C =>
    ∑ τ : Fin (j + 2) → V.Monomial,
      ∑ Q ∈ Finset.univ.filter (IsJoining V G τ ([] : List (G.variables ι).Point)),
        ∑ s : {g // Q g = none} ≃ Fin r,
          (if (∀ g, w (s g) = g.1.field) ∧
              C (edgeMatrix Q, fun i => collapseVertex V G (s.symm i).1) then
            signValue (sortingSign (actionOrder V G τ ([] : List (G.variables ι).Point)
              (collapsedRank V G τ [] Q fun h => if hh : Q h = none then (s ⟨h, hh⟩).1 else 0))) *
              hiddenFaceIntegral V G τ Q x v
          else 0)
  have hsum : ∀ C,
      ∑ t ∈ S with C (edgeMatrix t.2.1, fun i => collapseVertex V G (t.2.2.symm i).1),
        signValue (sortingSign (actionOrder V G t.1 ([] : List (G.variables ι).Point)
          (collapsedRank V G t.1 [] t.2.1 fun h =>
            if hh : t.2.1 h = none then (t.2.2 ⟨h, hh⟩).1 else 0))) *
          hiddenFaceIntegral V G t.1 t.2.1 x v = total C := fun C => by
    rw [Finset.sum_filter, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun s _ => (ite_and _ _ _ _).symm
  have hfib : ∀ y C, (∀ z, C z ↔ z = y) → total C = 0 := by
    intro y C hC
    refine Eq.trans (Finset.sum_congr rfl fun τ _ => ?_) (h y.1 (y.2 ∘ Fin.cast hlen))
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun Q _ => ?_
    by_cases hQ : IsJoining V G τ ([] : List (G.variables ι).Point) Q
    swap
    · simp [hQ]
    by_cases hD : edgeMatrix Q = y.1
    swap
    · rw [if_pos hQ, if_neg fun h => hD (funext fun u => funext (h.2 u))]
      exact Finset.sum_eq_zero fun s _ => if_neg fun h => hD (congrArg Prod.fst ((hC _).1 h.2))
    rw [if_pos hQ, if_pos ⟨hQ, fun u u' => congrFun (congrFun hD u) u'⟩]
    refine (Finset.sum_filter _ _).symm.trans (Eq.trans ?_ (Finset.sum_filter _ _))
    refine Finset.sum_bij' (fun s _ => Fin.cast hlen.symm ∘ s)
      (fun σ hσ => (Equiv.ofBijective σ (Finset.mem_filter.1 hσ).2.1).trans (finCongr hlen))
      (fun s hs => ?_) (fun σ hσ => ?_) (fun s _ => Equiv.ext fun g => Fin.ext rfl)
      (fun σ _ => funext fun g => Fin.ext rfl) fun s _ => rfl
    · obtain ⟨-, hs, hp⟩ := Finset.mem_filter.1 hs
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (finCongr hlen.symm).bijective.comp s.bijective,
        fun h => by simpa [List.get_ofFn] using hs h, fun h => ?_⟩
      rw [← congrArg Prod.snd ((hC _).1 hp)]
      simp
    · obtain ⟨-, hσ, hw, hp⟩ := Finset.mem_filter.1 hσ
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _,
        fun g => (List.get_ofFn w (σ g)).symm.trans (hw g),
        (hC _).2 (Prod.ext hD (funext fun i => ?_))⟩
      exact (hp _).symm.trans (congrArg y.2
        (((Equiv.ofBijective σ hσ).trans (finCongr hlen)).apply_symm_apply i))
  exact (hsum fun z => C z.1 z.2).symm.trans (sum_filter_eq_zero_of_fibres S _
    (fun t => (edgeMatrix t.2.1, fun i => collapseVertex V G (t.2.2.symm i).1))
    (fun y => (hsum _).trans (hfib y _ fun _ => Iff.rfl)) fun z => C z.1 z.2)

section Faces

variable {P : PolarisedManifold n} {V : Interaction n P.M ι} {G : GaugeData n P.M P.N}
  {l : List (G.variables ι).Point}

open Classical in
/-- **The interior faces of the graphs with given edges and leaves** at one configuration add up to
zero, if those of the collapsing graphs with given edges and leaves do. -/
theorem sum_placed_interiorClusterFace_eq_zero (hG : IsStokesGaugeData P G)
    (e : Fin (j + 2) ⊕ Fin o ≃ Fin K) {x' : Fin (o + 1) → P.M} {y : Fin (boundaryCount G l) → P.N}
    (h : ∀ (w : List (ι ⊕ ι)) (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1)))
      (D : Fin (j + 2) → Fin (j + 2) → ℕ) (place : Fin w.length → Fin (j + 2)),
      collapsedGraphTotal V G j D w place (x' 0) v = 0)
    (hx : Injective x') (hy : Injective y) (hint : ∀ i, (𝓡∂ (n + 1)).IsInteriorPoint (x' i))
    (v : Fin ((o + 1) * (n + 1) + boundaryCount G l * n) →
      ConfigurationVector n (o + 1) (boundaryCount G l))
    (E : Fin K ⊕ Fin (boundaryCount G l) → Fin K ⊕ Fin (boundaryCount G l) → ℕ)
    (place : {c : Fin l.length // CompositeIndex.block? (l.get c).1 = none} →
      Fin K ⊕ Fin (boundaryCount G l)) :
    ∑ τ : Fin K → V.Monomial, ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
      (if IsPlacedGraph E place Γ then ((signValue (graphSign Γ) * interiorClusterFace e
        P.orientation (valueList G (graphPointFactors Γ)) x' y v : ℝ) : ℂ) else 0) = 0 := by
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
  let outer : ∀ (τ' : Fin o → V.Monomial) (r : ℕ) (w : Fin r → ι ⊕ ι)
      (P' : Fin r ⊕ HalfEdge V G τ' l → (Fin r ⊕ HalfEdge V G τ' l) ⊕ Fin l.length),
      (Fin (q τ' r w P') → Fin (n + 1)) → ℝ := fun τ' r w P' i =>
    C * signValue (outerSign e w P' (configurationDimension n K (boundaryCount G l))) *
      coef τ' r w P' i
  let total : (Fin (j + 2) → V.Monomial) → ∀ (τ' : Fin o → V.Monomial) (r : ℕ) (w : Fin r → ι ⊕ ι)
      (P' : Fin r ⊕ HalfEdge V G τ' l → (Fin r ⊕ HalfEdge V G τ' l) ⊕ Fin l.length),
      (Fin (q τ' r w P') → Fin (n + 1)) → ℝ := fun τ'' τ' r w P' i =>
    ∑ Q ∈ Finset.univ.filter (IsJoining V G τ'' ([] : List (G.variables ι).Point)),
      ∑ s : {g // Q g = none} ≃ Fin r,
        (if (∀ g, w (s g) = g.1.field) ∧ IsPlacedSplit e w P' E place (edgeMatrix Q)
            (fun i => collapseVertex V G (s.symm i).1) then
          signValue (sortingSign (actionOrder V G τ'' ([] : List (G.variables ι).Point)
            (collapsedRank V G τ'' [] Q fun h => if hh : Q h = none then (s ⟨h, hh⟩).1 else 0))) *
            hiddenFaceIntegral V G τ'' Q (x' 0)
              (fun a => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i a))
        else 0)
  let size : (Fin (j + 2) → V.Monomial) → ℕ := fun τ'' =>
    Fintype.card (HalfEdge V G τ'' ([] : List (G.variables ι).Point)) + 1
  let parts : (Fin (j + 2) → V.Monomial) → (Fin o → V.Monomial) → ℂ :=
    fun τ'' τ' => ∑ r ∈ Finset.range (Finset.univ.sup size), (r.factorial : ℂ)⁻¹ •
      ∑ w : Fin r → ι ⊕ ι, ∑ P' ∈ Finset.univ.filter (IsOuterGraph (τ' := τ') (l := l) w),
        ∑ i, (outer τ' r w P' i * total τ'' τ' r w P' i : ℂ)
  have hsplit : ∀ τ : Fin K → V.Monomial, ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
      (if IsPlacedGraph E place Γ then ((signValue (graphSign Γ) * interiorClusterFace e
        P.orientation (valueList G (graphPointFactors Γ)) x' y v : ℝ) : ℂ) else 0) =
      parts (fun i => τ (e (Sum.inl i))) (fun i => τ (e (Sum.inr i))) := by
    intro τ
    rw [sum_graphs_eq_sum_parts e]
    have hsub : Finset.range (size fun i => τ (e (Sum.inl i))) ⊆
        Finset.range (Finset.univ.sup size) :=
      Finset.range_subset_range.2 (Finset.le_sup (Finset.mem_univ _))
    refine Eq.trans ?_ (Finset.sum_subset hsub fun r _ hr => ?_)
    · refine Finset.sum_congr rfl fun r _ => congrArg ((r.factorial : ℂ)⁻¹ • ·) ?_
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun P' hP' => ?_
      simp only [total, Complex.ofReal_sum, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ (α := Fin (q _ r w P') → Fin (n + 1)))]
      refine Finset.sum_congr rfl fun Q hQ => ?_
      rw [Finset.sum_comm (s := Finset.univ (α := Fin (q _ r w P') → Fin (n + 1)))]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hw : ∀ g, w (s g) = g.1.field
      swap
      · rw [if_neg hw]
        exact (Finset.sum_eq_zero fun i _ => by
          rw [if_neg fun h => hw h.1, Complex.ofReal_zero, mul_zero]).symm
      rw [if_pos hw]
      by_cases hp : IsPlacedGraph E place (glueGraph e s P')
      swap
      · rw [if_neg hp]
        exact (Finset.sum_eq_zero fun i _ => by
          rw [if_neg fun h => hp ((isPlacedGraph_glueGraph s hw).2 h.2), Complex.ofReal_zero,
            mul_zero]).symm
      rw [if_pos hp, graphSign_mul_interiorClusterFace_glue e hG s (Finset.mem_filter.1 hQ).2 hw
        (Finset.mem_filter.1 hP').2 hx hy hint v hC (hc _ r w P'), Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [if_pos ⟨hw, (isPlacedGraph_glueGraph s hw).1 hp⟩, ← Complex.ofReal_mul]
      rfl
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
  rw [← Finset.mul_sum, ← Complex.ofReal_sum, sum_clusters_eq_zero _ w (fun D p => h _ _ _ D p)
    (IsPlacedSplit e w P' E place), Complex.ofReal_zero, mul_zero]

open Classical in
/-- **The faces where more than two vertices of the graphs with given edges and leaves meet** at an
interior point vanish in total, if those of the collapsing graphs vanish at every point. -/
theorem sum_placed_graphFaceValue_eq_zero (hG : IsStokesGaugeData P G)
    (h : HiddenFacesVanishBeyondTwo V G) (T : InteriorStratum K) (hT : 2 < T.1.card)
    (E : Fin K ⊕ Fin (boundaryCount G l) → Fin K ⊕ Fin (boundaryCount G l) → ℕ)
    (place : {c : Fin l.length // CompositeIndex.block? (l.get c).1 = none} →
      Fin K ⊕ Fin (boundaryCount G l)) :
    ∑ τ : Fin K → V.Monomial,
      ∑ Γ ∈ (Finset.univ.filter (IsGraph V G τ l)).filter (IsPlacedGraph E place),
        graphFaceValue Γ (Sum.inr T) = 0 := by
  have hpos : ∀ j : ℕ, 0 < j → ∀ x : P.M, (𝓡∂ (n + 1)).IsInteriorPoint x →
      ∀ (w : List (ι ⊕ ι)) (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1)))
        (D : Fin (j + 2) → Fin (j + 2) → ℕ) (place : Fin w.length → Fin (j + 2)),
        collapsedGraphTotal V G j D w place x v = 0 := fun j hj x hx w q v D p => by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    exact h i w x hx q v D p
  let S := (Finset.univ : Finset (Fin K → V.Monomial)).sigma fun τ =>
    (Finset.univ.filter (IsGraph V G τ l)).filter (IsPlacedGraph E place)
  let F : (Σ τ : Fin K → V.Monomial, HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) →
      (Fin ((T.1ᶜ).card + 1) → P.M) → (Fin (boundaryCount G l) → P.N) →
        (Fin (((T.1ᶜ).card + 1) * (n + 1) + boundaryCount G l * n) →
          ConfigurationVector n ((T.1ᶜ).card + 1) (boundaryCount G l)) → ℂ := fun z x y w =>
    (signValue (graphSign z.2) : ℂ) * (interiorClusterFace T.points P.orientation
      (valueList G (graphPointFactors z.2)) x y w : ℂ)
  have hF : ∀ z ∈ S, IsConfigurationIntegrable P.orientation P.boundaryOrientation (F z) :=
    fun z hz => (isStratumFaceIntegrable hG.incl_eq hG.smooth_eta (isRegular_graphPointFactors hG
      (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_sigma.1 hz).2).1).2)
        (Sum.inr T)).mul_left _
  have hval : ∀ z, graphFaceValue z.2 (Sum.inr T) =
      (((configurationDimension n K (boundaryCount G l) + (G.variables ι).listDegree l).negOnePow :
        ℤ) : ℂ) * configurationIntegral P.orientation P.boundaryOrientation (F z) := fun z => by
    simp only [F, graphFaceValue, stratumFace, configurationIntegral_mul_left, Complex.ofReal_one,
      one_mul, Units.val_mul, Int.cast_mul, signValue, Complex.ofReal_intCast]
    ring
  rw [Finset.sum_sigma', Finset.sum_congr rfl fun z _ => hval z, ← Finset.mul_sum,
    ← (configurationIntegral_finsetSum S F hF).2, (configurationIntegral_congr
      (F' := fun _ _ _ => (0 : ℂ)) fun x y hx hy hint w => ?_).2]
  · simp [configurationIntegral, configurationIntegrand]
  refine Eq.trans ?_ (sum_placed_interiorClusterFace_eq_zero hG T.points
    (hpos (T.1.card - 2) (Nat.sub_pos_of_lt hT) (x 0) (hint 0)) hx hy hint w E place)
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_filter]
  simp only [F, Complex.ofReal_mul]

end Faces

end BVBFV
