/-
The map of the state sum does not depend on the owners of the weights of the edges.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Value
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.OwnerWeights.EdgeStar
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.OwnerWeights.Step

/-!
# Independence of the places of the weights

Exponents that add up at every edge to its weight give one map.  A unit at an edge slides across
the triangles at the edge to any tetrahedron at the edge.

## Main results

* `FieldTheoryResults.Orbifold.isGraphMap_datumData_of_isWeighting`: any two weightings give one map.
* `FieldTheoryResults.Orbifold.isWeightFree`: the hypothesis on weights of the invariance of the state sum.
-/

open Set Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open DGGPR RibbonGraphB DefectTQFT DefectTQFT.TetraSystem DefectTQFT.RT TensorCat
open AlgebraicTopology

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold

/-- An edge of a tetrahedron, as a pair of numbers of its vertices in increasing order. -/
abbrev Slot {W : Type} [TopologicalSpace W] (T : TriangulationB W) : Type :=
  T.Simplex 3 × {x : Fin 4 × Fin 4 // x.1 < x.2}

variable {W : Type} [TopologicalSpace W] {T : TriangulationB W}

/-- The edge of the triangulation of an edge of a tetrahedron. -/
def slotEdge (p : Slot T) : Finset (Fin T.numVertices) :=
  {p.1.vertex p.2.1.1, p.1.vertex p.2.1.2}

/-- The exponents of the numbers at the edges of the tetrahedra. -/
def exponentsOf (U : Slot T → ℕ) (s : T.Simplex 3) (x y : Fin 4) : ℕ :=
  if h : x < y then U (s, ⟨(x, y), h⟩) else 0

/-- One more unit at an edge of a tetrahedron. -/
theorem exponentsOf_add_single (U : Slot T → ℕ) (s : T.Simplex 3)
    (x : {x : Fin 4 × Fin 4 // x.1 < x.2}) :
    exponentsOf (U + Pi.single (s, x) 1) = update (exponentsOf U) s
      (exponentsOf U s + edgeExponent x.1.1 x.1.2 1) := by
  classical
  funext t i j
  by_cases ht : t = s
  · subst ht
    by_cases h : i < j
    · simp [exponentsOf, edgeExponent, h, Pi.single_apply, Subtype.ext_iff, Prod.ext_iff]
    · have : ¬(i = x.1.1 ∧ j = x.1.2) := fun e => h (e.1 ▸ e.2 ▸ x.2)
      simp [exponentsOf, edgeExponent, h, this]
  · rw [update_of_ne ht]
    by_cases h : i < j
    · simp [exponentsOf, h, ht]
    · simp [exponentsOf, h]

/-- The exponents at an edge of a face in the numbers of the vertices of the tetrahedron. -/
theorem faceEdgeExponent_eq (i : Fin 4) (a : Fin 3) (q : ℕ) :
    faceEdgeExponent i a q =
      edgeExponent (i.succAbove (![0, 1, 0] a)) (i.succAbove (![2, 2, 1] a)) q := by
  have h : ∀ (i : Fin 4) (a : Fin 3), (edgeEnd i.rev a).rev = i.succAbove (![0, 1, 0] a) ∧
      (edgeStart i.rev a).rev = i.succAbove (![2, 2, 1] a) := by decide
  rw [faceEdgeExponent, (h i a).1, (h i a).2]

section Weighting

variable [ChartedSpace (EuclideanHalfSpace (2 + 1)) W]

omit [ChartedSpace (EuclideanHalfSpace (2 + 1)) W] in
/-- The numbers at the tetrahedra of a weighting add up to the weights. -/
theorem sum_slot_eq (w : T.Simplex 3 → Fin 4 → Fin 4 → ℕ) (c : Finset (Fin T.numVertices)) :
    (∑ p : Slot T, if slotEdge p = c then w p.1 p.2.1.1 p.2.1.2 else 0) =
      ∑ s, edgeShare T w c s := by
  classical
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [edgeShare]
  refine Eq.symm ?_
  simp only [ite_and]
  rw [← Finset.sum_filter, Finset.sum_subtype (p := fun x : Fin 4 × Fin 4 => x.1 < x.2)
    (Finset.univ.filter fun x : Fin 4 × Fin 4 => x.1 < x.2) (by simp)]
  rfl

/-- Two weightings give every edge the same sum. -/
theorem sum_slot_eq_of_isWeighting {w w' : T.Simplex 3 → Fin 4 → Fin 4 → ℕ}
    (hw : IsWeighting T w) (hw' : IsWeighting T w') (c : Finset (Fin T.numVertices)) :
    (∑ p : Slot T, if slotEdge p = c then w p.1 p.2.1.1 p.2.1.2 else 0) =
      ∑ p : Slot T, if slotEdge p = c then w' p.1 p.2.1.1 p.2.1.2 else 0 := by
  classical
  by_cases hc : ∃ p : Slot T, slotEdge p = c
  · obtain ⟨p, rfl⟩ := hc
    have hsub : slotEdge p ⊆ p.1.1 := Finset.insert_subset_iff.2
      ⟨Finset.orderEmbOfFin_mem _ _ _,
        Finset.singleton_subset_iff.2 (Finset.orderEmbOfFin_mem _ _ _)⟩
    let e : T.Simplex 1 := ⟨slotEdge p, T.down_closed _ p.1.2.1 _ hsub
      (Finset.insert_nonempty _ _), Finset.card_pair fun h =>
        p.2.2.ne (p.1.vertex.injective h)⟩
    rw [sum_slot_eq, sum_slot_eq]
    exact (hw e).trans (hw' e).symm
  · push Not at hc
    simp [hc]

end Weighting

section Main

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [BraidedCategory C]
  [RigidCategory C] [MonoidalPreadditive C] {k : Type v} [Field k] [Linear k C]
  [MonoidalLinear k C] [IsAlgClosed k] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  {S S' : DecoratedSurface C} {V : BordismB S.surface S'.surface}

/-- **Any two weightings give one map**: where the weights of the edges sit does not matter. -/
theorem isGraphMap_datumData_of_isWeighting (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D)
    (A : SpecialOrbifoldDatum k θ) (T : TriangulationB V.carrier) (ε : T.Simplex 3 → ℤˣ)
    (hε : singularChainBoundary V.carrier 3 (T.signedChain ε) ∈
      singularChainsIn V.carrier ((𝓡∂ 3).boundary V.carrier) 2)
    {w w' : T.Simplex 3 → Fin 4 → Fin 4 → ℕ} (hw : IsWeighting T w) (hw' : IsWeighting T w')
    {n : ℤ} {m : Z.obj S ⟶ Z.obj S'}
    (h : (datumData A (ofTriangulation T ε hε) (w ∘ (Fintype.equivFin _).symm)).IsGraphMap
      Z.map n m) :
    (datumData A (ofTriangulation T ε hε) (w' ∘ (Fintype.equivFin _).symm)).IsGraphMap
      Z.map n m := by
  classical
  let P : (Slot T → ℕ) → Prop := fun U => (datumData A (ofTriangulation T ε hε)
    (exponentsOf U ∘ (Fintype.equivFin _).symm)).IsGraphMap Z.map n m
  let num : (T.Simplex 3 → Fin 4 → Fin 4 → ℕ) → Slot T → ℕ := fun u p => u p.1 p.2.1.1 p.2.1.2
  have read : ∀ u : T.Simplex 3 → Fin 4 → Fin 4 → ℕ,
      datumData A (ofTriangulation T ε hε) (exponentsOf (num u) ∘ (Fintype.equivFin _).symm) =
        datumData A (ofTriangulation T ε hε) (u ∘ (Fintype.equivFin _).symm) := fun u =>
    congrArg (constData A.T) <| funext fun t =>
      datumCoupon_congr A _ fun x y hxy => by simp [num, exponentsOf, hxy, Function.comp]
  suffices hmove : ∀ (U : Slot T → ℕ) (p p' : Slot T), slotEdge p = slotEdge p' →
      (P (U + Pi.single p 1) ↔ P (U + Pi.single p' 1)) by
    have hiff := iff_of_fibre_sum_eq slotEdge P hmove (num w) (num w')
      (sum_slot_eq_of_isWeighting hw hw')
    have h' : P (num w') := hiff.1 (by show DualData.IsGraphMap _ _ n m; rwa [read])
    simp only [P] at h'
    rwa [read] at h'
  intro U p p' hpp'
  have hsub : ∀ q : Slot T, slotEdge q ⊆ q.1.1 := fun q => Finset.insert_subset_iff.2
    ⟨Finset.orderEmbOfFin_mem _ _ _,
      Finset.singleton_subset_iff.2 (Finset.orderEmbOfFin_mem _ _ _)⟩
  have h2 : (slotEdge p).card = 2 :=
    Finset.card_pair fun h => p.2.2.ne (p.1.vertex.injective h)
  have hf : slotEdge p ∈ T.faces :=
    T.down_closed _ p.1.2.1 _ (hsub p) (Finset.insert_nonempty _ _)
  -- a tetrahedron has one slot at an edge
  have uniq : ∀ q q' : Slot T, q.1 = q'.1 → slotEdge q = slotEdge q' → q = q' := by
    rintro ⟨s, ⟨x, y⟩, hxy⟩ ⟨s', ⟨x', y'⟩, hxy'⟩ rfl he
    exact congrArg (Prod.mk s) (Subtype.ext (eq_of_pair_eq (s := s.vertex) hxy hxy' he))
  suffices hpath : ∀ u, Relation.ReflTransGen (fun u u' : T.Simplex 3 =>
      ∃ i i', partner T (u, i) = some (u', i') ∧ slotEdge p ⊆ (u.face i).1) p.1 u →
      ∀ q : Slot T, q.1 = u → slotEdge q = slotEdge p →
        (P (U + Pi.single p 1) ↔ P (U + Pi.single q 1)) from
    hpath _ (T.reflTransGen_partner_edge hf h2 (hsub p) (hpp' ▸ hsub p')) p' rfl hpp'.symm
  intro u hu
  induction hu with
  | refl => exact fun q hq he => by rw [uniq q p hq he]
  | @tail v u _ hstep ih =>
    intro q hq he
    obtain ⟨i, i', hp, hsubf⟩ := hstep
    obtain ⟨hne, hface⟩ := (partner_eq_some_iff T _ _).1 hp
    -- the edge in the numbers of the vertices of the common triangle
    have hpos : ∀ r : Fin T.numVertices, r ∈ (v.face i).1 → ∃ l, (v.face i).vertex l = r := by
      intro r hr
      have : r ∈ Set.range ((v.face i).1.orderEmbOfFin (v.face i).2.2) := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_coe.2 hr
      exact this
    have hpair : slotEdge p = {q.1.vertex q.2.1.1, q.1.vertex q.2.1.2} := he.symm
    obtain ⟨l₁, hl₁⟩ := hpos _ (hsubf (hpair ▸ Finset.mem_insert_self _ _))
    obtain ⟨l₂, hl₂⟩ := hpos _
      (hsubf (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hlt : l₁ < l₂ := (v.face i).vertex.strictMono.lt_iff_lt.1 (by
      rw [hl₁, hl₂]
      exact q.1.vertex.strictMono q.2.2)
    obtain ⟨a, ha₁, ha₂⟩ : ∃ a : Fin 3, ![0, 1, 0] a = l₁ ∧ ![2, 2, 1] a = l₂ := by
      clear * - hlt
      revert hlt l₁ l₂
      decide
    let qv : Slot T := (v, ⟨(i.succAbove l₁, i.succAbove l₂),
      Fin.strictMono_succAbove i hlt⟩)
    let qu : Slot T := (u, ⟨(i'.succAbove l₁, i'.succAbove l₂),
      Fin.strictMono_succAbove i' hlt⟩)
    have hqv : slotEdge qv = slotEdge p := by
      rw [hpair, ← hl₁, ← hl₂, v.vertex_face, v.vertex_face]
      rfl
    have hqu : q = qu := uniq q qu hq (by
      rw [he, ← hqv]
      simp only [slotEdge, qv, qu, ← TriangulationB.Simplex.vertex_face]
      rw [show u.face i' = v.face i from hface])
    rw [ih qv rfl hqv, hqu]
    refine isGraphMap_datumData_slide hθ hD Z A T ε hε hp a 1
      (w := exponentsOf U) ?_ ?_
    · rw [exponentsOf_add_single, faceEdgeExponent_eq, ha₁, ha₂]
    · rw [exponentsOf_add_single, faceEdgeExponent_eq, ha₁, ha₂]

/-- **Weightings do not change the map.** -/
theorem isWeightFree (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D)
    (A : SpecialOrbifoldDatum k θ) : IsWeightFree A Z :=
  fun _ _ _ T ε hε _ _ hw hw' _ _ h =>
    isGraphMap_datumData_of_isWeighting hθ hD Z A T ε hε.2.1 hw hw' h

end Main

end FieldTheoryResults.Orbifold

end
