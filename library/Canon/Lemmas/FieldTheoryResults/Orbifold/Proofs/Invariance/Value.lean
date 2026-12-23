/-
The set of values of the state sum on a triangulation.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.GraphMap
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.TriangulationValue
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.PlacementRelation
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.System

/-!
# The values of a triangulation

A triangulation with signs and exponents that add up to the weights of its edges has the map of
its coloured system times the weights `φ` of its vertices as a value.  Weightings exist; when
they do not change the map there is at most one value, and a homeomorphism that fixes the
boundary keeps it.

## Main definitions

* `FieldTheoryResults.Orbifold.weightedData D T ε hε w`: the coloured system of exponents.
* `FieldTheoryResults.Orbifold.vertexFactor D T`: the product of the weights of the vertices.
* `FieldTheoryResults.Orbifold.IsWeightFree D Z`: weightings do not change the map.
* `FieldTheoryResults.Orbifold.stateSet D Z V n T ε`: the values.

## Main results

* `FieldTheoryResults.Orbifold.exists_isWeighting`: weightings exist.
* `FieldTheoryResults.Orbifold.stateSet_subsingleton`: there is at most one value.
* `FieldTheoryResults.Orbifold.stateSet_homeomorph`: homeomorphisms that fix the boundary keep it.
-/

open Function Set Finset AbstractSimplicialComplex
open CategoryTheory MonoidalCategory DefectTQFT TensorCat DGGPR
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold

/-! ### Shares of the edges -/

section Shares

variable {W : Type} [TopologicalSpace W] {T : TriangulationB W}
  (w : T.Simplex 3 → Fin 4 → Fin 4 → ℕ)

/-- A pair of places in increasing order is known from the set of its vertices. -/
theorem eq_of_pair_eq {n : ℕ} {s : Fin n ↪o Fin T.numVertices} {x y : Fin n × Fin n}
    (hx : x.1 < x.2) (hy : y.1 < y.2)
    (h : ({s x.1, s x.2} : Finset (Fin T.numVertices)) = {s y.1, s y.2}) : x = y := by
  have h1 : s x.1 ∈ ({s y.1, s y.2} : Finset (Fin T.numVertices)) := h ▸ Finset.mem_insert_self _ _
  have h2 : s x.2 ∈ ({s y.1, s y.2} : Finset (Fin T.numVertices)) :=
    h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton, s.injective.eq_iff] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd (h1.trans h2.symm) hx.ne
  · exact Prod.ext h1 h2
  · exact absurd (h1 ▸ h2 ▸ hx : y.2 < y.1) hy.not_gt
  · exact absurd (h1.trans h2.symm) hx.ne

/-- The share of an edge at a tetrahedron is the exponent at its two places. -/
theorem edgeShare_pair (s : T.Simplex 3) {a b : Fin 4} (hab : a < b) :
    edgeShare T w {s.vertex a, s.vertex b} s = w s a b := by
  refine (Finset.sum_eq_single (a, b) ?_ fun h => absurd (Finset.mem_univ _) h).trans
    (if_pos ⟨hab, rfl⟩)
  exact fun x _ hne => if_neg fun h =>
    hne (eq_of_pair_eq (s := s.vertex) (x := x) (y := (a, b)) h.1 hab h.2)

/-- An edge has no share at a tetrahedron that does not contain it. -/
theorem edgeShare_eq_zero {e : Finset (Fin T.numVertices)} {s : T.Simplex 3} (h : ¬e ⊆ s.1) :
    edgeShare T w e s = 0 :=
  Finset.sum_eq_zero fun (x : Fin 4 × Fin 4) _ => if_neg fun (hx : x.1 < x.2 ∧
    ({s.vertex x.1, s.vertex x.2} : Finset (Fin T.numVertices)) = e) => h (hx.2 ▸ Finset.insert_subset
    (Finset.orderEmbOfFin_mem s.1 s.2.2 _)
    (Finset.singleton_subset_iff.2 (Finset.orderEmbOfFin_mem s.1 s.2.2 _)))

/-- The places of an edge of a tetrahedron. -/
theorem exists_pair_of_subset {s : T.Simplex 3} {e : Finset (Fin T.numVertices)}
    (hs : e ⊆ s.1) (he : e.card = 2) :
    ∃ a b : Fin 4, a < b ∧ ({s.vertex a, s.vertex b} : Finset (Fin T.numVertices)) = e := by
  have hmem : ∀ x ∈ e, ∃ a, s.vertex a = x := fun x hx => by
    have : x ∈ Set.range (s.1.orderEmbOfFin s.2.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact hs hx
    exact this
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 he
  obtain ⟨a, rfl⟩ := hmem x (Finset.mem_insert_self _ _)
  obtain ⟨b, rfl⟩ := hmem y (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rcases lt_trichotomy a b with h | rfl | h
  · exact ⟨a, b, h, rfl⟩
  · exact absurd rfl hxy
  · exact ⟨b, a, h, Finset.pair_comm _ _⟩

end Shares

/-! ### Weightings exist -/

section Exists

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] {T : TriangulationB M} {ε : T.Simplex 3 → ℤˣ}

/-- Every edge of a triangulation with signs of a relative cycle lies in a tetrahedron. -/
theorem exists_tetrahedron_of_edge
    (hε : AlgebraicTopology.singularChainBoundary M 3 (T.signedChain ε) ∈
      AlgebraicTopology.singularChainsIn M ((𝓡∂ 3).boundary M) 2) (e : T.Simplex 1) :
    ∃ s : T.Simplex 3, e.1 ⊆ s.1 := by
  let c : stdSimplex ℝ (Fin 2) := ⟨fun _ => 1 / 2, fun _ => by norm_num, by simp⟩
  obtain ⟨t, y, hy⟩ := (TetraSystem.ofTriangulation T ε hε).cell_surjective (e.toSingular c)
  set s := (Fintype.equivFin (T.Simplex 3)).symm t
  refine ⟨s, fun v hv => by_contra fun hn => ?_⟩
  have hc : ∀ v, (stdSimplex.map e.vertex c : Fin T.numVertices → ℝ) v =
      (stdSimplex.map s.vertex y : Fin T.numVertices → ℝ) v := fun v => (congrArg
    (fun z : T.complex.stdRealization => (z : Fin T.numVertices → ℝ) v)
      (T.toHomeomorph.injective hy)).symm
  obtain ⟨i, rfl⟩ : ∃ i, e.vertex i = v := by
    have : v ∈ Set.range (e.1.orderEmbOfFin e.2.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact hv
    exact this
  have h := hc (e.vertex i)
  rw [TriangulationB.Simplex.map_apply_vertex, s.map_apply_of_notMem y hn] at h
  exact (show (1 : ℝ) / 2 ≠ 0 by norm_num) h

/-- **Weightings exist**: give the weight of every edge to one tetrahedron around it. -/
theorem exists_isWeighting
    (hε : AlgebraicTopology.singularChainBoundary M 3 (T.signedChain ε) ∈
      AlgebraicTopology.singularChainsIn M ((𝓡∂ 3).boundary M) 2) :
    ∃ w, IsWeighting T w := by
  classical
  have hex := fun e : T.Simplex 1 => exists_tetrahedron_of_edge (T := T) (ε := ε) hε e
  choose owner ho using hex
  let w : T.Simplex 3 → Fin 4 → Fin 4 → ℕ := fun s a b =>
    if h : a < b then (if owner (s.edge a b h) = s then boundaryWeight T (s.edge a b h).1 else 0)
    else 0
  refine ⟨w, fun e => ?_⟩
  obtain ⟨a, b, hab, he⟩ := exists_pair_of_subset (ho e) e.2.2
  have key : (owner e).edge a b hab = e := Subtype.ext he
  rw [Finset.sum_eq_single (owner e) (fun s _ hne => ?_) fun h => absurd (Finset.mem_univ _) h]
  · rw [← he, edgeShare_pair w _ hab]
    simp only [w, dif_pos hab, key, if_true, he]
  · by_cases hs : e.1 ⊆ s.1
    · obtain ⟨a', b', hab', he'⟩ := exists_pair_of_subset hs e.2.2
      have key' : s.edge a' b' hab' = e := Subtype.ext he'
      rw [← he', edgeShare_pair w _ hab']
      simp only [w, dif_pos hab', key', if_neg hne.symm]
    · exact edgeShare_eq_zero w hs

end Exists

/-! ### Homeomorphisms and smooth ends -/

section Ends

open Filter
open scoped Topology

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {S S' : DecoratedSurface C}
  {V : BordismB S.surface S'.surface}
  {R : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

/-- Homeomorphisms that fix the boundary keep smooth, matching ends. -/
theorem hasSmoothEnds_map_iff (d : R.DualData C) (e : V.carrier ≃ₜ V.carrier)
    (hB : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier)
    (hfix : ∀ x ∈ (𝓡∂ (2 + 1)).boundary V.carrier, e x = x) :
    HasSmoothEnds (d.map e hB) ↔ HasSmoothEnds d := by
  have key : ∀ a, R.mate a = none → (fun z : ℝ × ℝ => (R.map e hB).chart a.1
      (TetraSystem.inward a.2 z.1 z.2 0)) =ᶠ[𝓝 0]
        fun z => R.chart a.1 (TetraSystem.inward a.2 z.1 z.2 0) := by
    intro a ha
    have hz : Tendsto (fun z : ℝ × ℝ => (z.1, z.2, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [hz.eventually (Metric.ball_mem_nhds (0 : ℝ × ℝ × ℝ)
      (show (0 : ℝ) < 1 / 12 by norm_num))] with z hw
    rw [TetraSystem.chart_map]
    refine hfix _ ((R.chart_mem_iff ?_).2 ⟨a.2, ?_, ha⟩)
    · have := TetraSystem.faceDiffeo_mem_openStar a.2 hw le_rfl
      rwa [TetraSystem.faceDiffeo_apply] at this
    · have := TetraSystem.bary_faceDiffeo_self a.2 (z.1, z.2, (0 : ℝ))
      rw [TetraSystem.faceDiffeo_apply] at this
      simpa using this
  constructor
  · refine fun H => ⟨fun a ha => ?_, H.marksMatch.of_germs
      (fun b hb => ⟨b, hb, rfl, rfl, key b hb⟩) fun a ha => ⟨a, ha, key a ha⟩⟩
    exact (H.free_smooth a ha).imp
      (fun ⟨g, h₁, h₂, h₃⟩ => ⟨g, h₁, h₂, (key a ha).symm.trans h₃⟩)
      fun ⟨g, h₁, h₂, h₃⟩ => ⟨g, h₁, h₂, (key a ha).symm.trans h₃⟩
  · refine fun H => ⟨fun a ha => ?_, H.marksMatch.of_germs
      (fun b hb => ⟨b, hb, rfl, rfl, (key b hb).symm⟩) fun a ha => ⟨a, ha, (key a ha).symm⟩⟩
    exact (H.free_smooth a ha).imp
      (fun ⟨g, h₁, h₂, h₃⟩ => ⟨g, h₁, h₂, (key a ha).trans h₃⟩)
      fun ⟨g, h₁, h₂, h₃⟩ => ⟨g, h₁, h₂, (key a ha).trans h₃⟩

end Ends

/-! ### The values -/

section Value

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} (D : SpecialOrbifoldDatum k θ)

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] in
/-- Two colourings of the tetrahedra with one colour of faces have smooth ends together. -/
theorem HasSmoothEnds.constData_congr {S S' : DecoratedSurface C}
    {V : BordismB S.surface S'.surface}
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} {X : C}
    {f g : Fin T.card → (X ⊗ X ⟶ X ⊗ X)} (h : HasSmoothEnds (constData (T := T) X f)) :
    HasSmoothEnds (constData (T := T) X g) :=
  ⟨h.free_smooth, h.marksMatch.free, h.marksMatch.bottom, h.marksMatch.top⟩

/-- The coloured system of a triangulation with exponents at the edges of its tetrahedra. -/
abbrev weightedData {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] (T : TriangulationB M) (ε : T.Simplex 3 → ℤˣ)
    (hε : AlgebraicTopology.singularChainBoundary M 3 (T.signedChain ε) ∈
      AlgebraicTopology.singularChainsIn M ((𝓡∂ 3).boundary M) 2)
    (w : T.Simplex 3 → Fin 4 → Fin 4 → ℕ) : (TetraSystem.ofTriangulation T ε hε).DualData C :=
  datumData D _ fun t => w ((Fintype.equivFin (T.Simplex 3)).symm t)

/-- The weights `φ` of the vertices: `φ²` inside and `φ` on the boundary. -/
def vertexFactor {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]
    (T : TriangulationB M) : k :=
  ((D.phi ^ ∑ v, boundaryWeight T {v} : kˣ) : k)

variable (Z : RTTheory k θ r)

/-- **Weightings do not change the map** of the coloured system of a triangulation. -/
def IsWeightFree : Prop :=
  ∀ ⦃S S' : DecoratedSurface C⦄ (V : BordismB S.surface S'.surface) (T : TriangulationB V.carrier)
    (ε : T.Simplex 3 → ℤˣ) (hε : Manifold.IsFundamentalCycle V.orientation (T.signedChain ε))
    (w w' : T.Simplex 3 → Fin 4 → Fin 4 → ℕ), IsWeighting T w → IsWeighting T w' →
    ∀ (n : ℤ) (f : Z.obj S ⟶ Z.obj S'),
      (weightedData D T ε hε.2.1 w).IsGraphMap Z.map n f →
        (weightedData D T ε hε.2.1 w').IsGraphMap Z.map n f

variable {S S' : DecoratedSurface C} (V : BordismB S.surface S'.surface) (n : ℤ)

/-- **The values of a triangulation with signs**: the maps of its coloured systems of weightings
times the weights of its vertices.  The degrees are not read. -/
def stateSet (T : TriangulationB V.carrier) (ε : T.Simplex 3 → ℤˣ)
    (_ : Fin T.numVertices → Fin T.numVertices → PUnit.{1}) : Set (Z.obj S ⟶ Z.obj S') :=
  {f | ∃ (hε : Manifold.IsFundamentalCycle V.orientation (T.signedChain ε))
    (w : T.Simplex 3 → Fin 4 → Fin 4 → ℕ), IsWeighting T w ∧
      HasSmoothEnds (weightedData D T ε hε.2.1 w) ∧
        ∃ g, (weightedData D T ε hε.2.1 w).IsGraphMap Z.map n g ∧ f = vertexFactor D T • g}

variable {D Z V n} {T : TriangulationB V.carrier} {ε : T.Simplex 3 → ℤˣ}
  {h : Fin T.numVertices → Fin T.numVertices → PUnit.{1}}

/-- **A triangulation has at most one value.** -/
theorem stateSet_subsingleton (hfree : IsWeightFree D Z) :
    (stateSet D Z V n T ε h).Subsingleton := by
  rintro _ ⟨hε, w, hw, -, g, hg, rfl⟩ _ ⟨_, w', hw', -, g', hg', rfl⟩
  rw [(hfree V T ε hε w w' hw hw' n g hg).eq Z.isGraphTQFT.1 hg']

/-- Homeomorphisms that fix the boundary keep the weights. -/
theorem boundaryWeight_ofHomeomorph {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] (T : TriangulationB M) (e : M ≃ₜ M)
    (hfix : ∀ x ∈ (𝓡∂ (2 + 1)).boundary M, e x = x) (E : Finset (Fin T.numVertices)) :
    boundaryWeight (TriangulationB.ofHomeomorph T.complex (T.toHomeomorph.trans e)) E =
      boundaryWeight T E := by
  have key : ∀ x, e x ∈ (𝓡∂ (2 + 1)).boundary M ↔ x ∈ (𝓡∂ (2 + 1)).boundary M := fun x =>
    ⟨fun h => by rwa [e.injective (hfix _ h)] at h, fun h => (hfix x h).symm ▸ h⟩
  classical
  refine if_congr (forall₂_congr fun z _ => ?_) rfl rfl
  exact key (T.toHomeomorph z)

/-- **Homeomorphisms that fix the boundary keep the values.** -/
theorem stateSet_homeomorph (e : V.carrier ≃ₜ V.carrier)
    (hfix : ∀ x ∈ (𝓡∂ (2 + 1)).boundary V.carrier, e x = x)
    (hε : Manifold.IsFundamentalCycle V.orientation (T.signedChain ε))
    (hε' : Manifold.IsFundamentalCycle V.orientation
      ((TriangulationB.ofHomeomorph T.complex (T.toHomeomorph.trans e)).signedChain ε)) :
    stateSet D Z V n (TriangulationB.ofHomeomorph T.complex (T.toHomeomorph.trans e)) ε h =
      stateSet D Z V n T ε h := by
  have hB : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier :=
    (image_congr hfix).trans (image_id' _)
  have hin : ∀ y, e (V.inEnd y) = V.inEnd y := fun y => hfix _ (BordismB.inEnd_mem_boundary V y)
  have hout : ∀ y, e (V.outEnd y) = V.outEnd y := fun y =>
    hfix _ (BordismB.outEnd_mem_boundary V y)
  have hvert : vertexFactor D (TriangulationB.ofHomeomorph T.complex (T.toHomeomorph.trans e)) =
      vertexFactor D T := by
    refine congrArg (fun m : ℕ => ((D.phi ^ m : kˣ) : k)) ?_
    exact Finset.sum_congr rfl fun v _ => boundaryWeight_ofHomeomorph T e hfix {v}
  have hw : ∀ w, IsWeighting (TriangulationB.ofHomeomorph T.complex (T.toHomeomorph.trans e)) w ↔
      IsWeighting T w := fun w => forall_congr' fun E => by
    rw [boundaryWeight_ofHomeomorph T e hfix E.1]
    rfl
  ext f
  constructor
  · rintro ⟨hc, w, hwe, hd, g, hg, rfl⟩
    exact ⟨hε, w, (hw w).1 hwe,
      (hasSmoothEnds_map_iff (weightedData D T ε hε.2.1 w) e hB hfix).1 hd, g,
      (TetraSystem.DualData.isGraphMap_map_iff (d := weightedData D T ε hε.2.1 w)
        e hB hin hout g).1 hg, by rw [hvert]⟩
  · rintro ⟨hc, w, hwe, hd, g, hg, rfl⟩
    exact ⟨hε', w, (hw w).2 hwe,
      (hasSmoothEnds_map_iff (weightedData D T ε hc.2.1 w) e hB hfix).2 hd, g,
      (TetraSystem.DualData.isGraphMap_map_iff (d := weightedData D T ε hc.2.1 w)
        e hB hin hout g).2 hg, by rw [hvert]⟩

end Value

end FieldTheoryResults.Orbifold

end
