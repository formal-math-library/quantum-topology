/-
The value of a triangulation with signs and degrees.
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.VertexGauge
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.SignedChain
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PlacementMaps
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.FillingData
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.GraphMap

/-!
# The value of a triangulation with degrees

A triangulation with signs that make a fundamental cycle and with flat degrees is an oriented
system with coloured dual graph.  When that graph ends at the marked points, its map, divided by
the product of the dimensions of the colours of the edges, is the value of the triangulation; it is
kept as a set with at most one element, empty when there is no value.

## Main definitions

* `DefectTQFT.SurgeryHQFT.triangulationLabelling`: the labelling of flat degrees.
* `DefectTQFT.SurgeryHQFT.edgeProduct`: the product over the edges.
* `DefectTQFT.SurgeryHQFT.IsValueData`: systems with differentiable, matching free faces.
* `DefectTQFT.SurgeryHQFT.triangulationValue`: the value.

## Main results

* `DefectTQFT.SurgeryHQFT.triangulationValue_subsingleton`: at most one element.
* `DefectTQFT.SurgeryHQFT.triangulationValue_homeomorph`: homeomorphisms that fix the boundary
  keep it.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Filter Function Set
open StateSum (IsFlatOn)
open scoped Manifold ContDiff Topology

universe w w' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT

section Labelling

variable {G : Type w'} [Group G] {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M]

/-- **The labelling of a triangulation with flat degrees**: an edge from its first to its second
vertex has the degree at the reversed pair, as for fillings. -/
def triangulationLabelling (T : TriangulationB M) (ε : T.Simplex 3 → ℤˣ)
    (hε : AlgebraicTopology.singularChainBoundary M 3 (T.signedChain ε) ∈
      AlgebraicTopology.singularChainsIn M ((𝓡∂ 3).boundary M) 2)
    (h : Fin T.numVertices → Fin T.numVertices → G)
    (hh : ∀ s ∈ T.faces, IsFlatOn h (s : Set (Fin T.numVertices))) :
    Labelling G (TetraSystem.ofTriangulation T ε hε) where
  deg t a b := h (((Fintype.equivFin (T.Simplex 3)).symm t).vertex b)
    (((Fintype.equivFin (T.Simplex 3)).symm t).vertex a)
  trans t a b d _ _ := hh _ ((Fintype.equivFin (T.Simplex 3)).symm t).2.1 _
    (Finset.orderEmbOfFin_mem _ _ _) _ (Finset.orderEmbOfFin_mem _ _ _) _
    (Finset.orderEmbOfFin_mem _ _ _)
  agree a b hab i l _ := by
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hab
    have hf := ((TetraSystem.partner_eq_some_iff T _ _).1 hd).2
    have key : ∀ i, ((Fintype.equivFin (T.Simplex 3)).symm a.1).vertex (a.2.succAbove i) =
        d.1.vertex (d.2.succAbove i) := fun i => by
      rw [← d.1.vertex_face d.2 i, hf]
      exact (((Fintype.equivFin (T.Simplex 3)).symm a.1).vertex_face a.2 i).symm
    simp only [Equiv.symm_apply_apply]
    rw [key, key]

end Labelling

/-- The product over the edges of the quantity `d` at their degrees. -/
def edgeProduct {G : Type w'} {M : Type*} [TopologicalSpace M] {k : Type w} [CommMonoid k] (d : G → k)
    (T : TriangulationB M) (h : Fin T.numVertices → Fin T.numVertices → G) : k :=
  ∏ e : T.Simplex 1, d (h (e.vertex 1) (e.vertex 0))

variable {G : Type w'} [Group G] {A : Type u} [Category.{v} A] [Preadditive A]
  [MonoidalCategory A] [MonoidalPreadditive A] [RightRigidCategory A] [PivotalCategoryB A]
  {γ : Grading G A} [RightRigidCategory (γ.component 1).FullSubcategory]
  (c : ∀ g, (γ.component g).FullSubcategory) (N : NeutralBraiding A)
  (hN : ∀ {Y : A}, γ.component 1 Y → N.mem Y)
  {S S' : DecoratedSurface (γ.component 1).FullSubcategory}
  (V : BordismB S.surface S'.surface) {k : Type w} [Field k]

/-- A coloured system has the data of a value when its free faces are continuously differentiable
in the ends near their barycentres and the marked points match. -/
structure IsValueData {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
    (d : T.DualData (γ.component 1).FullSubcategory) : Prop where
  /-- The free faces are differentiable. -/
  free_smooth : ∀ a, T.mate a = none →
    (∃ g₀ : ℝ × ℝ → S.surface.carrier, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 g₀ 0 ∧
      Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ 0) ∧ ∀ᶠ z : ℝ × ℝ in 𝓝 0,
        T.chart a.1 (TetraSystem.inward a.2 z.1 z.2 0) = V.inEnd (g₀ z)) ∨
    ∃ g₀ : ℝ × ℝ → S'.surface.carrier, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 g₀ 0 ∧
      Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ 0) ∧ ∀ᶠ z : ℝ × ℝ in 𝓝 0,
        T.chart a.1 (TetraSystem.inward a.2 z.1 z.2 0) = V.outEnd (g₀ z)
  /-- The marked points match. -/
  marksMatch : d.MarksMatch

/-- The dimension of the colour of a degree. -/
def colourDim [Linear k A] (g : G) : k :=
  PivotalCategoryB.scalarDim k (c g).obj

variable {obj : DecoratedSurface (γ.component 1).FullSubcategory → ModuleCat.{w} k}
  (map : ∀ {S T : DecoratedSurface (γ.component 1).FullSubcategory},
    DecoratedCobordism S T → (obj S ⟶ obj T))

/-- **The value of a triangulation with signs and degrees**: the map of its coloured system
divided by the dimensions of the colours of its edges, as a set. -/
def triangulationValue [Linear k A] (n : ℤ) (T : TriangulationB V.carrier)
    (ε : T.Simplex 3 → ℤˣ) (h : Fin T.numVertices → Fin T.numVertices → G) :
    Set (obj S ⟶ obj S') :=
  {f | ∃ (hε : Manifold.IsFundamentalCycle V.orientation (T.signedChain ε))
    (hh : ∀ s ∈ T.faces, IsFlatOn h (s : Set _)),
      IsValueData V ((triangulationLabelling T ε hε.2.1 h hh).data c N hN) ∧
        ∃ g, ((triangulationLabelling T ε hε.2.1 h hh).data c N hN).IsGraphMap map n g ∧
          f = (edgeProduct (colourDim (k := k) c) T h)⁻¹ • g}

variable [Linear k A] {n : ℤ} {T : TriangulationB V.carrier} {ε : T.Simplex 3 → ℤˣ}
  {h : Fin T.numVertices → Fin T.numVertices → G}

/-- A triangulation has at most one value. -/
theorem triangulationValue_subsingleton {μ : ∀ S T, obj S ⊗ obj T ≅ obj (S.sum T)}
    {u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
    (hmap : IsGraphFunctor obj map μ u) :
    (triangulationValue c N hN V map n T ε h).Subsingleton := by
  rintro _ ⟨hε, hh, -, g, hg, rfl⟩ _ ⟨_, _, -, g', hg', rfl⟩
  rw [hg.eq hmap hg']

omit [MonoidalPreadditive A] [RightRigidCategory A] [PivotalCategoryB A]
  [RightRigidCategory (γ.component 1).FullSubcategory] [Linear k A] in
/-- On the boundary homeomorphisms that fix it keep the data of a value. -/
theorem isValueData_map_iff {R : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
    (d : R.DualData (γ.component 1).FullSubcategory) (e : V.carrier ≃ₜ V.carrier)
    (hB : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier)
    (hfix : ∀ x ∈ (𝓡∂ (2 + 1)).boundary V.carrier, e x = x) :
    IsValueData V (d.map e hB) ↔ IsValueData V d := by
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
  · refine fun H => ⟨fun a ha => ?_, H.marksMatch.of_germs (fun b hb => ⟨b, hb, rfl, rfl, key b hb⟩)
      fun a ha => ⟨a, ha, key a ha⟩⟩
    rcases H.free_smooth a ha with ⟨g, h₁, h₂, h₃⟩ | ⟨g, h₁, h₂, h₃⟩
    · exact Or.inl ⟨g, h₁, h₂, (key a ha).symm.trans h₃⟩
    · exact Or.inr ⟨g, h₁, h₂, (key a ha).symm.trans h₃⟩
  · refine fun H => ⟨fun a ha => ?_, H.marksMatch.of_germs
      (fun b hb => ⟨b, hb, rfl, rfl, (key b hb).symm⟩) fun a ha => ⟨a, ha, (key a ha).symm⟩⟩
    rcases H.free_smooth a ha with ⟨g, h₁, h₂, h₃⟩ | ⟨g, h₁, h₂, h₃⟩
    · exact Or.inl ⟨g, h₁, h₂, (key a ha).trans h₃⟩
    · exact Or.inr ⟨g, h₁, h₂, (key a ha).trans h₃⟩

/-- **Homeomorphisms that fix the boundary keep the value.** -/
theorem triangulationValue_homeomorph (e : V.carrier ≃ₜ V.carrier)
    (hfix : ∀ x ∈ (𝓡∂ (2 + 1)).boundary V.carrier, e x = x)
    (hε : Manifold.IsFundamentalCycle V.orientation (T.signedChain ε))
    (hε' : Manifold.IsFundamentalCycle V.orientation
      ((TriangulationB.ofHomeomorph T.complex (T.toHomeomorph.trans e)).signedChain ε)) :
    triangulationValue c N hN V map n
        (TriangulationB.ofHomeomorph T.complex (T.toHomeomorph.trans e)) ε h =
      triangulationValue c N hN V map n T ε h := by
  have hB : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier :=
    (image_congr hfix).trans (image_id' _)
  have hin : ∀ y, e (V.inEnd y) = V.inEnd y := fun y => hfix _ (BordismB.inEnd_mem_boundary V y)
  have hout : ∀ y, e (V.outEnd y) = V.outEnd y := fun y =>
    hfix _ (BordismB.outEnd_mem_boundary V y)
  ext f
  constructor
  · rintro ⟨hc, hh, hd, g, hg, rfl⟩
    exact ⟨hε, hh, (isValueData_map_iff V ((triangulationLabelling T ε hε.2.1 h hh).data c N hN) e hB hfix).1 hd, g,
      (TetraSystem.DualData.isGraphMap_map_iff (d := (triangulationLabelling T ε hε.2.1 h hh).data c N hN)
        e hB hin hout g).1 hg, rfl⟩
  · rintro ⟨hc, hh, hd, g, hg, rfl⟩
    exact ⟨hε', hh, (isValueData_map_iff V ((triangulationLabelling T ε hc.2.1 h hh).data c N hN) e hB hfix).2 hd, g,
      (TetraSystem.DualData.isGraphMap_map_iff (d := (triangulationLabelling T ε hc.2.1 h hh).data c N hN)
        e hB hin hout g).2 hg, rfl⟩

end DefectTQFT.SurgeryHQFT

end
