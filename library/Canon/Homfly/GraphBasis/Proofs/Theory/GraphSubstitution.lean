/-
Surgery presentations, recolourings in a cube and the Reshetikhin–Turaev invariant of graphs.
-/
import Canon.Bridge.Proofs.CGP.Graph.Recolour
import Canon.Bridge.Proofs.CGP.PresentationExistence
import Canon.DGGPR.Proofs.Local.PresentedExpression
import Canon.Lemmas.RibbonGraph.Surface.Locality.CubePicture
import Canon.Lemmas.SkeinStructure.Interface.IsGraphInvariant

/-!
# Presentations and the graph invariant

The value of a surgery presentation, with any expressions for its colourings, is an invariant of
the presented graph, and every graph has one.  Pictures in a cube off the link stay pictures when
each component of the link gets a colour of its own, which is how substitution reads them.

## Main results

* `SkeinStructure.GraphBasis.isCubePicture_recolourAnnuli_each`: recoloured pictures.
* `SkeinStructure.GraphBasis.isGraphInvariant_of_presentation`: the value of a presentation.
* `SkeinStructure.GraphBasis.exists_isGraphInvariant`: every graph has an invariant.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB TensorCat DGGPR Metric
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace SkeinStructure.GraphBasis

section Recolour

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Recolouring annuli off a cube, each with its own colour, keeps pictures in the cube. -/
theorem isCubePicture_recolourAnnuli_each {m n : ℕ} {ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ}
    {F : Fin m → Figure C} {G : Fin m → Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (κ : ∀ a, Fin n → Fin (G a).graph.ribbons) (hκ : ∀ a, Function.Injective (κ a))
    (hann : ∀ a j, (G a).graph.annular (κ a j) = true) (V : Fin n → C)
    (h : SurfaceDiagram.IsCubePicture ε F fun a => (G a).toSurface)
    (hoff : ∀ a j, ∀ s ∈ Icc (0 : ℝ) 1,
      ((((G a).strand (κ a j) s).1, ((G a).strand (κ a j) s).2.1),
        ((G a).strand (κ a j) s).2.2) ∉ ε '' Icc 0 1)
    (hsame : ∀ a a' j, (G a).strand (κ a j) '' Icc 0 1 = (G a').strand (κ a' j) '' Icc 0 1) :
    SurfaceDiagram.IsCubePicture ε F
      fun a => ((G a).recolourAnnuli (hann a) V).toSurface := by
  let P : Fin m → Fin n → Set ((ℝ × ℝ) × ℝ) := fun a j =>
    surfacePt '' ((G a).strand (κ a j) '' Icc 0 1)
  have hP : ∀ a a' j, P a j = P a' j := fun a a' j => congrArg (surfacePt '' ·) (hsame a a' j)
  have hPoff : ∀ a j, ∀ p ∈ P a j, p ∉ ε '' Icc 0 1 := by
    rintro a j _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact hoff a j s hs
  have hmem : ∀ (T : Figure C) z, z ∈ T.toSurface.1 ↔
      ((z.1.1.1, z.1.1.2, z.1.2), z.2) ∈ T.1 := fun T z =>
    ⟨by rintro ⟨w, hw, rfl⟩; exact hw, fun hz => ⟨_, hz, rfl⟩⟩
  have hPiff : ∀ a j (z : (ℝ × ℝ) × ℝ), z ∈ P a j ↔
      ∃ s ∈ Icc (0 : ℝ) 1, (z.1.1, z.1.2, z.2) = (G a).strand (κ a j) s := by
    intro a j z
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨s, hs, rfl⟩
    · rintro ⟨s, hs, e⟩
      exact ⟨_, ⟨s, hs, rfl⟩, e ▸ rfl⟩
  have h₂ : ∀ a, ((G a).recolourAnnuli (hann a) V).toSurface.figure.2 =
      (G a).toSurface.figure.2 := fun a => by
    rw [Diagram.figure_toSurface, Diagram.figure_toSurface, Figure.toSurface, Figure.toSurface,
      ((G a).figure_recolourAnnuli (hκ a) (hann a) V).1]
  have h₁ : ∀ a z, z ∈ ((G a).recolourAnnuli (hann a) V).toSurface.figure.1 ↔
      ∃ X : C, (z.1, z.2.1, z.2.2.1, X) ∈ (G a).toSurface.figure.1 ∧
        ((∀ j, z.1 ∉ P a j) ∧ z.2.2.2 = X ∨ ∃ j, z.1 ∈ P a j ∧ z.2.2.2 = V j) := by
    intro a z
    simp only [Diagram.figure_toSurface, hmem,
      ((G a).figure_recolourAnnuli (hκ a) (hann a) V).2, hPiff, not_exists, not_and,
      mem_ofPred_eq]
    constructor <;> rintro ⟨X, hX, ⟨hne, hc⟩ | ⟨j, h⟩⟩
    · exact ⟨X, hX, Or.inl ⟨hne, hc⟩⟩
    · obtain ⟨s, hs, hp, hc⟩ := h
      exact ⟨X, hX, Or.inr ⟨j, ⟨s, hs, hp⟩, hc⟩⟩
    · exact ⟨X, hX, Or.inl ⟨hne, hc⟩⟩
    · obtain ⟨⟨s, hs, hp⟩, hc⟩ := h
      exact ⟨X, hX, Or.inr ⟨j, s, hs, hp, hc⟩⟩
  refine ⟨h.cube, fun a => Prod.ext ?_ ?_, fun a a' => Prod.ext ?_ ?_⟩
  · refine Eq.trans (Set.ext fun z => ?_) (congrArg Prod.fst (h.inside_eq a))
    constructor
    · rintro ⟨hz, hi⟩
      obtain ⟨X, hX, ⟨-, rfl⟩ | ⟨j, hj, -⟩⟩ := (h₁ a z).1 hz
      · exact ⟨hX, hi⟩
      · exact absurd hi (hPoff a j _ hj)
    · rintro ⟨hz, hi⟩
      exact ⟨(h₁ a z).2 ⟨z.2.2.2, hz, Or.inl ⟨fun j hj => hPoff a j _ hj hi, rfl⟩⟩, hi⟩
  · refine Eq.trans (Set.ext fun w => ?_) (congrArg Prod.snd (h.inside_eq a))
    exact and_congr_left' (Set.ext_iff.1 (h₂ a) w)
  · suffices H : ∀ b b', ∀ z, z ∈ ((G b).recolourAnnuli (hann b) V).toSurface.figure.1 →
        z.1 ∉ ε '' Icc 0 1 → z ∈ ((G b').recolourAnnuli (hann b') V).toSurface.figure.1 from
      Set.ext fun z => ⟨fun hz => ⟨H a a' z hz.1 hz.2, hz.2⟩,
        fun hz => ⟨H a' a z hz.1 hz.2, hz.2⟩⟩
    intro b b' z hz ho
    obtain ⟨X, hX, hc⟩ := (h₁ b z).1 hz
    refine (h₁ b' z).2 ⟨X, ((Set.ext_iff.1 (congrArg Prod.fst (h.outside_eq b b')) _).1
      ⟨hX, ho⟩).1, ?_⟩
    simpa only [hP b' b] using hc
  · refine Set.ext fun w => ?_
    refine Iff.trans (and_congr_left' (Set.ext_iff.1 (h₂ a) w)) ?_
    exact (Set.ext_iff.1 (congrArg Prod.snd (h.outside_eq a a')) w).trans
      (and_congr_left' (Set.ext_iff.1 (h₂ a') w)).symm

end Recolour

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- The value of a surgery presentation, with any expressions for its colourings, is an
invariant of the graph. -/
theorem isGraphInvariant_of_presentation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
    (hmod : IsModular k θ) (hS : ∀ X : C, Simple X → IsSimpleObject k X)
    (hD : D ^ 2 = premodularDim k θ) [Fintype (TensorCat.SimpleClass C)] {T : InManifold C o}
    {m : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {Tb : Knot.Tube L}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin m → Fin Λ.graph.ribbons}
    (hP : CGP.IsSurgeryPresentation Tb φ Λ κ T)
    (G : (Fin m → TensorCat.SimpleClass C) →
      RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (hG : ∀ col, (Λ.recolourAnnuli (fun j => (hP.2.2.1 j).1) fun j => (col j).out).IsPresentedBy
      (G col)) :
    ReshetikhinTuraev.IsGraphInvariant k θ D T 0
      (ReshetikhinTuraev.surgeryFactor k θ D ((L.linkingMatrix fun j =>
          (Tb.corePair j).sphereLinkingNumber 0 1).map (Int.cast : ℤ → ℝ)).signature m *
        ∑ col, (∏ j, ribbonScalarDim k θ (col j).out) *
          endScalar k (RibbonDiagramB.eval θ (G col) : 𝟙_ C ⟶ 𝟙_ C)) :=
  IsGraphInvariant.of_presentation hmod hS hD
    (fun col => endScalar k (RibbonDiagramB.eval θ (G col) : 𝟙_ C ⟶ 𝟙_ C)) hP
    fun col => ⟨_, G col, Λ.figure_recolourAnnuli hP.2.1 (fun j => (hP.2.2.1 j).1) _, hG col,
      (endScalar_smul_id_eq hmod.1.1.unit_end _).symm⟩

variable {M : BordismB.ClosedOrientedManifold 3} [ConnectedSpace M.carrier]

/-- Every graph in a connected closed manifold has an invariant. -/
theorem exists_isGraphInvariant (hmod : IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hD : D ^ 2 = premodularDim k θ)
    (T : InManifold C M.orientation) : ∃ z, ReshetikhinTuraev.IsGraphInvariant k θ D T 0 z := by
  obtain ⟨hfin, -⟩ := hmod.2
  let _ : Fintype (TensorCat.SimpleClass C) := Fintype.ofFinite _
  obtain ⟨m, L, Tb, φ, Λ, κ, hP⟩ := CGP.exists_isSurgeryPresentation T
  choose G hG using fun col : Fin m → TensorCat.SimpleClass C =>
    (Λ.recolourAnnuli (fun j => (hP.2.2.1 j).1)
      fun j => (col j).out).exists_isPresentedBy_expression
  exact ⟨_, isGraphInvariant_of_presentation hmod hS hD hP G hG⟩

end SkeinStructure.GraphBasis

end
