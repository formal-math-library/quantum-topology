/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Existence.EmbeddedBoundary
import Canon.Lemmas.HQFT.CobordismEnds
import Canon.Lemmas.HQFT.StateSum.Existence.Union
import Canon.Lemmas.HQFT.StateSum.Existence.UnionIso
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Triangulation.BoundarySigns

/-!
# Every cobordism between marked bases has a filling

The triangulations of the marked bases extend to a triangulation of the cobordism, whose
tetrahedra have signs that make a fundamental cycle; the paths of the marks are kept and any
paths are taken at the other vertices.

## Main results

* `HQFT.StateSum.exists_paths_extending`
* `HQFT.StateSum.nonempty_filling`
-/

open Function AbstractSimplicialComplex
open scoped Manifold ContDiff

universe u v'

noncomputable section

namespace HQFT.StateSum

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- A disjoint union of triangulations of class `C¹` is of class `C¹`. -/
theorem isOfClass_sum {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
    [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) ∞ N] {T₀ : TriangulationB M} {T₁ : TriangulationB N}
    (h₀ : T₀.IsOfClass (𝓡 2) 1) (h₁ : T₁.IsOfClass (𝓡 2) 1) :
    (T₀.sum T₁).IsOfClass (𝓡 2) 1 := by
  refine ⟨le_rfl, fun s hs => ?_⟩
  rcases (T₀.mem_sum_faces T₁).1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · exact h₀.exists_extension_image (fun p => isLocalDiffeomorphAt_inl (n := ∞) p) (by simp)
      (Fin.castAdd_injective _ _) (T₀.sum_toHomeomorph_of_castAdd T₁) ht
  · exact h₁.exists_extension_image (fun p => isLocalDiffeomorphAt_inr (n := ∞) p) (by simp)
      (Fin.natAdd_injective _ _) (T₀.sum_toHomeomorph_of_natAdd T₁) ht

/-- Vertices of a triangulated cobordism that carry those of two marked bases have paths to the
base point extending those of the marks, when the target is path connected. -/
theorem exists_paths_extending [PathConnectedSpace X] {W : XCobordism.{u} X x 2}
    (m₀ : Mark x W.xBase₀) (m₁ : Mark x W.xBase₁) {T : TriangulationB W.W}
    {ι₀ : Fin m₀.T.numVertices → Fin T.numVertices}
    {ι₁ : Fin m₁.T.numVertices → Fin T.numVertices} (hi₀ : Injective ι₀) (hi₁ : Injective ι₁)
    (hv₀ : ∀ a, W.xBase₀.charMap (m₀.T.vertex a) = W.charMap (T.vertex (ι₀ a)))
    (hv₁ : ∀ b, W.xBase₁.charMap (m₁.T.vertex b) = W.charMap (T.vertex (ι₁ b)))
    (hne : ∀ a b, ι₀ a ≠ ι₁ b) :
    ∃ path : ∀ v, Path (W.charMap (T.vertex v)) x,
      (∀ a, ((path (ι₀ a)).cast (hv₀ a) rfl).Homotopic (m₀.path a)) ∧
        ∀ b, ((path (ι₁ b)).cast (hv₁ b) rfl).Homotopic (m₁.path b) := by
  classical
  have hpath : ∀ v, ∃ P : Path (W.charMap (T.vertex v)) x,
      (∀ a (ha : ι₀ a = v), (P.cast ((hv₀ a).trans (by rw [ha])) rfl).Homotopic (m₀.path a)) ∧
      ∀ b (hb : ι₁ b = v), (P.cast ((hv₁ b).trans (by rw [hb])) rfl).Homotopic (m₁.path b) := by
    intro v
    by_cases h₀ : ∃ a, ι₀ a = v
    · obtain ⟨a, rfl⟩ := h₀
      refine ⟨(m₀.path a).cast (hv₀ a).symm rfl, fun a' ha' => ?_,
        fun b hb => absurd hb.symm (hne a b)⟩
      obtain rfl := hi₀ ha'
      exact Path.Homotopic.refl _
    by_cases h₁ : ∃ b, ι₁ b = v
    · obtain ⟨b, rfl⟩ := h₁
      refine ⟨(m₁.path b).cast (hv₁ b).symm rfl,
        fun a ha => absurd ⟨a, ha⟩ h₀, fun b' hb' => ?_⟩
      obtain rfl := hi₁ hb'
      exact Path.Homotopic.refl _
    exact ⟨PathConnectedSpace.somePath _ x, fun a ha => absurd ⟨a, ha⟩ h₀,
      fun b hb => absurd ⟨b, hb⟩ h₁⟩
  choose path hp₀ hp₁ using hpath
  exact ⟨path, fun a => hp₀ _ a rfl, fun b => hp₁ _ b rfl⟩

/-- Every cobordism between marked bases has a filling, when the target is path connected. -/
theorem nonempty_filling [PathConnectedSpace X] (W : XCobordism.{u} X x 2)
    (m₀ : Mark x W.xBase₀) (m₁ : Mark x W.xBase₁) : Nonempty (Filling W m₀ m₁) := by
  classical
  let T₀ : TriangulationB W.base₀.M := m₀.T
  let T₁ : TriangulationB W.base₁.M := m₁.T
  let TY := T₀.sum T₁
  have hTY : TY.IsOfClass (𝓡 2) 1 :=
    isOfClass_sum (T₀ := T₀) (T₁ := T₁) m₀.isOfClass m₁.isOfClass
  obtain ⟨T, e, hT, he, hfaces, happly⟩ := Canon.exists_triangulation_of_embeddedBoundary
    hTY W.contMDiff_sumElim_incl
    W.isClosedEmbedding_sumElim_incl.injective W.injective_mfderiv_sumElim_incl
    W.range_sumElim_incl
  obtain ⟨ε, hε⟩ := hT.exists_signedChain_isFundamentalCycle W.orientation.toOrientation
    (d := 2) (by rw [finrank_euclideanSpace_fin])
  -- the vertices of the bases
  let ι₀ : Fin T₀.numVertices → Fin T.numVertices := fun v => e (Fin.castAdd _ v)
  let ι₁ : Fin T₁.numVertices → Fin T.numVertices := fun v => e (Fin.natAdd _ v)
  have hi₀ : Injective ι₀ := e.injective.comp (Fin.castAdd_injective _ _)
  have hi₁ : Injective ι₁ := e.injective.comp (Fin.natAdd_injective _ _)
  have hmem₀ : ∀ s ∈ T₀.faces, s.image ι₀ ∈ T.faces := fun s hs => by
    have := (hfaces (s.image (Fin.castAdd _))).2 ((T₀.mem_sum_faces T₁).2 (Or.inl ⟨s, hs, rfl⟩))
    convert this using 1
    rw [Finset.map_eq_image]
    exact Finset.image_image.symm
  have hmem₁ : ∀ s ∈ T₁.faces, s.image ι₁ ∈ T.faces := fun s hs => by
    have := (hfaces (s.image (Fin.natAdd _))).2 ((T₀.mem_sum_faces T₁).2 (Or.inr ⟨s, hs, rfl⟩))
    convert this using 1
    rw [Finset.map_eq_image]
    exact Finset.image_image.symm
  have happly₀ : ∀ (y : T₀.complex.stdRealization) (y' : T.complex.stdRealization),
      (∀ v, (y' : Fin T.numVertices → ℝ) (ι₀ v) = (y : Fin T₀.numVertices → ℝ) v) →
        T.toHomeomorph y' = W.incl₀ (T₀.toHomeomorph y) := by
    intro y y' h
    obtain ⟨z, hz⟩ := exists_extend_mem_stdRealization (T' := TY) (Fin.castAdd_injective _ _)
      (fun s hs => (T₀.mem_sum_faces T₁).2 (Or.inl ⟨s, hs, rfl⟩)) y
    have hz₀ : ∀ v, z.1 (Fin.castAdd _ v) = y.1 v := fun v =>
      (congrFun hz _).trans ((Fin.castAdd_injective _ _).extend_apply _ _ v)
    refine (happly z y' fun w => ?_).trans (congrArg (Sum.elim W.incl₀ W.incl₁)
      (T₀.sum_toHomeomorph_of_castAdd T₁ y z hz₀))
    induction w using Fin.addCases with
    | left v => exact (h v).trans (hz₀ v).symm
    | right v =>
      refine (apply_eq_zero_of_sum_eq_one y' hi₀ ?_ fun a ha => ?_).trans ?_
      · obtain ⟨t, -, hyt⟩ := Set.mem_iUnion₂.1 y.2
        exact (Finset.sum_congr rfl fun a _ => h a).trans hyt.1.2
      · exact TriangulationB.castAdd_ne_natAdd a v (e.injective ha)
      · exact ((congrFun hz _).trans (Function.extend_apply' _ _ _ fun ⟨a, ha⟩ =>
          TriangulationB.castAdd_ne_natAdd a v ha)).symm
  have happly₁ : ∀ (y : T₁.complex.stdRealization) (y' : T.complex.stdRealization),
      (∀ v, (y' : Fin T.numVertices → ℝ) (ι₁ v) = (y : Fin T₁.numVertices → ℝ) v) →
        T.toHomeomorph y' = W.incl₁ (T₁.toHomeomorph y) := by
    intro y y' h
    obtain ⟨z, hz⟩ := exists_extend_mem_stdRealization (T' := TY) (Fin.natAdd_injective _ _)
      (fun s hs => (T₀.mem_sum_faces T₁).2 (Or.inr ⟨s, hs, rfl⟩)) y
    have hz₁ : ∀ v, z.1 (Fin.natAdd _ v) = y.1 v := fun v =>
      (congrFun hz _).trans ((Fin.natAdd_injective _ _).extend_apply _ _ v)
    refine (happly z y' fun w => ?_).trans (congrArg (Sum.elim W.incl₀ W.incl₁)
      (T₀.sum_toHomeomorph_of_natAdd T₁ y z hz₁))
    induction w using Fin.addCases with
    | right v => exact (h v).trans (hz₁ v).symm
    | left v =>
      refine (apply_eq_zero_of_sum_eq_one y' hi₁ ?_ fun a ha => ?_).trans ?_
      · obtain ⟨t, -, hyt⟩ := Set.mem_iUnion₂.1 y.2
        exact (Finset.sum_congr rfl fun a _ => h a).trans hyt.1.2
      · exact TriangulationB.castAdd_ne_natAdd v a (e.injective ha).symm
      · exact ((congrFun hz _).trans (Function.extend_apply' _ _ _ fun ⟨a, ha⟩ =>
          TriangulationB.castAdd_ne_natAdd v a ha.symm)).symm
  have hv₀ : ∀ a, W.xBase₀.charMap (m₀.T.vertex a) = W.charMap (T.vertex (ι₀ a)) := fun a =>
    congrArg W.charMap
      (vertex_eq_apply (f := ⟨W.incl₀, W.isClosedEmbedding₀.continuous⟩) happly₀ hi₀ a).symm
  have hv₁ : ∀ a, W.xBase₁.charMap (m₁.T.vertex a) = W.charMap (T.vertex (ι₁ a)) := fun a =>
    congrArg W.charMap
      (vertex_eq_apply (f := ⟨W.incl₁, W.isClosedEmbedding₁.continuous⟩) happly₁ hi₁ a).symm
  -- the paths
  obtain ⟨path, hp₀, hp₁⟩ := exists_paths_extending m₀ m₁ hi₀ hi₁ hv₀ hv₁
    fun a b h => TriangulationB.castAdd_ne_natAdd a b (e.injective h)
  exact ⟨{
    T := T
    isOfClass := hT
    sign := ε
    isFundamentalCycle := hε
    ι₀ := ι₀
    ι₁ := ι₁
    injective₀ := hi₀
    injective₁ := hi₁
    lt₀ := fun a b hab _ => he _ _ (Fin.strictMono_castAdd _ hab)
    lt₁ := fun a b hab _ => he _ _ (Fin.strictMono_natAdd _ hab)
    mem₀ := hmem₀
    mem₁ := hmem₁
    apply₀ := happly₀
    apply₁ := happly₁
    path := path
    path₀ := fun a => ⟨hv₀ a, hp₀ a⟩
    path₁ := fun b => ⟨hv₁ b, hp₁ b⟩ }⟩

end HQFT.StateSum

end
