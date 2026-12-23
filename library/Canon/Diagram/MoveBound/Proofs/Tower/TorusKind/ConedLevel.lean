/-
Functions on space read on a coned gluing.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.ConedGluing
import Canon.Lemmas.NormalSurfaces.Haken.Trace.Deck
import Canon.Lemmas.Port.Manifold.PL.TopologicalChart
import Canon.Manifold3.TopologicalHaken.Proofs.Trace.Push

/-!
# A level read on a coned gluing

The pieces of the cones of a coned gluing lie in the boundary.  A function on space that is a
non-zero constant on each of them can be read on the glued space through the real vertices: its
zeros stay in the tetrahedra of the complex, and it is in general position when it has rising
directions there.

## Main results

* `LowDimensionalTopology.Tower.notMem_interior_of_conedPiece`: the cones stand for parts of the boundary.
* `LowDimensionalTopology.Tower.exists_conedLevel`: the function on the glued space.
-/

open Finset Function Topology NormalSurfaces.Haken
open Port (IsPLManifoldSet)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- **The pieces of the cones avoid the interior.** -/
theorem notMem_interior_of_conedPiece [DecidableEq E3] {K : Geometry.SimplicialComplex ℝ E3}
    (hK : K.faces.Finite) (hX : IsPLManifoldSet 3 K.space) {t : Fin (conedTets hK).card}
    (ht : ∃ i, conedVertex hK hX t i = none) {y : E3} (hy : y ∈ conedPiece hK hX t) :
    y ∉ interior K.space := by
  intro hint
  set hfam := isClosedFamily_conedTets hK hX
  obtain ⟨i, hi⟩ := ht
  obtain ⟨T, hT, hTm⟩ := exists_eq_insertNone (hfam.member_mem t)
    (hi ▸ hfam.vtx_mem t i)
  have hyb : y ∈ Port.plBoundary 3 K.space := Port.convexHull_subset_plBoundary hK hX hT (by
    rwa [conedPiece, realVertices, ← hTm, eraseNone_insertNone] at hy)
  let x : K.space := ⟨y, interior_subset hint⟩
  have hx := (Port.mem_plBoundary_iff_mem_manifoldBoundary hX x).1 hyb
  let U : Set K.space := Subtype.val ⁻¹' interior K.space
  have hU : IsOpen U := isOpen_interior.preimage continuous_subtype_val
  have hemb : IsOpenEmbedding fun u : U => (u.1.1 : E3) := by
    refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
    convert isOpen_interior (s := K.space) using 1
    ext z
    exact ⟨fun ⟨u, hu⟩ => hu ▸ u.2, fun hz => ⟨⟨⟨z, interior_subset hz⟩, hz⟩, rfl⟩⟩
  have : Nonempty U := ⟨⟨x, hint⟩⟩
  refine hx ⟨(hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).symm.trans
    (hemb.toOpenPartialHomeomorph _), ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨by simpa [U] using hint, by simp⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite)
  (hX : IsPLManifoldSet 3 K.space)

/-- **A function that is a non-zero constant on each cone is read on the glued space**, and is in
general position there when it has rising directions at its zeros in the tetrahedra. -/
theorem exists_conedLevel {F : E → ℝ} (hF : Continuous F)
    (hcone : ∀ t, (∃ i, conedVertex hK hX t i = none) →
      ∃ v ≠ 0, ∀ y ∈ conedPiece hK hX t, F y = v)
    (hrise : ∀ p : Fin 4 → E, Injective p → univ.image p ∈ K.faces →
      ∀ z ∈ stdSimplex ℝ (Fin 4), F (Fintype.linearCombination ℝ p z) = 0 →
        HasRisingDirection (F ∘ Fintype.linearCombination ℝ p) z) :
    ∃ (f : (conedGluing hK hX).space → ℝ)
      (pt : Fin (conedTets hK).card → C(stdSimplex ℝ (Fin 4), K.space)),
      IsInGeneralPosition (conedGluing hK hX) f ∧
      (∀ t z, readTetrahedron f t z = F (pt t z)) ∧
      (∀ t z, (pt t z : E) ∈ conedPiece hK hX t) ∧
      (∀ t z, readTetrahedron f t z = 0 → ∀ i, conedVertex hK hX t i ≠ none) ∧
      (∀ t (p : Fin 4 → E), (∀ i, conedVertex hK hX t i = some (p i)) →
        ∀ z, (pt t z : E) = Fintype.linearCombination ℝ p z) ∧
      ∀ t a (z : stdSimplex ℝ (Fin 4)), (z : Fin 4 → ℝ) a = 0 → readTetrahedron f t z = 0 →
        pt t z = pt ((conedGluing hK hX).partner (t, a)).1
          (gluedPoint (conedGluing hK hX) (t, a) z).2 := by
  classical
  choose v₀ hv₀ using fun t => K.nonempty_of_mem_faces (realVertices_mem_faces hK hX t)
  let w : Fin (conedTets hK).card → Fin 4 → E := fun t i =>
    (conedVertex hK hX t i).getD (v₀ t)
  have hw : ∀ t i, w t i ∈ (realVertices hK hX t : Set E) := fun t i => by
    show (conedVertex hK hX t i).getD (v₀ t) ∈ realVertices hK hX t
    cases h : conedVertex hK hX t i with
    | none => exact hv₀ t
    | some a => exact (mem_realVertices hK hX).2 ⟨i, h⟩
  let S : Fin (conedTets hK).card → stdSimplex ℝ (Fin 4) → E := fun t z =>
    Fintype.linearCombination ℝ (w t) z
  have hS : ∀ t z, S t z ∈ conedPiece hK hX t := fun t z => by
    simp only [S, Fintype.linearCombination_apply]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => z.2.1 i) z.2.2 fun i _ =>
      subset_convexHull ℝ _ (hw t i)
  let pt : Fin (conedTets hK).card → C(stdSimplex ℝ (Fin 4), K.space) := fun t =>
    ⟨fun z => ⟨S t z, (isConvexPieces_conedPiece hK hX).subset t (hS t z)⟩,
      ((Fintype.linearCombination ℝ (w t)).continuous_of_finiteDimensional.comp
        continuous_subtype_val).subtype_mk _⟩
  -- a point of a face with all labels real has one image
  have hreal : ∀ (t : Fin (conedTets hK).card) a (t' : Fin (conedTets hK).card)
      (z z' : stdSimplex ℝ (Fin 4)), (∀ i, i ≠ a → conedVertex hK hX t i ≠ none) →
      (z : Fin 4 → ℝ) a = 0 → ((conedGluing hK hX).partner (t, a)).1 = t' →
      (∀ i, (z' : Fin 4 → ℝ) ((conedGluing hK hX).vertexMap (t, a) i) = (z : Fin 4 → ℝ) i) →
      S t z = S t' z' := by
    rintro t a t' z z' hne hza rfl hc
    simp only [S, Fintype.linearCombination_apply]
    refine Fintype.sum_equiv ((conedGluing hK hX).vertexMap (t, a)) _ _ fun i => ?_
    rw [hc i]
    rcases eq_or_ne i a with rfl | hi
    · rw [hza, zero_smul, zero_smul]
    · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (hne i hi)
      simp only [w, conedVertex_vertexMap hK hX (f := (t, a)) hi, hb, Option.getD_some]
  have hglued : ∀ p q : Σ _ : Fin (conedTets hK).card, stdSimplex ℝ (Fin 4),
      (conedGluing hK hX).Glued p q → F (S p.1 p.2) = F (S q.1 q.2) := by
    rintro ⟨t, z⟩ ⟨t', z'⟩ ⟨a, ha, hq, hc⟩
    dsimp only at ha hq hc ⊢
    by_cases hne : ∀ i, i ≠ a → conedVertex hK hX t i ≠ none
    · exact congrArg F (hreal t a t' z z' hne ha hq hc)
    · push Not at hne
      obtain ⟨i, hi, hin⟩ := hne
      obtain ⟨j, hj, b, hb⟩ := exists_realVertex_face hK hX (t, a)
      obtain ⟨v, -, hv⟩ := hcone t ⟨i, hin⟩
      subst hq
      obtain ⟨v', -, hv'⟩ := hcone _
        ⟨_, (conedVertex_vertexMap hK hX (f := (t, a)) hi).trans hin⟩
      have hb' := (conedVertex_vertexMap hK hX (f := (t, a)) hj).trans hb
      rw [hv _ (hS t z), hv' _ (hS _ z'), ← hv b (mem_conedPiece hK hX hb),
        ← hv' b (mem_conedPiece hK hX hb')]
  let f : (conedGluing hK hX).space → ℝ := Quot.lift (fun p => F (S p.1 p.2)) hglued
  have hfc : Continuous f := continuous_quot_lift _ (continuous_sigma fun t =>
    hF.comp (continuous_subtype_val.comp (pt t).continuous))
  have hzero : ∀ t z, readTetrahedron f t z = 0 → ∀ i, conedVertex hK hX t i ≠ none :=
    fun t z h i hi => by
      obtain ⟨v, hv0, hv⟩ := hcone t ⟨i, hi⟩
      exact hv0 ((hv _ (hS t z)).symm.trans h)
  refine ⟨f, pt, ?_, fun t z => rfl, hS, hzero, fun t p hp z => ?_, fun t a z hza h0 => ?_⟩
  · refine isInGeneralPosition_of_hasRisingDirection hfc
      (fun t => F ∘ Fintype.linearCombination ℝ (w t)) (fun t z => rfl) fun t z h0 => ?_
    have hsome : ∀ i, conedVertex hK hX t i = some (w t i) := fun i => by
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (hzero t z h0 i)
      simp only [w, hb, Option.getD_some]
    refine hrise (w t) (fun i j h => conedVertex_injective hK hX t (by rw [hsome, hsome, h]))
      ?_ z z.2 h0
    rw [show univ.image (w t) = realVertices hK hX t from ext fun b => by
      simp only [mem_image, mem_univ, true_and, mem_realVertices hK hX, hsome, Option.some.injEq]]
    exact realVertices_mem_faces hK hX t
  · show S t z = _
    simp only [S, show w t = p from funext fun i => by simp only [w, hp i, Option.getD_some]]
  · refine Subtype.ext (hreal t a _ z _ (fun i _ => hzero t z h0 i) hza rfl fun i => ?_)
    show (z : Fin 4 → ℝ) (((conedGluing hK hX).vertexMap (t, a))⁻¹ _) = _
    simp

end LowDimensionalTopology.Tower
