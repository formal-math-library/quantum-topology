/-
The space of a realised complex and the manifold that it triangulates.
-/
import Canon.DefectTQFT.RTDefect.Surface
import Canon.Lemmas.DefectTQFT.Bord.Gluing

/-!
# The homeomorphism of a realisation

A realisation of a decorated complex in a manifold is a homeomorphism of the space of the complex
onto the manifold.  For a defect cobordism it carries the marked ends of the complex to the ends
of the manifold.

## Main definitions

* `FieldTheoryResults.RTDefect.markedPoint`: the map of spaces of a marking of one complex in another.
* `FieldTheoryResults.RTDefect.realise`: the homeomorphism of a realisation.
* `FieldTheoryResults.RTDefect.surfaceSpace`, `FieldTheoryResults.RTDefect.bordismSpace`: its instances for defect
  surfaces and cobordisms.

## Main results

* `FieldTheoryResults.RTDefect.bordismSpace_inPoint`, `FieldTheoryResults.RTDefect.bordismSpace_outPoint`
-/

open scoped Manifold ContDiff
open Finset AbstractSimplicialComplex DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect

noncomputable section

universe u

namespace FieldTheoryResults.RTDefect

variable {n c c' : ℕ} {L : Fin (n + 1) → Type u}

section Marked

variable {P : StratifiedComplex L c} {Q : StratifiedComplex L c'} {f : ℕ → ℕ}

/-- The coordinates of a point carried along a marking have the marked simplex as support. -/
theorem mem_points_markPoint (hf : Set.InjOn f P.vertices)
    (hfaces : ∀ s ∈ P.faces, s.image f ∈ Q.faces) (z : P.Space) :
    markPoint f P.vertexFinset z.1 ∈ Q.points := by
  have hV : P.support z.1 ⊆ P.vertexFinset := filter_subset _ _
  refine mem_points_of_mem_faces (hfaces _ z.2.2.2.1) (fun p => sum_nonneg fun v _ => z.2.1 v)
    (fun p hp => sum_eq_zero fun v hv => eq_zero_of_support_subset z subset_rfl fun hv' =>
      hp (mem_image.2 ⟨v, hv', (mem_filter.1 hv).2⟩)) ?_
  rw [sum_image fun a ha b hb h => hf (mem_vertexFinset.1 (hV ha)) (mem_vertexFinset.1 (hV hb)) h]
  exact (sum_congr rfl fun v hv => markPoint_apply hf (hV hv) z.1).trans
    (sum_eq_one P z hV subset_rfl)

/-- The map of spaces of a marking of the vertices of `P` in `Q`. -/
def markedPoint (hf : Set.InjOn f P.vertices) (hfaces : ∀ s ∈ P.faces, s.image f ∈ Q.faces)
    (z : P.Space) : Q.Space :=
  ⟨markPoint f P.vertexFinset z.1, mem_points_markPoint hf hfaces z⟩

/-- The coordinate of a marked point at a marked vertex. -/
theorem markedPoint_apply (hf : Set.InjOn f P.vertices)
    (hfaces : ∀ s ∈ P.faces, s.image f ∈ Q.faces) (z : P.Space) {v : ℕ} (hv : v ∈ P.vertices) :
    (markedPoint hf hfaces z).1 (f v) = z.1 v :=
  markPoint_apply hf (mem_vertexFinset.2 hv) z.1

/-- A marking is continuous on spaces. -/
theorem continuous_markedPoint (hf : Set.InjOn f P.vertices)
    (hfaces : ∀ s ∈ P.faces, s.image f ∈ Q.faces) : Continuous (markedPoint hf hfaces) :=
  (continuous_pi fun _ => continuous_finsetSum _ fun v _ =>
    (continuous_apply v).comp continuous_subtype_val).subtype_mk _

/-- A marking is injective on spaces. -/
theorem injective_markedPoint (hf : Set.InjOn f P.vertices)
    (hfaces : ∀ s ∈ P.faces, s.image f ∈ Q.faces) :
    Function.Injective (markedPoint hf hfaces) := fun y z h => by
  refine Subtype.ext (funext fun v => ?_)
  by_cases hv : v ∈ P.vertices
  · rw [← markedPoint_apply hf hfaces y hv, h, markedPoint_apply hf hfaces z hv]
  · rw [y.2.2.1 v fun h' => hv (mem_vertexFinset.1 h'),
      z.2.2.1 v fun h' => hv (mem_vertexFinset.1 h')]

end Marked

section Realisation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I 1 X] {P : StratifiedComplex L c} {T : TriangulationB X}
  {v : Fin T.numVertices → ℕ} {o : Manifold.Orientation I X} {d : ℕ}

/-- A point of a realised complex vanishes at the numbers that name no vertex. -/
theorem eq_zero_of_notMem_range (h : IsRealisation P T v o d) (z : P.Space) {p : ℕ}
    (hp : p ∉ Set.range v) : z.1 p = 0 :=
  eq_zero_of_support_subset z subset_rfl fun hs =>
    hp (h.2.2.2.1 _ z.2.2.2.1 (mem_coe.2 hs))

/-- The coordinates of a point, read through the names of the vertices. -/
theorem mem_stdRealization_of_realisation (h : IsRealisation P T v o d) (z : P.Space) :
    (fun i => z.1 (v i)) ∈ ⋃ s ∈ T.faces, closedFace s := by
  classical
  obtain ⟨-, hv, hfaces, hrange, -⟩ := h
  set τ : Finset (Fin T.numVertices) := univ.filter (v · ∈ P.support z.1) with hτ
  have him : τ.image v = P.support z.1 := Finset.ext fun p => ⟨fun hp => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
    exact (mem_filter.1 hi).2, fun hp => by
    obtain ⟨i, rfl⟩ := hrange _ z.2.2.2.1 (mem_coe.2 hp)
    exact mem_image_of_mem v (mem_filter.2 ⟨mem_univ i, hp⟩)⟩
  have h0 : ∀ i ∉ τ, z.1 (v i) = 0 := fun i hi =>
    eq_zero_of_support_subset z subset_rfl fun hs => hi (mem_filter.2 ⟨mem_univ i, hs⟩)
  refine Set.mem_biUnion ((hfaces τ).2 (him ▸ z.2.2.2.1)) ⟨⟨fun i => z.2.1 _, ?_⟩, h0⟩
  rw [← sum_subset (subset_univ τ) fun i _ hi => h0 i hi,
    ← sum_image (f := z.1) fun _ _ _ _ hij => hv hij, him]
  exact sum_eq_one P z (filter_subset _ _) subset_rfl

/-- The map of coordinates of a realisation is bijective. -/
theorem bijective_readCoords (h : IsRealisation P T v o d) : Function.Bijective fun z : P.Space =>
    (⟨fun i => z.1 (v i), mem_stdRealization_of_realisation h z⟩ :
      ↥(⋃ s ∈ T.faces, closedFace s)) := by
  classical
  refine ⟨fun y z hyz => Subtype.ext (funext fun p => ?_), fun x => ?_⟩
  · by_cases hp : p ∈ Set.range v
    · obtain ⟨i, rfl⟩ := hp
      exact congrFun (congrArg Subtype.val hyz) i
    · rw [eq_zero_of_notMem_range h y hp, eq_zero_of_notMem_range h z hp]
  · obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.1 x.2
    obtain ⟨-, hv, hfaces, -, -⟩ := h
    let w : ℕ → ℝ := fun p => ∑ i ∈ univ.filter (v · = p), x.1 i
    have hw : ∀ i, w (v i) = x.1 i := fun i => sum_eq_single i
      (fun j hj hne => absurd (hv (mem_filter.1 hj).2) hne) fun hi => absurd (by simp) hi
    have hwP : w ∈ P.points := by
      refine mem_points_of_mem_faces ((hfaces s).1 hs) (fun p => sum_nonneg fun i _ => hxs.1.1 i)
        (fun p hp => sum_eq_zero fun i hi => hxs.2 i fun his => hp (mem_image.2
          ⟨i, his, (mem_filter.1 hi).2⟩)) ?_
      rw [sum_image fun _ _ _ _ hij => hv hij]
      simp only [hw]
      rw [sum_subset (subset_univ s) fun i _ hi => hxs.2 i hi]
      exact hxs.1.2
    exact ⟨⟨w, hwP⟩, Subtype.ext (funext hw)⟩

/-- The coordinates at the names of the vertices. -/
def readCoords (h : IsRealisation P T v o d) (z : P.Space) : ↥(⋃ s ∈ T.faces, closedFace s) :=
  ⟨fun i => z.1 (v i), mem_stdRealization_of_realisation h z⟩

/-- Reading the coordinates is continuous. -/
theorem continuous_readCoords (h : IsRealisation P T v o d) : Continuous (readCoords h) :=
  continuous_induced_rng.2
    (continuous_pi fun i => (continuous_apply (v i)).comp continuous_subtype_val :
      Continuous fun (z : P.Space) i => z.1 (v i))

/-- The homeomorphism of the space of a realised complex onto the manifold. -/
def realise (h : IsRealisation P T v o d) : P.Space ≃ₜ X :=
  (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (bijective_readCoords h))
    (continuous_readCoords h)).trans T.toHomeomorph

/-- The realisation reads a point by the coordinates at the names of the vertices. -/
theorem realise_eq (h : IsRealisation P T v o d) (z : P.Space)
    (x : ↥(⋃ s ∈ T.faces, closedFace s))
    (hx : ∀ i, (x : Fin T.numVertices → ℝ) i = z.1 (v i)) : realise h z = T.toHomeomorph x := by
  show T.toHomeomorph (readCoords h z) = _
  exact congrArg _ (Subtype.ext (funext fun i => (hx i).symm))

end Realisation

variable {D : DefectData.{u} 3} {S S' : DefectSurface D}

/-- The space of the complex of a defect surface is the surface. -/
def surfaceSpace (S : DefectSurface D) :
    S.shape.complex.Space ≃ₜ S.toExtendedSurface.surface.carrier :=
  realise S.isRealisation

/-- The space of the complex of a defect cobordism is its manifold. -/
def bordismSpace (M : DefectCobordism S S') :
    M.shape.complex.Space ≃ₜ M.toExtendedBordismB.toBordismB.carrier :=
  realise M.isRealisation

/-- The ends of the complex of a defect cobordism are simplices of it. -/
theorem hasEnds_shape (M : DefectCobordism S S') : M.shape.toPrebordism.HasEnds :=
  ⟨M.shape.injOn_in, M.shape.injOn_out, M.shape.label_in, M.shape.label_out,
    M.shape.disjoint_ends⟩

/-- The map of the incoming end in the complex of a defect cobordism. -/
def inPoint (M : DefectCobordism S S') : S.shape.complex.Space → M.shape.complex.Space :=
  markedPoint M.shape.injOn_in fun _ hs => Prebordism.image_in_mem_faces (hasEnds_shape M) hs

/-- The map of the outgoing end in the complex of a defect cobordism. -/
def outPoint (M : DefectCobordism S S') : S'.shape.complex.Space → M.shape.complex.Space :=
  markedPoint M.shape.injOn_out fun _ hs => Prebordism.image_out_mem_faces (hasEnds_shape M) hs

/-- The realisation of a bordism is on the incoming end that of the incoming surface. -/
theorem bordismSpace_inPoint (M : DefectCobordism S S') (z : S.shape.complex.Space) :
    bordismSpace M (inPoint M z) =
      M.toExtendedBordismB.toBordismB.inEnd (surfaceSpace S z) := by
  rw [bordismSpace, surfaceSpace,
    realise_eq M.isRealisation (inPoint M z)
      ⟨_, mem_stdRealization_of_realisation M.isRealisation (inPoint M z)⟩ fun _ => rfl,
    realise_eq S.isRealisation z ⟨_, mem_stdRealization_of_realisation S.isRealisation z⟩
      fun _ => rfl]
  refine M.in_compat _ _ fun i j hij => ?_
  show (inPoint M z).1 (M.vertex j) = z.1 (S.vertex i)
  rw [hij]
  exact markedPoint_apply _ _ z (mem_vertices_of_mem
    ((S.isRealisation.2.2.1 {i}).1 (S.triangulation.singleton_mem i)) (by simp))

/-- The realisation of a bordism is on the outgoing end that of the outgoing surface. -/
theorem bordismSpace_outPoint (M : DefectCobordism S S') (z : S'.shape.complex.Space) :
    bordismSpace M (outPoint M z) =
      M.toExtendedBordismB.toBordismB.outEnd (surfaceSpace S' z) := by
  rw [bordismSpace, surfaceSpace,
    realise_eq M.isRealisation (outPoint M z)
      ⟨_, mem_stdRealization_of_realisation M.isRealisation (outPoint M z)⟩ fun _ => rfl,
    realise_eq S'.isRealisation z ⟨_, mem_stdRealization_of_realisation S'.isRealisation z⟩
      fun _ => rfl]
  refine M.out_compat _ _ fun i j hij => ?_
  show (outPoint M z).1 (M.vertex j) = z.1 (S'.vertex i)
  rw [hij]
  exact markedPoint_apply _ _ z (mem_vertices_of_mem
    ((S'.isRealisation.2.2.1 {i}).1 (S'.triangulation.singleton_mem i)) (by simp))

end FieldTheoryResults.RTDefect

end
