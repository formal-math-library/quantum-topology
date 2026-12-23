/-
Triangulations of a marked surface are maximal families of arcs.
-/
import Canon.Lemmas.Checks.MaximalArcs
import Canon.Lemmas.Surface.IdealRealization.FaceEmbedding
import Canon.Skein.Muller.Cluster

/-!
# The edges of a triangulation of a marked surface

Muller calls a set of simple curves of a marked surface a triangulation when no two of them meet
inside the surface or are homotopic, when no further simple curve can be added, and when they are
all arcs.  The edges of a triangulation by ideal triangles have these properties.

## Main results

* `Checks.MullerTriangulation.exists_maximal_arcs`
-/

open Set Surface TopologicalSpace
open scoped Manifold ContDiff

namespace Checks.MullerTriangulation

variable {S F E : Type*} [TopologicalSpace S]

/-- The points inside a face form an open set. -/
theorem isOpen_openFace (T : IdealTriangulation S F E) (f : F) :
    IsOpen {s | ∃ x : idealTriangle, (∀ i, 0 < (x : Fin 3 → ℝ) i) ∧ T.faceMap f x = s} := by
  refine T.isOpen_iff_faceMap.2 fun g => ?_
  by_cases h : g = f
  · subst h
    convert IdealTriangulation.isOpen_setOf_forall_pos using 1
    ext x
    exact ⟨fun ⟨y, hy, h⟩ => (T.eq_of_faceMap_eq_of_pos hy h).2 ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  · convert isOpen_empty using 1
    exact eq_empty_of_forall_notMem fun x ⟨y, hy, hyx⟩ =>
      h (T.eq_of_faceMap_eq_of_pos hy hyx).1.symm

/-- A loop that meets no edge of an ideal triangulation runs inside a triangle, so it can be
contracted. -/
theorem nullhomotopic_of_notMem_edgeSet (T : IdealTriangulation S F E) (c : C(Circle, S))
    (hc : ∀ z e, c z ∉ T.edgeSet e) : c.Nullhomotopic := by
  let O (f : F) : Set S :=
    {s | ∃ x : idealTriangle, (∀ i, 0 < (x : Fin 3 → ℝ) i) ∧ T.faceMap f x = s}
  have hO (f) : IsOpen (c ⁻¹' O f) := (isOpen_openFace T f).preimage c.continuous
  have hex z : ∃ f, c z ∈ O f := by
    obtain ⟨f, x, hx⟩ := T.exists_faceMap_eq (c z)
    refine ⟨f, x, fun i => ((mem_idealTriangle_iff.1 x.2).1 i).lt_of_ne fun hi => ?_, hx⟩
    exact hc z (T.side f (i + 1)) ⟨f, i + 1, x, rfl, by rw [hi]; fin_cases i <;> rfl, hx⟩
  obtain ⟨f, hf⟩ := hex 1
  -- the loop stays in the face where it begins
  have hall z : c z ∈ O f := by
    have hcl : IsClopen (c ⁻¹' O f) := by
      refine ⟨⟨?_⟩, hO f⟩
      convert isOpen_iUnion fun g : {g // g ≠ f} => hO g using 1
      ext w
      simp only [mem_compl_iff, mem_preimage, mem_iUnion]
      constructor
      · intro hw
        obtain ⟨g, hg⟩ := hex w
        exact ⟨⟨g, fun h => hw (h ▸ hg)⟩, hg⟩
      · rintro ⟨g, y, hy, hyw⟩ ⟨x, -, hxw⟩
        exact g.2 (T.eq_of_faceMap_eq_of_pos hy (hyw.trans hxw.symm)).1
    exact (hcl.eq_univ ⟨1, hf⟩).ge (mem_univ z)
  choose x hx hxc using hall
  have hcont : Continuous fun z => (x z : Fin 3 → ℝ) := by
    have h := (T.isEmbedding_faceMap_interior f).continuous_iff (f := fun z => ⟨x z, hx z⟩)
    exact continuous_subtype_val.comp (continuous_subtype_val.comp
      (h.2 (c.continuous.congr fun z => (hxc z).symm)))
  -- the inside of the triangle is convex
  let V : Set (Fin 3 → ℝ) := {v | (∀ i, 0 < v i) ∧ v 0 + v 1 + v 2 = 1}
  have hV (v : V) : v.1 ∈ idealTriangle := by
    obtain ⟨v, hv, hs⟩ := v
    refine mem_idealTriangle_iff.2 ⟨fun i => (hv i).le, hs, fun i hi => ?_⟩
    have := hv 0
    have := hv 1
    have := hv 2
    fin_cases i <;> simp at hi <;> linarith
  have hconv : Convex ℝ V := by
    rintro v ⟨hv, hv1⟩ w ⟨hw, hw1⟩ a b ha hb hab
    refine ⟨fun i => ?_, ?_⟩
    · rcases ha.eq_or_lt with rfl | ha
      · rw [zero_add] at hab
        simpa [hab] using hw i
      · exact add_pos_of_pos_of_nonneg (mul_pos ha (hv i)) (mul_nonneg hb (hw i).le)
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination a * hv1 + b * hw1 + hab
  have : ContractibleSpace V :=
    hconv.contractibleSpace ⟨fun _ => 1 / 3, fun _ => by norm_num, by norm_num⟩
  have hmem z : (x z : Fin 3 → ℝ) ∈ V := ⟨hx z, idealTriangle_sum_three (x z).2⟩
  let ψ : C(V, S) := ⟨fun v => T.faceMap f ⟨v, hV v⟩,
    (T.continuous_faceMap f).comp (continuous_subtype_val.subtype_mk _)⟩
  have key : c = (ψ.comp (.id V)).comp ⟨fun z => ⟨_, hmem z⟩, hcont.subtype_mk _⟩ :=
    ContinuousMap.ext fun z => (hxc z).symm
  exact key ▸ ((id_nullhomotopic V).comp_right ψ).comp_left _

variable [ConnectedSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {U : Opens S}

/-- **A triangulation of a marked surface is a maximal family of arcs.**  The arcs are the inner
edges.  Muller's family has the boundary arcs as well: they are the boundary edges of `T`, and they
meet no other arc inside the surface. -/
theorem exists_maximal_arcs (hU : (U : Set S)ᶜ = M) {T : IdealTriangulation U F E}
    (hT : Skein.MullerSkein.IsTriangulation o T) :
    ∃ A : {e // ¬ T.IsBoundaryEdge e} → MarkedSurface.Arc (𝓡∂ 2) M,
      (∀ e, (A e).IsRepresentative (closure (Subtype.val '' T.edgeSet e.1))) ∧
      Function.Injective A ∧ (∀ e e', (A e).Compatible (A e')) ∧
      (∀ B, (∀ e, B.Compatible (A e)) → ∃ e, A e = B) ∧
      ∀ c : C(Circle, U), (∀ z e, c z ∉ T.edgeSet e) → c.Nullhomotopic := by
  obtain ⟨-, -, -, -, -, _, _⟩ := hT
  obtain rfl : U = ⟨(M : Set S)ᶜ, M.finite_toSet.isClosed.isOpen_compl⟩ :=
    Opens.ext (by rw [← compl_compl (U : Set S), hU]; rfl)
  obtain ⟨T', rfl⟩ := IdealTriangulation.exists_toIdealTriangulation_eq M.finite_toSet T
  obtain ⟨A, hA, hmax, hr⟩ := GluedTriangulation.exists_isIdealTriangulation T'
  refine ⟨A, fun e => ?_, hA, fun e e' => ?_, fun B hB => ?_,
    fun c hc => nullhomotopic_of_notMem_edgeSet _ c hc⟩
  · rw [← GluedTriangulation.closedEdge_eq_closure]
    exact hr e
  · by_cases h : A e = A e'
    · exact Or.inl h
    · exact hmax.1 (mem_range_self e) (mem_range_self e') h
  · exact hmax.2 B (by rintro _ ⟨e, rfl⟩; exact hB e)

/-- **Every maximal family of arcs comes from ideal triangles.**  When the marked surface has a
triangulation, each maximal set of arcs that do not meet inside the surface consists of the inner
edges of some ideal triangulation.  Nothing is said here about the smoothness of its triangles. -/
theorem exists_idealTriangulation_of_maximal (hU : (U : Set S)ᶜ = M) {T : IdealTriangulation U F E}
    (hT : Skein.MullerSkein.IsTriangulation o T) {A : Set (MarkedSurface.Arc (𝓡∂ 2) M)}
    (hA : A.Pairwise MarkedSurface.Arc.Compatible) (hmax : ∀ B, (∀ C ∈ A, B.Compatible C) → B ∈ A) :
    ∃ (F' E' : Type) (T' : IdealTriangulation U F' E'), A = {B | ∃ e, ¬ T'.IsBoundaryEdge e ∧
      B.IsRepresentative (closure (Subtype.val '' T'.edgeSet e))} := by
  obtain ⟨-, -, -, -, -, _, _⟩ := hT
  obtain rfl : U = ⟨(M : Set S)ᶜ, M.finite_toSet.isClosed.isOpen_compl⟩ :=
    Opens.ext (by rw [← compl_compl (U : Set S), hU]; rfl)
  obtain ⟨T₀, rfl⟩ := IdealTriangulation.exists_toIdealTriangulation_eq M.finite_toSet T
  obtain ⟨F', E', T', h⟩ := (GluedTriangulation.isIdealTriangulation_iff_exists o T₀ A).1 ⟨hA, hmax⟩
  refine ⟨F', E', T'.toIdealTriangulation, h.trans (Set.ext fun B => ?_)⟩
  simp only [GluedTriangulation.closedEdge_eq_closure]
  exact ⟨fun ⟨e, he⟩ => ⟨e.1, e.2, he⟩, fun ⟨e, he, h⟩ => ⟨⟨e, he⟩, h⟩⟩

end Checks.MullerTriangulation
