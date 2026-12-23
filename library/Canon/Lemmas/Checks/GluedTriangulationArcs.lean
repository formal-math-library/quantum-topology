/-
The arcs of glued triangles are the arcs of an ideal triangulation by isotopy classes of curves.
-/
import Canon.Cluster.SurfaceMatrix
import Canon.Lemmas.MarkedSurface.TaggedArc.RealisationUnique
import Canon.Lemmas.QuantumTrace.Components.Restrict

/-!
# The arcs of glued triangles

Fomin, Shapiro and Thurston take for arcs the isotopy classes of simple curves between marked
points that cut out no unpunctured monogon and no unpunctured digon, and for an ideal
triangulation a maximal set of pairwise compatible arcs (`MarkedSurface.IsIdealTriangulation`).
A triangulation by glued triangles (`Surface.PuncturedIdealTriangulation`) has for arcs the edges
on which two sides lie. Drawn on the surface these are the arcs of an ideal triangulation, each
once, and the remaining edges run in the boundary.

## Main definitions and results

* `Checks.GluedTriangulation.closedEdge T e`: the edge `e` with its ends, drawn on the surface.
* `Checks.GluedTriangulation.exists_isIdealTriangulation`: the arcs form an ideal triangulation.
* `Checks.GluedTriangulation.closedEdge_subset_boundary_iff`: the edges in the boundary are those
  that are no arcs.
-/

open Filter Topology Set Surface
open scoped Manifold

namespace Checks.GluedTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

/-- The *closed edge* `e` on the surface: the image of the sides that lie on `e`, with their
ends. -/
def closedEdge {P : Set S} (T : PuncturedIdealTriangulation S P F E) (e : E) : Set S :=
  {s | ∃ (f : F) (k : Fin 3) (x : stdSimplex ℝ (Fin 3)), T.side f k = e ∧
    (x : Fin 3 → ℝ) (k + 2) = 0 ∧ T.faceMap f x = s}

/-- A point of a closed side is a limit of points of that side which are not its ends. -/
theorem exists_tendsto_of_apply_eq_zero {k : Fin 3} {x : stdSimplex ℝ (Fin 3)}
    (hx : (x : Fin 3 → ℝ) (k + 2) = 0) :
    ∃ u : ℕ → idealTriangle, (∀ n, (u n : Fin 3 → ℝ) (k + 2) = 0) ∧
      Tendsto (fun n => toSimplex (u n)) atTop (𝓝 x) := by
  have hsum : x k + x (k + 1) = 1 := by
    obtain ⟨-, -, -, h⟩ := stdSimplex_coords x
    fin_cases k <;> simp at hx h ⊢ <;> linarith
  have ht : x (k + 1) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    have h0 : 0 ≤ x k := x.2.1 k
    exact ⟨x.2.1 _, by linarith⟩
  obtain ⟨a, ha, hlim⟩ := mem_closure_iff_seq_limit.1 ht
  refine ⟨fun n => FareySet.sideArc k ⟨a n, ha n⟩, fun n => sideAt_add_two k _,
    tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun i => ?_)⟩
  have hi : ∀ k i : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := by decide
  rcases hi k i with rfl | rfl | rfl
  · change Tendsto _ _ (𝓝 (x i))
    rw [show x i = 1 - x (i + 1) by linarith]
    exact (tendsto_const_nhds.sub hlim).congr fun n => (sideAt_self i _).symm
  · exact hlim.congr fun n => (sideAt_add_one k _).symm
  · change Tendsto _ _ (𝓝 (x (k + 2)))
    rw [hx]
    exact tendsto_const_nhds.congr fun n => (sideAt_add_two k _).symm

/-- The closed edge is the closure of the edge of the triangulation of the complement of the
marked points. -/
theorem closedEdge_eq_closure [T2Space S] {P : Set S} (T : PuncturedIdealTriangulation S P F E)
    (e : E) : closedEdge T e = closure (Subtype.val '' T.toIdealTriangulation.edgeSet e) := by
  have := T.finite_faces
  refine Subset.antisymm ?_ (closure_minimal ?_ ?_)
  · rintro _ ⟨f, k, x, hk, hx, rfl⟩
    obtain ⟨u, hu, hux⟩ := exists_tendsto_of_apply_eq_zero hx
    exact mem_closure_of_tendsto (((T.continuous_faceMap f).tendsto x).comp hux)
      (Eventually.of_forall fun n => ⟨_, ⟨f, k, u n, hk, hu n, rfl⟩, rfl⟩)
  · rintro _ ⟨_, ⟨f, k, x, hk, hx, rfl⟩, rfl⟩
    exact ⟨f, k, toSimplex x, hk, hx, rfl⟩
  · have h : closedEdge T e = ⋃ (f : F) (k : Fin 3) (_ : T.side f k = e),
        T.faceMap f '' {x | (x : Fin 3 → ℝ) (k + 2) = 0} := by
      ext s
      simp only [closedEdge, mem_ofPred_eq, mem_iUnion, mem_image, exists_prop]
      constructor
      · rintro ⟨f, k, x, hk, hx, rfl⟩
        exact ⟨f, k, hk, x, hx, rfl⟩
      · rintro ⟨f, k, hk, x, hx, rfl⟩
        exact ⟨f, k, x, hk, hx, rfl⟩
    rw [h]
    refine isClosed_iUnion_of_finite fun f => isClosed_iUnion_of_finite fun k =>
      isClosed_iUnion_of_finite fun _ => (IsClosed.isCompact ?_ |>.image
        (T.continuous_faceMap f)).isClosed
    exact isClosed_eq ((continuous_apply _).comp continuous_subtype_val) continuous_const

variable [T2Space S] [CompactSpace S] [ConnectedSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {M : Finset S} (T : PuncturedIdealTriangulation S (M : Set S) F E)

/-- **The arcs of glued triangles form an ideal triangulation.** The closed edge of every arc of
`T` is a simple curve that represents an arc of the surface, different arcs of `T` are not
isotopic, and together they are a maximal set of pairwise compatible arcs. -/
theorem exists_isIdealTriangulation :
    ∃ A : T.Arc → MarkedSurface.Arc (𝓡∂ 2) M, Function.Injective A ∧
      MarkedSurface.IsIdealTriangulation (range A) ∧
        ∀ a, (A a).IsRepresentative (closedEdge T a.1) := by
  have := T.finite_faces
  have : ConnectedSpace {x : S // x ∉ (↑M : Set S)} := MarkedSurface.connectedSpace_notMem M
  let T₁ : IdealTriangulation {x : S // x ∉ (↑M : Set S)} F E := T.toIdealTriangulation
  obtain ⟨n, ⟨ε⟩⟩ := Finite.exists_equiv_fin F
  let T₀ := T₁.reindexBoth ε.symm (Equiv.refl E)
  have hedge : ∀ e, T₀.edgeSet e = T₁.edgeSet e := fun e => by
    rw [IdealTriangulation.reindexBoth_edgeSet]
    rfl
  have hbdry : ∀ e, T₀.IsBoundaryEdge e ↔ T₁.IsBoundaryEdge e := fun e =>
    (ε.symm.prodCongr (Equiv.refl (Fin 3))).existsUnique_congr fun _ => Iff.rfl
  obtain ⟨G, C, _, _, _, X, _, _, _, p, cusp, U, π, hπ, hL⟩ :=
    FareySet.IdealTriangulation.exists_lift_of_surface T₀
  have := U.isFareyAction
  have hin : ∀ a : T.Arc, U.IsInnerEdge a.1 := fun a => by
    by_contra hi
    exact a.2 ((hbdry _).1 ((MarkedSurface.isBoundaryEdge_iff_not_isInnerEdge U hπ _).2 hi))
  have hclosed : ∀ e, closedEdge T e = closure (Subtype.val '' T₀.edgeSet e) := fun e => by
    rw [closedEdge_eq_closure, hedge]
    rfl
  have hcurve : ∀ a : T.Arc, MarkedSurface.IsSimpleArcCurve (𝓡∂ 2) M (closedEdge T a.1) :=
    fun a => hclosed a.1 ▸ MarkedSurface.isSimpleArcCurve_closure_edgeSet U hπ hL (hin a)
  let A : T.Arc → MarkedSurface.Arc (𝓡∂ 2) M := fun a => .mk _ (hcurve a)
  have hA : ∀ a, (A a).IsRepresentative (closedEdge T a.1) := fun a => ⟨hcurve a, rfl⟩
  choose s hs using fun a : T.Arc => U.exists_label_eq a.1
  have horb : ∀ a, ∃ hi hsim,
      MarkedSurface.arcOrbit U (A a) = FareySet.ArcOrbit.mk (s a) hi hsim := fun a =>
    MarkedSurface.arcOrbit_eq_mk U (hclosed a.1 ▸ hA a)
      (MarkedSurface.hasCuspPair_closure_edgeSet U hπ hL (hin a) (hs a))
  have harcs : MarkedSurface.arcOrbit U '' range A = U.arcs := by
    refine Subset.antisymm ?_ fun o ho => ?_
    · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      obtain ⟨_, _, h⟩ := horb a
      rw [h, U.mk_mem_arcs_iff]
      exact U.isEdge_of_label_eq_some (hs a)
    · obtain ⟨t, hi, hsim, rfl⟩ := o.exists_mk
      obtain ⟨e, he⟩ := U.isEdge_iff_exists.1 (U.mk_mem_arcs_iff.1 ho)
      have hb : ¬ T₁.IsBoundaryEdge e := fun hb =>
        (MarkedSurface.isBoundaryEdge_iff_not_isInnerEdge U hπ e).1 ((hbdry e).2 hb)
          ((U.isInnerPair_iff he).1 hi)
      obtain ⟨_, _, h⟩ := horb ⟨e, hb⟩
      refine ⟨A ⟨e, hb⟩, mem_range_self _, ?_⟩
      rw [h]
      exact FareySet.ArcOrbit.mk_eq_mk_iff.2 (U.exists_smul_eq _ _ _ (hs ⟨e, hb⟩) he)
  refine ⟨A, fun a b hab => ?_, ?_, hA⟩
  · obtain ⟨_, _, h₁⟩ := horb a
    obtain ⟨_, _, h₂⟩ := horb b
    rw [hab, h₂] at h₁
    obtain ⟨g, hg⟩ := FareySet.ArcOrbit.mk_eq_mk_iff.1 h₁
    have h := hs a
    rw [← hg, U.label_smul, hs b] at h
    exact Subtype.ext (Option.some_injective _ h).symm
  · rw [MarkedSurface.isIdealTriangulation_iff_image_arcOrbit U, harcs]
    exact U.maximal_arcs

omit [CompactSpace S] [ConnectedSpace S] in
/-- An edge runs in the boundary of the surface exactly when it is no arc. -/
theorem closedEdge_subset_boundary_iff (e : E) :
    closedEdge T e ⊆ (𝓡∂ 2).boundary S ↔ ¬ ∃ a : T.Arc, a.1 = e := by
  let V : TopologicalSpace.Opens S := ⟨(M : Set S)ᶜ, M.finite_toSet.isClosed.isOpen_compl⟩
  let T₁ : IdealTriangulation V F E := T.toIdealTriangulation
  have h : (¬ ∃ a : T.Arc, a.1 = e) ↔ T₁.IsBoundaryEdge e :=
    ⟨fun h => by_contra fun hb => h ⟨⟨e, hb⟩, rfl⟩, fun hb ⟨a, ha⟩ => a.2 (ha ▸ hb)⟩
  rw [h, ← T₁.forall_coe_mem_boundary_iff, closedEdge_eq_closure,
    (Brouwer.isClosed_manifoldBoundary (𝓡∂ 2)).closure_subset_iff, image_subset_iff]
  rfl

end Checks.GluedTriangulation
