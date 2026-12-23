import Canon.DefectTQFT.HQFT.TuraevViro
import Canon.DefectTQFT.HQFT.TuraevViro.Cylinder
import Canon.DefectTQFT.HQFT.TuraevViro.Witnesses.TorusCovering
import Canon.DefectTQFT.RelativeStateSum.Sanity
import Canon.Lemmas.AlgebraicTopology.HQFT.HomIso
import Canon.Lemmas.DefectTQFT.HQFT.SphereCobordism
import Canon.Lemmas.DefectTQFT.HQFT.TrivialTheory
import Canon.Lemmas.DefectTQFT.Orbifold.SphereTriangulation
import Canon.Lemmas.DefectTQFT.RelativeStateSum
import Canon.Lemmas.DefectTQFT.StateSum.EndTriangles
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.SurfaceModel
import Canon.Lemmas.DefectTQFT.TuraevViro.UnitModel
import Canon.Lemmas.FurtherTheory.DefectTQFT.ChiralTorus
import Canon.Lemmas.FurtherTheory.DefectTQFT.ColourSystem
import Canon.Lemmas.FurtherTheory.DefectTQFT.FlatLines
import Canon.Lemmas.FurtherTheory.DefectTQFT.LensCobordism
import Canon.Lemmas.FurtherTheory.DefectTQFT.PermThreeRep
import Canon.Lemmas.FurtherTheory.DefectTQFT.SignCategory
import Canon.Lemmas.FurtherTheory.DefectTQFT.SphereStateSum
import Canon.Lemmas.FurtherTheory.DefectTQFT.SphereValue
import Canon.Lemmas.FurtherTheory.SmoothTriangulation.Exists
import Canon.Lemmas.HQFT.StateSum.Closed.EdgeHolonomy
import Canon.Lemmas.HQFT.StateSum.Cylinder.CollarEnds
import Canon.Lemmas.HQFT.StateSum.Degree
import Canon.Lemmas.HQFT.StateSum.Existence.Union
import Canon.Lemmas.HQFT.StateSum.Renumber
import Canon.Lemmas.HQFT.VacuumHQFT
import Canon.Lemmas.Manifold.FundamentalCycleRigid
import Canon.Lemmas.FurtherNotions.TuraevViro.FlatLabels
import Canon.Lemmas.FurtherNotions.TuraevViro.SurfaceSpaces
import Canon.Lemmas.SimplicialComplex.PLHomeomorphic
import Canon.Lemmas.TensorCat.VecG.SemisimpleSpherical
import Canon.Lemmas.Triangulation.BoundarySigns
import Canon.Lemmas.Triangulation.TwistedBoundary
import Canon.StateSum.Invariant.Sanity

/-!
# Tests for the Turaev–Viro theory

* The 3-sphere with the boundary of the 4-simplex is a triangulated cobordism between empty
  surfaces, but not with all signs reversed; the two ends of a triangulated cobordism have
  disjoint vertices over their own.  Signs and ends are determined by the triangulation.
* Labels are flat, homotopic maps have the same, and for all choices of paths they are the
  holonomies of the homotopic maps that send every edge to a loop.  The edges of a subcomplex have
  the labels of the restricted map.
* It is the state sum of the ordered complex of the triangulation.
* Between empty surfaces the state sum with labels is that of Turaev and Virelizier of the closed
  manifold with these holonomies, for the orientation of the cobordism.
* For any homomorphism to the group and any loops at the vertices the state sum of the sphere is the
  inverse of the dimension of the component of degree one, for every graded category, whatever the
  dimensions of its simple objects.
* For the lines of a finite group, whatever the labels, both bases have colourings between which the
  state sum is not zero.
* Without labels this is the inverse of the dimension of the category, with five vertices and with
  six: `1 / 2` for two lines of dimensions `1` and `-1`, and `1 / 6` for the representations of the
  symmetric group on three letters.  A Turaev–Viro theory takes this value.
* The torus over itself, with the lines of `(ℤ / 3)³`, twisted by a cocycle, and the labels of its
  covering by `ℝ³`, has a state sum that is not real, so labels and orientation matter.
* The lens space `L(4, 1)`, with the lines of the cyclic group of order four, twisted by a cocycle,
  has `(1 + i) / 2` for all triangulations, and a Turaev–Viro theory takes this value.
* A triangulation is a subcomplex of itself along the identity alone, and not of itself with an
  edge reversed, but the numbers of vertices that no edge joins may be exchanged; a triangulation
  and any renumbering of it are the two ends of a triangulated cylinder.
* With square roots the state sum of a cobordism is Balsam and Kirillov's operator, with half
  weights on both bases, in rescaled bases of the spaces of the bases.
* The value on a triangulated closed manifold is the invariant of Barrett and Westbury.
* **The space of a surface** has as its dimension the rank of the state sum of every triangulated
  cylinder, and this state sum is idempotent.  For two triangulations of the surface the cylinder
  between them carries the one image bijectively onto the other.
* **One theory**: two theories of one family are isomorphic if triangulations of the two bases of a
  cobordism extend to it, as they do by Whitehead's theorem.
* **Projectors**: for the vector spaces graded by a finite group, with any 3-cocycle, every state
  sum of a cylinder from a triangulation to itself is idempotent, and for the 2-sphere it has rank
  one.
* **`Z(S²) = k`**: for the graded vector spaces of any finite group the space of the 2-sphere is a
  line, since the state sum of every triangulated cylinder over the boundary of the tetrahedron
  has rank one.
* **Higher genus**: for the vector spaces graded by a finite group the space of a connected surface
  has as its dimension the number of homomorphisms from the fundamental group up to conjugation, so
  that of the torus has dimension eight for the symmetric group on three letters.
* For the vector spaces the trivial theory is the theory of Turaev and Viro, and every surface
  has a triangulated cylinder over each `C¹` triangulation.
* A theory that vanishes on all non-empty cobordisms is not one of Turaev and Viro, and no theory
  is one for an empty or incomplete family or one with two isomorphic members.
* The target plays no part: the notion is stable under pullback along maps of targets, and a theory
  without target that is regarded as one with target `X` satisfies it exactly if it did before.
-/

noncomputable section

universe u w w' v' v'' v₁ u₁

open CategoryTheory MonoidalCategory TensorCat HQFT groupCohomology
open FurtherTheory (IsGradedColours PermThreeRep SignCategory fusionStateSum fusionStateSum_eq
  isGradedColours_of_existsUnique isGradedColours_of_isGFusion)
open scoped Manifold

namespace DefectTQFT.TuraevViroSanity

section Labels

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x →* G) {M : Type u} [TopologicalSpace M] (T : TriangulationB M)

/-- **Labels are flat.**  The label of `i < l` is that of `i < j` times that of `j < l`. -/
theorem edgeLabel_flat (g : C(M, X)) (δ : ∀ v, Path (g (T.vertex v)) x)
    (t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    edgeLabel φ T g δ t.edge1 = edgeLabel φ T g δ t.edge2 * edgeLabel φ T g δ t.edge0 := by
  have h := HQFT.StateSum.edgeDegree_trans (.refl _) T g δ t.2.2.2
  have e0 := HQFT.StateSum.edgeDegree_of_mem (.refl _) T g δ t.edge0.2.2
  have e1 := HQFT.StateSum.edgeDegree_of_mem (.refl _) T g δ t.edge1.2.2
  have e2 := HQFT.StateSum.edgeDegree_of_mem (.refl _) T g δ t.edge2.2.2
  exact (congrArg φ (inv_injective (e1.symm.trans (h.trans ((congrArg₂ (· * ·) e0 e2).trans
    (mul_inv_rev _ _).symm))))).trans (map_mul φ _ _)

/-- **The homotopy class.**  Homotopic maps have the same labels, for the paths moved along the
homotopy. -/
theorem edgeLabel_homotopy {g g' : C(M, X)} (H : g.Homotopy g')
    (δ : ∀ v, Path (g' (T.vertex v)) x) :
    edgeLabel φ T g (fun v => (H.evalAt (T.vertex v)).trans (δ v)) = edgeLabel φ T g' δ := by
  funext e
  refine congrArg φ (HQFT.StateSum.concatMk_congr (Path.Homotopic.Quotient.eq.1 ?_))
  have h := Path.Homotopic.Quotient.eq.2
    (Path.Homotopic.map_trans_evalAt H (T.edgePath (v := e.1.1) (w := e.1.2) e.2.2))
  simp only [Path.trans_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc] at h ⊢
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (Path.map _ _)), h,
    Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc
      (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk (H.evalAt _))),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- **Edges that go to loops.**  The labels of a map are, for all choices of paths, the holonomies
of the homotopic maps that send every edge to a loop. -/
theorem exists_edgeLabel_eq_iff [PathConnectedSpace X] (φ : FundamentalGroup.Concat X x ≃* G)
    (g : C(M, X)) (α : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G) :
    (∃ δ, edgeLabel (φ : FundamentalGroup.Concat X x →* G) T g δ = α) ↔
      ∃ g', g.Homotopic g' ∧ HasEdgeHolonomy T g' φ α := by
  classical
  refine ⟨?_, fun ⟨g', ⟨H⟩, hα⟩ => ?_⟩
  · rintro ⟨δ, rfl⟩
    obtain ⟨g', H, hH⟩ := T.exists_homotopy_drag g δ
    choose hx hδ using hH
    exact ⟨g', ⟨H⟩, fun e => ⟨_, fun t => rfl,
      (HQFT.StateSum.holonomy_evalAt φ H (hx _) (hx _) _).symm.trans
        (HQFT.StateSum.holonomy_congr φ g (hδ _) (hδ _) (.refl _))⟩⟩
  · have key : ∀ {a b : X} (ha : a = x) (hb : b = x) (q : Path a b),
        ((((Path.refl x).cast ha rfl).symm.trans q).trans ((Path.refl x).cast hb rfl)).Homotopic
          (q.cast ha.symm hb.symm) := by
      rintro _ _ rfl rfl q
      exact (Path.Homotopic.trans_refl _).trans (Path.Homotopic.refl_trans _)
    refine ⟨_, (edgeLabel_homotopy _ T H fun v => if h : g' (T.vertex v) = x then
      (Path.refl x).cast h rfl else PathConnectedSpace.somePath _ _).trans (funext fun e => ?_)⟩
    obtain ⟨q, hq, hqα⟩ := hα e
    have h₀ : g' (T.vertex e.1.1) = x := by simpa using (hq 0).symm
    have h₁ : g' (T.vertex e.1.2) = x := by simpa using (hq 1).symm
    rw [← hqα, edgeLabel, dif_pos h₀, dif_pos h₁]
    obtain rfl : q = ((T.edgePath (v := e.1.1) (w := e.1.2) e.2.2).map g'.continuous).cast h₀.symm
      h₁.symm := Path.ext (funext hq)
    exact congrArg φ (HQFT.StateSum.concatMk_congr (key h₀ h₁ _))

variable {T} in
/-- **The labels of a base.**  The edges of a subcomplex have the labels of the restricted map, for
paths that are homotopic to those of the triangulation. -/
theorem edgeLabel_edge {Z : Type u} [TopologicalSpace Z] {f : M → Z} (hf : Continuous f)
    {T' : TriangulationB Z} {ι : Fin T.numVertices → Fin T'.numVertices}
    (h : IsSubtriangulation f T T' ι) {g : C(M, X)} {g' : C(Z, X)} (hg : ∀ m, g m = g' (f m))
    {δ : ∀ v, Path (g (T.vertex v)) x} {δ' : ∀ v, Path (g' (T'.vertex v)) x}
    (hδ : ∀ v, ∃ h, ((δ' (ι v)).cast h rfl).Homotopic (δ v))
    (e : T.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    edgeLabel φ T' g' δ' (h.edge e) = edgeLabel φ T g δ e := by
  have h' := HQFT.StateSum.edgeDegree_map (.refl _) (f := ⟨f, hf⟩) h.injective h.mem h.apply g' g
    hg δ δ' hδ e.2.2
  rw [HQFT.StateSum.edgeDegree_of_mem (.refl _) T g δ e.2.2] at h'
  exact congrArg φ (inv_injective ((HQFT.StateSum.edgeDegree_of_mem (.refl _) T' g' δ'
    (h.edge e).2.2).symm.trans h'))

/-- **The constant map.**  Its label of the edge `i < j` is the inverse of the loop at `i` times
the loop at `j`: labels change by moving the vertices round loops. -/
theorem edgeLabel_const (c : Fin T.numVertices → Path x x)
    (e : T.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    edgeLabel φ T (ContinuousMap.const M x) c e =
      (φ (FundamentalGroup.Concat.mk (c e.1.1)))⁻¹ * φ (FundamentalGroup.Concat.mk (c e.1.2)) := by
  refine Eq.trans ?_ ((map_mul φ _ _).trans (congrArg (· * _) (map_inv φ _)))
  refine congrArg φ (HQFT.StateSum.concatMk_congr (Path.Homotopic.hcomp ?_ (.refl _)))
  exact ⟨Path.Homotopy.transRefl _⟩

end Labels

section General

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {C : Type u₁}
  [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C]

/-- A subcomplex carries vertices to vertices. -/
theorem isSubtriangulation_vertex {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    {f : Y → Z} (hf : Continuous f) {T₀ : TriangulationB Y} {T : TriangulationB Z}
    {ι : Fin T₀.numVertices → Fin T.numVertices} (h : IsSubtriangulation f T₀ T ι)
    (a : Fin T₀.numVertices) : T.vertex (ι a) = f (T₀.vertex a) :=
  HQFT.StateSum.vertex_eq_apply (f := ⟨f, hf⟩) h.apply h.injective a

/-- **The ends.**  The vertices of the incoming base lie over the incoming base, those of the
outgoing one over the outgoing one, and no vertex is in both. -/
theorem cobordismTriangulation_vertex {W : XCobordism.{u} X x 2}
    {T₀ : TriangulationB W.xBase₀.M} {T₁ : TriangulationB W.xBase₁.M}
    (F : CobordismTriangulation W T₀ T₁) (a : Fin T₀.numVertices) (b : Fin T₁.numVertices) :
    F.T.vertex (F.ι₀ a) = W.incl₀ (T₀.vertex a) ∧ F.T.vertex (F.ι₁ b) = W.incl₁ (T₁.vertex b) ∧
      F.ι₀ a ≠ F.ι₁ b := by
  have h₀ := isSubtriangulation_vertex W.isClosedEmbedding₀.continuous F.isSubtriangulation₀ a
  have h₁ := isSubtriangulation_vertex W.isClosedEmbedding₁.continuous F.isSubtriangulation₁ b
  refine ⟨h₀, h₁, fun h => ?_⟩
  exact Set.disjoint_left.1 W.disjoint_range ⟨_, rfl⟩
    ⟨_, (h₁.symm.trans ((congrArg F.T.vertex h).symm.trans h₀))⟩

/-- **The ends are whole subcomplexes.**  Triangles of a base are triangles of the cobordism and
two vertices joined by an edge of a base are in the same order in the cobordism. -/
theorem cobordismTriangulation_edge {W : XCobordism.{u} X x 2}
    {T₀ : TriangulationB W.xBase₀.M} {T₁ : TriangulationB W.xBase₁.M}
    (F : CobordismTriangulation W T₀ T₁) {a b : Fin T₀.numVertices} (h : a < b)
    (hab : {a, b} ∈ T₀.faces) : F.ι₀ a < F.ι₀ b ∧ {F.ι₀ a, F.ι₀ b} ∈ F.T.faces := by
  refine ⟨F.isSubtriangulation₀.lt a b h hab, ?_⟩
  simpa [Finset.image_insert, Finset.image_singleton] using F.isSubtriangulation₀.mem _ hab

/-- **The triangulation is the only choice.**  Two triangulated cobordisms with the same
triangulation, of class `C¹`, are equal: it determines the signs and the maps of vertices. -/
theorem cobordismTriangulation_ext {W : XCobordism.{u} X x 2} {T₀ : TriangulationB W.xBase₀.M}
    {T₁ : TriangulationB W.xBase₁.M} {F F' : CobordismTriangulation W T₀ T₁}
    (hF : F.T.IsOfClass (𝓡∂ 3) 1) (h : F.T = F'.T) : F = F' := by
  obtain ⟨T, ε, hε, ι₀, ι₁, h₀, h₁⟩ := F
  obtain ⟨T', ε', hε', ι₀', ι₁', h₀', h₁'⟩ := F'
  obtain rfl : T = T' := h
  obtain rfl : ε' = ε := hF.signs_unique hε hε'
  obtain rfl : ι₀ = ι₀' := funext fun a => T.vertex_injective
    ((isSubtriangulation_vertex W.isClosedEmbedding₀.continuous h₀ a).trans
      (isSubtriangulation_vertex W.isClosedEmbedding₀.continuous h₀' a).symm)
  obtain rfl : ι₁ = ι₁' := funext fun a => T.vertex_injective
    ((isSubtriangulation_vertex W.isClosedEmbedding₁.continuous h₁ a).trans
      (isSubtriangulation_vertex W.isClosedEmbedding₁.continuous h₁' a).symm)
  rfl

/-- **One state sum.**  It is that of the ordered complex of the triangulation, with the inverses of
the labels as degrees. -/
theorem labelledStateSum_eq_fusionStateSum {G : Type w'} [Group G] {J : Type*}
    (S : J → {Y : C // IsSimpleObject k Y}) (I : G → Finset J)
    {W : XCobordism.{u} X x 2} {T₀ : TriangulationB W.xBase₀.M} {T₁ : TriangulationB W.xBase₁.M}
    (F : CobordismTriangulation W T₀ T₁) (φ : FundamentalGroup.Concat X x →* G)
    (δ : ∀ v, Path (W.charMap (F.T.vertex v)) x) :
    F.labelledStateSum φ δ S I =
      fusionStateSum k S I F.T.complex.toPreAbstractSimplicialComplex
        (fun e => (edgeLabel φ F.T W.charMap δ e)⁻¹) (F.T.signedOrderings fun t => -F.sign t)
        T₀.complex.toPreAbstractSimplicialComplex
        (fun e => (edgeLabel φ F.T W.charMap δ (F.isSubtriangulation₀.edge e))⁻¹) F.ι₀
        T₁.complex.toPreAbstractSimplicialComplex
        (fun e => (edgeLabel φ F.T W.charMap δ (F.isSubtriangulation₁.edge e))⁻¹) F.ι₁ :=
  rfl

/-- For representatives of the simple objects, sorted by degrees, the state sum is the weighted sum
over the colourings that restrict to those of the two bases; the degree of an edge is the inverse of
its label. -/
theorem labelledStateSum_eq {G : Type w'} [Group G] {J : Type*}
    {S : J → {Y : C // IsSimpleObject k Y}} {I : G → Finset J} (h : IsGradedColours k S I)
    {W : XCobordism.{u} X x 2} {T₀ : TriangulationB W.xBase₀.M} {T₁ : TriangulationB W.xBase₁.M}
    (F : CobordismTriangulation W T₀ T₁) (φ : FundamentalGroup.Concat X x →* G)
    (δ : ∀ v, Path (W.charMap (F.T.vertex v)) x) :
    F.labelledStateSum φ δ S I =
      relativeStateSum k S (I 1) F.T.complex.toPreAbstractSimplicialComplex
        (fun e => I (edgeLabel φ F.T W.charMap δ e)⁻¹) (F.T.signedOrderings fun t => -F.sign t)
        T₀.complex.toPreAbstractSimplicialComplex
        (fun e => I (edgeLabel φ F.T W.charMap δ (F.isSubtriangulation₀.edge e))⁻¹) F.ι₀
        T₁.complex.toPreAbstractSimplicialComplex
        (fun e => I (edgeLabel φ F.T W.charMap δ (F.isSubtriangulation₁.edge e))⁻¹) F.ι₁ :=
  (labelledStateSum_eq_fusionStateSum S I F φ δ).trans (fusionStateSum_eq h ..)

/-- The state sum of a triangulated cobordism between empty surfaces, for a category with the simple
objects `S a` of degree `a`: the only entry of the matrix. -/
def closedStateSum {G : Type w'} [Group G] {n : G → ℕ} {W : XCobordism.{u} X x 2}
    (h₀ : IsEmpty W.xBase₀.M) (h₁ : IsEmpty W.xBase₁.M)
    {T₀ : TriangulationB W.xBase₀.M} {T₁ : TriangulationB W.xBase₁.M}
    (F : CobordismTriangulation W T₀ T₁) (φ : FundamentalGroup.Concat X x →* G)
    (δ : ∀ v, Path (W.charMap (F.T.vertex v)) x)
    (S : ∀ a, Fin (n a) → {Y : C // IsSimpleObject k Y}) : k :=
  F.labelledStateSum φ δ (fun j : Σ a, Fin (n a) => S j.1 j.2)
    (fun a => (Finset.univ : Finset (Fin (n a))).map ⟨Sigma.mk a, sigma_mk_injective⟩)
    ⟨fun e => (h₁.false (T₁.vertex e.1.1)).elim, fun t => (h₁.false (T₁.vertex t.1.1)).elim⟩
    ⟨fun e => (h₀.false (T₀.vertex e.1.1)).elim, fun t => (h₀.false (T₀.vertex t.1.1)).elim⟩

/-- **Closed manifolds.**  Between empty surfaces the state sum is `HQFT.gradedStateSum` for the
orientation of the cobordism and the labels of its edges. -/
theorem closedStateSum_eq {G : Type w'} [Group G] {γ : Grading G C} (hγ : γ.IsGFusion k)
    {n : G → ℕ} {S : ∀ a, Fin (n a) → {Y : C // IsSimpleObject k Y}}
    (hS : ∀ a, γ.IsRepresentativeSimples k a fun i => (S a i : C)) {W : XCobordism.{u} X x 2}
    (h₀ : IsEmpty W.xBase₀.M) (h₁ : IsEmpty W.xBase₁.M)
    {T₀ : TriangulationB W.xBase₀.M} {T₁ : TriangulationB W.xBase₁.M}
    (F : CobordismTriangulation W T₀ T₁) (o : F.T.Orientation 3) (ho : o.sign = F.sign)
    (hK : F.T.complex.toPreAbstractSimplicialComplex.IsSingularManifold)
    (φ : FundamentalGroup.Concat X x →* G) (δ) :
    closedStateSum h₀ h₁ F φ δ S = gradedStateSum k n (fun a i => (S a i : C))
      (fun a i => (S a i).2) F.T o (edgeLabel φ F.T W.charMap δ) := by
  rw [closedStateSum]
  rw [labelledStateSum_eq (isGradedColours_of_isGFusion hγ hS)]
  have hzero : ∀ {M : Type u} [TopologicalSpace M] [IsEmpty M] (T : TriangulationB M),
      T.numVertices = 0 := fun T => by
    by_contra hn
    exact IsEmpty.false (T.vertex ⟨0, Nat.pos_of_ne_zero hn⟩)
  have key : ∀ (α : F.T.complex.toPreAbstractSimplicialComplex.OrdEdge → G) (m₀ m₁ : ℕ),
      m₀ = 0 → m₁ = 0 →
      ∀ (K₀ : PreAbstractSimplicialComplex (Fin m₀)) (K₁ : PreAbstractSimplicialComplex (Fin m₁))
        (A₀ : K₀.OrdEdge → Finset (Σ a, Fin (n a))) (A₁ : K₁.OrdEdge → Finset (Σ a, Fin (n a)))
        (f₀ : Fin m₀ → Fin F.T.numVertices) (f₁ : Fin m₁ → Fin F.T.numVertices)
        (a : Colouring k (fun j : Σ a, Fin (n a) => S j.1 j.2) K₀ A₀)
        (b : Colouring k (fun j : Σ a, Fin (n a) => S j.1 j.2) K₁ A₁),
      relativeStateSum k (fun j : Σ a, Fin (n a) => S j.1 j.2)
          ((Finset.univ : Finset (Fin (n 1))).map ⟨Sigma.mk 1, sigma_mk_injective⟩)
          F.T.complex.toPreAbstractSimplicialComplex
          (fun e => (Finset.univ : Finset (Fin (n (α e)⁻¹))).map
            ⟨Sigma.mk (α e)⁻¹, sigma_mk_injective⟩)
          (F.T.signedOrderings fun t => -F.sign t) K₀ A₀ f₀ K₁ A₁ f₁ b a =
        gradedStateSum k n (fun a i => (S a i : C)) (fun a i => (S a i).2) F.T o α := by
    rintro α _ _ rfl rfl K₀ K₁ A₀ A₁ f₀ f₁ a b
    rw [← ho]
    exact FurtherTheory.relativeStateSum_eq_gradedStateSum S F.T o hK α K₀ K₁ A₀ A₁ f₀ f₁ a b
  exact key _ _ _ (hzero T₀) (hzero T₁) _ _ _ _ _ _ _ _

/-- For one object of each isomorphism class the state sum is the weighted sum over all
colourings that restrict to those of the two bases. -/
theorem stateSum_eq {n : ℕ} {S : Fin n → {Y : C // IsSimpleObject k Y}}
    (hC : IsSemisimpleSpherical k C)
    (hS : ∀ Y : C, IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ (S i : C)))
    {W : XCobordism.{u} X x 2} {T₀ : TriangulationB W.xBase₀.M} {T₁ : TriangulationB W.xBase₁.M}
    (F : CobordismTriangulation W T₀ T₁) :
    F.stateSum S = relativeStateSum k S Finset.univ
      F.T.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ)
      (F.T.signedOrderings fun s => -F.sign s)
      T₀.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ) F.ι₀
      T₁.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ) F.ι₁ := by
  let F' : CobordismTriangulation (W.map (ContinuousMap.const X PUnit.unit.{1}) rfl) T₀ T₁ :=
    { F with }
  exact labelledStateSum_eq (isGradedColours_of_existsUnique Unit hC hS) F' 1 fun _ => .refl _

open Classical in
/-- **Half weights at the bases, as in Definition 4.2.**  With `r ^ 2` the inverse of the
dimension and square roots `δ` of those of the objects, the state sum is the operator that gives
a vertex of either base `r` and an edge of either base `δ`, conjugated by the diagonal matrices
of these weights. -/
theorem stateSum_mul_halfWeight {n : ℕ} (S : Fin n → {Y : C // IsSimpleObject k Y})
    (hC : IsSemisimpleSpherical k C)
    (hS : ∀ Y : C, IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ (S i : C)))
    {W : XCobordism.{u} X x 2} {T₀ : TriangulationB W.xBase₀.M} {T₁ : TriangulationB W.xBase₁.M}
    (F : CobordismTriangulation W T₀ T₁) (r : k)
    (hr : r ^ 2 = (PivotalCategoryB.categoryDim k fun i => (S i : C))⁻¹) (δ : Fin n → k)
    (hδ : ∀ j, δ j * δ j = _root_.StateSum.sphericalTrace k (S j : C) (𝟙 _))
    (c₁ : SurfaceColouring S T₁) (c₀ : SurfaceColouring S T₀) :
    F.stateSum S c₁ c₀ * (r ^ T₁.numVertices * ∏ᶠ e, δ (c₁.1 e).1) =
      RelativeStateSumSanity.halfWeightSum S (K := F.T.complex.toPreAbstractSimplicialComplex) r δ
          (fun _ => Finset.univ)
          (F.T.signedOrderings fun s => -F.sign s) (fun _ => Finset.univ) F.ι₀
          (fun _ => Finset.univ) F.ι₁ c₁ c₀ *
        (r ^ T₀.numVertices * ∏ᶠ e, δ (c₀.1 e).1) := by
  have h := RelativeStateSumSanity.relativeStateSum_mul_halfWeight S
    (K := F.T.complex.toPreAbstractSimplicialComplex)
    (K₀ := T₀.complex.toPreAbstractSimplicialComplex)
    (K₁ := T₁.complex.toPreAbstractSimplicialComplex)
    Finset.univ r (by rw [colourDim_univ]; exact hr) δ hδ (fun _ => Finset.univ)
    (F.T.signedOrderings fun s => -F.sign s) (fun _ => Finset.univ) F.ι₀ (fun _ => Finset.univ)
    F.ι₁
    ⟨fun e => ⟨(F.ι₀ e.1.1, F.ι₀ e.1.2), F.isSubtriangulation₀.lt _ _ e.2.1 e.2.2,
        by simpa using F.isSubtriangulation₀.mem _ e.2.2⟩, fun e e' he => Subtype.ext (Prod.ext
      (F.isSubtriangulation₀.injective (congrArg (fun d => d.1.1) he))
      (F.isSubtriangulation₀.injective (congrArg (fun d => d.1.2) he)))⟩ (fun _ => rfl)
    ⟨fun e => ⟨(F.ι₁ e.1.1, F.ι₁ e.1.2), F.isSubtriangulation₁.lt _ _ e.2.1 e.2.2,
        by simpa using F.isSubtriangulation₁.mem _ e.2.2⟩, fun e e' he => Subtype.ext (Prod.ext
      (F.isSubtriangulation₁.injective (congrArg (fun d => d.1.1) he))
      (F.isSubtriangulation₁.injective (congrArg (fun d => d.1.2) he)))⟩ (fun _ => rfl)
    (fun a b he => (cobordismTriangulation_vertex F a.1.1 b.1.1).2.2
      (congrArg (fun d => d.1.1) he)) ?_ c₁ c₀
  · rw [stateSum_eq hC hS]
    rwa [Fintype.card_fin, Fintype.card_fin] at h
  · exact Fintype.card_sum.symm.le.trans (Fintype.card_le_of_injective (Sum.elim F.ι₀ F.ι₁)
      (F.isSubtriangulation₀.injective.sumElim F.isSubtriangulation₁.injective fun a b =>
        (cobordismTriangulation_vertex F a b).2.2))

/-- **No objects.**  Without simple objects the dimension is zero and no theory is one of Turaev
and Viro. -/
theorem not_isTuraevViroTheory_of_isEmpty (S : Fin 0 → {Y : C // IsSimpleObject k Y})
    (H : HQFT.{u} X x 2 k) : ¬ IsTuraevViroTheory S H := fun h =>
  h.2.1 (finsum_of_isEmpty _)

/-- **An incomplete family.**  A simple object isomorphic to none of the family refutes the
notion. -/
theorem not_isTuraevViroTheory_of_missing {n : ℕ} (S : Fin n → {Y : C // IsSimpleObject k Y})
    (H : HQFT.{u} X x 2 k) {Y : C} (hY : IsSimpleObject k Y)
    (hS : ∀ i, IsEmpty (Y ≅ (S i : C))) : ¬ IsTuraevViroTheory S H := fun h =>
  let ⟨i, hi, _⟩ := h.2.2.1 Y hY
  (hS i).false hi.some

/-- **A repeated object.**  A family with two isomorphic members refutes the notion. -/
theorem not_isTuraevViroTheory_of_iso {n : ℕ} (S : Fin n → {Y : C // IsSimpleObject k Y})
    (H : HQFT.{u} X x 2 k) {i j : Fin n} (hij : i ≠ j) (e : (S i : C) ≅ S j) :
    ¬ IsTuraevViroTheory S H := fun h =>
  hij ((h.2.2.1 (S i) (S i).2).unique ⟨Iso.refl _⟩ ⟨e⟩)

/-- Every triangulation of the empty surface is of class `C¹`. -/
theorem isOfClass_of_isEmpty {M : XManifold.{u} X x 2} (hM : IsEmpty M.M)
    (T : TriangulationB M.M) : T.IsOfClass (𝓡 2) 1 :=
  ⟨le_rfl, fun _ hs => (hM.false (T.vertex (T.nonempty_of_mem _ hs).choose)).elim⟩

/-- **The value on a closed manifold** is the state sum of any `C¹` triangulation of it. -/
theorem closed_value {n : ℕ} {S : Fin n → {Y : C // IsSimpleObject k Y}} {H : HQFT.{u} X x 2 k}
    (h : IsTuraevViroTheory S H) (W : XCobordism.{u} X x 2) (h₀ : IsEmpty W.xBase₀.M)
    (h₁ : IsEmpty W.xBase₁.M) {T₀ : TriangulationB W.xBase₀.M} {T₁ : TriangulationB W.xBase₁.M}
    (F : CobordismTriangulation W T₀ T₁) (hF : F.T.IsOfClass (𝓡∂ 3) 1)
    (c₀ : SurfaceColouring S T₀) (c₁ : SurfaceColouring S T₁) :
    H.unitIso _ h₁ (H.τ W ((H.unitIso _ h₀).symm 1)) = F.stateSum S c₁ c₀ := by
  have hT₀ := isOfClass_of_isEmpty h₀ T₀
  have hT₁ := isOfClass_of_isEmpty h₁ T₁
  obtain ⟨-, -, -, emb, -, -, hτ, -, -, hE⟩ := h
  have : IsEmpty (Fin T₀.numVertices) := ⟨fun v => h₀.false (T₀.vertex v)⟩
  have : Subsingleton (SurfaceColouring S T₀) :=
    ⟨fun c c' => Sigma.ext (funext fun e => isEmptyElim e.1.1)
      (Function.hfunext rfl fun t => isEmptyElim t.1.1)⟩
  rw [← hE _ T₁ hT₁ h₁ _ c₁, hτ W T₀ T₁ hT₀ hT₁ F hF, Matrix.mulVec, dotProduct,
    Fintype.sum_subsingleton _ c₀, hE _ T₀ hT₀ h₀, LinearEquiv.apply_symm_apply, mul_one]

/-- **One theory.**  Two Turaev–Viro theories of one family agree on every triangulated cobordism
between empty surfaces. -/
theorem closed_value_unique {n : ℕ} {S : Fin n → {Y : C // IsSimpleObject k Y}}
    {H H' : HQFT.{u} X x 2 k} (h : IsTuraevViroTheory S H) (h' : IsTuraevViroTheory S H')
    (W : XCobordism.{u} X x 2) (h₀ : IsEmpty W.xBase₀.M) (h₁ : IsEmpty W.xBase₁.M)
    {T₀ : TriangulationB W.xBase₀.M} {T₁ : TriangulationB W.xBase₁.M}
    (F : CobordismTriangulation W T₀ T₁) (hF : F.T.IsOfClass (𝓡∂ 3) 1)
    (c₀ : SurfaceColouring S T₀) (c₁ : SurfaceColouring S T₁) :
    H.unitIso _ h₁ (H.τ W ((H.unitIso _ h₀).symm 1)) =
      H'.unitIso _ h₁ (H'.τ W ((H'.unitIso _ h₀).symm 1)) :=
  (closed_value h W h₀ h₁ F hF c₀ c₁).trans
    (closed_value h' W h₀ h₁ F hF c₀ c₁).symm

/-- **Barrett and Westbury.**  The value on a triangulated closed manifold is their invariant of
the triangulation, the tetrahedra with the signs opposite to those of the orientation. -/
theorem closed_value_eq_invariant {n : ℕ} {S : Fin n → {Y : C // IsSimpleObject k Y}}
    {H : HQFT.{u} X x 2 k} (h : IsTuraevViroTheory S H)
    (W : XCobordism.{u} X x 2) (h₀ : IsEmpty W.xBase₀.M) (h₁ : IsEmpty W.xBase₁.M)
    {T₀ : TriangulationB W.xBase₀.M} {T₁ : TriangulationB W.xBase₁.M}
    (F : CobordismTriangulation W T₀ T₁) (hF : F.T.IsOfClass (𝓡∂ 3) 1)
    (hK : F.T.complex.toPreAbstractSimplicialComplex.IsSingularManifold)
    (hP : F.T.complex.toPreAbstractSimplicialComplex.IsOrientation
      (F.T.signedOrderings fun s => -F.sign s))
    (c₀ : SurfaceColouring S T₀) (c₁ : SurfaceColouring S T₁) :
    H.unitIso _ h₁ (H.τ W ((H.unitIso _ h₀).symm 1)) =
      StateSum.invariant k (Set.range S) F.T.complex.toPreAbstractSimplicialComplex
        (F.T.signedOrderings fun s => -F.sign s) := by
  have key : ∀ (n₀ n₁ : ℕ), n₀ = 0 → n₁ = 0 →
      ∀ (K₀ : PreAbstractSimplicialComplex (Fin n₀)) (K₁ : PreAbstractSimplicialComplex (Fin n₁))
        (f₀ : Fin n₀ → Fin F.T.numVertices) (f₁ : Fin n₁ → Fin F.T.numVertices)
        (a : Colouring k S K₀ fun _ => Finset.univ) (b : Colouring k S K₁ fun _ => Finset.univ),
      relativeStateSum k S Finset.univ
          F.T.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ)
          (F.T.signedOrderings fun s => -F.sign s) K₀ (fun _ => Finset.univ) f₀ K₁
          (fun _ => Finset.univ) f₁ b a =
        StateSum.invariant k (Set.range S) F.T.complex.toPreAbstractSimplicialComplex
          (F.T.signedOrderings fun s => -F.sign s) := by
    rintro _ _ rfl rfl K₀ K₁ f₀ f₁ a b
    obtain rfl : K₀ = ⊥ := by
      ext s
      exact ⟨fun hs => (K₀.isRelLowerSet_faces hs).1.elim fun v _ => v.elim0, fun hs => hs.elim⟩
    obtain rfl : K₁ = ⊥ := by
      ext s
      exact ⟨fun hs => (K₁.isRelLowerSet_faces hs).1.elim fun v _ => v.elim0, fun hs => hs.elim⟩
    obtain rfl : f₀ = Fin.elim0 := funext fun v => v.elim0
    obtain rfl : f₁ = Fin.elim0 := funext fun v => v.elim0
    refine relativeStateSum_eq_invariant S (fun i j e => ?_) (fun Y hY => ?_) hK
      F.T.singleton_mem hP _ _ a b
    · exact (h.2.2.1 (S i) (S i).2).unique ⟨Iso.refl _⟩ ⟨eqToIso (congrArg Subtype.val e)⟩
    · obtain ⟨i, hi, hu⟩ := h.2.2.1 Y hY
      refine ⟨S i, ⟨⟨i, rfl⟩, hi⟩, ?_⟩
      rintro _ ⟨⟨j, rfl⟩, hj⟩
      rw [hu j hj]
  have hzero : ∀ {M : Type u} [TopologicalSpace M] [IsEmpty M] (T : TriangulationB M),
      T.numVertices = 0 := fun T => by
    by_contra hn
    exact IsEmpty.false (T.vertex ⟨0, Nat.pos_of_ne_zero hn⟩)
  rw [closed_value h W h₀ h₁ F hF c₀ c₁, stateSum_eq h.1.1 h.2.2.1]
  exact key _ _ (hzero T₀) (hzero T₁) _ _ _ _ c₀ c₁

/-- **Subcomplexes.**  A triangulation sits in itself, vertex for vertex, along the identity
and along no other map. -/
theorem isSubtriangulation_id_iff {Y : Type u} [TopologicalSpace Y] (T : TriangulationB Y)
    (f : Y → Y) : IsSubtriangulation f T T id ↔ f = id := by
  refine ⟨fun h => funext fun z => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := T.toHomeomorph.surjective z
    exact (h.apply y y fun _ => rfl).symm
  · rintro rfl
    exact ⟨Function.injective_id, fun a b hab _ => hab, fun s hs => by rwa [Finset.image_id],
      fun y y' h => congrArg T.toHomeomorph (Subtype.ext (funext h))⟩

/-- **The order is part of a subcomplex.**  With the ends of an edge exchanged a triangulation is
no subcomplex of the renumbered one, although it has the same simplices in the same places. -/
theorem not_isSubtriangulation_reindex {Y : Type u} [TopologicalSpace Y] (T : TriangulationB Y)
    {a b : Fin T.numVertices} (hab : a < b) (h : {a, b} ∈ T.faces) :
    ¬ IsSubtriangulation id T (T.reindex (Equiv.swap a b))
      (T.reindexVertex (Equiv.swap a b)) := fun hs => by
  have h' : Equiv.swap a b a < Equiv.swap a b b := hs.lt a b hab h
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at h'
  exact lt_asymm hab h'

/-- **Only edges have an order.**  Two vertices with neighbouring numbers that no edge joins can be
exchanged. -/
theorem isSubtriangulation_reindex {Y : Type u} [TopologicalSpace Y] (T : TriangulationB Y)
    {a b : Fin T.numVertices} (hab : (a : ℕ) + 1 = b) (h : {a, b} ∉ T.faces) :
    IsSubtriangulation id T (T.reindex (Equiv.swap a b)) (T.reindexVertex (Equiv.swap a b)) := by
  refine ⟨(T.reindexVertex _).injective, fun i j hij he => ?_,
    fun s hs => (TriangulationB.image_mem_reindex_faces_iff s).2 hs,
    fun y y' h => TriangulationB.reindex_apply y y' h⟩
  have hne : ¬ (i = a ∧ j = b) := by
    rintro ⟨rfl, rfl⟩
    exact h he
  show Equiv.swap a b i < Equiv.swap a b j
  simp only [Equiv.swap_apply_def, Fin.lt_def, Fin.ext_iff] at hij hne ⊢
  split_ifs <;> omega

/-- The product structure of a cylinder takes the incoming base to time `0`. -/
theorem cylinder_symm₀ {M : XManifold.{u} X x 2} {W : XCobordism.{u} X x 2} (Cy : M.Cylinder W)
    (m : M.M) : Cy.toDiffeomorph.symm (W.incl₀ (Cy.base₀.toDiffeomorph m)) =
      (m, ⟨0, le_rfl, zero_le_one⟩) :=
  (congrArg Cy.toDiffeomorph.symm (Cy.zero m).symm).trans (Cy.toDiffeomorph.symm_apply_apply _)

/-- The product structure of a cylinder takes the outgoing base to time `1`. -/
theorem cylinder_symm₁ {M : XManifold.{u} X x 2} {W : XCobordism.{u} X x 2} (Cy : M.Cylinder W)
    (m : M.M) : Cy.toDiffeomorph.symm (W.incl₁ (Cy.base₁.toDiffeomorph m)) =
      (m, ⟨1, zero_le_one, le_rfl⟩) :=
  (congrArg Cy.toDiffeomorph.symm (Cy.one m).symm).trans (Cy.toDiffeomorph.symm_apply_apply _)

section Target

variable {X' : Type v''} [TopologicalSpace X'] {x' : X'}

/-- A cylinder over a surface with a map to `X'`, given over `X`, as a cobordism over `X'`: the map
is that of the surface at all times. -/
def cylinderOver {φ : C(X', X)} {hφ : φ x' = x} {M : XManifold.{u} X' x' 2}
    {W : XCobordism.{u} X x 2} (Cy : (M.map φ hφ).Cylinder W) : XCobordism.{u} X' x' 2 :=
  { W.toCobordism with
    charMap := M.charMap.comp ⟨fun w => (Cy.toDiffeomorph.symm w).1,
      continuous_fst.comp Cy.toDiffeomorph.symm.continuous⟩
    charMap_basepoint₀ := fun p hp => by
      obtain ⟨m, hm, rfl⟩ := Cy.base₀.image_basepoints.symm.subset hp
      exact (congrArg (fun q => M.charMap q.1) (cylinder_symm₀ Cy m)).trans
        (M.charMap_basepoint m hm)
    charMap_basepoint₁ := fun p hp => by
      obtain ⟨m, hm, rfl⟩ := Cy.base₁.image_basepoints.symm.subset hp
      exact (congrArg (fun q => M.charMap q.1) (cylinder_symm₁ Cy m)).trans
        (M.charMap_basepoint m hm) }

/-- The product structure of `cylinderOver`. -/
def cylinderOverData {φ : C(X', X)} {hφ : φ x' = x} {M : XManifold.{u} X' x' 2}
    {W : XCobordism.{u} X x 2} (Cy : (M.map φ hφ).Cylinder W) : M.Cylinder (cylinderOver Cy) where
  toDiffeomorph := Cy.toDiffeomorph
  base₀ := { Cy.base₀ with
    charMap_comp := fun m => congrArg (fun q => M.charMap q.1) (cylinder_symm₀ Cy m) }
  base₁ := { Cy.base₁ with
    charMap_comp := fun m => congrArg (fun q => M.charMap q.1) (cylinder_symm₁ Cy m) }
  zero := Cy.zero
  one := Cy.one
  charMap_basepoint p hp t :=
    (congrArg (fun q => M.charMap q.1) (Cy.toDiffeomorph.symm_apply_apply (p, t))).trans
      (M.charMap_basepoint p hp)

/-- **The target plays no part.**  The pullback of a Turaev–Viro theory along any map of targets
is the Turaev–Viro theory of the same category. -/
theorem isTuraevViroTheory_pullback (φ : C(X', X)) (hφ : φ x' = x) {n : ℕ}
    {S : Fin n → {Y : C // IsSimpleObject k Y}} {H : HQFT.{u} X x 2 k}
    (h : IsTuraevViroTheory S H) : IsTuraevViroTheory S (HQFT.pullback φ hφ H) := by
  obtain ⟨hC, hd, hS, emb, hinj, hcyl, hτ, hact, htens, hunit⟩ := h
  exact ⟨hC, hd, hS, fun M T hT => emb (M.map φ hφ) T hT, fun M T hT => hinj (M.map φ hφ) T hT,
    fun M T hT W Cy F hF => hcyl (M.map φ hφ) T hT (W.map φ hφ) (Cy.map φ hφ)
      ⟨F.T, F.sign, F.isFundamentalCycle, F.ι₀, F.ι₁, F.isSubtriangulation₀,
        F.isSubtriangulation₁⟩ hF,
    fun W T₀ T₁ h₀ h₁ F hF => hτ (W.map φ hφ) T₀ T₁ h₀ h₁
      ⟨F.T, F.sign, F.isFundamentalCycle, F.ι₀, F.ι₁, F.isSubtriangulation₀,
        F.isSubtriangulation₁⟩ hF,
    fun M N f T h h' => hact _ _ (f.map φ hφ) T h h',
    fun M N L D T T' U h h' hU i j hi hj a b c ha hb =>
      htens _ _ _ (D.map φ hφ) T T' U h h' hU i j hi hj a b c ha hb,
    fun M T hT hM => hunit (M.map φ hφ) T hT hM⟩

/-- **The theory of the source.**  A theory without target, regarded as one with target `X` that
forgets the maps to `X`, is a Turaev–Viro theory exactly if it is one itself. -/
theorem isTuraevViroTheory_tqft_iff {n : ℕ} {S : Fin n → {Y : C // IsSimpleObject k Y}}
    {Z : TQFT.{u} 2 k} :
    IsTuraevViroTheory S (HQFT.pullback (x' := x) (ContinuousMap.const X PUnit.unit) rfl Z) ↔
      IsTuraevViroTheory S Z :=
  ⟨isTuraevViroTheory_pullback (ContinuousMap.const PUnit.{1} x) rfl,
    isTuraevViroTheory_pullback _ _⟩

end Target

end General

section Trivial

open UnitModel PreAbstractSimplicialComplex.CollarVertex

variable {X : Type v'} [TopologicalSpace X] [PathConnectedSpace X] {x : X}

/-- **Cylinders.**  Every `C¹` triangulation of a surface extends to one of a cylinder over it
with the same triangulation at both ends. -/
theorem exists_cylinder_cobordismTriangulation (M : XManifold.{u} X x 2) (T : TriangulationB M.M)
    (hT : T.IsOfClass (𝓡 2) 1) :
    ∃ F : CobordismTriangulation M.cylinderCobordism
        (T.mapHomeomorph M.cylinderData.base₀.toDiffeomorph.toHomeomorph)
        (T.mapHomeomorph M.cylinderData.base₁.toDiffeomorph.toHomeomorph),
      F.T.IsOfClass (𝓡∂ 3) 1 := by
  let m : StateSum.Mark x M :=
    { T := T, isOfClass := hT, path := fun _ => PathConnectedSpace.somePath _ _ }
  obtain ⟨ε, hε⟩ := m.isOfClass_collarTriangulation.exists_signedChain_isFundamentalCycle
    (InstantonFloer.OrientedCylinder.orientation M.orientation).toOrientation (d := 2)
    finrank_euclideanSpace_fin
  exact ⟨{ T := m.collarTriangulation
           sign := ε
           isFundamentalCycle := hε
           ι₀ := m.collarBottom
           ι₁ := m.collarTop
           isSubtriangulation₀ := ⟨
             (m.strictMono_collarEnd bottom_strictMono m.collarVertex_collarBottom).injective,
             fun _ _ h _ => m.strictMono_collarEnd bottom_strictMono
               m.collarVertex_collarBottom h,
             fun _ hs => m.image_collarEnd_mem (e := bottom) (fun _ => rfl)
               (fun _ _ h => by simp at h) (Or.inl fun _ _ h => by simp at h)
               m.collarVertex_collarBottom hs,
             m.apply_collarBottom⟩
           isSubtriangulation₁ := ⟨
             (m.strictMono_collarEnd top_strictMono m.collarVertex_collarTop).injective,
             fun _ _ h _ => m.strictMono_collarEnd top_strictMono
               m.collarVertex_collarTop h,
             fun _ hs => m.image_collarEnd_mem (e := top) (fun _ => rfl)
               (fun _ _ h => by simp at h) (Or.inr fun _ _ h => by simp at h)
               m.collarVertex_collarTop hs,
             m.apply_collarTop⟩ }, m.isOfClass_collarTriangulation⟩

/-- **Two decompositions.**  A `C¹` triangulation at the bottom of the cylinder and any
renumbering of it at the top extend to a triangulation of the cylinder. -/
theorem exists_cylinder_renumbered (M : XManifold.{u} X x 2) (T : TriangulationB M.M)
    (hT : T.IsOfClass (𝓡 2) 1) (σ : Equiv.Perm (Fin T.numVertices)) :
    ∃ F : CobordismTriangulation M.cylinderCobordism
        (T.mapHomeomorph M.cylinderData.base₀.toDiffeomorph.toHomeomorph)
        ((T.reindex σ).mapHomeomorph M.cylinderData.base₁.toDiffeomorph.toHomeomorph),
      F.T.IsOfClass (𝓡∂ 3) 1 := by
  classical
  let m : StateSum.Mark x M :=
    { T := T, isOfClass := hT, path := fun _ => PathConnectedSpace.somePath _ _ }
  have hb := m.strictMono_collarEnd bottom_strictMono m.collarVertex_collarBottom
  have ht := m.strictMono_collarEnd top_strictMono m.collarVertex_collarTop
  let π : Equiv.Perm (Fin m.collarTriangulation.numVertices) :=
    σ.extendDomain (Equiv.ofInjective m.collarTop ht.injective)
  have hπt : ∀ v, π (m.collarTop v) = m.collarTop (σ v) := fun v =>
    σ.extendDomain_apply_image (Equiv.ofInjective m.collarTop ht.injective) v
  have hπb : ∀ v, π (m.collarBottom v) = m.collarBottom v := fun v => by
    refine σ.extendDomain_apply_not_subtype _ ?_
    rintro ⟨w, hw⟩
    have := congrArg m.T.complex.collarVertex hw
    rw [m.collarVertex_collarTop, m.collarVertex_collarBottom] at this
    simp at this
  obtain ⟨ε, hε⟩ :=
    (m.isOfClass_collarTriangulation.reindex π).exists_signedChain_isFundamentalCycle
      (InstantonFloer.OrientedCylinder.orientation M.orientation).toOrientation (d := 2)
      finrank_euclideanSpace_fin
  exact ⟨{ T := m.collarTriangulation.reindex π
           sign := ε
           isFundamentalCycle := hε
           ι₀ := m.collarBottom
           ι₁ := m.collarTop
           isSubtriangulation₀ := ⟨hb.injective, fun _ _ h _ => hb h, fun s hs => by
               show (s.image m.collarBottom).map π.symm.toEmbedding ∈ m.collarTriangulation.faces
               have e : (s.image m.collarBottom).map π.symm.toEmbedding =
                   s.image m.collarBottom := by
                 rw [Finset.map_eq_image, Finset.image_image]
                 exact Finset.image_congr fun v _ => π.symm_apply_eq.2 (hπb v).symm
               rw [e]
               exact m.image_collarEnd_mem (e := bottom) (fun _ => rfl)
                 (fun _ _ h => by simp at h) (Or.inl fun _ _ h => by simp at h)
                 m.collarVertex_collarBottom hs,
             fun y y' hy => by
               refine m.apply_collarBottom y
                 (TriangulationB.reindexHomeomorph m.collarTriangulation.faces π y') fun v => ?_
               show y'.1 (π (m.collarBottom v)) = _
               rw [hπb]; exact hy v⟩
           isSubtriangulation₁ := ⟨ht.injective, fun _ _ h _ => ht h, fun s hs => by
               show (s.image m.collarTop).map π.symm.toEmbedding ∈ m.collarTriangulation.faces
               have e : ∀ {α β : Type} [DecidableEq β] (f : α → β) (p : Equiv.Perm β)
                   (q : Equiv.Perm α), (∀ v, p (f v) = f (q v)) → ∀ t : Finset α,
                     (t.image f).map p.symm.toEmbedding = (t.map q.symm.toEmbedding).image f := by
                 intro α β _ f p q hpq t
                 simp only [Finset.map_eq_image, Finset.image_image]
                 refine Finset.image_congr fun v _ => p.symm_apply_eq.2 ?_
                 simp [hpq]
               refine (congrArg (· ∈ m.collarTriangulation.faces)
                 (e m.collarTop π σ hπt s)).mpr ?_
               exact m.image_collarEnd_mem (e := top) (fun _ => rfl)
                 (fun _ _ h => by simp at h) (Or.inr fun _ _ h => by simp at h)
                 m.collarVertex_collarTop hs,
             fun y y' hy => by
               refine m.apply_collarTop (TriangulationB.reindexHomeomorph T.faces σ y)
                 (TriangulationB.reindexHomeomorph m.collarTriangulation.faces π y') fun v => ?_
               show y'.1 (π (m.collarTop v)) = _
               rw [hπt]; exact hy (σ v)⟩ }, m.isOfClass_collarTriangulation.reindex π⟩

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]

omit [PathConnectedSpace X] in
/-- **An example.**  If the unit object is the only simple object, as for vector spaces, the
trivial theory, with a line for every surface, is the theory of Turaev and Viro. -/
theorem isTuraevViroTheory_trivial (hC : IsFiniteSemisimpleSpherical k C)
    (hJ : ∀ Y : C, IsSimpleObject k Y → Nonempty (Y ≅ 𝟙_ C)) :
    IsTuraevViroTheory (unitFamily k (C := C)) (trivialHQFT.{u} X x 2 k) := by
  classical
  have uc : ∀ {M : Type u} [TopologicalSpace M] (T : TriangulationB M),
      Nonempty (Unique (SurfaceColouring (unitFamily k (C := C)) T)) := fun T =>
    nonempty_unique_colouring k T.complex.toPreAbstractSimplicialComplex
  have hsum : ∀ {W : XCobordism.{u} X x 2} {T₀ : TriangulationB W.xBase₀.M}
      {T₁ : TriangulationB W.xBase₁.M} (F : CobordismTriangulation W T₀ T₁) c₁ c₀,
      F.stateSum (unitFamily k (C := C)) c₁ c₀ = 1 := fun F c₁ c₀ => by
    rw [stateSum_eq hC.1 fun Y hY => ⟨0, hJ Y hY, fun i _ => Subsingleton.elim _ _⟩]
    exact relativeStateSum_unit k _ _ _ _ _ _ c₁ c₀
  refine ⟨hC, ?_, fun Y hY => ⟨0, hJ Y hY, fun _ _ => Subsingleton.elim _ _⟩,
    fun _ _ _ => LinearMap.pi fun _ => (LinearMap.id : k →ₗ[k] k), fun M T hT y z h => ?_,
    fun M T hT W Cy F hF => ?_, fun W T₀ T₁ h₀ h₁ F hF y => ?_,
    fun M N f T h h' y => ?_, fun M N L D T T' U h h' hU i j hi hj a b c ha hb y z => ?_,
    fun M T hT hM y c => rfl⟩
  · rw [PivotalCategoryB.categoryDim, finsum_unique]
    change PivotalCategoryB.scalarDim k (𝟙_ C) ^ 2 ≠ 0
    rw [PivotalCategoryB.scalarDim_unit k IsAdditiveSpherical.algebraMap_bijective, one_pow]
    exact one_ne_zero
  · obtain ⟨uT⟩ := uc T
    exact congrFun h default
  · obtain ⟨uT⟩ := uc T
    have hF : (F.stateSum (unitFamily k (C := C)) : Matrix (SurfaceColouring (unitFamily k) T)
        (SurfaceColouring (unitFamily k) T) k) = 1 :=
      Matrix.ext fun c c' => (hsum F c c').trans (by
        rw [Subsingleton.elim c c', Matrix.one_apply_eq])
    rw [hF, Matrix.mulVecLin_one, LinearMap.range_id, LinearMap.range_eq_top]
    exact fun g => ⟨g default, funext fun c => congrArg g (uT.uniq c).symm⟩
  · obtain ⟨u₀⟩ := uc T₀
    obtain ⟨u₁⟩ := uc T₁
    funext c
    let y₀ : k := y
    change y₀ = ∑ d, F.stateSum (unitFamily k (C := C)) c d * y₀
    rw [Fintype.sum_unique, hsum, one_mul]
  · funext c
    rfl
  · rfl

open TensorCat.VecG in
/-- **An example.**  For the vector spaces, graded by the trivial group, the trivial theory is
the theory of Turaev and Viro. -/
theorem isTuraevViroTheory_vec (ω : mulCocycles₃ (Multiplicative (ZMod 1)) ℂˣ) :
    IsTuraevViroTheory (unitFamily ℂ (C := VecG ℂ ω))
      (trivialHQFT.{0} PUnit.{1} PUnit.unit 2 ℂ) :=
  isTuraevViroTheory_trivial isFiniteSemisimpleSpherical fun Y hY => by
    obtain ⟨g, ⟨e⟩, -⟩ := existsUnique_iso_single hY
    obtain ⟨g', ⟨e'⟩, -⟩ := existsUnique_iso_single (_root_.StateSum.isSimpleObject_unit ℂ
      (C := VecG ℂ ω))
    obtain rfl : g' = g := Subsingleton.elim _ _
    exact ⟨e.trans e'.symm⟩

/-- **A missing degree.**  With the unit object alone the trivial theory is not the theory of
the vector spaces graded by a group of order two. -/
theorem not_isTuraevViroTheory_vecTwo (ω : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ) :
    ¬ IsTuraevViroTheory (unitFamily ℂ (C := VecG ℂ ω))
      (trivialHQFT.{0} PUnit.{1} PUnit.unit 2 ℂ) := by
  obtain ⟨g, ⟨e⟩, -⟩ := VecG.existsUnique_iso_single (_root_.StateSum.isSimpleObject_unit ℂ
    (C := VecG ℂ ω))
  obtain ⟨g', hg'⟩ := exists_ne g
  exact not_isTuraevViroTheory_of_missing _ _ (VecG.isSimpleObject_single g') fun _ =>
    ⟨fun e' => hg' (VecG.single_iso_iff.1 ⟨e'.trans e⟩)⟩

end Trivial

section Sphere

variable {X : Type v'} [TopologicalSpace X] (x : X)

/-- The sphere with the boundary of the 4-simplex, between the empty triangulations. -/
def sphereTriangulation : CobordismTriangulation (SphereCobordism.xCobordism x)
    SphereCobordism.emptyTriangulation SphereCobordism.emptyTriangulation where
  T := SphereCobordism.triangulation
  sign := SphereCobordism.sign
  isFundamentalCycle := SphereCobordism.isFundamentalCycle x
  ι₀ := Fin.elim0
  ι₁ := Fin.elim0
  isSubtriangulation₀ := ⟨fun a => a.elim0, fun a => a.elim0,
    fun s hs => absurd hs (Set.notMem_empty s),
    fun y => isEmptyElim (SphereCobordism.emptyTriangulation.toHomeomorph y)⟩
  isSubtriangulation₁ := ⟨fun a => a.elim0, fun a => a.elim0,
    fun s hs => absurd hs (Set.notMem_empty s),
    fun y => isEmptyElim (SphereCobordism.emptyTriangulation.toHomeomorph y)⟩

/-- **An example.**  The 3-sphere with the boundary of the 4-simplex, between empty surfaces, of
class `C¹`. -/
theorem exists_cobordismTriangulation_sphere :
    ∃ F : CobordismTriangulation (SphereCobordism.xCobordism x)
      SphereCobordism.emptyTriangulation SphereCobordism.emptyTriangulation,
      F.T.IsOfClass (𝓡∂ 3) 1 :=
  ⟨sphereTriangulation x, SphereCobordism.isOfClass_triangulation⟩

/-- **The orientation fixes the signs.**  No triangulation of the oriented sphere has the chain
of the boundary of the 4-simplex with all signs reversed, which is that of the opposite sphere. -/
theorem signedChain_ne_neg_sphere
    (F : CobordismTriangulation (SphereCobordism.xCobordism x)
      SphereCobordism.emptyTriangulation SphereCobordism.emptyTriangulation) :
    F.T.signedChain F.sign ≠
      SphereCobordism.triangulation.signedChain fun s => -SphereCobordism.sign s := by
  intro h
  have e : (SphereCobordism.triangulation.signedChain fun s => -SphereCobordism.sign s) =
      (-1 : ℤ) • SphereCobordism.triangulation.signedChain SphereCobordism.sign := by
    simp [TriangulationB.signedChain]
  have hF := F.isFundamentalCycle
  rw [h, e] at hF
  let p : SphereCobordism.Sphere := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hp : (𝓡∂ 3).IsInteriorPoint p := BoundarylessManifold.isInteriorPoint
  have := ((SphereCobordism.isFundamentalCycle x).zsmul_iff (x := p) hp).1 hF
  norm_num at this

variable {k : Type w} [Field k] {C : Type u₁}
  [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C]

/-- **The sphere with labels, for every graded category.**  For all loops `δ` at the vertices of the
boundary of the 4-simplex the state sum is the inverse of the dimension of the component of degree
one, whatever the dimensions of the simple objects: the weights of vertices, edges and tetrahedra
balance. -/
theorem closedStateSum_sphere {G : Type w'} [Group G] {γ : Grading G C} (hγ : γ.IsGFusion k)
    {n : G → ℕ} {S : ∀ a, Fin (n a) → {Y : C // IsSimpleObject k Y}}
    (hS : ∀ a, γ.IsRepresentativeSimples k a fun i => (S a i : C))
    (h₀ : IsEmpty (SphereCobordism.xCobordism x).xBase₀.M)
    (h₁ : IsEmpty (SphereCobordism.xCobordism x).xBase₁.M)
    (φ : FundamentalGroup.Concat X x →* G) (δ) :
    closedStateSum h₀ h₁ (sphereTriangulation x) φ δ S =
      (PivotalCategoryB.categoryDim k fun i => (S 1 i : C))⁻¹ := by
  let o : SphereCobordism.triangulation.Orientation 3 :=
    (Manifold.sphereTriangulationOrientation 3).mapHomeomorph
      (Manifold.ModelChange.homeomorph _ _ _)
  exact (closedStateSum_eq hγ hS h₀ h₁ (sphereTriangulation x) o rfl
    FurtherTheory.isSingularManifold_sphere φ δ).trans
      (FurtherTheory.FlatSphere.gradedStateSum_of_five_vertices hγ hS _ o rfl
        FurtherTheory.mem_faces_sphere _
          (edgeLabel_flat φ (sphereTriangulation x).T (SphereCobordism.xCobordism x).charMap δ))

variable {n : ℕ} {S : Fin n → {Y : C // IsSimpleObject k Y}}

/-- **The sphere, for every category.**  The state sum of the boundary of the 4-simplex is the
inverse of the dimension of the category, whatever the dimensions of its simple objects. -/
theorem stateSum_sphere (hC : IsFiniteSemisimpleSpherical k C)
    (hS : ∀ Y : C, IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ (S i : C)))
    (hd : PivotalCategoryB.categoryDim k (fun i => (S i : C)) ≠ 0)
    (c₁ c₀ : SurfaceColouring S SphereCobordism.emptyTriangulation) :
    (sphereTriangulation x).stateSum S c₁ c₀ =
      (PivotalCategoryB.categoryDim k fun i => (S i : C))⁻¹ :=
  (congrFun (congrFun (stateSum_eq hC.1 hS (sphereTriangulation x)) c₁) c₀).trans
    (FurtherTheory.relativeStateSum_sphere hC hS hd c₁ c₀)

/-- The sphere as the suspension of the boundary of a tetrahedron, with six vertices. -/
def suspendedTriangulation : CobordismTriangulation (SphereCobordism.xCobordism x)
    SphereCobordism.emptyTriangulation SphereCobordism.emptyTriangulation where
  T := FurtherTheory.suspendedSphere
  sign := FurtherTheory.suspendedSphereOrientation.sign
  isFundamentalCycle := FurtherTheory.isFundamentalCycle_suspendedSphere x
  ι₀ := Fin.elim0
  ι₁ := Fin.elim0
  isSubtriangulation₀ := ⟨fun a => a.elim0, fun a => a.elim0,
    fun s hs => absurd hs (Set.notMem_empty s),
    fun y => isEmptyElim (SphereCobordism.emptyTriangulation.toHomeomorph y)⟩
  isSubtriangulation₁ := ⟨fun a => a.elim0, fun a => a.elim0,
    fun s hs => absurd hs (Set.notMem_empty s),
    fun y => isEmptyElim (SphereCobordism.emptyTriangulation.toHomeomorph y)⟩

/-- **Another triangulation of the sphere**, with six vertices, has the same state sum. -/
theorem stateSum_suspension (hC : IsFiniteSemisimpleSpherical k C)
    (hS : ∀ Y : C, IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ (S i : C)))
    (hd : PivotalCategoryB.categoryDim k (fun i => (S i : C)) ≠ 0)
    (c₁ c₀ : SurfaceColouring S SphereCobordism.emptyTriangulation) :
    (suspendedTriangulation x).stateSum S c₁ c₀ =
      (PivotalCategoryB.categoryDim k fun i => (S i : C))⁻¹ :=
  (congrFun (congrFun (stateSum_eq hC.1 hS (suspendedTriangulation x)) c₁) c₀).trans
    (FurtherTheory.relativeStateSum_suspendedSphere hC hS hd c₁ c₀)

/-- **A negative dimension.**  For two lines of dimensions `1` and `-1` the sphere has `1 / 2`. -/
theorem stateSum_suspension_sign
    (c₁ c₀ : SurfaceColouring (n := 2) SignCategory.line SphereCobordism.emptyTriangulation) :
    (suspendedTriangulation x).stateSum (n := 2) SignCategory.line c₁ c₀ = 1 / 2 := by
  have hdim : PivotalCategoryB.categoryDim ℚ
      (fun i : Fin 2 => (SignCategory.line i : SignCategory)) = 2 :=
    (colourDim_univ (k := ℚ) SignCategory.line).symm.trans SignCategory.colourDim_line
  rw [stateSum_suspension x SignCategory.isFiniteSemisimpleSpherical
    (fun Y _ => SignCategory.existsUnique_iso Y) (hdim.trans_ne two_ne_zero), hdim, one_div]

/-- **The symmetric group on three letters.**  Its complex representations have three simple
objects, of dimensions `1`, `1` and `2`, and the sphere has `1 / 6`. -/
theorem stateSum_sphere_permThree :
    ∃ S : Fin 3 → {Y : PermThreeRep // IsSimpleObject ℂ Y},
      (∀ Y : PermThreeRep, IsSimpleObject ℂ Y → ∃! i, Nonempty (Y ≅ (S i : PermThreeRep))) ∧
      PivotalCategoryB.scalarDim ℂ (S 2 : PermThreeRep) = 2 ∧
      ∀ c₁ c₀ : SurfaceColouring S SphereCobordism.emptyTriangulation,
        (sphereTriangulation x).stateSum S c₁ c₀ = 1 / 6 := by
  obtain ⟨S, hS, d0, d1, d2⟩ := PermThreeRep.exists_simples
  have hdim : PivotalCategoryB.categoryDim ℂ (fun i => (S i : PermThreeRep)) = 6 := by
    rw [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype, Fin.sum_univ_three, d0, d1, d2]
    norm_num
  refine ⟨S, hS, d2, fun c₁ c₀ => ?_⟩
  rw [stateSum_sphere x PermThreeRep.isFiniteSemisimpleSpherical hS
    (hdim.trans_ne (by norm_num)), hdim, one_div]

variable (S) in
/-- The only colouring of the empty surface. -/
def emptyColouring : SurfaceColouring S SphereCobordism.emptyTriangulation :=
  ⟨fun e => e.1.1.elim0, fun t => t.1.1.elim0⟩

variable {H : HQFT.{0} X x 2 k}

/-- **The value on the sphere.**  A Turaev–Viro theory gives the sphere the inverse of the dimension
of the category. -/
theorem isTuraevViroTheory_sphere (h : IsTuraevViroTheory S H)
    (h₀ : IsEmpty (SphereCobordism.xCobordism x).xBase₀.M)
    (h₁ : IsEmpty (SphereCobordism.xCobordism x).xBase₁.M) :
    H.unitIso _ h₁ (H.τ (SphereCobordism.xCobordism x) ((H.unitIso _ h₀).symm 1)) =
      (PivotalCategoryB.categoryDim k fun i => (S i : C))⁻¹ :=
  (closed_value h _ h₀ h₁ (sphereTriangulation x) SphereCobordism.isOfClass_triangulation
    (emptyColouring S) (emptyColouring S)).trans
      (stateSum_sphere x h.1 h.2.2.1 h.2.1 _ _)

/-- **A theory that is not one.**  The theory that vanishes on every non-empty cobordism gives
the sphere `0`, so it is not the Turaev–Viro theory of any category. -/
theorem not_isTuraevViroTheory_vacuum :
    ¬ IsTuraevViroTheory S (HQFT.Model.vacuumHQFT X x 2 k) := fun h => by
  have h₀ : IsEmpty (SphereCobordism.xCobordism x).xBase₀.M :=
    inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M)
  have h₁ : IsEmpty (SphereCobordism.xCobordism x).xBase₁.M :=
    inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M)
  have hz := isTuraevViroTheory_sphere x h h₀ h₁
  have : Nonempty (SphereCobordism.xCobordism x).W :=
    ⟨SphereCobordism.triangulation.vertex (0 : Fin 5)⟩
  rw [HQFT.Model.vacuumHQFT_τ_of_nonempty, LinearMap.zero_apply, map_zero] at hz
  exact inv_ne_zero h.2.1 hz.symm

end Sphere

section Lines

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k]

/-- The twisted lines of a finite group, one of each degree, are colours for its grading. -/
theorem isGradedColours_gradedLines {G : Type w'} [Group G] [Finite G] (θ : mulCocycles₃ G kˣ) :
    IsGradedColours k (gradedLines k θ) fun a =>
      (Finset.univ : Finset (Fin 1)).map ⟨Sigma.mk a, sigma_mk_injective⟩ :=
  isGradedColours_of_isGFusion (C := VecG k θ)
    (VecG.isGFusion_gradingOfHom (MonoidHom.id _) Function.surjective_id) (n := fun _ => 1)
    (S := fun a i => gradedLines k θ ⟨a, i⟩) fun a =>
      VecG.isRepresentativeSimples_fibre (MonoidHom.id _) Function.surjective_id a
        ⟨fun _ => 0, fun _ => ⟨a, rfl⟩, fun b => Subtype.ext b.2.symm,
          fun _ => Subsingleton.elim _ _⟩

/-- **Bases with labels.**  For the lines of a finite group, whatever the map and the labels, each
base has a colouring and the entry of the state sum at the two is not zero. -/
theorem exists_labelledStateSum_lines_ne_zero {G : Type w'} [Group G] [Finite G]
    {W : XCobordism.{u} X x 2} {T₀ : TriangulationB W.xBase₀.M} {T₁ : TriangulationB W.xBase₁.M}
    (F : CobordismTriangulation W T₀ T₁) (φ : FundamentalGroup.Concat X x →* G)
    (δ : ∀ v, Path (W.charMap (F.T.vertex v)) x) :
    ∃ c₁ c₀, F.labelledStateSum φ δ (gradedLines k 1)
      (fun a => (Finset.univ : Finset (Fin 1)).map ⟨Sigma.mk a, sigma_mk_injective⟩) c₁ c₀ ≠ 0 := by
  have hA : ∀ {E : Type} (α : E → G) (e : E) (j : Σ _ : G, Fin 1),
      j ∈ (Finset.univ : Finset (Fin 1)).map ⟨Sigma.mk (α e)⁻¹, sigma_mk_injective⟩ ↔
        j.1 = (α e)⁻¹ := fun α e j => by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ rfl, fun h => ⟨j.2, Sigma.ext h.symm .rfl⟩⟩
  have hbase : ∀ {M : Type u} [TopologicalSpace M] {f : M → W.W} (_ : Continuous f)
      {T : TriangulationB M} {ι : Fin T.numVertices → Fin F.T.numVertices}
      (h : IsSubtriangulation f T F.T ι), Nonempty (Colouring k (gradedLines k 1)
        T.complex.toPreAbstractSimplicialComplex fun e => (Finset.univ : Finset (Fin 1)).map
          ⟨Sigma.mk (edgeLabel φ F.T W.charMap δ (h.edge e))⁻¹, sigma_mk_injective⟩) := by
    intro M _ f hf T ι h
    have hv := isSubtriangulation_vertex hf h
    have key := edgeLabel_edge φ hf h (g := W.charMap.comp ⟨f, hf⟩) (g' := W.charMap)
      (fun _ => rfl) (δ := fun v => (δ (ι v)).cast (congrArg W.charMap (hv v).symm) rfl)
      (δ' := δ) fun v => ⟨congrArg W.charMap (hv v).symm, .refl _⟩
    simp only [key]
    exact (FurtherTheory.FlatLines.nonempty_unique_gradedLines (edgeLabel_flat φ T _ _)
      (hA _)).elim fun h => ⟨h.default⟩
  obtain ⟨c₀⟩ := hbase W.isClosedEmbedding₀.continuous F.isSubtriangulation₀
  obtain ⟨c₁⟩ := hbase W.isClosedEmbedding₁.continuous F.isSubtriangulation₁
  obtain ⟨z, hz⟩ := FurtherTheory.FlatLines.exists_gradedLines_eq (k := k)
    (edgeLabel_flat φ F.T W.charMap δ) (hA _) (hA _) (hA _)
    (fun e d hd => congrArg _ (Subtype.ext hd)) (fun e d hd => congrArg _ (Subtype.ext hd))
    ((Finset.univ : Finset (Fin 1)).map ⟨Sigma.mk 1, sigma_mk_injective⟩)
    (F.T.signedOrderings fun t => -F.sign t) c₁ c₀
  refine ⟨c₁, c₀, ((congrFun (congrFun (labelledStateSum_eq (isGradedColours_gradedLines 1) F φ δ)
    c₁) c₀).trans hz).trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero ?_)) z.ne_zero)⟩
  rw [colourDim_map, PivotalCategoryB.categoryDim, finsum_unique, VecG.scalarDim_eq]
  simp

end Lines

section Torus

open FurtherTheory

/-- The 3-torus, with the identity as its map, as a cobordism between empty surfaces. -/
def torusOverItself : XCobordism.{0} TorusCobordism.Torus
    (TorusCobordism.triangulation.vertex (0 : Fin (3 ^ 3))) 2 :=
  { (TorusCobordism.xCobordism PUnit.unit.{1}).toCobordism with
    charMap := ContinuousMap.id _
    charMap_basepoint₀ := fun p => isEmptyElim (α := SphereCobordism.emptySurface.M) p
    charMap_basepoint₁ := fun p => isEmptyElim (α := SphereCobordism.emptySurface.M) p }

/-- The 3-torus over itself, cut into 27 cubes and these into tetrahedra, between the empty
triangulations. -/
def torusTriangulation : CobordismTriangulation torusOverItself
    SphereCobordism.emptyTriangulation SphereCobordism.emptyTriangulation where
  T := TorusCobordism.triangulation
  sign := (TorusCobordism.exists_orientation PUnit.unit.{1}).choose.sign
  isFundamentalCycle := (TorusCobordism.exists_orientation PUnit.unit.{1}).choose_spec
  ι₀ := Fin.elim0
  ι₁ := Fin.elim0
  isSubtriangulation₀ := ⟨fun a => a.elim0, fun a => a.elim0,
    fun s hs => absurd hs (Set.notMem_empty s),
    fun y => isEmptyElim (SphereCobordism.emptyTriangulation.toHomeomorph y)⟩
  isSubtriangulation₁ := ⟨fun a => a.elim0, fun a => a.elim0,
    fun s hs => absurd hs (Set.notMem_empty s),
    fun y => isEmptyElim (SphereCobordism.emptyTriangulation.toHomeomorph y)⟩

/-- **The orientation matters.**  Over itself, with the lines of the group `(ℤ / 3)³`, twisted by a
cocycle, and the labels of the covering by `ℝ³`, the walls that the edges cross, the torus has
`exp (-2 π i / 3)`, which is not real. -/
theorem exists_closedStateSum_torus (h₀ : IsEmpty torusOverItself.xBase₀.M)
    (h₁ : IsEmpty torusOverItself.xBase₁.M) :
    ∃ φ δ, (∀ e, edgeLabel φ torusTriangulation.T torusOverItself.charMap δ e =
        (TorusCobordism.holonomy 3 e)⁻¹) ∧
      closedStateSum h₀ h₁ torusTriangulation φ δ
        (fun a (i : Fin 1) => gradedLines ℂ (TorusCobordism.cocycle 3) ⟨a, i⟩) =
          Complex.exp (-(2 * Real.pi * Complex.I / 3)) := by
  obtain ⟨φ, δ, hφ⟩ := TorusCobordism.exists_monodromy 3
  refine ⟨φ, δ, hφ, ?_⟩
  have hα : edgeLabel φ torusTriangulation.T torusOverItself.charMap δ = fun e =>
      (TorusCobordism.holonomy 3 e)⁻¹ := funext hφ
  refine (congrFun (congrFun (labelledStateSum_eq (isGradedColours_gradedLines
    (TorusCobordism.cocycle 3)) torusTriangulation ..) _) _).trans ?_
  simp only [hα, inv_inv]
  have hone : colourDim ℂ (gradedLines ℂ (TorusCobordism.cocycle 3))
      ((Finset.univ : Finset (Fin 1)).map ⟨Sigma.mk 1, sigma_mk_injective⟩) = 1 := by
    rw [colourDim_map, PivotalCategoryB.categoryDim, finsum_unique, VecG.scalarDim_eq]
    simp
  let o := (TorusCobordism.exists_orientation PUnit.unit.{1}).choose.negSigns
  have hcorner : o.sign TorusCobordism.corner = -1 := congrArg Neg.neg
    (TorusCobordism.sign_corner PUnit.unit.{1} torusTriangulation.isFundamentalCycle)
  change relativeStateSum _ _ _ _ _ (TorusCobordism.triangulation.signedOrderings o.sign) .. = _
  refine (TorusCobordism.relativeStateSum_torus 3 o
    ((Finset.univ : Finset (Fin 1)).map ⟨Sigma.mk 1, sigma_mk_injective⟩)
    SphereCobordism.emptyTriangulation.complex.toPreAbstractSimplicialComplex
    SphereCobordism.emptyTriangulation.complex.toPreAbstractSimplicialComplex _ _ Fin.elim0
    Fin.elim0 _ _).trans ?_
  have := ZMod.toCircle_intCast (N := 3) 1
  rw [Int.cast_one] at this
  rw [hone, hcorner, inv_one, one_pow, one_mul, Circle.coe_zpow, this, Units.val_neg, Units.val_one,
    zpow_neg_one, ← Complex.exp_neg]
  simp

end Torus

section Lens

open FurtherTheory FurtherTheory.GradedLines

variable {X : Type v'} [TopologicalSpace X] (x : X)

/-- The lens space has a triangulation of class `C¹`. -/
theorem exists_cobordismTriangulation_lens :
    ∃ F : CobordismTriangulation (LensFourOne.xCobordism x) SphereCobordism.emptyTriangulation
      SphereCobordism.emptyTriangulation, F.T.IsOfClass (𝓡∂ 3) 1 := by
  obtain ⟨T, ε, hT, hε⟩ := LensFourOne.exists_isFundamentalCycle x
  exact ⟨{ T := T
           sign := ε
           isFundamentalCycle := hε
           ι₀ := Fin.elim0
           ι₁ := Fin.elim0
           isSubtriangulation₀ := ⟨fun a => a.elim0, fun a => a.elim0,
             fun s hs => absurd hs (Set.notMem_empty s),
             fun y => isEmptyElim (SphereCobordism.emptyTriangulation.toHomeomorph y)⟩
           isSubtriangulation₁ := ⟨fun a => a.elim0, fun a => a.elim0,
             fun s hs => absurd hs (Set.notMem_empty s),
             fun y => isEmptyElim (SphereCobordism.emptyTriangulation.toHomeomorph y)⟩ }, hT⟩

variable {n : ℕ} (f : Fin n ≃ Multiplicative (ZMod 4))

/-- **The orientation.**  For the lines of the cyclic group of order four, twisted by a cocycle,
every triangulation of the lens space has the state sum `(1 + i) / 2`, which is not real. -/
theorem stateSum_lens (F : CobordismTriangulation (LensFourOne.xCobordism x)
      SphereCobordism.emptyTriangulation SphereCobordism.emptyTriangulation)
    (hF : F.T.IsOfClass (𝓡∂ 3) 1) (c₁ c₀) :
    F.stateSum (family (invertedCocycle _ LensFourOne.isMulCocycle₃_cocycle) f) c₁ c₀ =
      (1 + Complex.I) / 2 := by
  refine (congrFun (congrFun (stateSum_eq VecG.isFiniteSemisimpleSpherical.1
    (existsUnique_iso_family _ f) F) c₁) c₀).trans ?_
  have h := LensFourOne.relativeStateSum_eq x f hF F.isFundamentalCycle (-1) F.ι₀ F.ι₁ c₁ c₀
  simp only [neg_one_mul] at h
  exact h.trans (by simp)

/-- **A value that is not real.**  The Turaev–Viro theory of these lines gives the lens space
`(1 + i) / 2`. -/
theorem isTuraevViroTheory_lens {H : HQFT.{0} X x 2 ℂ}
    (h : IsTuraevViroTheory (family (invertedCocycle _ LensFourOne.isMulCocycle₃_cocycle) f) H)
    (h₀ : IsEmpty (LensFourOne.xCobordism x).xBase₀.M)
    (h₁ : IsEmpty (LensFourOne.xCobordism x).xBase₁.M) :
    H.unitIso _ h₁ (H.τ (LensFourOne.xCobordism x) ((H.unitIso _ h₀).symm 1)) =
      (1 + Complex.I) / 2 := by
  obtain ⟨F, hF⟩ := exists_cobordismTriangulation_lens x
  exact (closed_value h _ h₀ h₁ F hF (emptyColouring _) (emptyColouring _)).trans
    (stateSum_lens x f F hF _ _)

end Lens

section Cylinder

/-- The 2-sphere with a base point and the constant map. -/
def twoSphere {X : Type v'} [TopologicalSpace X] (x : X) : XManifold.{0} X x 2 where
  M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  orientation := SphereCobordism.ofOrientation (Manifold.sphereOrientation 2)
  basepoints := {⟨EuclideanSpace.single 0 1, by simp⟩}
  existsUnique_basepoint m := by
    have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      Subtype.connectedSpace (isConnected_sphere (by simp [← Module.finrank_eq_rank])
        (0 : EuclideanSpace ℝ (Fin 3)) zero_le_one)
    exact ⟨_, ⟨rfl, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial⟩,
      fun p hp => hp.1⟩
  charMap := ContinuousMap.const _ x
  charMap_basepoint _ _ := rfl

/-- The 2-sphere as a surface of the bordism category. -/
theorem surface_twoSphere {X : Type v'} [TopologicalSpace X] (x : X) :
    XCylinder.surface (twoSphere x) = BordismB.ClosedOrientedManifold.sphere 2 :=
  congrArg (BordismB.ClosedOrientedManifold.mk _) (SphereCobordism.toOrientation_ofOrientation _)

open FurtherTheory FurtherTheory.GradedLines XCylinder

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type} [Group G] [Finite G]
  {α : G → G → G → Circle} (hα : IsMulCocycle₃B α) {n : ℕ} (f : Fin n ≃ G)

/-- **The state sum of a cylinder is a projector.**  For the vector spaces graded by a finite group,
with any 3-cocycle, it is idempotent for every triangulation of the cylinder that extends one of the
surface at both ends. -/
theorem stateSum_cylinder_mul_self {M : XManifold.{0} X x 2} {T : TriangulationB M.M}
    (hT : T.IsOfClass (𝓡 2) 1) (F : CobordismTriangulation M.cylinderCobordism T T)
    (hF : F.T.IsOfClass (𝓡∂ 3) 1) (h₀ : StrictMono F.ι₀) (h₁ : StrictMono F.ι₁) :
    F.stateSum (family (invertedCocycle α hα) f) * F.stateSum (family (invertedCocycle α hα) f) =
      F.stateSum (family (invertedCocycle α hα) f) := by
  have e := stateSum_eq VecG.isFiniteSemisimpleSpherical.1
    (existsUnique_iso_family (invertedCocycle α hα) f) F
  exact (congrArg₂ (· * ·) e e).trans (((computes_dwTQFT hα f _).matrix_mul_self
    (bordismTriangulation hT hF F.isFundamentalCycle h₀ h₁ F.isSubtriangulation₀.mem
      F.isSubtriangulation₁.mem F.isSubtriangulation₀.apply F.isSubtriangulation₁.apply) rfl).trans
    e.symm)

/-- **The 2-sphere.**  This projector has rank one. -/
theorem rank_stateSum_cylinder_twoSphere {T : TriangulationB (twoSphere x).M}
    (hT : T.IsOfClass (𝓡 2) 1) (F : CobordismTriangulation (twoSphere x).cylinderCobordism T T)
    (hF : F.T.IsOfClass (𝓡∂ 3) 1) (h₀ : StrictMono F.ι₀) (h₁ : StrictMono F.ι₁) :
    (F.stateSum (family (invertedCocycle α hα) f)).rank = 1 := by
  refine (congrArg Matrix.rank (stateSum_eq VecG.isFiniteSemisimpleSpherical.1
    (existsUnique_iso_family (invertedCocycle α hα) f) F)).trans
    (((computes_dwTQFT hα f _).rank_matrix (bordismTriangulation hT hF F.isFundamentalCycle h₀ h₁
      F.isSubtriangulation₀.mem F.isSubtriangulation₁.mem F.isSubtriangulation₀.apply
      F.isSubtriangulation₁.apply) rfl).trans ?_)
  rw [surface_twoSphere]
  exact FiniteGauge.StateSpace₃.finrank_sphere

end Cylinder

end DefectTQFT.TuraevViroSanity

/-! ### The spaces of surfaces -/

namespace Supplements.TuraevViroSanity

open DefectTQFT DefectTQFT.TuraevViroSanity

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {C : Type u₁}
  [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {n : ℕ} {S : Fin n → {Y : C // IsSimpleObject k Y}}

/-- **Every surface has a triangulated cylinder**, whatever the target: every `C¹` triangulation of
it extends to one of a cylinder with this triangulation at both ends. -/
theorem exists_cylinder (M : XManifold.{u} X x 2) (T : TriangulationB M.M)
    (hT : T.IsOfClass (𝓡 2) 1) :
    ∃ (W : XCobordism.{u} X x 2) (Cy : M.Cylinder W)
      (F : CobordismTriangulation W (T.mapHomeomorph Cy.base₀.toDiffeomorph.toHomeomorph)
        (T.mapHomeomorph Cy.base₁.toDiffeomorph.toHomeomorph)), F.T.IsOfClass (𝓡∂ 3) 1 := by
  let φ : C(X, PUnit.{1}) := ContinuousMap.const X PUnit.unit
  obtain ⟨F, hF⟩ := exists_cylinder_cobordismTriangulation (M.map φ rfl) T hT
  exact ⟨cylinderOver (M.map φ rfl).cylinderData, cylinderOverData (M.map φ rfl).cylinderData,
    ⟨F.T, F.sign, F.isFundamentalCycle, F.ι₀, F.ι₁, F.isSubtriangulation₀, F.isSubtriangulation₁⟩,
    hF⟩

/-- **Cylinders are identities.**  In a Turaev–Viro theory the state sum of a cylinder takes the
function on the colourings of the bottom that belongs to an element of the space to the one on
the colourings of the top. -/
theorem exists_embedding {H : HQFT.{u} X x 2 k} (h : IsTuraevViroTheory S H)
    (M : XManifold.{u} X x 2) :
    ∃ emb : ∀ T : TriangulationB M.M, T.IsOfClass (𝓡 2) 1 →
        (H.space M →ₗ[k] (SurfaceColouring S T → k)),
      (∀ T hT, Function.Injective (emb T hT)) ∧
      (∀ (T : TriangulationB M.M) (hT : T.IsOfClass (𝓡 2) 1) (W : XCobordism.{u} X x 2)
        (Cy : M.Cylinder W)
        (F : CobordismTriangulation W (T.mapHomeomorph Cy.base₀.toDiffeomorph.toHomeomorph)
          (T.mapHomeomorph Cy.base₁.toDiffeomorph.toHomeomorph)), F.T.IsOfClass (𝓡∂ 3) 1 →
        LinearMap.range (emb T hT) = LinearMap.range (F.stateSum S :
          Matrix (SurfaceColouring S T) (SurfaceColouring S T) k).mulVecLin) ∧
      ∀ (T T' : TriangulationB M.M) (hT : T.IsOfClass (𝓡 2) 1) (hT' : T'.IsOfClass (𝓡 2) 1)
        (W : XCobordism.{u} X x 2) (Cy : M.Cylinder W)
        (D : CobordismTriangulation W (T.mapHomeomorph Cy.base₀.toDiffeomorph.toHomeomorph)
          (T'.mapHomeomorph Cy.base₁.toDiffeomorph.toHomeomorph)), D.T.IsOfClass (𝓡∂ 3) 1 →
        ∀ y : H.space M, (D.stateSum S : Matrix (SurfaceColouring S T') (SurfaceColouring S T)
          k).mulVec (emb T hT y) = emb T' hT' y := by
  obtain ⟨-, -, -, emb, hinj, hcyl, hτ, hact, -⟩ := h
  refine ⟨emb M, hinj M, hcyl M, fun T T' hT hT' W Cy D hD y => ?_⟩
  have h₀ : (T.mapHomeomorph Cy.base₀.toDiffeomorph.toHomeomorph).IsOfClass (𝓡 2) 1 :=
    hT.map_diffeomorph Cy.base₀.toDiffeomorph
  have h₁ : (T'.mapHomeomorph Cy.base₁.toDiffeomorph.toHomeomorph).IsOfClass (𝓡 2) 1 :=
    hT'.map_diffeomorph Cy.base₁.toDiffeomorph
  have h := hτ W _ _ h₀ h₁ D hD (H.act Cy.base₀ y)
  rw [hact M _ Cy.base₀ T hT h₀ y] at h
  refine h.symm.trans ?_
  rw [← hact M _ Cy.base₁ T' hT' h₁ y]
  exact congrArg _ (LinearMap.congr_fun (H.τ_cylinder Cy) y)

section Cylinders

variable {H : HQFT.{u} X x 2 k} (h : IsTuraevViroTheory S H) {M : XManifold.{u} X x 2}
  {T : TriangulationB M.M} (hT : T.IsOfClass (𝓡 2) 1) {W : XCobordism.{u} X x 2}
  (Cy : M.Cylinder W)
  (F : CobordismTriangulation W (T.mapHomeomorph Cy.base₀.toDiffeomorph.toHomeomorph)
    (T.mapHomeomorph Cy.base₁.toDiffeomorph.toHomeomorph)) (hF : F.T.IsOfClass (𝓡∂ 3) 1)

include h hT hF

/-- **The space of a surface.**  Its dimension is the rank of the state sum of every triangulated
cylinder over the surface. -/
theorem finrank_space_eq_rank : Module.finrank k (H.space M) =
    Matrix.rank (F.stateSum S : Matrix (SurfaceColouring S T) (SurfaceColouring S T) k) := by
  obtain ⟨emb, hinj, hcyl, -⟩ := exists_embedding h M
  rw [Matrix.rank, ← hcyl T hT W Cy F hF, LinearMap.finrank_range_of_inj (hinj T hT)]

/-- **The projector.**  The state sum of every triangulated cylinder over a surface is idempotent.
This is no clause of the definition: it follows since a theory takes cylinders to identities. -/
theorem isIdempotentElem_stateSum_cylinder : IsIdempotentElem
    (F.stateSum S : Matrix (SurfaceColouring S T) (SurfaceColouring S T) k) := by
  classical
  obtain ⟨emb, -, hcyl, hfix⟩ := exists_embedding h M
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  obtain ⟨y, hy⟩ : (F.stateSum S : Matrix (SurfaceColouring S T)
      (SurfaceColouring S T) k).mulVec v ∈ LinearMap.range (emb T hT) :=
    hcyl T hT W Cy F hF ▸ ⟨v, rfl⟩
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← hy,
    hfix T T hT hT W Cy F hF]

/-- **Two triangulations.**  The state sum of a cylinder with the triangulation `T` at the bottom
and `T'` at the top carries the image that belongs to `T` bijectively onto that of `T'`. -/
theorem bijOn_stateSum_cylinder {T' : TriangulationB M.M} (hT' : T'.IsOfClass (𝓡 2) 1)
    (F' : CobordismTriangulation W (T'.mapHomeomorph Cy.base₀.toDiffeomorph.toHomeomorph)
      (T'.mapHomeomorph Cy.base₁.toDiffeomorph.toHomeomorph)) (hF' : F'.T.IsOfClass (𝓡∂ 3) 1)
    (D : CobordismTriangulation W (T.mapHomeomorph Cy.base₀.toDiffeomorph.toHomeomorph)
      (T'.mapHomeomorph Cy.base₁.toDiffeomorph.toHomeomorph)) (hD : D.T.IsOfClass (𝓡∂ 3) 1) :
    Set.BijOn (D.stateSum S : Matrix (SurfaceColouring S T') (SurfaceColouring S T) k).mulVec
      (LinearMap.range (F.stateSum S : Matrix (SurfaceColouring S T) (SurfaceColouring S T)
        k).mulVecLin)
      (LinearMap.range (F'.stateSum S : Matrix (SurfaceColouring S T') (SurfaceColouring S T')
        k).mulVecLin) := by
  obtain ⟨emb, hinj, hcyl, hfix⟩ := exists_embedding h M
  have key := hfix T T' hT hT' W Cy D hD
  rw [← hcyl T hT W Cy F hF, ← hcyl T' hT' W Cy F' hF']
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨y, (key y).symm⟩
  · rintro _ ⟨y, rfl⟩ _ ⟨z, rfl⟩ h
    rw [hinj T' hT' ((key y).symm.trans (h.trans (key z)))]
  · rintro _ ⟨y, rfl⟩
    exact ⟨_, ⟨y, rfl⟩, key y⟩

end Cylinders

/-- Colourings restrict to subcomplexes. -/
theorem exists_restricts {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] {f : Y → Z}
    {T₀ : TriangulationB Y} {T : TriangulationB Z} {ι : Fin T₀.numVertices → Fin T.numVertices}
    (h : IsSubtriangulation f T₀ T ι) (c : SurfaceColouring S T) :
    ∃ a : SurfaceColouring S T₀, Restricts ι c a := by
  let tri (t : T₀.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
      T.complex.toPreAbstractSimplicialComplex.OrdTriangle :=
    ⟨(ι t.1.1, ι t.1.2.1, ι t.1.2.2), (h.edge t.edge2).2.1, (h.edge t.edge0).2.1, by
      simpa [Finset.image_insert, Finset.image_singleton] using h.mem _ t.2.2.2⟩
  refine ⟨⟨fun e => c.1 (h.edge e), fun t => c.2 (tri t)⟩, fun e e' he => ?_, fun t t' ht => ?_⟩
  · obtain rfl : e' = h.edge e := Subtype.ext he
    rfl
  · obtain rfl : t' = tri t := Subtype.ext ht
    rfl

/-- **One theory.**  Two Turaev–Viro theories of one family are isomorphic if `C¹` triangulations of
the two bases of a cobordism extend to it, as they do by Whitehead's theorem. -/
theorem nonempty_iso {H H' : HQFT.{u} X x 2 k} (h : IsTuraevViroTheory S H)
    (h' : IsTuraevViroTheory S H')
    (hW : ∀ (W : XCobordism.{u} X x 2) (T₀ : TriangulationB W.xBase₀.M)
      (T₁ : TriangulationB W.xBase₁.M), T₀.IsOfClass (𝓡 2) 1 → T₁.IsOfClass (𝓡 2) 1 →
        ∃ F : CobordismTriangulation W T₀ T₁, F.T.IsOfClass (𝓡∂ 3) 1) : Nonempty (H ≅ H') := by
  obtain ⟨-, -, -, e, hinj, hcyl, hτ, hact, htens, hunit⟩ := h
  obtain ⟨-, -, -, e', hinj', hcyl', hτ', hact', htens', hunit'⟩ := h'
  have ex (M : XManifold.{u} X x 2) : ∃ T : TriangulationB M.M, T.IsOfClass (𝓡 2) 1 :=
    FurtherTheory.SmoothTriangulation.exists_isOfClass_one (𝓡 2) M.M
  have hcl {M N : XManifold.{u} X x 2} (f : M.XHomeomorph N) {T : TriangulationB M.M}
      (h : T.IsOfClass (𝓡 2) 1) :
      (T.mapHomeomorph f.toDiffeomorph.toHomeomorph).IsOfClass (𝓡 2) 1 :=
    h.map_diffeomorph f.toDiffeomorph
  have hΦ (M : XManifold.{u} X x 2) : ∃ Φ : H.space M ≃ₗ[k] H'.space M,
      ∀ T hT y, e' M T hT (Φ y) = e M T hT y := by
    obtain ⟨T, hT⟩ := ex M
    obtain ⟨F, hF⟩ := hW M.cylinderCobordism _ _ (hcl M.cylinderData.base₀ hT)
      (hcl M.cylinderData.base₁ hT)
    have hr : LinearMap.range (e M T hT) = LinearMap.range (e' M T hT) :=
      (hcyl M T hT _ M.cylinderData F hF).trans (hcyl' M T hT _ M.cylinderData F hF).symm
    let Φ : H.space M ≃ₗ[k] H'.space M := (LinearEquiv.ofInjective _ (hinj M T hT)).trans
      ((LinearEquiv.ofEq _ _ hr).trans (LinearEquiv.ofInjective _ (hinj' M T hT)).symm)
    have hΦ (y) : e' M T hT (Φ y) = e M T hT y :=
      congrArg Subtype.val ((LinearEquiv.ofInjective _ (hinj' M T hT)).apply_symm_apply _)
    refine ⟨Φ, fun T' hT' y => ?_⟩
    obtain ⟨D, hD⟩ := hW M.cylinderCobordism _ _ (hcl M.cylinderData.base₀ hT)
      (hcl M.cylinderData.base₁ hT')
    have h₀ := hcl M.cylinderData.base₀ hT
    have h₁ := hcl M.cylinderData.base₁ hT'
    rw [← hact' M _ M.cylinderData.base₁ T' hT' h₁, ← hact M _ M.cylinderData.base₁ T' hT' h₁]
    refine (congrArg (e' _ _ h₁) (LinearMap.congr_fun (H'.τ_cylinder M.cylinderData) _).symm).trans
      (Eq.trans ?_ (congrArg (e _ _ h₁) (LinearMap.congr_fun (H.τ_cylinder M.cylinderData) y)))
    refine (hτ' _ _ _ h₀ h₁ D hD _).trans (Eq.trans ?_ (hτ _ _ _ h₀ h₁ D hD _).symm)
    refine congrArg _ ((hact' M _ M.cylinderData.base₀ T hT h₀ _).trans ((hΦ y).trans
      (hact M _ M.cylinderData.base₀ T hT h₀ _).symm))
  choose Φ hΦ using hΦ
  refine nonempty_iso_iff.2 ⟨({
    app := fun M => (Φ M).toLinearMap
    app_act := fun {M N} f => LinearMap.ext fun y => ?_
    app_tensor := fun {M N L} D => ?_
    app_unit := fun M hM => LinearMap.ext fun y => ?_
    app_τ := fun W => LinearMap.ext fun y => ?_ } : HQFT.Hom H H'), fun M => (Φ M).bijective⟩
  · obtain ⟨T, hT⟩ := ex M
    refine hinj' N _ (hcl f hT) ((hΦ N _ _ _).trans ((hact M N f T hT _ y).trans ?_))
    exact (hΦ M T hT y).symm.trans (hact' M N f T hT _ _).symm
  · obtain ⟨T, hT⟩ := ex M
    obtain ⟨T', hT'⟩ := ex N
    let φ : C(X, PUnit.{1}) := ContinuousMap.const X PUnit.unit
    let m : StateSum.Mark PUnit.unit (M.map φ rfl) := ⟨T, hT, fun _ => .refl _⟩
    let m' : StateSum.Mark PUnit.unit (N.map φ rfl) := ⟨T', hT', fun _ => .refl _⟩
    let m'' := m.union (D.map φ rfl) m'
    have hi : IsSubtriangulation D.i T m''.T (m.unionInl (D.map φ rfl) m') :=
      ⟨(m.strictMono_unionInl _ m').injective, fun _ _ h _ => m.strictMono_unionInl _ m' h,
        fun s hs => (m.mem_union_faces _ m').2 (Or.inl ⟨s, hs, rfl⟩),
        StateSum.unionTriangulation_apply_inl _ m m'⟩
    have hj : IsSubtriangulation D.j T' m''.T (m.unionInr (D.map φ rfl) m') :=
      ⟨(m.strictMono_unionInr _ m').injective, fun _ _ h _ => m.strictMono_unionInr _ m' h,
        fun s hs => (m.mem_union_faces _ m').2 (Or.inr ⟨s, hs, rfl⟩),
        StateSum.unionTriangulation_apply_inr _ m m'⟩
    have key (t : TensorProduct k (H.space M) (H.space N)) : Φ L ((H.tensorIso D).symm t) =
        (H'.tensorIso D).symm (TensorProduct.map (Φ M).toLinearMap (Φ N).toLinearMap t) := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul a b =>
        refine hinj' L m''.T m''.isOfClass ((hΦ L _ _ _).trans (funext fun c => ?_))
        obtain ⟨α, hα⟩ := exists_restricts hi c
        obtain ⟨β, hβ⟩ := exists_restricts hj c
        rw [TensorProduct.map_tmul,
          htens M N L D T T' m''.T hT hT' m''.isOfClass _ _ hi hj α β c hα hβ,
          htens' M N L D T T' m''.T hT hT' m''.isOfClass _ _ hi hj α β c hα hβ]
        exact congrArg₂ (· * ·) (congrFun (hΦ M T hT a).symm α) (congrFun (hΦ N T' hT' b).symm β)
    refine LinearMap.ext fun y => ?_
    have h := congrArg (H'.tensorIso D) (key (H.tensorIso D y))
    rwa [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply] at h
  · obtain ⟨T, hT⟩ := ex M
    let c : SurfaceColouring S T := ⟨fun e => (hM.false (T.vertex e.1.1)).elim,
      fun t => (hM.false (T.vertex t.1.1)).elim⟩
    exact (hunit' M T hT hM _ c).symm.trans ((congrFun (hΦ M T hT y) c).trans (hunit M T hT hM y c))
  · obtain ⟨T₀, hT₀⟩ := ex W.xBase₀
    obtain ⟨T₁, hT₁⟩ := ex W.xBase₁
    obtain ⟨F, hF⟩ := hW W T₀ T₁ hT₀ hT₁
    refine hinj' _ T₁ hT₁ ((hΦ _ _ _ _).trans ((hτ W T₀ T₁ hT₀ hT₁ F hF y).trans ?_))
    exact (congrArg _ (hΦ _ T₀ hT₀ y).symm).trans (hτ' W T₀ T₁ hT₀ hT₁ F hF _).symm

end Supplements.TuraevViroSanity

namespace DefectTQFT.TuraevViroSanity

open Supplements.TuraevViroSanity

section SphereSpace

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] [CharZero k]
  {G : Type} [Group G] [Finite G] {n : ℕ} (f : Fin n ≃ G)

omit [Finite G] in
/-- The dimension of the category of untwisted lines is not zero in characteristic zero. -/
theorem categoryDim_family_ne_zero :
    PivotalCategoryB.categoryDim k
      (fun i => (Lines.family k f i : VecG k (1 : mulCocycles₃ G kˣ))) ≠ 0 := by
  have hn : n ≠ 0 := fun h => by subst h; exact (f.symm 1).elim0
  rw [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype]
  simp [VecG.scalarDim_eq, hn]

/-- The first vertex of a triangulation with every set of at most three vertices as a simplex
spans a triangle with each edge away from it. -/
theorem isConeVertex_zero {M : Type u} [TopologicalSpace M] (T : TriangulationB M)
    (hT : ∀ s : Finset (Fin T.numVertices), s.Nonempty → s.card ≤ 3 → s ∈ T.faces)
    (v₀ : Fin T.numVertices) (hv₀ : (v₀ : ℕ) = 0) :
    Lines.IsConeVertex T.complex.toPreAbstractSimplicialComplex v₀ := fun e he => by
  refine ⟨lt_of_le_of_ne (Fin.le_def.2 (hv₀ ▸ Nat.zero_le _)) (Ne.symm he),
    hT _ (Finset.insert_nonempty _ _) ?_⟩
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)

/-- **Example 4.6 of Kirillov and Balsam.**  For the vector spaces graded by a finite group the
space of a surface triangulated as the boundary of a tetrahedron is a line. -/
theorem finrank_space_eq_one {H : HQFT.{u} X x 2 k}
    (h : IsTuraevViroTheory (Lines.family k f) H) (M : XManifold.{u} X x 2)
    (T : TriangulationB M.M) (hT : T.IsOfClass (𝓡 2) 1)
    (hfull : ∀ s : Finset (Fin T.numVertices), s.Nonempty → s.card ≤ 3 → s ∈ T.faces)
    (v₀ : Fin T.numVertices) (hv₀ : (v₀ : ℕ) = 0) : Module.finrank k (H.space M) = 1 := by
  obtain ⟨W, Cy, F, hF⟩ := exists_cylinder M T hT
  refine (finrank_space_eq_rank h hT Cy F hF).trans ?_
  rw [stateSum_eq h.1.1 h.2.2.1]
  exact Lines.rank_relativeStateSum_of_cobordism f
    ((colourDim_univ _).trans_ne (categoryDim_family_ne_zero f))
    F.isFundamentalCycle W.range_union.symm.subset W.disjoint_range
    ⟨F.isSubtriangulation₀.injective, F.isSubtriangulation₀.lt, F.isSubtriangulation₀.mem⟩
    F.isSubtriangulation₀.apply
    ⟨F.isSubtriangulation₁.injective, F.isSubtriangulation₁.lt, F.isSubtriangulation₁.mem⟩
    F.isSubtriangulation₁.apply (isConeVertex_zero T hfull v₀ hv₀)
    (isConeVertex_zero T hfull v₀ hv₀)

/-- **`Z(S²) = k`.** -/
theorem finrank_space_twoSphere {H : HQFT.{0} X x 2 k}
    (h : IsTuraevViroTheory (Lines.family k f) H) :
    Module.finrank k (H.space (twoSphere x)) = 1 :=
  finrank_space_eq_one f h (twoSphere x) (Manifold.sphereTriangulation 2)
    (SphereModel.isOfClass_sphereTriangulation 2)
    (fun s hs hc => ⟨hs, by
      intro e
      subst e
      exact absurd ((Finset.card_fin 4).symm.trans_le hc) (by decide)⟩) (0 : Fin 4) rfl

/-- **Example 4.5 of Kirillov and Balsam.**  For the vector spaces graded by a finite group the
dimension of the space of a connected surface is the number of the gauge classes of flat
connections, the homomorphisms from the fundamental group up to conjugation. -/
theorem finrank_space_eq_card_orbits {H : HQFT.{0} X x 2 k}
    (h : IsTuraevViroTheory (Lines.family k f) H) (M : XManifold.{0} X x 2)
    [PathConnectedSpace M.M] (m : M.M) :
    Module.finrank k (H.space M) =
      (letI := MonoidHom.conjMulAction (FundamentalGroup M.M m) G
       Nat.card (MulAction.orbitRel.Quotient G (FundamentalGroup M.M m →* G))) :=
  FurtherNotions.TuraevViro.finrank_space_eq_card_orbits f h M m

/-- **The torus.**  For the symmetric group on three letters its space has dimension eight, the
number of simple objects of the Drinfeld centre. -/
theorem finrank_space_torus (f : Fin n ≃ Equiv.Perm (Fin 3)) {H : HQFT.{0} X x 2 k}
    (h : IsTuraevViroTheory (Lines.family k f) H) :
    Module.finrank k (H.space (SurfaceModel.torusX x)) = 8 :=
  FurtherNotions.TuraevViro.finrank_space_torus_perm_three f h

end SphereSpace

end DefectTQFT.TuraevViroSanity

end
