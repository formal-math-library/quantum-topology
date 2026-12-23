/-
The triangulation of a cut surface with given points of the rim among its vertices.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.Rim
import Canon.Bridge.Proofs.Manifold3.Pattern.Stage
import Canon.Lemmas.Combinatorics.FinePattern.OrientedRim
import Canon.Lemmas.Combinatorics.FinePattern.RefinedOrientation
import Canon.Lemmas.Combinatorics.FinePattern.SurfaceComplex
import Canon.Lemmas.Combinatorics.FinePattern.SurfaceSubdivision
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.Triangulation.EdgeSubdivision

/-!
# Triangulations of a cut surface

A cut comes with a triangulation of its surface in which the rim and the traces on it are sets of
edges.  Subdividing edges of the rim makes any finitely many points of the rim vertices, and so
the finitely many points in which the places of a stage lie on the rim.  The rim is then the
boundary of the triangulation: its edges are those in one triangle.

## Main definitions and results

* `Manifold3.Pattern.Cut.Triangulation`: a marked triangulation.
* `Manifold3.Pattern.Cut.exists_oriented_triangulation`: marked, with an orientation of one of
  the cut refined.
* `Manifold3.Pattern.Cut.Triangulation.exists_oriented_boundary`: the rim in the positive sense.
* `Manifold3.Pattern.Cut.Triangulation.rimGraph_adj_iff`: the rim is the boundary.
* `Manifold3.Pattern.Cut.Triangulation.isSurfaceComplex`: it is a surface complex.
* `Manifold3.Pattern.Stage.finite_image_place_inter`: finitely many points of places on the rim.
-/

noncomputable section

open Set Topology TopManifold FinePattern
open AbstractSimplicialComplex (closedFace)

namespace Manifold3.Pattern

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {m : Marking X}
  {m' : Marking X'}

/-- A triangulation of the surface of a cut with the rim and some traces as sets of edges and the
marked points of the rim among its vertices. -/
structure Cut.Triangulation (c : Cut m m') (P : Set X) where
  /-- The vertices. -/
  Vertex : Type
  /-- There are finitely many. -/
  fintype : Fintype Vertex
  /-- Equality of vertices is decidable. -/
  decEq : DecidableEq Vertex
  /-- The complex. -/
  K : AbstractSimplicialComplex Vertex
  /-- Its realisation is the surface. -/
  e : K.stdRealization ≃ₜ c.C.surface
  /-- The edges of the rim. -/
  R : Set (Finset Vertex)
  /-- The edges of the traces. -/
  T : Set (Finset Vertex)
  /-- They are edges. -/
  mem_faces : ∀ s ∈ R ∪ T, s ∈ K.faces ∧ s.card = 2
  /-- No edge is both. -/
  disjoint : Disjoint R T
  /-- The rim. -/
  rim_eq : Subtype.val '' (e '' complexPart R) = c.C.surface ∩ boundary 3 X
  /-- The marked points of the rim are vertices. -/
  marks_mem : P ∩ (c.C.surface ∩ boundary 3 X) ⊆ range fun i => (e (K.vertex i) : X)

instance {c : Cut m m'} {P : Set X} (τ : c.Triangulation P) : Fintype τ.Vertex := τ.fintype

instance {c : Cut m m'} {P : Set X} (τ : c.Triangulation P) : DecidableEq τ.Vertex := τ.decEq

namespace Cut

/-- An orientation of all faces orients the small ones. -/
theorem isOrientation_smallFaces {ι : Type} [DecidableEq ι] {L : AbstractSimplicialComplex ι}
    {O : ι → ι → ι → Prop} (hO : FinePattern.IsOrientation L.faces O) :
    FinePattern.IsOrientation (smallFaces L) O where
  mem := fun h => ⟨(hO.mem h).1, (hO.mem h).2.1, (hO.mem h).2.2.1, (hO.mem h).2.2.2,
    .inr (Finset.card_eq_three.2 ⟨_, _, _, (hO.mem h).1, (hO.mem h).2.1, (hO.mem h).2.2.1, rfl⟩)⟩
  rotate := hO.rotate
  not_swap := hO.not_swap
  total := fun h₁ h₂ h₃ h => hO.total h₁ h₂ h₃ h.1

/-- **Finitely many points of the rim can be made vertices** of a subdivision of a triangulation
of the cut, oriented in step with it, with the traces of the cut space on its trace edges and
their vertices among its vertices. -/
theorem exists_oriented_triangulation (c : Cut m m') (hX : IsTopologicalManifold 3 X) {P : Set X}
    (hP : (P ∩ (c.C.surface ∩ boundary 3 X)).Finite) {ι : Type} [Fintype ι] [DecidableEq ι]
    {L : AbstractSimplicialComplex ι} (e₀ : L.stdRealization ≃ₜ c.C.surface)
    {R T : Set (Finset ι)} (hRT : ∀ s ∈ R ∪ T, s ∈ L.faces ∧ s.card = 2) (hd : Disjoint R T)
    (hR : Subtype.val '' (e₀ '' complexPart R) = c.C.surface ∩ boundary 3 X)
    (hT : m'.traces = closure (c.q ⁻¹' (m.traces \ c.C.surface)) ∪
      c.q ⁻¹' (Subtype.val '' (e₀ '' complexPart T)))
    (hV : c.q '' (m'.vertices ∩ (c.A ∪ c.B)) ⊆ range fun i => (e₀ (L.vertex i) : X))
    {O : ι → ι → ι → Prop} (hO : FinePattern.IsOrientation L.faces O)
    (hco : ∀ a b d d', O a b d → O a b d' → d = d') :
    ∃ (τ : c.Triangulation P) (Q : τ.Vertex → τ.Vertex → τ.Vertex → Prop),
      FinePattern.IsOrientation (smallFaces τ.K) Q ∧ (∀ a b d d', Q a b d → Q a b d' → d = d') ∧
      IsRefinedOrientation (fun x => e₀.symm (τ.e x)) τ.R τ.T R T Q O ∧
      m'.traces = closure (c.q ⁻¹' (m.traces \ c.C.surface)) ∪
        c.q ⁻¹' (Subtype.val '' (τ.e '' complexPart τ.T)) ∧
      c.q '' (m'.vertices ∩ (c.A ∪ c.B)) ⊆ range fun i => (τ.e (τ.K.vertex i) : X) := by
  have hL : IsTopologicalManifold 2 L.stdRealization :=
    (c.witness.1.isTopologicalManifold hX).of_homeomorph e₀.symm
  set Q₀ : Set L.stdRealization := (fun y => (e₀ y : X)) ⁻¹' (P ∩ (c.C.surface ∩ boundary 3 X))
  have hQ : Q₀.Finite := hP.preimage (Subtype.val_injective.comp e₀.injective).injOn
  have hQR : Q₀ ⊆ complexPart R := fun y hy => by
    obtain ⟨_, ⟨z, hz, rfl⟩, h⟩ := hR.symm.subset hy.2
    rwa [e₀.injective (Subtype.ext h)] at hz
  obtain ⟨κ, hκ, hκ', K, h, R', T', Q, ⟨hQo, hQco, hQr⟩, hRT', hd', hR', hT', hV'⟩ :=
    exists_oriented_refinement L (fun _ hs => card_le_three_of_surface L hL hs)
      (isOrientation_smallFaces hO) hco hRT hd hQ hQR
  have hpart : ∀ {S : Set (Finset ι)} {S' : Set (Finset κ)},
      h '' {y : K.stdRealization | ∃ u ∈ S', (y : κ → ℝ) ∈ closedFace u} =
        {y : L.stdRealization | ∃ u ∈ S, (y : ι → ℝ) ∈ closedFace u} →
      (h.trans e₀) '' complexPart S' = e₀ '' complexPart S := fun {S S'} hS => by
    show (e₀ ∘ h) '' _ = _
    rw [image_comp]
    exact congrArg (e₀ '' ·) hS
  refine ⟨{
    Vertex := κ, fintype := hκ, decEq := hκ', K := K, e := h.trans e₀,
    R := R', T := T', mem_faces := hRT', disjoint := hd'
    rim_eq := by rw [hpart hR']; exact hR
    marks_mem := fun x hx => by
      obtain ⟨k, hk⟩ := hV' (.inr (show e₀.symm ⟨x, hx.2.1⟩ ∈ Q₀ by simpa [Q₀] using hx))
      exact ⟨k, (congrArg (fun y => (e₀ y : X)) hk).trans (by simp)⟩ },
    Q, hQo, hQco, ?_, ?_, fun x hx => ?_⟩
  · show IsRefinedOrientation (fun x => e₀.symm (e₀ (h x))) R' T' R T Q O
    simp only [Homeomorph.symm_apply_apply]
    exact hQr
  · show m'.traces = _
    rw [show (h.trans e₀) '' complexPart T' = e₀ '' complexPart T from hpart hT']
    exact hT
  · obtain ⟨i, rfl⟩ := hV hx
    obtain ⟨k, hk⟩ := hV' (.inl (mem_range_self i))
    exact ⟨k, congrArg (fun y => (e₀ y : X)) hk⟩

namespace Triangulation

variable {c : Cut m m'} {P : Set X} (τ : c.Triangulation P) (hX : IsTopologicalManifold 3 X)
include hX

/-- Its realisation is a surface. -/
theorem isTopologicalManifold : IsTopologicalManifold 2 τ.K.stdRealization :=
  (c.witness.1.isTopologicalManifold hX).of_homeomorph τ.e.symm

/-- Its boundary is the rim. -/
theorem boundary_eq : boundary 2 τ.K.stdRealization = complexPart τ.R := by
  rw [← preimage_boundary τ.e]
  ext y
  rw [mem_preimage, ← c.C.mem_boundary_iff (c.witness.1.isTopologicalManifold hX)]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨_, ⟨z, hz, rfl⟩, hzy⟩ :=
      τ.rim_eq.symm.subset (show (τ.e y : X) ∈ c.C.surface ∩ boundary 3 X from ⟨(τ.e y).2, h⟩)
    rwa [τ.e.injective (Subtype.ext hzy)] at hz
  · exact (τ.rim_eq.subset ⟨_, ⟨y, h, rfl⟩, rfl⟩).2

/-- **The rim is the boundary of the complex.** -/
theorem rimGraph_adj_iff (a b : τ.Vertex) :
    (rimGraph (smallFaces τ.K)).Adj a b ↔ ({a, b} : Finset τ.Vertex) ∈ τ.R :=
  rimGraph_adj_iff_of_boundary_eq τ.K (τ.isTopologicalManifold hX)
    (fun s hs => τ.mem_faces s (.inl hs)) (τ.boundary_eq hX).symm a b

/-- A successor through the edges of the rim runs through the rim. -/
theorem boundary_spec
    {next : Equiv.Perm {a // ((rimGraph (smallFaces τ.K)).neighborSet a).Nonempty}}
    (hiff : ∀ a c, (rimGraph (smallFaces τ.K)).Adj a c ↔
      ∃ x : {a // ((rimGraph (smallFaces τ.K)).neighborSet a).Nonempty},
        ({a, c} : Finset τ.Vertex) = {x.1, (next x).1}) :
    {x : τ.K.stdRealization |
        ∃ y : {a // ((rimGraph (smallFaces τ.K)).neighborSet a).Nonempty},
          (x : τ.Vertex → ℝ) ∈ closedFace {y.1, (next y).1}} =
      complexPart τ.R ∧ ∀ a, τ.K.vertex a ∈ complexPart τ.R →
        ∃ y : {a // ((rimGraph (smallFaces τ.K)).neighborSet a).Nonempty}, y.1 = a := by
  refine ⟨Set.ext fun x => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨y, hy⟩
    exact ⟨_, (τ.rimGraph_adj_iff hX _ _).1 ((hiff _ _).2 ⟨y, rfl⟩), hy⟩
  · rintro ⟨s, hs, hxs⟩
    obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.1 (τ.mem_faces s (.inl hs)).2
    obtain ⟨y, hy⟩ := (hiff a b).1 ((τ.rimGraph_adj_iff hX a b).2 hs)
    exact ⟨y, hy ▸ hxs⟩
  · rintro a ⟨s, hs, has⟩
    have ha : a ∈ s := AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero has
      (by simp [AbstractSimplicialComplex.coe_vertex])
    obtain ⟨c, hc, hca⟩ := (Finset.one_lt_card_iff_nontrivial.1
      ((τ.mem_faces s (.inl hs)).2 ▸ Nat.one_lt_two)).exists_ne a
    have hsac : ({a, c} : Finset τ.Vertex) = s := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hc))
      ((τ.mem_faces s (.inl hs)).2.trans_le (Finset.card_pair hca.symm).ge)
    exact ⟨⟨a, c, (τ.rimGraph_adj_iff hX a c).2 (hsac ▸ hs)⟩, rfl⟩

/-- **The rim in the sense of an orientation**: each step has a positive triangle after it and
none before it. -/
theorem exists_oriented_boundary {Q : τ.Vertex → τ.Vertex → τ.Vertex → Prop}
    (hQ : FinePattern.IsOrientation (smallFaces τ.K) Q)
    (hco : ∀ a b d d', Q a b d → Q a b d' → d = d') :
    ∃ (Pos : Type) (_ : Fintype Pos) (b : Pos → τ.Vertex) (next : Equiv.Perm Pos),
      IsBoundary (smallFaces τ.K) b next ∧
      {x : τ.K.stdRealization | ∃ y, (x : τ.Vertex → ℝ) ∈ closedFace {b y, b (next y)}} =
        complexPart τ.R ∧
      (∀ a, τ.K.vertex a ∈ complexPart τ.R → ∃ y, b y = a) ∧
      (∀ y, ∃ w, Q (b y) (b (next y)) w) ∧ ∀ y w, ¬ Q (b (next y)) (b y) w := by
  classical
  have hK := τ.isTopologicalManifold hX
  obtain ⟨next, hb, hiff, hnext⟩ := exists_orientedBoundary hQ hco
    (isClosedComplex_smallFaces τ.K) (rimGraph_isCycles_of_surface τ.K hK)
    fun _ _ hne he => ncard_trianglesAt_of_surface τ.K hK hne he
  refine ⟨_, Fintype.ofFinite _, Subtype.val, next, hb, (τ.boundary_spec hX hiff).1,
    (τ.boundary_spec hX hiff).2, hnext, fun y w hw => ?_⟩
  obtain ⟨-, -, h1⟩ := (hiff y.1 (next y).1).2 ⟨y, rfl⟩
  obtain ⟨d, hd⟩ := ncard_eq_one.1 h1
  obtain ⟨c', hc'⟩ := hnext y
  have e₁ : c' = d := by simpa [hd] using hQ.mem_trianglesAt hc'
  obtain ⟨k₁, k₂, k₃⟩ := hQ.mem_trianglesAt hw
  have hmem : w ∈ trianglesAt (smallFaces τ.K) y.1 (next y).1 :=
    ⟨k₂, k₁, by rw [Finset.insert_comm]; exact k₃⟩
  rw [hd] at hmem
  have e₂ : w = d := hmem
  exact hQ.not_swap (e₁ ▸ hc') (e₂ ▸ hw)

end Triangulation

/-- A triangulation is a surface complex with the rim as boundary. -/
theorem Triangulation.isSurfaceComplex {c : Cut m m'} {P : Set X} (τ : c.Triangulation P)
    {Pos : Type} {b : Pos → τ.Vertex} {next : Equiv.Perm Pos}
    (hb : IsBoundary (smallFaces τ.K) b next)
    (hrim : {x : τ.K.stdRealization | ∃ y, (x : τ.Vertex → ℝ) ∈ closedFace {b y, b (next y)}} =
      complexPart τ.R)
    (hX : IsTopologicalManifold 3 X) : IsSurfaceComplex (smallFaces τ.K) b next where
  closed := isClosedComplex_smallFaces τ.K
  boundary y := by
    have hne : b y ≠ b (next y) := fun e => hb.apply_ne y (hb.injective e).symm
    have hm : middle τ.K (hb.edge_mem y).1 ∈ boundary 2 τ.K.stdRealization := by
      rw [τ.boundary_eq hX, ← hrim]
      exact ⟨y, τ.K.realization_subset_stdSimplex (middle τ.K (hb.edge_mem y).1).2,
        fun i hi => if_neg hi⟩
    obtain ⟨d, hd⟩ := ncard_eq_one.1 ((ncard_trianglesAt_eq_one_iff τ.K
      (τ.isTopologicalManifold hX) hne (hb.edge_mem y)).2 hm)
    rw [hd, encard_singleton]
  interior a c' hne he hno := by
    have hK := τ.isTopologicalManifold hX
    obtain ⟨h1, h2⟩ := ncard_trianglesAt_of_surface τ.K hK hne he
    rw [← Set.Finite.cast_ncard_eq (toFinite _)]
    norm_cast
    refine le_antisymm h2 (Nat.succ_le_iff.2 (h1.lt_of_ne fun e => ?_))
    have hm := (ncard_trianglesAt_eq_one_iff τ.K hK hne he).1 e.symm
    rw [τ.boundary_eq hX, ← hrim] at hm
    obtain ⟨y, hy⟩ := hm
    refine hno y (Finset.eq_of_subset_of_card_le (fun i hi => ?_)
      (Finset.card_le_two.trans (Finset.card_pair hne).ge))
    exact AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hy
      (by simpa [middle, Finset.card_pair hne, or_iff_not_imp_left] using hi)
  link := linkGraph_preconnected_of_surface τ.K (τ.isTopologicalManifold hX)

end Cut

namespace Stage

variable {W : Type} [TopologicalSpace W] {p : W → X} {G : Type} [Group G] {F : Type}
  [MulAction G F] {D : SimpleGraph F}

/-- **Only finitely many points of the rim lie in places.** -/
theorem finite_image_place_inter (st : Stage m p G D) (c : Cut m m') :
    (p '' (⋃ u, st.place u) ∩ (c.C.surface ∩ boundary 3 X)).Finite := by
  classical
  obtain ⟨E, hE⟩ := st.isSurfacePattern.finite_faces
  refine ((E.finite_toSet.biUnion
    (t := fun u => {x | x ∈ p '' st.place u ∧ ∃ w, st.place u = {w}})
    fun u _ => ?_).union c.finite_vertices).subset ?_
  · by_cases h : ∃ w, st.place u = {w}
    · obtain ⟨w, hw⟩ := h
      exact (finite_singleton (p w)).subset fun x hx => by simpa [hw] using hx.1
    · exact finite_empty.subset fun x hx => h hx.2
  · rintro _ ⟨⟨z, hz, rfl⟩, hrim⟩
    obtain ⟨u, hu⟩ := mem_iUnion.1 hz
    rcases st.place_cases u with ⟨w, hw⟩ | ⟨w, -, hw⟩
    · obtain ⟨g, hg⟩ := hE u
      refine .inl (mem_iUnion₂.2 ⟨g • u, hg, ⟨st.deck g • z, ?_, (st.deck g).2 z⟩,
        st.deck g • w, by rw [st.place_smul, hw, smul_set_singleton]⟩)
      rw [st.place_smul]
      exact smul_mem_smul_set hu
    · exact .inr (st.sides_traces
        ⟨connectedComponentIn_subset (p ⁻¹' m.sides) w (hw ▸ hu), c.rim_subset hrim⟩)

end Stage

end Manifold3.Pattern

end
