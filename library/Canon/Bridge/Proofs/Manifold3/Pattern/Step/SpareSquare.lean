/-
An isolated square in each part of a drawn surface off the traces.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.Placing
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.RegionOfSurface
import Canon.Lemmas.Manifold3.Pattern.CutRegionSpare
import Canon.Lemmas.Combinatorics.FinePattern.Drawing.Parts
import Canon.Lemmas.Combinatorics.FinePattern.CoveringTriangles
import Canon.Lemmas.Combinatorics.FinePattern.IdealChoice

/-!
# A spare square in each part

With an ideal vertex in each finest triangle along an edge off the traces, each part of the drawn
surface off the traces holds the four points of a square that is isolated in the child.

## Main results

* `Manifold3.Pattern.CutRegion.exists_isIsolated_connectedComponentIn`: the square in a part.
* `Manifold3.Pattern.Cut.Triangulation.exists_triangle_fineRegion`: its hypotheses on triangles.
-/

noncomputable section

open Set Topology TopManifold FinePattern
open AbstractSimplicialComplex (closedFace)

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite

variable {G F V L : Type} [Group G] [MulAction G F] {D : SimpleGraph F} [MulAction G V]
  [MulAction G L] {σ : Skeleton G D V} (S : CutRegion σ L)

/-- **Each part of the drawing off the traces holds an isolated square of the child.**  The set
`Z` is that of the faces on the traces and `A` what is left when their cells are taken away. -/
theorem CutRegion.exists_isIsolated_connectedComponentIn {W : Type} [TopologicalSpace W]
    (Dr : Drawing (cliques (fineGraph S.region.fineRegion.faces)) W) {Z : Set S.region.Face}
    {A : Set W}
    (hA : ∀ s ∈ simplices (cliques (fineGraph S.region.fineRegion.faces)),
      ¬ (s : Set S.region.Face) ⊆ Z → Dr.openCell s ⊆ A)
    (hinner : ∀ n : S.region.Face, ∀ t a, n.1 = .inner t a → n ∉ Z)
    (hmid : ∀ n : S.region.Face, ∀ e, n.1 = .mid e → n ∈ Z → S.region.IsMarkedEdge e)
    (hideal : ∀ t ∈ S.region.fineRegion.faces, t.card = 3 →
      ∃ (p q : S.region.Face) (a c : S.region.fineRegion.Vert), s(p, q) ∈ S.ideal ∧
        p.1 = .inner t a ∧ q.1 = .inner t c ∧ a ≠ c ∧ ¬ S.region.IsMarkedEdge {a, c})
    (hedge : ∀ e ∈ S.region.fineRegion.faces, e.card = 2 →
      ∃ t ∈ S.region.fineRegion.faces, t.card = 3 ∧ e ⊆ t)
    (hvertex : ∀ a, ∃ t ∈ S.region.fineRegion.faces, t.card = 3 ∧ a ∈ t)
    {s : Finset S.region.Face} (hs : s ∈ simplices (cliques (fineGraph S.region.fineRegion.faces)))
    (hsZ : ¬ (s : Set S.region.Face) ⊆ Z) {x : W} (hx : x ∈ Dr.openCell s)
    {v : V} (side : Bool) (hv : ∀ n ∈ s, (S.newEdge ((.inr n, side) : S.New)).1 = v) :
    ∃ a b c d : S.FaceAt v, IsIsolated (S.graphAt v) a b c d ∧
      ∀ u, u = a ∨ u = b ∨ u = c ∨ u = d →
        ∃ n : S.region.Face, u.1 = S.sideFace side n ∧
          Dr.point n ∈ connectedComponentIn A x := by
  obtain ⟨t, ht, h3, hpart⟩ :=
    Dr.exists_triangle_subset_connectedComponentIn hA hinner hedge hvertex hs hsZ hx
  obtain ⟨p, q, a, c, hE, hp, hq, hac, hfree⟩ := hideal t ht h3
  obtain ⟨r, r', ⟨b, -, -, -, hr⟩, hr', hiso, -⟩ := S.exists_isIsolated hE hp hq hac side
  have hsub : ({a, c} : Finset S.region.fineRegion.Vert) ⊆ t := by
    have hat : Node.IsValid S.region.fineRegion.faces (.inner t a) := hp ▸ p.2
    have hct : Node.IsValid S.region.fineRegion.faces (.inner t c) := hq ▸ q.2
    exact Finset.insert_subset hat.2.2 (Finset.singleton_subset_iff.2 hct.2.2)
  have hlevel : ∀ {y z}, (fineGraph S.region.fineRegion.faces).Reachable y z →
      S.region.faceLevel S.plane y = S.region.faceLevel S.plane z := by
    intro y z hyz
    obtain ⟨w⟩ := hyz
    induction w with
    | nil => rfl
    | cons h _ ih => exact (S.region.faceLevel_eq_of_adj S.isLevel h).trans ih
  have hmem : ∀ n, n = p ∨ n = r ∨ n = q ∨ n = r' →
      Dr.point n ∈ connectedComponentIn A x ∧ S.vertexAt (S.sideFace side n) = v := by
    intro n hn
    obtain ⟨hn', v₀, hv₀, hreach⟩ : Dr.point n ∈ connectedComponentIn A x ∧
        ∃ v₀ ∈ s, (fineGraph S.region.fineRegion.faces).Reachable v₀ n := by
      rcases hn with rfl | rfl | rfl | rfl
      · exact hpart _ (hinner _ t a hp) (.inl ⟨a, hp⟩)
      · exact hpart _ (hinner _ t b hr) (.inl ⟨b, hr⟩)
      · exact hpart _ (hinner _ t c hq) (.inl ⟨c, hq⟩)
      · exact hpart _ (fun h => hfree (hmid _ _ hr' h)) (.inr ⟨_, hsub, hr'⟩)
    refine ⟨hn', ?_⟩
    have hlev : S.region.faceLevel S.plane v₀ = S.region.faceLevel S.plane n := hlevel hreach
    exact (congrArg (fun l => (sideEdge l side).1) hlev).symm.trans (hv v₀ hv₀)
  have lift : ∀ {y z : S.FaceAt v}, (∃ w, S.newFaces.childAdj.Adj y.1 w ∧
      S.newFaces.childAdj.Adj z.1 w) → ∃ w, (S.graphAt v).Adj y w ∧ (S.graphAt v).Adj z w :=
    fun {y z} ⟨w, hyw, hzw⟩ =>
      ⟨⟨w, (S.childAdj_iff_model.1 hyw).1.symm.trans y.2⟩, hyw, hzw⟩
  let u : ∀ n, n = p ∨ n = r ∨ n = q ∨ n = r' → S.FaceAt v := fun n hn =>
    ⟨S.sideFace side n, (hmem n hn).2⟩
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, w₁, w₂, w₃, w₄⟩ := hiso
  refine ⟨u p (.inl rfl), u r (.inr (.inl rfl)), u q (.inr (.inr (.inl rfl))),
    u r' (.inr (.inr (.inr rfl))),
    ⟨⟨h₁, h₂, h₃, h₄, fun e => h₅ (congrArg Subtype.val e), fun e => h₆ (congrArg Subtype.val e),
      h₇, h₈⟩, lift w₁, lift w₂, lift w₃, lift w₄⟩, ?_⟩
  rintro _ (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl, (hmem _ (by simp)).1⟩

/-- **The finest triangles of a lifted triangulation are at each of its edges and vertices.** -/
theorem Cut.Triangulation.exists_triangle_fineRegion {X X' W : Type} [TopologicalSpace X]
    [TopologicalSpace X'] [TopologicalSpace W] {m : Marking X} {m' : Marking X'} {p : W → X}
    {G F : Type} [Group G] [DecidableEq G] [MulAction G F] {D : SimpleGraph F} {c : Cut m m'}
    {st : Stage m p G D} (τ : c.Triangulation st.placeMarks)
    (S : LiftedSurface c.C st.deck τ.K τ.e) {Pos : Type} [Fintype Pos] {b : Pos → τ.Vertex}
    {next : Equiv.Perm Pos} (hb : IsBoundary (smallFaces τ.K) b next)
    (hrim : {x : τ.K.stdRealization | ∃ y, (x : τ.Vertex → ℝ) ∈ closedFace {b y, b (next y)}} =
      complexPart τ.R) [T2Space X] [CompactSpace X] (hX : IsTopologicalManifold 3 X) :
    (∀ e ∈ (τ.liftedRegion S hb).fineRegion.faces, e.card = 2 →
        ∃ t ∈ (τ.liftedRegion S hb).fineRegion.faces, t.card = 3 ∧ e ⊆ t) ∧
      ∀ a, ∃ t ∈ (τ.liftedRegion S hb).fineRegion.faces, t.card = 3 ∧ a ∈ t :=
  Region.exists_triangle_fineRegion _ (τ.isSurfaceComplex_liftedRegion S hb hrim hX)
    (exists_triangle_mem_lift S.isCocycle (isClosedComplex_smallFaces τ.K) fun a => by
      obtain ⟨t, ht, hat, h3⟩ :=
        exists_triangle_superset τ.K (τ.isTopologicalManifold hX) (τ.K.singleton_mem a)
      exact ⟨t, ⟨ht, .inr h3⟩, h3, hat (Finset.mem_singleton_self a)⟩)

end Manifold3.Pattern

end
