/-
Paths inside the boundary arcs of a marked surface.
-/
import Canon.Skein.Stated.Groupoid
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# Paths inside the boundary arcs of a marked surface

The arcs are disjoint, so a path inside them stays in one arc, and a path inside them from the
midpoint of an arc to the midpoint of an arc is a trivial loop.
-/

noncomputable section

open Set unitInterval CategoryTheory

namespace ComplementaryLemmas.RelativeCharacter

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {S : ArcMarkedSurface 𝓝 F}

/-- A path inside the boundary arcs runs along one arc. -/
theorem exists_eq_map_edge {x y : F} (p : Path x y) (hp : ∀ t, p t ∈ ⋃ a, range (S.edge a)) :
    ∃ (a : S.Edge) (s t : I) (q : Path s t) (hx : x = S.edge a s) (hy : y = S.edge a t),
      p = (q.map (S.edge a).continuous).cast hx hy := by
  have := S.t2Space
  let : TopologicalSpace S.Edge := ⊥
  have : DiscreteTopology S.Edge := ⟨rfl⟩
  have he : Topology.IsClosedEmbedding fun z : S.Edge × I => S.edge z.1 z.2 :=
    (continuous_prod_of_discrete_left.2 fun a => (S.edge a).continuous).isClosedEmbedding
      S.injective
  have hp' : ∀ t, p t ∈ range fun z : S.Edge × I => S.edge z.1 z.2 := fun t => by
    obtain ⟨a, s, h⟩ := mem_iUnion.1 (hp t)
    exact ⟨(a, s), h⟩
  let q : C(I, S.Edge × I) :=
    ⟨fun t => he.isEmbedding.toHomeomorph.symm ⟨p t, hp' t⟩, by fun_prop⟩
  have hq : ∀ t, S.edge (q t).1 (q t).2 = p t := fun t =>
    congrArg Subtype.val (he.isEmbedding.toHomeomorph.apply_symm_apply ⟨p t, hp' t⟩)
  have h1 : ∀ t, (q t).1 = (q 0).1 := fun t =>
    PreconnectedSpace.constant inferInstance (f := fun t => (q t).1) (by fun_prop)
  refine ⟨(q 0).1, (q 0).2, (q 1).2, ⟨⟨fun t => (q t).2, by fun_prop⟩, rfl, rfl⟩, ?_, ?_, ?_⟩
  · rw [hq, p.source]
  · rw [← h1 1, hq, p.target]
  · ext t
    exact (hq t).symm.trans (by rw [h1 t]; rfl)

/-- A path inside the boundary arcs from the midpoint of an arc to one of the others is a loop, and
its class is trivial. -/
theorem map_pathClass_eq_one {G : Type*} [Group G] (ρ : S.FundamentalGroupoid ⥤ SingleObj G)
    {a b : S.FundamentalGroupoid} (p : Path (S.basepoint a) (S.basepoint b))
    (hp : ∀ t, p t ∈ ⋃ a, range (S.edge a)) : (ρ.map (ArcMarkedSurface.pathClass p) : G) = 1 := by
  obtain ⟨c, s, t, q, hx, hy, rfl⟩ := exists_eq_map_edge p hp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (S.injective (a₁ := (a, _)) (a₂ := (c, s)) hx)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (S.injective (a₁ := (b, _)) (a₂ := (a, t)) hy)
  have : ContractibleSpace I := Convex.contractibleSpace (convex_Icc (0 : ℝ) 1) ⟨0, by simp⟩
  have hq : q.Homotopic (Path.refl _) := SimplyConnectedSpace.paths_homotopic q (Path.refl _)
  have h : ArcMarkedSurface.pathClass (S := S) (a := b) (b := b)
      ((q.map (S.edge b).continuous).cast hx hy) = 𝟙 b :=
    InducedCategory.hom_ext (Quotient.sound (hq.map (S.edge b)))
  exact (congrArg ρ.map h).trans (ρ.map_id b)

end ComplementaryLemmas.RelativeCharacter
