/-
Plain arcs of a Farey set with one orbit of cusps as a system of exchanges.
-/
import Canon.Lemmas.Cluster.SemifieldSeed.FlipSystem
import Canon.Lemmas.FareySet.CuspPoint
import Canon.Lemmas.FareySet.TaggedExchanges

/-!
# Arcs of a Farey set with one orbit of cusps

When all cusps lie over one point no loop encloses an arc, so every arc of every triangulation can
be flipped and the arcs, without tags, form a system of exchanges in the sense of
`Cluster.FlipSystem.HasExchanges`.

* `FareySet.not_isLoopAround_of_subsingleton`: no loop encloses an arc.
* `FareySet.IdealTriangulation.subsingleton_cuspOrbit`: over one added point there is one orbit.
* `FareySet.IdealTriangulation.hasEnoughEdges_of_subsingleton`.
* `FareySet.IdealTriangulation.hasExchanges_arcs`: the arcs form a system of exchanges.
-/

open Set Relation

namespace FareySet

variable {C G : Type*} [CircularOrder C] [Group G] [MulAction G C]

/-- With one orbit of cusps no loop encloses an arc. -/
theorem not_isLoopAround_of_subsingleton [Subsingleton (CuspOrbit C G)] (l a : ArcOrbit C G)
    (q : CuspOrbit C G) : ¬ IsLoopAround l a q := by
  rintro ⟨b, u, g, -, -, horb, -, -⟩
  obtain ⟨k, hk⟩ := CuspOrbit.mk_eq_mk_iff.1
    (Subsingleton.elim (CuspOrbit.mk u : CuspOrbit C G) (CuspOrbit.mk b))
  exact horb k hk

namespace IdealTriangulation

/-- When one point is added to the surface all cusps lie over it, so there is one orbit. -/
theorem subsingleton_cuspOrbit {K : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [ChartedSpace (EuclideanHalfSpace 2) K] {P : Set K} {E ι : Type*} [TopologicalSpace E]
    [MulAction G E] [SimplyConnectedSpace E] {p : E → {x : K // x ∉ P}} {cusp : C → Filter E}
    (T : IdealTriangulation G p cusp ι) (hP : P.Subsingleton) :
    Subsingleton (CuspOrbit C G) := by
  obtain ⟨n, T₀, π, h1, h2, h3, h4, h5⟩ := T.exists_surface
  refine ⟨fun x y => ?_⟩
  induction x using Quotient.ind with
  | _ c =>
    induction y using Quotient.ind with
    | _ d =>
      exact CuspOrbit.mk_eq_mk_iff.2 (T.exists_smul_eq_of_cuspPoint_eq hP.finite
        (T₀ := T₀) (π := π) ⟨h1, h2, h3, h4⟩ h5
        (hP (T.cuspPoint_mem hP.finite c) (T.cuspPoint_mem hP.finite d)))

variable [IsFareyAction G C] {S E ι : Type*} [TopologicalSpace S] [TopologicalSpace E]
  [MulAction G E] [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E}
  (T : IdealTriangulation G p cusp ι) [Subsingleton (CuspOrbit C G)]

omit [IsFareyAction G C] in
/-- With one orbit of cusps the triangulation has enough edges. -/
theorem hasEnoughEdges_of_subsingleton : T.HasEnoughEdges := fun b u _ h => by
  obtain ⟨k, hk⟩ := CuspOrbit.mk_eq_mk_iff.1
    (Subsingleton.elim (CuspOrbit.mk u : CuspOrbit C G) (CuspOrbit.mk b))
  exact absurd hk (h k)

/-- **With one orbit of cusps the arcs form a system of exchanges.** -/
theorem hasExchanges_arcs [DecidableEq {j // T.IsInnerEdge j}] :
    Cluster.FlipSystem.HasExchanges (ArcOrbit.Compatible (C := C) (G := G))
      {j // T.IsInnerEdge j} where
  refl := ArcOrbit.compatible_self
  symm h := h.symm
  exists_labelling h := T.exists_labelling_arcs T.hasEnoughEdges_of_subsingleton h
  existsUnique_exchange {lab} hlab k := by
    have h := (T.hasFlips_arcSystem T.hasEnoughEdges_of_subsingleton).existsUnique_flip hlab.2
      (lab k) (mem_range_self k) fun l _ q => not_isLoopAround_of_subsingleton l _ q
    refine (existsUnique_congr fun γ => ?_).1 h
    rw [Cluster.FlipSystem.range_update hlab.1]
    exact Iff.rfl
  connected hX hY := T.reflTransGen_isFlipStep T.hasEnoughEdges_of_subsingleton hX hY
  exists_superset s hs := by
    obtain ⟨U, -, hU⟩ := T.exists_subset_arcs hs
    exact ⟨U.arcs, U.maximal_arcs, hU⟩

end IdealTriangulation

end FareySet
