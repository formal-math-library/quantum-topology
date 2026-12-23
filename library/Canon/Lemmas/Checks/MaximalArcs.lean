/-
Maximal sets of compatible arcs are the sets of arcs of glued triangles.
-/
import Canon.Lemmas.Checks.GluedTriangulationArcs
import Canon.Lemmas.MarkedSurface.FaceOrientation
import Canon.Lemmas.Surface.ClosingTriangles

/-!
# Ideal triangulations by arcs and by glued triangles

For Fomin, Shapiro and Thurston an ideal triangulation of a bordered surface with marked points is a
maximal set of pairwise compatible arcs.  Its arcs cut the surface into triangles, and these close
up.  So the ideal triangulations are exactly the sets of arcs of the triangulations by glued
triangles, `Surface.PuncturedIdealTriangulation`, as soon as there is one of these.

## Main results

* `Checks.GluedTriangulation.exists_range_eq`: arcs that cut a surface into triangles are the arcs
  of glued triangles.
* `Checks.GluedTriangulation.isIdealTriangulation_iff_exists`: the maximal sets of pairwise
  compatible arcs are the sets of arcs of glued triangles.
-/

open Set Surface
open scoped Manifold

namespace Checks.GluedTriangulation

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S] {M : Finset S}

/-- Arcs that cut a surface into triangles are the arcs of closed triangles glued onto it. -/
theorem exists_range_eq {o : Manifold.Orientation (𝓡∂ 2) S} {κ : Type*}
    {A : κ → MarkedSurface.Arc (𝓡∂ 2) M} (R : MarkedSurface.Realisation o A) :
    ∃ (F E : Type) (T : PuncturedIdealTriangulation S (M : Set S) F E),
      range A = {B | ∃ a : T.Arc, B.IsRepresentative (closedEdge T a.1)} := by
  let lam : IdealTriangulation ((M : Set S)ᶜ : Set S) _ _ := R.triangulation
  have : Finite (κ ⊕ Fin R.segmentCount) :=
    Finite.of_surjective (fun q : Fin R.faceCount × Fin 3 => lam.side q.1 q.2) fun e => by
      obtain ⟨f, k, h⟩ := lam.side_surjective e
      exact ⟨(f, k), h⟩
  obtain ⟨n, ⟨ψ⟩⟩ := Finite.exists_equiv_fin (κ ⊕ Fin R.segmentCount)
  obtain ⟨T, hT⟩ := IdealTriangulation.exists_toIdealTriangulation_eq M.finite_toSet
    (lam.reindexBoth (Equiv.refl _) ψ.symm)
  have hb : ∀ i, T.toIdealTriangulation.IsBoundaryEdge (ψ i) ↔ i.isRight := fun i => by
    rw [← R.isBoundaryEdge_iff, hT]
    exact existsUnique_congr fun q => ψ.injective.eq_iff
  have he : ∀ i, closedEdge T (ψ i) = closure (Subtype.val '' lam.edgeSet i) := fun i => by
    rw [closedEdge_eq_closure, hT, IdealTriangulation.reindexBoth_edgeSet, ψ.symm_apply_apply]
  refine ⟨_, _, T, Set.ext fun B => ⟨?_, ?_⟩⟩
  · rintro ⟨i, rfl⟩
    exact ⟨⟨ψ (.inl i), fun h => by simpa using (hb _).1 h⟩, by rw [he]; exact R.isRepresentative i⟩
  · rintro ⟨⟨e, hn⟩, h, rfl⟩
    obtain ⟨i | r, rfl⟩ := ψ.surjective e
    · obtain ⟨h', hi⟩ := R.isRepresentative i
      exact ⟨i, by rw [← hi]; congr 1; exact (he _).symm⟩
    · exact absurd ((hb _).2 rfl) hn

/-- **Maximal sets of compatible arcs are the sets of arcs of glued triangles.**  Let `S` be a
connected oriented surface with the set `M` of marked points on which some triangles can be glued
with their corners at the marked points.  A set of arcs is an ideal triangulation in the sense of
Fomin, Shapiro and Thurston exactly when it consists of the arcs of some triangles of this kind,
each edge on which two sides lie being drawn on `S` with its ends. -/
theorem isIdealTriangulation_iff_exists [ConnectedSpace S] (o : Manifold.Orientation (𝓡∂ 2) S)
    {F₀ E₀ : Type*} (T₀ : PuncturedIdealTriangulation S (M : Set S) F₀ E₀)
    (𝒜 : Set (MarkedSurface.Arc (𝓡∂ 2) M)) :
    MarkedSurface.IsIdealTriangulation 𝒜 ↔
      ∃ (F E : Type) (T : PuncturedIdealTriangulation S (M : Set S) F E),
        𝒜 = {A | ∃ a : T.Arc, A.IsRepresentative (closedEdge T a.1)} := by
  constructor
  · intro h𝒜
    have := T₀.finite_faces
    have : ConnectedSpace {x : S // x ∉ (↑M : Set S)} := MarkedSurface.connectedSpace_notMem M
    obtain ⟨n, ⟨ε⟩⟩ := Finite.exists_equiv_fin F₀
    let lam : IdealTriangulation {x : S // x ∉ (↑M : Set S)} (Fin n) E₀ :=
      T₀.toIdealTriangulation.reindexBoth ε.symm (Equiv.refl E₀)
    obtain ⟨o', hpos⟩ : ∃ o' : Manifold.Orientation (𝓡∂ 2) S,
        ∀ f, MarkedSurface.IsPositiveFaceMap o' fun x => (lam.faceMap f x).1 :=
      (MarkedSurface.forall_isPositiveFaceMap_or_neg lam o).elim (⟨_, ·⟩) (⟨_, ·⟩)
    obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, L, π, hπ, hL⟩ :=
      FareySet.IdealTriangulation.exists_lift_of_surface lam
    have hlift : MarkedSurface.IsPositiveLift o' L := ⟨n, lam, π, hπ, hL, hpos⟩
    obtain ⟨R⟩ := hlift.exists_realisation (A := ((↑) : 𝒜 → _)) Subtype.val_injective
      (by rwa [Subtype.range_coe])
    simpa using exists_range_eq R
  · rintro ⟨F, E, T, rfl⟩
    obtain ⟨A, -, hA, hr⟩ := exists_isIdealTriangulation T
    convert hA using 1
    ext B
    constructor
    · rintro ⟨a, hB, rfl⟩
      obtain ⟨_, ha⟩ := hr a
      exact ⟨a, ha.symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, hr a⟩

end Checks.GluedTriangulation
