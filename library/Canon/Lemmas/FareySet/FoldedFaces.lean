/-
Self-folded triangles of an ideal triangulation on a Farey set and of the surface.
-/
import Canon.Lemmas.Checks.FareySet.FoldedTriangles
import Canon.Lemmas.FareySet.LiftUnique
import Canon.Lemmas.QuantumTrace.FareyHiatt.GeometricLift

/-!
# Self-folded triangles as triangles of the surface

An ideal triangulation on the Farey set is the lift of an ideal triangulation of the surface.  Three
cusps span a self-folded triangle exactly when they are the vertices of a lift of a triangle of the
surface two sides of which are the same arc.

* `FareySet.IdealTriangulation.exists_surface_isSelfFoldedTriangle_iff`
-/

open Filter Topology

namespace FareySet.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

open Checks.FoldedTriangles in
/-- A lift of a triangle of the surface with its vertices at three cusps: the cusps are a corner of
the lifted triangulation over this triangle. -/
theorem isCorner_of_tendsto (T : IdealTriangulation G p cusp ι) {n : ℕ}
    {T₀ : Surface.IdealTriangulation S (Fin n) ι} {π : C × C × C → Fin n × Fin 3}
    (h : IsLift T T₀ π) {a b c : C} {f : Fin n} {k : Fin 3} {L : Surface.idealTriangle → E}
    (hL : Continuous L) (hp : ∀ z, p (L z) = T₀.faceMap f z)
    (ha : Tendsto L (vertexFilter k) (cusp a)) (hb : Tendsto L (vertexFilter (k + 1)) (cusp b))
    (hc : Tendsto L (vertexFilter (k + 2)) (cusp c)) :
    IsCorner T.label a b c ∧ π (a, b, c) = (f, k) := by
  have := T.isFareyAction
  have hcs := T.isQuotientCoveringMap.toContinuousConstSMul
  obtain ⟨v, x, y, hv, hπ⟩ := h.surjective (f, k)
  obtain ⟨M, hM, hpM, tv, tx, ty⟩ := h.exists_lift v x y hv
  rw [hπ] at hpM tv tx ty
  have := neBot_vertexFilter k
  obtain ⟨z₀⟩ : Nonempty Surface.idealTriangle := (vertexFilter k).nonempty_of_neBot
  obtain ⟨g, hg⟩ := T.isQuotientCoveringMap.apply_eq_iff_mem_orbit.mp
    ((hp z₀).trans (hpM z₀).symm)
  have key : L = fun z => g • M z :=
    T.isQuotientCoveringMap.isCoveringMap.eq_of_comp_eq hL (hM.const_smul g)
      (funext fun z => by
        simp only [Function.comp_apply, T.isQuotientCoveringMap.map_smul, hp z, hpM z]) z₀ hg.symm
  have hsmul : ∀ {j : Fin 3} {d e : C}, Tendsto L (vertexFilter j) (cusp d) →
      Tendsto M (vertexFilter j) (cusp e) → g • e = d := fun {j d e} hd he => by
    refine T.eq_of_tendsto_vertexFilter (L := L) (k := j) ?_ hd
    rw [key, ← T.map_smul_cusp]
    exact tendsto_map.comp he
  obtain rfl := hsmul ha tv
  obtain rfl := hsmul hb tx
  obtain rfl := hsmul hc ty
  have hgc := isCorner_smul T.label_smul g hv
  exact ⟨hgc, ((h.eq_iff _ _ _ _ _ _ hv hgc).2 ⟨g, rfl⟩).symm.trans hπ⟩

/-- **Self-folded triangles are triangles of the surface with two equal sides.**  Every ideal
triangulation `T` on the Farey set is the lift of an ideal triangulation `T₀` of the surface.  The
cusps `a`, `b`, `c` span a self-folded triangle of `T` exactly when some triangle `f` of `T₀` has a
lift `L` to the universal cover with its vertices at `a`, `b`, `c`, in the counterclockwise order,
and two of the three sides of `f` are the same arc of the surface. -/
theorem exists_surface_isSelfFoldedTriangle_iff (T : IdealTriangulation G p cusp ι) :
    ∃ (n : ℕ) (T₀ : Surface.IdealTriangulation S (Fin n) ι), T.IsGeometricLift T₀ ∧ ∀ a b c : C,
      T.IsSelfFoldedTriangle a b c ↔ ∃ (f : Fin n) (k : Fin 3) (L : Surface.idealTriangle → E),
        Continuous L ∧ (∀ z, p (L z) = T₀.faceMap f z) ∧ Tendsto L (vertexFilter k) (cusp a) ∧
          Tendsto L (vertexFilter (k + 1)) (cusp b) ∧ Tendsto L (vertexFilter (k + 2)) (cusp c) ∧
            ∃ i j, i ≠ j ∧ T₀.edgeSet (T₀.side f i) = T₀.edgeSet (T₀.side f j) := by
  obtain ⟨n, T₀, π, h⟩ := Checks.FoldedTriangles.exists_isLift T
  refine ⟨n, T₀, ⟨n, T₀, π, ⟨h.label_eq, h.rotate, h.surjective, h.eq_iff⟩, h.exists_lift,
    fun _ => rfl⟩, fun a b c => ⟨fun hf => ?_, ?_⟩⟩
  · have hc : IsCorner T.label a b c := ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1⟩
    obtain ⟨L, hL, hp, ha, hb, hcc⟩ := h.exists_lift a b c hc
    obtain ⟨i, j, hij, he⟩ := (h.isSelfFoldedTriangle_iff hc).1 hf
    rw [Checks.FoldedTriangles.image_idealSide, Checks.FoldedTriangles.image_idealSide] at he
    exact ⟨_, _, L, hL, hp, ha, hb, hcc, i, j, hij, he⟩
  · rintro ⟨f, k, L, hL, hp, ha, hb, hc, i, j, hij, he⟩
    obtain ⟨hcor, hπ⟩ := isCorner_of_tendsto T h hL hp ha hb hc
    refine (h.isSelfFoldedTriangle_iff hcor).2 ⟨i, j, hij, ?_⟩
    rw [Checks.FoldedTriangles.image_idealSide, Checks.FoldedTriangles.image_idealSide, hπ, he]

end FareySet.IdealTriangulation
