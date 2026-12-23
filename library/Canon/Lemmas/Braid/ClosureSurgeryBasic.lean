import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix
import Canon.QuantumInvariant.ClosureSurgery

/-!
# Surgery along closed braids: general properties

The empty word on no strands closes to the empty link, and surgery along it gives the 3-sphere.
A manifold obtained by surgery along a closed braid is not empty, compact, connected and of
dimension 3, and surgery presentations pass to diffeomorphic oriented manifolds.
-/

open scoped Manifold ContDiff

namespace Braid

/-- Every framed link without components is the framed closure of the empty word on no
strands. -/
theorem isFramedClosure_nil_zero
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0)
    (e : Fin 0 → ReshetikhinTuraev.Component ([] : List (Fin (0 - 1) × Bool))) :
    IsFramedClosure ([] : List (Fin (0 - 1) × Bool)) L e :=
  ⟨fun c => c.elim0, ClosedBraid.closedBraid _ (fun c => c.elim0) fun k => k.elim0,
    ClosedBraid.isClosedBraidFrom_closedBraid _ _ _, Knot.Link.isotopic_of_zero _ _,
    fun c => c.elim0, fun c => c.elim0⟩

/-- The names of the components of a framed closure of a braid word are a bijection between the
components of the link and the cycles of the permutation of the word. -/
theorem IsFramedClosure.bijective {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {e : Fin m → ReshetikhinTuraev.Component w} (h : IsFramedClosure w L e) :
    Function.Bijective e := by
  obtain ⟨f, L₀, hf, -, he, -⟩ := h
  constructor
  · intro c c' hcc
    rw [he c, he c'] at hcc
    have h1 : (strandPerm w).SameCycle (f c) (f c') := Quotient.exact hcc
    obtain ⟨c₀, -, huniq⟩ := hf.1 (f c')
    exact (huniq c h1).trans (huniq c' (Equiv.Perm.SameCycle.refl _ _)).symm
  · intro k
    obtain ⟨k, rfl⟩ := Quotient.exists_rep k
    obtain ⟨c, hc, -⟩ := hf.1 k
    exact ⟨c, (he c).trans (Quotient.sound hc)⟩

/-- The 3-sphere with its standard orientation is obtained by surgery along the closure of the
empty word on no strands, the empty link. -/
theorem isClosureSurgery_nil_sphere :
    IsClosureSurgery ([] : List (Fin (0 - 1) × Bool))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) :=
  ⟨0, ⟨(ClosedBraid.closedBraid ([] : List (Fin (0 - 1) × Bool)) (fun c : Fin 0 => c.elim0)
    fun k => k.elim0).toSphere, fun c => c.elim0⟩, fun c => c.elim0,
    isFramedClosure_nil_zero _ _, Kirby.isSurgery_sphere_of_fin_zero _⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- A manifold obtained by surgery along a closed braid is not empty. -/
theorem IsClosureSurgery.nonempty (h : IsClosureSurgery w M o) : Nonempty M := by
  obtain ⟨m, L, e, -, hs⟩ := h
  exact hs.nonempty

/-- A manifold obtained by surgery along a closed braid is compact. -/
theorem IsClosureSurgery.compactSpace (h : IsClosureSurgery w M o) : CompactSpace M := by
  obtain ⟨m, L, e, -, hs⟩ := h
  exact hs.compactSpace

/-- A manifold obtained by surgery along a closed braid is connected. -/
theorem IsClosureSurgery.connectedSpace (h : IsClosureSurgery w M o) : ConnectedSpace M := by
  obtain ⟨m, L, e, -, hs⟩ := h
  exact hs.connectedSpace

/-- A manifold obtained by surgery along a closed braid has dimension 3. -/
theorem IsClosureSurgery.finrank_eq (h : IsClosureSurgery w M o) : Module.finrank ℝ E = 3 := by
  obtain ⟨m, L, e, -, hs⟩ := h
  exact hs.finrank_eq

/-- Surgery presentations along closed braids pass to diffeomorphic oriented manifolds. -/
theorem IsClosureSurgery.of_diffeomorphic [IsManifold I ∞ M] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'} (h : IsClosureSurgery w M o)
    (hd : o.Diffeomorphic o') : IsClosureSurgery w M' o' := by
  obtain ⟨m, L, e, hL, hs⟩ := h
  exact ⟨m, L, e, hL, hs.of_diffeomorphic hd⟩

end Braid
