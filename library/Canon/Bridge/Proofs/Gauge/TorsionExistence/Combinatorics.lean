/-
Acyclic cochains of a local system on a triangulated closed oriented three-manifold.
-/
import Canon.Bridge.Proofs.Gauge.TorsionExistence.Acyclicity
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Frames
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.EulerCount
import Canon.Bridge.Proofs.Manifold.Orientable

/-!
# Local systems on triangulations of closed oriented three-manifolds

A triangulation of a closed oriented three-manifold is a pseudomanifold with a fundamental cycle
and has as many vertices and triangles as edges and tetrahedra.  So for a system of frames of a
connection on it exactness of the cochains in the degrees zero and one gives exactness in every
degree and invertible Laplacians.

## Main results

* `Gauge.IsReidemeisterTorsion.IsFrameSystem.transpose_mul_self`: transition matrices are
  orthogonal.
* `Gauge.IsReidemeisterTorsion.IsFrameSystem.isExact_of_low_degrees`: the exactness.
-/

namespace Gauge

open scoped Manifold ContDiff Matrix

open Matrix Canon

namespace IsReidemeisterTorsion

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {r : ℕ}
  {A : Connection I M G} {B : LinearMap.BilinForm ℝ 𝔸} {T : TriangulationB M}
  {e : Finset (Fin T.numVertices) → Fin r → M → 𝔸}
  {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}

/-- The transition matrices of a system of frames are orthogonal. -/
theorem IsFrameSystem.transpose_mul_self (hFS : IsFrameSystem A B T e g)
    {s s' : Finset (Fin T.numVertices)} (hs : s ∈ faces T) (hs' : s' ∈ faces T) (h : s ⊆ s') :
    (g s s')ᵀ * g s s' = 1 := by
  obtain ⟨x, hx⟩ := openStar_nonempty T hs'
  ext j k
  have h1 := (hFS.1 s hs).2.2 x (openStar_anti T h hx) j k
  rw [hFS.2 s hs s' hs' h x hx j, hFS.2 s hs s' hs' h x hx k,
    bilin_sum_smul_sum_smul ((hFS.1 s' hs').2.2 x hx)] at h1
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h1

end

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {r : ℕ}
  {A : Connection (𝓡 3) M G} {B : LinearMap.BilinForm ℝ 𝔸} {T : TriangulationB M}
  {e : Finset (Fin T.numVertices) → Fin r → M → 𝔸}
  {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}

omit [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- The faces of one dimension, counted in the complex of the triangulation. -/
theorem card_face_eq_card_simplicesOfDim (T : TriangulationB M) (k : ℕ) :
    Fintype.card (Face (faces T) k) =
      (Triangulation.simplicesOfDim ⟨T.numVertices, T.complex, T.toHomeomorph⟩ k).card := by
  classical
  refine (Fintype.card_congr (β := {s // s ∈ (faces T).filter (·.card = k + 1)})
    (Equiv.subtypeEquivRight fun s => by simp)).trans ?_
  rw [Fintype.card_coe]
  congr 1
  ext s
  simp [Triangulation.simplicesOfDim, mem_faces]

/-- **Exactness from the low degrees.**  On a triangulation of a closed oriented three-manifold
the cochains of a system of frames that are exact in the degrees zero and one are exact in every
degree, and the Laplacians are invertible. -/
theorem IsFrameSystem.isExact_of_low_degrees (hFS : IsFrameSystem A B T e g)
    (hor : Manifold.IsOrientableB (𝓡 3) M)
    (h0 : ∀ w, coboundary (faces T) g 1 0 *ᵥ w = 0 → w = 0)
    (h1 : ∀ w, coboundary (faces T) g 2 1 *ᵥ w = 0 →
      ∃ b, coboundary (faces T) g 1 0 *ᵥ b = w) :
    (∀ q, (laplacian (faces T) g q).det ≠ 0) ∧
      ∀ q w, coboundary (faces T) g (q + 2) (q + 1) *ᵥ w = 0 →
        ∃ b, coboundary (faces T) g (q + 1) q *ᵥ b = w := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  let T' : Triangulation M := ⟨T.numVertices, T.complex, T.toHomeomorph⟩
  have hor' : IsOrientableManifold 3 M := Bridge.isOrientableManifold_of_isOrientableB hor
  have hb : manifoldBoundary 3 M = ∅ :=
    manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace
  have hrange : ∀ s, (∃ q : {s // s ∈ faces T}, q.1 = s) ↔ s ∈ T'.complex.faces := fun s =>
    ⟨by rintro ⟨q, rfl⟩; exact mem_faces.1 q.2, fun hs => ⟨⟨s, mem_faces.2 hs⟩, rfl⟩⟩
  have hcard : ∀ s : {s // s ∈ faces T}, s.1.card = s.1.card - 1 + 1 := fun s => by
    have := Finset.card_pos.2 (T.nonempty_of_mem s.1 (mem_faces.1 s.2))
    omega
  have hS : IsSphereLinked (Subtype.val : {s // s ∈ faces T} → Finset (Fin T.numVertices))
      (fun s => s.1.card - 1) :=
    T'.isSphereLinked hor'.1 hb Subtype.val _ Subtype.val_injective hcard hrange
  obtain ⟨o, ho⟩ := T'.exists_isExactAbove hor' hb (σ := {s // s ∈ faces T}) Subtype.val
    (fun s => s.1.card - 1) Subtype.val_injective hcard hrange
  have hcyc : ∀ a : {s // s ∈ faces T}, ∑ t, simplexIncidence a.1 t.1 * o t = 0 :=
    fun a => ho.incidence_cycle a
  have hunit : ∀ t : {s // s ∈ faces T}, t.1.card - 1 = 3 → IsUnit (o t) :=
    fun t ht => ho.isUnit_top ht
  have h3 : ∀ u, (coboundary (faces T) g 3 2)ᵀ *ᵥ u = 0 → u = 0 := fun u hu =>
    eq_zero_of_transpose_coboundary_mulVec_eq_zero (F := faces T) (g := g)
      (fun _ hs _ hs' _ hs'' h h' => hFS.mul_eq hs hs' hs'' h h')
      (fun _ hs _ hs' h => hFS.transpose_mul_self hs hs' h) hS hcyc hunit h0 hu
  refine isExact_of_euler hFS.coboundary_mul_coboundary h0 h1 h3 (fun q => ⟨fun s => ?_⟩) ?_
  · have : s.1.card - 1 ≤ 3 := hS.deg_le ⟨s.1, s.2.1⟩
    have h := s.2.2
    omega
  · have e1 := T'.card_edgeFaces_eq_add hor'.1 hb
    have e2 := T'.card_triangleFaces_eq hor'.1 hb
    simp only [card_face_eq_card_simplicesOfDim]
    change (T'.simplicesOfDim 0).card + (T'.simplicesOfDim 2).card =
      (T'.simplicesOfDim 1).card + (T'.simplicesOfDim 3).card
    omega

end IsReidemeisterTorsion

end Gauge
