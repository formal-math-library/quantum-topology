/-
Transport of fundamental signs between two triangulations of a manifold with boundary.
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Relative.Degree
import Canon.DefectTQFT.Proofs.PL.Chains.SignedTuples

/-!
# Transport of fundamental signs relative to the boundary, in any dimension

An alternating chain of tuples is placed in two triangulations of an oriented manifold with
boundary, its boundary going to faces in the boundary of the manifold, and a map between the
complexes that is affine on the tuples is homotopic to the identity relative to the boundary. If
the chain goes to the chain of the fundamental signs in the one triangulation, it does so in the
other.

* `DefectTQFT.push_eq_signedTuples_of_homotopicRel`: the transport.
-/

open Function Set Module AlgebraicTopology AbstractSimplicialComplex
open Canon.Stellar (push push_swap exists_of_mem_support_push apply_perm_of_swap
  apply_eq_zero_of_swap exists_vertex_comp_eq)
open scoped Manifold

noncomputable section

namespace DefectTQFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W]
  {o : Manifold.Orientation I W} {T T' : TriangulationB W} {d : ℕ}

/-- **Transport of fundamental signs relative to the boundary.** -/
theorem push_eq_signedTuples_of_homotopicRel {ε : T.Simplex (d + 1) → ℤˣ}
    {ε' : T'.Simplex (d + 1) → ℤˣ} (hε : Manifold.IsFundamentalCycle o (T.signedChain ε))
    (hε' : Manifold.IsFundamentalCycle o (T'.signedChain ε'))
    {U : Type} [DecidableEq U] {z : (Fin (d + 2) → U) →₀ ℤ}
    (hz : ∀ i j, i ≠ j → z.mapDomain (· ∘ Equiv.swap i j) = -z)
    {φ : U → Fin T.numVertices} {ψ : U → Fin T'.numVertices}
    {p : U → Fin T.numVertices → ℝ} {q : U → Fin T'.numVertices → ℝ}
    (hp : ∀ s ∈ z.support, ∃ M ∈ T.complex.faces, ∀ i, φ (s i) ∈ M ∧ p (s i) ∈ closedFace M)
    (hq : ∀ s ∈ z.support, ∃ M ∈ T'.complex.faces, ∀ i, ψ (s i) ∈ M ∧ q (s i) ∈ closedFace M)
    (hbp : ∀ r ∈ (z.mapDomain Fin.tail).support, ∃ b : Finset (Fin T.numVertices),
      (∀ y : T.complex.stdRealization, (y : Fin T.numVertices → ℝ) ∈ closedFace b →
        T.toHomeomorph y ∈ I.boundary W) ∧ ∀ i, φ (r i) ∈ b ∧ p (r i) ∈ closedFace b)
    (hbq : ∀ r ∈ (z.mapDomain Fin.tail).support, ∃ b : Finset (Fin T'.numVertices),
      (∀ y : T'.complex.stdRealization, (y : Fin T'.numVertices → ℝ) ∈ closedFace b →
        T'.toHomeomorph y ∈ I.boundary W) ∧ ∀ i, ψ (r i) ∈ b ∧ q (r i) ∈ closedFace b)
    (c : C(T.complex.stdRealization, T'.complex.stdRealization))
    (hc : ∀ s ∈ z.support, ∀ (x : stdSimplex ℝ (Fin (d + 2))) (y : T.complex.stdRealization),
      (y : Fin T.numVertices → ℝ) = ∑ i, x i • p (s i) →
        (c y : Fin T'.numVertices → ℝ) = ∑ i, x i • q (s i))
    (hH : ContinuousMap.HomotopicRel (T.toHomeomorph : C(T.complex.stdRealization, W))
      ((T'.toHomeomorph : C(T'.complex.stdRealization, W)).comp c)
      (T.toHomeomorph ⁻¹' I.boundary W))
    (hφ : push φ z = signedTuples T ε) : push ψ z = signedTuples T' ε' := by
  classical
  have hfaces : ∀ {X : TriangulationB W} {χ : U → Fin X.numVertices}
      {P : U → Fin X.numVertices → ℝ},
      (∀ s ∈ z.support, ∃ M ∈ X.complex.faces, ∀ i, χ (s i) ∈ M ∧ P (s i) ∈ closedFace M) →
      ∀ r ∈ (push χ z).support, Finset.univ.image r ∈ X.complex.faces := by
    intro X χ P h r hr
    obtain ⟨s, hs, rfl⟩ := exists_of_mem_support_push hr
    obtain ⟨M, hM, hMs⟩ := h s hs
    refine (X.complex.isRelLowerSet_faces hM).2 (fun v hv => ?_) (Finset.univ_nonempty.image _)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    exact (hMs i).1
  refine Finsupp.ext fun s => ?_
  by_cases h : Injective s ∧ Finset.univ.image s ∈ T'.complex.faces
  · obtain ⟨t, π, rfl⟩ := exists_vertex_comp_eq h.1 h.2
    have : Nonempty T.complex.stdRealization :=
      ⟨T.toHomeomorph.symm (t.toSingular stdSimplex.barycenter)⟩
    have : Nonempty T'.complex.stdRealization :=
      ⟨T'.toHomeomorph.symm (t.toSingular stdSimplex.barycenter)⟩
    rw [apply_perm_of_swap (push_swap hz ψ), signedTuples_vertex_comp,
      TriangulationB.apply_vertex_eq_sign_of_homologousRel (o := o) hε.1 (ε := ε') (ε' := ε)
        (fun t b hb hi => Manifold.IsLocalCycleAt.of_homologousRel (hε'.2.2 _ hi)
          (TriangulationB.homologousRel_signedChain_single ε' t hb).symm)
        (fun t b hb hi => Manifold.IsLocalCycleAt.of_homologousRel (hε.2.2 _ hi)
          (TriangulationB.homologousRel_signedChain_single ε t hb).symm)
        (push_swap hz ψ) (push_swap hz φ)
        (hfaces hq) (hfaces hp)
        (fun t' => by rw [hφ, signedTuples_vertex])
        (fun x hx => (TriangulationB.homologousRel_affineChain_of_homotopicRel hz hp hq hbp hbq c
          hc hH hx).symm) t]
  · have h1 : push ψ z s = 0 := by
      by_contra e
      exact h ⟨by_contra fun hi => e (apply_eq_zero_of_swap (push_swap hz ψ) hi),
        hfaces hq s (Finsupp.mem_support_iff.2 e)⟩
    rw [h1]
    exact (by_contra fun e => h (mem_of_signedTuples_ne_zero e)).symm

end DefectTQFT

end
