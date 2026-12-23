/-
Fundamental signs carried along homotopies of pairs.
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Relative.Degree
import Canon.DefectTQFT.Proofs.PL.Chains.SignedTuples

/-!
# Fundamental signs along homotopies keeping the boundary

An alternating chain is placed in two triangulations of a manifold with boundary, its faces going
into the boundary.  A map affine on it, joined to the identity by a homotopy that moves no boundary
point into the interior, carries fundamental signs to fundamental signs.  The boundary points may
move along the boundary during the homotopy, as they do when a collar is pressed.

## Main results

* `FieldTheoryResults.Orbifold.push_eq_signedTuples_of_homotopy`: the transport.
-/

open Function Set Module AlgebraicTopology AbstractSimplicialComplex
open Canon.Stellar (push push_swap exists_of_mem_support_push apply_perm_of_swap
  apply_eq_zero_of_swap exists_vertex_comp_eq affineChain InFace)
open scoped Manifold

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W]
  {o : Manifold.Orientation I W} {T T' : TriangulationB W} {d : ℕ}
  {U : Type} [DecidableEq U] {z : (Fin (d + 2) → U) →₀ ℤ}
  {φ : U → Fin T.numVertices} {ψ : U → Fin T'.numVertices}
  {p : U → Fin T.numVertices → ℝ} {q : U → Fin T'.numVertices → ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I 1 W] in
/-- Placed tuples, moved to the vertices, bound a chain relative to an inner point. -/
theorem exists_boundary_vertices_sub {X : TriangulationB W} [Nonempty X.complex.stdRealization]
    (hz : ∀ i j, i ≠ j → z.mapDomain (· ∘ Equiv.swap i j) = -z)
    {χ : U → Fin X.numVertices} {P : U → Fin X.numVertices → ℝ}
    (hP : ∀ s ∈ z.support, ∃ M ∈ X.complex.faces, ∀ i, χ (s i) ∈ M ∧ P (s i) ∈ closedFace M)
    (hbP : ∀ r ∈ (z.mapDomain Fin.tail).support, ∃ b : Finset (Fin X.numVertices),
      (∀ y : X.complex.stdRealization, (y : Fin X.numVertices → ℝ) ∈ closedFace b →
        X.toHomeomorph y ∈ I.boundary W) ∧ ∀ i, χ (r i) ∈ b ∧ P (r i) ∈ closedFace b)
    {x : W} (hx : x ∉ I.boundary W) :
    ∃ w, ∃ u ∈ singularChainsIn W {x}ᶜ (d + 1),
      singularChainBoundary W (d + 2) w =
        singularChainPush (d + 1) (X.toHomeomorph : C(X.complex.stdRealization, W))
            (affineChain X.complex P z) -
          singularChainPush (d + 1) (X.toHomeomorph : C(X.complex.stdRealization, W))
            (affineChain X.complex (fun v => Pi.single v 1) (push χ z)) + u := by
  classical
  have hvert : ∀ {b : Finset (Fin X.numVertices)} {v}, v ∈ b →
      (Pi.single v 1 : Fin X.numVertices → ℝ) ∈ closedFace b := fun {b v} hv =>
    ⟨single_mem_stdSimplex ℝ v,
      fun k hk => Pi.single_eq_of_ne (by rintro rfl; exact hk hv) _⟩
  obtain ⟨w, u, hu, hw⟩ := Canon.Stellar.exists_boundary_affineChain_sub_of_swap hz
    (p := fun v => Pi.single (χ v) 1) (p' := P) (S := X.toHomeomorph ⁻¹' {x}ᶜ)
    (fun s hs => (hP s hs).imp fun M h => ⟨h.1, fun i => ⟨hvert (h.2 i).1, (h.2 i).2⟩⟩)
    fun r hr => (hbP r hr).imp fun b h =>
      ⟨fun y hy e => hx (show x ∈ I.boundary W from
        (show X.toHomeomorph y = x from e) ▸ h.1 y hy),
        fun i => ⟨hvert (h.2 i).1, (h.2 i).2⟩⟩
  refine ⟨singularChainPush (d + 2) (X.toHomeomorph : C(X.complex.stdRealization, W)) w,
    singularChainPush (d + 1) (X.toHomeomorph : C(X.complex.stdRealization, W)) u,
    singularChainPush_mem_singularChainsIn (d + 1) _ (fun y hy => hy) hu, ?_⟩
  rw [singularChainBoundary_singularChainPush, Canon.Stellar.affineChain_push]
  simp only [← map_sub, ← map_add, comp_def]
  exact congrArg _ hw

/-- **Fundamental signs along a homotopy of pairs.**  The chain goes to the fundamental signs in
the second triangulation if it does in the first. -/
theorem push_eq_signedTuples_of_homotopy {ε : T.Simplex (d + 1) → ℤˣ}
    {ε' : T'.Simplex (d + 1) → ℤˣ} (hε : Manifold.IsFundamentalCycle o (T.signedChain ε))
    (hε' : Manifold.IsFundamentalCycle o (T'.signedChain ε'))
    (hz : ∀ i j, i ≠ j → z.mapDomain (· ∘ Equiv.swap i j) = -z)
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
    (hH : ContinuousMap.HomotopicWith (T.toHomeomorph : C(T.complex.stdRealization, W))
      ((T'.toHomeomorph : C(T'.complex.stdRealization, W)).comp c)
      fun f => ∀ y, T.toHomeomorph y ∈ I.boundary W → f y ∈ I.boundary W)
    (hφ : push φ z = DefectTQFT.signedTuples T ε) :
    push ψ z = DefectTQFT.signedTuples T' ε' := by
  classical
  obtain ⟨F⟩ := hH
  have hface : ∀ {X : TriangulationB W} {χ : U → Fin X.numVertices}
      {P : U → Fin X.numVertices → ℝ},
      (∀ s ∈ z.support, ∃ M ∈ X.complex.faces, ∀ i, χ (s i) ∈ M ∧ P (s i) ∈ closedFace M) →
      ∀ r ∈ (push χ z).support, Finset.univ.image r ∈ X.complex.faces := fun {X χ P} h r hr => by
    obtain ⟨s, hs, rfl⟩ := exists_of_mem_support_push hr
    obtain ⟨M, hM, hMs⟩ := h s hs
    exact (X.complex.isRelLowerSet_faces hM).2
      (Finset.image_subset_iff.2 fun i _ => (hMs i).1) (Finset.univ_nonempty.image _)
  -- relative to every inner point the two pushed chains are homologous
  have hhom : ∀ x : W, I.IsInteriorPoint x → ∀ [Nonempty T.complex.stdRealization]
      [Nonempty T'.complex.stdRealization], HomologousRel {x}ᶜ
        (singularChainPush (d + 1) (T'.toHomeomorph : C(T'.complex.stdRealization, W))
          (affineChain T'.complex (fun v => Pi.single v 1) (push ψ z)))
        (singularChainPush (d + 1) (T.toHomeomorph : C(T.complex.stdRealization, W))
          (affineChain T.complex (fun v => Pi.single v 1) (push φ z))) := by
    intro x hx _ _
    have hxb : x ∉ I.boundary W := (I.isInteriorPoint_iff_not_isBoundaryPoint x).1 hx
    obtain ⟨w₁, u₁, hu₁, hw₁⟩ := exists_boundary_vertices_sub hz hp hbp hxb
    obtain ⟨w₂, u₂, hu₂, hw₂⟩ := exists_boundary_vertices_sub hz hq hbq hxb
    have hin : ∀ {X : TriangulationB W} {χ : U → Fin X.numVertices}
        {P : U → Fin X.numVertices → ℝ},
        (∀ s ∈ z.support, ∃ M ∈ X.complex.faces, ∀ i, χ (s i) ∈ M ∧ P (s i) ∈ closedFace M) →
        ∀ s ∈ z.support, InFace X.complex P s := fun h s hs =>
      (h s hs).imp fun M hM => ⟨hM.1, fun i => (hM.2 i).2⟩
    have hedge : affineChain T.complex p (z.mapDomain Fin.tail) ∈
        singularChainsIn T.complex.stdRealization (T.toHomeomorph ⁻¹' I.boundary W) d := by
      refine Canon.Stellar.affineChain_mem_singularChainsIn fun r hr => ⟨?_,
        (hbp r hr).imp fun b h => ⟨h.1, fun i => (h.2 i).2⟩⟩
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hr)
      exact (hin hp s hs).comp Fin.succ
    have hmove : prismOperator F.toHomotopy.toContinuousMap d
        (affineChain T.complex p (z.mapDomain Fin.tail)) ∈ singularChainsIn W {x}ᶜ (d + 1) :=
      prismOperator_mem_singularChainsIn F.toHomotopy.toContinuousMap d
        (T := {x}ᶜ) (fun y hy t (e : F (t, y) = x) => hxb (e ▸ F.prop' t y hy)) hedge
    refine HomologousRel.symm
      ⟨prismOperator F.toHomotopy.toContinuousMap (d + 1) (affineChain T.complex p z) - w₂ + w₁,
        ((d + 2 : ℕ) : ℤ) • prismOperator F.toHomotopy.toContinuousMap d
          (affineChain T.complex p (z.mapDomain Fin.tail)) + u₂ - u₁,
        Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hmove) hu₂) hu₁, ?_⟩
    have e₀ : homotopySlice F.toHomotopy.toContinuousMap 0 =
        (T.toHomeomorph : C(T.complex.stdRealization, W)) :=
      ContinuousMap.ext F.apply_zero
    have e₁ : homotopySlice F.toHomotopy.toContinuousMap 1 =
        (T'.toHomeomorph : C(T'.complex.stdRealization, W)).comp c :=
      ContinuousMap.ext F.apply_one
    rw [map_add, map_sub, hw₁, hw₂, singularChainBoundary_prismOperator_succ,
      Canon.Stellar.singularChainBoundary_affineChain_of_swap hz (hin hp), e₀, e₁,
      singularChainPush_comp,
      Canon.Stellar.singularChainPush_affineChain c (hin hp) (hin hq) hc, map_smul]
    abel
  refine Finsupp.ext fun s => ?_
  by_cases h : Injective s ∧ Finset.univ.image s ∈ T'.complex.faces
  · obtain ⟨t, π, rfl⟩ := exists_vertex_comp_eq h.1 h.2
    have : Nonempty T'.complex.stdRealization :=
      ⟨T'.toHomeomorph.symm (t.toSingular stdSimplex.barycenter)⟩
    have : Nonempty T.complex.stdRealization :=
      ⟨T.toHomeomorph.symm (t.toSingular stdSimplex.barycenter)⟩
    rw [apply_perm_of_swap (push_swap hz ψ), DefectTQFT.signedTuples_vertex_comp,
      TriangulationB.apply_vertex_eq_sign_of_homologousRel (o := o) hε.1 (ε := ε') (ε' := ε)
        (fun t b hb hi => Manifold.IsLocalCycleAt.of_homologousRel (hε'.2.2 _ hi)
          (TriangulationB.homologousRel_signedChain_single ε' t hb).symm)
        (fun t b hb hi => Manifold.IsLocalCycleAt.of_homologousRel (hε.2.2 _ hi)
          (TriangulationB.homologousRel_signedChain_single ε t hb).symm)
        (push_swap hz ψ) (push_swap hz φ) (hface hq) (hface hp)
        (fun t' => by rw [hφ, DefectTQFT.signedTuples_vertex]) (fun x hx => hhom x hx) t]
  · have h1 : push ψ z s = 0 := by
      by_contra e
      exact h ⟨by_contra fun hi => e (apply_eq_zero_of_swap (push_swap hz ψ) hi),
        hface hq s (Finsupp.mem_support_iff.2 e)⟩
    rw [h1]
    exact (by_contra fun e => h (DefectTQFT.mem_of_signedTuples_ne_zero e)).symm

end FieldTheoryResults.Orbifold
