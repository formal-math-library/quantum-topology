import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.EdgeLoopSpan
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Parallel
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.TorusClass
import Canon.Lemmas.FundamentalGroup.TorusLoop

/-!
# The classes that normalise the adjoint torsion correspond

Two triangulations with parallel vectors on a boundary torus give classes of an edge loop and of
the signed triangles with these vectors.  The vectors are proportional, the loops are freely
homotopic in the torus and the signed triangles have plus or minus the same fundamental class, so
the comparison carries each class to the same multiple of the other, up to sign.

## Main results

* `SpineCalculus.Singular.LocalSystem.exists_comparison_edgeLoop`: degree one.
* `SpineCalculus.Singular.LocalSystem.exists_comparison_signing`: degree two.
-/

noncomputable section

namespace SpineCalculus.Singular

open Finsupp SingularSubdivision Matrix

variable {X : Type} [TopologicalSpace X] {F : Type} [Field F] {V : Type} [AddCommGroup V]
  [Module F V] {A : Set X}

/-- The first vertex of a simplex as a point. -/
theorem toSingular_vertices_zero (T : TriangulationB X) {k : ℕ} (s : T.Simplex k) :
    s.toSingular (vertices k 0) = T.vertex (s.vertex 0) :=
  coords_injective T <| by
    rw [coords_toSingular, coords_vertex]
    simp [vertices, Pi.single_apply]

/-- The triangles with signs and the vectors at their first vertices. -/
def signedChain (T : TriangulationB X) (ε : T.Simplex 2 → ℤ) (u : Fin T.numVertices → V) :
    T.Simplex 2 →₀ V :=
  Finsupp.equivFunOnFinite.symm fun s => (ε s : F) • u (s.vertex 0)

namespace LocalSystem

variable (ℒ : LocalSystem F V X)

/-- The signed triangles with parallel vectors and the signed triangles with integral
coefficients are related by the vectors. -/
theorem signedChain_mem_related {T : TriangulationB X} {ε : T.Simplex 2 → ℤ}
    (hε : T.IsTriangleSigning A ε) (u : Fin T.numVertices → V) {P : X → V}
    (hu : ∀ a, T.vertex a ∈ A → P (T.vertex a) = u a) :
    (signedChain (F := F) T ε u, Finsupp.equivFunOnFinite.symm ε) ∈
      relatedSimplices T (fun x => AddSubgroup.zmultiples (P x, (1 : ℤ))) A 2 := fun s => by
  refine ⟨?_, fun hs => ?_⟩
  · by_cases hs : T.carrier s.1 ⊆ A
    · refine ⟨ε s, ?_⟩
      show ε s • (P _, (1 : ℤ)) = _
      rw [toSingular_vertices_zero, hu _
        (toSingular_vertices_zero T s ▸ hs (toSingular_mem_carrier T s _))]
      simp [signedChain, Prod.smul_mk, Int.cast_smul_eq_zsmul]
    · exact ⟨0, by simp [signedChain, (hε s).2 hs, Prod.mk_zero_zero]⟩
  · simp [signedChain, (hε s).2 hs]

/-- Parallel vectors relate a local system to the trivial integral one. -/
theorem isRelatedOn_zmultiples {P : X → V}
    (hP : ∀ σ : C(Splx 1, X), Set.range σ ⊆ A →
      ℒ.val σ (P (σ (vertices 1 0))) = P (σ (vertices 1 1))) :
    ℒ.IsRelatedOn (LocalSystem.trivial X ℤ ℤ) (fun x => AddSubgroup.zmultiples (P x, (1 : ℤ)))
      A := by
  rintro σ hσ p ⟨n, rfl⟩
  exact ⟨n, Prod.ext (by simp [hP σ hσ, map_zsmul]) (by simp [trivial])⟩

/-- **Degree two.**  Signed triangles of a torus with vectors `a • P` at their first vertices are
carried to plus or minus `a` times those of the other triangulation. -/
theorem exists_comparison_signing [CharZero F] {T T' : TriangulationB X} {N : ℕ}
    (h : ℒ.IsFineFor T T' N) (h' : (LocalSystem.trivial X ℤ ℤ).IsFineFor T T' N)
    (hA : ∀ x ∈ A, ∃ t ∈ T.faces, T.carrier t ⊆ A ∧ x ∈ T.carrier t)
    (hA' : ∀ x ∈ A, ∃ t ∈ T'.faces, T'.carrier t ⊆ A ∧ x ∈ T'.carrier t)
    (e : A ≃ₜ Circle × Circle) {P : X → V} (hP0 : ∀ x ∈ A, P x ≠ 0)
    (hP : ∀ σ : C(Splx 1, X), Set.range σ ⊆ A →
      ℒ.val σ (P (σ (vertices 1 0))) = P (σ (vertices 1 1)))
    {u : Fin T.numVertices → V} (hu : ∀ a, T.vertex a ∈ A → P (T.vertex a) = u a) {a : F}
    {u' : Fin T'.numVertices → V} (hu' : ∀ i, T'.vertex i ∈ A → P (T'.vertex i) = a • u' i)
    {ε : T.Simplex 2 → ℤ} {ε' : T'.Simplex 2 → ℤ} (hε : T.IsTriangleSigning A ε)
    (hε' : T'.IsTriangleSigning A ε') (h0 : ε ≠ 0) (h0' : ε' ≠ 0)
    (hc : ℒ.simplexBdry T 1 (signedChain (F := F) T ε u) = 0)
    (hc' : ℒ.simplexBdry T' 1 (signedChain (F := F) T' ε' u') = 0) :
    ∃ s : ℤˣ, ℒ.comparison T T' N 2 (signedChain (F := F) T ε u) =
      ((s : ℤ) : F) • a • signedChain (F := F) T' ε' u' := by
  have H := ℒ.isRelatedOn_zmultiples hP
  -- the signs are integral cycles
  have hcycle : ∀ (U : TriangulationB X) (η : U.Simplex 2 → ℤ) (w : Fin U.numVertices → V),
      U.IsTriangleSigning A η → (∀ i, U.vertex i ∈ A → P (U.vertex i) = w i) →
      ℒ.simplexBdry U 1 (signedChain (F := F) U η w) = 0 →
      (LocalSystem.trivial X ℤ ℤ).simplexBdry U 1 (Finsupp.equivFunOnFinite.symm η) = 0 := by
    intro U η w hη hw hz
    refine Finsupp.ext fun q => ?_
    have hrel := H.simplexBdry_mem (signedChain_mem_related (F := F) hη w hw) q
    rw [hz] at hrel
    by_cases hq : U.carrier q.1 ⊆ A
    · obtain ⟨n, hn⟩ := hrel.1
      simp only [Finsupp.coe_zero, Pi.zero_apply, Prod.smul_mk, Prod.mk.injEq, smul_eq_mul,
        mul_one] at hn
      rw [← hn.2, Finsupp.coe_zero, Pi.zero_apply]
      by_contra hne
      refine hP0 _ (hq (toSingular_mem_carrier U q (vertices 1 0))) ?_
      have h2 : (n : F) • P (q.toSingular (vertices 1 0)) = 0 := by
        rw [Int.cast_smul_eq_zsmul]
        exact hn.1
      exact (smul_eq_zero.1 h2).resolve_left (Int.cast_ne_zero.2 hne)
    · exact (hrel.2 hq).2
  have hscale : signedChain (F := F) T' ε' (a • u') = a • signedChain (F := F) T' ε' u' := by
    ext q
    simp [signedChain, smul_comm a]
  have hc'' : ℒ.simplexBdry T' 1 (signedChain (F := F) T' ε' (a • u')) = 0 := by
    rw [hscale, map_smul, hc', smul_zero]
  obtain ⟨s, hs⟩ := exists_units_comparison h' hA hA' e hε hε' h0 h0'
    (hcycle T ε u hε hu hc) (hcycle T' ε' (a • u') hε' hu' hc'')
  refine ⟨s, Finsupp.ext fun q => ?_⟩
  have hrel := H.comparison_mem hA' h h' (signedChain_mem_related (F := F) hε u hu) q
  rw [hs] at hrel
  rw [← hscale]
  by_cases hq : T'.carrier q.1 ⊆ A
  · obtain ⟨n, hn⟩ := hrel.1
    simp only [Prod.smul_mk, Prod.mk.injEq, smul_eq_mul, mul_one, Finsupp.smul_apply,
      Finsupp.equivFunOnFinite_symm_apply_apply] at hn
    rw [← hn.1, hn.2, toSingular_vertices_zero,
      hu' _ (toSingular_vertices_zero T' q ▸ hq (toSingular_mem_carrier T' q _))]
    simp [signedChain, smul_smul, ← Int.cast_smul_eq_zsmul F, Int.cast_mul, mul_assoc]
  · rw [(hrel.2 hq).1]
    simp [signedChain, (hε' q).2 hq]

/-- **Degree one.**  The chain of an edge loop with parallel vectors is carried to `a` times that
of a freely homotopic one up to a boundary, when the vectors are `a` times the others. -/
theorem exists_comparison_edgeLoop {r : ℕ} (ℒ : LocalSystem F (Fin r → F) X)
    {T T' : TriangulationB X} {N : ℕ} (h : ℒ.IsFineFor T T' N) {P : X → Fin r → F}
    (hP : ∀ σ : C(Splx 1, X), Set.range σ ⊆ A →
      ℒ.val σ (P (σ (vertices 1 0))) = P (σ (vertices 1 1)))
    {u : Fin T.numVertices → Fin r → F} (hu : ∀ i, T.vertex i ∈ A → P (T.vertex i) = u i)
    (hu₀ : ∀ i j, ∀ h : {i, j} ∈ T.faces, T.carrier {i, j} ⊆ A →
      ℒ.cornerTransport T ⟨_, h⟩ i j (u i) = u j)
    {a : F} {u' : Fin T'.numVertices → Fin r → F}
    (hu' : ∀ i, T'.vertex i ∈ A → P (T'.vertex i) = a • u' i)
    (hu₀' : ∀ i j, ∀ h : {i, j} ∈ T'.faces, T'.carrier {i, j} ⊆ A →
      ℒ.cornerTransport T' ⟨_, h⟩ i j (u' i) = u' j)
    {m m' : ℕ} {v : Fin (m + 1) → Fin T.numVertices} {v' : Fin (m' + 1) → Fin T'.numVertices}
    {c c' : C(Circle, X)} (hv : T.IsEdgeLoop A v c) (hv' : T'.IsEdgeLoop A v' c')
    (hcc : c.HomotopicWith c' fun l => ∀ θ, l θ ∈ A) :
    ∃ d : T'.Simplex 2 →₀ (Fin r → F),
      ℒ.comparison T T' N 1 (∑ k, edgeTerm T u (v k) (v (k + 1))) =
        a • ∑ k, edgeTerm T' u' (v' k) (v' (k + 1)) + ℒ.simplexBdry T' 1 d := by
  obtain ⟨H⟩ := hcc
  let K : C(unitInterval × unitInterval, X) :=
    ⟨fun p => H (p.1, Circle.exp (2 * Real.pi * p.2)), H.continuous.comp (by fun_prop)⟩
  let δ : Path (c 1) (c' 1) :=
    { toFun := fun t => H (t, 1)
      continuous_toFun := H.continuous.comp (by fun_prop)
      source' := H.apply_zero _
      target' := H.apply_one _ }
  have hδA : ∀ t, δ t ∈ A := fun t => H.prop t 1
  have hk : Path.Homotopic.Quotient.mk (circlePath c') =
      ((Path.Homotopic.Quotient.mk δ).symm.trans (.mk (circlePath c))).trans (.mk δ) := by
    refine (congrArg FundamentalGroup.toPath (FundamentalGroup.transport_of_freeHomotopy K
      (fun t => by simp [K]) (circlePath c) (circlePath c') δ (fun s => (H.apply_zero _).symm)
      (fun s => (H.apply_one _).symm) fun t => by simp [K, δ])).symm.trans ?_
    show (Path.Homotopic.Quotient.mk δ).symm.trans
      ((Path.Homotopic.Quotient.mk (circlePath c)).trans (Path.Homotopic.Quotient.mk δ)) = _
    rw [Path.Homotopic.Quotient.trans_assoc]
  have hstart : ∀ {U : TriangulationB X} {l : ℕ} {w : Fin (l + 1) → Fin U.numVertices}
      {b : C(Circle, X)}, U.IsEdgeLoop A w b → b 1 = U.vertex (w 0) ∧ U.vertex (w 0) ∈ A := by
    intro U l w b hb
    obtain ⟨-, hsub, hat, hin⟩ := hb 0
    have h1 : b 1 = U.vertex (w 0) := by simpa using hat
    refine ⟨h1, hsub ?_⟩
    have := hin 0
    simp only [Fin.val_zero, Nat.cast_zero, Set.Icc.coe_zero, add_zero, zero_div, mul_zero,
      Circle.exp_zero, h1] at this
    exact this
  obtain ⟨hc1, hcA⟩ := hstart hv
  obtain ⟨hc1', hcA'⟩ := hstart hv'
  have hpar : ∀ {U : TriangulationB X} {l : ℕ} {w : Fin (l + 1) → Fin U.numVertices}
      {b : C(Circle, X)}, U.IsEdgeLoop A w b → ∀ z : Fin U.numVertices → Fin r → F,
      (∀ i j, ∀ h : {i, j} ∈ U.faces, U.carrier {i, j} ⊆ A →
        ℒ.cornerTransport U ⟨_, h⟩ i j (z i) = z j) →
      ∀ k, ∀ h : {w k, w (k + 1)} ∈ U.faces,
        ℒ.cornerTransport U ⟨_, h⟩ (w k) (w (k + 1)) (z (w k)) = z (w (k + 1)) :=
    fun hb z hz k h => hz _ _ h (hb k).2.1
  have e1 := ℒ.edgeLoop_homologous hv u (hpar hv u hu₀)
  have e2 := ℒ.edgeLoop_homologous hv' u' (hpar hv' u' hu₀')
  have hfix := ℒ.val_circlePath hv u (hpar hv u hu₀)
  have e3 := ℒ.conj_homologous (circlePath c) (circlePath c') (.mk δ) hk hfix
  have hmove : ℒ.val (pathEdge δ) (u (v 0)) = a • u' (v' 0) := by
    have hδ := hP (pathEdge δ) (by rintro _ ⟨t, rfl⟩; exact hδA _)
    rw [show pathEdge δ (vertices 1 0) = c 1 by simp [pathEdge_apply, vertices],
      show pathEdge δ (vertices 1 1) = c' 1 by simp [pathEdge_apply, vertices]] at hδ
    rwa [show P (c 1) = u (v 0) from (congrArg P hc1).trans (hu _ hcA),
      show P (c' 1) = a • u' (v' 0) from (congrArg P hc1').trans (hu' _ hcA')] at hδ
  rw [LocalSystem.pathVal_mk, hmove] at e3
  -- the singular chain of the loop is a cycle
  have hloop : ℒ.bdry 0 (single (pathEdge (circlePath c)) (u (v 0))) = 0 := by
    rw [bdry_single_edge, hfix, sub_eq_zero]
    congr 1
    refine ContinuousMap.ext fun p => ?_
    simp [pathEdge_apply, face, Subsingleton.elim p (vertices 0 0), vertices]
  obtain ⟨y, hy⟩ := e1
  have hcyc : (∑ k, edgeTerm T u (v k) (v (k + 1))) ∈ ℒ.simplexCycles T 1 := by
    refine LinearMap.mem_ker.2 (ofSimplices_injective T F ?_)
    rw [← bdry_ofSimplices, map_zero, eq_add_of_sub_eq hy.symm, map_add, bdry_bdry, hloop,
      add_zero]
  obtain ⟨-, y₂, -, hy₂⟩ := ℒ.comparison_homologous h (exists_carrier_subset_univ T') hcyc
    (mem_simplicesIn_univ T _)
  obtain ⟨y₃, hy₃⟩ : ofSimplices T' F (Fin r → F) 1
      (ℒ.comparison T T' N 1 (∑ k, edgeTerm T u (v k) (v (k + 1))) -
        a • ∑ k, edgeTerm T' u' (v' k) (v' (k + 1))) ∈ LinearMap.range (ℒ.bdry 1) := by
    rw [map_sub, map_smul, hy₂]
    have e2' := Submodule.smul_mem _ a e2
    rw [smul_sub, Finsupp.smul_single] at e2'
    convert add_mem
      (add_mem (LinearMap.mem_range.2 ⟨y, hy⟩) (LinearMap.mem_range_self (ℒ.bdry 1) y₂))
      (neg_mem (add_mem e3 e2')) using 1
    abel
  obtain ⟨d, -, hd⟩ := ℒ.exists_simplexBdry_eq T' (exists_carrier_subset_univ T') (y := y₃)
    (fun σ _ => ⟨_, Set.mem_singleton _, Set.subset_univ _⟩) hy₃.symm
  exact ⟨d, by rw [hd]; abel⟩

end LocalSystem

end SpineCalculus.Singular

end
