/-
Edge loops that span the first twisted homology of a triangulation.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.EdgeLoops
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Matrices
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.TraceForm

/-!
# Edge loops span when rigidity holds

If a crossed homomorphism into `sl(2, ℂ)` that is orthogonal to the parallel vectors of some edge
loops at their classes is principal, then the chains of these loops span the cycles of the twisted
chain complex of the triangulation in degree one modulo boundaries.

## Main results

* `SpineCalculus.Singular.LocalSystem.pathVal_ofRepresentation`: the transport along a class.
* `SpineCalculus.Singular.edgeLoopChain_eq`: the chain of an edge loop in coordinates.
* `SpineCalculus.Singular.exists_edgeLoopChain_span`: the spanning.
-/

noncomputable section

open Matrix

namespace SpineCalculus.Singular

open Finsupp SingularSubdivision

variable {X : Type*} [TopologicalSpace X] {x₀ : X} (γ : ∀ x, Path.Homotopic.Quotient x₀ x)

/-- The transport of a representation along a class of paths. -/
theorem LocalSystem.pathVal_ofRepresentation {R : Type*} [CommRing R] {r : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) R) {a b : X}
    (q : Path.Homotopic.Quotient a b) (u : Fin r → R) :
    (LocalSystem.ofRepresentation γ ρ).pathVal q u =
      (ρ (FundamentalGroup.fromPath (((γ a).trans q).trans (γ b).symm)) :
        Matrix (Fin r) (Fin r) R) *ᵥ u := by
  induction q using Path.Homotopic.Quotient.ind with | mk p =>
  rw [LocalSystem.pathVal_mk, ← loopOf_eq γ ((pathEdge p).comp edgePoint) p fun t => by
    simp [pathEdge, edgePoint]]
  rfl

/-- The transport of a representation along the straight edge of a face. -/
theorem LocalSystem.cornerTransport_ofRepresentation {R : Type*} [CommRing R] {r : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) R) (T : TriangulationB X)
    {a b : Fin T.numVertices} (h : {a, b} ∈ T.faces) (u : Fin r → R) :
    (LocalSystem.ofRepresentation γ ρ).cornerTransport T ⟨_, h⟩ a b u =
      (ρ (T.edgeLoop γ a b) : Matrix (Fin r) (Fin r) R) *ᵥ u := by
  rw [T.edgeLoop_of_mem γ h, ← loopOf_eq γ
    ((cornerSimplex T ⟨_, h⟩ ![a, b]).comp edgePoint) (T.edgePath h) fun t => coords_injective T ?_]
  · rw [cornerSimplex, show corner T ⟨_, h⟩ ∘ ![a, b] =
      ![corner T ⟨_, h⟩ a, corner T ⟨_, h⟩ b] by funext i; fin_cases i <;> rfl]
    rfl
  · refine (coords_toHomeomorph T _).trans ?_
    rw [ContinuousMap.comp_apply, coords_cornerSimplex T (fun i => by fin_cases i <;> simp)]
    rw [AbstractSimplicialComplex.linePath_apply, AbstractSimplicialComplex.coe_vertex,
      AbstractSimplicialComplex.coe_vertex]
    simp [Fin.sum_univ_two, (edgePoint_apply t).1, (edgePoint_apply t).2]

/-- The chain of an edge loop is the sum of its edges. -/
theorem edgeLoopChain_eq (T : TriangulationB X) {m : ℕ} {v : Fin (m + 1) → Fin T.numVertices}
    (hv : ∀ k, {v k, v (k + 1)} ∈ T.faces) (u : Fin T.numVertices → Fin 3 → ℂ) :
    coordEquiv ℂ 3 _ (∑ k, edgeTerm T u (v k) (v (k + 1))) = T.edgeLoopChain v u := by
  classical
  funext ⟨q, j⟩
  rw [coordEquiv_apply, Finsupp.finsetSum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hne : v k = v (k + 1)
  · have hq : q.1 ≠ {v k, v (k + 1)} := fun e => by
      have := congrArg Finset.card e
      simp [q.2.2, hne] at this
    rw [edgeTerm, dif_neg fun e => e.2 hne, if_neg hq]
    rfl
  · rw [edgeTerm, dif_pos ⟨hv k, hne⟩]
    by_cases hq : q.1 = {v k, v (k + 1)}
    · obtain rfl : q = ⟨{v k, v (k + 1)}, hv k, Finset.card_pair hne⟩ := Subtype.ext hq
      rw [Finsupp.single_eq_same, if_pos rfl]
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · rw [if_pos hlt, if_pos hlt, edge_vertex T hlt (hv k), one_mul]
        rfl
      · have hba : {v (k + 1), v k} ∈ T.faces := Finset.pair_comm (v k) (v (k + 1)) ▸ hv k
        have e : (⟨{v k, v (k + 1)}, hv k, Finset.card_pair hlt.ne'⟩ : T.Simplex 1) =
            ⟨{v (k + 1), v k}, hba, Finset.card_pair hlt.ne⟩ := Subtype.ext (Finset.pair_comm _ _)
        rw [if_neg hlt.not_gt, if_neg hlt.not_gt, e, edge_vertex T hlt hba, neg_one_mul]
        rfl
    · rw [Finsupp.single_eq_of_ne fun e => hq (congrArg Subtype.val e), if_neg hq]
      rfl

/-- **Rigidity makes edge loops span**: if crossed homomorphisms into `sl(2, ℂ)` orthogonal to the
vectors of the loops at their classes are principal, every cycle of degree one of the twisted
complex is a combination of the loop chains up to a boundary. -/
theorem exists_edgeLoopChain_span (T : TriangulationB X)
    (ρ : FundamentalGroup X x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) {n : ℕ}
    (A : Fin n → Set X) {m : Fin n → ℕ} (v : ∀ i, Fin (m i + 1) → Fin T.numVertices)
    (c : Fin n → C(Circle, X)) (hv : ∀ i, T.IsEdgeLoop (A i) (v i) (c i))
    (u : Fin n → Fin T.numVertices → Fin 3 → ℂ)
    (hu : ∀ i k, (Hyperbolic.adjointPSL (ρ (T.edgeLoop γ (v i k) (v i (k + 1)))) :
      Matrix (Fin 3) (Fin 3) ℂ) *ᵥ u i (v i k) = u i (v i (k + 1)))
    (hR : ∀ C : FundamentalGroup X x₀ → Fin 3 → ℂ,
      (∀ g h, C (g * h) =
        C g + (Hyperbolic.adjointPSL (ρ g) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ C h) →
      (∀ i, traceForm (C (FundamentalGroup.fromPath (((γ (c i 1)).trans
        (Path.Homotopic.Quotient.mk (circlePath (c i)))).trans (γ (c i 1)).symm)))
          (u i (v i 0)) = 0) →
      ∃ w, ∀ g, C g = (Hyperbolic.adjointPSL (ρ g) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ w - w)
    (x : T.Simplex 1 × Fin 3 → ℂ)
    (hx : T.twistedBoundary (Hyperbolic.adjointPSL.comp ρ) γ 0 *ᵥ x = 0) :
    ∃ (g : Fin n → ℂ) (w : T.Simplex 2 × Fin 3 → ℂ),
      x = ∑ i, g i • T.edgeLoopChain (v i) (u i) +
        T.twistedBoundary (Hyperbolic.adjointPSL.comp ρ) γ 1 *ᵥ w := by
  classical
  have : PathConnectedSpace X :=
    { nonempty := ⟨x₀⟩
      joined := fun a b =>
        ⟨(Quotient.out (γ a)).symm.trans (Quotient.out (γ b))⟩ }
  set ℒ := LocalSystem.ofRepresentation γ (Hyperbolic.adjointPSL.comp ρ)
  have hM : ∀ k, ℒ.boundaryMatrix T k = T.twistedBoundary (Hyperbolic.adjointPSL.comp ρ) γ k :=
    fun k => LocalSystem.boundaryMatrix_ofRepresentation T γ _ k
  obtain ⟨z, rfl⟩ := (coordEquiv ℂ 3 (T.Simplex 1)).surjective x
  rw [← hM, LocalSystem.boundaryMatrix_mulVec, LinearEquiv.map_eq_zero_iff] at hx
  -- the loops, based at the base point
  let e : FundamentalGroup X x₀ := FundamentalGroup.fromPath (γ x₀)
  let q (i : Fin n) : Path (c i 1) (c i 1) := circlePath (c i)
  let d (i : Fin n) : Path.Homotopic.Quotient x₀ (c i 1) := (γ x₀).symm.trans (γ (c i 1))
  let a (i : Fin n) : FundamentalGroup X x₀ := FundamentalGroup.fromPath
    (((γ (c i 1)).trans (.mk (q i))).trans (γ (c i 1)).symm)
  let P (i : Fin n) : Fin 3 → ℂ := u i (v i 0)
  -- the parallel vector is fixed
  have hval : ∀ i, ℒ.val (pathEdge (q i)) (P i) = P i ∧
      ofSimplices T ℂ (Fin 3 → ℂ) 1 (∑ k, edgeTerm T (u i) (v i k) (v i (k + 1))) -
        single (pathEdge (q i)) (P i) ∈ LinearMap.range (ℒ.bdry 1) := fun i => by
    have hu' : ∀ k, ∀ h : {v i k, v i (k + 1)} ∈ T.faces,
        ℒ.cornerTransport T ⟨_, h⟩ (v i k) (v i (k + 1)) (u i (v i k)) = u i (v i (k + 1)) :=
      fun k h => (LocalSystem.cornerTransport_ofRepresentation γ _ T h _).trans (hu i k)
    exact ⟨LocalSystem.val_circlePath (hv i) (u i) hu',
      LocalSystem.edgeLoop_homologous (hv i) (u i) hu'⟩
  have hmon : ∀ g w, ℒ.monodromy g w =
      (Hyperbolic.adjointPSL (ρ (e⁻¹ * g * e)) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ w := fun g w => by
    refine (LocalSystem.pathVal_ofRepresentation γ _ _ w).trans ?_
    rw [Path.Homotopic.Quotient.trans_assoc]
    rfl
  have hdq : ∀ i, FundamentalGroup.fromPath
      (((d i).trans (.mk (q i))).trans (d i).symm) = e * a i * e⁻¹ := fun i => by
    show _ = (γ x₀).symm.trans
      ((((γ (c i 1)).trans (.mk (q i))).trans (γ (c i 1)).symm).trans (γ x₀))
    have hd : (d i).symm = (γ (c i 1)).symm.trans (γ x₀) := by
      simp only [d]
      induction γ x₀ using Path.Homotopic.Quotient.ind with | mk g =>
      induction γ (c i 1) using Path.Homotopic.Quotient.ind with | mk g' =>
      simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
        Path.trans_symm, Path.symm_symm]
    rw [hd]
    simp only [d, Path.Homotopic.Quotient.trans_assoc]
  have hdP : ∀ i, (ℒ.pathVal (d i)).symm (P i) = P i := fun i => by
    rw [LinearEquiv.symm_apply_eq, LocalSystem.pathVal_ofRepresentation]
    have : FundamentalGroup.fromPath (((γ x₀).trans (d i)).trans (γ (c i 1)).symm) =
        (1 : FundamentalGroup X x₀) := by
      simp only [d]
      rw [← Path.Homotopic.Quotient.trans_assoc (γ x₀), Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_symm]
      rfl
    rw [this, map_one, Units.val_one, Matrix.one_mulVec]
  have hspan := LocalSystem.ker_bdry_le (ℒ := ℒ) (fun i => c i 1) d q P (fun i => (hval i).1)
    fun C hC hCa => by
      obtain ⟨w, hw⟩ := exists_dual_principal ρ a P (fun i => by
          exact (LocalSystem.pathVal_ofRepresentation γ (Hyperbolic.adjointPSL.comp ρ)
            (.mk (q i)) _).symm.trans (hval i).1) hR (fun g => C (e * g * e⁻¹))
        (fun g h w => by
          rw [show e * (h * g) * e⁻¹ = (e * h * e⁻¹) * (e * g * e⁻¹) by group, hC, hmon,
            show e⁻¹ * (e * g * e⁻¹) * e = g by group])
        fun i => by
          have := hCa i
          rwa [hdq, hdP] at this
      refine ⟨w, fun g w' => ?_⟩
      rw [hmon, ← hw, show e * (e⁻¹ * g * e) * e⁻¹ = g by group]
  have hz : ofSimplices T ℂ (Fin 3 → ℂ) 1 z ∈ LinearMap.ker (ℒ.bdry 0) := by
    rw [LinearMap.mem_ker, LocalSystem.bdry_ofSimplices, hx, map_zero]
  obtain ⟨r, hr, s, hs, hrs⟩ := Submodule.mem_sup.1 (hspan hz)
  obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hs
  set z' := z - ∑ i, g i • ∑ k, edgeTerm T (u i) (v i k) (v i (k + 1))
  have hz' : ofSimplices T ℂ (Fin 3 → ℂ) 1 z' ∈ LinearMap.range (ℒ.bdry 1) := by
    rw [map_sub, map_sum, ← hrs, add_sub_assoc, ← Finset.sum_sub_distrib]
    refine add_mem hr (sum_mem fun i _ => ?_)
    rw [map_smul, ← smul_sub]
    exact Submodule.smul_mem _ _ (neg_sub (ofSimplices T ℂ (Fin 3 → ℂ) 1 _) _ ▸
      neg_mem (hval i).2)
  obtain ⟨y, hy⟩ := hz'
  obtain ⟨w, -, hw⟩ := ℒ.exists_simplexBdry_eq T (exists_carrier_subset_univ T) (y := y)
    (fun σ _ => ⟨_, Set.mem_singleton _, Set.subset_univ _⟩) hy.symm
  refine ⟨g, coordEquiv ℂ 3 _ w, ?_⟩
  rw [← hM, LocalSystem.boundaryMatrix_mulVec, hw, map_sub, map_sum]
  simp only [map_smul, edgeLoopChain_eq T fun k => (hv _ k).1, add_sub_cancel]

end SpineCalculus.Singular

end
