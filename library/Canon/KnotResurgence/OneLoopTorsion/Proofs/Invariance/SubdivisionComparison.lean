/-
The comparison of a triangulation with a linear subdivision.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Restrict
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Subdivision

/-!
# The comparison with a subdivision

The comparison matrices of a triangulation with a linear subdivision carry simplices into
themselves, fix the vertices and, being bijective on the homology of every subcomplex, have
acyclic restrictions.  So the torsion of their cone is that of the trivial coefficients.

## Main results

* `SpineCalculus.carrier_subset_iUnion_iff`
* `SpineCalculus.isSubdivisionMap_comparisonMatrix`, `hasAcyclicRestrictions_comparisonMatrix`
* `SpineCalculus.eventually_matTorsion_comparison_eq_trivial`
-/

noncomputable section

open Matrix Filter

namespace SpineCalculus

open SpineCalculus.Torsion Singular AbstractSimplicialComplex Singular.LocalSystem

variable {X : Type*} [TopologicalSpace X] {x₀ : X} {T A : TriangulationB X}

/-- A fine simplex lies in a union of coarse ones exactly when its carrier is one of them. -/
theorem carrier_subset_iUnion_iff (h : IsLinearSubdivision T A)
    {S : Finset (Finset (Fin T.numVertices))} (hS : ∀ t ∈ S, ∀ u ⊆ t, u ∈ S)
    {s : Finset (Fin A.numVertices)} (hs : s ∈ A.faces) :
    A.carrier s ⊆ ⋃ t ∈ S, T.carrier t ↔ carrierFace T A s ∈ S := by
  refine ⟨fun hsub => ?_, fun hmem => (h.carrier_subset_iff.2 subset_rfl).trans
    (Set.subset_biUnion_of_mem (u := T.carrier) hmem)⟩
  obtain ⟨y, hy, hys, hpos⟩ := IsLinearSubdivision.exists_pos_mem_carrier hs
  obtain ⟨t, htS, hyt⟩ := Set.mem_iUnion₂.1 (hsub hy)
  refine hS t htS _ (carrierFace_subset_iff.2 fun i hi =>
    ⟨coords_mem_stdSimplex T _, fun v hv => ?_⟩)
  have h0 := ((mem_carrier_iff T).1 hyt).2 v hv
  rw [h y, Finset.sum_apply] at h0
  simp only [Pi.smul_apply, smul_eq_mul] at h0
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    mul_nonneg (hys.1.1 j) ((coords_mem_stdSimplex T _).1 v)] at h0
  exact (mul_eq_zero.1 (h0 i (Finset.mem_univ i))).resolve_left (hpos i hi).ne'

/-- In a triangulation the carrier of a set of vertices is the set. -/
theorem carrierFace_self (T : TriangulationB X) (s : Finset (Fin T.numVertices)) :
    carrierFace T T s = s :=
  (carrierFace_self_subset T s).antisymm fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ v, v, hv,
    by rw [TriangulationB.vertex, coords_toHomeomorph, coe_vertex]; simp⟩

/-- A simplex of dimension zero is its vertex. -/
theorem toSingular_vertex (s : T.Simplex 0) (p) : s.toSingular p = T.vertex (s.vertex 0) :=
  coords_injective T <| by
    rw [coords_toSingular, TriangulationB.vertex, coords_toHomeomorph, coe_vertex,
      Fin.sum_univ_one, show p 0 = 1 from
        (Fin.sum_univ_one fun i => p i).symm.trans (stdSimplex.sum_eq_one p), one_smul]

variable {F : Type} [Field F] {r : ℕ} (γ : ∀ x, Path.Homotopic.Quotient x₀ x)
  (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) F) {N : ℕ}

/-- The comparison with a linear subdivision is a map of subdivision. -/
theorem isSubdivisionMap_comparisonMatrix (h : IsLinearSubdivision T A)
    (hTA : (ofRepresentation γ ρ).IsFineFor T A N) (hAA : (ofRepresentation γ ρ).IsFineFor A A N) :
    IsSubdivisionMap T A γ ρ fun k => (ofRepresentation γ ρ).comparisonMatrix T A N k where
  chain k := by
    rw [← boundaryMatrix_ofRepresentation, ← boundaryMatrix_ofRepresentation]
    exact boundaryMatrix_mul_comparisonMatrix _ hTA k
  carried k s t hn := by
    classical
    ext i j
    show (ofRepresentation γ ρ).comparisonMatrix T A N k (s, i) (t, j) = 0
    rw [comparisonMatrix, chainMatrix, LinearMap.toMatrix'_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, coordEquiv_symm_single, coordEquiv_apply]
    rw [Finsupp.notMem_support_iff.1 fun hs => hn (h.carrier_subset_iff.1
      (carrier_subset_of_comparison _ hTA (A := T.carrier t.1) (fun x hx => ?_) ?_ hs))]
    · rfl
    · obtain ⟨u, hu, hut, hxu⟩ := h.exists_mem_carrier hx
      exact ⟨u, hu, h.carrier_subset_iff.2 hut, hxu⟩
    · rintro _ ⟨p, rfl⟩
      exact toSingular_mem_carrier T t p
  vertex s v := by
    classical
    obtain ⟨a, ha⟩ := h.exists_vertex_eq (v.vertex 0)
    let s₀ : A.Simplex 0 := ⟨{a}, A.singleton_mem a, Finset.card_singleton a⟩
    have hs₀ : s₀.vertex 0 = a := Finset.mem_singleton.1 (s₀.vertex_mem 0)
    have hv : ∀ u, (ofRepresentation γ ρ).comparison T A N 0 (Finsupp.single v u) =
        Finsupp.single s₀ u := fun u =>
      comparison_single_of_eq _ hAA (ContinuousMap.ext fun p => by
        rw [toSingular_vertex, toSingular_vertex, hs₀, ha]) u
    have hiff : A.vertex (s.vertex 0) = T.vertex (v.vertex 0) ↔ s = s₀ := by
      refine ⟨fun e => ?_, fun e => by rw [e, hs₀, ha]⟩
      obtain ⟨b, hb⟩ := Finset.card_eq_one.1 s.2.2
      have h1 : s.vertex 0 = b := Finset.mem_singleton.1 (hb ▸ s.vertex_mem 0)
      exact Subtype.ext (by rw [hb, ← h1, A.vertex_injective (e.trans ha.symm)])
    ext i j
    show (ofRepresentation γ ρ).comparisonMatrix T A N 0 (s, i) (v, j) = _
    rw [comparisonMatrix, chainMatrix, LinearMap.toMatrix'_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, coordEquiv_symm_single, coordEquiv_apply,
      hv]
    by_cases e : s = s₀
    · subst e
      rw [Finsupp.single_eq_same, if_pos (hiff.2 rfl)]
      simp [Pi.single_apply, Matrix.one_apply]
    · rw [Finsupp.single_eq_of_ne e, if_neg (mt hiff.1 e)]
      rfl

/-- With trivial coefficients the comparison with a linear subdivision has acyclic restrictions. -/
theorem hasAcyclicRestrictions_comparisonMatrix (h : IsLinearSubdivision T A)
    (hTA : (ofRepresentation γ
      (1 : _ →* Matrix.GeneralLinearGroup (Fin r) F)).IsFineFor T A N) :
    HasAcyclicRestrictions T A γ fun k =>
      (ofRepresentation γ (1 : _ →* Matrix.GeneralLinearGroup (Fin r) F)).comparisonMatrix T A N
        k := by
  classical
  intro S hS
  have hBT : ∀ x ∈ ⋃ t ∈ S, T.carrier t,
      ∃ u ∈ T.faces, T.carrier u ⊆ ⋃ t ∈ S, T.carrier t ∧ x ∈ T.carrier u := by
    intro x hx
    obtain ⟨t, htS, hxt⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨u, hu, hut, hxu⟩ := (isLinearSubdivision_self T).exists_mem_carrier hxt
    rw [carrierFace_self] at hut
    exact ⟨u, hu, Set.subset_biUnion_of_mem (u := T.carrier) (hS t htS u hut), hxu⟩
  have hBA : ∀ x ∈ ⋃ t ∈ S, T.carrier t,
      ∃ u ∈ A.faces, A.carrier u ⊆ ⋃ t ∈ S, T.carrier t ∧ x ∈ A.carrier u := by
    intro x hx
    obtain ⟨t, htS, hxt⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨u, hu, hut, hxu⟩ := h.exists_mem_carrier hxt
    exact ⟨u, hu, (h.carrier_subset_iff.2 hut).trans
      (Set.subset_biUnion_of_mem (u := T.carrier) htS), hxu⟩
  have := matTorsion_restrict_comparison_ne_zero
    (ofRepresentation γ (1 : _ →* Matrix.GeneralLinearGroup (Fin r) F)) hTA hBT hBA
    (fun _ p => carrierFace T A p.1.1 ∈ S) (fun _ q => q.1.1 ∈ S)
    (fun _ p => (carrier_subset_iUnion_iff h hS p.1.2.1).symm)
    (fun _ q => (show q.1.1 ∈ S ↔ carrierFace T T q.1.1 ∈ S by rw [carrierFace_self]).trans
      (carrier_subset_iUnion_iff (isLinearSubdivision_self T) hS q.1.2.1).symm)
  rw [show (ofRepresentation γ (1 : _ →* Matrix.GeneralLinearGroup (Fin r) F)).boundaryMatrix A =
      A.twistedBoundary 1 γ from funext (boundaryMatrix_ofRepresentation A γ 1),
    show (ofRepresentation γ (1 : _ →* Matrix.GeneralLinearGroup (Fin r) F)).boundaryMatrix T =
      T.twistedBoundary 1 γ from funext (boundaryMatrix_ofRepresentation T γ 1)] at this
  exact this

/-- **The comparison with a linear subdivision has the torsion of the trivial coefficients.** -/
theorem eventually_matTorsion_comparison_eq_trivial (h : IsLinearSubdivision T A)
    (hdet : ∀ g, (ρ g : Matrix (Fin r) (Fin r) F).det = 1) :
    ∀ᶠ N in atTop,
      matTorsion (coneMat (A.twistedBoundary ρ γ) (T.twistedBoundary ρ γ)
          fun k => (ofRepresentation γ ρ).comparisonMatrix T A N k) =
        matTorsion (coneMat (A.twistedBoundary (1 : _ →* Matrix.GeneralLinearGroup (Fin r) F) γ)
          (T.twistedBoundary (1 : _ →* Matrix.GeneralLinearGroup (Fin r) F) γ)
          fun k => (ofRepresentation γ
            (1 : _ →* Matrix.GeneralLinearGroup (Fin r) F)).comparisonMatrix T A N k) := by
  filter_upwards [(ofRepresentation γ ρ).eventually_isFineFor T A,
    (ofRepresentation γ ρ).eventually_isFineFor A A,
    (ofRepresentation γ (1 : _ →* Matrix.GeneralLinearGroup (Fin r) F)).eventually_isFineFor T A,
    (ofRepresentation γ (1 : _ →* Matrix.GeneralLinearGroup (Fin r) F)).eventually_isFineFor A A]
    with N h1 h2 h3 h4
  exact matTorsion_coneMat_eq_trivial_of_subdivision γ ρ h hdet
    (hasAcyclicRestrictions_comparisonMatrix γ h h3)
    (isSubdivisionMap_comparisonMatrix γ 1 h h3 h4) (isSubdivisionMap_comparisonMatrix γ ρ h h1 h2)

end SpineCalculus

end
