/-
The adjoint torsion of a truncated triangulation.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Double
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Ratio
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Truncated.Cone
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Truncated.LoopCycles
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Truncated.TopCycles
import Canon.Lemmas.SpineCalculus.Torsion.ConeBasis
import Canon.Lemmas.SpineCalculus.Torsion.Homology
import Canon.Torsion.Adjoint

/-!
# The one-loop invariant is an adjoint torsion

The triangulation of `M` from the truncated tetrahedra has the cusp tori as subcomplexes, the null
vectors as parallel sections, the loops as edge loops and signed triangles on the tori.  The
inclusion of the spine carries the loop chains and the discs at the cusps to these cycles up to
boundaries, and its cone has torsion a sign, so the torsion of the spine is an adjoint torsion.

## Main results

* `SpineCalculus.OneLoop.Truncated.exists_isAdjointTorsion`: the torsion at given curves.
-/

noncomputable section

open Matrix TuraevViro TuraevViro.GluedTetrahedra CategoryTheory

namespace SpineCalculus.OneLoop.Truncated

variable {M : Type} [TopologicalSpace M] {T : GluedTetrahedra M}

open Classical in
/-- **The torsion of a truncated triangulation** at the curves is the one-loop invariant up to
sign. -/
theorem exists_isAdjointTorsion {x₀ : M} {n : ℕ}
    {ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    {γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)} {V : VertexLift T}
    (hρ : ∀ f, (V.mat f : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = ρ (T.crossingLoop γ f))
    (hT : T.IsTorusCusped) {z : T.Tet → ℂ} (hV : V.HasShape z) (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1)
    (c : Fin n ≃ T.Cusp) (L : Fin n → T.CuspLoop) (μ : Fin n → C(Circle, M))
    (hμ : ∀ i θ, μ i θ ∈ T.cuspTorus (c i)) (hL : ∀ i, (L i).Represents (μ i))
    (hτ : ∀ i, V.translation (L i) ≠ 0) (e : T.Tet ≃ T.Edge) (r : Fin n ↪ T.Tet)
    (hδ : (Matrix.of fun i j => (T.cuspIncidence (c j) (e (r i)) : ℤ)).det = 2 ∨
      (Matrix.of fun i j => (T.cuspIncidence (c j) (e (r i)) : ℤ)).det = -2)
    {f : T.Tet → Fin 3 → ℤ} (hf : ∀ t, ∑ j, f t j = 1)
    (hfe : ∀ d, ∑ t, ∑ j, (T.edgeCount d t j : ℤ) * f t j = 2)
    (hJ : (gluingJacobian T e r L z).det ≠ 0) :
    ∃ τ, TriangulationB.IsAdjointTorsion ρ (fun i => T.cuspTorus (c i)) μ τ ∧
      (τ = T.oneLoopInvariant e r L z f ∨ τ = -T.oneLoopInvariant e r L z f) := by
  set hI := hT.1.1
  have hLc : ∀ i, T.cuspAt ((L i).step 0).1 (((L i).step 0).2 0) = c i := fun i =>
    cuspAt_step_of_represents (L i) hI (hL i) (hμ i) 0
  set C := triangulation hI
  set D := C.twistedBoundary (Hyperbolic.adjointPSL.comp ρ) (lifts γ) with hD
  have hDD : ∀ k, D k * D (k + 1) = 0 :=
    C.twistedBoundary_mul_twistedBoundary (Hyperbolic.adjointPSL.comp ρ) (lifts γ)
  have hchain := twistedBoundary_mul_inclMatrix hI γ ρ hρ hT.1
  let E : ∀ k, SpineIndex T k ≃ Fin (Fintype.card (SpineIndex T k)) :=
    fun k => Fintype.equivFin _
  let E' : ∀ k, C.Simplex k × Fin 3 ≃ Fin (Fintype.card (C.Simplex k × Fin 3)) :=
    fun k => Fintype.equivFin _
  obtain ⟨h, y₁, y₂, hy, htor⟩ :=
    VertexLift.exists_spine_torsion hT hV hz hLc hτ hδ hf hfe hJ E
  have hbig : ∀ k, C.numVertices + 2 < k → IsEmpty (SpineIndex T k) := fun k hk => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ k by omega)
    rw [add_comm]
    exact inferInstanceAs (IsEmpty Empty)
  have hbig' : ∀ k, C.numVertices + 2 < k → IsEmpty (C.Simplex k × Fin 3) := fun k hk => by
    have := TriangulationB.isEmpty_simplex_of_numVertices_le C (show C.numVertices ≤ k by omega)
    infer_instance
  obtain ⟨s, hs⟩ := exists_sign_matTorsion_coneMat_inclMatrix hI hT.1 hρ
  have hne : SpineCalculus.Torsion.matTorsion (SpineCalculus.Torsion.coneMat D V.spineMatrix
      (inclMatrix hI γ ρ V)) ≠ 0 := by
    rw [hs]
    exact SpineCalculus.Torsion.intUnit_cast_ne_zero s
  obtain ⟨h', hh'⟩ := SpineCalculus.Torsion.exists_homology_basis_of_matTorsion_coneMat_ne_zero
    (hM := V.spineMatrix_mul hT.1) (hM' := hDD) hchain hne hbig hbig' h
  let K := _root_.Torsion.matrixComplex D hDD
  -- a chain that differs from the image of a spine cycle by a boundary is a cycle in its class
  have hcyc : ∀ (i : ℕ) (j : _) (y : (V.spineComplex hT.1).cycles (i + 1))
      (x : C.Simplex (i + 1) × Fin 3 → ℂ) (w : C.Simplex (i + 1 + 1) × Fin 3 → ℂ),
      inclMatrix hI γ ρ V (i + 1) *ᵥ
          (((V.spineComplex hT.1).iCycles (i + 1)).hom y : SpineIndex T (i + 1) → ℂ) - x =
        D (i + 1) *ᵥ w →
      ((V.spineComplex hT.1).homologyπ (i + 1)).hom y = h (i + 1) j →
      ∃ (y' x' : K.cycles (i + 1)), (K.iCycles (i + 1)).hom x' = x ∧
        (K.iCycles (i + 1)).hom y' = inclMatrix hI γ ρ V (i + 1) *ᵥ
          (((V.spineComplex hT.1).iCycles (i + 1)).hom y : SpineIndex T (i + 1) → ℂ) ∧
        (K.homologyπ (i + 1)).hom x' = h' (i + 1) j ∧
        (K.homologyπ (i + 1)).hom y' = h' (i + 1) j := by
    intro i j y x w hw hj
    set v : SpineIndex T (i + 1) → ℂ := ((V.spineComplex hT.1).iCycles (i + 1)).hom y with hvdef
    have hv : V.spineMatrix i *ᵥ v = 0 :=
      (_root_.Torsion.matrixComplex_d_apply V.spineMatrix (V.spineMatrix_mul hT.1) i v).symm.trans
        (_root_.Torsion.d_iCycles_apply _ (i + 1) i y)
    have hu : D i *ᵥ (inclMatrix hI γ ρ V (i + 1) *ᵥ v) = 0 := by
      rw [mulVec_mulVec, hchain, ← mulVec_mulVec, hv, mulVec_zero]
    have hx : D i *ᵥ x = 0 := by
      rw [← sub_sub_cancel (inclMatrix hI γ ρ V (i + 1) *ᵥ v) x, mulVec_sub, hw, mulVec_mulVec w,
        hDD, zero_mulVec, hu, sub_zero]
    obtain ⟨y', hy'⟩ := _root_.Torsion.exists_cycle_of_d_eq_zero
        (_root_.Torsion.matrixComplex D hDD)
      i _ ((_root_.Torsion.matrixComplex_d_apply D hDD i _).trans hu)
    obtain ⟨x', hx'⟩ := _root_.Torsion.exists_cycle_of_d_eq_zero
        (_root_.Torsion.matrixComplex D hDD)
      i x ((_root_.Torsion.matrixComplex_d_apply D hDD i _).trans hx)
    have hy'' := hh' (i + 1) j y y' hy' hj
    refine ⟨y', x', hx', hy', ?_, hy''⟩
    refine Eq.trans (Eq.symm (sub_eq_zero.1 ?_)) hy''
    rw [← map_sub]
    refine (_root_.Torsion.homologyπ_eq_zero_iff (_root_.Torsion.matrixComplex D hDD) (i + 1) _).2
      ⟨w, ?_⟩
    rw [map_sub]
    exact (_root_.Torsion.matrixComplex_d_apply D hDD (i + 1) w).trans
      (hw.symm.trans (by rw [hy', hx']; rfl))
  choose w₂ hw₂ using fun i => exists_boundary_topCycles hI γ ρ hρ hT.1 c i
  choose w₁ hw₁ using fun i => exists_boundary_loopCrossings hI γ ρ (L i) hρ
  have h₁ := fun i => hcyc 0 (Fin.cast (by simp) i) (y₁ i) _ (w₁ i)
    (by rw [(hy i).1]; exact hw₁ i) (hy i).2.1
  have h₂ := fun i => hcyc 1 (Fin.cast (by simp) i) (y₂ i) _ (w₂ i)
    (by rw [(hy i).2.2.1]; exact hw₂ i) (hy i).2.2.2
  choose u₁ z₁ hz₁ hu₁ hzh₁ huh₁ using h₁
  choose u₂ z₂ hz₂ hu₂ hzh₂ huh₂ using h₂
  choose a ha hah using fun i => exists_edgeLoop_homotopic (L i) hI (hL i) (hμ i)
  refine ⟨_, ⟨C, lifts γ, _, E', h', fun _ => cuspSection hI γ ρ V, fun i => 4 * (L i).n + 3,
    fun i => loopVertex (L i), a, fun i => cuspSigning hI (c i), z₁, z₂,
    fun i x hx => exists_carrier_subset_cuspTorus hI hx,
    fun i x hx => cuspSection_ne_zero hI γ ρ hρ hx,
    fun i x y hxy hA => edgeLoop_mulVec_cuspSection hI γ ρ hρ hxy
      (hA ((vertex_mem_carrier_iff C).2 (Finset.mem_insert_self _ _)))
      (hA ((vertex_mem_carrier_iff C).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))),
    fun i => ⟨ha i, hah i, isTriangleSigning_cuspSigning hI (c i)⟩,
    fun i => ⟨hz₁ i, hzh₁ i, hz₂ i, hzh₂ i⟩, rfl⟩, ?_⟩
  -- the torsion in these bases
  obtain ⟨-, σ, hσ⟩ := SpineCalculus.Torsion.exists_torsion_eq_matTorsion_coneMat_mul
    (hM := V.spineMatrix_mul hT.1) (hM' := hDD) E E' h h' (inclMatrix hI γ ρ V) hchain
    (fun k j => by
      by_cases hk : k = 1 ∨ k = 2
      · rcases hk with rfl | rfl
        · obtain ⟨i, rfl⟩ := (finCongr (show n = _ from (if_pos (by simp)).symm)).surjective j
          exact ⟨y₁ i, u₁ i, 1, hu₁ i, (hy i).2.1, by
            rw [Units.val_one, Int.cast_one, one_smul]; exact huh₁ i⟩
        · obtain ⟨i, rfl⟩ := (finCongr (show n = _ from (if_pos (by simp)).symm)).surjective j
          exact ⟨y₂ i, u₂ i, 1, hu₂ i, (hy i).2.2.2, by
            rw [Units.val_one, Int.cast_one, one_smul]; exact huh₂ i⟩
      · exact (Fin.cast (if_neg hk) j).elim0)
    hbig hbig'
  refine (show _ = _ ∨ _ = _ from ?_)
  erw [hσ, hs]
  rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or s with rfl | rfl <;>
    rcases htor with ht | ht <;> simp [VertexLift.spineComplex] at ht ⊢ <;> simp [ht]

end SpineCalculus.OneLoop.Truncated

end
