/-
The Jacobian of the gluing equations at the shapes of a complete structure of finite volume.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Double
import Canon.KnotResurgence.OneLoopTorsion.Proofs.NonVanishing
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Rigidity.Triangulation
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Truncated.Cone
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Truncated.LoopCycles
import Canon.Lemmas.SpineCalculus.Torsion.ConeBasis

/-!
# Non-degeneracy for complete structures of finite volume

The cusp loops are edge loops of the truncated triangulation, with the null vectors as parallel
sections, and their holonomies are non-trivial parabolics when their translations are not zero.
Infinitesimal rigidity at these loops then makes the Jacobian of the gluing equations invertible.

## Main results

* `SpineCalculus.OneLoop.Truncated.det_gluingJacobian_ne_zero_of_completeStructure`
-/

noncomputable section

open Matrix TuraevViro TuraevViro.GluedTetrahedra Hyperbolic SpineCalculus.Peripheral

namespace SpineCalculus.OneLoop.Truncated

variable {M : Type} [TopologicalSpace M] {T : GluedTetrahedra M}

open Classical in
/-- **The Jacobian is invertible** at a complete structure of finite volume. -/
theorem det_gluingJacobian_ne_zero_of_completeStructure (hT : T.IsTorusCusped)
    (S : CompleteStructure (Interior T)) (hvol : S.volume < ⊤) {x₀ : Interior T}
    {ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hρS : S.IsHolonomy (ρ.comp (FundamentalGroup.map incl x₀)))
    {z : T.Tet → ℂ} (hz : T.IsCompleteShape z)
    {γ : ∀ t, Path.Homotopic.Quotient (x₀ : M) (T.centre t)} {V : VertexLift T} (hV : V.HasShape z)
    (hρ : ∀ f, (V.mat f : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = ρ (T.crossingLoop γ f))
    {n : ℕ} (k : Fin n ≃ T.Cusp) (L : Fin n → T.CuspLoop) (μ : Fin n → C(Circle, M))
    (hμ : ∀ i θ, μ i θ ∈ T.cuspTorus (k i)) (hL : ∀ i, (L i).Represents (μ i))
    (hτ : ∀ i, V.translation (L i) ≠ 0) (e : T.Tet ≃ T.Edge) (r : Fin n ↪ T.Tet)
    (hδ : (Matrix.of fun i j => (T.cuspIncidence (k j) (e (r i)) : ℤ)).det = 2 ∨
      (Matrix.of fun i j => (T.cuspIncidence (k j) (e (r i)) : ℤ)).det = -2) :
    (gluingJacobian T e r L z).det ≠ 0 := by
  set hI := hT.1.1
  set C := triangulation hI
  set D := C.twistedBoundary (Hyperbolic.adjointPSL.comp ρ) (lifts γ) with hD
  -- injectivity in degree one
  have hinj : ∀ x, V.faceBoundary *ᵥ x = 0 →
      (∃ w, inclMatrix hI γ ρ V 1 *ᵥ x = D 1 *ᵥ w) → ∃ w, x = V.edgeBoundary *ᵥ w := by
    rintro x hx ⟨w, hw⟩
    obtain ⟨s, hs⟩ := exists_sign_matTorsion_coneMat_inclMatrix hI hT.1 hρ
    have hbig : ∀ j, C.numVertices + 2 < j → IsEmpty (SpineIndex T j) := fun j hj => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ j by omega)
      rw [add_comm]
      exact inferInstanceAs (IsEmpty Empty)
    have hbig' : ∀ j, C.numVertices + 2 < j → IsEmpty (C.Simplex j × Fin 3) := fun j hj => by
      have := TriangulationB.isEmpty_simplex_of_numVertices_le C (show C.numVertices ≤ j by omega)
      infer_instance
    exact SpineCalculus.Torsion.exists_mulVec_eq_of_matTorsion_coneMat_ne_zero
      (twistedBoundary_mul_inclMatrix hI γ ρ hρ hT.1) (V.spineMatrix_mul hT.1)
      (C.twistedBoundary_mul_twistedBoundary (Hyperbolic.adjointPSL.comp ρ) (lifts γ))
      (by rw [hs]; exact SpineCalculus.Torsion.intUnit_cast_ne_zero s) hbig hbig' 0 x hx w hw
  -- the edge loops with their sections
  choose c hc hcμ using fun i => exists_edgeLoop_homotopic (L i) hI (hL i) (hμ i)
  have hvert : ∀ i j, C.vertex (loopVertex (L i) j) ∈ T.cuspTorus (k i) := fun i j =>
    (hc i j).2.1 ((SpineCalculus.vertex_mem_carrier_iff C).2 (Finset.mem_insert_self _ _))
  have hcmem : ∀ i θ, c i θ ∈ T.cuspTorus (k i) := fun i θ => by
    obtain ⟨F⟩ := hcμ i
    exact F.apply_zero θ ▸ F.prop' 0 θ
  have hu : ∀ i j, (Hyperbolic.adjointPSL
      (ρ (C.edgeLoop (lifts γ) (loopVertex (L i) j) (loopVertex (L i) (j + 1)))) :
        Matrix (Fin 3) (Fin 3) ℂ) *ᵥ cuspSection hI γ ρ V (loopVertex (L i) j) =
          cuspSection hI γ ρ V (loopVertex (L i) (j + 1)) := fun i j =>
    edgeLoop_mulVec_cuspSection hI γ ρ hρ (hc i j).1 (hvert i j) (hvert i (j + 1))
  have hom : ∀ i, (μ i).Homotopic (c i) := fun i =>
    (hcμ i).elim fun F => ⟨F.toHomotopy.symm⟩
  refine (det_gluingJacobian_ne_zero_of_rigidity hI γ hT hρ hV
    (shape_ne_of_isCompleteShape hz)
    (e := e) (r := r) (k := k) (fun i => cuspAt_step_of_represents (L i) hI (hL i) (hμ i) 0) hτ hδ
    hinj hc (u := fun _ => cuspSection hI γ ρ V) hu
    (fun i => (exists_boundary_loopCrossings hI γ ρ (L i) hρ).elim fun w hw => ⟨1, w, ?_⟩)
    fun C' hC' htr => ?_).1
  · rw [one_smul]
    exact sub_eq_iff_eq_add'.1 hw
  · refine Peripheral.exists_eq_sub_of_traceForm hT.1 S hvol hρS hρ k c hcmem
      (fun i => lifts γ (c i 1)) (fun i h1 =>
        hτ i ((map_represented_eq_one_iff hρ (hL i) (hom i) _).1 h1))
      (fun i => cuspSection hI γ ρ V (loopVertex (L i) 0))
      (fun i => cuspSection_ne_zero hI γ ρ hρ (hvert i 0)) (fun i => ?_) C' hC' htr
    refine (Singular.LocalSystem.pathVal_ofRepresentation (lifts γ) (Hyperbolic.adjointPSL.comp ρ)
      (.mk (circlePath (c i))) _).symm.trans ?_
    rw [Singular.LocalSystem.pathVal_mk]
    exact Singular.LocalSystem.val_circlePath (hc i) _ fun j h =>
      (Singular.LocalSystem.cornerTransport_ofRepresentation (lifts γ) _ C h _).trans (hu i j)

end SpineCalculus.OneLoop.Truncated

end
