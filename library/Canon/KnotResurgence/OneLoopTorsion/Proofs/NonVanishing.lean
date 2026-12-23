/-
Cusp loops that span the first twisted homology of the spine, and the non-vanishing that follows.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.CuspLoopConjugate
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.EdgeLoopSpan
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Peripheral.Essential
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Peripheral.ParallelVector
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Truncated.ChainMap
import Canon.Lemmas.SpineCalculus.OneLoop.SpineTorsion

/-!
# Rigidity makes the Jacobian non-degenerate

If the spine goes injectively into the truncated triangulation in homology of degree one and the
images of the cusp loops are edge loops there, then rigidity at these loops makes them span the
cycles of the spine modulo boundaries, so the Jacobian of the gluing equations is non-degenerate
and the one-loop invariant is non-zero.

## Main results

* `SpineCalculus.OneLoop.Truncated.exists_loopCrossings_span`: the spanning on the spine.
* `SpineCalculus.OneLoop.Truncated.det_gluingJacobian_ne_zero_of_rigidity`: the non-vanishing.
* `SpineCalculus.OneLoop.Truncated.translation_ne_zero_of_essential`: essential curves translate.
-/

noncomputable section

open Matrix TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.OneLoop.Truncated

variable {M : Type} [TopologicalSpace M] {T : GluedTetrahedra M} (hI : ∀ t a, T.ideal t a)
  {x₀ : M} (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t))
  {ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} {V : VertexLift T}
  {n : ℕ} {A : Fin n → Set M} {m : Fin n → ℕ}
  {v : ∀ i, Fin (m i + 1) → Fin (triangulation hI).numVertices} {c : Fin n → C(Circle, M)}
  {u : Fin n → Fin (triangulation hI).numVertices → Fin 3 → ℂ} {L : Fin n → T.CuspLoop}

/-- **Cusp loops span on the spine**: the edge loops of the truncated triangulation do, and they
are the images of the cusp loops up to boundaries. -/
theorem exists_loopCrossings_span (hT : T.IsOrientedIdeal)
    (hρ : ∀ f, (V.mat f : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
      ρ (T.crossingLoop γ f))
    (hinj : ∀ x, V.faceBoundary *ᵥ x = 0 →
      (∃ w, inclMatrix hI γ ρ V 1 *ᵥ x = (triangulation hI).twistedBoundary
        (Hyperbolic.adjointPSL.comp ρ) (lifts γ) 1 *ᵥ w) →
      ∃ w, x = V.edgeBoundary *ᵥ w)
    (hv : ∀ i, (triangulation hI).IsEdgeLoop (A i) (v i) (c i))
    (hu : ∀ i k, (Hyperbolic.adjointPSL
        (ρ ((triangulation hI).edgeLoop (lifts γ) (v i k) (v i (k + 1)))) :
      Matrix (Fin 3) (Fin 3) ℂ) *ᵥ u i (v i k) = u i (v i (k + 1)))
    (hloop : ∀ i, ∃ (ε : ℂ) (w : _),
      ε • (inclMatrix hI γ ρ V 1 *ᵥ V.faceVec (loopCrossings T ℂ (L i))) =
        (triangulation hI).edgeLoopChain (v i) (u i) + (triangulation hI).twistedBoundary
          (Hyperbolic.adjointPSL.comp ρ) (lifts γ) 1 *ᵥ w)
    (hR : ∀ C : FundamentalGroup M x₀ → Fin 3 → ℂ,
      (∀ g h, C (g * h) =
        C g + (Hyperbolic.adjointPSL (ρ g) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ C h) →
      (∀ i, traceForm (C (FundamentalGroup.fromPath (((lifts γ (c i 1)).trans
        (Path.Homotopic.Quotient.mk (circlePath (c i)))).trans (lifts γ (c i 1)).symm)))
          (u i (v i 0)) = 0) →
      ∃ w, ∀ g, C g = (Hyperbolic.adjointPSL (ρ g) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ w - w)
    (x : T.Face × Fin 3 → ℂ) (hx : V.faceBoundary *ᵥ x = 0) :
    ∃ (g : Fin n → ℂ) (w : T.Edge × Fin 3 → ℂ),
      x = ∑ i, g i • V.faceVec (loopCrossings T ℂ (L i)) + V.edgeBoundary *ᵥ w := by
  classical
  have hchain := twistedBoundary_mul_inclMatrix hI γ ρ hρ hT
  obtain ⟨g, w, hgw⟩ := Singular.exists_edgeLoopChain_span (lifts γ) (triangulation hI) ρ A v c
    hv u hu hR (inclMatrix hI γ ρ V 1 *ᵥ x) (by
      erw [mulVec_mulVec, hchain 0, ← mulVec_mulVec]
      show _ *ᵥ (V.faceBoundary *ᵥ x) = 0
      rw [hx]
      exact mulVec_zero _)
  have hι : ∀ y : T.Face × Fin 3 → ℂ,
      inclMatrix hI γ ρ V 1 *ᵥ y = faceHom hI γ ρ V y := inclMatrix_one_mulVec hI γ ρ V
  choose ε w' hw' using hloop
  let y := x - ∑ i, (g i * ε i) • V.faceVec (loopCrossings T ℂ (L i))
  have hy : V.faceBoundary *ᵥ y = 0 := by
    simp only [y, mulVec_sub, mulVec_sum, mulVec_smul, hx, V.faceBoundary_mulVec_faceVec,
      cornerBoundary_loopCrossings, map_zero, smul_zero, Finset.sum_const_zero, sub_zero]
  obtain ⟨w₂, hw₂⟩ := hinj y hy ⟨w - ∑ i, g i • w' i, by
    erw [hι]
    erw [hι] at hgw
    replace hw' : ∀ i, ε i • faceHom hI γ ρ V (V.faceVec (loopCrossings T ℂ (L i))) = _ :=
      fun i => (congrArg (ε i • ·) (hι _)).symm.trans (hw' i)
    simp only [y, map_sub, map_sum, map_smul, mulVec_sub, mulVec_sum, mulVec_smul, hgw, mul_smul,
      hw', smul_add, Finset.sum_add_distrib]
    abel⟩
  exact ⟨fun i => g i * ε i, w₂, sub_eq_iff_eq_add'.1 hw₂⟩

open Classical in
/-- **Rigidity gives a non-degenerate Jacobian**, so a non-zero one-loop invariant. -/
theorem det_gluingJacobian_ne_zero_of_rigidity (hT : T.IsTorusCusped)
    (hρ : ∀ f, (V.mat f : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
      ρ (T.crossingLoop γ f)) {z : T.Tet → ℂ} (hV : V.HasShape z) (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1)
    {e : T.Tet ≃ T.Edge} {r : Fin n ↪ T.Tet} {k : Fin n ≃ T.Cusp}
    (hL : ∀ i, T.cuspAt ((L i).step 0).1 (((L i).step 0).2 0) = k i)
    (hτ : ∀ i, V.translation (L i) ≠ 0)
    (hδ : (Matrix.of fun i j => (T.cuspIncidence (k j) (e (r i)) : ℤ)).det = 2 ∨
      (Matrix.of fun i j => (T.cuspIncidence (k j) (e (r i)) : ℤ)).det = -2)
    (hinj : ∀ x, V.faceBoundary *ᵥ x = 0 →
      (∃ w, inclMatrix hI γ ρ V 1 *ᵥ x = (triangulation hI).twistedBoundary
        (Hyperbolic.adjointPSL.comp ρ) (lifts γ) 1 *ᵥ w) →
      ∃ w, x = V.edgeBoundary *ᵥ w)
    (hv : ∀ i, (triangulation hI).IsEdgeLoop (A i) (v i) (c i))
    (hu : ∀ i k, (Hyperbolic.adjointPSL
        (ρ ((triangulation hI).edgeLoop (lifts γ) (v i k) (v i (k + 1)))) :
      Matrix (Fin 3) (Fin 3) ℂ) *ᵥ u i (v i k) = u i (v i (k + 1)))
    (hloop : ∀ i, ∃ (ε : ℂ) (w : _),
      ε • (inclMatrix hI γ ρ V 1 *ᵥ V.faceVec (loopCrossings T ℂ (L i))) =
        (triangulation hI).edgeLoopChain (v i) (u i) + (triangulation hI).twistedBoundary
          (Hyperbolic.adjointPSL.comp ρ) (lifts γ) 1 *ᵥ w)
    (hR : ∀ C : FundamentalGroup M x₀ → Fin 3 → ℂ,
      (∀ g h, C (g * h) =
        C g + (Hyperbolic.adjointPSL (ρ g) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ C h) →
      (∀ i, traceForm (C (FundamentalGroup.fromPath (((lifts γ (c i 1)).trans
        (Path.Homotopic.Quotient.mk (circlePath (c i)))).trans (lifts γ (c i 1)).symm)))
          (u i (v i 0)) = 0) →
      ∃ w, ∀ g, C g = (Hyperbolic.adjointPSL (ρ g) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ w - w) :
    (gluingJacobian T e r L z).det ≠ 0 ∧ ∀ f, T.oneLoopInvariant e r L z f ≠ 0 :=
  VertexLift.det_gluingJacobian_ne_zero_of_spanning hT hV hz hL hτ hδ fun x hx =>
    exists_loopCrossings_span hI γ hT.1 hρ hinj hv hu hloop hR x hx

end SpineCalculus.OneLoop.Truncated

namespace SpineCalculus.OneLoop.Truncated

open Hyperbolic Peripheral

variable {M : Type} [TopologicalSpace M] {T : GluedTetrahedra M} (hI : ∀ t a, T.ideal t a)
  {x₀ : Interior T} (γ : ∀ t, Path.Homotopic.Quotient (x₀ : M) (T.centre t))
  {ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}

include hI in
/-- **An essential curve has non-zero translation.** -/
theorem translation_ne_zero_of_essential (S : CompleteStructure (Interior T))
    (hvol : S.volume < ⊤) (hS : S.IsHolonomy (ρ.comp (FundamentalGroup.map incl x₀)))
    {z : T.Tet → ℂ} (hz : T.IsCompleteShape z) (hdev : T.HasDevelopingHolonomy z ρ)
    {V : VertexLift T} (hρ : ∀ f, (V.mat f : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
      ρ (T.crossingLoop γ f))
    {h : T.Cusp} {μ : C(Circle, M)} (hμ : ∀ θ, μ θ ∈ T.cuspTorus h)
    (hess : ¬∃ b, μ.HomotopicWith (ContinuousMap.const Circle b)
      fun l => ∀ θ, l θ ∈ T.cuspTorus h)
    {L : T.CuspLoop} (hL : L.Represents μ) : V.translation L ≠ 0 := by
  have hsurf : ∀ y ∈ T.cuspTorus h, y ∈ T.truncationSurface := fun y hy =>
    iUnion_cuspTorus hI ▸ Set.mem_iUnion.2 ⟨h, hy⟩
  intro h0
  refine holonomy_ne_one_of_essential hI S ρ hvol hS (fun y d hy => ?_) hμ hess (lifts γ (μ 1))
    ((map_represented_eq_one_iff hρ hL (.refl μ) _).2 h0)
  obtain ⟨w, hw, hfix⟩ := exists_fixedVector hI hz hdev (hsurf y hy) d
  exact ⟨w, hw, fun η hη A hA => hfix η (fun s => hsurf _ (hη s)) A hA⟩

end SpineCalculus.OneLoop.Truncated

end
