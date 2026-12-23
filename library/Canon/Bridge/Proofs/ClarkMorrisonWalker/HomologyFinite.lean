import Canon.Bridge.Proofs.ClarkMorrisonWalker.CodeComplex
import Canon.Bridge.Proofs.ClarkMorrisonWalker.Euler
import Canon.Bridge.Proofs.ClarkMorrisonWalker.Grading

/-!
# The bigrading of the homology of a diagram

Over the Gaussian integers the differential of the disoriented complex of a code with a frame keeps
the quantum degree, so the homology is the direct sum of its parts.  Finitely many of them are
non-zero and each is finitely generated.

## Main results

* `ClarkMorrisonWalker.IsChainComparison.map_chainsD_le`;
* `Diagram.PD.isInternal_homologyPart`, `Diagram.PD.finite_setOf_homologyPart_ne_bot`,
  `Diagram.PD.finite_homologyPart`.
-/

noncomputable section

open CategoryTheory
open Canon.ClarkMorrisonWalker (HasHomogeneousEdges KhChains khDegree khDifferential
  mem_khDegree_iff khAct_apply comp_toDotted_mem gaussianUnitI)

namespace ClarkMorrisonWalker

variable {R : Type} [CommRing R] {ω : Rˣ} {C : CochainComplex (Mat_ (DisCob R ω)) ℤ}
  {s : ∀ r, (C.X r).ι → ℤ} {LD : Canon.LinkDiagram}
  {Ψ : ∀ r, Chains C r ≃ₗ[R] KhChains R ω LD r}

/-- With homogeneous edges the differential of a diagram keeps the degree. -/
theorem khDifferential_mem_khDegree (hLD : HasHomogeneousEdges R ω LD) {r r' j : ℤ}
    {v : KhChains R ω LD r} (hv : v ∈ khDegree R ω LD r j) :
    khDifferential R ω LD r r' v ∈ khDegree R ω LD r' j := by
  rw [mem_khDegree_iff] at hv ⊢
  intro B'
  rw [khDifferential, khAct_apply]
  exact sum_mem fun B _ => comp_toDotted_mem (by ring) (hv B) (hLD B.1 B'.1)

/-- The differential of a complex compared with a diagram keeps the quantum degree. -/
theorem IsChainComparison.map_chainsD_le (hΨ : IsChainComparison C s LD Ψ)
    (hLD : HasHomogeneousEdges R ω LD) (r r' j : ℤ) :
    (homogeneousChains (C.X r) (s r) j).map (chainsD C r r') ≤
      homogeneousChains (C.X r') (s r') j := by
  by_cases hr : r + 1 = r'
  · rintro _ ⟨v, hv, rfl⟩
    have hv' : Ψ r v ∈ khDegree R ω LD r j :=
      hΨ.map_homogeneousChains r j ▸ Submodule.mem_map_of_mem hv
    have h := khDifferential_mem_khDegree hLD (r' := r') hv'
    rw [← hΨ.map_chainsD r r' v hr, ← hΨ.map_homogeneousChains r' j] at h
    obtain ⟨w, hw, e⟩ := h
    exact (Ψ r').injective e ▸ hw
  · rintro _ ⟨v, -, rfl⟩
    rw [show chainsD C r r' = ((DisCob.sumFunctor R ω).map (C.d r r')).hom from rfl,
      C.shape r r' hr, Functor.map_zero]
    exact zero_mem _

end ClarkMorrisonWalker

namespace Diagram.PD

open ClarkMorrisonWalker

variable {X : Σ P : Diagram.PD, P.Orientation} (F : Knot.Frame X)

include F in
/-- The edges of the code of a frame are homogeneous. -/
theorem hasHomogeneousEdges_toLinkDiagram :
    HasHomogeneousEdges GaussianInt gaussianI (X.1.toLinkDiagram X.2) :=
  Canon.ClarkMorrisonWalker.hasHomogeneousEdges_of_formalComparison
    (Canon.ClarkMorrisonWalker.exists_drawnComparison.choose F.drawnDiagram)
    fun _ _ _ _ h => Canon.ClarkMorrisonWalker.plainFunctor_map_mem_ofEulerChar h


include F in
/-- **The homology of a diagram is the direct sum of its bidegree parts.** -/
theorem isInternal_homologyPart (r : ℤ) :
    DirectSum.IsInternal fun j => homologyPart
        ((X.1.disorientedComplex X.2 GaussianInt gaussianI).1)
      (fun _ p => X.1.stateShift X.2 p.1) r j :=
  ClarkMorrisonWalker.isInternal_homologyPart
    ((X.1.isChainComparison_disorientedComplex X.2).map_chainsD_le
      (hasHomogeneousEdges_toLinkDiagram F)) r

include F in
/-- **Finitely many parts are non-zero.** -/
theorem finite_setOf_homologyPart_ne_bot :
    {p : ℤ × ℤ | homologyPart ((X.1.disorientedComplex X.2 GaussianInt gaussianI).1)
      (fun _ q => X.1.stateShift X.2 q.1) p.1 p.2 ≠ ⊥}.Finite :=
  (finite_nontrivial_homologyPart F (X.1.isChainComparison_disorientedComplex X.2)
    (hasHomogeneousEdges_toLinkDiagram F)).subset fun _ hp => Submodule.nontrivial_iff_ne_bot.2 hp

include F in
/-- **Each part is finitely generated.** -/
theorem finite_homologyPart (r j : ℤ) :
    Module.Finite GaussianInt (homologyPart ((X.1.disorientedComplex X.2 GaussianInt gaussianI).1)
      (fun _ p => X.1.stateShift X.2 p.1) r j) :=
  have : Module.Finite GaussianInt
      (Canon.LinkHomology.khovanovHomology GaussianInt F.drawnDiagram.diagram r j) :=
    Module.Finite.quotient GaussianInt _
  Module.Finite.equiv
    ((Canon.ClarkMorrisonWalker.disorientedKhovanov_functorial_proved.2.2.2.2.2.choose
      F.drawnDiagram r j).symm ≪≫ₗ
    ((X.1.isChainComparison_disorientedComplex X.2).homologyEquiv
      (hasHomogeneousEdges_toLinkDiagram F) r j).symm)

end Diagram.PD

end
