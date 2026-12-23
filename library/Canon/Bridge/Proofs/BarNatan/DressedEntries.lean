/-
The entries of the map of a dressed step.
-/
import Canon.Bridge.Proofs.BarNatan.StepData
import Canon.Bridge.Proofs.BarNatan.SurfaceRenaming
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.RelabelComposition

/-!
# Entries of dressed steps

The relabellings before and after a step contribute one entry each, so a map is that of a dressed
step as soon as each of its entries is the entry of the step between the renamed states, between
signed cylinders.

## Main results

* `Canon.LinkHomology.DressedStep.isKobMap_of_entries`;
* `Canon.LinkHomology.MovieStep.relabelEntry_image`: a signed cylinder.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan CategoryTheory

variable {D D' : LinkDiagram}

theorem MovieStep.relabelEntry_image (k : Type*) [CommRing k]
    (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar) (M : D.Relabelling D')
    (B : Finset (Fin D.numCrossings)) :
    MovieStep.relabelEntry k hD hD' M B (B.image M.crossing) =
      ((-1) ^ inversionsOn M.crossing B : k) •
        pointSurface k hD hD' B (B.image M.crossing) fun p q => q = M.point p :=
  if_pos rfl

namespace DressedStep

variable (μ : DressedStep D D')
  {hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar}
  {hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar}
  {h₁ : (VirtualTangleDiagram.ofLinkDiagram μ.source).IsPlanar}
  {h₂ : (VirtualTangleDiagram.ofLinkDiagram μ.target).IsPlanar}

/-- A map whose entries are those of the step between the renamed states, between the cylinders
of the relabellings, is the map of the dressed step. -/
theorem isKobMap_of_entries
    {g : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
      (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD'}
    {χ : _} (hχ : μ.step.IsFormalStepMap ℤ h₁ h₂ χ)
    {E : ∀ B₁ B₂, StateHom ℤ h₁ h₂ B₁ B₂}
    (hE : ∀ r B₁ B₂, chainEntry ℤ h₁ h₂ χ r B₁ B₂ = E (layerState B₁) (layerState B₂))
    (hg : ∀ r B (B₁ : Finset (Fin μ.source.numCrossings))
      (B₂ : Finset (Fin μ.target.numCrossings)) B',
      B₁ = (layerState B).image μ.pre.crossing → layerState B' = B₂.image μ.post.crossing →
      chainEntry ℤ hD hD' g r B B' = MovieStep.relabelEntry ℤ hD h₁ μ.pre (layerState B) B₁ ≫
        E B₁ B₂ ≫ MovieStep.relabelEntry ℤ h₂ hD' μ.post B₂ (layerState B')) :
    μ.IsKobMap hD hD' ((toKobUpToSign ℤ).map g) := by
  classical
  obtain ⟨φ, hφ⟩ := exists_isFormalStepMap_relabel ℤ hD h₁ μ.pre
  obtain ⟨ψ, hψ⟩ := exists_isFormalStepMap_relabel ℤ h₂ hD' μ.post
  refine ⟨h₁, h₂, φ, χ, ψ, hφ, hχ, hψ, congrArg _ ?_⟩
  refine HomologicalComplex.Hom.ext (funext fun r => ?_)
  refine Mat_.hom_ext _ _ fun (B : (VirtualTangleDiagram.ofLinkDiagram D).Layer r)
    (B' : (VirtualTangleDiagram.ofLinkDiagram D').Layer r) => ?_
  have hA : (((layerState B).image μ.pre.crossing).card : ℤ) -
      (VirtualTangleDiagram.ofLinkDiagram μ.source).numNegative = r := by
    rw [Finset.card_image_of_injective _ μ.pre.crossing.injective,
      show (VirtualTangleDiagram.ofLinkDiagram μ.source).numNegative =
        (VirtualTangleDiagram.ofLinkDiagram D).numNegative from
        numNegative_eq_of_relabelling μ.pre]
    exact B.2
  have hB' : ((layerState B').image μ.post.crossing.symm).image μ.post.crossing =
      layerState B' := by
    rw [Finset.image_image]
    simp [Function.comp_def]
  have hA' : (((layerState B').image μ.post.crossing.symm).card : ℤ) -
      (VirtualTangleDiagram.ofLinkDiagram μ.target).numNegative = r := by
    rw [Finset.card_image_of_injective _ μ.post.crossing.symm.injective,
      show (VirtualTangleDiagram.ofLinkDiagram μ.target).numNegative =
        (VirtualTangleDiagram.ofLinkDiagram D').numNegative from
        (numNegative_eq_of_relabelling μ.post).symm]
    exact B'.2
  refine (hg r B _ _ B' rfl hB'.symm).trans (Eq.symm ?_)
  refine (Mat_.comp_apply (φ.f r) ((χ ≫ ψ).f r) B B').trans ((Finset.sum_eq_single
    (⟨_, hA⟩ : (VirtualTangleDiagram.ofLinkDiagram μ.source).Layer r) (fun A _ hne => ?_)
    fun h => absurd (Finset.mem_univ _) h).trans ?_)
  · exact (congrArg (· ≫ (χ ≫ ψ).f r A B') ((hφ r B A).trans
      (if_neg fun e => hne (Subtype.ext e)))).trans Limits.zero_comp
  refine congrArg₂ (· ≫ ·) (hφ r B ⟨_, hA⟩) ?_
  refine (Mat_.comp_apply (χ.f r) (ψ.f r) _ B').trans ((Finset.sum_eq_single
    (⟨_, hA'⟩ : (VirtualTangleDiagram.ofLinkDiagram μ.target).Layer r) (fun A _ hne => ?_)
    fun h => absurd (Finset.mem_univ _) h).trans ?_)
  · refine (congrArg (χ.f r _ A ≫ ·) ((hψ r A B').trans (if_neg fun e => hne ?_))).trans
      Limits.comp_zero
    refine Subtype.ext ?_
    show layerState A = (layerState B').image μ.post.crossing.symm
    rw [show layerState B' = (layerState A).image μ.post.crossing from e, Finset.image_image]
    simp [Function.comp_def]
  exact congrArg₂ (· ≫ ·) (hE r ⟨_, hA⟩ ⟨_, hA'⟩) (hψ r ⟨_, hA'⟩ B')

end DressedStep

end Canon.LinkHomology
