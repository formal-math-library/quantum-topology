/-
Lemmas on polygons for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.NICE.CellsIndex
import Canon.Lemmas.FloerApplications.Based.CONT.Assembly
import Canon.Lemmas.FloerApplications.Based.IND.DiagramIndexFormula
import Canon.Lemmas.FloerApplications.Based.PositivityEnergy.Proofs
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.Parity

/-!
# Parity on based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.NICE.Proofs.Parity`
that concern the diagram, for a `FarFloer.Based.BasedDiagram`, whose circles need not be
`genus + k - 1` in number.
-/

noncomputable section

open Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff ENNReal Topology

namespace FarFloer.Based.NICE

open FloerAnalysis FloerAnalysis.NICE

open Continuation (IsPathJoining discs)

variable {D : BasedDiagram} (A : AnalyticData D) {g : D.Surface → ℤ}
  (hflat : Cells.HasNoFlatDomainsBelow D g)
  {x₀ v₀ : D.Generator}
  {χ₀ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x₀.1 v₀.1}
  (hg : IsDomain (range ∘ D.lower) (range ∘ D.upper) χ₀ g) (hg0 : ∀ m, g (D.w m) = 0)

include hg hg0 in
/-- A non-negative domain below a domain `g` at the marked points is below it off the curves, and
zero at the basepoints if `g` is. -/
private theorem below_of_le_marked {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {f : D.Surface → ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hpos : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f q)
    (hle : ∀ z ∈ A.marked, ∀ n,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) z φ n → n ≤ g z) :
    (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q ≤ g q) ∧ ∀ m, f (D.w m) = 0 := by
  refine ⟨fun q hq => ?_, fun m => ?_⟩
  · have hq' : q ∉ ⋃ k, range (D.lower k) ∪ range (D.upper k) := by rwa [iUnion_union_distrib]
    obtain ⟨z, hz, hzc⟩ := A.meetsEveryRegion q hq'
    have hmem : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun hm =>
      connectedComponentIn_subset _ _ hzc (by rwa [iUnion_union_distrib])
    have key : ∀ {a b : D.Generator}
        {ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a.1 b.1}
        {h : D.Surface → ℤ}, IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ h → h z = h q :=
      fun {a b ψ h} hh => ((hh z hmem _).1 (CLS.hasClassMultiplicity_of_mem_connectedComponentIn
        (fun i => (D.isClosed_circles i).1) (fun i => (D.isClosed_circles i).2) hq' hzc
        ((hh q hq _).2 rfl))).symm
    have := hle z hz _ ((hf z hmem _).2 rfl)
    rwa [key hf, key hg] at this
  · exact le_antisymm ((hle _ (A.w_mem m) _ ((hf _ (D.w_notMem m) _).2 rfl)).trans (hg0 m).le)
      (hpos _ (D.w_notMem m))

include hflat hg hg0

/-- **Non-constant discs of one path have index at least one.** -/
theorem one_le_of_mem_moduliSpace
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) {p q : SymmetricProductSpace D.Surface D.d}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q}
    (hle : ∀ z ∈ A.marked, ∀ n,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) z φ n → n ≤ g z)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) p q φ) (hne : ∃ z z', u z ≠ u z') {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ) : 1 ≤ μ := by
  have hW : IsWhitneyDisk _ _ p q u := hu.2.choose
  by_contra hlt
  obtain ⟨F, ⟨-, -, hV, -, hBV, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨f, hf, hpos⟩ := exists_nonneg_isDomain (fun i => (D.isClosed_circles i).1)
    (fun i => (D.isClosed_circles i).2) A.meetsEveryRegion hV hBV hJ.2.1 hu
  obtain ⟨hfg, hfw⟩ := below_of_le_marked A hg hg0 (x := ⟨p, (ends_mem_tori hW).1⟩)
    (y := ⟨q, (ends_mem_tori hW).2⟩) hf hpos hle
  obtain ⟨hf0, -⟩ := hflat ⟨p, (ends_mem_tori hW).1⟩ ⟨q, (ends_mem_tori hW).2⟩ φ f μ hf hfw hpos hfg
    (D.maslovIndex_eq_measures ⟨p, (ends_mem_tori hW).1⟩ ⟨q, (ends_mem_tori hW).2⟩ hμ hf)
    (by omega)
  obtain ⟨G, hG⟩ := exists_metric_forall_domain_nonneg_and_energy_le D
  obtain ⟨g, hg, -, hconst⟩ :=
    (hG A J hJ ⟨p, (ends_mem_tori hW).1⟩ ⟨q, (ends_mem_tori hW).2⟩ φ).1 u hu
  have hu' : ∀ z, u z = p := hconst fun w hw' => by
    rw [← (hg w hw' _).1 ((hf w hw' _).2 rfl), hf0 w hw']
  obtain ⟨z, z', hzz⟩ := hne
  exact hzz ((hu' z).trans (hu' z').symm)

end FarFloer.Based.NICE

