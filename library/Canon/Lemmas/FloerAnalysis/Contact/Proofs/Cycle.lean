/-
The distinguished generator of a contact diagram is a cycle of the hat complex.
-/
import Canon.FloerAnalysis.PositivityEnergy.Proofs
import Canon.HeegaardFloer.Contact
import Canon.Lemmas.FloerAnalysis.CLS.DiagramPeriodic
import Canon.Lemmas.FloerAnalysis.CPT.FiniteModuli
import Canon.Lemmas.FloerAnalysis.Contact.StripCoordinates

/-!
# The contact generator is a cycle

In an admissible diagram of a supporting open book and a basis of arcs, the two wide sectors at
each distinguished point lie in the region of the basepoint.  So the domain of a holomorphic disk
from the distinguished generator which avoids the basepoint vanishes in these two quarters and is
non-negative in the others, the disk ends at the same generator, its domain is periodic, hence
zero, and the disk is constant.  Thus the generator has no differential, for every nearly
symmetric path.

## Main results

* `HeegaardFloer.IsContactDiagram.forall_eq_of_mem_moduliSpace`
* `HeegaardFloer.IsContactDiagram.levelCount_zero_eq_zero`
* `HeegaardFloer.IsContactDiagram.levelDifferential_single_eq_zero`
-/

open Set Function Filter Metric HeegaardFloer FloerAnalysis FloerAnalysis.Contact
open scoped Manifold ContDiff

noncomputable section

namespace HeegaardFloer.IsContactDiagram

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {D : AnalyticDiagram (-o)}
  {x : D.Generator}

/-- **A holomorphic disk from the contact generator which avoids the basepoint is constant.** -/
theorem forall_eq_of_mem_moduliSpace (hx : IsContactDiagram o α D x)
    (hadm : D.IsAdmissible) {J : D.StructurePath}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    {y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hn : ∀ k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      D.basepoint φ k ↔ k = 0)
    {u : C(closedBall (0 : ℂ) 1, D.SymProduct)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ) : ∀ z, u z = x.1 := by
  classical
  rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with hd | hd
  · intro z
    refine SymmetricProductSpace.ext ?_
    rw [Multiset.card_eq_zero.1 ((SymmetricProductSpace.card_points (u z)).trans hd),
      Multiset.card_eq_zero.1 ((SymmetricProductSpace.card_points x.1).trans hd)]
  obtain ⟨_, hg⟩ :=
    FloerAnalysis.exists_metric_forall_domain_nonneg_and_energy_le_proved
      (AnalyticBridge.pointed D hd)
  obtain ⟨f, hf, hnonneg, hzero⟩ := (hg (AnalyticBridge.data D hd) J hJ x y φ).1 u hu
  let PD := AnalyticBridge.pointed D hd
  have hoffz : D.basepoint ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    PD.w_notMem (0 : Fin 1)
  have hfz : f D.basepoint = 0 := (hn _).1 ((hf _ hoffz _).2 rfl)
  obtain rfl : y = x := hx.eq_of_isDomain hf hfz hnonneg
  have hadm' : PD.IsAdmissible := by
    refine (PointedDiagram.isAdmissible_ofComplex_iff D.isDiagram hd (fun _ _ => ⟨rfl, rfl⟩)
      fun _ => rfl).2 ?_
    rw [range_const]
    exact hadm
  refine hzero fun q hq => ?_
  have h := hadm' (fun q => f q - 0) (PD.isPeriodicDomain_sub_const hf fun _ => hfz)
    (fun q hq => by simpa using hnonneg q hq.2) q ⟨mem_univ q, hq⟩
  simpa using h

/-- No holomorphic disk of index one leaves the contact generator in the hat complex. -/
theorem levelCount_zero_eq_zero (hx : IsContactDiagram o α D x) (hadm : D.IsAdmissible)
    {J : D.StructurePath}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    (y : D.Generator) :
    levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
      x.1 y.1 0 = 0 := by
  rw [levelCount, if_neg (lt_irrefl 0), diskCount]
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  split_ifs with h
  · suffices hM : moduliSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ = ∅ by
      have : unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ = ∅ :=
        eq_empty_of_forall_notMem fun O ⟨u, hu, _⟩ => eq_empty_iff_forall_notMem.1 hM u hu
      exact (congrArg (fun s => ((Set.ncard s : ℕ) : ZMod 2)) this).trans (by simp)
    refine eq_empty_of_forall_notMem fun u hu => ?_
    obtain ⟨-, hw, hφ, -⟩ := id hu
    have hconst := hx.forall_eq_of_mem_moduliSpace hadm hJ h.2.2 hu
    obtain rfl : y = x :=
      Subtype.ext ((hw.2.1 ⟨Complex.I, by simp⟩ rfl).symm.trans (hconst _))
    obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
      (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
    refine zero_ne_one (h.2.1 0 ?_)
    rw [← hφ, ← (WhitneyPath.classEquiv y.2 y.2).symm_apply_apply (Quot.mk _ ⟨u, hw⟩),
      CPT.classEquiv_mk_of_forall_eq y.2 hw hconst]
    exact MaslovSplice.maslovIndex_refl ha hb hab y.2
  · rfl

/-- **The contact generator is a cycle**: its differential in the hat complex vanishes. -/
theorem levelDifferential_single_eq_zero (hx : IsContactDiagram o α D x) (hadm : D.IsAdmissible)
    {J : D.StructurePath}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J) :
    levelDifferential
      (fun u v : D.Generator => levelCount SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) D.basepoint J u.1 v.1)
      Flavour.hat.levels
      (Finsupp.single (x, (⟨0, rfl⟩ : Flavour.hat.levels)) (1 : ZMod 2)) = 0 := by
  rw [levelDifferential, Finsupp.linearCombination_single, one_smul]
  refine finsum_eq_zero_of_forall_eq_zero fun q => ?_
  have hq : ((q.2 : Flavour.hat.levels) : ℤ) = 0 := q.2.2
  simp only [hq, sub_zero, hx.levelCount_zero_eq_zero hadm hJ q.1, Finsupp.single_zero]

end HeegaardFloer.IsContactDiagram
