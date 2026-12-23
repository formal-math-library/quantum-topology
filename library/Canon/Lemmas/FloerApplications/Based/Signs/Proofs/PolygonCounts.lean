/-
Near the complex structure the discs of a nice based diagram are its polygons.
-/
import Canon.Lemmas.FloerApplications.Based.NICE.Proofs.NiceShape
import Canon.Lemmas.FloerApplications.Based.Sutured.NotTaut.Proofs.PolygonPersistence
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromDomain

/-!
# The counts of a nice based diagram

In a nice diagram a class of index one off the basepoints with a disc has an empty bigon or square
as domain, and near the complex structure the classes with one such domain have one orbit
(Sarkar and Wang, Theorem 3.3).  A domain is determined by its values at the marked points, which
meet every region, so finitely many domains are to be looked at.

## Main results

* `FarFloer.Based.eventually_hasPolygonCounts`: the counts near the complex structure.
-/

open Set Filter Function HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FarFloer.Based

variable {D : BasedDiagram}

/-- The counts of a nice diagram at a path: one orbit for each empty bigon or square of index one
off the basepoints, and no disc for the other classes. -/
def HasPolygonCounts (D : BasedDiagram)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) : Prop :=
  ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y),
    IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      (∀ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
          (IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
            IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f) →
        (⋃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
              (x : SymmetricProductSpace D.Surface D.d) y)
            (_ : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f),
          unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y ψ).ncard = 1) ∧
      ((¬ ∃ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
          (IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
            IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f)) →
        unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y φ = ∅)

/-- The domains of two classes that agree at the marked points agree off the curves. -/
theorem eqOn_offCurves_of_eqOn_marked (A : AnalyticData D)
    {x y x' y' : SymmetricProductSpace D.Surface D.d}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y}
    {ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x' y'}
    {f g : D.Surface → ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hg : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ g) (h : EqOn f g A.marked) :
    EqOn f g (offCurves (range ∘ D.lower) (range ∘ D.upper)) := fun q hq => by
  have ha : ∀ k, IsClosed ((range ∘ D.lower) k) := fun k => (D.isClosed_circles k).1
  have hb : ∀ k, IsClosed ((range ∘ D.upper) k) := fun k => (D.isClosed_circles k).2
  obtain ⟨z, hz, hzq⟩ := A.meetsEveryRegion q (by rwa [offCurves_eq] at hq)
  rw [← offCurves_eq] at hzq
  rw [← hf.eq_of_mem_connectedComponentIn ha hb hq hzq,
    ← hg.eq_of_mem_connectedComponentIn ha hb hq hzq, h hz]

/-- **The counts of a nice diagram near the complex structure.** -/
theorem eventually_hasPolygonCounts (A : AnalyticData D)
    (hnice : Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w)) :
    ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
      HasPolygonCounts D K := by
  classical
  obtain ⟨F, ⟨hfin, hdisj, hV, -, hBV, -⟩, -⟩ := A.exists_isNearlySymmetric
  have := D.finite_generator
  have hflat := Cells.hasNoFlatDomainsBelow_of_isNiceDiagram hnice
  -- one orbit for the domains with given values at the marked points
  have key : ∀ (x y : D.Generator), ∀ S ∈ (hfin.toFinset.powerset : Finset (Finset D.Surface)),
      ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
      ∀ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
        (f : D.Surface → ℤ), IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
        IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
        (IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
          IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f) →
        EqOn f (fun q => if q ∈ S then 1 else 0) A.marked →
        (⋃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
            (_ : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f),
          unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) x.1 y.1 ψ).ncard = 1 := fun x y S _ => by
    by_cases h : ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
        (f : D.Surface → ℤ), IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
        IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
        (IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
          IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f) ∧
        EqOn f (fun q => if q ∈ S then 1 else 0) A.marked
    · obtain ⟨φ₀, f₀, hf₀, hw₀, hμ₀, hp₀, hS₀⟩ := h
      filter_upwards [eventually_ncard_eq_one_of_below A hf₀
        ((hf₀.isWFree_iff fun m => D.w_notMem m).1 hw₀) hμ₀ (hflat f₀) hp₀]
        with K hK φ f hf hw hμ hp hS
      have e := eqOn_offCurves_of_eqOn_marked A hf hf₀ (hS.trans hS₀.symm)
      simpa only [show ∀ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          x.1 y.1, IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f ↔
            IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f₀
        from fun ψ => ⟨fun h' => h'.congr e, fun h' => h'.congr e.symm⟩] using hK
    · exact Eventually.of_forall fun K φ f hf hw hμ hp hS =>
        absurd ⟨φ, f, hf, hw, hμ, hp, hS⟩ h
  filter_upwards [eventually_all.2 fun x => eventually_all.2 fun y =>
      (eventually_all_finset _).2 (key x y), eventually_mem_nhdsWithin]
    with K hone hK x y φ hw hμ
  refine ⟨fun f hf hp => ?_, fun hno => ?_⟩
  · refine hone x y (hfin.toFinset.filter fun q => f q = 1)
      (Finset.mem_powerset.2 (Finset.filter_subset _ _)) φ f hf hw hμ hp fun q hq => ?_
    have hoff : q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun h =>
      Set.disjoint_left.1 hdisj hq (by rwa [iUnion_union_distrib])
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, hq, true_and]
    rcases hp with h | h <;> rcases h.2.1 q hoff with e | e <;> simp [e]
  · refine eq_empty_iff_forall_notMem.2 fun O hO => ?_
    obtain ⟨u, hu, -⟩ := hO
    obtain ⟨f, hf, hpos⟩ := exists_nonneg_isDomain (fun i => (D.isClosed_circles i).1)
      (fun i => (D.isClosed_circles i).2) A.meetsEveryRegion hV hBV hK.2.1 hu
    exact hno ⟨f, hf, Cells.isEmptyPolygon_of_index_one hnice hf
      ((hf.isWFree_iff fun m => D.w_notMem m).1 hw) hpos (D.maslovIndex_eq_measures x y hμ hf) rfl⟩

end FarFloer.Based

end
