/-
The torsion order of a knot, read on holomorphic disks.
-/
import Canon.KnotFloer.TorsionCobordism.Proofs.MinusSquare
import Canon.KnotFloer.TorsionOrder.Witnesses.DiskFormula
import Canon.Lemmas.Grid.Torsion.Module

/-!
# The torsion order of a knot by holomorphic disks

`KnotFloer.torsionOrder K` is defined by grid diagrams of the knot `K`.  The sources define it by a
Heegaard diagram of `K` with two basepoints `w`, `z`: the complex `CFK⁻(K)` is the free module over
`F₂[v]` on the points of `T_α ∩ T_β`, and its differential `D` counts the holomorphic disks `φ` of
Maslov index one with `n_w(φ) = 0`, with the weight `v^{n_z(φ)}`.  Here it is proved that both give
the same number.

## Main results

* `KnotFloer.torsionOrder_le_iff_of_holomorphicDisks`: for every Heegaard diagram of `K` with two
  basepoints, at a generic path of almost complex structures, the torsion order of `K` is the least
  power of `v` that kills the torsion of the homology of `D`.
* `KnotFloer.exists_diagram_of_holomorphicDisks`: every knot has such a diagram, with the data that
  the paths need.
-/

open HeegaardFloer MvPolynomial MixedLemmas.KnotFloer

open scoped Manifold ContDiff

namespace KnotFloer

variable (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)

/-- **The torsion order of a knot by holomorphic disks.**

Let `a`, `b`, `w`, `z` be a Heegaard diagram with two basepoints of the knot `K` on a Riemann
surface `S`.  A generic path `J` of almost complex structures on the symmetric product has the
complex `CFK⁻(K)` of the sources: a linear map `D` over `F₂[v]` with `D ∘ D = 0` for which the
coefficient of `v^k · y` at a generator `x` is the number modulo two of the holomorphic disks `φ`
from `x` to `y` of Maslov index one with `n_w(φ) = 0` and `n_z(φ) = k`.  The torsion order of `K` is
at most `k` exactly when `v^k` kills the torsion of the homology `ker D / im D`. -/
theorem torsionOrder_le_iff_of_holomorphicDisks {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b : Fin d → Set S} {w z : S} {B : Set S}
    {V : Set (SymmetricProductSpace S d)}
    {η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (hK : IsKnotFilteredComplex.IsDiagramOf a b w z K) (hB : MeetsEveryRegion a b B)
    (hV : Disjoint (closure V) (torus a ∪ torus b)) (hT : ∃ J, IsNearlySymmetric a b B V η J) :
    HoldsForGenericPath hT fun J =>
      ∃ D : (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1)
          (ZMod 2)] (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2)),
        (∀ (x y : ↥(torus a ∩ torus b)) (k : ℕ),
          (D (Finsupp.single x 1) y).coeff (Finsupp.single 0 k) =
            ∑ᶠ (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y)
              (_ : IsMaslovIndex a b φ 1 ∧ FloerAnalysis.IsClassMultiplicity a b w φ 0 ∧
                FloerAnalysis.IsClassMultiplicity a b z φ k),
              ((unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b)
                (x : SymmetricProductSpace S d) y φ).ncard : ZMod 2)) ∧
        D ∘ₗ D = 0 ∧ ∀ k : ℕ, torsionOrder K ≤ k ↔
          ∀ c, D c = 0 → ∀ p : MvPolynomial (Fin 1) (ZMod 2), p ≠ 0 → p • c ∈ LinearMap.range D →
            (X 0 ^ k : MvPolynomial (Fin 1) (ZMod 2)) • c ∈ LinearMap.range D := by
  obtain ⟨n, G, c, hG⟩ := exists_presentsAt K
  obtain ⟨n', G', c', hG'⟩ := exists_presentsAt K.reverse
  obtain ⟨e⟩ := nonempty_linearEquiv_of_presentsAt_reverse hG hG'
  have hc' : G'.PresentsAt (fun _ => c') K.reverse := by
    convert hG' using 1
    exact funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl
  have hdata : IsUpsilon.IsData a b z w B V η K.reverse := ⟨isDiagramOf_reverse hK, hB, hV, hT⟩
  have : CompactSpace S := hdata.compactSpace
  obtain ⟨f, hf⟩ := (isUpsilon_agreement K.reverse G' c' hG'.presents).1
  obtain ⟨J₀, M, A, hMA, -⟩ := (hf.2 S _ _ _ _ d a b z w B V η hdata).exists_path
  obtain ⟨U, hU, hUd, hUP⟩ := (holdsForGenericPath_nonempty_linearEquiv hc'
    hdata).and_of_compactSpace (RefinedNotions.KnotFloer.holdsForGenericPath_differential_comp_self
      hdata)
  refine ⟨U, hU, hUd, fun J hJ => ?_⟩
  obtain ⟨⟨g⟩, hsq⟩ := hUP J hJ
  refine ⟨IsMinusHomology.differential a b w z J.1,
    RefinedNotions.KnotFloer.coeff_differential_eq_finsum hK
      (RefinedNotions.KnotFloer.isRelativeGrading_of_isGrading hK hMA), hsq, fun k => ?_⟩
  rw [torsionOrder_eq_of_presentsAt hG, Module.powTorsionOrder_congr_linearEquiv (e.trans g),
    Module.powTorsionOrder_le_natCast_iff]
  have hmk : ∀ (c) (hc : c ∈ LinearMap.ker (IsMinusHomology.differential a b w z J.1))
      (p : MvPolynomial (Fin 1) (ZMod 2)),
      p • (Submodule.Quotient.mk ⟨c, hc⟩ :
          Grid.endHomology (IsMinusHomology.differential a b w z J.1)) = 0 ↔
        p • c ∈ LinearMap.range (IsMinusHomology.differential a b w z J.1) := fun c hc p => by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    rfl
  constructor
  · intro h c hc p hp hpc
    exact (hmk c hc _).1 (h _ ⟨⟨p, mem_nonZeroDivisors_of_ne_zero hp⟩, (hmk c hc p).2 hpc⟩)
  · rintro h x ⟨p, hpx⟩
    obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (hmk c hc _).2 (h c hc p (nonZeroDivisors.ne_zero p.2) ((hmk c hc p).1 hpx))

/-- Every knot in the three-sphere has a Heegaard diagram with two basepoints, with a complex
structure on its surface and with the data of nearly symmetric almost complex structures. -/
theorem exists_diagram_of_holomorphicDisks :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (_ : Nonempty S) (d : ℕ) (a b : Fin d → Set S) (w z : S) (B : Set S)
      (V : Set (SymmetricProductSpace S d))
      (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
      IsKnotFilteredComplex.IsDiagramOf a b w z K ∧ MeetsEveryRegion a b B ∧
        Disjoint (closure V) (torus a ∪ torus b) ∧ ∃ J, IsNearlySymmetric a b B V η J := by
  obtain ⟨n, G, c, hG⟩ := exists_presentsAt K
  obtain ⟨f, hf⟩ := (isUpsilon_agreement K G c hG.presents).1
  exact hf.1

end KnotFloer
