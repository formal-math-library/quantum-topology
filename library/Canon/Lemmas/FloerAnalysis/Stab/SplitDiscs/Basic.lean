/-
A holomorphic disc of a class of multiplicity zero at the basepoints takes its values in the tuples
of `U`, when every point outside `U` is in the region of a basepoint and the structures are standard
near it.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Representative
import Canon.Lemmas.FloerAnalysis.Stab.GlueDisk

/-!
# The structures are the complex structure near the tuples that contain the point `p`

## Main results

* `FloerAnalysis.Stab.forall_mem_of_multiplicity_zero`: a holomorphic disc of a class of
  multiplicity zero at the basepoints takes its values in the tuples of `U`, when every point
  outside `U` is in the region of a basepoint and the structures are standard near it.
* `FloerAnalysis.Stab.nonempty_sigma_equiv`: the pairs of a class and an orbit in it are the orbits
  of these classes.
-/

open Set Metric SymmetricProductSpace Filter HeegaardFloer

open scoped Manifold ContDiff Topology

namespace FloerAnalysis.Stab

section Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d k : ℕ} {a b : Fin d → Set S} {x y : SymmetricProductSpace S d} {w : Fin k → S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- The structures are the complex structure near the tuples that contain the point `p`. -/
def IsStandardNear (J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) (p : S) : Prop :=
  ∃ O : Set (SymmetricProductSpace S d), IsOpen O ∧
    (∀ s, p ∈ points s → s ∈ O) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ O, ∀ v : Fin d → ℂ, J t s v = Complex.I • v

/-- A holomorphic disc of a class of multiplicity zero at the basepoints takes its values in the
tuples of `U`, when every point outside `U` is in the region of a basepoint and the structures are
standard near it. -/
theorem forall_mem_of_multiplicity_zero {U : Set S} (ha : ∀ i, IsClosed (a i))
    (hb : ∀ i, IsClosed (b i))
    (hneck : ∀ p, p ∉ U →
      (∃ i, p ∈ connectedComponentIn (⋃ j, a j ∪ b j)ᶜ (w i)) ∧ IsStandardNear J p)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyDisk (torus a) (torus b) x y u)
    (hol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
    (h0 : ∀ i, HasClassMultiplicity SymmetricProductSpace.mk a b (w i)
      (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus a) (torus b) x y) 0)
    (z : closedBall (0 : ℂ) 1) : ∀ p ∈ points (u z), p ∈ U := by
  intro p hp
  by_contra hpU
  obtain ⟨⟨i, hi⟩, hstd⟩ := hneck p hpU
  have hw : w i ∈ (⋃ j, a j ∪ b j)ᶜ := connectedComponentIn_nonempty_iff.1 ⟨p, hi⟩
  have hpc := connectedComponentIn_subset _ _ hi
  simp only [mem_compl_iff, mem_iUnion, mem_union, not_exists, not_or] at hpc
  exact notMem_points_of_multiplicity_zero (fun j => (hpc j).1) (fun j => (hpc j).2) hstd hu hol
    (CLS.hasClassMultiplicity_of_mem_connectedComponentIn ha hb hw hi (h0 i)) z hp

omit [RiemannSurface S] [Nonempty S] in
/-- The pairs of a class and an orbit in it are the orbits of these classes. -/
theorem nonempty_sigma_equiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {Tα Tβ : Set X}
    {x y : X} (Q : WhitneyClass Tα Tβ x y → Prop) :
    Nonempty ((Σ φ : {φ // Q φ}, unparametrizedModuli 𝓘(ℝ, E) J Tα Tβ x y φ.1) ≃
      {O | ∃ φ, Q φ ∧ O ∈ unparametrizedModuli 𝓘(ℝ, E) J Tα Tβ x y φ}) := by
  refine ⟨Equiv.ofBijective (fun p => ⟨p.2.1, p.1.1, p.1.2, p.2.2⟩) ⟨?_, ?_⟩⟩
  · rintro ⟨⟨φ, hφ⟩, O, hO⟩ ⟨⟨ψ, hψ⟩, O', hO'⟩ h
    obtain rfl : O = O' := congrArg Subtype.val h
    obtain rfl : φ = ψ := eq_of_mem_unparametrizedModuli hO hO'
    rfl
  · rintro ⟨O, φ, hφ, hO⟩
    exact ⟨⟨⟨φ, hφ⟩, O, hO⟩, rfl⟩

end Surface

end FloerAnalysis.Stab
