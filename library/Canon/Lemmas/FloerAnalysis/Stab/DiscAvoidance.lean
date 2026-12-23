/-
Holomorphic discs of multiplicity zero avoid divisors, and orbits determine classes.
-/
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Lemmas.FloerAnalysis.TRI.Positivity
import Canon.Lemmas.HeegaardFloer.WhitneyTranslation

/-!
# Discs of multiplicity zero

A holomorphic disc whose class has multiplicity zero at a point off the curves, near whose
divisor the structures are the complex structure, avoids that divisor; conversely a class with a
disc that avoids the divisor has multiplicity zero there.  An orbit of translations lies in the
moduli space of one class only.

## Main results

* `FloerAnalysis.Stab.notMem_points_of_multiplicity_zero`: avoidance.
* `FloerAnalysis.Stab.hasClassMultiplicity_zero_of_notMem_points`: the converse.
* `FloerAnalysis.Stab.eq_of_mem_unparametrizedModuli`: an orbit determines its class.
-/

open Set Metric HeegaardFloer

open scoped Manifold ContDiff Topology

namespace FloerAnalysis.Stab

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {x y : SymmetricProductSpace S d}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

omit [RiemannSurface S] [Nonempty S] [ChartedSpace ℂ S] in
/-- The tuples of a torus of sets that miss a point do not contain the point. -/
theorem notMem_points_of_mem_torus {p : S} (hp : ∀ k, p ∉ a k)
    {s : SymmetricProductSpace S d} (hs : s ∈ torus a) : p ∉ SymmetricProductSpace.points s := by
  obtain ⟨q, hq, rfl⟩ := hs
  intro h
  obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 h
  exact hp k (hq k)

omit [RiemannSurface S] [Nonempty S] [ChartedSpace ℂ S] in
/-- The tuples that contain a point are the images of the ordered tuples with that entry. -/
theorem mem_image_mk_iff {p : S} {s : SymmetricProductSpace S d} :
    s ∈ SymmetricProductSpace.mk '' {q | ∃ k, q k = p} ↔ p ∈ SymmetricProductSpace.points s := by
  constructor
  · rintro ⟨q, ⟨k, hk⟩, rfl⟩
    exact SymmetricProductSpace.mem_points_mk.2 ⟨k, hk⟩
  · intro h
    obtain ⟨q, rfl⟩ := SymmetricProductSpace.mk_surjective s
    exact ⟨q, SymmetricProductSpace.mem_points_mk.1 h, rfl⟩

/-- A holomorphic disc whose class has multiplicity zero at a point off the curves, near whose
divisor the structures are the complex structure, has no value that contains the point. -/
theorem notMem_points_of_multiplicity_zero {p : S} (hpa : ∀ k, p ∉ a k) (hpb : ∀ k, p ∉ b k)
    (hO : ∃ O : Set (SymmetricProductSpace S d), IsOpen O ∧
      (∀ s, p ∈ SymmetricProductSpace.points s → s ∈ O) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ O, ∀ v : Fin d → ℂ, J t s v = Complex.I • v)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyDisk (torus a) (torus b) x y u)
    (hol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
    (h0 : HasClassMultiplicity SymmetricProductSpace.mk a b p
      (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus a) (torus b) x y) 0)
    (z : closedBall (0 : ℂ) 1) : p ∉ SymmetricProductSpace.points (u z) := by
  obtain ⟨O, hOo, hsub, hJ⟩ := hO
  obtain ⟨v, hv, he, hvn⟩ := h0
  intro hz
  refine (Polygon.nonneg_of_homotopicWith (J := fun z => J (stripCoordinate z)) hOo
    (fun s hs => hsub s (mem_image_mk_iff.1 hs))
    (fun z hz => hJ _ (MultiplicityPositive.stripCoordinate_mem_Icc hz)) hol.1
    (fun z hz _ => hol.2 z hz) ?_
    ((WhitneyClass.mk_eq_mk_iff ⟨v, hv⟩ ⟨u, hu⟩).1 he) hvn).2 rfl z (mem_image_mk_iff.2 hz)
  rintro f hf w hw hmem
  rcases le_total 0 (w : ℂ).re with hre | hre
  · exact notMem_points_of_mem_torus hpa (hf.2.2.1 w hw hre) (mem_image_mk_iff.1 hmem)
  · exact notMem_points_of_mem_torus hpb (hf.2.2.2 w hw hre) (mem_image_mk_iff.1 hmem)

omit [RiemannSurface S] [Nonempty S] in
/-- A class with a disc no value of which contains a point has multiplicity zero at the point. -/
theorem hasClassMultiplicity_zero_of_notMem_points {p : S}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyDisk (torus a) (torus b) x y u)
    (hp : ∀ z, p ∉ SymmetricProductSpace.points (u z)) :
    HasClassMultiplicity SymmetricProductSpace.mk a b p
      (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus a) (torus b) x y) 0 := by
  refine ⟨u, hu, rfl, ∅, fun _ => 0, fun z hz => ?_, by simp, by simp⟩
  simp only [Finset.notMem_empty, iff_false]
  rintro ⟨q, hq, k, hk⟩
  refine hp ⟨z, hz⟩ ?_
  rw [diskExtension, dif_pos hz] at hq
  exact hq ▸ SymmetricProductSpace.mem_points_mk.2 ⟨k, hk⟩

/-- An orbit of translations lies in the moduli space of one class only. -/
theorem eq_of_mem_unparametrizedModuli {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {Tα Tβ : Set X}
    {x y : X} {φ φ' : WhitneyClass Tα Tβ x y} {O : Set C(closedBall (0 : ℂ) 1, X)}
    (h : O ∈ unparametrizedModuli 𝓘(ℝ, E) J Tα Tβ x y φ)
    (h' : O ∈ unparametrizedModuli 𝓘(ℝ, E) J Tα Tβ x y φ') : φ = φ' := by
  obtain ⟨u, ⟨-, hu, rfl, -⟩, rfl⟩ := h
  obtain ⟨v, ⟨-, hv, rfl, -⟩, he⟩ := h'
  have hv0 : IsTranslate v v := ⟨0, by simp, fun z z' hz => by
    congr 1
    exact Subtype.ext (by simpa using hz.symm)⟩
  obtain ⟨c, hc, hcv⟩ : IsTranslate u v := (Set.ext_iff.1 he v).2 hv0
  have heq : v = u.comp (diskTranslation c hc) := ContinuousMap.ext fun z =>
    hcv z _ ((eq_diskTranslation_iff hc z _).1 rfl)
  subst heq
  exact (hu.whitneyClass_mk_comp_diskTranslation hc).symm

end FloerAnalysis.Stab
