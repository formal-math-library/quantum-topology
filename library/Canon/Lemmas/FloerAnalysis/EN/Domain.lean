/-
The domain of the class of a holomorphic disc has no negative coefficient.
-/
import Canon.FloerAnalysis.Domain
import Canon.HeegaardFloer.Holomorphic.NearlySymmetricTriple
import Canon.Lemmas.FloerAnalysis.CLS.Representative
import Canon.Lemmas.HeegaardFloer.Positivity

/-!
# Positivity of the domain

Let the marked points meet every region of two families of closed curves, and let a path of
almost complex structures be the complex structure on an open set that contains their divisors.
By the positivity at the marked points the class of a holomorphic disc has non-negative
multiplicities there; a multiplicity is constant on regions, so it is non-negative at every point
off the curves (Ozsváth and Szabó, Lemma 3.2).

## Main results

* `FloerAnalysis.hasClassMultiplicity_nonneg`: the positivity at every point off the curves.
* `FloerAnalysis.hasClassMultiplicity_le`: a bound at the marked points is one everywhere.
* `FloerAnalysis.exists_nonneg_isDomain`: the class of a disc has a non-negative domain.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {B : Set S} {x y : SymmetricProductSpace S d}

/-- Every class takes each of its multiplicities at some marked point. -/
theorem exists_mem_marked_hasClassMultiplicity (ha : ∀ k, IsClosed (a k))
    (hb : ∀ k, IsClosed (b k)) (hB : MeetsEveryRegion a b B) {p : S}
    (hp : p ∉ ⋃ k, a k ∪ b k) {φ : WhitneyClass (torus a) (torus b) x y} {n : ℤ}
    (hn : HasClassMultiplicity SymmetricProductSpace.mk a b p φ n) :
    ∃ z ∈ B, z ∉ ⋃ k, a k ∪ b k ∧
      HasClassMultiplicity SymmetricProductSpace.mk a b z φ n := by
  obtain ⟨z, hz, hzc⟩ := hB p hp
  exact ⟨z, hz, connectedComponentIn_subset _ _ hzc,
    CLS.hasClassMultiplicity_of_mem_connectedComponentIn ha hb hp hzc hn⟩

variable {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {V : Set (SymmetricProductSpace S d)} {φ : WhitneyClass (torus a) (torus b) x y}
  {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- **Positivity of the domain.** No multiplicity of the class of a holomorphic disc at a point
off the curves is negative. -/
theorem hasClassMultiplicity_nonneg (ha : ∀ k, IsClosed (a k)) (hb : ∀ k, IsClosed (b k))
    (hB : MeetsEveryRegion a b B) (hV : IsOpen V)
    (hBV : SymmetricProductSpace.mk '' {p : Fin d → S | ∃ k, p k ∈ B} ⊆ V)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, ∀ v : Fin d → ℂ, J s x v = Complex.I • v)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ) {p : S}
    (hp : p ∉ ⋃ k, a k ∪ b k) {n : ℤ}
    (hn : HasClassMultiplicity SymmetricProductSpace.mk a b p φ n) : 0 ≤ n := by
  obtain ⟨z, hz, hzoff, hzn⟩ := exists_mem_marked_hasClassMultiplicity ha hb hB hp hn
  refine Positivity.nonneg_of_nonempty_unparametrizedModuli
    (fun k h => hzoff (mem_iUnion.2 ⟨k, Or.inl h⟩)) (fun k h => hzoff (mem_iUnion.2 ⟨k, Or.inr h⟩))
    hV ?_ hJ ⟨_, u, hu, rfl⟩ hzn
  rintro _ ⟨q, ⟨k, hk⟩, rfl⟩
  exact hBV ⟨q, ⟨k, hk ▸ hz⟩, rfl⟩

/-- A bound on the multiplicities at the marked points bounds them at all points off the
curves. -/
theorem hasClassMultiplicity_le (ha : ∀ k, IsClosed (a k)) (hb : ∀ k, IsClosed (b k))
    (hB : MeetsEveryRegion a b B) {M : ℤ}
    (hM : ∀ z ∈ B, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk a b z φ n → n ≤ M) {p : S}
    (hp : p ∉ ⋃ k, a k ∪ b k) {n : ℤ}
    (hn : HasClassMultiplicity SymmetricProductSpace.mk a b p φ n) : n ≤ M := by
  obtain ⟨z, hz, -, hzn⟩ := exists_mem_marked_hasClassMultiplicity ha hb hB hp hn
  exact hM z hz n hzn

/-- The multiplicities at finitely many points off the curves have a common bound. -/
theorem exists_natCast_bound (hBfin : B.Finite) (hBoff : Disjoint B (⋃ k, a k ∪ b k))
    (φ : WhitneyClass (torus a) (torus b) x y) :
    ∃ M : ℕ, ∀ z ∈ B, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk a b z φ n →
      n ≤ (M : ℤ) := by
  classical
  choose N hN using fun z : hBfin.toFinset => by
    have hz := Set.disjoint_left.1 hBoff (hBfin.mem_toFinset.1 z.2)
    simp only [mem_iUnion, mem_union, not_exists, not_or] at hz
    exact CLS.exists_hasClassMultiplicity (fun k => (hz k).1) (fun k => (hz k).2) φ
  refine ⟨∑ z, (N z).toNat, fun z hz n hn => ?_⟩
  have hz' := Set.disjoint_left.1 hBoff hz
  simp only [mem_iUnion, mem_union, not_exists, not_or] at hz'
  have hzF : z ∈ hBfin.toFinset := hBfin.mem_toFinset.2 hz
  obtain rfl : n = N ⟨z, hzF⟩ := DiagramClasses.hasClassMultiplicity_unique (fun k => (hz' k).1)
    (fun k => (hz' k).2) hn (hN ⟨z, hzF⟩)
  refine (Int.self_le_toNat _).trans (Int.ofNat_le.2 ?_)
  exact Finset.single_le_sum (f := fun z => (N z).toNat) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ _)

/-- The class of a holomorphic disc has a domain without negative coefficient. -/
theorem exists_nonneg_isDomain (ha : ∀ k, IsClosed (a k)) (hb : ∀ k, IsClosed (b k))
    (hB : MeetsEveryRegion a b B) (hV : IsOpen V)
    (hBV : SymmetricProductSpace.mk '' {p : Fin d → S | ∃ k, p k ∈ B} ⊆ V)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, ∀ v : Fin d → ℂ, J s x v = Complex.I • v)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ) :
    ∃ f : S → ℤ, IsDomain a b φ f ∧ ∀ p ∈ offCurves a b, 0 ≤ f p := by
  classical
  have hoff : ∀ p ∈ offCurves a b, (∀ k, p ∉ a k) ∧ ∀ k, p ∉ b k := fun p hp => by
    simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or,
      not_exists] at hp
    exact hp
  have hex : ∀ p ∈ offCurves a b,
      ∃ n, HasClassMultiplicity SymmetricProductSpace.mk a b p φ n := fun p hp =>
    CLS.exists_hasClassMultiplicity (hoff p hp).1 (hoff p hp).2 φ
  choose f hf using hex
  refine ⟨fun p => if h : p ∈ offCurves a b then f p h else 0, fun p hp n => ?_, fun p hp => ?_⟩
  · simp only [dif_pos hp, IsClassMultiplicity]
    refine ⟨fun hn => DiagramClasses.hasClassMultiplicity_unique (hoff p hp).1 (hoff p hp).2 hn
      (hf p hp), fun hn => hn ▸ hf p hp⟩
  · simp only [dif_pos hp]
    refine hasClassMultiplicity_nonneg ha hb hB hV hBV hJ hu ?_ (hf p hp)
    simp only [mem_iUnion, mem_union, not_exists, not_or]
    exact fun k => ⟨(hoff p hp).1 k, (hoff p hp).2 k⟩

end FloerAnalysis
