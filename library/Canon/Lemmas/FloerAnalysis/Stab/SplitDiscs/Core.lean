/-
Definitions and first lemmas: discs of a split pair.
-/
import Canon.Lemmas.FloerAnalysis.Stab.SplitDiscs.Basic

/-!
# Discs of a split pair: definitions and first lemmas
-/

open Set Metric SymmetricProductSpace Filter HeegaardFloer

open scoped Manifold ContDiff Topology

namespace FloerAnalysis.Stab

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {d k : ℕ}

/-- The data of a diagram on `S` with structures `J` and of a diagram on `S'` with structures `J'`
that is split along the image of `e` and the open set `W` with the pair of new curves `A`, `B`
meeting at `c`. -/
structure IsSplitPair (e : OpenPartialHomeomorph S S') (W A B : Set S') (c : S')
    (a b : Fin d → Set S) (w : Fin k → S)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (a' b' : Fin (d + 1) → Set S') (w' : Fin k → S')
    (J' : ℝ → ∀ x : SymmetricProductSpace S' (d + 1),
      TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) x) :
    Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target
  disjoint : Disjoint e.target W
  isOpen : IsOpen W
  lower_new : A ⊆ W
  upper_new : B ⊆ W
  inter_eq : A ∩ B = {c}
  interior_eq : interior (A ∪ B) = ∅
  isPreconnected : IsPreconnected (W \ (A ∪ B))
  not_subset_compact : ∀ C ⊆ W, IsCompact C → ¬ W \ (A ∪ B) ⊆ C
  lower_source : ∀ i, a i ⊆ e.source
  upper_source : ∀ i, b i ⊆ e.source
  torus_lower : torus a' = torus (Fin.cons A fun i => e '' a i)
  torus_upper : torus b' = torus (Fin.cons B fun i => e '' b i)
  isClosed_lower : ∀ i, IsClosed (a i)
  isClosed_upper : ∀ i, IsClosed (b i)
  isClosed_lower' : ∀ i, IsClosed (a' i)
  isClosed_upper' : ∀ i, IsClosed (b' i)
  w_off : ∀ i j, w i ∉ a j ∧ w i ∉ b j
  w_off' : ∀ i j, w' i ∉ a' j ∧ w' i ∉ b' j
  w_source : ∀ i, w i ∈ e.source
  w_eq : ∀ i, w' i = e (w i)
  standard_w : ∀ i, IsStandardNear J (w i)
  standard_w' : ∀ i, IsStandardNear J' (w' i)
  isAlmostComplexPath : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J
  isAlmostComplexPath' : IsAlmostComplexPath 𝓘(ℝ, Fin (d + 1) → ℂ) J'
  exists_split : ∃ K, IsSplit e W K J' ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : SymmetricProductSpace S d,
    (∀ p ∈ points x, p ∈ e.source) → K s c x = J s x
  neck : ∀ p, p ∉ e.source →
    (∃ i, p ∈ connectedComponentIn (⋃ j, a j ∪ b j)ᶜ (w i)) ∧ IsStandardNear J p
  neck' : ∀ p, p ∉ e.target ∪ W →
    (∃ i, p ∈ connectedComponentIn (⋃ j, a' j ∪ b' j)ᶜ (w' i)) ∧ IsStandardNear J' p

/-- The data of a diagram on `S` with structures `J` and of a diagram on `S'` with structures `J'`
that is split along the image of `e` and the open set `W` with a pair of new curves `A`, `B`: the
holomorphic discs of the new pair stay in `C`, where the structures on the old factor are `J`, and
are constant when their corners are equal. -/
structure IsSplitAlong (e : OpenPartialHomeomorph S S') (W A B C : Set S')
    (a b : Fin d → Set S) (w : Fin k → S)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (a' b' : Fin (d + 1) → Set S') (w' : Fin k → S')
    (J' : ℝ → ∀ x : SymmetricProductSpace S' (d + 1),
      TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) x) :
    Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target
  disjoint : Disjoint e.target W
  isOpen : IsOpen W
  lower_new : A ⊆ W
  upper_new : B ⊆ W
  disc : ∀ p ∈ A ∩ B, ∀ q ∈ A ∩ B, ∀ f : C(closedBall (0 : ℂ) 1, S'), (∀ z, f z ∈ W) →
    IsWhitneyDisk A B p q f →
    (∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension f) z) →
      (∀ z, f z ∈ C) ∧ (p = q → ∀ z, f z = p)
  inter_subset : A ∩ B ⊆ C
  lower_source : ∀ i, a i ⊆ e.source
  upper_source : ∀ i, b i ⊆ e.source
  torus_lower : torus a' = torus (Fin.cons A fun i => e '' a i)
  torus_upper : torus b' = torus (Fin.cons B fun i => e '' b i)
  isClosed_lower : ∀ i, IsClosed (a i)
  isClosed_upper : ∀ i, IsClosed (b i)
  isClosed_lower' : ∀ i, IsClosed (a' i)
  isClosed_upper' : ∀ i, IsClosed (b' i)
  w_off : ∀ i j, w i ∉ a j ∧ w i ∉ b j
  w_off' : ∀ i j, w' i ∉ a' j ∧ w' i ∉ b' j
  w_source : ∀ i, w i ∈ e.source
  w_eq : ∀ i, w' i = e (w i)
  standard_w : ∀ i, IsStandardNear J (w i)
  standard_w' : ∀ i, IsStandardNear J' (w' i)
  isAlmostComplexPath : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J
  isAlmostComplexPath' : IsAlmostComplexPath 𝓘(ℝ, Fin (d + 1) → ℂ) J'
  exists_split : ∃ K, IsSplit e W K J' ∧ ∀ q ∈ C, ∀ s ∈ Icc (0 : ℝ) 1,
    ∀ x : SymmetricProductSpace S d, (∀ p ∈ points x, p ∈ e.source) → K s q x = J s x
  neck : ∀ p, p ∉ e.source →
    (∃ i, p ∈ connectedComponentIn (⋃ j, a j ∪ b j)ᶜ (w i)) ∧ IsStandardNear J p
  neck' : ∀ p, p ∉ e.target ∪ W →
    (∃ i, p ∈ connectedComponentIn (⋃ j, a' j ∪ b' j)ᶜ (w' i)) ∧ IsStandardNear J' p

namespace IsSplitPair

variable {e : OpenPartialHomeomorph S S'} {W A B : Set S'} {c : S'} {a b : Fin d → Set S}
  {w : Fin k → S} {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {a' b' : Fin (d + 1) → Set S'} {w' : Fin k → S'}
  {J' : ℝ → ∀ x : SymmetricProductSpace S' (d + 1),
    TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) x}
  (h : IsSplitPair e W A B c a b w J a' b' w' J')

include h

theorem mem_new : c ∈ A ∧ c ∈ B :=
  (h.inter_eq ▸ mem_singleton c : c ∈ A ∩ B)

end IsSplitPair

end FloerAnalysis.Stab
