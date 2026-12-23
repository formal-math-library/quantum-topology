/-
The hat differential of a nice diagram counts the index one polygons between two generators.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.HAT.Differential
import Canon.Lemmas.HeegaardFloer.BigonModuli
import Mathlib.Data.Set.Card.Arithmetic

/-!
# The differential of a nice diagram from a list of domains

When the discs of a path are counted as in a nice diagram, an odd number over all classes with
one polygon as domain and none in the other classes of index one avoiding the basepoints, a
coefficient of the hat differential is the number modulo two of these domains, counted up to
their values on the curves.  The handleslide models use this with explicit lists of domains.

## Main results

* `FloerAnalysis.eq_of_mem_unparametrizedModuli`: an orbit of discs determines the class.
* `FloerAnalysis.hatDifferential_single_apply_eq_card`: the coefficient.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis

/-- An orbit of holomorphic discs lies in the moduli space of one class. -/
theorem eq_of_mem_unparametrizedModuli {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] {J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p}
    {Tα Tβ : Set X} {x y : X} {φ ψ : WhitneyClass Tα Tβ x y}
    {O : Set C(Metric.closedBall (0 : ℂ) 1, X)}
    (hφ : O ∈ unparametrizedModuli I J Tα Tβ x y φ)
    (hψ : O ∈ unparametrizedModuli I J Tα Tβ x y ψ) : φ = ψ := by
  obtain ⟨u, ⟨-, hu, rfl, -⟩, rfl⟩ := hφ
  obtain ⟨v, ⟨-, hv, rfl, -⟩, he⟩ := hψ
  have huv : IsTranslate u v := (Set.ext_iff.1 he v).2 (IsTranslate.refl v)
  exact huv.whitneyClass_eq hu hv

variable (D : PointedDiagram)

/-- The coefficient of `y` in the differential of `x` is the number modulo two of a list `dom` of
domains of classes of index one avoiding the basepoints, when the list names, once up to the
values on the curves, every such domain that is an empty bigon or square, and nothing else, the
path counts as in a nice diagram, and the index of a class is the one of the index formula. -/
theorem hatDifferential_single_apply_eq_card
    {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    {x y : D.Generator}
    (hodd : ∀ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
        (∀ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
            (IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
              IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f) →
          Odd (⋃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
              (_ : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f),
            unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
              (torus (range ∘ D.upper)) x.1 y.1 ψ).ncard) ∧
        ((¬ ∃ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
            (IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
              IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f)) →
          moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) x.1 y.1 φ = ∅))
    (hindex : ∀ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      (∃! μ : ℤ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ) ∧
        ∀ (μ : ℤ) (f : D.Surface → ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
          IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
            (μ : ℚ) = eulerMeasure (range ∘ D.lower) (range ∘ D.upper) f +
              pointMeasure (range ∘ D.lower) (range ∘ D.upper) f x.1 +
              pointMeasure (range ∘ D.lower) (range ∘ D.upper) f y.1)
    {κ : Type*} [Fintype κ] (dom : κ → D.Surface → ℤ)
    (hdom : ∀ k, ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ (dom k) ∧
        IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
        (IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 (dom k) ∨
          IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 (dom k)))
    (hinj : ∀ k k', EqOn (dom k) (dom k') (offCurves (range ∘ D.lower) (range ∘ D.upper)) → k = k')
    (hall : ∀ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) f,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      (IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
        IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f) →
      ∃ k, EqOn f (dom k) (offCurves (range ∘ D.lower) (range ∘ D.upper))) :
    D.hatDifferential J (Finsupp.single x 1) y = (Fintype.card κ : ZMod 2) := by
  classical
  have := D.finite_generator
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ D.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ D.upper)) := D.finite_generator
  set a := range ∘ D.lower with ha
  set b := range ∘ D.upper with hb
  set M : WhitneyClass (torus a) (torus b) x.1 y.1 →
      Set (Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) := fun ψ =>
    unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus a) (torus b) x.1 y.1 ψ with hM
  set U := fun k : κ => ⋃ (ψ : WhitneyClass (torus a) (torus b) x.1 y.1)
    (_ : IsDomain a b ψ (dom k)), M ψ with hU
  have hw : ∀ m, D.w m ∈ offCurves a b := fun m => D.w_notMem m
  -- the union over one listed domain is odd
  have hUodd : ∀ k, Odd (U k).ncard := fun k => by
    obtain ⟨φ, hφ, hφw, hφμ, hpoly⟩ := hdom k
    exact (hodd φ hφw hφμ).1 _ hφ hpoly
  have hUfin : ∀ k, (U k).Finite := fun k => finite_of_ncard_ne_zero (hUodd k).pos.ne'
  -- every class with a listed domain is counted
  have hcounted : ∀ k (ψ : WhitneyClass (torus a) (torus b) x.1 y.1), IsDomain a b ψ (dom k) →
      (∀ μ, IsMaslovIndex a b ψ μ → μ = 1) ∧ IsMaslovIndex a b ψ 1 ∧ IsWFree a b D.w ψ := by
    intro k ψ hψ
    obtain ⟨φ, hφ, hφw, hφμ, -⟩ := hdom k
    obtain ⟨⟨μ, hμ, huniq⟩, hform⟩ := hindex ψ
    have hμ1 : μ = 1 := by
      have h := (hform μ _ hμ hψ).trans ((hindex φ).2 1 _ hφμ hφ).symm
      exact_mod_cast h
    refine ⟨fun ν hν => (huniq ν hν).trans hμ1, hμ1 ▸ hμ, ?_⟩
    rw [hψ.isWFree_iff hw]
    exact (hφ.isWFree_iff hw).1 hφw
  -- a counted class with a disc has a listed domain
  have hlisted : ∀ φ : WhitneyClass (torus a) (torus b) x.1 y.1,
      IsMaslovIndex a b φ 1 → IsWFree a b D.w φ → (M φ).Nonempty →
      ∃ k, IsDomain a b φ (dom k) := by
    intro φ hμ hwf ⟨O, u, hu, _⟩
    obtain ⟨f, hf, hpoly⟩ := by_contra fun h =>
      (Set.eq_empty_iff_forall_notMem.1 ((hodd φ hwf hμ).2 h)) u hu
    obtain ⟨k, hk⟩ := hall φ f hf hwf hμ hpoly
    exact ⟨k, fun p hp n => by rw [← hk hp]; exact hf p hp n⟩
  let C := {φ : WhitneyClass (torus a) (torus b) x.1 y.1 //
    IsMaslovIndex a b φ 1 ∧ ((∀ μ, IsMaslovIndex a b φ μ → μ = 1) ∧ IsWFree a b D.w φ)}
  let F : (Σ φ : C, ↥(M φ.1)) → Set C(Metric.closedBall (0 : ℂ) 1,
      SymmetricProductSpace D.Surface D.d) := fun t => t.2.1
  have hF : Function.Injective F := by
    rintro ⟨⟨φ, hφ⟩, O, hO⟩ ⟨⟨ψ, hψ⟩, O', hO'⟩ (rfl : O = O')
    obtain rfl := eq_of_mem_unparametrizedModuli hO hO'
    rfl
  have hrange : range F = ⋃ k, U k := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨⟨φ, hφ⟩, O, hO⟩, rfl⟩
      obtain ⟨k, hk⟩ := hlisted φ hφ.1 hφ.2.2 ⟨O, hO⟩
      exact mem_iUnion.2 ⟨k, mem_iUnion₂.2 ⟨φ, hk, hO⟩⟩
    · intro O hO
      obtain ⟨k, hk⟩ := mem_iUnion.1 hO
      obtain ⟨ψ, hψ, hOψ⟩ := mem_iUnion₂.1 hk
      obtain ⟨h1, h2, h3⟩ := hcounted k ψ hψ
      exact ⟨⟨⟨ψ, h2, h1, h3⟩, O, hOψ⟩, rfl⟩
  have hdisj : Pairwise (Function.onFun Disjoint U) := by
    intro k k' hkk
    refine Set.disjoint_left.2 fun O h h' => hkk ?_
    obtain ⟨ψ, hψ, hOψ⟩ := mem_iUnion₂.1 h
    obtain ⟨ψ', hψ', hOψ'⟩ := mem_iUnion₂.1 h'
    obtain rfl := eq_of_mem_unparametrizedModuli hOψ hOψ'
    exact hinj k k' (hψ.eqOn hψ')
  have hfin : (range F).Finite := hrange ▸ finite_iUnion hUfin
  have : Finite (Σ φ : C, ↥(M φ.1)) :=
    have := hfin.to_subtype
    Finite.of_injective (rangeFactorization F) (rangeFactorization_injective.2 hF)
  show hatFloerDifferential _ a b D.w D.w J (Finsupp.single x 1) y = _
  refine (HatDifferential.single_apply x y).trans
    ((HatDifferential.diskCount_eq_natCard this).trans ?_)
  have hcard : Nat.card (Σ φ : C, ↥(M φ.1)) = (range F).ncard := by
    rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hF]
  refine (congrArg Nat.cast hcard).trans ?_
  rw [hrange, ncard_iUnion_of_finite hUfin hdisj, finsum_eq_sum_of_fintype, Nat.cast_sum,
    Finset.sum_congr rfl fun k _ => ZMod.natCast_eq_one_iff_odd.2 (hUodd k), Finset.sum_const,
    nsmul_one, Finset.card_univ]

end FloerAnalysis
