/-
In an admissible diagram finitely many classes avoiding the basepoints carry discs of one index.
-/
import Canon.FloerAnalysis.Diagram
import Canon.FloerAnalysis.Domain
import Canon.Lemmas.FloerAnalysis.CLS.Periodic
import Canon.Lemmas.FloerAnalysis.EN.Domain
import Canon.Lemmas.FloerAnalysis.HAT.Finiteness

/-!
# Finitely many classes carry discs

Fix a path of nearly symmetric structures and two generators of an admissible diagram.  The class
of a holomorphic disc has a domain without negative coefficient, and the domains of two classes
that avoid the basepoints differ by a periodic domain.  So if only finitely many classes with
discs have bounded coefficients, which is what the energy bound and compactness give, then only
finitely many classes of an index avoiding the basepoints carry discs at all (Ozsváth and Szabó,
Lemma 4.13).

## Main results

* `FloerAnalysis.finite_classes_with_disc_of_eq`: the finiteness for classes of given
  multiplicities at the basepoints.
* `FloerAnalysis.finite_classes_with_disc`: the finiteness for classes that avoid them.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis

/-- **Finitely many classes with discs, from admissibility.**  In an admissible diagram let the
classes of a set all have the same multiplicities at the basepoints.  Then finitely many of them
carry discs of a path of nearly symmetric structures, when finitely many of those that do have
coefficients at the marked points below any given bound. -/
theorem finite_classes_with_disc_of_eq {D : PointedDiagram} (A : NearlySymmetricData D)
    {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hJ : A.IsPath J) (hadm : D.IsAdmissible) {x y : SymmetricProductSpace D.Surface D.d}
    {P : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y → Prop}
    (hP : ∀ φ φ', P φ → P φ' → ∀ m n,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ n →
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ' n)
    (hbdd : ∀ M : ℕ, {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y |
      P φ ∧ (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x y φ).Nonempty ∧
        ∀ z ∈ A.marked, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) z φ n → n ≤ (M : ℤ)}.Finite) :
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y |
      P φ ∧ (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x y φ).Nonempty}.Finite := by
  obtain ⟨J₀, ⟨hfin, hoff, hV, -, hBV, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  have hcl : ∀ k, IsClosed ((range ∘ D.lower) k) := fun k =>
    (isCompact_range (D.lower_isSmoothEmbedding k).isEmbedding.continuous).isClosed
  have hcu : ∀ k, IsClosed ((range ∘ D.upper) k) := fun k =>
    (isCompact_range (D.upper_isSmoothEmbedding k).isEmbedding.continuous).isClosed
  have hcirc : Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper =
      ⋃ k, (range ∘ D.lower) k ∪ (range ∘ D.upper) k := by
    rw [Manifold3.circleSet, Manifold3.circleSet, iUnion_union_distrib]
    rfl
  have hmarked : ∀ z ∈ A.marked,
      z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun z hz h =>
    Set.disjoint_left.1 hoff hz (by rwa [iUnion_union_distrib])
  rw [← finite_coe_iff]
  have hdom : ∀ φ : {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y |
      P φ ∧
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x y φ).Nonempty},
      ∃ f : D.Surface → ℤ, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ.1 f ∧
        ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p := fun φ => by
    obtain ⟨-, u, hu, -⟩ := φ.2.2
    exact exists_nonneg_isDomain hcl hcu A.meetsEveryRegion hV hBV hJ.2.1 hu
  choose dom hdomf hpos using hdom
  have hwoff : ∀ m, D.w m ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun m => D.w_notMem m
  have hweq : ∀ φ φ' m, dom φ (D.w m) = dom φ' (D.w m) := fun φ φ' m =>
    (hdomf φ' _ (hwoff m) _).1 (hP _ _ φ.2.1 φ'.2.1 m _ ((hdomf φ _ (hwoff m) _).2 rfl))
  refine finite_of_nonneg_domain hfin (hcirc ▸ hoff) A.meetsEveryRegion hadm dom
    (fun φ φ' => IsDomain.isPeriodicDomain_sub hcl hcu (hdomf φ) (hdomf φ')
      (by rintro _ ⟨m, rfl⟩; exact hweq φ φ' m))
    (fun φ z hz => hpos φ z (hmarked z hz)) fun φ => ?_
  obtain ⟨M, hM⟩ := exists_natCast_bound hfin hoff φ.1
  refine Finite.of_finite_image ((hbdd M).subset ?_) Subtype.val_injective.injOn
  rintro _ ⟨φ', hφ', rfl⟩
  refine ⟨φ'.2.1, φ'.2.2, fun z hz n hn => ?_⟩
  rw [(hdomf φ' z (hmarked z hz) n).1 hn, hφ' hz]
  exact hM z hz _ ((hdomf φ z (hmarked z hz) _).2 rfl)

/-- **Finitely many classes with discs.**  In an admissible diagram, for a path of nearly symmetric
structures and two points of the symmetric product, finitely many classes of index `μ` that avoid
the basepoints carry discs, when finitely many classes with discs have coefficients at the marked
points below any given bound. -/
theorem finite_classes_with_disc {D : PointedDiagram} (A : NearlySymmetricData D)
    {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hJ : A.IsPath J) (hadm : D.IsAdmissible) {x y : SymmetricProductSpace D.Surface D.d} (μ : ℤ)
    (hbdd : ∀ M : ℕ, {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y |
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ ∧
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x y φ).Nonempty ∧
        ∀ z ∈ A.marked, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) z φ n → n ≤ (M : ℤ)}.Finite) :
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y |
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ ∧
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x y φ).Nonempty}.Finite := by
  simp only [← and_assoc] at hbdd ⊢
  refine finite_classes_with_disc_of_eq A hJ hadm
    (fun φ φ' hφ hφ' m n h => (hφ'.1 m n).2 ((hφ.1 m n).1 h)) fun M => ?_
  simpa only [and_assoc] using hbdd M

end FloerAnalysis
