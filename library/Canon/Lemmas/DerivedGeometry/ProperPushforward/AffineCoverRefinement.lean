import Canon.DerivedGeometry.CoherentSheaves
import Canon.Lemmas.DerivedGeometry.QCohSmall.BasicOpens
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.BasicOpen
import Canon.Lemmas.DerivedGeometry.ZariskiDescent.Localisations
import Mathlib.RingTheory.FiniteType

/-!
# Affine covers of opens

On a prestack almost of finite type over a Noetherian ring the algebra of every affine open has
Noetherian `π₀`, so the intersection of an affine open with any open is covered by finitely many
basic opens, which are affine.  So every open of such a prestack with a finite affine open cover
is covered by finitely many affine opens inside it.

## Main results

* `DerivedGeometry.Prestack.isAffineSubprestack_basicPoints`: basic opens are affine.
* `DerivedGeometry.Prestack.exists_affineCover_of_isZariskiOpen`: covers of opens.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Z : Prestack k}
  (hT : InfinityCat.IsEquivalence (toAnimated k))

include hT

/-- A basic open of an affine open is affine. -/
theorem isAffineSubprestack_basicPoints {P : Set (Z.points _⦋0⦌)}
    (hP : IsZariskiOpen (animatedAlgebras.piZero k) Z.proj P) {y : Z.points _⦋0⦌}
    {hy : y ∈ (InfinityCat.fullSubcomplex Z.points P).obj (op ⦋0⦌)}
    (hinit : IsStronglyInitial (X := (InfinityCat.fullSubcomplex Z.points P : SSet.{u + 1}))
      ⟨y, hy⟩)
    (f : pointRing (animatedAlgebras.piZero k) Z.proj y) :
    IsAffineSubprestack (basicPoints (animatedAlgebras.piZero k) Z.proj y f) := by
  obtain ⟨t, e, he, -, hu, huniv⟩ := exists_localisation_edge hT (Z.proj.app _ y) f
  obtain ⟨z, hz, hzinit⟩ := exists_isStronglyInitial_basicPoints hinit Z.2 hP f
    ⟨t, e, animatedAlgebras.isCoCartesianEdge_of_isEtale hT he,
      ⟨fun g g' h => (huniv _ (edgeMap (animatedAlgebras.piZero k) e ≫ g) (hu.map g.hom)).unique
        rfl h.symm⟩,
      hu, fun A g hg => (huniv A g hg).exists⟩
  exact ⟨⟨z, hz⟩, hzinit⟩

variable [IsNoetherianRing k]

/-- **The points with values in fields of an open are covered by finitely many affine opens
inside it.** -/
theorem exists_affineCover_of_isZariskiOpen
    (hfin : ∀ y, IsAffineOpenPoint Z y → animatedAlgebras.IsAlmostFiniteType (Z.proj.app _ y))
    (hcov : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) Z.proj)
    {V : Set (Z.points _⦋0⦌)} (hV : IsZariskiOpen (animatedAlgebras.piZero k) Z.proj V) :
    ∃ (κ : Type) (_ : Finite κ) (P : κ → Set (Z.points _⦋0⦌)),
      (∀ i, IsZariskiOpen (animatedAlgebras.piZero k) Z.proj (P i) ∧
        IsAffineSubprestack (P i) ∧ P i ⊆ V) ∧
      ∀ x ∈ V, IsField (pointRing (animatedAlgebras.piZero k) Z.proj x) → ∃ i, x ∈ P i := by
  have := animatedAlgebras.quasicategory k
  have := Z.2.innerFibration
  have : SSet.Quasicategory Z.points := SSet.quasicategory_of_innerFibration Z.proj
  obtain ⟨n, P, hP, hmem⟩ := hcov
  choose y hy using fun i => (hP i).2
  have hcover : ∀ i, ∃ (N : ℕ)
      (f : Fin (N + 1) → pointRing (animatedAlgebras.piZero k) Z.proj (y i).1),
      (∀ j, basicPoints (animatedAlgebras.piZero k) Z.proj (y i).1 (f j) ⊆ P i ∩ V) ∧
      ∀ x ∈ P i ∩ V, IsField (pointRing (animatedAlgebras.piZero k) Z.proj x) →
        ∃ j, x ∈ basicPoints (animatedAlgebras.piZero k) Z.proj (y i).1 (f j) := fun i => by
    have hft : Algebra.FiniteType k (pointRing (animatedAlgebras.piZero k) Z.proj (y i).1) :=
      (hfin _ ⟨P i, (hP i).1, (y i).2, hy i⟩).1
    have := Algebra.FiniteType.isNoetherianRing k
      (pointRing (animatedAlgebras.piZero k) Z.proj (y i).1)
    exact exists_basicPoints_cover (hy i) ((hP i).1.inter hV) Set.inter_subset_left
  choose N f hsub hfc using hcover
  refine ⟨Σ i : Fin n, Fin (N i + 1), inferInstance,
    fun s => basicPoints (animatedAlgebras.piZero k) Z.proj (y s.1).1 (f s.1 s.2),
    fun s => ⟨isZariskiOpen_basicPoints (hP s.1).1 (hy s.1) (exists_isPointLocalisation hT) _,
      isAffineSubprestack_basicPoints hT (hP s.1).1 (hy s.1) _,
      (hsub _ _).trans Set.inter_subset_right⟩, fun x hxV hx => ?_⟩
  obtain ⟨i, hi⟩ := hmem x hx
  obtain ⟨j, hj⟩ := hfc i x ⟨hi, hxV⟩ hx
  exact ⟨⟨i, j⟩, hj⟩

end DerivedGeometry.Prestack
