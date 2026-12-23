import Canon.DerivedGeometry.CoherentSheaves
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothTests
import Canon.Lemmas.DerivedGeometry.ProperPushforward.AlmostFiniteTypeModels
import Canon.Lemmas.DerivedGeometry.ProperPushforward.FiniteHomologyTransfer
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.BasicOpen
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.ChartLocality
import Mathlib.RingTheory.Finiteness.FiniteTypeLocal

/-!
# Almost of finite type is read on a cover by charts

If the charts of a cover have algebras almost of finite type, so does every affine open: near each
prime it agrees with a member of the cover up to localisations and maps bijective on homology, and
finite generation of algebras and modules is local.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2, 3.

## Main results

* `DerivedGeometry.Prestack.isAlmostFiniteType_of_charts`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet CommDGAlgCat DirectSum

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A map bijective on homology transports the finiteness conditions of algebras almost of finite
type. -/
theorem finiteType_and_hasFiniteHomology_of_isHomologyBijective {A B : CommDGAlgCat.{u} k}
    {φ : A ⟶ B} (hφ : IsHomologyBijective φ)
    (h : Algebra.FiniteType k A.zeroHomology ∧ ∀ n, (DGModule.self A.obj).HasFiniteHomology n) :
    Algebra.FiniteType k B.zeroHomology ∧ ∀ n, (DGModule.self B.obj).HasFiniteHomology n := by
  classical
  have hsurj : ∀ (n : ℤ), ∀ y ∈ B.obj.deg n, B.obj.d y = 0 → ∃ x ∈ A.obj.deg n, A.obj.d x = 0 ∧
      ∃ c ∈ B.obj.deg (n + 1), φ.hom.toAlgHom x = y + B.obj.d c := by
    intro n y hy hdy
    obtain ⟨a, b, ha, hab⟩ := hφ.1 y hdy
    refine ⟨_, (decompose A.obj.deg a n).2, ?_, -(decompose B.obj.deg b (n + 1)).1,
      neg_mem (decompose B.obj.deg b (n + 1)).2, ?_⟩
    · rw [d_decompose, ha, decompose_zero]
      rfl
    · rw [map_neg, map_decompose, d_decompose, add_sub_cancel_right, ← sub_eq_add_neg,
        eq_sub_iff_add_eq, ← Submodule.coe_add, ← DirectSum.add_apply, ← decompose_add, hab,
        decompose_of_mem_same _ hy]
  refine ⟨finiteType_zeroHomology_of_surjective φ (fun x => ?_) h.1,
    fun n => hasFiniteHomology_self_of_surjective φ (hsurj n) (h.2 n)⟩
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨x, hx, hdx, c, hc, he⟩ := hsurj 0 y.1 y.2.1 y.2.2
  exact ⟨CommDGAlgCat.toZeroHomology A ⟨x, hx, hdx⟩,
    toZeroHomology_eq_iff.2 ⟨c, hc, eq_sub_of_add_eq' he.symm⟩⟩

/-- A localisation of an algebra of finite type is of finite type. -/
theorem finiteType_of_isLocalization_away {R S : Type*} [CommRing R] [CommRing S] [Algebra k R]
    [Algebra k S] (f : R →ₐ[k] S) (r : R)
    (hloc : letI := f.toRingHom.toAlgebra; IsLocalization.Away r S)
    [Algebra.FiniteType k R] : Algebra.FiniteType k S := by
  algebraize [f.toRingHom]
  have : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  have : Monoid.FG (Submonoid.powers r) := inferInstance
  exact Algebra.FiniteType.trans ‹_› (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers r) S)

variable [Algebra ℚ k]

/-- Inverting a cycle keeps the finiteness conditions of algebras almost of finite type. -/
theorem Localisation.finiteType_and_hasFiniteHomology {A : CommDGAlgCat.{u} k}
    (G : FreeGenerators A) (a : A.zeroCycles)
    (h : Algebra.FiniteType k A.zeroHomology ∧ ∀ n, (DGModule.self A.obj).HasFiniteHomology n) :
    Algebra.FiniteType k (Localisation.algebra a).zeroHomology ∧
      ∀ n, (DGModule.self (Localisation.algebra a).obj).HasFiniteHomology n := by
  have := h.1
  refine ⟨finiteType_of_isLocalization_away (Localisation.zeroMap a) (A.toZeroHomology a)
    (Localisation.isLocalization_zeroMap a G), fun n => DGModule.hasFiniteHomology_self ?_⟩
  have := DGModule.finite_homologyModule_of_hasFiniteHomology (h.2 n)
  exact ((Localisation.isFlatMap_incl a).2 n).finite

/-- The finiteness conditions of algebras almost of finite type are local on `H₀`. -/
theorem finiteType_and_hasFiniteHomology_of_localisations {R : CommDGAlgCat.{u} k}
    (G : FreeGenerators R) (s : Set R.zeroCycles)
    (hs : Ideal.span (R.toZeroHomology '' s) = ⊤)
    (h : ∀ a ∈ s, Algebra.FiniteType k (Localisation.algebra a).zeroHomology ∧
      ∀ n, (DGModule.self (Localisation.algebra a).obj).HasFiniteHomology n) :
    Algebra.FiniteType k R.zeroHomology ∧ ∀ n, (DGModule.self R.obj).HasFiniteHomology n := by
  classical
  refine ⟨Algebra.FiniteType.of_span_eq_top_target _ hs ?_, fun n => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    have := (h a ha).1
    let f := Localisation.zeroMap a
    algebraize [f.toRingHom]
    have : IsScalarTower k R.zeroHomology (Localisation.algebra a).zeroHomology :=
      IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
    have : IsLocalization.Away (R.toZeroHomology a) (Localisation.algebra a).zeroHomology :=
      Localisation.isLocalization_zeroMap a G
    exact Algebra.FiniteType.equiv ‹_›
      ((IsLocalization.algEquiv (Submonoid.powers (R.toZeroHomology a))
        (Localisation.algebra a).zeroHomology
        (Localization.Away (R.toZeroHomology a))).restrictScalars k)
  · obtain ⟨e, he⟩ := CommDGAlgCat.exists_zeroHomologyEquiv R
    obtain ⟨t, ht, htop⟩ := (Ideal.span_eq_top_iff_finite _).1 hs
    choose c hc hct using fun x : t => ht x.2
    have hspan : Ideal.span (Set.range fun x : t => zeroCycleClass R (c x)) = ⊤ := by
      have := congrArg (Ideal.map e.toRingHom) htop
      rw [Ideal.map_span, Ideal.map_top] at this
      rw [← this]
      congr 1
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x.1, x.2, (congrArg e (hct x).symm).trans (he _)⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, (he _).symm.trans (congrArg e (hct ⟨x, hx⟩))⟩
    refine DGModule.hasFiniteHomology_self ?_
    exact LinearMap.IsSemilinearBaseChange.finite_of_localisation
      (fun x => zeroCycleClass R (c x)) hspan
      (fun x => (Localisation.isFlatMap_incl (c x)).2 n)
      (fun x => Localisation.isLocalization_homologyZeroMap (c x))
      fun x => DGModule.finite_homologyModule_of_hasFiniteHomology ((h (c x) (hc x)).2 n)

namespace Prestack

variable {Z : Prestack k}

/-- The algebra of a chart is almost of finite type exactly when `H₀` is of finite type and the
homology finitely generated over it. -/
theorem AffineChart.isAlmostFiniteType_iff (y : AffineChart Z) :
    animatedAlgebras.IsAlmostFiniteType (Z.proj.app _ y.1.1.1) ↔
      Algebra.FiniteType k y.algebra.1.zeroHomology ∧
        ∀ n, (DGModule.self y.algebra.1.obj).HasFiniteHomology n := by
  rw [y.proj_eq]
  exact isAlmostFiniteType_toAnimated_iff _

/-- **If charts almost of finite type cover a prestack, every affine open is almost of finite
type.** -/
theorem isAlmostFiniteType_of_charts (hT : InfinityCat.IsEquivalence (toAnimated k)) {ι : Type*}
    {c : ι → AffineChart Z}
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Z.proj x) →
      ∃ i, Nonempty (Edge (c i).1.1.1 x))
    (h : ∀ i, animatedAlgebras.IsAlmostFiniteType (Z.proj.app _ (c i).1.1.1)) :
    ∀ x, IsAffineOpenPoint Z x → animatedAlgebras.IsAlmostFiniteType (Z.proj.app _ x) := by
  classical
  intro x hx
  obtain ⟨y, e, he⟩ := exists_chart_of_isAffineOpenPoint hT hx
  refine (animatedAlgebras.isAlmostFiniteType_iff_of_isInvertibleEdge (e.map Z.proj)
    (he.map _)).2 ((y.isAlmostFiniteType_iff).2 ?_)
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree y.algebra.2
  let s : Set y.algebra.1.zeroCycles := {a |
    Algebra.FiniteType k (Localisation.algebra a).zeroHomology ∧
      ∀ n, (DGModule.self (Localisation.algebra a).obj).HasFiniteHomology n}
  refine finiteType_and_hasFiniteHomology_of_localisations G s ?_ fun a ha => ha
  by_contra htop
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ htop
  have := hp.isPrime
  obtain ⟨z, f, hz, hunit⟩ := y.exists_field_point p
  obtain ⟨i, ⟨f'⟩⟩ := hcov z hz
  obtain ⟨b, a, u, w, hu, hw, φ, -, ha, -, -, -, hφ, -⟩ :=
    exists_common_basicOpen hT (exists_basicOpen hT) (c i) y hz f' f
  refine (hunit _).1 ha (hle (Ideal.subset_span ⟨a, ?_, rfl⟩))
  obtain ⟨G'⟩ := FreeGenerators.nonempty_of_isSemifree (c i).algebra.2
  have hu' := Localisation.finiteType_and_hasFiniteHomology G' b
    ((c i).isAlmostFiniteType_iff.1 (h i))
  rw [← hu] at hu'
  have hw' := finiteType_and_hasFiniteHomology_of_isHomologyBijective hφ hu'
  rw [hw] at hw'
  exact hw'

end Prestack

end DerivedGeometry

end
