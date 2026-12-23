import Canon.Lemmas.DerivedGeometry.SingularSupport.Devissage.Generation
import Canon.Lemmas.RingTheory.RegularLocal.SmoothOfRegular
import Canon.Lemmas.RingTheory.RegularLocal.Syzygy
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalProperties.Reduced

/-!
# Quotients smooth at a prime generate

Finitely generated modules over a regular local ring have finite projective dimension, and a
smooth point of an algebra of finite type over a field is regular. So in the dévissage of
`SingularSupport.Devissage.Generation` it suffices that the quotient through each prime be smooth
there. Over a perfect field a reduced algebra is smooth at its minimal primes, so the smooth
locus of an invariant closed subset is an invariant dense open subset.

## Main results

* `IsRegularLocalRing.exists_hasProjectiveDimensionLT`.
* `Algebra.mem_smoothLocus_of_mem_minimalPrimes`.
* `CategoryTheory.SingularSupportDevissage.prop_obj_of_finite_of_smoothLocus`.
* `CategoryTheory.SingularSupportDevissage.hom_eq_zero_of_finite_of_smoothLocus`.
-/

universe u v w

open CategoryTheory

/-- A finitely generated module whose syzygies are eventually free has finite projective
dimension. -/
theorem Module.SyzygiesFree.hasProjectiveDimensionLT {R : Type u} [CommRing R] [IsNoetherianRing R]
    (n : ℕ) (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (h : Module.SyzygiesFree R n M) : HasProjectiveDimensionLT (ModuleCat.of R M) (n + 1) := by
  induction n generalizing M with
  | zero =>
    have : Module.Free R M := h
    exact projective_iff_hasProjectiveDimensionLT_one.1
      ((IsProjective.iff_projective _).1 Module.Projective.of_free)
  | succ n ih =>
    obtain ⟨r, π, hπ⟩ := Module.Finite.exists_fin' R M
    have : Module.Finite R π.ker := .of_fg (IsNoetherian.noetherian _)
    exact ((LinearMap.shortExact_shortComplexKer hπ).hasProjectiveDimensionLT_X₃_iff n
      ((IsProjective.iff_projective _).1 Module.Projective.of_free)).2 (ih π.ker (h r π hπ))

/-- Finitely generated modules over a regular local ring have finite projective dimension. -/
theorem IsRegularLocalRing.exists_hasProjectiveDimensionLT (R : Type u) [CommRing R]
    [IsRegularLocalRing R] (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ n, HasProjectiveDimensionLT (ModuleCat.of R M) n :=
  ⟨_, (IsRegularLocalRing.syzygiesFree R M).hasProjectiveDimensionLT _ M⟩

/-- A reduced algebra of finite type over a perfect field is smooth at its minimal primes. -/
theorem Algebra.mem_smoothLocus_of_mem_minimalPrimes (k : Type u) [Field k] [PerfectField k]
    {A : Type u} [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [IsReduced A]
    (p : PrimeSpectrum A) (hp : p.asIdeal ∈ minimalPrimes A) : p ∈ Algebra.smoothLocus k A := by
  have : Ring.KrullDimLE 0 (Localization.AtPrime p.asIdeal) :=
    Ring.KrullDimLE.of_isLocalization p.asIdeal hp _
  let _ := Ring.KrullDimLE.isField_of_isReduced.toField (R := Localization.AtPrime p.asIdeal)
  exact Algebra.mem_smoothLocus_of_isRegularLocalRing k p

namespace CategoryTheory.SingularSupportDevissage

open Limits Pretriangulated

variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
  {C : Type w} [Category.{v} C] [HasZeroObject C]
  [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (ι : ModuleCat.{u} R ⥤ C) [ι.Additive] [PreservesColimitsOfShape (Discrete ℕ) ι]
  (hι : ∀ S : ShortComplex (ModuleCat.{u} R), S.ShortExact →
    ∃ δ : ι.obj S.X₃ ⟶ (ι.obj S.X₁)⟦(1 : ℤ)⟧, Triangle.mk (ι.map S.f) (ι.map S.g) δ ∈ distTriang C)

omit [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- Finite projective dimension at the image of `p` of a quotient smooth there. -/
theorem exists_hasProjectiveDimensionLT_of_mem_smoothLocus {I p : Ideal R}
    [(p.map (Ideal.Quotient.mk I)).IsPrime]
    (hs : ∀ q : PrimeSpectrum (R ⧸ I), q.asIdeal = p.map (Ideal.Quotient.mk I) →
      q ∈ Algebra.smoothLocus k (R ⧸ I))
    (M : Type u) [AddCommGroup M] [Module (R ⧸ I) M] [Module.Finite (R ⧸ I) M] :
    ∃ n, HasProjectiveDimensionLT
      (ModuleCat.of (Localization.AtPrime (p.map (Ideal.Quotient.mk I)))
        (LocalizedModule (p.map (Ideal.Quotient.mk I)).primeCompl M)) n := by
  have : Algebra.FiniteType k (R ⧸ I) :=
    .of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
  have := Algebra.isRegularLocalRing_of_mem_smoothLocus k
    (⟨p.map (Ideal.Quotient.mk I), inferInstance⟩ : PrimeSpectrum (R ⧸ I)) (hs _ rfl)
  exact IsRegularLocalRing.exists_hasProjectiveDimensionLT _ _

include k hι in
/-- Finitely generated modules are sent into a triangulated subcategory closed under countable
coproducts when every prime lies on a closed subscheme smooth there whose functions are sent
into it. -/
theorem prop_obj_of_finite_of_smoothLocus (L : ObjectProperty C) [L.IsTriangulated]
    [L.IsClosedUnderIsomorphisms] [L.IsClosedUnderColimitsOfShape (Discrete ℕ)]
    (h : ∀ p : Ideal R, p.IsPrime → ∃ I ≤ p, L (ι.obj (ModuleCat.of R (R ⧸ I))) ∧
      ∀ q : PrimeSpectrum (R ⧸ I), q.asIdeal = p.map (Ideal.Quotient.mk I) →
        q ∈ Algebra.smoothLocus k (R ⧸ I))
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    L (ι.obj (ModuleCat.of R M)) := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  refine prop_obj_of_finite ι hι L (fun p hp => ?_) M
  obtain ⟨I, hIp, hI, hs⟩ := h p hp
  exact ⟨I, hIp, hI, fun M _ _ _ => exists_hasProjectiveDimensionLT_of_mem_smoothLocus k hs M⟩

include k hι in
/-- An object receiving no shifted map from enough quotients smooth at the primes receives none
from any finitely generated module. -/
theorem hom_eq_zero_of_finite_of_smoothLocus (F : C)
    (h : ∀ p : Ideal R, p.IsPrime → ∃ I ≤ p,
      (∀ (n : ℤ) (f : ι.obj (ModuleCat.of R (R ⧸ I)) ⟶ F⟦n⟧), f = 0) ∧
      ∀ q : PrimeSpectrum (R ⧸ I), q.asIdeal = p.map (Ideal.Quotient.mk I) →
        q ∈ Algebra.smoothLocus k (R ⧸ I))
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] (n : ℤ)
    (f : ι.obj (ModuleCat.of R M) ⟶ F⟦n⟧) : f = 0 := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  refine hom_eq_zero_of_finite ι hι F (fun p hp => ?_) M n f
  obtain ⟨I, hIp, hI, hs⟩ := h p hp
  exact ⟨I, hIp, hI, fun M _ _ _ => exists_hasProjectiveDimensionLT_of_mem_smoothLocus k hs M⟩

end CategoryTheory.SingularSupportDevissage
