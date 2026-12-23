import Canon.DerivedGeometry.Etale
import Canon.Lemmas.DerivedGeometry.AnimatedDG.Conservative
import Canon.Lemmas.DerivedGeometry.DGExamples.OddCollapse
import Canon.Lemmas.DerivedGeometry.DGExamples.OddUnit
import Canon.Lemmas.DerivedGeometry.EtaleLift.BaseChangeLocal
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.DiscreteGroups
import Canon.Lemmas.StatementNotions.DerivedGeometry.DGExamples.OddSplitting
import Mathlib.Algebra.Algebra.Prod

/-!
# Checks of flat, étale and smooth maps of animated algebras

On discrete animated algebras the notions are the ones of commutative rings, so the identity is
étale, adjoining a variable is smooth and not étale, adjoining infinitely many
variables is not smooth, evaluation of a polynomial at zero is neither flat nor smooth, and a projection of a product is flat and not faithfully flat.  A map is faithfully flat exactly when it is flat
and surjective on spectra: adjoining a variable and the diagonal of two copies of the base are so,
inverting a variable is not, although it is flat and injective.  A map that is bijective on
components and not injective on the first homotopy group is not flat.  Nor is it enough to be
injective there, as the unit of an algebra with a first homotopy group shows; the identity of
that algebra is étale, so higher homotopy groups need not vanish, and an étale and faithfully flat
map out of it splits the components, so that it is not bijective on the higher homotopy groups
either.  Components alone decide neither étaleness nor smoothness.
-/

namespace DerivedGeometry.EtaleSanity

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

/-- If the base change along a faithfully flat map of rings of a module vanishes, so does the
module. -/
theorem subsingleton_of_faithfullyFlat_isSemilinearBaseChange {R S M N : Type*} [CommRing R]
    [CommRing S] {φ : R →+* S} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    [Subsingleton N] {g : M →ₛₗ[φ] N} (hφ : φ.FaithfullyFlat) (hg : g.IsSemilinearBaseChange) :
    Subsingleton M := by
  let := φ.toAlgebra
  let := Module.compHom N φ
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hb : IsBaseChange S
      ({ toFun := g, map_add' := map_add g, map_smul' := fun a x => g.map_smulₛₗ a x } :
        M →ₗ[R] N) := hg
  have : Module.FaithfullyFlat R S := hφ
  have : Subsingleton (TensorProduct R S M) := hb.equiv.injective.subsingleton
  exact Module.FaithfullyFlat.lTensor_reflects_triviality R S M

noncomputable section

open animatedAlgebras DiscreteValues

variable {k : Type u} [CommRing k]

/-- Flatness of discrete animated algebras is flatness of rings. -/
theorem isFlat_discreteEdge {A B : CommAlgCat.{u} k} (f : A ⟶ B) :
    IsFlat (discreteEdge f) ↔ f.hom.toRingHom.Flat :=
  ⟨fun h => (ringHom_discreteEdge_iff f RingHom.Flat.respectsIso).1 h.1,
    fun h => ⟨(ringHom_discreteEdge_iff f RingHom.Flat.respectsIso).2 h,
      isSemilinearBaseChange_discreteEdge f⟩⟩

/-- Being étale for discrete animated algebras is being étale for rings. -/
theorem isEtale_discreteEdge {A B : CommAlgCat.{u} k} (f : A ⟶ B) :
    IsEtale (discreteEdge f) ↔ f.hom.toRingHom.Etale :=
  ⟨fun h => (ringHom_discreteEdge_iff f RingHom.Etale.respectsIso).1 h.2,
    fun h => ⟨(isFlat_discreteEdge f).2 (RingHom.Etale.iff_flat_and_formallyUnramified.1 h).1,
      (ringHom_discreteEdge_iff f RingHom.Etale.respectsIso).2 h⟩⟩

/-- Being faithfully flat for discrete animated algebras is being so for rings. -/
theorem isFaithfullyFlat_discreteEdge {A B : CommAlgCat.{u} k} (f : A ⟶ B) :
    IsFaithfullyFlat (discreteEdge f) ↔ f.hom.toRingHom.FaithfullyFlat :=
  ⟨fun h => (ringHom_discreteEdge_iff f RingHom.FaithfullyFlat.respectsIso).1 h.2,
    fun h => ⟨(isFlat_discreteEdge f).2 h.flat,
      (ringHom_discreteEdge_iff f RingHom.FaithfullyFlat.respectsIso).2 h⟩⟩

/-- Smoothness of discrete animated algebras is smoothness of rings. -/
theorem isSmooth_discreteEdge {A B : CommAlgCat.{u} k} (f : A ⟶ B) :
    IsSmooth (discreteEdge f) ↔ f.hom.toRingHom.Smooth :=
  ⟨fun h => (ringHom_discreteEdge_iff f RingHom.Smooth.respectsIso).1 h.2,
    fun h => ⟨(isFlat_discreteEdge f).2 h.flat,
      (ringHom_discreteEdge_iff f RingHom.Smooth.respectsIso).2 h⟩⟩

/-- Finite presentation of `π₀` for discrete animated algebras is finite presentation of rings. -/
theorem isPiZeroFinitePresentation_discreteEdge {A B : CommAlgCat.{u} k} (f : A ⟶ B) :
    IsPiZeroFinitePresentation (discreteEdge f) ↔ f.hom.toRingHom.FinitePresentation :=
  ringHom_discreteEdge_iff f RingHom.finitePresentation_respectsIso

/-- The inclusion of the constants into polynomials in one variable. -/
abbrev adjoinVariable : CommAlgCat.of k k ⟶ CommAlgCat.of k (Polynomial k) :=
  CommAlgCat.ofHom (Algebra.ofId k (Polynomial k))

/-- Evaluation of polynomials at zero. -/
abbrev evalZero : CommAlgCat.of k (Polynomial k) ⟶ CommAlgCat.of k k :=
  CommAlgCat.ofHom (Polynomial.aeval 0)

/-- The identity is étale. -/
theorem isEtale_id (A : CommAlgCat.{u} k) : IsEtale (discreteEdge (𝟙 A)) :=
  (isEtale_discreteEdge _).2 (RingHom.Etale.of_bijective Function.bijective_id)

/-- Adjoining a variable is smooth. -/
theorem isSmooth_adjoinVariable : IsSmooth (discreteEdge (adjoinVariable (k := k))) := by
  have : Algebra.Smooth k (Polynomial k) := {}
  have hs : (algebraMap k (Polynomial k)).Smooth := RingHom.smooth_algebraMap.2 this
  have hs' : adjoinVariable (k := k).hom.toRingHom.Smooth := hs
  exact ⟨(isFlat_discreteEdge _).2 hs'.flat,
    (ringHom_discreteEdge_iff _ RingHom.Smooth.respectsIso).2 hs'⟩

/-- Adjoining a variable is not étale. -/
theorem not_isEtale_adjoinVariable [Nontrivial k] :
    ¬IsEtale (discreteEdge (adjoinVariable (k := k))) := fun h => by
  have he : (algebraMap k (Polynomial k)).Etale := (isEtale_discreteEdge _).1 h
  have hu : Algebra.FormallyUnramified k (Polynomial k) :=
    RingHom.formallyUnramified_algebraMap.1
      (RingHom.Etale.iff_flat_and_formallyUnramified.1 he).2.1
  have : Subsingleton Ω[Polynomial k⁄k] := hu.subsingleton_kaehlerDifferential
  have : Subsingleton (Polynomial k) :=
    (KaehlerDifferential.polynomialEquiv k).symm.injective.subsingleton
  exact not_subsingleton (Polynomial k) this

/-- Adjoining a variable is finitely presented. -/
theorem isPiZeroFinitePresentation_adjoinVariable :
    IsPiZeroFinitePresentation (discreteEdge (adjoinVariable (k := k))) :=
  (isPiZeroFinitePresentation_discreteEdge _).2
    (show (algebraMap k (Polynomial k)).FinitePresentation from
      RingHom.finitePresentation_algebraMap.2 inferInstance)

/-- Adjoining infinitely many variables is not finitely presented. -/
theorem not_isPiZeroFinitePresentation_adjoinVariables [Nontrivial k] :
    ¬IsPiZeroFinitePresentation (discreteEdge (CommAlgCat.ofHom (Algebra.ofId k
      (MvPolynomial (ULift.{u} ℕ) k)) : CommAlgCat.of k k ⟶ _)) := fun h => by
  have hp : (algebraMap k (MvPolynomial (ULift.{u} ℕ) k)).FinitePresentation :=
    (isPiZeroFinitePresentation_discreteEdge _).1 h
  have : Algebra.FiniteType k (MvPolynomial (ULift.{u} ℕ) k) :=
    @Algebra.FiniteType.of_finitePresentation _ _ _ _ _ (RingHom.finitePresentation_algebraMap.1 hp)
  obtain ⟨⟨S, hS⟩⟩ : AddMonoid.FG (ULift.{u} ℕ →₀ ℕ) := AddMonoidAlgebra.finiteType_iff_fg.1 this
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset (S.biUnion Finsupp.support)
  have hle : AddSubmonoid.closure (S : Set (ULift.{u} ℕ →₀ ℕ)) ≤
      AddMonoidHom.mker (Finsupp.applyAddHom i) := AddSubmonoid.closure_le.2 fun f hf =>
    Finsupp.notMem_support_iff.1 fun hfi => hi (Finset.mem_biUnion.2 ⟨f, hf, hfi⟩)
  have h1 := hle (hS ▸ AddSubmonoid.mem_top (Finsupp.single i 1))
  exact one_ne_zero (Finsupp.single_eq_same.symm.trans h1)

/-- Adjoining infinitely many variables is not smooth, although it is formally smooth and flat. -/
theorem not_isSmooth_adjoinVariables [Nontrivial k] :
    ¬IsSmooth (discreteEdge (CommAlgCat.ofHom (Algebra.ofId k
      (MvPolynomial (ULift.{u} ℕ) k)) : CommAlgCat.of k k ⟶ _)) := fun h =>
  not_isPiZeroFinitePresentation_adjoinVariables (k := k)
    ((isPiZeroFinitePresentation_discreteEdge _).2 ((isSmooth_discreteEdge _).1 h).finitePresentation)

/-- Evaluation at zero is not flat. -/
theorem not_isFlat_evalZero [Nontrivial k] : ¬IsFlat (discreteEdge (evalZero (k := k))) := by
  intro h
  have hf := (isFlat_discreteEdge _).1 h
  algebraize [(evalZero (k := k)).hom.toRingHom]
  have hX : IsSMulRegular (Polynomial k) (Polynomial.X : Polynomial k) :=
    fun p q hpq => Polynomial.monic_X.isRegular.left hpq
  have hr := hX.of_flat (S := CommAlgCat.of k k)
  have h0 : algebraMap (Polynomial k) (CommAlgCat.of k k) Polynomial.X = 0 :=
    Polynomial.aeval_X (0 : k)
  have h1 : (1 : CommAlgCat.of k k) = 0 := hr (by simp [h0])
  exact one_ne_zero (show (1 : k) = 0 from h1)

/-- Evaluation at zero is not smooth. -/
theorem not_isSmooth_evalZero [Nontrivial k] :
    ¬IsSmooth (discreteEdge (evalZero (k := k))) := fun h => not_isFlat_evalZero h.1

/-- The first projection of a product of two copies of the base. -/
abbrev projection : CommAlgCat.of k (k × k) ⟶ CommAlgCat.of k k :=
  CommAlgCat.ofHom (AlgHom.fst k k k)

/-- A projection of a product is flat. -/
theorem isFlat_projection : IsFlat (discreteEdge (projection (k := k))) :=
  (isFlat_discreteEdge _).2 (flat_fst k k)

/-- A projection of a product is not faithfully flat. -/
theorem not_isFaithfullyFlat_projection [Nontrivial k] :
    ¬IsFaithfullyFlat (discreteEdge (projection (k := k))) := by
  intro h
  have hi := ((isFaithfullyFlat_discreteEdge _).1 h).injective
  exact one_ne_zero (congrArg Prod.snd (@hi (0, 1) (0, 0) rfl))

/-- A map of animated algebras is faithfully flat exactly when it is flat and the map of classical
affine schemes is surjective, which is the condition for a covering of the flat topology. -/
theorem isFaithfullyFlat_iff_isFlat_and_surjective (e : (animatedAlgebras k) _⦋1⦌) :
    IsFaithfullyFlat e ↔ IsFlat e ∧ Function.Surjective (PrimeSpectrum.comap (piZeroMap e)) :=
  ⟨fun h => ⟨h.1, (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.1 h.2).2⟩,
    fun h => ⟨h.1, RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.2 ⟨h.1.1, h.2⟩⟩⟩

/-- For discrete algebras the coverings of the flat topology are the flat maps of rings that are
surjective on spectra. -/
theorem isFaithfullyFlat_discreteEdge_iff_surjective {A B : CommAlgCat.{u} k} (f : A ⟶ B) :
    IsFaithfullyFlat (discreteEdge f) ↔
      f.hom.toRingHom.Flat ∧ Function.Surjective (PrimeSpectrum.comap f.hom.toRingHom) :=
  (isFaithfullyFlat_discreteEdge f).trans RingHom.FaithfullyFlat.iff_flat_and_comap_surjective

/-- The identity is faithfully flat. -/
theorem isFaithfullyFlat_id (A : CommAlgCat.{u} k) : IsFaithfullyFlat (discreteEdge (𝟙 A)) :=
  (isFaithfullyFlat_discreteEdge _).2 (RingHom.FaithfullyFlat.of_bijective Function.bijective_id)

/-- Adjoining a variable is faithfully flat: the affine line covers the point. -/
theorem isFaithfullyFlat_adjoinVariable [Nontrivial k] :
    IsFaithfullyFlat (discreteEdge (adjoinVariable (k := k))) :=
  (isFaithfullyFlat_discreteEdge _).2 (show (algebraMap k (Polynomial k)).FaithfullyFlat from
    RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance)

/-- The diagonal of two copies of the base, which is two points over one. -/
abbrev diagonal : CommAlgCat.of k k ⟶ CommAlgCat.of k (k × k) :=
  CommAlgCat.ofHom (Algebra.ofId k (k × k))

/-- The diagonal is faithfully flat and is not bijective. -/
theorem isFaithfullyFlat_diagonal_and_not_bijective [Nontrivial k] :
    IsFaithfullyFlat (discreteEdge (diagonal (k := k))) ∧
      ¬Function.Bijective (diagonal (k := k)).hom := by
  refine ⟨(isFaithfullyFlat_discreteEdge _).2 (show (algebraMap k (k × k)).FaithfullyFlat from
    RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance), fun h => ?_⟩
  obtain ⟨x, hx⟩ := h.2 ((1, 0) : k × k)
  have h' : (x, x) = ((1, 0) : k × k) := hx
  simp only [Prod.mk.injEq] at h'
  exact one_ne_zero (h'.1.symm.trans h'.2)

/-- Inverting the variable, which is the punctured line inside the line. -/
abbrev invertVariable : CommAlgCat.of k (Polynomial k) ⟶
    CommAlgCat.of k (Localization.Away (Polynomial.X : Polynomial k)) :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom k (Polynomial k)
    (Localization.Away (Polynomial.X : Polynomial k)))

/-- Inverting the variable is flat and injective and is not faithfully flat: the origin is not
covered. -/
theorem not_isFaithfullyFlat_invertVariable [Nontrivial k] :
    IsFlat (discreteEdge (invertVariable (k := k))) ∧
      Function.Injective (invertVariable (k := k)).hom ∧
      ¬IsFaithfullyFlat (discreteEdge (invertVariable (k := k))) := by
  let L := Localization.Away (Polynomial.X : Polynomial k)
  refine ⟨(isFlat_discreteEdge _).2 (show (algebraMap (Polynomial k) L).Flat from
    RingHom.flat_algebraMap_iff.2 inferInstance), ?_, fun h => ?_⟩
  · refine IsLocalization.injective L (M := Submonoid.powers (Polynomial.X : Polynomial k)) ?_
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_iff_right.2
      fun p hp => (Polynomial.monic_X_pow n).mul_left_eq_zero_iff.1 hp
  · have hs := ((isFaithfullyFlat_discreteEdge_iff_surjective _).1 h).2
    obtain ⟨m⟩ := (inferInstance : Nonempty (PrimeSpectrum k))
    obtain ⟨q, hq⟩ := hs (PrimeSpectrum.comap (Polynomial.evalRingHom (0 : k)) m)
    have hu : IsUnit (algebraMap (Polynomial k) L Polynomial.X) :=
      IsLocalization.Away.algebraMap_isUnit _
    refine q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ?_ hu)
    have hX : (Polynomial.X : Polynomial k) ∈
        (PrimeSpectrum.comap (Polynomial.evalRingHom (0 : k)) m).asIdeal := by
      simp
    rw [← hq] at hX
    exact hX

/-- Inverting the variable is étale and not bijective: an open subscheme that is not the whole. -/
theorem isEtale_invertVariable_and_not_bijective [Nontrivial k] :
    IsEtale (discreteEdge (invertVariable (k := k))) ∧
      ¬Function.Bijective (invertVariable (k := k)).hom := by
  let L := Localization.Away (Polynomial.X : Polynomial k)
  have h : (algebraMap (Polynomial k) L).Etale :=
    RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway Polynomial.X)
  refine ⟨(isEtale_discreteEdge _).2 h, fun hb => ?_⟩
  have hu : IsUnit (algebraMap (Polynomial k) L Polynomial.X) :=
    IsLocalization.Away.algebraMap_isUnit _
  exact Polynomial.not_isUnit_X
    ((isUnit_map_iff (RingEquiv.ofBijective (algebraMap (Polynomial k) L) hb) _).1 hu)

/-- Evaluation at zero, the inclusion of the origin in the line, is not faithfully flat. -/
theorem not_isFaithfullyFlat_evalZero [Nontrivial k] :
    ¬IsFaithfullyFlat (discreteEdge (evalZero (k := k))) := fun h => not_isFlat_evalZero h.1

/-- A faithfully flat map reflects vanishing: where the homotopy group of the target vanishes,
that of the source does. -/
theorem subsingleton_homotopyGroup_source_of_isFaithfullyFlat {e : (animatedAlgebras k) _⦋1⦌}
    (h : IsFaithfullyFlat e) (n : ℕ) [Subsingleton (homotopyGroup n e (1 : Fin 2))] :
    Subsingleton (homotopyGroup n e (0 : Fin 2)) :=
  subsingleton_of_faithfullyFlat_isSemilinearBaseChange h.2 (h.1.2 n)

/-- A map can be a bijection on components and not be flat: the homotopy groups count. -/
theorem bijective_piZeroMap_and_not_isFlat :
    Function.Bijective (piZeroMap DGExamples.collapseEdge) ∧ ¬IsFlat DGExamples.collapseEdge :=
  ⟨DGExamples.bijective_piZeroMap_collapseEdge, fun h =>
    DGExamples.not_injective_homotopyGroupMap_collapseEdge
      (DGExamples.injective_of_isSemilinearBaseChange _
        DGExamples.bijective_piZeroMap_collapseEdge (h.2 1))⟩

/-- A map can be bijective on components and injective on the higher homotopy groups and not be
flat: those groups must be base changes. -/
theorem bijective_injective_and_not_isFlat :
    Function.Bijective (piZeroMap DGExamples.oddUnitEdge) ∧
      (∀ n : ℕ, Function.Injective
        (homotopyGroupMap (n + 1) DGExamples.oddUnitEdge (Fin.zero_le (1 : Fin 2)))) ∧
      ¬IsFlat DGExamples.oddUnitEdge := by
  refine ⟨DGExamples.bijective_piZeroMap_oddUnitEdge,
    DGExamples.injective_homotopyGroupMap_oddUnitEdge, fun h => ?_⟩
  have := DGExamples.subsingleton_homotopyGroup_oddUnitEdge 0
  have := DGExamples.nontrivial_homotopyGroup_oddUnitEdge
  exact not_subsingleton (homotopyGroup 1 DGExamples.oddUnitEdge (1 : Fin 2))
    (DGExamples.subsingleton_of_isSemilinearBaseChange (h.2 1))

/-- A flat map preserves coconnectivity: where the homotopy group of the source vanishes, that of
the target does. -/
theorem subsingleton_homotopyGroup_of_isFlat {e : (animatedAlgebras k) _⦋1⦌} (h : IsFlat e)
    (n : ℕ) [Subsingleton (homotopyGroup n e (0 : Fin 2))] :
    Subsingleton (homotopyGroup n e (1 : Fin 2)) :=
  DGExamples.subsingleton_of_isSemilinearBaseChange (h.2 n)

/-- A map that is bijective on all homotopy groups is étale. -/
theorem isEtale_of_bijective {A : Type} [CommRing A] {e : (animatedAlgebras A) _⦋1⦌}
    (h₀ : Function.Bijective (piZeroMap e))
    (h : ∀ n : ℕ, Function.Bijective (homotopyGroupMap n e (Fin.zero_le (1 : Fin 2)))) :
    IsEtale e :=
  ⟨⟨RingHom.Flat.of_bijective h₀,
      fun n => LinearMap.IsSemilinearBaseChange.of_bijective h₀ (h n)⟩,
    RingHom.Etale.of_bijective h₀⟩

/-- A map that is bijective on all homotopy groups is faithfully flat. -/
theorem isFaithfullyFlat_of_bijective {A : Type} [CommRing A] {e : (animatedAlgebras A) _⦋1⦌}
    (h₀ : Function.Bijective (piZeroMap e))
    (h : ∀ n : ℕ, Function.Bijective (homotopyGroupMap n e (Fin.zero_le (1 : Fin 2)))) :
    IsFaithfullyFlat e :=
  ⟨(isEtale_of_bijective h₀ h).1, RingHom.FaithfullyFlat.of_bijective h₀⟩

/-- A map between algebras that are not discrete can be faithfully flat: the identity. -/
theorem isFaithfullyFlat_oddIdentityEdge : IsFaithfullyFlat DGExamples.oddIdentityEdge :=
  isFaithfullyFlat_of_bijective DGExamples.bijective_piZeroMap_oddIdentityEdge
    DGExamples.bijective_homotopyGroupMap_oddIdentityEdge

/-- Faithful flatness of components does not suffice: the higher homotopy groups count. -/
theorem faithfullyFlat_piZeroMap_and_not_isFaithfullyFlat :
    (piZeroMap DGExamples.collapseEdge).FaithfullyFlat ∧
      ¬IsFaithfullyFlat DGExamples.collapseEdge :=
  ⟨RingHom.FaithfullyFlat.of_bijective DGExamples.bijective_piZeroMap_collapseEdge,
    fun h => bijective_piZeroMap_and_not_isFlat.2 h.1⟩

/-- A map out of an algebra with a homotopy group of degree one can be étale: the identity. -/
theorem isEtale_oddIdentityEdge : IsEtale DGExamples.oddIdentityEdge :=
  isEtale_of_bijective DGExamples.bijective_piZeroMap_oddIdentityEdge
    DGExamples.bijective_homotopyGroupMap_oddIdentityEdge

/-- Components that are étale do not suffice for an étale map. -/
theorem etale_piZeroMap_and_not_isEtale :
    (piZeroMap DGExamples.collapseEdge).Etale ∧ ¬IsEtale DGExamples.collapseEdge :=
  ⟨RingHom.Etale.of_bijective DGExamples.bijective_piZeroMap_collapseEdge,
    fun h => bijective_piZeroMap_and_not_isFlat.2 h.1⟩

/-- Components that are smooth do not suffice for a smooth map. -/
theorem smooth_piZeroMap_and_not_isSmooth :
    (piZeroMap DGExamples.collapseEdge).Smooth ∧ ¬IsSmooth DGExamples.collapseEdge :=
  ⟨RingHom.Smooth.of_bijective DGExamples.bijective_piZeroMap_collapseEdge,
    fun h => bijective_piZeroMap_and_not_isFlat.2 h.1⟩

/-- A flat map of algebras that are not discrete can change the components, and then the higher
homotopy groups change by the base change along components: here two points lie over one, each
with a homotopy group of degree one, and the map on that group is not bijective. -/
theorem exists_isFlat_and_not_bijective_homotopyGroupMap :
    ∃ e : (animatedAlgebras ℚ) _⦋1⦌, IsFlat e ∧ Nontrivial (homotopyGroup 1 e (0 : Fin 2)) ∧
      ¬Function.Surjective (piZeroMap e) ∧
        ¬Function.Bijective (homotopyGroupMap 1 e (Fin.zero_le (1 : Fin 2))) :=
  let ⟨e, he, hF, hs, hn⟩ := StatementNotions.DGExamples.exists_flat_splittingEdge
  ⟨e, he, hn, hs, fun hb =>
    StatementNotions.DGExamples.not_surjective_of_isSemilinearBaseChange hF hs (he.2 1) hb.2⟩

open CommDGAlgCat DGExamples StatementNotions.DGExamples in
/-- A map of algebras that are not discrete can be étale, and so smooth, and faithfully flat without
being bijective on the higher homotopy groups: the map of two points onto one, over an algebra with
a homotopy group of degree one, doubles that group. -/
theorem exists_isEtale_and_not_bijective_homotopyGroupMap :
    ∃ e : (animatedAlgebras ℚ) _⦋1⦌, IsEtale e ∧ IsSmooth e ∧ IsFaithfullyFlat e ∧
      ¬Function.Bijective (homotopyGroupMap 1 e (Fin.zero_le (1 : Fin 2))) := by
  let H := closedOddDual.homologyZero
  have hn : Nontrivial H := ⟨isField_homologyZero_closedOdd.exists_pair_ne⟩
  have hφ : (algebraMap H (Fin 2 → H)).Etale := RingHom.etale_algebraMap.2 inferInstance
  obtain ⟨n, f, E, F, e₀, he₀, hflat, P, -⟩ := exists_standard_model (algebraMap H (Fin 2 → H)) hφ
  have h₀ : homologyZeroMap F = e₀.toRingHom.comp (algebraMap H (Fin 2 → H)) :=
    RingHom.ext fun c => (he₀ c).symm
  have hE : (homologyZeroMap F).Etale := h₀ ▸ RingHom.Etale.respectsIso.1 _ e₀ hφ
  have hF : (homologyZeroMap F).FaithfullyFlat := h₀ ▸ RingHom.FaithfullyFlat.respectsIso.1 _ e₀
    (RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance)
  let R : {R : CommDGAlgCat.{0} ℚ // IsSemifree R} := ⟨closedOddDual, isSemifree_closedOddDual⟩
  let E' : {R : CommDGAlgCat.{0} ℚ // IsSemifree R} := ⟨E, P.isSemifree R.2⟩
  let σ : (DGAlgebra ℚ) _⦋1⦌ := (algebraEdge (R := R) (S := E') F).edge
  have hσ : simplexMap σ (Fin.zero_le (1 : Fin 2)) = F := simplexMap_algebraEdge _
  have he : IsEtale ((toAnimated ℚ).app (op ⦋1⦌) σ) :=
    (isEtale_toAnimated_iff σ).2 (by rw [hσ]; exact ⟨hflat, hE⟩)
  refine ⟨_, he, ⟨he.1, ((RingHom.etale_iff_formallyUnramified_and_smooth _).1 he.2).2⟩,
    (isFaithfullyFlat_toAnimated_iff σ).2 (by rw [hσ]; exact ⟨hF, hflat.2⟩), fun hb => ?_⟩
  have hb' := bijective_homologyModuleMap_of_homotopyGroupMap σ 1 _ hb
  rw [hσ] at hb'
  have hm : Nontrivial (closedOddDual.homologyModule ((1 : ℕ) : ℤ)) := nontrivial_homologyModule_odd
  refine not_surjective_of_isSemilinearBaseChange isField_homologyZero_closedOdd (fun hs => ?_)
    (hflat.2 ((1 : ℕ) : ℤ)) hb'.2
  obtain ⟨c, hc⟩ := hs (e₀ fun i => if i = 0 then 1 else 0)
  have h' := e₀.injective ((he₀ c).trans hc)
  exact one_ne_zero ((congrFun h' 0).symm.trans (congrFun h' 1))

end

end DerivedGeometry.EtaleSanity
