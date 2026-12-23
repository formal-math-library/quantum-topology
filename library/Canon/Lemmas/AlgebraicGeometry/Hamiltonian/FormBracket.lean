/-
Symplectic forms on the smooth locus and their Poisson brackets.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SymplecticForm
import Canon.Lemmas.RingTheory.Poisson.FormBracket
import Canon.Lemmas.RingTheory.RegularLocal.NormalDomain

/-!
# Varieties with a symplectic form

A holomorphic symplectic variety is a variety with a symplectic form on its smooth locus.  The
library describes it by its Poisson bracket.  The two are the same on a normal affine variety.

## Main definitions

* `PoissonAlgebra.SymplecticForm`: a symplectic form on the smooth locus.
* `PoissonAlgebra.SymplecticForm.IsFormOf`: the form of a Poisson bracket.

## Main results

* `PoissonAlgebra.IsHolomorphicSymplecticVariety.existsUnique_symplecticForm`: the form of a
  holomorphic symplectic variety.
* `PoissonAlgebra.SymplecticForm.existsUnique_isHolomorphicSymplecticVariety`: the bracket of a
  symplectic form on a normal variety.
-/

open KaehlerDifferential
open Localization (Away)

noncomputable section

namespace PoissonAlgebra

variable {A : Type} [CommRing A] [Algebra ℂ A]

variable (A) in
/-- A **symplectic form on the smooth locus** of an affine complex variety: over each smooth basic
open set `D(s)` an alternating, closed and perfect form on the vector fields, which restricts to the
form over each smaller one. -/
structure SymplecticForm where
  /-- The form over a smooth basic open set. -/
  form (s : A) [Algebra.Smooth ℂ (Away s)] :
    Derivation ℂ (Away s) (Away s) →ₗ[Away s] Derivation ℂ (Away s) (Away s) →ₗ[Away s] Away s
  /-- The form is alternating. -/
  self (s : A) [Algebra.Smooth ℂ (Away s)] (X) : form s X X = 0
  /-- The form is closed. -/
  closed (s : A) [Algebra.Smooth ℂ (Away s)] (X Y Z) :
    X (form s Y Z) + Y (form s Z X) + Z (form s X Y) =
      form s ⁅X, Y⁆ Z + form s ⁅Y, Z⁆ X + form s ⁅Z, X⁆ Y
  /-- The form is nondegenerate. -/
  bijective (s : A) [Algebra.Smooth ℂ (Away s)] : Function.Bijective (form s)
  /-- The form over a smaller open set is the restriction. -/
  restrict {s t : A} [Algebra.Smooth ℂ (Away s)] [Algebra.Smooth ℂ (Away t)]
    (f : Away s →ₐ[A] Away t) {X Y X' Y'} : (∀ b, X' (f b) = f (X b)) → (∀ b, Y' (f b) = f (Y b)) →
      form t X' Y' = f (form s X Y)

namespace SymplecticForm

variable (ω : SymplecticForm A)

/-- The symplectic form is that of the bracket: `ω(X, Y) = Y a` for each function `a` and its
Hamiltonian field `X = {a, ·}`. -/
def IsFormOf (P : PoissonAlgebra ℂ A) : Prop :=
  ∀ (s : A) [Algebra.Smooth ℂ (Away s)] (a : A) (X : Derivation ℂ (Away s) (Away s)),
    (∀ b, X (algebraMap A _ b) = algebraMap A _ (P.bracket a b)) →
      ∀ Y, ω.form s X Y = Y (algebraMap A _ a)

/-- Over a smooth basic open set the form comes from a Poisson bracket. -/
theorem exists_bracket (s : A) [Algebra.Smooth ℂ (Away s)] :
    ∃ P : PoissonAlgebra ℂ (Away s), ∀ a Y, ω.form s (P.hamiltonianMap a) Y = Y a :=
  (existsUnique_hamiltonianMap (ω.self s) (ω.closed s) (ω.bijective s)).exists

/-- The Poisson bracket of the form over a smooth basic open set. -/
def bracketOn (s : A) [Algebra.Smooth ℂ (Away s)] : PoissonAlgebra ℂ (Away s) :=
  (ω.exists_bracket s).choose

/-- The brackets over two smooth basic open sets agree over the smaller one. -/
theorem map_bracketOn {s t : A} [Algebra.Smooth ℂ (Away s)] [Algebra.Smooth ℂ (Away t)]
    (f : Away s →ₐ[A] Away t) (a b : Away s) :
    (ω.bracketOn t).bracket (f a) (f b) = f ((ω.bracketOn s).bracket a b) := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower A (Away s) (Away t) := .of_algebraMap_eq fun a => (f.commutes a).symm
  have : IsScalarTower ℂ (Away s) (Away t) := .of_algebraMap_eq fun a =>
    ((f.restrictScalars ℂ).commutes a).symm
  have : Algebra.FormallyEtale A (Away s) := .of_isLocalization (Submonoid.powers s)
  have : Algebra.FormallyEtale A (Away t) := .of_isLocalization (Submonoid.powers t)
  have : Algebra.FormallyEtale (Away s) (Away t) := .of_restrictScalars (R := A)
  exact algebraMap_bracket_eq (B := Away t) (fun X Y X' Y' hX hY => ω.restrict f hX hY)
    (ω.bijective t).1 (ω.exists_bracket s).choose_spec (ω.exists_bracket t).choose_spec a b

variable {ω} in
/-- A bracket is determined by its form if the functions inject into those over a smooth open
set. -/
theorem IsFormOf.unique {P P' : PoissonAlgebra ℂ A} (hP : ω.IsFormOf P) (hP' : ω.IsFormOf P')
    (s : A) [Algebra.Smooth ℂ (Away s)] (hs : Function.Injective (algebraMap A (Away s))) :
    P = P' := by
  have : Algebra.FormallyEtale A (Away s) := .of_isLocalization (Submonoid.powers s)
  have h (a b : A) : P.bracket a b = P'.bracket a b := by
    obtain ⟨X, hX⟩ := exists_extends (B := Away s) (P.hamiltonianMap a)
    obtain ⟨X', hX'⟩ := exists_extends (B := Away s) (P'.hamiltonianMap a)
    have hXX' : X = X' := (ω.bijective s).1 (LinearMap.ext fun Y =>
      (hP s a X hX Y).trans (hP' s a X' hX' Y).symm)
    exact hs ((hX b).symm.trans (congr($hXX' (algebraMap A _ b)).trans (hX' b)))
  obtain ⟨_, _, _, _⟩ := P
  obtain ⟨_, _, _, _⟩ := P'
  congr 1
  exact LinearMap.ext₂ h

section Normal

omit [Algebra ℂ A] in
/-- Functions over `D(s)` are functions over each algebra in which `s` is invertible. -/
theorem exists_algHom {B : Type*} [CommRing B] [Algebra A B] {s : A}
    (hs : IsUnit (algebraMap A B s)) : Nonempty (Away s →ₐ[A] B) := by
  refine ⟨IsLocalization.liftAlgHom (M := .powers s) (f := Algebra.ofId A B) ?_⟩
  rintro ⟨_, n, rfl⟩
  simpa using hs.pow n

variable [Algebra.FiniteType ℂ A]

/-- A prime ideal with regular local ring lies in a smooth basic open set. -/
theorem exists_smooth (p : Ideal A) [p.IsPrime] [IsRegularLocalRing (Localization.AtPrime p)] :
    ∃ s ∉ p, Algebra.Smooth ℂ (Away s) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  have : Algebra.FinitePresentation ℂ A :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, hs, hle⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
      (Algebra.mem_smoothLocus_of_isRegularLocalRing ℂ ⟨p, ‹_›⟩) Algebra.isOpen_smoothLocus
  exact ⟨s, hs, Algebra.basicOpen_subset_smoothLocus_iff_smooth.1 hle⟩

variable [IsDomain A]

/-- The brackets over two smooth basic open sets agree as rational functions. -/
theorem algebraMap_bracketOn {s t : A} [Algebra.Smooth ℂ (Away s)] [Algebra.Smooth ℂ (Away t)]
    (f : Away s →ₐ[A] FractionRing A) (g : Away t →ₐ[A] FractionRing A) (a b : A) :
    f ((ω.bracketOn s).bracket (algebraMap A _ a) (algebraMap A _ b)) =
      g ((ω.bracketOn t).bracket (algebraMap A _ a) (algebraMap A _ b)) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  have : Algebra.FinitePresentation ℂ A :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have hu : IsUnit (algebraMap A (Away (s * t)) (s * t)) := IsLocalization.Away.algebraMap_isUnit _
  have hs : IsUnit (algebraMap A (FractionRing A) s) := by
    simpa using (IsLocalization.Away.algebraMap_isUnit (S := Away s) s).map f
  have ht : IsUnit (algebraMap A (FractionRing A) t) := by
    simpa using (IsLocalization.Away.algebraMap_isUnit (S := Away t) t).map g
  have : Algebra.Smooth ℂ (Away (s * t)) := by
    refine Algebra.basicOpen_subset_smoothLocus_iff_smooth.1 (Set.Subset.trans ?_
      (Algebra.basicOpen_subset_smoothLocus_iff_smooth.2 ‹Algebra.Smooth ℂ (Away s)›))
    exact PrimeSpectrum.basicOpen_mul_le_left s t
  rw [map_mul] at hu
  obtain ⟨i⟩ := exists_algHom (isUnit_of_mul_isUnit_left hu)
  obtain ⟨j⟩ := exists_algHom (isUnit_of_mul_isUnit_right hu)
  obtain ⟨h⟩ := exists_algHom (s := s * t) (B := FractionRing A) (by rw [map_mul]; exact hs.mul ht)
  have := IsLocalization.algHom_subsingleton (S := Away s) (P := FractionRing A) (.powers s)
  have := IsLocalization.algHom_subsingleton (S := Away t) (P := FractionRing A) (.powers t)
  rw [Subsingleton.elim f (h.comp i), Subsingleton.elim g (h.comp j), AlgHom.comp_apply,
    AlgHom.comp_apply, ← map_bracketOn, ← map_bracketOn]
  simp only [AlgHom.commutes]

/-- **The Poisson bracket of a symplectic form on the smooth locus of a normal variety.**  Each
symplectic form on the smooth locus of a normal affine variety comes from exactly one Poisson
bracket on the functions, and makes the variety a holomorphic symplectic variety. -/
theorem existsUnique_isHolomorphicSymplecticVariety [IsIntegrallyClosed A] :
    ∃! P : PoissonAlgebra ℂ A, P.IsHolomorphicSymplecticVariety ∧ ω.IsFormOf P := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  -- a smooth open set that is not empty
  have : IsRegularLocalRing (Localization.AtPrime (⊥ : Ideal A)) := by
    have : IsPrincipalIdealRing (Localization.AtPrime (⊥ : Ideal A)) :=
      ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain _).out 4 0).1 (by
        rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_bot]
        infer_instance)
    infer_instance
  obtain ⟨s₀, h₀, _⟩ := exists_smooth (⊥ : Ideal A)
  have hK {s : A} (hs : s ≠ 0) : Nonempty (Away s →ₐ[A] FractionRing A) :=
    exists_algHom (IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective A _)).2 hs))
  obtain ⟨f₀⟩ := hK h₀
  have hex (a b : A) : ∃ c, algebraMap A (FractionRing A) c =
      f₀ ((ω.bracketOn s₀).bracket (algebraMap A _ a) (algebraMap A _ b)) := by
    refine IsIntegrallyClosed.exists_algebraMap_eq_of_isRegularLocalRing fun p _ _ => ?_
    obtain ⟨s, hs, _⟩ := exists_smooth p
    obtain ⟨f⟩ := hK (s := s) fun h => hs (h ▸ p.zero_mem)
    obtain ⟨⟨c, _, n, rfl⟩, hc⟩ := IsLocalization.surj (.powers s)
      ((ω.bracketOn s).bracket (algebraMap A _ a) (algebraMap A _ b))
    refine ⟨s ^ n, fun h => hs (Ideal.IsPrime.mem_of_pow_mem ‹_› n h), c, ?_⟩
    rw [ω.algebraMap_bracketOn f₀ f, ← f.commutes, ← f.commutes, ← map_mul, mul_comm, ← hc]
  choose c hc using hex
  -- the values of the bracket over the smooth open sets
  have hcs (s : A) [Algebra.Smooth ℂ (Away s)] (a b : A) : algebraMap A (Away s) (c a b) =
      (ω.bracketOn s).bracket (algebraMap A _ a) (algebraMap A _ b) := by
    obtain rfl | hs := eq_or_ne s 0
    · have : Subsingleton (Away (0 : A)) :=
        IsLocalization.subsingleton (M := .powers (0 : A)) ⟨1, pow_one 0⟩
      exact Subsingleton.elim _ _
    · obtain ⟨f⟩ := hK hs
      have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun x hx => by
        obtain ⟨⟨d, u⟩, hd⟩ := IsLocalization.surj (.powers s) x
        have hd0 : d = 0 := IsFractionRing.injective A (FractionRing A) (by
          rw [← f.commutes, ← hd, map_mul, hx, zero_mul, map_zero])
        rw [hd0, map_zero] at hd
        exact (IsLocalization.map_units (Away s) u).mul_left_eq_zero.1 hd
      exact hf (by rw [AlgHom.commutes, hc, ω.algebraMap_bracketOn f₀ f])
  have hinj : Function.Injective (algebraMap A (Away s₀)) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors h₀)
  have hsm (r : ℂ) (a : A) : algebraMap A (Away s₀) (r • a) = r • algebraMap A (Away s₀) a :=
    map_smul (IsScalarTower.toAlgHom ℂ A (Away s₀)) r a
  let P : PoissonAlgebra ℂ A :=
    { bracket := LinearMap.mk₂ ℂ c (fun a b d => hinj (by simp [hcs]))
        (fun r a b => hinj (by simp [hcs, hsm])) (fun a b d => hinj (by simp [hcs]))
        (fun r a b => hinj (by simp [hcs, hsm])),
      bracket_self := fun a => hinj (by simp [hcs, (ω.bracketOn s₀).bracket_self]),
      jacobi := fun a b d => hinj (by simpa [hcs] using (ω.bracketOn s₀).jacobi _ _ _),
      leibniz := fun a b d => hinj (by simpa [hcs] using (ω.bracketOn s₀).leibniz _ _ _) }
  have hP : ω.IsFormOf P := fun s _ a X hX Y => by
    have : Algebra.FormallyEtale A (Away s) := .of_isLocalization (Submonoid.powers s)
    rw [show X = (ω.bracketOn s).hamiltonianMap (algebraMap A _ a) from
      derivation_ext A fun b => (hX b).trans (hcs s a b)]
    exact (ω.exists_bracket s).choose_spec _ Y
  refine ⟨P, ⟨P.isHolomorphicSymplecticVariety_iff.2 ⟨inferInstance, inferInstance, fun s _ =>
    ⟨ω.form s, ⟨ω.self s, ω.closed s, ω.bijective s, hP s⟩, ?_⟩⟩, hP⟩, ?_⟩
  · rintro ω' ⟨-, -, -, h'⟩
    have : Algebra.FormallyEtale A (Away s) := .of_isLocalization (Submonoid.powers s)
    refine LinearMap.ext_on (P.span_hamiltonian (ω.bijective s) (hP s)) ?_
    rintro X ⟨a, hX⟩
    exact LinearMap.ext fun Y => (h' a X hX Y).trans (hP s a X hX Y).symm
  · exact fun P' h => h.2.unique hP s₀ hinj

end Normal

end SymplecticForm

/-- **The symplectic form of a holomorphic symplectic variety.**  The bracket comes from exactly one
symplectic form on the smooth locus. -/
theorem IsHolomorphicSymplecticVariety.existsUnique_symplecticForm {P : PoissonAlgebra ℂ A}
    (hP : P.IsHolomorphicSymplecticVariety) : ∃! ω : SymplecticForm A, ω.IsFormOf P := by
  obtain ⟨_, _, h⟩ := P.isHolomorphicSymplecticVariety_iff.1 hP
  choose ω hω huniq using h
  refine ⟨{ form := fun s hs => ω s hs, self := fun s hs => (hω s hs).1,
            closed := fun s hs => (hω s hs).2.1, bijective := fun s hs => (hω s hs).2.2.1,
            restrict := ?_ }, fun s hs => (hω s hs).2.2.2, fun ω' h' => ?_⟩
  · intro s t hs ht f X Y X' Y' hX hY
    let := f.toRingHom.toAlgebra
    have : IsScalarTower A (Away s) (Away t) := .of_algebraMap_eq fun a => (f.commutes a).symm
    have : IsScalarTower ℂ (Away s) (Away t) := .of_algebraMap_eq fun a =>
      ((f.restrictScalars ℂ).commutes a).symm
    have : Algebra.FormallyEtale A (Away s) := .of_isLocalization (Submonoid.powers s)
    have : Algebra.FormallyEtale A (Away t) := .of_isLocalization (Submonoid.powers t)
    have : Algebra.FormallyEtale (Away s) (Away t) := .of_restrictScalars (R := A)
    induction (P.span_hamiltonian (hω s hs).2.2.1 (hω s hs).2.2.2).ge (Submodule.mem_top (x := X))
      using Submodule.span_induction generalizing X' with
    | mem X hXa =>
      obtain ⟨a, hXa⟩ := hXa
      have h' (b : A) : X' (algebraMap A _ b) = algebraMap A _ (P.bracket a b) := by
        rw [← f.commutes, hX, hXa, f.commutes]
      rw [(hω t ht).2.2.2 a X' h' Y', (hω s hs).2.2.2 a X hXa Y, ← f.commutes, hY]
    | zero =>
      obtain rfl : X' = 0 := derivation_ext (Away s) fun b => (hX b).trans (map_zero f)
      simp
    | add X₁ X₂ _ _ h₁ h₂ =>
      obtain ⟨X₁', h₁'⟩ := exists_extends (B := Away t) X₁
      obtain ⟨X₂', h₂'⟩ := exists_extends (B := Away t) X₂
      obtain rfl : X' = X₁' + X₂' := derivation_ext (Away s) fun b =>
        (hX b).trans ((map_add f _ _).trans (congrArg₂ _ (h₁' b) (h₂' b)).symm)
      simp only [map_add, LinearMap.add_apply, h₁ h₁', h₂ h₂']
    | smul b X _ h =>
      obtain ⟨X₁, h₁⟩ := exists_extends (B := Away t) X
      obtain rfl : X' = f b • X₁ := derivation_ext (Away s) fun c =>
        (hX c).trans ((map_mul f _ _).trans (congrArg (f b * ·) (h₁ c)).symm)
      simp only [map_smul, LinearMap.smul_apply, h h₁, smul_eq_mul, map_mul]
  · have h (s : A) (hs : Algebra.Smooth ℂ (Away s)) : ω'.form s = ω s hs :=
      huniq s hs _ ⟨ω'.self s, ω'.closed s, ω'.bijective s, h' s⟩
    obtain ⟨form, _, _, _, _⟩ := ω'
    congr 1
    exact funext₂ h

end PoissonAlgebra
