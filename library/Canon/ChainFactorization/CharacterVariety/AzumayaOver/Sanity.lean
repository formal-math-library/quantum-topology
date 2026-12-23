/-
Tests for algebras that are Azumaya over a set of closed points.
-/
import Canon.ChainFactorization.CharacterVariety.AzumayaOver
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Charts
import Canon.Lemmas.RingTheory.Azumaya
import Canon.Lemmas.ShortProofs.QuiverSheaf.SheafLocal
import Canon.Lemmas.StatementNotions.AzumayaFibre.Localization
import Canon.Lemmas.StatementNotions.CentreHigher.LocalCentre
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.TensorProduct.Pi

/-!
# Tests for algebras that are Azumaya over a set of closed points

For a module of finite presentation the notion is that of a sheaf of Azumaya algebras: each point
has a basic open neighbourhood over which the sections are an Azumaya algebra.  Over the whole
spectrum it is the notion of an Azumaya algebra, and on affine varieties it agrees with
`ShortProofs.AlgebraSheaf.IsAzumayaOn` for sheaves of algebras.  Where the residue fields are
algebraically closed, it says that the fibres are matrix algebras.

Matrices are Azumaya everywhere.  The product of the matrices over `R` with the functions on a closed
subset is Azumaya exactly over the open complement.  The integers modulo `2` are a matrix algebra at
every point of the spectrum of `ℤ / 4`, and not Azumaya there.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped TensorProduct

namespace AzumayaOverSanity

open FurtherTheory.QuiverAzumaya ShortProofs.AlgebraSheaf ShortProofs.QuiverSheaf

section Algebras

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- A finite free Azumaya algebra over a nontrivial ring has positive rank. -/
theorem nonempty_of_basis {L B κ : Type*} [CommRing L] [Nontrivial L] [Ring B] [Algebra L B]
    (h : IsAzumaya L B) (b : Module.Basis κ L B) : Nonempty κ := by
  by_contra hk
  rw [not_nonempty_iff] at hk
  have := b.repr.toEquiv.subsingleton
  exact one_ne_zero (α := L) (h.toFaithfulSMul.eq_of_smul_eq_smul fun _ => Subsingleton.elim _ _)

/-- Base change in two steps. -/
def cancelBaseChange (L S A : Type*) [CommRing L] [CommRing S] [Ring A]
    [Algebra R L] [Algebra R S] [Algebra L S] [IsScalarTower R L S] [Algebra R A] :
    S ⊗[L] (L ⊗[R] A) ≃ₐ[S] S ⊗[R] A :=
  AlgEquiv.symm <| AlgEquiv.ofLinearEquiv
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R L S S A).symm
    (by simp [Algebra.TensorProduct.one_def]) <|
      LinearMap.map_mul_of_map_mul_tmul (fun _ _ _ _ ↦ by simp)

/-- The Azumaya property of a stalk passes to every algebra over the local ring. -/
theorem isAzumaya_tensor (L S A : Type*) [CommRing L] [IsLocalRing L] [CommRing S] [Ring A]
    [Algebra R L] [Algebra R S] [Algebra L S] [IsScalarTower R L S] [Algebra R A]
    (h : IsAzumaya L (L ⊗[R] A)) : IsAzumaya S (S ⊗[R] A) := by
  have : Module.Free L (L ⊗[R] A) := Module.free_of_flat_of_isLocalRing
  let b := Module.finBasis L (L ⊗[R] A)
  have := nonempty_of_basis h b
  have := isAzumaya_tensor_of_isUnit b S (((isAzumaya_iff_isUnit_det b).1 h).map _)
  exact IsAzumaya.of_AlgEquiv _ _ _ (cancelBaseChange L S A)

/-- It is enough to look at the closed points. -/
theorem iff_closedPoints (U : Set (MaximalSpectrum R)) :
    Algebra.IsAzumayaOver R A U ↔ ∀ x ∈ U,
      IsAzumaya (Localization.AtPrime x.asIdeal) (Localization.AtPrime x.asIdeal ⊗[R] A) := by
  refine ⟨fun h x hx => h x hx x.toPrimeSpectrum le_rfl, fun h x hx p hp => ?_⟩
  let f : Localization.AtPrime x.asIdeal →ₐ[R] Localization.AtPrime p.asIdeal :=
    IsLocalization.liftAlgHom (M := x.asIdeal.primeCompl) (f := Algebra.ofId R _) fun s =>
      IsLocalization.map_units (M := p.asIdeal.primeCompl) _ ⟨s, fun hs => s.2 (hp hs)⟩
  let := f.toRingHom.toAlgebra
  have : IsScalarTower R (Localization.AtPrime x.asIdeal) (Localization.AtPrime p.asIdeal) :=
    IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  exact isAzumaya_tensor (Localization.AtPrime x.asIdeal) _ A (h x hx)

/-- A homomorphism from a localisation, as an algebra. -/
theorem exists_algebra (M : Submonoid R) (L S : Type*) [CommRing L] [CommRing S] [Algebra R L]
    [Algebra R S] [IsLocalization M L] (h : ∀ m ∈ M, IsUnit (algebraMap R S m)) :
    ∃ _ : Algebra L S, IsScalarTower R L S := by
  let f : L →ₐ[R] S := IsLocalization.liftAlgHom (M := M) (f := Algebra.ofId R _) fun m => h m m.2
  let := f.toRingHom.toAlgebra
  exact ⟨this, IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm⟩

/-- The determinant of the products of three basis elements tells where a free algebra is
Azumaya. -/
theorem isAzumaya_tensor_iff {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (b : Module.Basis κ R A) (S : Type*) [CommRing S] [Algebra R S] :
    IsAzumaya S (S ⊗[R] A) ↔ IsUnit (algebraMap R S (sandwichMatrix b).det) := by
  rw [isAzumaya_iff_isUnit_det (Algebra.TensorProduct.basis S b),
    sandwichMatrix_map (algebraMap R S)
      (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toRingHom
      (fun r => by simp [Algebra.TensorProduct.algebraMap_apply]) b _ (fun i => by simp),
    ← RingHom.mapMatrix_apply, ← RingHom.map_det]

/-- For a module of finite presentation, the Azumaya property of a stalk spreads to a basic open
set. -/
theorem exists_away [Module.FinitePresentation R A] (p : Ideal R) [p.IsPrime]
    (h : IsAzumaya (Localization.AtPrime p) (Localization.AtPrime p ⊗[R] A)) :
    ∃ f ∉ p, IsAzumaya (Localization.Away f) (Localization.Away f ⊗[R] A) := by
  have : Module.Free (Localization.AtPrime p) (Localization.AtPrime p ⊗[R] A) :=
    Module.free_of_flat_of_isLocalRing
  let b := Module.finBasis (Localization.AtPrime p) (Localization.AtPrime p ⊗[R] A)
  have hne := nonempty_of_basis h b
  obtain ⟨r, hr, b', -⟩ := Module.FinitePresentation.exists_basis_localizedModule_powers
    p.primeCompl (TensorProduct.mk R (Localization.AtPrime p) A 1) (Localization.AtPrime p) b
  let b₁ : Module.Basis _ (Localization.Away r) (Localization.Away r ⊗[R] A) :=
    b'.map (LocalizedModule.equivTensorProduct (.powers r) A)
  obtain ⟨_, _⟩ := exists_algebra (.powers r) (Localization.Away r) (Localization.AtPrime p)
    fun m hm => IsLocalization.map_units (M := p.primeCompl) _
      ⟨m, Submonoid.powers_le.2 hr hm⟩
  have h₁ : IsUnit (algebraMap (Localization.Away r) (Localization.AtPrime p)
      (sandwichMatrix b₁).det) :=
    (isAzumaya_tensor_iff b₁ _).1 (IsAzumaya.of_AlgEquiv _ _ _
      (cancelBaseChange (R := R) (Localization.Away r) (Localization.AtPrime p) A).symm)
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj r (sandwichMatrix b₁).det
  have ha' : a ∉ p := fun hap => by
    have h₂ := (h₁.mul ((IsLocalization.map_units (M := p.primeCompl) (Localization.AtPrime p)
      ⟨r, hr⟩).pow n))
    rw [show algebraMap R (Localization.AtPrime p) (⟨r, hr⟩ : p.primeCompl) =
      algebraMap (Localization.Away r) _ (algebraMap R _ r) from
        IsScalarTower.algebraMap_apply R (Localization.Away r) _ r, ← map_pow, ← map_mul, ha,
        ← IsScalarTower.algebraMap_apply] at h₂
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p) p a).1 h₂ hap
  refine ⟨r * a, fun h => ((‹p.IsPrime›.mem_or_mem h).elim hr ha'), ?_⟩
  have hu : IsUnit (algebraMap R (Localization.Away (r * a)) r) ∧
      IsUnit (algebraMap R (Localization.Away (r * a)) a) := by
    rw [← IsUnit.mul_iff, ← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit (r * a)
  obtain ⟨_, _⟩ := exists_algebra (.powers r) (Localization.Away r) (Localization.Away (r * a))
    fun m ⟨k, hk⟩ => by rw [← hk, map_pow]; exact hu.1.pow k
  have h₂ := hu.2
  rw [IsScalarTower.algebraMap_apply R (Localization.Away r), ← ha, map_mul] at h₂
  have := (isAzumaya_tensor_iff b₁ _).2 (isUnit_of_mul_isUnit_left h₂)
  exact IsAzumaya.of_AlgEquiv _ _ _
    (cancelBaseChange (R := R) (Localization.Away r) (Localization.Away (r * a)) A)

/-- Azumaya algebras localise. -/
theorem isAzumaya_localization (M : Submonoid R) (S : Type*) [CommRing S] [Algebra R S]
    [IsLocalization M S] [IsAzumaya R A] : IsAzumaya S (S ⊗[R] A) := by
  have : IsLocalizedModule M (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toLinearMap :=
    inferInstanceAs (IsLocalizedModule _ (TensorProduct.mk _ S _ 1))
  exact ShortProofs.QuiverSheaf.isAzumaya_of_isLocalizedModule M _
    Algebra.TensorProduct.includeRight

/-- **An Azumaya sheaf of algebras.**  For a module of finite presentation the condition says that
each point of `U` has a basic open neighbourhood over which the sections are an Azumaya algebra. -/
theorem iff_away [Module.FinitePresentation R A] (U : Set (MaximalSpectrum R)) :
    Algebra.IsAzumayaOver R A U ↔ ∀ x ∈ U, ∃ f ∉ x.asIdeal,
      IsAzumaya (Localization.Away f) (Localization.Away f ⊗[R] A) := by
  rw [iff_closedPoints]
  refine forall₂_congr fun x _ => ⟨exists_away x.asIdeal, fun ⟨f, hf, h⟩ => ?_⟩
  have hle := Submonoid.powers_le.2 (show f ∈ x.asIdeal.primeCompl from hf)
  obtain ⟨_, _⟩ := exists_algebra (.powers f) (Localization.Away f)
    (Localization.AtPrime x.asIdeal)
    fun m hm => IsLocalization.map_units (M := x.asIdeal.primeCompl) _ ⟨m, hle hm⟩
  have := IsLocalization.isLocalization_of_submonoid_le (Localization.Away f)
    (Localization.AtPrime x.asIdeal) (.powers f) x.asIdeal.primeCompl hle
  have := isAzumaya_localization (A := Localization.Away f ⊗[R] A)
    (x.asIdeal.primeCompl.map (algebraMap R (Localization.Away f))) (Localization.AtPrime x.asIdeal)
  exact IsAzumaya.of_AlgEquiv _ _ _
    (cancelBaseChange (R := R) (Localization.Away f) (Localization.AtPrime x.asIdeal) A)

/-- **On the whole spectrum** the notion is that of an Azumaya algebra. -/
theorem univ_iff [Module.FinitePresentation R A] :
    Algebra.IsAzumayaOver R A Set.univ ↔ IsAzumaya R A := by
  refine ⟨fun h => ?_, fun h => (iff_closedPoints _).2 fun x _ =>
    isAzumaya_localization x.asIdeal.primeCompl _⟩
  let s : Set R := {f | IsAzumaya (Localization.Away f) (Localization.Away f ⊗[R] A)}
  have hs : Ideal.span s = ⊤ := by
    by_contra hs
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hs
    obtain ⟨f, hf, h⟩ := (iff_away _).1 h ⟨m, hm⟩ trivial
    exact hf (hle (Ideal.subset_span h))
  have (r : s) : IsLocalizedModule (.powers r.1) (Algebra.TensorProduct.includeRight :
      A →ₐ[R] Localization.Away r.1 ⊗[R] A).toLinearMap :=
    inferInstanceAs (IsLocalizedModule _ (TensorProduct.mk _ (Localization.Away r.1) _ 1))
  exact ShortProofs.QuiverSheaf.isAzumaya_of_span s hs (fun r => Localization.Away r.1)
    (fun r => Localization.Away r.1 ⊗[R] A) (fun r => Algebra.TensorProduct.includeRight)
    fun r => r.2

/-- **The fibres are matrix algebras**: for an algebra that is finite over a subring of its centre,
the condition says, at points with algebraically closed residue field, that the fibre at every point
of `U` is a full matrix algebra. -/
theorem iff_fibre [Module.Finite R A] (hinj : Function.Injective (algebraMap R A))
    (U : Set (MaximalSpectrum R)) (hU : ∀ x ∈ U, IsAlgClosed x.asIdeal.ResidueField) :
    Algebra.IsAzumayaOver R A U ↔ ∀ x ∈ U, ∃ (n : ℕ) (_ : NeZero n), Nonempty
      ((R ⧸ x.asIdeal) ⊗[R] A ≃ₐ[R ⧸ x.asIdeal] Matrix (Fin n) (Fin n) (R ⧸ x.asIdeal)) := by
  rw [iff_closedPoints]
  refine forall₂_congr fun x hx => ?_
  have := hU x hx
  simp_rw [Ideal.nonempty_algEquiv_matrix_quotient_iff_residueField]
  refine ⟨IsAzumaya.exists_algEquiv_matrix_residueField_tensorProduct x.asIdeal A,
    fun ⟨n, _, ⟨e⟩⟩ => StatementNotions.isAzumaya_of_algEquiv_matrix
      (Algebra.TensorProduct.includeLeft_injective (S := R) hinj)
      ((IsAzumaya.residueFieldTensorAtPrimeEquiv x.asIdeal A).trans e)⟩

/-- The `R`-algebra of matrices over `R` is Azumaya everywhere. -/
theorem matrix_univ (n : ℕ) [NeZero n] :
    Algebra.IsAzumayaOver R (Matrix (Fin n) (Fin n) R) Set.univ :=
  have := Module.finitePresentation_of_projective R (Matrix (Fin n) (Fin n) R)
  univ_iff.2 (IsAzumaya.matrix R _)

/-- **The open set matters**: the product of the matrices over `R` and the functions on the closed
set of an ideal `I` is Azumaya over `U` exactly when that closed set does not meet `U`. -/
theorem matrix_prod_quotient_iff (n : ℕ) [NeZero n] (I : Ideal R) (U : Set (MaximalSpectrum R)) :
    Algebra.IsAzumayaOver R (Matrix (Fin n) (Fin n) R × (R ⧸ I)) U ↔
      ∀ x ∈ U, ¬ I ≤ x.asIdeal := by
  rw [iff_closedPoints]
  refine forall₂_congr fun x _ => ⟨fun h hI => ?_, fun hI => ?_⟩
  · obtain ⟨s, hs, r, hr⟩ := StatementNotions.CentreHigher.exists_notMem_algebraMap_mul_eq
      (p := x.asIdeal) (z := ((0, 1) : Matrix (Fin n) (Fin n) R × (R ⧸ I)))
      fun a => Prod.ext (by simp) (by simp)
    have h0 : r = 0 := by
      have := congrFun (congrFun (congrArg Prod.fst hr) 0) 0
      simpa [Matrix.algebraMap_matrix_apply] using this.symm
    have h1 : Ideal.Quotient.mk I s = 0 := by
      have := congrArg Prod.snd hr
      simpa [h0] using this
    exact hs (hI (Ideal.Quotient.eq_zero_iff_mem.1 h1))
  · obtain ⟨s, hs, hx⟩ := Set.not_subset.1 hI
    have := Algebra.TensorProduct.subsingleton_of_isUnit (Localization.AtPrime x.asIdeal) (R ⧸ I) s
      (Ideal.Quotient.eq_zero_iff_mem.2 hs)
      (IsLocalization.map_units (M := x.asIdeal.primeCompl) _ ⟨s, hx⟩)
    have h := (iff_closedPoints _).1 (matrix_univ (R := R) n) x trivial
    let e := (Algebra.TensorProduct.prodRight R (Localization.AtPrime x.asIdeal)
      (Localization.AtPrime x.asIdeal) (Matrix (Fin n) (Fin n) R) (R ⧸ I))
    exact IsAzumaya.of_AlgEquiv _ _ _ (AlgEquiv.ofBijective ((AlgHom.fst _ _ _).comp e.toAlgHom)
      ⟨fun a b hab => e.injective (Prod.ext hab (Subsingleton.elim _ _)), fun a =>
        ⟨e.symm (a, 0), by simp⟩⟩).symm

/-- The condition is about each point of `U`. -/
theorem iUnion_iff {κ : Type*} (U : κ → Set (MaximalSpectrum R)) :
    Algebra.IsAzumayaOver R A (⋃ i, U i) ↔ ∀ i, Algebra.IsAzumayaOver R A (U i) := by
  simp only [Algebra.IsAzumayaOver, Set.mem_iUnion]
  exact ⟨fun h i x hx => h x ⟨i, hx⟩, fun h x ⟨i, hx⟩ => h i x hx⟩

/-- The zero algebra is Azumaya over no point. -/
theorem eq_empty_of_subsingleton [Subsingleton A] {U : Set (MaximalSpectrum R)}
    (h : Algebra.IsAzumayaOver R A U) : U = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  have h1 := (iff_closedPoints U).1 h x hx
  have : Subsingleton (Localization.AtPrime x.asIdeal ⊗[R] A) :=
    Algebra.TensorProduct.subsingleton_of_isUnit _ A 1 (Subsingleton.elim _ _) (by simp)
  exact one_ne_zero (α := Localization.AtPrime x.asIdeal)
    (h1.toFaithfulSMul.eq_of_smul_eq_smul fun _ => Subsingleton.elim _ _)

/-- A locally free algebra need not be Azumaya: two copies of the integers are so over no point. -/
theorem int_prod_int (x : MaximalSpectrum ℤ) : ¬ Algebra.IsAzumayaOver ℤ (ℤ × ℤ) {x} := by
  rw [iff_closedPoints]
  intro h
  have := h x rfl
  obtain ⟨s, hs, r, hr⟩ := StatementNotions.CentreHigher.exists_notMem_algebraMap_mul_eq
    (p := x.asIdeal) (z := ((0, 1) : ℤ × ℤ)) fun a => Commute.all _ a
  have h1 : r = 0 := by simpa using (congrArg Prod.fst hr).symm
  have h2 : s = r := by simpa using congrArg Prod.snd hr
  exact hs (by rw [h2, h1]; exact zero_mem _)

/-- Matrices over the integers, with an extra point at the prime `2`: Azumaya over the odd primes. -/
theorem int_matrix_prod_iff (U : Set (MaximalSpectrum ℤ)) :
    Algebra.IsAzumayaOver ℤ (Matrix (Fin 2) (Fin 2) ℤ × (ℤ ⧸ Ideal.span {(2 : ℤ)})) U ↔
      ∀ x ∈ U, (2 : ℤ) ∉ x.asIdeal := by
  rw [matrix_prod_quotient_iff]
  simp only [Ideal.span_singleton_le_iff_mem]

/-- **Matrix algebras as fibres are not enough**: over `ℤ / 4` the fibre of the integers modulo `2` at
every point is the algebra of `1 × 1` matrices, and they are not Azumaya. -/
theorem zmod_four :
    (∀ x : MaximalSpectrum (ZMod 4), Nonempty ((ZMod 4 ⧸ x.asIdeal) ⊗[ZMod 4]
        (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}) ≃ₐ[ZMod 4 ⧸ x.asIdeal]
          Matrix (Fin 1) (Fin 1) (ZMod 4 ⧸ x.asIdeal))) ∧
      ¬ Algebra.IsAzumayaOver (ZMod 4) (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}) Set.univ := by
  have h2 (r : ZMod 4) (hr : r ∈ Ideal.span {(2 : ZMod 4)}) : r * r = 0 := by
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    linear_combination s ^ 2 * (by decide : (2 * 2 : ZMod 4) = 0)
  refine ⟨fun x => Matrix.nonempty_algEquiv_fin_one_of_bijective
    (Algebra.TensorProduct.bijective_algebraMap_of_surjective _ _ Ideal.Quotient.mk_surjective
      fun r hr => ?_), fun h => ?_⟩
  · have hr' := h2 r (Ideal.Quotient.eq_zero_iff_mem.1 hr)
    exact Ideal.Quotient.eq_zero_iff_mem.2 (or_self_iff.1
      (x.isMaximal.isPrime.mem_or_mem (hr' ▸ x.asIdeal.zero_mem)))
  · have := Module.finitePresentation_of_finite (ZMod 4) (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)})
    have h3 : (2 : ZMod 4) = 0 := (univ_iff.1 h).toFaithfulSMul.eq_of_smul_eq_smul
      fun a => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        rw [zero_smul]
        exact Ideal.Quotient.eq_zero_iff_mem.2
          (Ideal.mul_mem_right a _ (Ideal.mem_span_singleton_self 2))
    exact absurd h3 (by decide)

end Algebras

section Sheaves

variable {X : Scheme.{u}} {A : TopCat.Sheaf RingCat.{u} X} {ι : X.ringCatSheaf ⟶ A}

/-- The sections over a basic open set are the localised sections. -/
theorem isAzumaya_sections_iff (hc : IsCentral A ι)
    (hq : ∀ (U : X.affineOpens) (g : Γ(X, U)), InvertsOn A ι U g) (U : X.affineOpens)
    (g : Γ(X, U)) :
    letI := sectionsAlgebra A ι hc U
    letI := sectionsAlgebra A ι hc (X.basicOpen g)
    IsAzumaya Γ(X, X.basicOpen g) (A.presheaf.obj (op (X.basicOpen g))) ↔
      IsAzumaya Γ(X, X.basicOpen g) (Γ(X, X.basicOpen g) ⊗[Γ(X, U)] A.presheaf.obj (op (U : X.Opens))) := by
  let := sectionsAlgebra A ι hc U
  let := resAlgebra hc (X.basicOpen_le g)
  let := sectionsAlgebra A ι hc (X.basicOpen g)
  have := U.2.isLocalization_basicOpen g
  have := isScalarTower_res hc U.1 g
  have := isLocalizedModule_resAlgHom hc hq U g
  have hb := (isLocalizedModule_iff_isBaseChange (.powers g) Γ(X, X.basicOpen g)
    (resAlgHom hc (X.basicOpen_le g)).toLinearMap).1 this
  let e : Γ(X, X.basicOpen g) ⊗[Γ(X, U)] A.presheaf.obj (op (U : X.Opens)) ≃ₐ[Γ(X, X.basicOpen g)]
      A.presheaf.obj (op (X.basicOpen g)) :=
    AlgEquiv.ofLinearEquiv hb.equiv (by simp [Algebra.TensorProduct.one_def])
      (LinearMap.map_mul_of_map_mul_tmul fun a b c d => by
        simpa [mul_smul] using smul_comm a b _)
  exact ⟨fun h => IsAzumaya.of_AlgEquiv _ _ _ e.symm, fun h => IsAzumaya.of_AlgEquiv _ _ _ e⟩

/-- The condition depends on the localisation up to isomorphism only. -/
theorem isAzumaya_congr {R L L' A : Type*} [CommRing R] [CommRing L] [CommRing L'] [Ring A]
    [Algebra R L] [Algebra R L'] [Algebra R A] (τ : L ≃ₐ[R] L') :
    IsAzumaya L (L ⊗[R] A) → IsAzumaya L' (L' ⊗[R] A) :=
  (finite_and_isAzumaya_of_ringEquiv τ.toRingEquiv
    (Algebra.TensorProduct.congr τ (AlgEquiv.refl : A ≃ₐ[R] A)).toRingEquiv fun _ => rfl).2

/-- **The notion for sheaves.**  Let `A` be a quasi-coherent sheaf of algebras with sections of
finite presentation over an affine variety `U`.  It is an Azumaya algebra on the open subset `V` if and
only if its sections over `U` are Azumaya over the closed points of `V`. -/
theorem isAzumayaOn_iff (hc : IsCentral A ι)
    (hq : ∀ (U : X.affineOpens) (g : Γ(X, U)), InvertsOn A ι U g) (U : X.affineOpens)
    [IsJacobsonRing Γ(X, U)]
    (hA : letI := sectionsAlgebra A ι hc U
      Module.FinitePresentation Γ(X, U) (A.presheaf.obj (op (U : X.Opens))))
    (V : X.Opens) (hV : V ≤ U) :
    letI := sectionsAlgebra A ι hc U
    IsAzumayaOn A ι V ↔ Algebra.IsAzumayaOver Γ(X, U) (A.presheaf.obj (op (U : X.Opens)))
      {x | U.2.fromSpec x.toPrimeSpectrum ∈ V} := by
  let := sectionsAlgebra A ι hc U
  rw [iff_away]
  have key (g : Γ(X, U)) : letI := sectionsAlgebra A ι hc (X.basicOpen g)
      IsAzumaya Γ(X, X.basicOpen g) (A.presheaf.obj (op (X.basicOpen g))) ↔
        IsAzumaya (Localization.Away g)
          (Localization.Away g ⊗[Γ(X, U)] A.presheaf.obj (op (U : X.Opens))) := by
    have := U.2.isLocalization_basicOpen g
    let τ : Γ(X, X.basicOpen g) ≃ₐ[Γ(X, U)] Localization.Away g :=
      IsLocalization.algEquiv (.powers g) _ _
    exact (isAzumaya_sections_iff hc hq U g).trans ⟨isAzumaya_congr τ, isAzumaya_congr τ.symm⟩
  have hmem (p : PrimeSpectrum Γ(X, U)) (g : Γ(X, U)) :
      U.2.fromSpec p ∈ X.basicOpen g ↔ g ∉ p.asIdeal := by
    change p ∈ U.2.fromSpec ⁻¹ᵁ X.basicOpen g ↔ _
    rw [U.2.fromSpec_preimage_basicOpen]
    rfl
  have hUmem (p : PrimeSpectrum Γ(X, U)) : U.2.fromSpec p ∈ (U : X.Opens) :=
    U.2.range_fromSpec.subset ⟨p, rfl⟩
  constructor
  · rintro ⟨_, _, h⟩ x hx
    obtain ⟨g, hg, hxg⟩ := U.2.exists_basicOpen_le ⟨_, hx⟩ (hUmem _)
    exact ⟨g, (hmem _ g).1 hxg, (key g).1 (h ⟨_, U.2.basicOpen g⟩ hg)⟩
  · intro h
    choose f hf h using h
    refine isAzumayaOn_of_cover hc hq
      (fun i : {x : MaximalSpectrum Γ(X, U) // U.2.fromSpec x.toPrimeSpectrum ∈ V} =>
        ⟨X.basicOpen (f i.1 i.2), U.2.basicOpen _⟩) V (fun y hy => ?_)
      fun i => (key _).2 (h i.1 i.2)
    obtain ⟨p, rfl⟩ := U.2.range_fromSpec.superset (hV hy)
    obtain ⟨g, hg, hpg⟩ := U.2.exists_basicOpen_le ⟨_, hy⟩ (hUmem p)
    have hp : g ∉ p.asIdeal.jacobson := by
      rw [IsJacobsonRing.out (by infer_instance) p.isPrime.isRadical]
      exact (hmem p g).1 hpg
    simp only [Ideal.jacobson, Ideal.mem_sInf, not_forall, Set.mem_ofPred_eq] at hp
    obtain ⟨m, ⟨hpm, hm⟩, hgm⟩ := hp
    let x : MaximalSpectrum Γ(X, U) := ⟨m, hm⟩
    have hx : U.2.fromSpec x.toPrimeSpectrum ∈ V := hg ((hmem x.toPrimeSpectrum g).2 hgm)
    exact Opens.mem_iSup.2 ⟨⟨x, hx⟩, (hmem p _).2 fun h => hf x hx (hpm h)⟩

end Sheaves

end AzumayaOverSanity

end
