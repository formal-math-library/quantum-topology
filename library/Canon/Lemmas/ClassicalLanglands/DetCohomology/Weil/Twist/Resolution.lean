import Canon.Lemmas.ClassicalLanglands.DetCohomology.Lattice.Kernel
import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Kernel
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Realisation
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Twist.ChartPolynomial

/-!
# Resolutions of the Čech complexes near a prime of the base

A bundle on a chart is a finite projective module over the polynomials in the coordinate, so the
Čech complex of two such charts becomes surjective on adding a finite free module, with finite
projective kernel. Hence near every prime of the base the complexes of a line bundle and of its
twists with a bundle and with the determinant have resolutions, over every change of base
inverting one function outside the prime. This applies to every twist of a line bundle.

## Main statements

* `DetCohomology.Weil.Cover.exists_nhds_free_ker`: the local statement for two covered charts.
* `DetCohomology.Weil.Twisted.exists_nhds_res`: resolutions of the three complexes near a prime.
-/

open Module Polynomial TensorProduct
open ClassicalLanglands.DetCohomology.Lattice

universe u

noncomputable section

namespace DetCohomology.Weil

variable {R P : Type u} [CommRing R] [CommRing P] [Algebra R P]

section Cover

variable {M : Type u} [AddCommGroup M] [Module R M] [Module P M] [IsScalarTower R P M] {n : ℕ}

/-- Multiplication by a unit, linear over the base. -/
def unitEquiv (u : Pˣ) : M ≃ₗ[R] M where
  toFun x := (u : P) • x
  map_add' := smul_add _
  map_smul' c x := smul_comm _ _ x
  invFun x := ((u⁻¹ : Pˣ) : P) • x
  left_inv x := by simp [smul_smul]
  right_inv x := by simp [smul_smul]

theorem unitEquiv_zpow_apply (u : Pˣ) (N : ℕ) (x : M) :
    (unitEquiv (R := R) u ^ (N : ℤ)) x = (u : P) ^ N • x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.cast_succ, add_comm, zpow_add, zpow_one, LinearEquiv.mul_apply, ih, pow_succ', mul_smul]
    rfl

variable {u : Pˣ} {C : Chart R u} {U : Submodule C.ring M} (K : Cover C.ring U n)

/-- The polynomials in the coordinate act on the sections on a chart. -/
abbrev modulePolynomial (U : Submodule C.ring M) : Module R[X] (U.restrictScalars R) :=
  Module.compHom _ (aeval (R := R) (⟨(u : P), C.coe_mem⟩ : C.ring)).toRingHom

include K in
/-- A bundle on a chart is finite projective over the polynomials in the coordinate, and its
inclusion is a chart of the overlap. -/
theorem Cover.isChart :
    letI := modulePolynomial U
    IsScalarTower R R[X] (U.restrictScalars R) ∧ Module.Finite R[X] (U.restrictScalars R) ∧
      Module.Projective R[X] (U.restrictScalars R) ∧
      IsChart (unitEquiv (R := R) u) (U.restrictScalars R).subtype := by
  classical
  let _ := C.algebraPolynomial
  let _ := modulePolynomial U
  have htow : IsScalarTower R R[X] (U.restrictScalars R) := .of_algebraMap_smul fun c x ↦ by
    refine Subtype.ext ?_
    change ((aeval (R := R) (⟨(u : P), C.coe_mem⟩ : C.ring) (algebraMap R R[X] c) : C.ring) : P) •
      (x : M) = c • (x : M)
    rw [AlgHom.commutes, Subalgebra.coe_algebraMap, algebraMap_smul]
  obtain ⟨_, _⟩ := C.free_finite_polynomial
  obtain ⟨c, hc⟩ := K.exists_coeff
  let i : (U.restrictScalars R) →ₗ[R[X]] (Fin K.size × Fin n → C.ring) :=
    { toFun := fun x kj ↦ ⟨K.φ kj.1 kj.2 x, K.φ_mem kj.1 kj.2 x x.2⟩
      map_add' := fun x y ↦ funext fun kj ↦ Subtype.ext (map_add (K.φ kj.1 kj.2) (x : M) y)
      map_smul' := fun f x ↦ funext fun kj ↦ Subtype.ext <| by
        change K.φ kj.1 kj.2 (((aeval (R := R) (⟨(u : P), C.coe_mem⟩ : C.ring) f : C.ring) : P) •
          (x : M)) = _
        rw [map_smul]
        rfl }
  let p : (Fin K.size × Fin n → C.ring) →ₗ[R[X]] (U.restrictScalars R) :=
    { toFun := fun a ↦ ⟨∑ kj, (a kj : P) • ((c kj.1 : P) • K.e kj.1 kj.2),
        U.sum_mem fun kj _ ↦ Cover.smul_mem_of_mem (a kj).2
          (Cover.smul_mem_of_mem (c kj.1).2 (K.e_mem _ _))⟩
      map_add' := fun a b ↦ Subtype.ext <| by
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun f a ↦ Subtype.ext <| by
        change ∑ kj, ((aeval (R := R) (⟨(u : P), C.coe_mem⟩ : C.ring) f : C.ring) * a kj : P) •
            ((c kj.1 : P) • K.e kj.1 kj.2) =
          ((aeval (R := R) (⟨(u : P), C.coe_mem⟩ : C.ring) f : C.ring) : P) • ∑ kj, _
        rw [Finset.smul_sum]
        simp [mul_smul] }
  have hpi : p.comp i = LinearMap.id := LinearMap.ext fun x ↦ Subtype.ext <| by
    change ∑ kj : Fin K.size × Fin n, K.φ kj.1 kj.2 (x : M) • ((c kj.1 : P) • K.e kj.1 kj.2) = x
    conv_rhs => rw [← K.sum_smul_eq c hc (x : M)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _
  refine ⟨htow, Module.Finite.of_surjective p fun x ↦ ⟨_, LinearMap.congr_fun hpi x⟩,
    Module.Projective.of_split i p hpi, ⟨fun x ↦ ?_, Subtype.val_injective, fun m ↦ ?_⟩⟩
  · change ((aeval (R := R) (⟨(u : P), C.coe_mem⟩ : C.ring) X : C.ring) : P) • (x : M) = _
    rw [aeval_X]
    rfl
  · obtain ⟨N, hN⟩ := K.exists_pow_smul_mem C rfl m
    exact ⟨N, ⟨_, hN⟩, (unitEquiv_zpow_apply u N m).symm⟩

/-- A module that becomes free on inverting `g` is free over every algebra inverting `g`. -/
theorem free_tensor_of_isUnit (D : Type u) [AddCommGroup D] [Module R D] (g : R)
    [Module.Free (Localization (.powers g)) (LocalizedModule (.powers g) D)] (S : Type u)
    [CommRing S] [Algebra R S] (hg : IsUnit (algebraMap R S g)) : Module.Free S (S ⊗[R] D) := by
  have := free_tensor_of_isLocalization D g (Localization.Away g)
  let := (IsLocalization.Away.lift g (g := algebraMap R S) hg :
    Localization.Away g →+* S).toAlgebra
  have : IsScalarTower R (Localization.Away g) S :=
    .of_algebraMap_eq fun x ↦ (IsLocalization.Away.lift_eq g hg x).symm
  exact Module.Free.of_equiv
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R (Localization.Away g) S S D)

end Cover

section Pair

variable {M : Obj P} {n : ℕ} {Q : Charts R P} {U₀ : Submodule Q.zero.ring M.carrier}
  {U₁ : Submodule Q.infty.ring M.carrier} (K₀ : Cover Q.zero.ring U₀ n)
  (K₁ : Cover Q.infty.ring U₁ n)

include K₀ K₁ in
/-- Near every prime, a finite free module makes the Čech complex surjective with a kernel that is
free over every algebra inverting one function. -/
theorem Cover.exists_nhds_free_ker (𝔭 : Ideal R) [𝔭.IsPrime] :
    ∃ g ∉ 𝔭, ∃ (N : ℕ) (ψ : (Fin N → R) →ₗ[R] M.carrier),
      Function.Surjective ((cech (U₀.restrictScalars R) (U₁.restrictScalars R)).coprod ψ) ∧
        Module.Finite R
          (LinearMap.ker ((cech (U₀.restrictScalars R) (U₁.restrictScalars R)).coprod ψ)) ∧
        ∀ (S : Type u) [CommRing S] [Algebra R S], IsUnit (algebraMap R S g) →
          Module.Free S (S ⊗[R] LinearMap.ker
            ((cech (U₀.restrictScalars R) (U₁.restrictScalars R)).coprod ψ)) := by
  let _ := modulePolynomial U₀
  let _ := modulePolynomial U₁
  obtain ⟨_, _, _, h₀⟩ := K₀.isChart
  obtain ⟨_, _, _, h₁⟩ := K₁.isChart
  have := Q.free
  have := K₀.projective
  have h₁' : IsChart (unitEquiv (R := R) (M := M.carrier) Q.t).symm
      (U₁.restrictScalars R).subtype := h₁
  obtain ⟨N, ψ, hψ⟩ := exists_surjective_coprod h₀ h₁'
  obtain ⟨_, _⟩ := finite_projective_ker h₀ h₁' ψ hψ
  have hd : cech (U₀.restrictScalars R) (U₁.restrictScalars R) =
      (U₀.restrictScalars R).subtype.coprod (U₁.restrictScalars R).subtype :=
    LinearMap.ext fun _ ↦ rfl
  rw [hd]
  set D := LinearMap.ker
    (((U₀.restrictScalars R).subtype.coprod (U₁.restrictScalars R).subtype).coprod ψ)
  have : Module.FinitePresentation R D := Module.finitePresentation_of_projective R D
  have hp : (⟨𝔭, ‹_›⟩ : PrimeSpectrum R) ∈ Module.freeLocus R D := by
    rw [Module.freeLocus_eq_univ]
    exact Set.mem_univ _
  have : Module.Free _ _ := hp
  obtain ⟨g, hg, hfree, -⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    (M := D) (M' := LocalizedModule 𝔭.primeCompl D)
    𝔭.primeCompl (LocalizedModule.mkLinearMap 𝔭.primeCompl D) (Localization.AtPrime 𝔭)
  exact ⟨g, hg, N, ψ, hψ, ‹_›, fun S _ _ hu ↦ free_tensor_of_isUnit D g S hu⟩

end Pair

variable {r : ℕ} {Q : Charts R P} {E : Bundle Q r}

/-- **Near every prime of the base the three complexes of a line bundle have resolutions**, over
every change of base inverting a function outside the prime. -/
theorem Twisted.exists_nhds_res (L : Twisted E) (𝔭 : Ideal R) [𝔭.IsPrime] :
    ∃ g ∉ 𝔭, ∀ (S : Type u) [CommRing S] [Algebra R S], IsUnit (algebraMap R S g) →
      ∀ (P' : Type u) [CommRing P'] [Algebra S P'] [Algebra R P'] [IsScalarTower R S P']
        {Q' : Charts S P'} {h : Q.Hom S Q'} {E' : Bundle Q' r} {e : Bundle.Hom h E E'}
        {L' : Twisted E'}, Twisted.Hom e L L' →
          Nonempty (Res L'.dX) ∧ Nonempty (Res L'.dY) ∧ Nonempty (Res L'.dZ) := by
  obtain ⟨gX, hgX, NX, ψX, hψX, hfX, hX⟩ := L.cover₀.coverX.exists_nhds_free_ker L.cover₁.coverX 𝔭
  obtain ⟨gY, hgY, NY, ψY, hψY, hfY, hY⟩ := L.cover₀.coverY.exists_nhds_free_ker L.cover₁.coverY 𝔭
  obtain ⟨gZ, hgZ, NZ, ψZ, hψZ, hfZ, hZ⟩ := L.cover₀.coverZ.exists_nhds_free_ker L.cover₁.coverZ 𝔭
  refine ⟨gX * gY * gZ, ‹𝔭.IsPrime›.mul_notMem (‹𝔭.IsPrime›.mul_notMem hgX hgY) hgZ,
    fun S _ _ hu P' _ _ _ _ Q' h E' e L' m ↦ ?_⟩
  rw [map_mul, map_mul] at hu
  have := Q.free
  have := L.cover₀.coverX.projective
  have := L.cover₀.coverY.projective
  have := L.cover₀.coverZ.projective
  have := hX S (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu))
  have := hY S (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hu))
  have := hZ S (isUnit_of_mul_isUnit_right hu)
  exact ⟨nonempty_res_of_free (cech_cechMap _ _) m.isBaseChange_cochainX m.mapX.isBaseChange
      ψX hψX,
    nonempty_res_of_free (cech_cechMap _ _) m.isBaseChange_cochainY m.mapY.isBaseChange ψY hψY,
    nonempty_res_of_free (cech_cechMap _ _) m.isBaseChange_cochainZ m.mapZ.isBaseChange ψZ hψZ⟩

/-- Near every prime of the base the three complexes have resolutions after localisation. -/
theorem Twisted.exists_res_localization (L : Twisted E) (𝔭 : Ideal R) [𝔭.IsPrime] :
    ∃ g ∉ 𝔭, Nonempty (Res (L.baseChange (Localization.Away g)).dX) ∧
      Nonempty (Res (L.baseChange (Localization.Away g)).dY) ∧
        Nonempty (Res (L.baseChange (Localization.Away g)).dZ) := by
  obtain ⟨g, hg, hres⟩ := L.exists_nhds_res 𝔭
  exact ⟨g, hg, hres _ (IsLocalization.Away.algebraMap_isUnit g) _ (L.baseChangeHom _)⟩

end DetCohomology.Weil
