import Canon.AlgebraicGeometry.Adic.BdRCrystalline
import Canon.AlgebraicGeometry.Adic.ProEtale.DeRham
import Canon.AlgebraicGeometry.Adic.Almost
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.Topology.Algebra.Module.ModuleTopology

noncomputable section

open CategoryTheory Filter Topology

universe u

inductive IsRationalFiniteEtaleComposite : {A B : TopCommRingCat.{u}} → (A ⟶ B) → Prop
  | rational {A B : TopCommRingCat.{u}} (p : Spa.RationalPresentation A) (f : A ⟶ B)
      (e : B ≃+* p.CompletedRing) (he : IsHomeomorph e)
      (hf : ∀ a, e (f.1 a) = p.toCompletedRing a) :
      IsRationalFiniteEtaleComposite f
  | finiteEtale {A B : TopCommRingCat.{u}} (f : A ⟶ B) (hf : f.1.Finite) (he : f.1.Etale)
      (ht : letI := f.1.toAlgebra; IsModuleTopology A B) :
      IsRationalFiniteEtaleComposite f
  | comp {A B D : TopCommRingCat.{u}} {f : A ⟶ B} {g : B ⟶ D} :
      IsRationalFiniteEtaleComposite f → IsRationalFiniteEtaleComposite g →
        IsRationalFiniteEtaleComposite (f ≫ g)

variable (C : Type u) [Field C] [TopologicalSpace C]

def IsRestrictedLaurentExpansion {R : Type u} [CommRing R] [TopologicalSpace R] [Algebra C R]
    {ι : Type*} (x : ι → Rˣ) (r : R) (a : (ι →₀ ℤ) → C) : Prop :=
  Tendsto a cofinite (𝓝 0) ∧ HasSum (fun m => a m • ((m.prod fun i k => x i ^ k : Rˣ) : R)) r

structure VerySmallPresentation (R : Type u) [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [CompleteSpace R] [T2Space R] [IsTateRing R] [Algebra C R] where
  dim : ℕ
  units : Finset Rˣ
  coord : Fin dim ↪ units
  isPowerBounded (u : Rˣ) (hu : u ∈ units) :
    IsPowerBounded (u : R) ∧ IsPowerBounded ((u⁻¹ : Rˣ) : R)
  exists_expansion (r : R) : ∃ a, IsRestrictedLaurentExpansion C (fun u : units => (u : Rˣ)) r a
  torus : TopCommRingCat.{u}
  [torusAlgebra : Algebra C torus]
  isTateRing_torus : IsTateRing torus
  completeSpace_torus : @CompleteSpace torus (IsTopologicalAddGroup.rightUniformSpace torus)
  torusCoord : Fin dim → torusˣ
  existsUnique_expansion (t : torus) : ∃! a, IsRestrictedLaurentExpansion C torusCoord t a
  exists_expansion_of_tendsto (a : (Fin dim →₀ ℤ) → C) (ha : Tendsto a cofinite (𝓝 0)) :
    ∃ t : torus, IsRestrictedLaurentExpansion C torusCoord t a
  toR : torus ⟶ TopCommRingCat.of R
  toR_algebraMap (c : C) : toR.1 (algebraMap C torus c) = algebraMap C R c
  toR_coord (i : Fin dim) : toR.1 (torusCoord i) = ((coord i : Rˣ) : R)
  isRationalFiniteEtaleComposite : IsRationalFiniteEtaleComposite toR

attribute [instance] VerySmallPresentation.torusAlgebra

def Derivation.adicCompletion {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (D : Derivation R S S) (J : Ideal S) :
    Derivation R (AdicCompletion J S) (AdicCompletion J S) :=
  have hD : ∀ n : ℕ, ∀ x ∈ J ^ (n + 1), D x ∈ J ^ n := by
    intro n
    induction n with
    | zero => intro x _; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ n ih =>
      intro x hx
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
      · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        refine add_mem (Ideal.mul_mem_right _ _ ha) ?_
        rw [mul_comm, pow_succ]
        exact Ideal.mul_mem_mul (ih a ha) hb
      · rw [map_add]; exact add_mem ha hb
  have hle : ∀ n : ℕ, (J ^ (n + 1) • ⊤ : Submodule S S).restrictScalars R ≤
      ((J ^ n • ⊤ : Submodule S S).restrictScalars R).comap D.toLinearMap := by
    intro n x hx
    simp only [Submodule.restrictScalars_mem, smul_eq_mul, Ideal.mul_top] at hx
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, smul_eq_mul, Ideal.mul_top]
    exact hD n x hx
  let Dn : ∀ n : ℕ, S ⧸ (J ^ (n + 1) • ⊤ : Submodule S S) →ₗ[R] S ⧸ (J ^ n • ⊤ : Submodule S S) :=
    fun n => (Submodule.Quotient.restrictScalarsEquiv R _).toLinearMap ∘ₗ
      Submodule.mapQ _ _ D.toLinearMap (hle n) ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv R _).symm.toLinearMap
  have hDn : ∀ (n : ℕ) (s : S), Dn n (Submodule.Quotient.mk s) = Submodule.Quotient.mk (D s) :=
    fun _ _ => rfl
  have hval : ∀ (x : AdicCompletion J S) (n : ℕ), ∃ s : S,
      x.val (n + 1) = Submodule.Quotient.mk s ∧ x.val n = Submodule.Quotient.mk s := by
    intro x n
    obtain ⟨s, hs⟩ := Submodule.Quotient.mk_surjective _ (x.val (n + 1))
    exact ⟨s, hs.symm, by rw [← x.property (Nat.le_succ n), ← hs]; rfl⟩
  let F : AdicCompletion J S → AdicCompletion J S := fun x =>
    ⟨fun n => Dn n (x.val (n + 1)), fun {m n} hmn => by
      obtain ⟨s, hs⟩ := Submodule.Quotient.mk_surjective _ (x.val (n + 1))
      have hm : x.val (m + 1) = Submodule.Quotient.mk s := by
        rw [← x.property (Nat.succ_le_succ hmn), ← hs]; rfl
      dsimp only
      rw [← hs, hm, hDn, hDn]
      rfl⟩
  have hF : ∀ x n, (F x).val n = Dn n (x.val (n + 1)) := fun _ _ => rfl
  { toFun := F
    map_add' := fun x y => AdicCompletion.ext fun n => map_add (Dn n) _ _
    map_smul' := fun r x => AdicCompletion.ext fun n => (Dn n).map_smul r _
    map_one_eq_zero' := AdicCompletion.ext fun n => by
      rw [LinearMap.coe_mk, AddHom.coe_mk, hF, AdicCompletion.val_one,
        AdicCompletion.val_zero_apply, ← map_one (Ideal.Quotient.mk _), ← Ideal.Quotient.mk_eq_mk,
        hDn, Derivation.map_one_eq_zero]
      rfl
    leibniz' := fun x y => AdicCompletion.ext fun n => by
      obtain ⟨a, ha1, ha⟩ := hval x n
      obtain ⟨b, hb1, hb⟩ := hval y n
      show (F (x * y)).val n = (x * F y + y * F x).val n
      rw [AdicCompletion.val_add_apply, AdicCompletion.val_mul, AdicCompletion.val_mul, hF, hF, hF,
        AdicCompletion.val_mul, ha1, hb1, ha, hb,
        show (Submodule.Quotient.mk a * Submodule.Quotient.mk b : S ⧸ (J ^ (n + 1) • ⊤ : Ideal S)) =
          Submodule.Quotient.mk (a * b) from rfl, hDn, hDn, hDn, Derivation.leibniz, smul_eq_mul,
        smul_eq_mul]
      rfl }

def Derivation.localizationAway {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (D : Derivation R S S) (s : S) :
    Derivation R (Localization.Away s) (Localization.Away s) :=
  let φ : S →+* TrivSqZeroExt (Localization.Away s) (Localization.Away s) :=
    { toFun := fun a => (algebraMap S (Localization.Away s) a, algebraMap S _ (D a))
      map_one' := by
        ext
        · exact map_one _
        · show algebraMap S (Localization.Away s) (D 1) = 0
          rw [Derivation.map_one_eq_zero, map_zero]
      map_mul' := fun a b => by
        ext
        · exact map_mul _ a b
        · show algebraMap S (Localization.Away s) (D (a * b)) =
            algebraMap S _ a • algebraMap S _ (D b) +
              MulOpposite.op (algebraMap S _ b) • algebraMap S _ (D a)
          rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
            MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul,
            mul_comm _ (algebraMap S _ b)]
      map_zero' := by
        ext
        · exact map_zero _
        · show algebraMap S (Localization.Away s) (D 0) = 0
          rw [map_zero, map_zero]
      map_add' := fun a b => by
        ext
        · exact map_add _ a b
        · show algebraMap S (Localization.Away s) (D (a + b)) =
            algebraMap S _ (D a) + algebraMap S _ (D b)
          rw [map_add, map_add] }
  have hφ : IsUnit (φ s) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    exact IsLocalization.Away.algebraMap_isUnit s
  let ψ := IsLocalization.Away.lift s hφ
  have hψ : ∀ a : S, ψ (algebraMap S _ a) = φ a := IsLocalization.Away.lift_eq s hφ
  have hfst : ∀ x, (ψ x).fst = x := fun x => by
    have := IsLocalization.ringHom_ext (Submonoid.powers s)
      (j := (TrivSqZeroExt.fstHom (Localization.Away s) (Localization.Away s)
        (Localization.Away s)).toRingHom.comp ψ) (k := RingHom.id (Localization.Away s))
      (RingHom.ext fun a => by
        simp only [RingHom.comp_apply, hψ, RingHom.id_apply]
        rfl)
    exact RingHom.congr_fun this x
  { toFun := fun x => (ψ x).snd
    map_add' := fun x y => by rw [map_add, TrivSqZeroExt.snd_add]
    map_smul' := fun r x => by
      have h1 : (φ (algebraMap R S r)).snd = 0 := by
        show algebraMap S (Localization.Away s) (D (algebraMap R S r)) = 0
        rw [Derivation.map_algebraMap, map_zero]
      have h2 : (φ (algebraMap R S r)).fst = algebraMap R (Localization.Away s) r := by
        show algebraMap S (Localization.Away s) (algebraMap R S r) = _
        rw [← IsScalarTower.algebraMap_apply]
      rw [Algebra.smul_def, map_mul, TrivSqZeroExt.snd_mul,
        IsScalarTower.algebraMap_apply R S (Localization.Away s), hψ, h1, h2, smul_zero, add_zero,
        RingHom.id_apply, smul_eq_mul, Algebra.smul_def]
    map_one_eq_zero' := by
      show (ψ 1).snd = 0
      rw [map_one, TrivSqZeroExt.snd_one]
    leibniz' := fun x y => by
      show (ψ (x * y)).snd = x • (ψ y).snd + y • (ψ x).snd
      rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, smul_eq_mul, smul_eq_mul, mul_comm (ψ x).snd y] }

variable (A₀ : Type u) [CommRing A₀] (I₀ : Ideal A₀) (ι : Type u)

def RestrictedLaurent.logDerivPoly (i : ι) :
    Derivation A₀ (AddMonoidAlgebra A₀ (ι →₀ ℤ)) (AddMonoidAlgebra A₀ (ι →₀ ℤ)) where
  toLinearMap := Finsupp.lsum A₀ (fun m => m i • AddMonoidAlgebra.lsingle (R := A₀) m) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv A₀).toLinearMap
  map_one_eq_zero' := by
    show Finsupp.lsum A₀ (fun m => m i • AddMonoidAlgebra.lsingle (R := A₀) m)
      (AddMonoidAlgebra.single 0 1 : AddMonoidAlgebra A₀ (ι →₀ ℤ)).coeff = 0
    rw [AddMonoidAlgebra.coeff_single, Finsupp.lsum_single, Finsupp.coe_zero, Pi.zero_apply,
      zero_smul, LinearMap.zero_apply]
  leibniz' a b := by
    have hs : ∀ (m : ι →₀ ℤ) (r : A₀),
        Finsupp.lsum A₀ (fun m => m i • AddMonoidAlgebra.lsingle (R := A₀) m)
          (AddMonoidAlgebra.single m r : AddMonoidAlgebra A₀ (ι →₀ ℤ)).coeff =
        m i • AddMonoidAlgebra.single m r := fun m r => by
      rw [AddMonoidAlgebra.coeff_single, Finsupp.lsum_single, LinearMap.smul_apply,
        AddMonoidAlgebra.lsingle_apply]
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      AddMonoidAlgebra.coeffLinearEquiv_apply, smul_eq_mul]
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp only [zero_mul, AddMonoidAlgebra.coeff_zero, map_zero, mul_zero, zero_add]
    | add x y hx hy =>
      simp only [add_mul, AddMonoidAlgebra.coeff_add, map_add, hx, hy, mul_add]; abel
    | single m r =>
      induction b using AddMonoidAlgebra.induction_linear with
      | zero => simp only [mul_zero, AddMonoidAlgebra.coeff_zero, map_zero, zero_mul, add_zero]
      | add x y hx hy =>
        simp only [mul_add, AddMonoidAlgebra.coeff_add, map_add, hx, hy, add_mul]; abel
      | single n s =>
        rw [AddMonoidAlgebra.single_mul_single, hs, hs, hs, mul_smul_comm, mul_smul_comm,
          AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, add_comm n m,
          mul_comm s r, ← add_smul, Finsupp.add_apply, add_comm (n i)]

abbrev RestrictedLaurent : Type u :=
  AdicCompletion (I₀.map (algebraMap A₀ (AddMonoidAlgebra A₀ (ι →₀ ℤ))))
    (AddMonoidAlgebra A₀ (ι →₀ ℤ))

abbrev RestrictedLaurent.BdR (ϖ ξ : A₀) : Type u :=
  AdicCompletion (Ideal.span {algebraMap A₀
      (Localization.Away (algebraMap A₀ (RestrictedLaurent A₀ I₀ ι) ϖ)) ξ})
    (Localization.Away (algebraMap A₀ (RestrictedLaurent A₀ I₀ ι) ϖ))

def RestrictedLaurent.logDeriv (i : ι) :
    Derivation A₀ (RestrictedLaurent A₀ I₀ ι) (RestrictedLaurent A₀ I₀ ι) :=
  Derivation.adicCompletion (RestrictedLaurent.logDerivPoly A₀ ι i) _

def RestrictedLaurent.BdR.logDeriv (ϖ ξ : A₀) (i : ι) :
    Derivation A₀ (RestrictedLaurent.BdR A₀ I₀ ι ϖ ξ) (RestrictedLaurent.BdR A₀ I₀ ι ϖ ξ) :=
  Derivation.adicCompletion
    (Derivation.localizationAway (RestrictedLaurent.logDeriv A₀ I₀ ι i) _) _

abbrev RestrictedLaurent.Thickening (ϖ ξ : A₀) {R : Type u} [CommRing R] [Algebra A₀ R] (x : ι → Rˣ)
    (π : RestrictedLaurent.BdR A₀ I₀ ι ϖ ξ →ₐ[A₀] R)
    (_hπ : ∀ i, π (algebraMap (AddMonoidAlgebra A₀ (ι →₀ ℤ)) _
      (AddMonoidAlgebra.single (Finsupp.single i 1) 1)) = x i) : Type u :=
  AdicCompletion (RingHom.ker π) (RestrictedLaurent.BdR A₀ I₀ ι ϖ ξ)

def RestrictedLaurent.Thickening.logDeriv (ϖ ξ : A₀) {R : Type u} [CommRing R] [Algebra A₀ R]
    (x : ι → Rˣ) (π : RestrictedLaurent.BdR A₀ I₀ ι ϖ ξ →ₐ[A₀] R)
    (_hπ : ∀ i, π (algebraMap (AddMonoidAlgebra A₀ (ι →₀ ℤ)) _
      (AddMonoidAlgebra.single (Finsupp.single i 1) 1)) = x i) (i : ι) :=
  Derivation.adicCompletion (RestrictedLaurent.BdR.logDeriv A₀ I₀ ι ϖ ξ i) (RingHom.ker π)

abbrev RestrictedLaurent.AlgebraicThickening (ϖ : A₀) {R : Type u} [CommRing R] [Algebra A₀ R]
    (x : ι → Rˣ)
    (π : Localization.Away (algebraMap A₀ (RestrictedLaurent A₀ (Ideal.span {ϖ}) ι) ϖ) →ₐ[A₀] R)
    (_hπ : ∀ i, π (algebraMap (AddMonoidAlgebra A₀ (ι →₀ ℤ)) _
      (AddMonoidAlgebra.single (Finsupp.single i 1) 1)) = x i) : Type u :=
  AdicCompletion (RingHom.ker π)
    (Localization.Away (algebraMap A₀ (RestrictedLaurent A₀ (Ideal.span {ϖ}) ι) ϖ))
