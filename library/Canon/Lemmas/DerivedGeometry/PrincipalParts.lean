import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Operators

/-!
# Differential operators through principal parts

Grothendieck defines a differential operator of order at most `n` between `A`-modules as a map
which factors, linearly over `A`, through the module of principal parts of order `n`. The file
`Canon.DerivedGeometry.DifferentialOperator` uses the criterion with commutators. The two agree.
For operators on `A` itself this is `SmoothCrystals.operatorEquiv`.
-/

noncomputable section

namespace DerivedGeometry

open TensorProduct SmoothCrystals

variable (k A : Type*) [CommRing k] [CommRing A] [Algebra k A]

/-- The ring of principal parts of order `n`, an `A`-algebra through the second factor of
`A ⊗ A`: `a ↦ 1 ⊗ a`. -/
def SecondPrincipalParts (n : ℕ) : Type _ :=
  PrincipalParts k A n

instance (n : ℕ) : CommRing (SecondPrincipalParts k A n) :=
  inferInstanceAs (CommRing (PrincipalParts k A n))

instance (n : ℕ) : Algebra A (SecondPrincipalParts k A n) :=
  (PrincipalParts.incl k A n).toRingHom.toAlgebra

variable (M : Type*) [AddCommGroup M] [Module A M]

/-- The module of principal parts of order `n` of an `A`-module `M`: the tensor product over `A` of
the principal parts with `M`, formed with the second structure of an `A`-module on the principal
parts. It is an `A`-module through the first structure.

See more: Grothendieck, EGA IV 16.7.2 -/
def ModulePrincipalParts (n : ℕ) : Type _ :=
  SecondPrincipalParts k A n ⊗[A] M

namespace ModulePrincipalParts

variable (n : ℕ)

instance : AddCommGroup (ModulePrincipalParts k A M n) :=
  inferInstanceAs (AddCommGroup (SecondPrincipalParts k A n ⊗[A] M))

instance : Module (PrincipalParts k A n) (ModulePrincipalParts k A M n) :=
  inferInstanceAs (Module (SecondPrincipalParts k A n) (SecondPrincipalParts k A n ⊗[A] M))

instance : Module A (ModulePrincipalParts k A M n) :=
  Module.compHom _ (algebraMap A (PrincipalParts k A n))

variable {M}

/-- The principal part `1 ⊗ m` of order `n` of an element of an `A`-module. -/
def principalPart (m : M) : ModulePrincipalParts k A M n :=
  (1 : SecondPrincipalParts k A n) ⊗ₜ[A] m

variable {k A n}

/-- The tensor `s ⊗ m` as a linear map in the principal part `s`. -/
def tmulRight (m : M) : PrincipalParts k A n →ₗ[A] ModulePrincipalParts k A M n where
  toFun s := (s : SecondPrincipalParts k A n) ⊗ₜ[A] m
  map_add' s t := TensorProduct.add_tmul _ _ _
  map_smul' a s := by
    rw [Algebra.smul_def]
    rfl

theorem tmulRight_incl (a : A) (m : M) :
    tmulRight m (PrincipalParts.incl k A n a) = principalPart k A n (a • m) :=
  calc
    _ = (a • (1 : SecondPrincipalParts k A n)) ⊗ₜ[A] m :=
      congrArg (· ⊗ₜ[A] m) ((Algebra.smul_def a (1 : SecondPrincipalParts k A n)).trans
        (mul_one _)).symm
    _ = _ := TensorProduct.smul_tmul _ _ _

theorem principalPart_smul [Module k M] [IsScalarTower k A M] (c : k) (m : M) :
    principalPart k A n (c • m) = algebraMap k A c • principalPart k A n m := by
  rw [← algebraMap_smul A c m, ← tmulRight_incl, AlgHom.commutes,
    IsScalarTower.algebraMap_apply k A (PrincipalParts k A n), Algebra.algebraMap_eq_smul_one,
    map_smul, ← map_one (PrincipalParts.incl k A n), tmulRight_incl, one_smul]

variable {N : Type*} [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

/-- An `A`-linear map on the module of principal parts is determined by the principal parts of
elements. -/
theorem hom_ext {u v : ModulePrincipalParts k A M n →ₗ[A] N}
    (h : ∀ m, u (principalPart k A n m) = v (principalPart k A n m)) : u = v := by
  ext t
  induction t using TensorProduct.induction_on with
  | zero => exact (map_zero u).trans (map_zero v).symm
  | add s t hs ht => exact (map_add u s t).trans ((congrArg₂ _ hs ht).trans (map_add v s t).symm)
  | tmul s m =>
    refine LinearMap.congr_fun ((restrictSecond_bijOn n).1 (a₁ := u ∘ₗ tmulRight m)
      (a₂ := v ∘ₗ tmulRight m) (LinearMap.ext fun a => ?_)) s
    simp only [restrictSecond_apply, LinearMap.comp_apply, tmulRight_incl, h]

end ModulePrincipalParts

variable {k A M} [Module k M] [IsScalarTower k A M]
variable {N : Type*} [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

/-- A linear map `P` has order at most `n` when all the maps `a ↦ P (a • m)` have. -/
theorem isDifferentialOperatorLE_iff_forall_toSpanSingleton {n : ℕ} {P : M →ₗ[k] N} :
    IsDifferentialOperatorLE A n P ↔ ∀ m : M,
      IsDifferentialOperatorLE A n (P ∘ₗ (LinearMap.toSpanSingleton A M m).restrictScalars k) := by
  induction n generalizing P with
  | zero =>
    refine ⟨fun h m a b => ?_, fun h a m => ?_⟩
    · simpa [mul_smul] using h a (b • m)
    · simpa using h m a 1
  | succ n ih =>
    simp only [isDifferentialOperatorLE_succ_iff, ih]
    rw [forall_comm]
    refine forall₂_congr fun m a => ?_
    have : scalarCommutator P a ∘ₗ (LinearMap.toSpanSingleton A M m).restrictScalars k =
        scalarCommutator (P ∘ₗ (LinearMap.toSpanSingleton A M m).restrictScalars k) a := by
      ext b
      simp [mul_smul]
    rw [this]

open ModulePrincipalParts

/-- The commutator criterion is Grothendieck's definition: a `k`-linear map `P` between `A`-modules
is a differential operator of order at most `n` exactly when it is the composite of the principal
part `m ↦ 1 ⊗ m` of order `n` with an `A`-linear map on the module of principal parts. -/
theorem isDifferentialOperatorLE_iff_exists_principalPart {n : ℕ} {P : M →ₗ[k] N} :
    IsDifferentialOperatorLE A n P ↔
      ∃ u : ModulePrincipalParts k A M n →ₗ[A] N, ∀ m, P m = u (principalPart k A n m) := by
  rw [isDifferentialOperatorLE_iff_forall_toSpanSingleton]
  constructor
  · intro h
    let Q (m : M) : PrincipalParts k A n →ₗ[A] N := (operatorEquiv k A N n).symm ⟨_, h m⟩
    have hQ (m : M) (a : A) : Q m (PrincipalParts.incl k A n a) = P (a • m) := by
      rw [← operatorEquiv_apply, LinearEquiv.apply_symm_apply]
      simp
    have ext {φ ψ : PrincipalParts k A n →ₗ[A] N}
        (h : ∀ a, φ (PrincipalParts.incl k A n a) = ψ (PrincipalParts.incl k A n a)) : φ = ψ :=
      (restrictSecond_bijOn n).1 (LinearMap.ext h)
    let S : SecondPrincipalParts k A n →+ M →+ N :=
      AddMonoidHom.flip (AddMonoidHom.mk' (fun m => (Q m).toAddMonoidHom) fun m m' =>
        congrArg LinearMap.toAddMonoidHom (ext (ψ := Q m + Q m') fun a => by simp [hQ]))
    let u : ModulePrincipalParts k A M n →+ N := TensorProduct.liftAddHom S fun a s m => by
      have := ext (φ := Q m ∘ₗ LinearMap.mulLeft A (PrincipalParts.incl k A n a)) (ψ := Q (a • m))
        fun b => by simp [← map_mul, hQ, mul_smul, smul_comm a b]
      exact LinearMap.congr_fun this s
    refine ⟨{ u with map_smul' := fun a t => ?_ }, fun m => ?_⟩
    · let f := u.comp (DistribSMul.toAddMonoidHom (ModulePrincipalParts k A M n) a)
      let g := (DistribSMul.toAddMonoidHom N a).comp u
      change f t = g t
      induction t using TensorProduct.induction_on with
      | zero => exact (map_zero f).trans (map_zero g).symm
      | add s t hs ht =>
        exact (map_add f s t).trans ((congrArg₂ _ hs ht).trans (map_add g s t).symm)
      | tmul s m =>
        exact (congrArg (Q m) (Algebra.smul_def a (show PrincipalParts k A n from s)).symm).trans
          ((Q m).map_smul a (show PrincipalParts k A n from s))
    · change P m = Q m 1
      rw [← map_one (PrincipalParts.incl k A n), hQ, one_smul]
  · rintro ⟨u, hu⟩ m
    rw [← mem_operatorsLE, ← (restrictSecond_bijOn n).2]
    refine ⟨u ∘ₗ tmulRight m, LinearMap.ext fun a => ?_⟩
    simp [tmulRight_incl, hu]

/-- A map of additive groups which is the composite of the principal part of order `n` with an
`A`-linear map is linear over `k`, so it is a differential operator of order at most `n`. -/
theorem exists_isDifferentialOperatorLE_iff_exists_principalPart {n : ℕ} {D : M →+ N} :
    (∃ P : M →ₗ[k] N, P.toAddMonoidHom = D ∧ IsDifferentialOperatorLE A n P) ↔
      ∃ u : ModulePrincipalParts k A M n →ₗ[A] N, ∀ m, D m = u (principalPart k A n m) := by
  constructor
  · rintro ⟨P, rfl, h⟩
    exact isDifferentialOperatorLE_iff_exists_principalPart.1 h
  · rintro ⟨u, hu⟩
    refine ⟨{ D with map_smul' := fun c m => ?_ }, rfl,
      isDifferentialOperatorLE_iff_exists_principalPart.2 ⟨u, hu⟩⟩
    change D (c • m) = c • D m
    rw [hu, hu, principalPart_smul, map_smul, algebraMap_smul]

end DerivedGeometry
