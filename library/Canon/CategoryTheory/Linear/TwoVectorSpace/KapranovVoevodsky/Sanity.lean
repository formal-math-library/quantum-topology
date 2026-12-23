import Canon.CategoryTheory.Linear.TwoVectorSpace.KapranovVoevodsky
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Tests for `Vect` over a commutative rig

`FinFreeSemimoduleCat R` is the full subcategory of `R`-semimodules on those isomorphic to some
`Rᵏ`.

* Objects: each `Rᵏ` (`pow R k`), every module with a finite basis, and, over a field, exactly the
  finite-dimensional vector spaces; every object is isomorphic to some `Rᵏ`, and `k` is determined
  when `R` is nontrivial.
* Non-objects: `ℤ/2` over the rig `ℕ` (finite and nonzero), and the free module of infinite rank.
* Morphisms: maps `Rᵐ → Rⁿ` are the `n × m` matrices over `R`, composition being the matrix
  product; over `ℕ` there are exactly `2 ^ 0 = 1` maps `ℕ⁰ → ℕ`, and the maps `ℕ → ℕ` are the
  multiplications by natural numbers.
* The two monoidal structures on the generating objects: `Rᵃ ⊗ Rᵇ ≅ Rᵃᵇ`, unit `R`, and
  `Rᵃ ⨿ Rᵇ ≅ Rᵃ⁺ᵇ`.
-/

noncomputable section

universe u

namespace FinFreeSemimoduleCatSanity

open CategoryTheory MonoidalCategory Limits

variable (R : Type u) [CommSemiring R]

/-- The object `Rᵏ` of `Vect`. -/
def pow (k : ℕ) : FinFreeSemimoduleCat R :=
  ⟨SemimoduleCat.of R (Fin k → R), ⟨k, ⟨LinearEquiv.refl R _⟩⟩⟩

variable {R}

/-- A module with a basis of `k` elements is an object of `Vect`. -/
def ofBasis {M : Type u} [AddCommMonoid M] [Module R M] {k : ℕ} (b : Module.Basis (Fin k) R M) :
    FinFreeSemimoduleCat R :=
  ⟨SemimoduleCat.of R M, ⟨k, ⟨b.equivFun⟩⟩⟩

/-- Every object of `Vect` is isomorphic to some `Rᵏ`. -/
theorem exists_iso_pow (M : FinFreeSemimoduleCat R) : ∃ k, Nonempty (M ≅ pow R k) := by
  obtain ⟨k, ⟨e⟩⟩ := M.property
  exact ⟨k, ⟨ObjectProperty.isoMk _ e.toModuleIsoₛ⟩⟩

/-- An isomorphism in `Vect` is a linear equivalence of the underlying modules. -/
def linearEquivOfIso {M N : FinFreeSemimoduleCat R} (e : M ≅ N) : M.obj ≃ₗ[R] N.obj :=
  ((SemimoduleCat.IsFinFree R).ι.mapIso e).toLinearEquivₛ

/-- Over a nontrivial rig the rank is an invariant: `Rᵐ ≅ Rⁿ` only if `m = n`. -/
theorem pow_iso_iff [Nontrivial R] {m n : ℕ} : Nonempty (pow R m ≅ pow R n) ↔ m = n :=
  ⟨fun ⟨e⟩ => eq_of_fin_equiv R (linearEquivOfIso e), fun h => h ▸ ⟨Iso.refl _⟩⟩

/-- The morphisms `Rᵐ → Rⁿ` of `Vect` are the `n × m` matrices over `R`. -/
def homEquivMatrix (m n : ℕ) : (pow R m ⟶ pow R n) ≃ Matrix (Fin n) (Fin m) R :=
  ((SemimoduleCat.IsFinFree R).fullyFaithfulι.homEquiv.trans SemimoduleCat.homEquiv).trans
    LinearMap.toMatrix'.toEquiv

/-- Composition in `Vect` is the matrix product. -/
theorem homEquivMatrix_comp {l m n : ℕ} (f : pow R l ⟶ pow R m) (g : pow R m ⟶ pow R n) :
    homEquivMatrix l n (f ≫ g) = homEquivMatrix m n g * homEquivMatrix l m f :=
  LinearMap.toMatrix'_comp _ _

/-- The identity of `Rⁿ` is the identity matrix. -/
theorem homEquivMatrix_id (n : ℕ) : homEquivMatrix n n (𝟙 (pow R n)) = 1 :=
  LinearMap.toMatrix'_id

/-- `Vect` is a full subcategory of the `R`-semimodules: every linear map between objects is a
morphism. -/
theorem exists_hom_of_linearMap {M N : FinFreeSemimoduleCat R} (f : M.obj →ₗ[R] N.obj) :
    ∃ g : M ⟶ N, g.hom.hom = f :=
  ⟨ObjectProperty.homMk (SemimoduleCat.ofHom f), rfl⟩

/-- Morphisms of `Vect` are determined by their underlying linear maps. -/
theorem hom_ext_linearMap {M N : FinFreeSemimoduleCat R} {f g : M ⟶ N}
    (h : f.hom.hom = g.hom.hom) : f = g :=
  ObjectProperty.hom_ext _ (SemimoduleCat.hom_ext h)

/-- The unit of `⊗` is `R` itself. -/
theorem tensorUnit_obj : (𝟙_ (FinFreeSemimoduleCat R)).obj = SemimoduleCat.of R R := rfl

/-- `Rᵃ ⊗ Rᵇ ≅ Rᵃᵇ`. -/
theorem tensor_pow_iso (a b : ℕ) : Nonempty (pow R a ⊗ pow R b ≅ pow R (a * b)) := by
  obtain ⟨k, ⟨e⟩⟩ := exists_iso_pow (pow R a ⊗ pow R b)
  have h : (pow R a ⊗ pow R b).obj = SemimoduleCat.of R (TensorProduct R (Fin a → R) (Fin b → R)) :=
    rfl
  let B := (Pi.basisFun R (Fin a)).tensorProduct (Pi.basisFun R (Fin b))
  let t : TensorProduct R (Fin a → R) (Fin b → R) ≃ₗ[R] (Fin (a * b) → R) :=
    B.equivFun ≪≫ₗ LinearEquiv.funCongrLeft R R finProdFinEquiv.symm
  exact ⟨ObjectProperty.isoMk _ t.toModuleIsoₛ⟩

/-- `Rᵃ ⨿ Rᵇ ≅ Rᵃ⁺ᵇ`: the direct sum adds ranks. -/
theorem coprod_pow_iso (a b : ℕ) : Nonempty (pow R a ⨿ pow R b ≅ pow R (a + b)) := by
  let P : FinFreeSemimoduleCat R := ⟨SemimoduleCat.of R ((Fin a → R) × (Fin b → R)),
    ⟨a + b, ⟨(LinearEquiv.sumArrowLequivProdArrow _ _ R R).symm ≪≫ₗ
      LinearEquiv.funCongrLeft R R finSumFinEquiv.symm⟩⟩⟩
  let c : BinaryCofan (pow R a) (pow R b) := BinaryCofan.mk (P := P)
    (ObjectProperty.homMk (SemimoduleCat.ofHom (LinearMap.inl R _ _)))
    (ObjectProperty.homMk (SemimoduleCat.ofHom (LinearMap.inr R _ _)))
  have hc : IsColimit c := BinaryCofan.IsColimit.mk _
    (fun f g => ObjectProperty.homMk (SemimoduleCat.ofHom (LinearMap.coprod f.hom.hom g.hom.hom)))
    (fun f g => hom_ext_linearMap (LinearMap.coprod_inl _ _))
    (fun f g => hom_ext_linearMap (LinearMap.coprod_inr _ _))
    (fun f g m h₁ h₂ => hom_ext_linearMap (LinearMap.prod_ext
      ((congrArg (fun φ => φ.hom.hom) h₁).trans (LinearMap.coprod_inl f.hom.hom g.hom.hom).symm)
      ((congrArg (fun φ => φ.hom.hom) h₂).trans (LinearMap.coprod_inr f.hom.hom g.hom.hom).symm)))
  exact ⟨(colimit.isColimit _).coconePointUniqueUpToIso hc ≪≫ ObjectProperty.isoMk _
    ((LinearEquiv.sumArrowLequivProdArrow _ _ R R).symm ≪≫ₗ
      LinearEquiv.funCongrLeft R R finSumFinEquiv.symm).toModuleIsoₛ⟩

section Field

variable (K : Type u) [Field K]

/-- Over a field the objects of `Vect` are exactly the finite-dimensional vector spaces: the
source's first example, `R = ℂ`. -/
theorem isFinFree_iff_finiteDimensional (V : Type u) [AddCommGroup V] [Module K V] :
    SemimoduleCat.IsFinFree K (SemimoduleCat.of K V) ↔ FiniteDimensional K V :=
  ⟨fun ⟨_, ⟨e⟩⟩ => Module.Finite.equiv e.symm,
    fun _ => ⟨_, ⟨(Module.finBasis K V).equivFun⟩⟩⟩

/-- `ℂ²`, as a finite-dimensional complex vector space, is an object of `Vect` over `ℂ`. -/
def complexPlane : FinFreeSemimoduleCat ℂ :=
  ⟨SemimoduleCat.of ℂ (Fin 2 → ℂ), (isFinFree_iff_finiteDimensional ℂ _).2 inferInstance⟩

/-- `ℂ²` has rank `2`, and no other. -/
theorem complexPlane_iso_pow_iff (k : ℕ) : Nonempty (complexPlane ≅ pow ℂ k) ↔ k = 2 :=
  ⟨fun ⟨e⟩ => (eq_of_fin_equiv ℂ (linearEquivOfIso e)).symm,
    fun h => h ▸ ⟨ObjectProperty.isoMk _ (Iso.refl _)⟩⟩

end Field

/-- The free module of countably infinite rank is not an object of `Vect`. -/
theorem not_isFinFree_finsupp [Nontrivial R] :
    ¬ SemimoduleCat.IsFinFree R (SemimoduleCat.of R (ℕ →₀ R)) := by
  rintro ⟨k, ⟨e⟩⟩
  exact (strongRankCondition_iff_forall_not_injective R).1 inferInstance k e.toLinearMap
    e.injective

/-- Over the rig `ℕ` (the source's second example), `ℤ/2` is a semimodule that is not free: it is
finite and nonzero, while `ℕᵏ` is a point or infinite. -/
theorem not_isFinFree_zmod_two : ¬ SemimoduleCat.IsFinFree ℕ (SemimoduleCat.of ℕ (ZMod 2)) := by
  rintro ⟨k, ⟨e⟩⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : e 1 = e 0 := Subsingleton.elim _ _
    exact absurd (e.injective this) (by decide)
  · have : Infinite (Fin k → ℕ) :=
      Infinite.of_injective (fun n : ℕ => fun _ : Fin k => n) fun a b h => congrFun h ⟨0, hk⟩
    exact @not_finite (Fin k → ℕ) this (Finite.of_equiv _ e.toEquiv)

/-- The `(i, j)` entry of the matrix of a map `Rᵐ → Rⁿ` is the `i`-th coordinate of the image of
the `j`-th basis vector. -/
theorem homEquivMatrix_apply {m n : ℕ} (f : pow R m ⟶ pow R n) (i : Fin n) (j : Fin m) :
    homEquivMatrix m n f i j = f.hom.hom (Pi.single j 1) i :=
  LinearMap.toMatrix'_apply _ _ _

/-- Over `ℕ`, the maps `ℕ → ℕ` of `Vect` are the multiplications by natural numbers. -/
theorem exists_nat_smul (f : pow ℕ 1 ⟶ pow ℕ 1) :
    ∃ c : ℕ, ∀ x : Fin 1 → ℕ, f.hom.hom x = c • x := by
  let g : (Fin 1 → ℕ) →ₗ[ℕ] (Fin 1 → ℕ) := f.hom.hom
  refine ⟨g (fun _ => 1) 0, fun x => ?_⟩
  have hx : x = x 0 • (fun _ => 1 : Fin 1 → ℕ) := by
    ext i
    fin_cases i
    simp
  change g x = _
  conv_lhs => rw [hx, map_smul]
  ext i
  fin_cases i
  simp [mul_comm]

/-- There is exactly one map out of `R⁰`: it is the zero object's underlying module. -/
theorem subsingleton_hom_pow_zero (n : ℕ) : Subsingleton (pow R 0 ⟶ pow R n) :=
  (homEquivMatrix 0 n).subsingleton

/-- No object of `Vect` over the rig `ℕ` is isomorphic, as a semimodule, to `ℤ/2`: a finitely
generated semimodule need not be an object of `FinFreeSemimoduleCat`. -/
theorem not_exists_obj_iso_zmod_two :
    ¬ ∃ M : FinFreeSemimoduleCat ℕ, Nonempty (M.obj ≅ SemimoduleCat.of ℕ (ZMod 2)) := by
  rintro ⟨M, ⟨e⟩⟩
  obtain ⟨k, ⟨f⟩⟩ := M.property
  exact not_isFinFree_zmod_two ⟨k, ⟨e.symm.toLinearEquivₛ ≪≫ₗ f⟩⟩

/-- No object of `Vect` over a nontrivial rig is isomorphic, as a semimodule, to the free
module of countably infinite rank: the objects of `FinFreeSemimoduleCat` have finite rank. -/
theorem not_exists_obj_iso_finsupp [Nontrivial R] :
    ¬ ∃ M : FinFreeSemimoduleCat R, Nonempty (M.obj ≅ SemimoduleCat.of R (ℕ →₀ R)) := by
  rintro ⟨M, ⟨e⟩⟩
  obtain ⟨k, ⟨f⟩⟩ := M.property
  exact not_isFinFree_finsupp ⟨k, ⟨e.symm.toLinearEquivₛ ≪≫ₗ f⟩⟩

end FinFreeSemimoduleCatSanity

end
