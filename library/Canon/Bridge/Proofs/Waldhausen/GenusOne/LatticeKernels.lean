/-
Homomorphisms of the lattice to two free groups with only trivial common extensions.
-/
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.OrzechProperty
import Mathlib.RingTheory.Int.Basic

/-!
# Two maps of the lattice to free groups

Suppose that two non-trivial homomorphisms of `ℤ × ℤ` to free groups are such that homomorphisms
of the free groups to a commutative group agreeing on `ℤ × ℤ` are trivial.  Then both groups are
infinite cyclic and some basis of the lattice has its first vector in the kernel of the first map
and its second vector in the kernel of the second.
-/

open Function

noncomputable section

namespace WaldhausenSphere

variable {F : Type} [Group F] {X : Type}

/-- The exponent sums of an element in a free basis. -/
def exponentSums (B : FreeGroupBasis X F) : F →* Multiplicative (X →₀ ℤ) :=
  B.lift fun x => Multiplicative.ofAdd (Finsupp.single x 1)

/-- A basis element has exponent sums one at itself and zero elsewhere. -/
theorem exponentSums_basis (B : FreeGroupBasis X F) (x : X) :
    exponentSums B (B x) = Multiplicative.ofAdd (Finsupp.single x 1) := by
  simp [exponentSums, FreeGroupBasis.lift]

/-- The exponent sums are arbitrary. -/
theorem surjective_exponentSums (B : FreeGroupBasis X F) : Surjective (exponentSums B) := by
  intro u
  obtain ⟨v, rfl⟩ : ∃ v, Multiplicative.ofAdd v = u := ⟨u.toAdd, rfl⟩
  induction v using Finsupp.induction with
  | zero => exact ⟨1, map_one _⟩
  | single_add x n w _ _ ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨B x ^ n * a, ?_⟩
    rw [map_mul, map_zpow, exponentSums_basis, ha, ← ofAdd_zsmul, Finsupp.smul_single,
      smul_eq_mul, mul_one, ← ofAdd_add]

/-- On one generator the exponent sum determines the element. -/
theorem eq_one_of_exponentSums [Unique X] (B : FreeGroupBasis X F) {a : F}
    (ha : exponentSums B a = 1) : a = 1 := by
  let back : Multiplicative (X →₀ ℤ) →* F :=
    (zpowersHom F (B default)).comp
      (AddMonoidHom.toMultiplicative (Finsupp.applyAddHom (default : X)))
  have h : back.comp (exponentSums B) = MonoidHom.id F := B.ext_hom _ _ fun x => by
    rw [Unique.eq_default x, MonoidHom.comp_apply, exponentSums_basis]
    simp [back]
  rw [← MonoidHom.id_apply F a, ← h, MonoidHom.comp_apply, ha, map_one]

/-- A homomorphism which is not trivial needs a generator in the target. -/
theorem nonempty_of_hom_ne_one (B : FreeGroupBasis X F) {M : Type} [Monoid M] {ι : M →* F}
    (hι : ι ≠ 1) : Nonempty X := by
  by_contra hX
  have : IsEmpty X := not_nonempty_iff.1 hX
  exact hι (MonoidHom.ext fun m =>
    DFunLike.congr_fun (B.ext_hom (MonoidHom.id F) 1 isEmptyElim) (ι m))

/-- Two non-trivial homomorphisms of the lattice to free groups, with only trivial pairs of
homomorphisms to commutative groups agreeing on the lattice, kill the two vectors of a basis. -/
theorem exists_linearEquiv_killing {G : Type} [Group G] [IsFreeGroup F] [IsFreeGroup G]
    (ι : Multiplicative (ℤ × ℤ) →* F) (κ : Multiplicative (ℤ × ℤ) →* G)
    (hagree : ∀ (A : Type) [CommGroup A] (φ : F →* A) (ψ : G →* A),
      φ.comp ι = ψ.comp κ → φ = 1 ∧ ψ = 1)
    (hι : ι ≠ 1) (hκ : κ ≠ 1) :
    ∃ L : (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ, ι (Multiplicative.ofAdd (L (1, 0))) = 1 ∧
      κ (Multiplicative.ofAdd (L (0, 1))) = 1 := by
  classical
  obtain ⟨X, ⟨B⟩⟩ := IsFreeGroup.nonempty_basis (G := F)
  obtain ⟨Y, ⟨C⟩⟩ := IsFreeGroup.nonempty_basis (G := G)
  set πι : ℤ × ℤ →ₗ[ℤ] (X →₀ ℤ) :=
    (MonoidHom.toAdditive ((exponentSums B).comp ι) : ℤ × ℤ →+ (X →₀ ℤ)).toIntLinearMap
  set σκ : ℤ × ℤ →ₗ[ℤ] (Y →₀ ℤ) :=
    (MonoidHom.toAdditive ((exponentSums C).comp κ) : ℤ × ℤ →+ (Y →₀ ℤ)).toIntLinearMap
  set Λ : ℤ × ℤ →ₗ[ℤ] (X →₀ ℤ) × (Y →₀ ℤ) := πι.prod (-σκ)
  have hΛ : Surjective Λ := by
    let q := (LinearMap.range Λ).mkQ
    let φ : F →* Multiplicative (((X →₀ ℤ) × (Y →₀ ℤ)) ⧸ LinearMap.range Λ) :=
      (AddMonoidHom.toMultiplicative (q.comp (LinearMap.inl ℤ _ _)).toAddMonoidHom).comp
        (exponentSums B)
    let ψ : G →* Multiplicative (((X →₀ ℤ) × (Y →₀ ℤ)) ⧸ LinearMap.range Λ) :=
      (AddMonoidHom.toMultiplicative (q.comp (LinearMap.inr ℤ _ _)).toAddMonoidHom).comp
        (exponentSums C)
    obtain ⟨hφ, hψ⟩ := hagree _ φ ψ (MonoidHom.ext fun a => by
      show Multiplicative.ofAdd (q (πι a.toAdd, 0)) = Multiplicative.ofAdd (q (0, σκ a.toAdd))
      refine congrArg Multiplicative.ofAdd ((Submodule.Quotient.eq _).2 ⟨a.toAdd, ?_⟩)
      simp [Λ])
    have hu : ∀ u, (u, (0 : Y →₀ ℤ)) ∈ LinearMap.range Λ := fun u => by
      obtain ⟨a, ha⟩ := surjective_exponentSums B (Multiplicative.ofAdd u)
      have := DFunLike.congr_fun hφ a
      simp only [φ, MonoidHom.comp_apply, ha, MonoidHom.one_apply] at this
      exact (Submodule.Quotient.mk_eq_zero _).1 (congrArg Multiplicative.toAdd this)
    have hv : ∀ v, ((0 : X →₀ ℤ), v) ∈ LinearMap.range Λ := fun v => by
      obtain ⟨a, ha⟩ := surjective_exponentSums C (Multiplicative.ofAdd v)
      have := DFunLike.congr_fun hψ a
      simp only [ψ, MonoidHom.comp_apply, ha, MonoidHom.one_apply] at this
      exact (Submodule.Quotient.mk_eq_zero _).1 (congrArg Multiplicative.toAdd this)
    rintro ⟨u, v⟩
    simpa using Submodule.add_mem _ (hu u) (hv v)
  have : Module.Finite ℤ ((X →₀ ℤ) × (Y →₀ ℤ)) := Module.Finite.of_surjective Λ hΛ
  have : Module.Finite ℤ (X →₀ ℤ) :=
    Module.Finite.of_surjective (LinearMap.fst ℤ _ (Y →₀ ℤ)) LinearMap.fst_surjective
  have : Module.Finite ℤ (Y →₀ ℤ) :=
    Module.Finite.of_surjective (LinearMap.snd ℤ (X →₀ ℤ) _) LinearMap.snd_surjective
  have : Finite X := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℤ))
  have : Finite Y := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℤ))
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have hle : Fintype.card X + Fintype.card Y ≤ 2 := by
    have h := LinearMap.finrank_range_le Λ
    rw [LinearMap.range_eq_top.2 hΛ, finrank_top] at h
    simpa [Module.finrank_prod, Module.finrank_finsupp] using h
  have := nonempty_of_hom_ne_one B hι
  have := nonempty_of_hom_ne_one C hκ
  have hX1 : Fintype.card X = 1 := by
    have := Fintype.card_pos (α := X)
    have := Fintype.card_pos (α := Y)
    omega
  have hY1 : Fintype.card Y = 1 := by
    have := Fintype.card_pos (α := Y)
    omega
  obtain ⟨_⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 hX1
  obtain ⟨_⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 hY1
  let e : ((X →₀ ℤ) × (Y →₀ ℤ)) ≃ₗ[ℤ] ℤ × ℤ :=
    ((Finsupp.uniqueLinearEquiv ℤ ℤ (default : X)).prodCongr
      (Finsupp.uniqueLinearEquiv ℤ ℤ (default : Y)))
  have hbij : Bijective (e.toLinearMap.comp Λ) :=
    OrzechProperty.bijective_of_surjective_endomorphism _ (e.surjective.comp hΛ)
  let E := LinearEquiv.ofBijective (e.toLinearMap.comp Λ) hbij
  have hkey : ∀ a, Λ (E.symm a) = e.symm a := fun a => by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    exact E.apply_symm_apply a
  refine ⟨(LinearEquiv.prodComm ℤ ℤ ℤ).trans E.symm, eq_one_of_exponentSums B ?_,
    eq_one_of_exponentSums C ?_⟩
  · have h := congrArg Prod.fst (hkey (0, 1))
    simp only [e, Λ] at h
    show Multiplicative.ofAdd (πι (E.symm (0, 1))) = 1
    simpa using h
  · have h := congrArg Prod.snd (hkey (1, 0))
    simp only [e, Λ] at h
    show Multiplicative.ofAdd (σκ (E.symm (1, 0))) = 1
    simpa using h

end WaldhausenSphere
