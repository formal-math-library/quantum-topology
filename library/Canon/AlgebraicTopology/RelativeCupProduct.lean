/-
The relative cup product in singular cohomology.
-/
import Canon.AlgebraicTopology.CochainCup
import Canon.AlgebraicTopology.RelativeCohomology
import Canon.Lemmas.RelativeCohomology.TriadCup
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# The relative cup product

Let `S` and `T` be subsets of a topological space `X`, each open in the subspace `S ∪ T`.  The
cup product of a singular cochain vanishing on `S` and a singular cochain vanishing on `T`
vanishes on `S` and on `T`, but not always on `S ∪ T`.  The cochains vanishing on `S` and on `T`
form a complex which contains the cochains vanishing on `S ∪ T`, and by the theorem on small
simplices the inclusion is an isomorphism in cohomology.  The relative cup product
`H^p(X, S) × H^q(X, T) → H^(p+q)(X, S ∪ T)` is the cup product of cocycles followed by the
inverse of this isomorphism.

## Main definitions

* `AlgebraicTopology.triadCohomology R X A S T n`: the cohomology of the complex of the singular
  cochains of `X` that vanish on `S` and on `T`.
* `AlgebraicTopology.triadCohomology.ofUnion`: the homomorphism from `H^n(X, S ∪ T; A)` induced
  by the inclusion of cochains; `AlgebraicTopology.triadCohomology.bijective_ofUnion`: it is
  bijective when `S` and `T` are open in `S ∪ T`.
* `AlgebraicTopology.triadCohomology.cup`: the class of the cup product of a relative cocycle of
  `(X, S)` and a relative cocycle of `(X, T)`.
* `AlgebraicTopology.triadCupProduct`: the relative cup product.
-/

universe u v w

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] (X : Type u) [TopologicalSpace X]

section Triad

variable (A : Type v) [AddCommGroup A] [Module R A] (S T : Set X)

/-- The singular `n`-cochains of `X` with coefficients in `A` that vanish on `S` and on `T`: the
cochains whose value is zero on every singular simplex lying in `S` and on every singular simplex
lying in `T`.  They contain the cochains that vanish on `S ∪ T`. -/
noncomputable def triadCochains (n : ℕ) : Submodule R (singularCochain X A n) :=
  relativeCochains R X A S n ⊓ relativeCochains R X A T n

/-- The cocycles among the cochains vanishing on `S` and on `T`. -/
noncomputable def triadCocycles (n : ℕ) : Submodule R (singularCochain X A n) :=
  triadCochains R X A S T n ⊓ singularCocyclesB R X A n

/-- The coboundaries of the cochains vanishing on `S` and on `T`; in degree `0`, only the zero
cochain. -/
noncomputable def triadCoboundaries : (n : ℕ) → Submodule R (singularCochain X A n)
  | 0 => ⊥
  | m + 1 => (triadCochains R X A S T m).map (singularCoboundary R X A m)

/-- The `n`-th cohomology of the complex of the singular cochains of `X` that vanish on `S` and
on `T`: the cocycles vanishing on `S` and on `T` modulo the coboundaries of the cochains
vanishing on `S` and on `T`. -/
noncomputable abbrev triadCohomology (n : ℕ) : Type (max u v) :=
  triadCocycles R X A S T n ⧸
    (triadCoboundaries R X A S T n).submoduleOf (triadCocycles R X A S T n)

/-- The coboundary into degree `n`; in degree `0` it is zero. -/
private noncomputable def singularCoboundaryTo (n : ℕ) :
    singularCochain X A (n - 1) →ₗ[R] singularCochain X A n :=
  match n with
  | 0 => 0
  | m + 1 => singularCoboundary R X A m

variable {R X A S T}

/-- A cochain is a relative coboundary of `(X, S)` exactly when it is the coboundary into its
degree of a relative cochain of `(X, S)`; in degree `0` this says that it is zero. -/
private theorem mem_relativeCoboundaries_iff {n : ℕ} {φ : singularCochain X A n} :
    φ ∈ relativeCoboundaries R X A S n ↔
      ∃ η ∈ relativeCochains R X A S (n - 1), singularCoboundaryTo R X A n η = φ := by
  cases n with
  | zero =>
    change φ = 0 ↔ _
    constructor
    · rintro rfl
      exact ⟨0, Submodule.zero_mem _, rfl⟩
    · rintro ⟨η, -, rfl⟩
      rfl
  | succ m => exact Iff.rfl

/-- A cochain is the coboundary of a cochain vanishing on `S` and on `T` (zero, in degree
`0`) exactly when it is the coboundary into its degree of such a cochain. -/
theorem mem_triadCoboundaries_iff {n : ℕ} {χ : singularCochain X A n} :
    χ ∈ triadCoboundaries R X A S T n ↔
      ∃ θ ∈ triadCochains R X A S T (n - 1), singularCoboundaryTo R X A n θ = χ := by
  cases n with
  | zero =>
    change χ = 0 ↔ _
    constructor
    · rintro rfl
      exact ⟨0, Submodule.zero_mem _, rfl⟩
    · rintro ⟨θ, -, rfl⟩
      rfl
  | succ m => exact Iff.rfl

/-- A cochain vanishing on a set vanishes on every subset of it. -/
private theorem relativeCochains_le_of_subset (h : S ⊆ T) (n : ℕ) :
    relativeCochains R X A T n ≤ relativeCochains R X A S n := by
  intro φ hφ
  first
  | exact fun σ hσ => hφ σ (Set.Subset.trans hσ h)
  | exact fun σ hσ => hφ σ (fun x => h (hσ x))
  | exact fun σ => hφ ((ContinuousMap.mk (Set.inclusion h) (continuous_inclusion h)).comp σ)
  | exact funext fun σ =>
      congrFun hφ ((ContinuousMap.mk (Set.inclusion h) (continuous_inclusion h)).comp σ)
  | exact fun σ => hφ ((TopCat.toSSet.map (TopCat.ofHom
      (ContinuousMap.mk (Set.inclusion h) (continuous_inclusion h)))).app _ σ)
  | exact funext fun σ => congrFun hφ ((TopCat.toSSet.map (TopCat.ofHom
      (ContinuousMap.mk (Set.inclusion h) (continuous_inclusion h)))).app _ σ)
  | exact fun σ hσ => hφ σ (Set.Subset.trans hσ h)

/-- A relative cocycle of `(X, S ∪ T)` is a cocycle vanishing on `S` and on `T`. -/
theorem relativeCocycles_union_le_triadCocycles (n : ℕ) :
    relativeCocycles R X A (S ∪ T) n ≤ triadCocycles R X A S T n := fun _ h =>
  ⟨⟨relativeCochains_le_of_subset Set.subset_union_left n h.1,
    relativeCochains_le_of_subset Set.subset_union_right n h.1⟩, h.2⟩

variable (R X A S T)

/-- The homomorphism from the relative cohomology `H^n(X, S ∪ T; A)` to the cohomology of the
cochains vanishing on `S` and on `T`, induced by the inclusion of the cochains vanishing on
`S ∪ T`: the class of a relative cocycle of `(X, S ∪ T)` goes to its class among the cocycles
vanishing on `S` and on `T`. -/
noncomputable def triadCohomology.ofUnion (n : ℕ) :
    relativeCohomology R X A (S ∪ T) n →ₗ[R] triadCohomology R X A S T n :=
  Submodule.mapQ _ _ (Submodule.inclusion (relativeCocycles_union_le_triadCocycles n)) <| by
    rintro ⟨χ, hχ⟩ hb
    obtain ⟨θ, hθ, h⟩ := mem_relativeCoboundaries_iff.1
      (show χ ∈ relativeCoboundaries R X A (S ∪ T) n from hb)
    exact mem_triadCoboundaries_iff.2
      ⟨θ, ⟨relativeCochains_le_of_subset Set.subset_union_left _ hθ,
        relativeCochains_le_of_subset Set.subset_union_right _ hθ⟩, h⟩

variable {R X A S T}

/-- **Small simplices.**  When `S` and `T` are open in the subspace `S ∪ T`, the inclusion of the
cochains vanishing on `S ∪ T` into the cochains vanishing on `S` and on `T` induces a bijection
in cohomology. -/
theorem triadCohomology.bijective_ofUnion (hS : IsOpen (Subtype.val ⁻¹' S : Set ↥(S ∪ T)))
    (hT : IsOpen (Subtype.val ⁻¹' T : Set ↥(S ∪ T))) (n : ℕ) :
    Function.Bijective (triadCohomology.ofUnion R X A S T n) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨χ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    change (χ : singularCochain X A n) ∈ relativeCoboundaries R X A (S ∪ T) n
    have hc' : Submodule.inclusion (relativeCocycles_union_le_triadCocycles n) χ ∈
        (triadCoboundaries R X A S T n).submoduleOf (triadCocycles R X A S T n) :=
      (Submodule.Quotient.mk_eq_zero _).1 hc
    obtain ⟨θ, hθ, h⟩ := mem_triadCoboundaries_iff.1
      (show (χ : singularCochain X A n) ∈ triadCoboundaries R X A S T n from hc')
    exact mem_relativeCoboundaries_union_of_coboundaryTo hS hT χ.2.1 hθ
      (Eq.trans (by cases n <;> rfl) h)
  · intro c
    obtain ⟨ξ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨χ, hχ, θ, hθ, h⟩ :=
      exists_relativeCocycles_union_sub_eq_coboundaryTo hS hT ξ.2.1 ξ.2.2
    exact ⟨Submodule.Quotient.mk ⟨χ, hχ⟩,
      (Submodule.Quotient.eq _).2 (mem_triadCoboundaries_iff.2
        ⟨θ, hθ, Eq.trans (by cases n <;> rfl) h⟩)⟩

end Triad

section Cup

variable {R X} {A B C : Type v} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]

/-- The cup product of a relative cocycle of `(X, S)` and a relative cocycle of `(X, T)` is a
cocycle vanishing on `S` and on `T`. -/
theorem cochainCup_mem_triadCocycles (m : A →ₗ[R] B →ₗ[R] C) {S T : Set X} {p q : ℕ}
    {φ : singularCochain X A p} (hφ : φ ∈ relativeCocycles R X A S p)
    {ψ : singularCochain X B q} (hψ : ψ ∈ relativeCocycles R X B T q) :
    cochainCup m p q φ ψ ∈ triadCocycles R X C S T (p + q) :=
  ⟨cochainCup_mem_relativeCochains_inf m hφ.1 hψ.1,
    cochainCup_mem_singularCocycles_of_mem_relativeCocycles m hφ hψ⟩

/-- The class of the cup product of a relative cocycle of `(X, S)` and a relative cocycle of
`(X, T)`, among the cocycles vanishing on `S` and on `T`, as a bilinear map on cocycles. -/
noncomputable def triadCocycleCup (m : A →ₗ[R] B →ₗ[R] C) (S T : Set X) (p q : ℕ) :
    relativeCocycles R X A S p →ₗ[R] relativeCocycles R X B T q →ₗ[R]
      triadCohomology R X C S T (p + q) :=
  LinearMap.mk₂ R
    (fun φ ψ => Submodule.Quotient.mk
      ⟨cochainCup m p q φ.1 ψ.1, cochainCup_mem_triadCocycles m φ.2 ψ.2⟩)
    (fun _ _ _ => congrArg Submodule.Quotient.mk (Subtype.ext (by simp)))
    (fun _ _ _ => congrArg Submodule.Quotient.mk (Subtype.ext (by simp)))
    (fun _ _ _ => congrArg Submodule.Quotient.mk (Subtype.ext (by simp)))
    (fun _ _ _ => congrArg Submodule.Quotient.mk (Subtype.ext (by simp)))

/-- The cup product of relative classes of `(X, S)` and `(X, T)`, with values in the cohomology
of the cochains vanishing on `S` and on `T`: the classes of relative cocycles `φ` and `ψ` go to
the class of the cochain whose value on a singular `(p + q)`-simplex is `m` of the value of `φ`
on its front `p`-face and the value of `ψ` on its back `q`-face. -/
noncomputable def triadCohomology.cup (m : A →ₗ[R] B →ₗ[R] C) (S T : Set X) (p q : ℕ) :
    relativeCohomology R X A S p →ₗ[R] relativeCohomology R X B T q →ₗ[R]
      triadCohomology R X C S T (p + q) :=
  LinearMap.liftQ₂ _ _ (triadCocycleCup m S T p q)
    (fun φ hφ => LinearMap.ext fun ψ => (Submodule.Quotient.mk_eq_zero _).2 (by
      change cochainCup m p q φ.1 ψ.1 ∈ triadCoboundaries R X C S T (p + q)
      obtain ⟨θ, hθ, h⟩ := exists_coboundaryTo_eq_cochainCup_left m
        (show φ.1 ∈ relativeCoboundaries R X A S p from hφ) ψ.2
      refine mem_triadCoboundaries_iff.2 ⟨θ, hθ, Eq.trans (LinearMap.congr_fun ?_ θ) h⟩
      generalize p + q = n
      cases n <;> rfl))
    (fun ψ hψ => LinearMap.ext fun φ => (Submodule.Quotient.mk_eq_zero _).2 (by
      change cochainCup m p q φ.1 ψ.1 ∈ triadCoboundaries R X C S T (p + q)
      obtain ⟨θ, hθ, h⟩ := exists_coboundaryTo_eq_cochainCup_right m φ.2
        (show ψ.1 ∈ relativeCoboundaries R X B T q from hψ)
      refine mem_triadCoboundaries_iff.2 ⟨θ, hθ, Eq.trans (LinearMap.congr_fun ?_ θ) h⟩
      generalize p + q = n
      cases n <;> rfl))

/-- The **relative cup product** `H^p(X, S; A) × H^q(X, T; B) → H^(p+q)(X, S ∪ T; C)` in singular
cohomology, for subsets `S` and `T` of a topological space `X` that are each open in the subspace
`S ∪ T`, with respect to a bilinear pairing `m : A →ₗ[R] B →ₗ[R] C` of the coefficient modules.
The cup product of a cocycle `φ` vanishing on `S` and a cocycle `ψ` vanishing on `T`, whose value
on a singular `(p + q)`-simplex is `m` of the value of `φ` on the front `p`-face and the value of
`ψ` on the back `q`-face, is a cocycle vanishing on `S` and on `T`; this gives a bilinear map to
the cohomology of the complex of the cochains vanishing on `S` and on `T`.  The inclusion of the
cochains vanishing on `S ∪ T` into that complex induces an isomorphism in cohomology, and the
relative cup product is the first map followed by the inverse of this isomorphism.  Its cocycles are
the relative cocycles that differ from the cup product of `φ` and `ψ` by the coboundary of a cochain
vanishing on both subsets, and no others: `AlgebraicTopology.triadCupProduct_eq_mk_iff`.

Convention: cochain cup product = front face times back face, no sign (Milnor–Stasheff's differs by (-1)^(pq)); the sign of the coboundary does not enter. Coefficients: three modules over a commutative ring with a bilinear pairing; the source's ring `R` is the pairing `LinearMap.mul R R`. 

That `S` and `T` be open in `S ∪ T` is a restriction: other texts ask only that `{S, T}` be an
excisive pair.  The product for every excisive pair is `excisiveCupProduct` (in
`Canon.AlgebraicTopology.RelativeCupProduct.Excisive`), and for such `S`, `T` the two agree:
`AlgebraicTopology.triadCupProduct_eq_excisive`.

See more: standard textbooks -/
noncomputable def triadCupProduct (m : A →ₗ[R] B →ₗ[R] C) {S T : Set X}
    (hS : IsOpen (Subtype.val ⁻¹' S : Set ↥(S ∪ T)))
    (hT : IsOpen (Subtype.val ⁻¹' T : Set ↥(S ∪ T))) {p q : ℕ} :
    relativeCohomology R X A S p →ₗ[R] relativeCohomology R X B T q →ₗ[R]
      relativeCohomology R X C (S ∪ T) (p + q) :=
  (triadCohomology.cup m S T p q).compr₂
    (LinearEquiv.ofBijective (triadCohomology.ofUnion R X C S T (p + q))
      (triadCohomology.bijective_ofUnion hS hT (p + q))).symm.toLinearMap

end Cup

end AlgebraicTopology
