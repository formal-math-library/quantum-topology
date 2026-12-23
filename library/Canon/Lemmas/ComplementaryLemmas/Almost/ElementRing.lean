import Canon.Lemmas.ComplementaryLemmas.Almost.Elements
import Mathlib.Algebra.Ring.MinimalAxioms

/-!
# The ring of almost elements

Let `𝔪` be a flat ideal of `V` with `𝔪² = 𝔪`. The almost elements of a commutative `V`-algebra `S`,
that is the `V`-linear maps from `𝔪` to `S`, form a commutative ring: the product `φ ψ` is the map
with `(φ ψ) (ε δ) = φ ε * ψ δ`. The map from `S` to its ring of almost elements is an almost
isomorphism, and almost isomorphisms of algebras induce isomorphisms of these rings.
-/

open TensorProduct

namespace ComplementaryLemmas.Almost

variable {V : Type*} [CommRing V] {𝔪 : Ideal V}

/-- The almost elements of `S`. -/
def ElementRing (_h𝔪 : IsIdempotentElem 𝔪) (S : Type*) [CommRing S] [Algebra V S] : Type _ :=
  𝔪 →ₗ[V] S

namespace ElementRing

variable {h𝔪 : IsIdempotentElem 𝔪} {S : Type*} [CommRing S] [Algebra V S]

instance : AddCommGroup (ElementRing h𝔪 S) := inferInstanceAs (AddCommGroup (𝔪 →ₗ[V] S))

instance : FunLike (ElementRing h𝔪 S) 𝔪 S := inferInstanceAs (FunLike (𝔪 →ₗ[V] S) 𝔪 S)

theorem add_apply (φ ψ : ElementRing h𝔪 S) (ε : 𝔪) : (φ + ψ) ε = φ ε + ψ ε := rfl

theorem smul_apply_comm (φ : ElementRing h𝔪 S) (ε δ : 𝔪) : (ε : V) • φ δ = (δ : V) • φ ε := by
  have h1 : (ε : V) • δ = (δ : V) • ε := Subtype.ext (mul_comm (ε : V) δ)
  exact ((LinearMap.map_smul φ (ε : V) δ).symm.trans (congrArg φ h1)).trans
    (LinearMap.map_smul φ (δ : V) ε)

theorem ext_smul {φ ψ : ElementRing h𝔪 S} (h : ∀ ε δ : 𝔪, (ε : V) • φ δ = (ε : V) • ψ δ) : φ = ψ :=
  hom_ext h𝔪 h

variable [Module.Flat V 𝔪]

noncomputable instance : Mul (ElementRing h𝔪 S) :=
  ⟨fun φ ψ => LinearMap.mul' V S ∘ₗ TensorProduct.map φ ψ ∘ₗ (mulEquiv h𝔪).symm.toLinearMap⟩

noncomputable instance : One (ElementRing h𝔪 S) :=
  ⟨Algebra.linearMap V S ∘ₗ 𝔪.subtype⟩

theorem smul_mul_apply (φ ψ : ElementRing h𝔪 S) (ε δ : 𝔪) : (ε : V) • (φ * ψ) δ = φ ε * ψ δ := by
  refine (LinearMap.map_smul (φ * ψ : ElementRing h𝔪 S) (ε : V) δ).symm.trans ?_
  change LinearMap.mul' V S (TensorProduct.map φ ψ ((mulEquiv h𝔪).symm ((ε : V) • δ))) = _
  rw [mulEquiv_symm_smul]
  rfl

omit [Module.Flat V 𝔪] in
theorem one_apply (ε : 𝔪) : (1 : ElementRing h𝔪 S) ε = algebraMap V S ε := rfl

theorem mul_apply_comm (φ ψ : ElementRing h𝔪 S) (ε δ : 𝔪) : φ ε * ψ δ = φ δ * ψ ε := by
  rw [← smul_mul_apply, smul_apply_comm, smul_mul_apply]

theorem mul_mul_apply (φ ψ χ : ElementRing h𝔪 S) (ε δ : 𝔪) :
    (φ * ψ) ε * χ δ = φ ε * (ψ * χ) δ := by
  have h1 : LinearMap.mulRight V (χ δ) ∘ₗ (φ * ψ : 𝔪 →ₗ[V] S) =
      LinearMap.mulRight V ((ψ * χ) δ) ∘ₗ (φ : 𝔪 →ₗ[V] S) := by
    refine hom_ext h𝔪 fun γ ε => ?_
    change (γ : V) • ((φ * ψ) ε * χ δ) = (γ : V) • (φ ε * (ψ * χ) δ)
    rw [← smul_mul_assoc, smul_mul_apply, ← mul_smul_comm, smul_mul_apply, ← mul_assoc,
      mul_apply_comm]
  exact LinearMap.congr_fun h1 ε

noncomputable instance : CommRing (ElementRing h𝔪 S) :=
  { (inferInstance : AddCommGroup (ElementRing h𝔪 S)) with
    left_distrib := fun φ ψ χ => ext_smul fun ε δ => by
      rw [smul_mul_apply, add_apply, add_apply, smul_add, smul_mul_apply, smul_mul_apply, mul_add]
    right_distrib := fun φ ψ χ => ext_smul fun ε δ => by
      rw [smul_mul_apply, add_apply, add_apply, smul_add, smul_mul_apply, smul_mul_apply, add_mul]
    zero_mul := fun φ => ext_smul fun ε δ => by
      rw [smul_mul_apply]
      exact (zero_mul _).trans (smul_zero _).symm
    mul_zero := fun φ => ext_smul fun ε δ => by
      rw [smul_mul_apply]
      exact (mul_zero _).trans (smul_zero _).symm
    mul_assoc := fun φ ψ χ => ext_smul fun ε δ => by
      rw [smul_mul_apply, smul_mul_apply, mul_mul_apply]
    one_mul := fun φ => ext_smul fun ε δ => by
      rw [smul_mul_apply, one_apply, Algebra.smul_def]
    mul_one := fun φ => ext_smul fun ε δ => by
      rw [smul_mul_apply, one_apply, smul_apply_comm, Algebra.smul_def, mul_comm]
    mul_comm := fun φ ψ => ext_smul fun ε δ => by
      rw [smul_mul_apply, smul_mul_apply, mul_apply_comm, mul_comm] }

variable (h𝔪) in
/-- An element `s` of the algebra as an almost element: `ε ↦ ε • s`. -/
def const (s : S) : ElementRing h𝔪 S :=
  LinearMap.toSpanSingleton V S s ∘ₗ 𝔪.subtype

omit [Module.Flat V 𝔪] in
theorem const_apply (s : S) (ε : 𝔪) : const h𝔪 s ε = (ε : V) • s := rfl

/-- The elements of the algebra as almost elements. -/
noncomputable def constHom : S →+* ElementRing h𝔪 S where
  toFun := const h𝔪
  map_one' := ext_smul fun ε δ => by
    rw [const_apply, one_apply, Algebra.algebraMap_eq_smul_one]
  map_zero' := ext_smul fun ε δ => by
    rw [const_apply, smul_zero]
    rfl
  map_add' s t := ext_smul fun ε δ => by
    rw [add_apply, const_apply, const_apply, const_apply, smul_add (δ : V)]
  map_mul' s t := ext_smul fun ε δ => by
    rw [smul_mul_apply, const_apply, const_apply, const_apply, smul_mul_smul_comm, smul_smul]

/-- The map to the ring of almost elements is an almost isomorphism: its kernel is killed by `𝔪`. -/
theorem smul_eq_zero_of_constHom {s : S} (h : (constHom s : ElementRing h𝔪 S) = 0) {ε : V}
    (hε : ε ∈ 𝔪) : ε • s = 0 :=
  (const_apply s ⟨ε, hε⟩).symm.trans (congrArg (fun φ : ElementRing h𝔪 S => φ ⟨ε, hε⟩) h)

/-- The map to the ring of almost elements is an almost isomorphism: its cokernel is killed by
`𝔪`. -/
theorem constHom_apply_eq (φ : ElementRing h𝔪 S) (ε : 𝔪) : constHom (φ ε) =
    constHom (algebraMap V S ε) * φ := by
  refine ext_smul fun γ δ => ?_
  rw [smul_mul_apply]
  change (γ : V) • (δ : V) • φ ε = ((γ : V) • algebraMap V S ε) * φ δ
  rw [smul_mul_assoc, ← Algebra.smul_def, smul_apply_comm φ δ ε]

noncomputable instance {R : Type*} [CommRing R] [Algebra R S] : Algebra R (ElementRing h𝔪 S) :=
  (constHom.comp (algebraMap R S)).toAlgebra

theorem algebraMap_eq {R : Type*} [CommRing R] [Algebra R S] (r : R) :
    algebraMap R (ElementRing h𝔪 S) r = constHom (algebraMap R S r) := rfl

instance {R R' : Type*} [CommRing R] [CommRing R'] [Algebra R R'] [Algebra R S] [Algebra R' S]
    [IsScalarTower R R' S] : IsScalarTower R R' (ElementRing h𝔪 S) :=
  .of_algebraMap_eq fun r => by
    rw [algebraMap_eq, algebraMap_eq, ← IsScalarTower.algebraMap_apply]

/-- The map to the ring of almost elements, as a homomorphism of algebras. -/
noncomputable def constAlgHom (R : Type*) [CommRing R] [Algebra R S] :
    S →ₐ[R] ElementRing h𝔪 S where
  toRingHom := constHom
  commutes' _ := rfl

variable {S' : Type*} [CommRing S'] [Algebra V S'] {R : Type*} [CommRing R] [Algebra V R]
  [Algebra R S] [Algebra R S'] [IsScalarTower V R S] [IsScalarTower V R S']

/-- The map on almost elements induced by a homomorphism of algebras. -/
def mapFun (f : S →ₐ[R] S') (φ : ElementRing h𝔪 S) : ElementRing h𝔪 S' :=
  (f.restrictScalars V).toLinearMap ∘ₗ φ

omit [Module.Flat V 𝔪] in
theorem mapFun_apply (f : S →ₐ[R] S') (φ : ElementRing h𝔪 S) (ε : 𝔪) :
    mapFun f φ ε = f (φ ε) := rfl

omit [Module.Flat V 𝔪] in
theorem map_smul_base (f : S →ₐ[R] S') (v : V) (s : S) : f (v • s) = v • f s :=
  map_smul (f.restrictScalars V) v s

/-- The map of rings of almost elements induced by a homomorphism of algebras. -/
noncomputable def map (f : S →ₐ[R] S') : ElementRing h𝔪 S →ₐ[R] ElementRing h𝔪 S' where
  toFun := mapFun f
  map_one' := ext_smul fun ε δ => by
    rw [mapFun_apply, one_apply, one_apply]
    exact congrArg _ ((f.restrictScalars V).commutes δ)
  map_zero' := ext_smul fun ε δ => congrArg _ (map_zero f)
  map_add' φ ψ := ext_smul fun ε δ => by
    rw [mapFun_apply, add_apply, add_apply, mapFun_apply, mapFun_apply, map_add]
  map_mul' φ ψ := ext_smul fun ε δ => by
    rw [mapFun_apply, smul_mul_apply, mapFun_apply, mapFun_apply, ← map_mul, ← smul_mul_apply,
      map_smul_base]
  commutes' r := ext_smul fun ε δ => by
    rw [mapFun_apply]
    change (ε : V) • f ((δ : V) • algebraMap R S r) = (ε : V) • (δ : V) • algebraMap R S' r
    rw [map_smul_base, f.commutes]

/-- Almost isomorphisms induce bijections of the rings of almost elements. -/
theorem map_bijective (f : S →ₐ[R] S') (hker : ∀ x, f x = 0 → ∀ ε ∈ 𝔪, ε • x = 0)
    (hcoker : ∀ y, ∀ ε ∈ 𝔪, ∃ x, f x = ε • y) :
    Function.Bijective (map f : ElementRing h𝔪 S →ₐ[R] ElementRing h𝔪 S') :=
  (Function.bijective_iff_existsUnique _).2
    (existsUnique_lift h𝔪 (f.restrictScalars V).toLinearMap hker hcoker)

end ElementRing

end ComplementaryLemmas.Almost
