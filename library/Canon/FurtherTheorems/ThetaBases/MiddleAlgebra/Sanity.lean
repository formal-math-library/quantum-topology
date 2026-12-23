import Canon.Cluster.Scattering.MiddleProduct.Sanity
import Canon.Lemmas.FurtherTheorems.ThetaBases.BilinearAlgebra
import Canon.FurtherTheorems.ThetaBases.MiddleAlgebra
import Mathlib.Algebra.MonoidAlgebra.Module

/-!
# Tests for the middle cluster algebras

Each of the three algebras exists for every seed and is unique up to the isomorphism that respects
the theta functions.  The unit is `ϑ_0`.  In `mid(A_prin)` the theta functions of `(0, n)` are the
characters `z ^ n`, so that it is an algebra over `k[N]`; the values of the characters at `t` map it
onto `mid(A_t)`, and `mid(X)` is its part of weight `0`.  Without exchangeable indices it is the
ring of Laurent polynomials.  For the seed with one exchangeable index `0`, one frozen index `1` and
`ε 0 1 = 1` the exchange relation holds in each of the three algebras, and the Laurent polynomials
are not the middle cluster algebra.
-/

noncomputable section

open Cluster ScatteringDiagram Cluster.MiddleProductSanity Matrix

namespace FurtherTheorems.ThetaBases.MiddleAlgebraSanity

universe u v

section Coordinates

variable {k M M' : Type*} [Field k] [CommRing M] [Algebra k M] [CommRing M'] [Algebra k M']
  {Θ Θ' : Type*}

/-- The product in the coordinates of the basis, on two basis vectors. -/
theorem coordinateProduct_single (ϑ : Module.Basis Θ k M) (p q : Θ) :
    coordinateProduct ϑ (Finsupp.single p 1) (Finsupp.single q 1) = ϑ.repr (ϑ p * ϑ q) := by
  simp [coordinateProduct]

theorem coordinateProduct_repr (ϑ : Module.Basis Θ k M) (x y : M) :
    coordinateProduct ϑ (ϑ.repr x) (ϑ.repr y) = ϑ.repr (x * y) := by
  simp [coordinateProduct]

/-- A bilinear product of finitely supported functions that is associative and commutative with the
unit `e` is that of an algebra in the coordinates of a basis. -/
theorem exists_algebra {k : Type u} [Field k] {Θ : Type v}
    (mul : (Θ →₀ k) →ₗ[k] (Θ →₀ k) →ₗ[k] (Θ →₀ k)) (e : Θ →₀ k)
    (hassoc : ∀ u v w, mul (mul u v) w = mul u (mul v w)) (hcomm : ∀ u v, mul u v = mul v u)
    (hone : ∀ u, mul e u = u) :
    ∃ (M : Type (max u v)) (_ : CommRing M) (_ : Algebra k M) (ϑ : Module.Basis Θ k M),
      coordinateProduct ϑ = mul := by
  obtain ⟨M, hR, hA, ϑ, -, hmul⟩ := exists_algebra_basis mul e hassoc hcomm hone
  exact ⟨M, hR, hA, ϑ, LinearMap.ext₂ hmul⟩

/-- A linear map that respects the products in the coordinates of two bases, and the units, is a
homomorphism of algebras. -/
theorem exists_algHom (ϑ : Module.Basis Θ k M) (ϑ' : Module.Basis Θ' k M')
    (L : (Θ →₀ k) →ₗ[k] (Θ' →₀ k)) (hone : L (ϑ.repr 1) = ϑ'.repr 1)
    (hL : ∀ u v, L (coordinateProduct ϑ u v) = coordinateProduct ϑ' (L u) (L v)) :
    ∃ f : M →ₐ[k] M', ∀ x, ϑ'.repr (f x) = L (ϑ.repr x) := by
  refine ⟨AlgHom.ofLinearMap (ϑ'.repr.symm.toLinearMap ∘ₗ L ∘ₗ ϑ.repr.toLinearMap) ?_ fun x y => ?_,
    fun x => by simp⟩
  · simp [hone]
  · apply ϑ'.repr.injective
    rw [← coordinateProduct_repr]
    simp [← hL, coordinateProduct_repr]

/-- Two algebras with the same product in the coordinates of their bases are isomorphic. -/
theorem exists_algEquiv {ϑ : Module.Basis Θ k M} {ϑ' : Module.Basis Θ k M'}
    (hϑ : coordinateProduct ϑ = coordinateProduct ϑ') : ∃ e : M ≃ₐ[k] M', ∀ p, e (ϑ p) = ϑ' p := by
  have hmul : ∀ x y, ϑ.repr.trans ϑ'.repr.symm (x * y) =
      ϑ.repr.trans ϑ'.repr.symm x * ϑ.repr.trans ϑ'.repr.symm y := fun x y => by
    apply ϑ'.repr.injective
    rw [← coordinateProduct_repr]
    simp [← hϑ, coordinateProduct_repr]
  have hone : ϑ.repr.trans ϑ'.repr.symm (1 : M) = 1 := by
    obtain ⟨x, hx⟩ := (ϑ.repr.trans ϑ'.repr.symm).surjective 1
    have h1 := hmul 1 x
    rwa [one_mul, hx, mul_one, eq_comm] at h1
  exact ⟨AlgEquiv.ofLinearEquiv (ϑ.repr.trans ϑ'.repr.symm) hone hmul, fun p => by simp⟩

end Coordinates

section Prin

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
  {k : Type*} [Field k] [CharZero k] {d : ι → ℕ+}
  {𝔇 : ScatteringDiagram (principalCoefficientMatrix B d) k}
  (h : 𝔇.IsClusterDiagram (Sum.elim d d))
  {M : Type*} [CommRing M] [Algebra k M]

/-- Link. The definition of the source: the basis is labelled by the whole of `Θ`, and the
coefficients of the products of its elements are the structure constants. That no constant leads
out of `Θ` is then a theorem. -/
theorem prin_iff {Θ : Set (ι ⊕ ι → ℤ)} (ϑ : Module.Basis Θ k M) :
    IsMiddleAlgebraPrin 𝔇 h ϑ ↔ Θ = thetaPrin h ∧ ∀ p q r : Θ,
      𝔇.HasStructureConstant (Sum.elim d d) (dualBasisPoint (Sum.elim d d) p.1)
        (dualBasisPoint (Sum.elim d d) q.1) (dualBasisPoint (Sum.elim d d) r.1)
        (ϑ.repr (ϑ p * ϑ q) r) := by
  constructor
  · rintro ⟨hΘ, h1⟩
    refine ⟨hΘ, fun p q r => ?_⟩
    rw [← coordinateProduct_single]
    exact h1.2.2 p q r
  · rintro ⟨rfl, h1⟩
    obtain ⟨-, mul, hmul, -⟩ := exists_prin h
    have e : coordinateProduct ϑ = mul := bilinear_ext fun p q r => by
      rw [coordinateProduct_single]
      exact (h1 p q r).unique (hmul.2.2 p q r)
    exact ⟨rfl, e ▸ hmul⟩

/-- Property. The middle cluster algebra of `A_prin` exists for every seed. -/
theorem exists_middleAlgebraPrin {ι : Type v} [Fintype ι] [DecidableEq ι] {ex : Finset ι}
    {B : Matrix ι ex ℤ} {k : Type u} [Field k] [CharZero k] {d : ι → ℕ+}
    {𝔇 : ScatteringDiagram (principalCoefficientMatrix B d) k}
    (h : 𝔇.IsClusterDiagram (Sum.elim d d)) :
    ∃ (M : Type (max u v)) (_ : CommRing M) (_ : Algebra k M)
      (ϑ : Module.Basis (thetaPrin h) k M), IsMiddleAlgebraPrin 𝔇 h ϑ := by
  obtain ⟨h₀, mul, hmul, hassoc, hcomm, hone⟩ := exists_prin h
  obtain ⟨M, hR, hA, ϑ, rfl⟩ := exists_algebra mul _ hassoc hcomm hone
  exact ⟨M, hR, hA, ϑ, rfl, hmul⟩

/-- Property. The point `0` is in `Θ`, and `ϑ_0` is the unit of the middle cluster algebra. -/
theorem prin_one {Θ : Set (ι ⊕ ι → ℤ)} {ϑ : Module.Basis Θ k M}
    (hϑ : IsMiddleAlgebraPrin 𝔇 h ϑ) : ∃ h₀ : 0 ∈ Θ, ϑ ⟨0, h₀⟩ = 1 := by
  obtain ⟨h₀, -⟩ := exists_prin h
  have h₀ : 0 ∈ Θ := hϑ.1 ▸ h₀
  have h1 := LinearMap.congr_fun (prin_unit h₀ hϑ.2).1 (ϑ.repr 1)
  rw [← ϑ.repr_self, coordinateProduct_repr, mul_one, LinearMap.id_apply] at h1
  exact ⟨h₀, ϑ.repr.injective h1⟩

/-- Property. The middle cluster algebra of `A_prin` is unique: the linear map that sends the theta
functions of one to those of another is an isomorphism of algebras, for any two diagrams that
represent the cluster diagram. -/
theorem prin_unique {𝔇' : ScatteringDiagram (principalCoefficientMatrix B d) k}
    {h' : 𝔇'.IsClusterDiagram (Sum.elim d d)} {M' : Type*} [CommRing M'] [Algebra k M']
    {Θ : Set (ι ⊕ ι → ℤ)} {ϑ : Module.Basis Θ k M} {ϑ' : Module.Basis Θ k M'}
    (hϑ : IsMiddleAlgebraPrin 𝔇 h ϑ) (hϑ' : IsMiddleAlgebraPrin 𝔇' h' ϑ') :
    ∃ e : M ≃ₐ[k] M', ∀ p, e (ϑ p) = ϑ' p :=
  exists_algEquiv
    (isMiddleProductPrin_unique ((independent_of_diagram (h := h) h').2.1 hϑ.2) hϑ'.2)

/-- The product with the theta function of `(0, n)` moves the indices by `n`. -/
theorem translate_repr {ϑ : Module.Basis (thetaPrin h) k M} (hϑ : IsMiddleAlgebraPrin 𝔇 h ϑ)
    {n : ι → ℤ} {p : thetaPrin h} (hp : p.1 = Sum.elim (0 : ι → ℤ) n) (x : M) :
    translate h n (ϑ.repr x) = ϑ.repr (ϑ p * x) := by
  obtain ⟨h₀, -⟩ := exists_prin h
  rw [← prin_single_translate h hϑ.2 h₀ n (ϑ.repr x), ← coordinateProduct_repr, ϑ.repr_self]
  obtain ⟨g, l, hg⟩ : ∃ g l, (⟨0, h₀⟩ : thetaPrin h) = lift h g l := ⟨_, _, eq_lift h _⟩
  obtain ⟨hg0, rfl⟩ := Sum.elim_eq_iff.1
    ((congrArg Subtype.val hg).symm.trans Sum.elim_zero_zero.symm)
  rw [hg, translate_single_lift, zero_add]
  exact congrArg (fun q => coordinateProduct ϑ (Finsupp.single q 1) (ϑ.repr x))
    (Subtype.ext ((congrArg (Sum.elim · n) hg0).trans hp.symm))

/-- Property. The middle cluster algebra of `A_prin` is an algebra over `k[N]`: the theta function
of `(0, n)` is the character `z ^ n`, and it moves the index of every theta function by `n`. -/
theorem prin_character {Θ : Set (ι ⊕ ι → ℤ)} {ϑ : Module.Basis Θ k M}
    (hϑ : IsMiddleAlgebraPrin 𝔇 h ϑ) (n : ι → ℤ) (p q r : Θ)
    (hp : p.1 = Sum.elim (0 : ι → ℤ) n) (hr : r.1 = p.1 + q.1) : ϑ p * ϑ q = ϑ r := by
  obtain rfl : Θ = thetaPrin h := hϑ.1
  refine ϑ.repr.injective ?_
  obtain ⟨g, l, rfl⟩ : ∃ g l, q = lift h g l := ⟨_, _, eq_lift h q⟩
  rw [← translate_repr h hϑ hp, ϑ.repr_self, ϑ.repr_self, translate_single_lift]
  refine congrArg (Finsupp.single · 1) (Subtype.ext (hr.trans ?_).symm)
  simp [hp, lift, ← Sum.elim_add_add, add_comm]

/-- Value. Theta functions of the positive chamber, the cluster monomials of the seed, multiply as
monomials. -/
theorem prin_monomials {Θ : Set (ι ⊕ ι → ℤ)} {ϑ : Module.Basis Θ k M}
    (hϑ : IsMiddleAlgebraPrin 𝔇 h ϑ) (p q r : Θ) (hp : p.1 ∈ chamberPoints ex)
    (hq : q.1 ∈ chamberPoints ex) (hr : r.1 = p.1 + q.1) : ϑ p * ϑ q = ϑ r := by
  classical
  refine ϑ.repr.injective (Finsupp.ext fun s => ?_)
  rw [ϑ.repr_self, Finsupp.single_apply, ← coordinateProduct_single]
  refine ((hϑ.2.2.2 p q s).unique (chamber_constant (h := h) hp hq s.1)).trans ?_
  exact if_congr (by rw [← hr, eq_comm, Subtype.ext_iff]) rfl rfl

/-- Non-example. The theta functions cannot be rescaled by a constant other than `1`. -/
theorem prin_not_scaled {Θ : Set (ι ⊕ ι → ℤ)} {ϑ ϑ' : Module.Basis Θ k M}
    (hϑ : IsMiddleAlgebraPrin 𝔇 h ϑ) {c : k} (hc : c ≠ 1) (hϑ' : ∀ p, ϑ' p = c • ϑ p) :
    ¬ IsMiddleAlgebraPrin 𝔇 h ϑ' := fun H => by
  obtain ⟨h₀, h1⟩ := prin_one h hϑ
  obtain ⟨_, h2⟩ := prin_one h H
  rw [hϑ', ← h1] at h2
  exact hc (by simpa using congrArg (fun x => ϑ.repr x ⟨0, h₀⟩) h2)

end Prin

section Torus

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
  {k : Type*} [Field k] [CharZero k] {d : ι → ℕ+}
  {𝔇 : ScatteringDiagram (principalCoefficientMatrix B d) k}
  (h : 𝔇.IsClusterDiagram (Sum.elim d d))
  {M M' : Type*} [CommRing M] [Algebra k M] [CommRing M'] [Algebra k M']
  (t : Representation k (Multiplicative (ι → ℤ)) k) (σ : (ι → ℤ) → ι → ℤ)

/-- Link. The definition of the source: the basis is labelled by the projection of `Θ` to `M°`, and
the coefficients of the products of its elements are the structure constants of `A_t`. -/
theorem a_iff {Θ : Set (ι → ℤ)} (ϑ : Module.Basis Θ k M) :
    IsMiddleAlgebraA 𝔇 h ϑ t σ ↔ Θ = thetaA h ∧ ∀ p q r : Θ,
      𝔇.HasAStructureConstant h p.1 q.1 r.1 (ϑ.repr (ϑ p * ϑ q) r) t σ := by
  constructor
  · rintro ⟨hΘ, h1⟩
    refine ⟨hΘ, fun p q r => ?_⟩
    rw [← coordinateProduct_single]
    exact h1.2.2 p q r
  · rintro ⟨rfl, h1⟩
    obtain ⟨mul, hmul, -⟩ := exists_a_torus h t σ
    have e : coordinateProduct ϑ = mul := bilinear_ext fun p q r => by
      rw [coordinateProduct_single]
      exact hasAStructureConstant_unique (h1 p q r) (hmul.2.2 p q r)
    exact ⟨rfl, e ▸ hmul⟩

/-- Property. The middle cluster algebra of `A_t` exists for every seed, every point `t` and every
section. -/
theorem exists_middleAlgebraA {ι : Type v} [Fintype ι] [DecidableEq ι] {ex : Finset ι}
    {B : Matrix ι ex ℤ} {k : Type u} [Field k] [CharZero k] {d : ι → ℕ+}
    {𝔇 : ScatteringDiagram (principalCoefficientMatrix B d) k}
    (h : 𝔇.IsClusterDiagram (Sum.elim d d)) (t : Representation k (Multiplicative (ι → ℤ)) k)
    (σ : (ι → ℤ) → ι → ℤ) :
    ∃ (M : Type (max u v)) (_ : CommRing M) (_ : Algebra k M)
      (ϑ : Module.Basis (thetaA h) k M), IsMiddleAlgebraA 𝔇 h ϑ t σ := by
  obtain ⟨h₀, mul, hmul, -, -, hone⟩ := exists_prin h
  obtain ⟨mulA, hmulA, hassoc, hcomm, hhom, hsurj, -⟩ := exists_a_torus h t σ
  obtain ⟨M, hR, hA, ϑ, rfl⟩ := exists_algebra mulA
    (specialize h t σ (Finsupp.single ⟨0, h₀⟩ 1)) hassoc hcomm fun u => by
      obtain ⟨u, rfl⟩ := hsurj u
      rw [← hhom hmul, hone]
  exact ⟨M, hR, hA, ϑ, rfl, hmulA⟩

/-- Property. The middle cluster algebra of `A_t` is unique. -/
theorem a_unique {𝔇' : ScatteringDiagram (principalCoefficientMatrix B d) k}
    {h' : 𝔇'.IsClusterDiagram (Sum.elim d d)} {Θ : Set (ι → ℤ)} {ϑ : Module.Basis Θ k M}
    {ϑ' : Module.Basis Θ k M'} (hϑ : IsMiddleAlgebraA 𝔇 h ϑ t σ)
    (hϑ' : IsMiddleAlgebraA 𝔇' h' ϑ' t σ) : ∃ e : M ≃ₐ[k] M', ∀ p, e (ϑ p) = ϑ' p :=
  exists_algEquiv
    (isMiddleProductA_unique ((independent_of_diagram (h := h) h').2.2 t σ hϑ.2) hϑ'.2)

/-- Property. Another section `σ'` multiplies each theta function `ϑ_p` of `A_t` by the value at `t`
of the character `z ^ (σ' p - σ p)`. -/
theorem a_change_section {Θ : Set (ι → ℤ)} {ϑ ϑ' : Module.Basis Θ k M}
    (hϑ : IsMiddleAlgebraA 𝔇 h ϑ t σ) (σ' : (ι → ℤ) → ι → ℤ)
    (hϑ' : ∀ p, ϑ' p = t (.ofAdd (σ' p.1 - σ p.1)) 1 • ϑ p) : IsMiddleAlgebraA 𝔇 h ϑ' t σ' := by
  have ht (a b : ι → ℤ) (c : k) : t (.ofAdd (a + b)) c = t (.ofAdd a) 1 * t (.ofAdd b) c := by
    rw [ofAdd_add, map_mul, Module.End.mul_apply, ← mul_one (t (.ofAdd b) c), ← smul_eq_mul,
      map_smul, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
  have h1 (a : ι → ℤ) : t (.ofAdd a) 1 * t (.ofAdd (-a)) 1 = 1 := by
    rw [← ht, add_neg_cancel, ofAdd_zero, map_one t, Module.End.one_apply]
  let w (p : Θ) : kˣ := ⟨_, _, h1 (σ' p.1 - σ p.1), (mul_comm _ _).trans (h1 _)⟩
  obtain rfl : ϑ' = ϑ.unitsSMul w := Module.Basis.eq_of_apply_eq fun p => by
    rw [hϑ', Module.Basis.unitsSMul_apply, Units.smul_def]
  rw [a_iff] at hϑ ⊢
  refine ⟨hϑ.1, fun p q r => ?_⟩
  convert change_section h (hϑ.2 p q r) σ' using 1
  have hc := ht (-(σ' r.1 - σ r.1)) 0 (ϑ.repr (ϑ p * ϑ q) r)
  rw [add_zero, ofAdd_zero, map_one t, Module.End.one_apply] at hc
  rw [sub_eq_add_neg, ht, ht, hc, Module.Basis.repr_unitsSMul, Module.Basis.unitsSMul_apply,
    Module.Basis.unitsSMul_apply, smul_mul_smul_comm, Units.smul_def, Units.smul_def, map_smul,
    Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  simp only [w, Units.val_mul, Units.inv_mk]
  ring

/-- Property. For `A`, where the point `t` is `1`, all sections have the same theta functions. -/
theorem a_iff_section {Θ : Set (ι → ℤ)} {ϑ : Module.Basis Θ k M} (σ' : (ι → ℤ) → ι → ℤ) :
    IsMiddleAlgebraA 𝔇 h ϑ 1 σ ↔ IsMiddleAlgebraA 𝔇 h ϑ 1 σ' :=
  ⟨fun hϑ => a_change_section h 1 σ hϑ σ' fun p => (one_smul k (ϑ p)).symm,
    fun hϑ => a_change_section h 1 σ' hϑ σ fun p => (one_smul k (ϑ p)).symm⟩

/-- Link. `mid(A_t)` is `mid(A_prin) ⊗_{k[N]} k`: there is a surjective homomorphism of algebras
from `mid(A_prin)` that puts the values at `t` for the characters, and its kernel is generated by
the elements `z ^ n - z ^ n (t)`. -/
theorem a_specialization {Θ : Set (ι ⊕ ι → ℤ)} {Θ' : Set (ι → ℤ)} {ϑ : Module.Basis Θ k M}
    {ϑ' : Module.Basis Θ' k M'} (hϑ : IsMiddleAlgebraPrin 𝔇 h ϑ)
    (hϑ' : IsMiddleAlgebraA 𝔇 h ϑ' t σ) :
    ∃ f : M →ₐ[k] M', Function.Surjective f ∧
      (∀ (p : Θ) (q : Θ') (n : ι → ℤ), p.1 = Sum.elim q.1 n →
        f (ϑ p) = t (.ofAdd (n - σ q.1)) 1 • ϑ' q) ∧
      RingHom.ker f = Ideal.span {x | ∃ (n : ι → ℤ) (p : Θ), p.1 = Sum.elim (0 : ι → ℤ) n ∧
        x = ϑ p - algebraMap k M (t (.ofAdd n) 1)} := by
  obtain rfl : Θ = thetaPrin h := hϑ.1
  obtain rfl : Θ' = thetaA h := hϑ'.1
  obtain ⟨mulA, hmulA, -, -, hhom, hsurj, hker⟩ := exists_a_torus h t σ
  obtain rfl := isMiddleProductA_unique hϑ'.2 hmulA
  have hone : specialize h t σ (ϑ.repr 1) = ϑ'.repr 1 := by
    obtain ⟨w, hw⟩ := hsurj (ϑ'.repr 1)
    have h1 := hhom hϑ.2 (ϑ.repr 1) w
    rw [← ϑ.repr.apply_symm_apply w, coordinateProduct_repr, one_mul, ϑ.repr.apply_symm_apply, hw,
      ← ϑ'.repr.apply_symm_apply (specialize h t σ (ϑ.repr 1)), coordinateProduct_repr,
      mul_one] at h1
    rw [h1, ϑ'.repr.apply_symm_apply]
  obtain ⟨f, hf⟩ := exists_algHom ϑ ϑ' (specialize h t σ) hone (hhom hϑ.2)
  refine ⟨f, fun y => ?_, fun p q n hp => ?_, ?_⟩
  · obtain ⟨w, hw⟩ := hsurj (ϑ'.repr y)
    exact ⟨ϑ.repr.symm w, ϑ'.repr.injective (by rw [hf, ϑ.repr.apply_symm_apply, hw])⟩
  · refine ϑ'.repr.injective ?_
    rw [hf, ϑ.repr_self, show p = lift h q n from Subtype.ext hp, specialize_single_lift, map_smul,
      ϑ'.repr_self, Finsupp.smul_single_one]
  · obtain ⟨h₀, -⟩ := exists_prin h
    have hx : ∀ (n : ι → ℤ) (p : thetaPrin h), p.1 = Sum.elim (0 : ι → ℤ) n → ∀ u : M,
        ϑ.repr ((ϑ p - algebraMap k M (t (.ofAdd n) 1)) * u) =
          translate h n (ϑ.repr u) - t (.ofAdd n) 1 • ϑ.repr u := fun n p hp u => by
      rw [translate_repr h hϑ hp, sub_mul, map_sub, ← Algebra.smul_def, map_smul]
    refine le_antisymm (fun x hx' => ?_) (Ideal.span_le.2 ?_)
    · have hmem : ϑ.repr x ∈ LinearMap.ker (specialize h t σ) := by
        rw [LinearMap.mem_ker, ← hf, RingHom.mem_ker.1 hx', map_zero]
      rw [hker] at hmem
      rw [← ϑ.repr.symm_apply_apply x]
      generalize ϑ.repr x = y at hmem ⊢
      induction hmem using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨n, u, rfl⟩ := hw
        obtain ⟨u, rfl⟩ := ϑ.repr.surjective u
        rw [← hx n (lift h ⟨0, 0, by rwa [Sum.elim_zero_zero]⟩ n) rfl, ϑ.repr.symm_apply_apply]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨n, _, rfl, rfl⟩)
      | zero => simp
      | add v w _ _ hv hw => rw [map_add]; exact Ideal.add_mem _ hv hw
      | smul c v _ hv =>
        rw [map_smul, Algebra.smul_def]
        exact Ideal.mul_mem_left _ _ hv
    · rintro _ ⟨n, p, hp, rfl⟩
      refine RingHom.mem_ker.2 (ϑ'.repr.injective ?_)
      rw [hf, ← mul_one (ϑ p - _), hx n p hp, map_sub, specialize_translate, map_smul, sub_self,
        map_zero]

/-- Property. If the section maps `0` to `(0, 0)`, then `ϑ_0` is the unit of `mid(A_t)`. -/
theorem a_one {Θ : Set (ι → ℤ)} {ϑ : Module.Basis Θ k M} (hσ : σ 0 = 0)
    (hϑ : IsMiddleAlgebraA 𝔇 h ϑ t σ) : ∃ h₀ : 0 ∈ Θ, ϑ ⟨0, h₀⟩ = 1 := by
  obtain ⟨N, _, _, θ, hθ⟩ := exists_middleAlgebraPrin h
  obtain ⟨h₀, h1⟩ := prin_one h hθ
  have h₀' : 0 ∈ Θ := hϑ.1 ▸ ⟨0, by rwa [Sum.elim_zero_zero]⟩
  obtain ⟨f, -, hf, -⟩ := a_specialization h t σ hθ hϑ
  have h2 := hf ⟨0, h₀⟩ ⟨0, h₀'⟩ 0 Sum.elim_zero_zero.symm
  rw [h1, map_one] at h2
  exact ⟨h₀', by simpa [hσ] using h2.symm⟩

end Torus

section WeightZero

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {k : Type*} [Field k] [CharZero k]
  {d : ι → ℕ+} {s : CoordinateSeed ι} {hd : ∀ i, s.d i = (d i : ℕ)}
  {hex : ∀ i, i ∈ ex ↔ i ∉ s.frozen} {P : Matrix ι ι ℤ}
  {hP : ∀ i j, i ∉ s.frozen ∨ j ∉ s.frozen → (P i j : ℚ) = s.ε j i}
  {𝔇 : ScatteringDiagram (principalCoefficientMatrix
    (Matrix.of fun i (j : ex) => dualBasisPoint d (fun a => P a j) i) d) k}
  (h : 𝔇.IsClusterDiagram (Sum.elim d d))
  {M M' : Type*} [CommRing M] [Algebra k M] [CommRing M'] [Algebra k M']

/-- Link. The definition of the source: the basis is labelled by the points of weight `0` of `Θ`,
and the coefficients of the products of its elements are the structure constants there. -/
theorem x_iff {Θ : Set (ι → ℤ)} (ϑ : Module.Basis Θ k M) :
    IsMiddleAlgebraX s hd hex P hP 𝔇 h ϑ ↔ Θ = thetaX s hd P hP h ∧ ∀ a b c : Θ,
      𝔇.HasStructureConstant (Sum.elim d d) (xTropicalPoint s d hd P hP a.1)
        (xTropicalPoint s d hd P hP b.1) (xTropicalPoint s d hd P hP c.1)
        (ϑ.repr (ϑ a * ϑ b) c) := by
  constructor
  · rintro ⟨hΘ, h1⟩
    refine ⟨hΘ, fun a b c => ?_⟩
    rw [← coordinateProduct_single]
    exact h1.2.2 a b c
  · rintro ⟨rfl, h1⟩
    obtain ⟨-, mul, hmul, -⟩ := exists_x (hex := hex) h
    have e : coordinateProduct ϑ = mul := bilinear_ext fun a b c => by
      rw [coordinateProduct_single]
      exact (h1 a b c).unique (hmul.2.2 a b c)
    exact ⟨rfl, e ▸ hmul⟩

/-- Property. The middle cluster algebra of `X` exists for every seed. -/
theorem exists_middleAlgebraX {ι : Type v} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {k : Type u}
    [Field k] [CharZero k] {d : ι → ℕ+} {s : CoordinateSeed ι} {hd : ∀ i, s.d i = (d i : ℕ)}
    {hex : ∀ i, i ∈ ex ↔ i ∉ s.frozen} {P : Matrix ι ι ℤ}
    {hP : ∀ i j, i ∉ s.frozen ∨ j ∉ s.frozen → (P i j : ℚ) = s.ε j i}
    {𝔇 : ScatteringDiagram (principalCoefficientMatrix
      (Matrix.of fun i (j : ex) => dualBasisPoint d (fun a => P a j) i) d) k}
    (h : 𝔇.IsClusterDiagram (Sum.elim d d)) :
    ∃ (M : Type (max u v)) (_ : CommRing M) (_ : Algebra k M)
      (ϑ : Module.Basis (thetaX s hd P hP h) k M), IsMiddleAlgebraX s hd hex P hP 𝔇 h ϑ := by
  obtain ⟨h₀, mul, hmul, hassoc, hcomm, hone⟩ := exists_x (hex := hex) h
  obtain ⟨M, hR, hA, ϑ, rfl⟩ := exists_algebra mul _ hassoc hcomm hone
  exact ⟨M, hR, hA, ϑ, rfl, hmul⟩

/-- Property. The unit of `mid(X)` is `ϑ_0`. -/
theorem x_one {Θ : Set (ι → ℤ)} {ϑ : Module.Basis Θ k M}
    (hϑ : IsMiddleAlgebraX s hd hex P hP 𝔇 h ϑ) : ∃ h₀ : 0 ∈ Θ, ϑ ⟨0, h₀⟩ = 1 := by
  obtain rfl : Θ = thetaX s hd P hP h := hϑ.1
  obtain ⟨h₀, mul, hmul, -, -, hone⟩ := exists_x (hex := hex) h
  obtain rfl := isMiddleProductX_unique hϑ.2 hmul
  refine ⟨h₀, ϑ.repr.injective ?_⟩
  rw [← hone (ϑ.repr 1), ← ϑ.repr_self, coordinateProduct_repr, mul_one]

/-- Property. The middle cluster algebra of `X` is unique. -/
theorem x_unique {𝔇' : ScatteringDiagram (principalCoefficientMatrix
      (Matrix.of fun i (j : ex) => dualBasisPoint d (fun a => P a j) i) d) k}
    {h' : 𝔇'.IsClusterDiagram (Sum.elim d d)} {Θ : Set (ι → ℤ)} {ϑ : Module.Basis Θ k M}
    {ϑ' : Module.Basis Θ k M'} (hϑ : IsMiddleAlgebraX s hd hex P hP 𝔇 h ϑ)
    (hϑ' : IsMiddleAlgebraX s hd hex P hP 𝔇' h' ϑ') : ∃ e : M ≃ₐ[k] M', ∀ p, e (ϑ p) = ϑ' p :=
  exists_algEquiv (isMiddleProductX_unique (x_independent_of_diagram h h' hϑ.2) hϑ'.2)

/-- Link. `mid(X)` is the part of `mid(A_prin)` that is invariant under the torus `T_N°`: it embeds
as the subalgebra spanned by the theta functions of the points `(m, n)` of weight
`m - p*(n) = 0`. -/
theorem x_inclusion {Θ : Set (ι ⊕ ι → ℤ)} {Θ' : Set (ι → ℤ)} {ϑ : Module.Basis Θ k M}
    {ϑ' : Module.Basis Θ' k M'} (hϑ : IsMiddleAlgebraPrin 𝔇 h ϑ)
    (hϑ' : IsMiddleAlgebraX s hd hex P hP 𝔇 h ϑ') :
    ∃ f : M' →ₐ[k] M, Function.Injective f ∧
      (∀ (p : Θ) (n : Θ'), p.1 = Sum.elim (-(P *ᵥ n.1)) (-n.1) → f (ϑ' n) = ϑ p) ∧
      Subalgebra.toSubmodule f.range =
        Submodule.span k (ϑ '' {p | p.1 ∘ Sum.inl - P *ᵥ (p.1 ∘ Sum.inr) = 0}) := by
  obtain rfl : Θ = thetaPrin h := hϑ.1
  obtain rfl : Θ' = thetaX s hd P hP h := hϑ'.1
  obtain ⟨⟨hinj, hrange⟩, hmul⟩ := inclusion_mul h hϑ.2 hϑ'.2
  set ξ : thetaX s hd P hP h → thetaPrin h := fun n => ⟨Sum.elim (-(P *ᵥ n.1)) (-n.1), n.2⟩
  have hξ : ∀ n c, Finsupp.lmapDomain k k ξ (Finsupp.single n c) = Finsupp.single (ξ n) c :=
    fun n c => by rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  have hone : Finsupp.lmapDomain k k ξ (ϑ'.repr 1) = ϑ.repr 1 := by
    obtain ⟨h₀, h1⟩ := prin_one h hϑ
    obtain ⟨h₀', h1'⟩ := x_one h hϑ'
    rw [← h1, ← h1', ϑ.repr_self, ϑ'.repr_self, hξ]
    exact congrArg (Finsupp.single · 1) (Subtype.ext (by simp [ξ]))
  obtain ⟨f, hf⟩ := exists_algHom ϑ' ϑ (Finsupp.lmapDomain k k ξ) hone hmul
  have hfξ : ∀ n, f (ϑ' n) = ϑ (ξ n) := fun n =>
    ϑ.repr.injective (by rw [hf, ϑ.repr_self, ϑ'.repr_self, hξ])
  refine ⟨f, fun x y hxy => ?_, fun p n hp => ?_, ?_⟩
  · refine ϑ'.repr.injective (Finsupp.mapDomain_injective hinj ?_)
    rw [← Finsupp.lmapDomain_apply k k, ← Finsupp.lmapDomain_apply k k, ← hf, ← hf, hxy]
  · rw [hfξ]
    exact congrArg ϑ (Subtype.ext hp.symm)
  · rw [← hrange, ← Set.range_comp, show ϑ ∘ ξ = f.toLinearMap ∘ ϑ' from funext fun n =>
      (hfξ n).symm, Set.range_comp, ← Submodule.map_span, ϑ'.span_eq, Submodule.map_top]
    rfl

end WeightZero

section Laurent

/-- Example. A seed without exchangeable indices has the diagram without walls, and the middle
cluster algebra of its `A_prin` is the ring of Laurent polynomials, with the monomials of `M° ⊕ N`
as theta functions. -/
theorem laurent_isMiddleAlgebraPrin (n : ℕ) (d : Fin n → ℕ+) :
    ∃ (𝔇 : ScatteringDiagram (principalCoefficientMatrix
        (0 : Matrix (Fin n) (∅ : Finset (Fin n)) ℤ) d) ℚ)
      (h : 𝔇.IsClusterDiagram (Sum.elim d d)), 𝔇.walls = ∅ ∧
        IsMiddleAlgebraPrin 𝔇 h ((AddMonoidAlgebra.basis (Fin n ⊕ Fin n → ℤ) ℚ).reindex
          (Equiv.Set.univ _).symm) := by
  classical
  obtain ⟨𝔇, h, hw, hΘ, -⟩ := laurent_built n d
  have hall : ∀ g : Fin n ⊕ Fin n → ℤ, g ∈ chamberPoints (∅ : Finset (Fin n)) :=
    fun g i hi => absurd hi (Finset.notMem_empty i)
  refine ⟨𝔇, h, hw, (prin_iff h _).2 ⟨hΘ ▸ (Set.eq_univ_of_forall hall).symm, fun p q r => ?_⟩⟩
  convert chamber_constant (h := h) (hall p.1) (hall q.1) r.1 using 1
  simp only [Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply,
    AddMonoidAlgebra.basis_apply, AddMonoidAlgebra.single_mul_single, mul_one, Equiv.symm_symm,
    Equiv.Set.univ_apply]
  rw [← AddMonoidAlgebra.basis_apply, Module.Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

end Laurent

section ExchangeRelation

variable {𝔇 : ScatteringDiagram (principalCoefficientMatrix frozenPairDataMatrix fun _ => 1) ℚ}
  (h : 𝔇.IsClusterDiagram frozenPairMultipliers) {M : Type} [CommRing M] [Algebra ℚ M]

/-- Value. In `mid(A_prin)` of the seed the theta functions of `(-1, 0; 0, 0)` and `(1, 0; 0, 0)`
satisfy the exchange relation: their product is `1` plus that of `(0, 1; 1, 0)`. -/
theorem prin_exchange_relation {Θ : Set (Fin 2 ⊕ Fin 2 → ℤ)} {ϑ : Module.Basis Θ ℚ M}
    (hϑ : IsMiddleAlgebraPrin 𝔇 h ϑ) : ∃ p q v : Θ, p.1 = Sum.elim ![-1, 0] 0 ∧
      q.1 = Sum.elim ![1, 0] 0 ∧ v.1 = Sum.elim ![0, 1] ![1, 0] ∧ ϑ p * ϑ q = 1 + ϑ v := by
  obtain rfl : Θ = frozenPairThetaPrin h := hϑ.1
  obtain ⟨mul, p, q, o, v, hmul, hp, hq, ho, hv, e⟩ := prin_exchange h
  obtain rfl := isMiddleProductPrin_unique hϑ.2 hmul
  obtain ⟨h₀, h1⟩ := prin_one h hϑ
  refine ⟨p, q, v, hp, hq, hv, ϑ.repr.injective ?_⟩
  rw [← coordinateProduct_single, e, map_add, ← h1, ϑ.repr_self, ϑ.repr_self,
    show o = ⟨0, h₀⟩ from Subtype.ext ho]

/-- Value. In `mid(A)` of the seed `ϑ_(-1, 0) * ϑ_(1, 0) = 1 + ϑ_(0, 1)`. -/
theorem a_exchange_relation {Θ : Set (Fin 2 → ℤ)} {ϑ : Module.Basis Θ ℚ M}
    (hϑ : IsMiddleAlgebraA 𝔇 h ϑ) : ∃ p q v : Θ, p.1 = ![-1, 0] ∧ q.1 = ![1, 0] ∧ v.1 = ![0, 1] ∧
      ϑ p * ϑ q = 1 + ϑ v := by
  obtain rfl : Θ = frozenPairThetaA h := hϑ.1.trans (Set.ext thetaA_eq_image)
  obtain ⟨mul, p, q, o, v, hmul, hp, hq, ho, hv, e⟩ := a_exchange h
  obtain rfl := isMiddleProductA_unique hϑ.2 hmul
  obtain ⟨h₀, h1⟩ := a_one h 1 0 rfl hϑ
  refine ⟨p, q, v, hp, hq, hv, ϑ.repr.injective ?_⟩
  rw [← coordinateProduct_single, e, map_add, ← h1, ϑ.repr_self, ϑ.repr_self,
    show o = ⟨0, h₀⟩ from Subtype.ext (ho.trans (by simp))]

/-- Value. In `mid(A_t)` over the point `t = (τ₀, τ₁)`, with the lifts `(m, m)`, the exchange
relation is `ϑ_(-1, 0) * ϑ_(1, 0) = 1 + (τ₀ / τ₁) * ϑ_(0, 1)`. -/
theorem a_exchange_relation_torus (τ : Fin 2 → ℚˣ) {Θ : Set (Fin 2 → ℤ)} {ϑ : Module.Basis Θ ℚ M}
    (hϑ : IsMiddleAlgebraA 𝔇 h ϑ (FurtherTheory.torusPoint τ) id) : ∃ p q v : Θ,
      p.1 = ![-1, 0] ∧ q.1 = ![1, 0] ∧ v.1 = ![0, 1] ∧
        ϑ p * ϑ q = 1 + ((τ 0 : ℚ) / τ 1) • ϑ v := by
  obtain rfl : Θ = frozenPairThetaA h := hϑ.1.trans (Set.ext thetaA_eq_image)
  obtain ⟨mul, p, q, o, v, hmul, hp, hq, ho, hv, e⟩ := a_exchange_torus h τ
  obtain rfl := isMiddleProductA_unique hϑ.2 hmul
  obtain ⟨h₀, h1⟩ := a_one h _ id rfl hϑ
  refine ⟨p, q, v, hp, hq, hv, ϑ.repr.injective ?_⟩
  rw [← coordinateProduct_single, e, map_add, ← h1, map_smul, ϑ.repr_self, ϑ.repr_self,
    show o = ⟨0, h₀⟩ from Subtype.ext (ho.trans (by simp)), Finsupp.smul_single_one]

/-- Example. Over every point `t = (τ₀, τ₁)` there is the algebra `mid(A_t)` of the seed with the
lifts `(m, m)`, and this relation holds in it. -/
theorem exists_a_exchange_relation_torus (τ : Fin 2 → ℚˣ) :
    ∃ (M : Type) (_ : CommRing M) (_ : Algebra ℚ M) (Θ : Set (Fin 2 → ℤ)) (ϑ : Module.Basis Θ ℚ M),
      IsMiddleAlgebraA 𝔇 h ϑ (FurtherTheory.torusPoint τ) id ∧ ∃ p q o v : Θ,
        p.1 = ![-1, 0] ∧ q.1 = ![1, 0] ∧ o.1 = 0 ∧ v.1 = ![0, 1] ∧
          ϑ p * ϑ q = ϑ o + ((τ 0 : ℚ) / τ 1) • ϑ v := by
  obtain ⟨M, _, _, ϑ, hϑ⟩ := exists_middleAlgebraA h (FurtherTheory.torusPoint τ) id
  obtain ⟨p, q, v, hp, hq, hv, e⟩ := a_exchange_relation_torus h τ hϑ
  obtain ⟨h₀, h1⟩ := a_one h _ id rfl hϑ
  exact ⟨M, _, _, _, ϑ, hϑ, p, q, ⟨0, h₀⟩, v, hp, hq, rfl, hv, h1 ▸ e⟩

/-- Value. In `mid(X)` of the seed `ϑ_(0, -1) * ϑ_(0, 1) = 1 + ϑ_(-1, 0)`. -/
theorem x_exchange_relation {Θ : Set (Fin 2 → ℤ)} {ϑ : Module.Basis Θ ℚ M}
    (hϑ : IsMiddleAlgebraX frozenPairSeed frozenPairSeed_d frozenPairSeed_ex frozenPairForm
      frozenPairSeed_form 𝔇 h ϑ) : ∃ a b v : Θ, a.1 = ![0, -1] ∧ b.1 = ![0, 1] ∧
        v.1 = ![-1, 0] ∧ ϑ a * ϑ b = 1 + ϑ v := by
  obtain rfl : Θ = frozenPairThetaX h := hϑ.1
  obtain ⟨mul, p, q, o, v, hmul, hp, hq, ho, hv, e⟩ := x_exchange h
  obtain rfl := isMiddleProductX_unique hϑ.2 hmul
  obtain ⟨h₀, h1⟩ := x_one h hϑ
  refine ⟨p, q, v, hp, hq, hv, ϑ.repr.injective ?_⟩
  rw [← coordinateProduct_single, e, map_add, ← h1, ϑ.repr_self, ϑ.repr_self,
    show o = ⟨0, h₀⟩ from Subtype.ext (ho.trans (by simp))]

/-- Non-example. An algebra with a basis that multiplies as monomials, like the Laurent polynomials,
is not the middle cluster algebra of `A_prin` of this seed. -/
theorem not_monomial {Θ : Set (Fin 2 ⊕ Fin 2 → ℤ)} {ϑ : Module.Basis Θ ℚ M}
    (hϑ : ∀ p q r : Θ, r.1 = p.1 + q.1 → ϑ p * ϑ q = ϑ r) : ¬ IsMiddleAlgebraPrin 𝔇 h ϑ := by
  intro H
  obtain ⟨p, q, v, hp, hq, hv, e⟩ := prin_exchange_relation h H
  obtain ⟨h₀, h1⟩ := prin_one h H
  refine ϑ.ne_zero v (left_eq_add.1 (Eq.trans ?_ e))
  rw [hϑ p q ⟨0, h₀⟩ ?_, h1]
  rw [hp, hq, ← Sum.elim_add_add]
  funext i
  rcases i with i | i <;> fin_cases i <;> simp

/-- Non-example. The cluster monomials of the seed alone are no basis of the middle cluster algebra:
its basis is labelled by all of `Θ`. -/
theorem not_chamber {ϑ : Module.Basis (chamberPoints ({0} : Finset (Fin 2))) ℚ M} :
    ¬ IsMiddleAlgebraPrin 𝔇 h ϑ := fun H => chamber_ne_theta h H.1

/-- Non-example. An algebra with a basis that multiplies as monomials is not the middle cluster
algebra of `A` of this seed. -/
theorem a_not_monomial {Θ : Set (Fin 2 → ℤ)} {ϑ : Module.Basis Θ ℚ M}
    (hϑ : ∀ p q r : Θ, r.1 = p.1 + q.1 → ϑ p * ϑ q = ϑ r) : ¬ IsMiddleAlgebraA 𝔇 h ϑ := by
  intro H
  obtain ⟨p, q, v, hp, hq, hv, e⟩ := a_exchange_relation h H
  obtain ⟨h₀, h1⟩ := a_one h 1 0 rfl H
  refine ϑ.ne_zero v (left_eq_add.1 (Eq.trans ?_ e))
  rw [hϑ p q ⟨0, h₀⟩ (by ext i; fin_cases i <;> simp [hp, hq]), h1]

/-- Non-example. The algebra with its basis over one point of the torus is not that over another
point at which the character of the exchange relation has another value. -/
theorem a_not_other_point {τ τ' : Fin 2 → ℚˣ} (hτ : (τ 0 : ℚ) / τ 1 ≠ τ' 0 / τ' 1)
    {Θ : Set (Fin 2 → ℤ)} {ϑ : Module.Basis Θ ℚ M}
    (hϑ : IsMiddleAlgebraA 𝔇 h ϑ (FurtherTheory.torusPoint τ) id) :
    ¬ IsMiddleAlgebraA 𝔇 h ϑ (FurtherTheory.torusPoint τ') id := by
  intro H
  obtain ⟨p, q, v, hp, hq, hv, e⟩ := a_exchange_relation_torus h τ hϑ
  obtain ⟨p', q', v', hp', hq', hv', e'⟩ := a_exchange_relation_torus h τ' H
  obtain rfl : p = p' := Subtype.ext (hp.trans hp'.symm)
  obtain rfl : q = q' := Subtype.ext (hq.trans hq'.symm)
  obtain rfl : v = v' := Subtype.ext (hv.trans hv'.symm)
  have := add_left_cancel (e.symm.trans e')
  exact hτ (smul_left_injective ℚ (ϑ.ne_zero v) this)

/-- Non-example. An algebra with a basis that multiplies as monomials is not the middle cluster
algebra of `X` of this seed. -/
theorem x_not_monomial {Θ : Set (Fin 2 → ℤ)} {ϑ : Module.Basis Θ ℚ M}
    (hϑ : ∀ a b c : Θ, c.1 = a.1 + b.1 → ϑ a * ϑ b = ϑ c) :
    ¬ IsMiddleAlgebraX frozenPairSeed frozenPairSeed_d frozenPairSeed_ex frozenPairForm
      frozenPairSeed_form 𝔇 h ϑ := by
  intro H
  obtain ⟨a, b, v, ha, hb, hv, e⟩ := x_exchange_relation h H
  obtain ⟨h₀, h1⟩ := x_one h H
  refine ϑ.ne_zero v (left_eq_add.1 (Eq.trans ?_ e))
  rw [hϑ a b ⟨0, h₀⟩ (by ext i; fin_cases i <;> simp [ha, hb]), h1]

/-- Example. The diagram of the seed is built, with one wall, and over it there is the middle
cluster algebra of `A_prin`, in which the exchange relation holds. -/
theorem exchange_built_prin :
    ∃ (𝔇 : ScatteringDiagram (principalCoefficientMatrix frozenPairDataMatrix fun _ => 1) ℚ)
      (h : 𝔇.IsClusterDiagram frozenPairMultipliers) (M : Type) (_ : CommRing M) (_ : Algebra ℚ M)
      (Θ : Set (Fin 2 ⊕ Fin 2 → ℤ)) (ϑ : Module.Basis Θ ℚ M),
      (∃ W, 𝔇.walls = {W} ∧ W.series = 1 + PowerSeries.X) ∧ IsMiddleAlgebraPrin 𝔇 h ϑ ∧
        ∃ p q o v : Θ, p.1 = Sum.elim ![-1, 0] 0 ∧ q.1 = Sum.elim ![1, 0] 0 ∧ o.1 = 0 ∧
          v.1 = Sum.elim ![0, 1] ![1, 0] ∧ ϑ p * ϑ q = ϑ o + ϑ v := by
  obtain ⟨𝔇, h, ⟨W, hW, hf, -⟩, -⟩ := exchange_built
  obtain ⟨M, _, _, ϑ, hϑ⟩ := exists_middleAlgebraPrin h
  obtain ⟨h₀, h1⟩ := prin_one h hϑ
  obtain ⟨p, q, v, hp, hq, hv, e⟩ := prin_exchange_relation h hϑ
  exact ⟨𝔇, h, M, _, _, _, ϑ, ⟨W, hW, hf⟩, hϑ, p, q, ⟨0, h₀⟩, v, hp, hq, rfl, hv, h1 ▸ e⟩

/-- Example. Over the diagram of the seed there is the middle cluster algebra of `A`, in which the
exchange relation holds. -/
theorem exchange_built_a :
    ∃ (𝔇 : ScatteringDiagram (principalCoefficientMatrix frozenPairDataMatrix fun _ => 1) ℚ)
      (h : 𝔇.IsClusterDiagram frozenPairMultipliers) (M : Type) (_ : CommRing M) (_ : Algebra ℚ M)
      (Θ : Set (Fin 2 → ℤ)) (ϑ : Module.Basis Θ ℚ M), IsMiddleAlgebraA 𝔇 h ϑ ∧ ∃ p q o v : Θ,
        p.1 = ![-1, 0] ∧ q.1 = ![1, 0] ∧ o.1 = 0 ∧ v.1 = ![0, 1] ∧ ϑ p * ϑ q = ϑ o + ϑ v := by
  obtain ⟨𝔇, h, -⟩ := exchange_built
  obtain ⟨M, _, _, ϑ, hϑ⟩ := exists_middleAlgebraA h 1 0
  obtain ⟨h₀, h1⟩ := a_one h 1 0 rfl hϑ
  obtain ⟨p, q, v, hp, hq, hv, e⟩ := a_exchange_relation h hϑ
  exact ⟨𝔇, h, M, _, _, _, ϑ, hϑ, p, q, ⟨0, h₀⟩, v, hp, hq, rfl, hv, h1 ▸ e⟩

/-- Example. Over the diagram of the seed there is the middle cluster algebra of `X`, in which the
exchange relation holds. -/
theorem exchange_built_x :
    ∃ (𝔇 : ScatteringDiagram (principalCoefficientMatrix frozenPairDataMatrix fun _ => 1) ℚ)
      (h : 𝔇.IsClusterDiagram frozenPairMultipliers) (M : Type) (_ : CommRing M) (_ : Algebra ℚ M)
      (Θ : Set (Fin 2 → ℤ)) (ϑ : Module.Basis Θ ℚ M), IsMiddleAlgebraX frozenPairSeed
        frozenPairSeed_d frozenPairSeed_ex frozenPairForm frozenPairSeed_form 𝔇 h ϑ ∧
          ∃ a b o v : Θ, a.1 = ![0, -1] ∧ b.1 = ![0, 1] ∧ o.1 = 0 ∧ v.1 = ![-1, 0] ∧
            ϑ a * ϑ b = ϑ o + ϑ v := by
  obtain ⟨𝔇, h, -⟩ := exchange_built
  obtain ⟨M, _, _, ϑ, hϑ⟩ := exists_middleAlgebraX (s := frozenPairSeed)
    (hd := frozenPairSeed_d) (hex := frozenPairSeed_ex) (P := frozenPairForm)
    (hP := frozenPairSeed_form) h
  obtain ⟨h₀, h1⟩ := x_one h hϑ
  obtain ⟨a, b, c, ha, hb, hc, e⟩ := x_exchange_relation h hϑ
  exact ⟨𝔇, h, M, _, _, _, ϑ, hϑ, a, b, ⟨0, h₀⟩, c, ha, hb, rfl, hc, h1 ▸ e⟩

end ExchangeRelation

end FurtherTheorems.ThetaBases.MiddleAlgebraSanity

end
