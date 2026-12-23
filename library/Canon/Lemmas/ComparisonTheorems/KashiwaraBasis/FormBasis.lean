/-
The monomials as a basis of the integral form of the coordinate ring of `SL₂`.
-/
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.Form

/-!
# The basis of monomials of the integral form

The monomials `c ^ l a ^ m b ^ n` and `c ^ l d ^ m b ^ n` form a basis of `O_s(SL₂)` over every
commutative ring, indexed by the matrix coefficients of the simple modules of quantum `sl₂`.  This
file compares this basis over `ℤ[v, v⁻¹]`, over `ℚ(v)` and over the base changes of `ℤ[v, v⁻¹]`.

## Main definitions

* `ComparisonTheorems.KashiwaraBasis.monomialBasisOf`: the basis of monomials of an algebra isomorphic to
  `O_s(SL₂)`.

## Main results

* `ComparisonTheorems.KashiwaraBasis.coe_monomialBasisOf`: the basis over `ℤ[v, v⁻¹]` of the integral
  form is the basis over `ℚ(v)` of the coordinate ring.
* `ComparisonTheorems.KashiwaraBasis.range_one_tmul_monomialBasisOf`: the base change of the basis.
* `ComparisonTheorems.KashiwaraBasis.ringHom_ext_laurentInvUnit`: a homomorphism from `ℤ[v, v⁻¹]` is
  determined by the image of `v⁻¹`.
-/

open scoped TensorProduct

noncomputable section

namespace ComparisonTheorems.KashiwaraBasis

open QuantumGroup QuantumSlTwo

/-- A homomorphism from `ℤ[v, v⁻¹]` to a commutative ring is determined by the image of `v⁻¹`. -/
theorem ringHom_ext_laurentInvUnit {R : Type*} [CommRing R] {f g : laurentSubalgebra ℤ ℚ →+* R}
    (h : f laurentInvUnit = g laurentInvUnit) : f = g := by
  have h1 : Units.map (f : laurentSubalgebra ℤ ℚ →* R) laurentInvUnit =
      Units.map (g : laurentSubalgebra ℤ ℚ →* R) laurentInvUnit := Units.ext h
  have h2 : ∀ x (hx : x ∈ laurentSubalgebra ℤ ℚ), f ⟨x, hx⟩ = g ⟨x, hx⟩ := fun x hx => by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact congrArg (fun u : Rˣ => ((u⁻¹ : Rˣ) : R)) h1
      · exact h
    | algebraMap r =>
      have h3 : (⟨_, Subalgebra.algebraMap_mem _ r⟩ : laurentSubalgebra ℤ ℚ) = (r : ℤ) :=
        Subtype.ext (eq_intCast _ r)
      exact (congrArg f h3).trans ((map_intCast f r).trans
        ((congrArg g h3).trans (map_intCast g r)).symm)
    | add x y hx hy hx' hy' =>
      exact (map_add f ⟨x, hx⟩ ⟨y, hy⟩).trans
        ((congrArg₂ (· + ·) hx' hy').trans (map_add g ⟨x, hx⟩ ⟨y, hy⟩).symm)
    | mul x y hx hy hx' hy' =>
      exact (map_mul f ⟨x, hx⟩ ⟨y, hy⟩).trans
        ((congrArg₂ (· * ·) hx' hy').trans (map_mul g ⟨x, hx⟩ ⟨y, hy⟩).symm)
  exact RingHom.ext fun x => h2 x x.2

/-- The image of the basis of monomials under an isomorphism from `O_s(SL₂)`, as a basis indexed by
the matrix coefficients of the simple modules `V(n)`. -/
def monomialBasisOf {S : Type*} [CommRing S] {s : Sˣ} {B : Type*} [Ring B] [Algebra S B]
    (e : OqSL2 S s ≃ₐ[S] B) : Module.Basis WeylIndex S B :=
  ((OqSL2.monomialBasis S s).map e.toLinearEquiv).reindex
    (Equiv.ofBijective weylIndex weylIndex_bijective)

/-- The basis vector with the index of a monomial is the image of the monomial. -/
theorem monomialBasisOf_weylIndex {S : Type*} [CommRing S] {s : Sˣ} {B : Type*} [Ring B]
    [Algebra S B] (e : OqSL2 S s ≃ₐ[S] B) (i : (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)) :
    monomialBasisOf e (weylIndex i) = e (OqSL2.monomial S s i) := by
  have h : (Equiv.ofBijective weylIndex weylIndex_bijective).symm (weylIndex i) = i :=
    (Equiv.ofBijective weylIndex weylIndex_bijective).symm_apply_apply i
  rw [monomialBasisOf, Module.Basis.reindex_apply, h, Module.Basis.map_apply,
    OqSL2.coe_monomialBasis]
  rfl

/-- The members of the basis are the images of the monomials. -/
theorem range_monomialBasisOf {S : Type*} [CommRing S] {s : Sˣ} {B : Type*} [Ring B]
    [Algebra S B] (e : OqSL2 S s ≃ₐ[S] B) :
    Set.range (monomialBasisOf e) = e '' OqSL2.kashiwaraBasis S s := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨i, rfl⟩ := weylIndex_bijective.surjective t
    exact ⟨_, OqSL2.monomial_mem_kashiwaraBasis i, (monomialBasisOf_weylIndex e i).symm⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, rfl⟩ := OqSL2.exists_monomial_eq_of_mem_kashiwaraBasis hy
    exact ⟨_, monomialBasisOf_weylIndex e i⟩

/-- An isomorphism from a base change of `B` to `O_r(SL₂)` that sends the images of the four
generators of `O_s(SL₂)` to the generators sends the images of the monomials to the monomials. -/
theorem apply_one_tmul_monomial {S R : Type*} [CommRing S] [CommRing R] [Algebra S R] {s : Sˣ}
    {r : Rˣ} {B : Type*} [Ring B] [Algebra S B] (e : OqSL2 S s ≃ₐ[S] B)
    (Ξ : R ⊗[S] B ≃ₐ[R] OqSL2 R r) (ha : Ξ (1 ⊗ₜ e OqSL2.a) = OqSL2.a)
    (hb : Ξ (1 ⊗ₜ e OqSL2.b) = OqSL2.b) (hc : Ξ (1 ⊗ₜ e OqSL2.c) = OqSL2.c)
    (hd : Ξ (1 ⊗ₜ e OqSL2.d) = OqSL2.d) (i : (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)) :
    Ξ (1 ⊗ₜ e (OqSL2.monomial S s i)) = OqSL2.monomial R r i := by
  have h1 : ∀ (x y z : OqSL2 S s) (l m n : ℕ), Ξ (1 ⊗ₜ e (x ^ l * y ^ m * z ^ n)) =
      Ξ (1 ⊗ₜ e x) ^ l * Ξ (1 ⊗ₜ e y) ^ m * Ξ (1 ⊗ₜ e z) ^ n := fun x y z l m n => by
    rw [← map_pow, ← map_pow, ← map_pow, ← map_mul, ← map_mul]
    simp
  rcases i with ⟨l, m, n⟩ | ⟨l, m, n⟩
  · exact (h1 _ _ _ l m n).trans (by rw [ha, hb, hc]; rfl)
  · exact (h1 _ _ _ l (m + 1) n).trans (by rw [hb, hc, hd]; rfl)

/-- The base change of the basis of monomials is the set of the monomials. -/
theorem range_one_tmul_monomialBasisOf {S R : Type*} [CommRing S] [CommRing R] [Algebra S R]
    {s : Sˣ} {r : Rˣ} {B : Type*} [Ring B] [Algebra S B] (e : OqSL2 S s ≃ₐ[S] B)
    (Ξ : R ⊗[S] B ≃ₐ[R] OqSL2 R r) (ha : Ξ (1 ⊗ₜ e OqSL2.a) = OqSL2.a)
    (hb : Ξ (1 ⊗ₜ e OqSL2.b) = OqSL2.b) (hc : Ξ (1 ⊗ₜ e OqSL2.c) = OqSL2.c)
    (hd : Ξ (1 ⊗ₜ e OqSL2.d) = OqSL2.d) :
    Set.range (fun t => Ξ (1 ⊗ₜ monomialBasisOf e t)) = OqSL2.kashiwaraBasis R r := by
  have h1 : ∀ i, Ξ (1 ⊗ₜ monomialBasisOf e (weylIndex i)) = OqSL2.monomial R r i := fun i => by
    rw [monomialBasisOf_weylIndex, apply_one_tmul_monomial e Ξ ha hb hc hd]
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨i, rfl⟩ := weylIndex_bijective.surjective t
    change Ξ (1 ⊗ₜ monomialBasisOf e (weylIndex i)) ∈ _
    rw [h1]
    exact OqSL2.monomial_mem_kashiwaraBasis i
  · intro hx
    obtain ⟨i, rfl⟩ := OqSL2.exists_monomial_eq_of_mem_kashiwaraBasis hx
    exact ⟨_, h1 i⟩

section Form

variable {C : Type*} [Ring C] [Algebra (RatFunc ℚ) C]
  {Θ : OqSL2 (RatFunc ℚ) (genericParameter ℚ)⁻¹ ≃ₐ[RatFunc ℚ] C}
  {I : Subalgebra (laurentSubalgebra ℤ ℚ) C}
  {e : OqSL2 (laurentSubalgebra ℤ ℚ) laurentInvUnit ≃ₐ[laurentSubalgebra ℤ ℚ] I}
  (ha : (e OqSL2.a : C) = Θ OqSL2.a) (hb : (e OqSL2.b : C) = Θ OqSL2.b)
  (hc : (e OqSL2.c : C) = Θ OqSL2.c) (hd : (e OqSL2.d : C) = Θ OqSL2.d)

include ha hb hc hd

/-- An isomorphism from `O_{v⁻¹}(SL₂)` over `ℤ[v, v⁻¹]` to the integral form that agrees with `Θ` on
the generators agrees with `Θ` on the monomials. -/
theorem coe_apply_monomial (i : (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)) :
    (e (OqSL2.monomial _ _ i) : C) = Θ (OqSL2.monomial _ _ i) := by
  rcases i with ⟨l, m, n⟩ | ⟨l, m, n⟩
  · change (e (OqSL2.c ^ l * OqSL2.a ^ m * OqSL2.b ^ n) : C) =
      Θ (OqSL2.c ^ l * OqSL2.a ^ m * OqSL2.b ^ n)
    rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_mul, map_mul, map_pow, map_pow, map_pow,
      ← ha, ← hb, ← hc]
    rfl
  · change (e (OqSL2.c ^ l * OqSL2.d ^ (m + 1) * OqSL2.b ^ n) : C) =
      Θ (OqSL2.c ^ l * OqSL2.d ^ (m + 1) * OqSL2.b ^ n)
    rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_mul, map_mul, map_pow, map_pow, map_pow,
      ← hb, ← hc, ← hd]
    rfl

/-- The two bases of monomials, over `ℤ[v, v⁻¹]` and over `ℚ(v)`, have the same members. -/
theorem coe_monomialBasisOf (t : WeylIndex) :
    (monomialBasisOf e t : C) = monomialBasisOf Θ t := by
  obtain ⟨i, rfl⟩ := weylIndex_bijective.surjective t
  rw [monomialBasisOf_weylIndex, monomialBasisOf_weylIndex, coe_apply_monomial ha hb hc hd]

end Form

end ComparisonTheorems.KashiwaraBasis
