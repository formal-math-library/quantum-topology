/-
The integral form of the coordinate ring of `SL₂` and its base changes.
-/
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.IntegralSubalgebra
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.Uniqueness
import Canon.Lemmas.QuantumGroup.LaurentSubalgebra

/-!
# The integral form of the coordinate ring of `SL₂`

Let `C` be an algebra over `ℚ(v)` of linear forms on the quantum group `U` of `sl₂`, multiplied
through Kashiwara's coproduct, and let `Θ` be an isomorphism from `O_{v⁻¹}(SL₂)` to `C`.  Let `I` be
the subalgebra over `ℤ[v, v⁻¹]` of the elements of `C` that take values in `ℤ[v, v⁻¹]` on the
integral form `U_Z` of `U`.  Then `I` is `O_{v⁻¹}(SL₂)` over `ℤ[v, v⁻¹]`.  Its base change along
`ℤ[v, v⁻¹] → R`, `v⁻¹ ↦ q`, is `O_q(SL₂)` over `R`, and the monomials correspond to the monomials.

## Main results

* `ComparisonTheorems.KashiwaraBasis.exists_algEquiv_form`: the algebra `I` is `O_{v⁻¹}(SL₂)` over
  `ℤ[v, v⁻¹]`.
* `ComparisonTheorems.KashiwaraBasis.existsUnique_baseChange_form`,
  `ComparisonTheorems.KashiwaraBasis.image_baseChange_form`: its base changes.
-/

open scoped TensorProduct

noncomputable section

namespace ComparisonTheorems.KashiwaraBasis

open QuantumGroup QuantumSlTwo

/-- The unit `v⁻¹` of the ring `ℤ[v, v⁻¹]`. -/
def laurentInvUnit : (laurentSubalgebra ℤ ℚ)ˣ where
  val := ⟨_, genericParameter_inv_mem_laurentSubalgebra⟩
  inv := ⟨_, genericParameter_mem_laurentSubalgebra⟩
  val_inv := Subtype.ext (genericParameter ℚ).inv_mul
  inv_val := Subtype.ext (genericParameter ℚ).mul_inv

variable {D : QuantumSlTwo (genericParameter ℚ) →ₐ[RatFunc ℚ]
    QuantumSlTwo (genericParameter ℚ) ⊗[RatFunc ℚ] QuantumSlTwo (genericParameter ℚ)}
  {ρ : QuantumSlTwo (genericParameter ℚ) →ₐ[RatFunc ℚ] Matrix (Fin 2) (Fin 2) (RatFunc ℚ)}
  {C : Type*} [Ring C] [Algebra (RatFunc ℚ) C]
  {τ : C →ₗ[RatFunc ℚ] Module.Dual (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ))}
  {Θ : OqSL2 (RatFunc ℚ) (genericParameter ℚ)⁻¹ ≃ₐ[RatFunc ℚ] C}
  (h : IsPairing D ρ (τ ∘ₗ Θ.toLinearMap))
  {I : Subalgebra (laurentSubalgebra ℤ ℚ) C}
  (hI : ∀ φ, φ ∈ I ↔ ∀ u ∈ integralForm, τ φ u ∈ laurentSubalgebra ℤ ℚ)

include h hI

/-- The subalgebra of the integral linear forms is `O_{v⁻¹}(SL₂)` over `ℤ[v, v⁻¹]`. -/
theorem exists_algEquiv_form :
    ∃ e : OqSL2 (laurentSubalgebra ℤ ℚ) laurentInvUnit ≃ₐ[laurentSubalgebra ℤ ℚ] I,
      (e OqSL2.a : C) = Θ OqSL2.a ∧ (e OqSL2.b : C) = Θ OqSL2.b ∧
        (e OqSL2.c : C) = Θ OqSL2.c ∧ (e OqSL2.d : C) = Θ OqSL2.d := by
  refine exists_algEquiv_subalgebra laurentInvUnit (genericParameter ℚ)⁻¹ rfl
    Subtype.val_injective Θ I fun x => ?_
  rw [hI]
  refine (h.forall_apply_mem_iff x).trans (forall_congr' fun i => ?_)
  exact ⟨fun hi => ⟨⟨_, hi⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩

omit h hI in
/-- The elements of a subalgebra `I` whose images in `C` are the images under `Θ` of the monomials
are the monomials in the elements of `I` corresponding to the four generators. -/
theorem setOf_mem_image_kashiwaraBasis {a b c d : I} (ha : (a : C) = Θ OqSL2.a)
    (hb : (b : C) = Θ OqSL2.b) (hc : (c : C) = Θ OqSL2.c) (hd : (d : C) = Θ OqSL2.d) :
    {φ : I | (φ : C) ∈ Θ '' OqSL2.kashiwaraBasis _ _} =
      {x | ∃ l m n : ℕ, x = c ^ l * a ^ m * b ^ n} ∪
        {x | ∃ l m n : ℕ, 1 ≤ m ∧ x = c ^ l * d ^ m * b ^ n} := by
  have h1 : ∀ (x y z : I) (x' y' z' : OqSL2 (RatFunc ℚ) (genericParameter ℚ)⁻¹) (l m n : ℕ),
      (x : C) = Θ x' → (y : C) = Θ y' → (z : C) = Θ z' →
        ((x ^ l * y ^ m * z ^ n : I) : C) = Θ (x' ^ l * y' ^ m * z' ^ n) :=
    fun x y z x' y' z' l m n hx hy hz => by
      rw [map_mul, map_mul, map_pow, map_pow, map_pow, ← hx, ← hy, ← hz]
      rfl
  ext φ
  constructor
  · rintro ⟨_, ⟨l, m, n, rfl⟩ | ⟨l, m, n, hm, rfl⟩, hφ⟩
    · exact Or.inl ⟨l, m, n, Subtype.ext (hφ.symm.trans (h1 _ _ _ _ _ _ l m n hc ha hb).symm)⟩
    · exact Or.inr ⟨l, m, n, hm, Subtype.ext (hφ.symm.trans (h1 _ _ _ _ _ _ l m n hc hd hb).symm)⟩
  · rintro (⟨l, m, n, rfl⟩ | ⟨l, m, n, hm, rfl⟩)
    · exact ⟨_, Or.inl ⟨l, m, n, rfl⟩, (h1 _ _ _ _ _ _ l m n hc ha hb).symm⟩
    · exact ⟨_, Or.inr ⟨l, m, n, hm, rfl⟩, (h1 _ _ _ _ _ _ l m n hc hd hb).symm⟩

/-- **Base change of the integral form.**  For every algebra `R` over `ℤ[v, v⁻¹]` in which `q` is
the image of `v⁻¹`, the base change to `R` of the algebra of integral linear forms is `O_q(SL₂)`:
exactly one isomorphism sends the elements corresponding to the four generators to the generators.
It carries the monomials to the monomials. -/
theorem existsUnique_baseChange_form (R : Type*) [CommRing R] [Algebra (laurentSubalgebra ℤ ℚ) R]
    (q : Rˣ) (hq : algebraMap (laurentSubalgebra ℤ ℚ) R laurentInvUnit = q) {a b c d : I}
    (ha : (a : C) = Θ OqSL2.a) (hb : (b : C) = Θ OqSL2.b) (hc : (c : C) = Θ OqSL2.c)
    (hd : (d : C) = Θ OqSL2.d) :
    ∃! Ξ : R ⊗[laurentSubalgebra ℤ ℚ] I ≃ₐ[R] OqSL2 R q, Ξ (1 ⊗ₜ a) = OqSL2.a ∧
      Ξ (1 ⊗ₜ b) = OqSL2.b ∧ Ξ (1 ⊗ₜ c) = OqSL2.c ∧ Ξ (1 ⊗ₜ d) = OqSL2.d := by
  obtain ⟨e, hea, heb, hec, hed⟩ := exists_algEquiv_form h hI
  rw [← Subtype.ext (hea.trans ha.symm), ← Subtype.ext (heb.trans hb.symm),
    ← Subtype.ext (hec.trans hc.symm), ← Subtype.ext (hed.trans hd.symm)]
  exact existsUnique_baseChange_algEquiv laurentInvUnit q hq e

omit h hI in
/-- Every isomorphism from the base change of `I` to `O_q(SL₂)` that sends the elements
corresponding to the four generators to the generators carries the monomials onto the monomials. -/
theorem image_baseChange_form {R : Type*} [CommRing R] [Algebra (laurentSubalgebra ℤ ℚ) R] {q : Rˣ}
    {a b c d : I} (ha : (a : C) = Θ OqSL2.a) (hb : (b : C) = Θ OqSL2.b)
    (hc : (c : C) = Θ OqSL2.c) (hd : (d : C) = Θ OqSL2.d)
    {Ξ : R ⊗[laurentSubalgebra ℤ ℚ] I ≃ₐ[R] OqSL2 R q} (hΞ : Ξ (1 ⊗ₜ a) = OqSL2.a ∧
      Ξ (1 ⊗ₜ b) = OqSL2.b ∧ Ξ (1 ⊗ₜ c) = OqSL2.c ∧ Ξ (1 ⊗ₜ d) = OqSL2.d) :
    (fun φ : I => Ξ (1 ⊗ₜ φ)) '' {φ | (φ : C) ∈ Θ '' OqSL2.kashiwaraBasis _ _} =
      OqSL2.kashiwaraBasis R q := by
  rw [setOf_mem_image_kashiwaraBasis ha hb hc hd]
  exact image_monomials_eq_kashiwaraBasis q Ξ.toAlgHom hΞ.1 hΞ.2.1 hΞ.2.2.1 hΞ.2.2.2

omit h hI in
/-- For every unit `q` of a commutative ring `R` there is a homomorphism `ℤ[v, v⁻¹] → R` with
`v⁻¹ ↦ q`. -/
theorem exists_ringHom_laurentInvUnit (R : Type*) [CommRing R] (q : Rˣ) :
    ∃ f : laurentSubalgebra ℤ ℚ →+* R, f laurentInvUnit = q := by
  refine ⟨(adjoinUnitEval (genericParameter ℚ) transcendental_int_ratFunc_X q⁻¹).toRingHom, ?_⟩
  have h := adjoinUnitEval_unit_inv (genericParameter ℚ) transcendental_int_ratFunc_X q⁻¹
  rwa [inv_inv] at h

end ComparisonTheorems.KashiwaraBasis
