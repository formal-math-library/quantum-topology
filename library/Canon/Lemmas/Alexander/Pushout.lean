import Canon.Lemmas.Alexander.CrossedHom
import Canon.Lemmas.Alexander.GroupPolynomial
import Canon.Lemmas.RingTheory.ModuleOrderProd
import Canon.Lemmas.LaurentPolynomial.Units
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Alexander modules of pushouts over a meridian

Let a group `P` be the pushout of two groups `Γ₁` and `Γ₂` along elements `m₁` and `m₂`
(homomorphisms `j₁`, `j₂` to `P` with `j₁ m₁ = j₂ m₂`, universal among such pairs), as the group
of a connected sum of two knots is the pushout of the groups of the summands along their
meridians. If `φ₁` and `φ₂` are homomorphisms onto the infinite cyclic group that send `m₁` and
`m₂` to the generator, they extend to `φ` on `P`, and the Alexander module of `(P, φ)` is the
direct sum of those of `(Γ₁, φ₁)` and `(Γ₂, φ₂)`
(`Alexander.exists_linearEquiv_module_prod_of_pushout`). Hence, when the classes of `m₁` and `m₂`
generate the abelianisations, Alexander polynomials multiply
(`Alexander.IsAlexanderPolynomialOfGroup.mul_of_pushout`).

The proof uses no presentations. A homomorphism from a group to the semidirect product of a
module `A` over the Laurent polynomials with the infinite cyclic group (acting by the powers of
`T`) is a crossed homomorphism to `A` over a homomorphism to the infinite cyclic group. The
class of `g * m ^ (-φ g)` in the Alexander module is such a crossed homomorphism, so the
universal property of the pushout yields the map from the Alexander module of `P` to the direct
sum, and shows that it is inverse to the map induced by `j₁` and `j₂`.
-/

open LaurentPolynomial

namespace Alexander

section Semidirect

variable {A : Type*} [AddCommGroup A] [_root_.Module ℤ[T;T⁻¹] A]

/-- The homomorphism of semidirect products induced by a linear map. -/
private noncomputable def semiMap {B : Type*} [AddCommGroup B] [_root_.Module ℤ[T;T⁻¹] B]
    (f : A →ₗ[ℤ[T;T⁻¹]] B) :
    Multiplicative A ⋊[tAut A] Multiplicative ℤ →* Multiplicative B ⋊[tAut B] Multiplicative ℤ :=
  SemidirectProduct.map (AddMonoidHom.toMultiplicative f.toAddMonoidHom) (MonoidHom.id _)
    (fun n => by
      ext x
      apply Multiplicative.toAdd.injective
      change f ((T (Multiplicative.toAdd n) : ℤ[T;T⁻¹]) • x) =
        (T (Multiplicative.toAdd n) : ℤ[T;T⁻¹]) • f x
      rw [map_smul])

/-- The homomorphism of semidirect products induced by a linear map `f` sends the pair `(a, n)` to
`(f a, n)`. -/
private theorem semiMap_mk {B : Type*} [AddCommGroup B] [_root_.Module ℤ[T;T⁻¹] B]
    (f : A →ₗ[ℤ[T;T⁻¹]] B) (a : A) (n : Multiplicative ℤ) :
    semiMap f ⟨Multiplicative.ofAdd a, n⟩ = ⟨Multiplicative.ofAdd (f a), n⟩ :=
  rfl

end Semidirect

section Cross

variable {G : Type*} [Group G] (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ) (m : G)
  (hm : φ m = Multiplicative.ofAdd 1)

/-- The map of Alexander modules induced by a homomorphism `f` of groups over the integers sends the
crossed class of `g` to the crossed class of `f g`. -/
private theorem map_crossClass {H : Type*} [Group H] (ψ : H →* Multiplicative ℤ)
    (hψ : Function.Surjective ψ) (f : G →* H) (hf : ψ.comp f = φ) (m' : H)
    (hm' : ψ m' = Multiplicative.ofAdd 1) (hfm : f m = m') (g : G) :
    Module.map φ hφ ψ hψ f hf (crossClass φ hφ m hm g) = crossClass ψ hψ m' hm' (f g) := by
  unfold crossClass
  rw [Module.map_mk]
  congr 1
  apply Subtype.ext
  change f (g * m ^ (-(Multiplicative.toAdd (φ g)))) =
    f g * m' ^ (-(Multiplicative.toAdd (ψ (f g))))
  rw [map_mul, map_zpow, hfm, ← hf]
  rfl

end Cross

section Pushout

universe u

variable {Γ₁ Γ₂ P : Type u} [Group Γ₁] [Group Γ₂] [Group P]

/-- **The Alexander module of a pushout over a meridian.**  Let the group `P` be the pushout of
the groups `Γ₁` and `Γ₂` along the elements `m₁` and `m₂`: homomorphisms `j₁`, `j₂` to `P` that
agree on `m₁` and `m₂`, such that two homomorphisms from `Γ₁` and `Γ₂` to a group that agree on
`m₁` and `m₂` extend in exactly one way to `P`.  Let `φ₁` and `φ₂` be homomorphisms onto the
infinite cyclic group that send `m₁` and `m₂` to the generator.  Then there is a homomorphism
`φ` from `P` onto the infinite cyclic group that restricts to `φ₁` and `φ₂`, and the Alexander
module of `(P, φ)` is the direct sum of the Alexander modules of `(Γ₁, φ₁)` and `(Γ₂, φ₂)`. -/
theorem exists_linearEquiv_module_prod_of_pushout (j₁ : Γ₁ →* P) (j₂ : Γ₂ →* P) {m₁ : Γ₁}
    {m₂ : Γ₂} (hj : j₁ m₁ = j₂ m₂)
    (hex : ∀ (G : Type u) [Group G] (f₁ : Γ₁ →* G) (f₂ : Γ₂ →* G), f₁ m₁ = f₂ m₂ →
      ∃ h : P →* G, h.comp j₁ = f₁ ∧ h.comp j₂ = f₂)
    (huniq : ∀ (G : Type u) [Group G] (h h' : P →* G), h.comp j₁ = h'.comp j₁ →
      h.comp j₂ = h'.comp j₂ → h = h')
    (φ₁ : Γ₁ →* Multiplicative ℤ) (hφ₁ : Function.Surjective φ₁)
    (φ₂ : Γ₂ →* Multiplicative ℤ) (hφ₂ : Function.Surjective φ₂)
    (hm₁ : φ₁ m₁ = Multiplicative.ofAdd 1) (hm₂ : φ₂ m₂ = Multiplicative.ofAdd 1) :
    ∃ (φ : P →* Multiplicative ℤ) (hφ : Function.Surjective φ), φ.comp j₁ = φ₁ ∧
      φ.comp j₂ = φ₂ ∧
      Nonempty (Alexander.Module φ hφ ≃ₗ[ℤ[T;T⁻¹]]
        (Alexander.Module φ₁ hφ₁ × Alexander.Module φ₂ hφ₂)) := by
  -- the two crossed homomorphisms to the product of the modules
  let c₁ : Γ₁ → Alexander.Module φ₁ hφ₁ × Alexander.Module φ₂ hφ₂ :=
    fun g => (crossClass φ₁ hφ₁ m₁ hm₁ g, 0)
  let c₂ : Γ₂ → Alexander.Module φ₁ hφ₁ × Alexander.Module φ₂ hφ₂ :=
    fun g => (0, crossClass φ₂ hφ₂ m₂ hm₂ g)
  have hc₁ : ∀ g h, c₁ (g * h) = c₁ g + (T (Multiplicative.toAdd (φ₁ g)) : ℤ[T;T⁻¹]) • c₁ h := by
    intro g h
    refine Prod.ext ?_ ?_
    · exact crossClass_mul φ₁ hφ₁ m₁ hm₁ g h
    · change (0 : Alexander.Module φ₂ hφ₂) = 0 + (T (Multiplicative.toAdd (φ₁ g)) : ℤ[T;T⁻¹]) • 0
      rw [smul_zero, add_zero]
  have hc₂ : ∀ g h, c₂ (g * h) = c₂ g + (T (Multiplicative.toAdd (φ₂ g)) : ℤ[T;T⁻¹]) • c₂ h := by
    intro g h
    refine Prod.ext ?_ ?_
    · change (0 : Alexander.Module φ₁ hφ₁) = 0 + (T (Multiplicative.toAdd (φ₂ g)) : ℤ[T;T⁻¹]) • 0
      rw [smul_zero, add_zero]
    · exact crossClass_mul φ₂ hφ₂ m₂ hm₂ g h
  have hF : semiHom φ₁ c₁ hc₁ m₁ = semiHom φ₂ c₂ hc₂ m₂ := by
    rw [semiHom_apply, semiHom_apply, hm₁, hm₂]
    congr 2
    refine Prod.ext ?_ ?_
    · exact crossClass_self φ₁ hφ₁ m₁ hm₁
    · exact (crossClass_self φ₂ hφ₂ m₂ hm₂).symm
  obtain ⟨h, hh₁, hh₂⟩ := hex _ (semiHom φ₁ c₁ hc₁) (semiHom φ₂ c₂ hc₂) hF
  have hh₁' : ∀ g, h (j₁ g) = semiHom φ₁ c₁ hc₁ g := fun g => DFunLike.congr_fun hh₁ g
  have hh₂' : ∀ g, h (j₂ g) = semiHom φ₂ c₂ hc₂ g := fun g => DFunLike.congr_fun hh₂ g
  let φ : P →* Multiplicative ℤ := SemidirectProduct.rightHom.comp h
  have hφ₁' : φ.comp j₁ = φ₁ := by
    ext g
    change (h (j₁ g)).right = φ₁ g
    rw [hh₁']
    rfl
  have hφ₂' : φ.comp j₂ = φ₂ := by
    ext g
    change (h (j₂ g)).right = φ₂ g
    rw [hh₂']
    rfl
  have hφ : Function.Surjective φ := by
    intro n
    obtain ⟨g, hg⟩ := hφ₁ n
    exact ⟨j₁ g, by rw [← hg, ← hφ₁']; rfl⟩
  refine ⟨φ, hφ, hφ₁', hφ₂', ⟨?_⟩⟩
  have hker : ∀ k : φ.ker, (h k).right = 1 := fun k => MonoidHom.mem_ker.1 k.2
  -- the map to the product of the modules
  let f : φ.ker →* Multiplicative (Alexander.Module φ₁ hφ₁ × Alexander.Module φ₂ hφ₂) :=
    { toFun := fun k => (h k).left
      map_one' := by
        rw [OneMemClass.coe_one, map_one]
        rfl
      map_mul' := fun k l => by
        rw [Subgroup.coe_mul, map_mul, SemidirectProduct.mul_left, hker k, map_one]
        rfl }
  have hf : ∀ (g : P) (k : φ.ker),
      (f ⟨g * k * g⁻¹, (MonoidHom.normal_ker φ).conj_mem k k.2 g⟩).toAdd =
        (T (Multiplicative.toAdd (φ g)) : ℤ[T;T⁻¹]) • (f k).toAdd := by
    intro g k
    change ((h (g * k * g⁻¹)).left).toAdd = _
    rw [map_mul, map_mul, map_inv, semi_conj_left _ _ (hker k), tAut_apply]
    rfl
  -- the crossed homomorphism of `P`
  have hμ : φ (j₁ m₁) = Multiplicative.ofAdd 1 := by
    rw [← hm₁, ← hφ₁']
    rfl
  let Φ : Alexander.Module φ₁ hφ₁ × Alexander.Module φ₂ hφ₂ →ₗ[ℤ[T;T⁻¹]] Alexander.Module φ hφ :=
    (Module.map φ₁ hφ₁ φ hφ j₁ hφ₁').coprod (Module.map φ₂ hφ₂ φ hφ j₂ hφ₂')
  have hcP := crossClass_mul φ hφ (j₁ m₁) hμ
  have hH : semiHom φ (crossClass φ hφ (j₁ m₁) hμ) hcP = (semiMap Φ).comp h := by
    refine huniq _ _ _ ?_ ?_
    · ext g
      · change Multiplicative.ofAdd (crossClass φ hφ (j₁ m₁) hμ (j₁ g)) =
          (semiMap Φ (h (j₁ g))).left
        rw [hh₁', semiHom_apply, semiMap_mk,
          ← map_crossClass φ₁ hφ₁ m₁ hm₁ φ hφ j₁ hφ₁' (j₁ m₁) hμ rfl g]
        change _ = Multiplicative.ofAdd (Φ (crossClass φ₁ hφ₁ m₁ hm₁ g, 0))
        rw [LinearMap.coprod_apply, map_zero, add_zero]
      · change φ (j₁ g) = (semiMap Φ (h (j₁ g))).right
        rw [hh₁', semiHom_apply, semiMap_mk]
        exact DFunLike.congr_fun hφ₁' g
    · ext g
      · change Multiplicative.ofAdd (crossClass φ hφ (j₁ m₁) hμ (j₂ g)) =
          (semiMap Φ (h (j₂ g))).left
        rw [hh₂', semiHom_apply, semiMap_mk,
          ← map_crossClass φ₂ hφ₂ m₂ hm₂ φ hφ j₂ hφ₂' (j₁ m₁) hμ hj.symm g]
        change _ = Multiplicative.ofAdd (Φ (0, crossClass φ₂ hφ₂ m₂ hm₂ g))
        rw [LinearMap.coprod_apply, map_zero, zero_add]
      · change φ (j₂ g) = (semiMap Φ (h (j₂ g))).right
        rw [hh₂', semiHom_apply, semiMap_mk]
        exact DFunLike.congr_fun hφ₂' g
  refine LinearEquiv.ofLinearMap (Module.liftLinear φ hφ f hf) Φ ?_ ?_
  · refine LinearMap.prod_ext ?_ ?_
    · apply Module.linearMap_ext
      intro k
      change Module.liftLinear φ hφ f hf (Φ (Module.mk φ₁ hφ₁ k, 0)) = (Module.mk φ₁ hφ₁ k, 0)
      rw [LinearMap.coprod_apply, map_zero, add_zero, Module.map_mk, Module.liftLinear_mk]
      change ((h (j₁ k)).left).toAdd = _
      rw [hh₁', semiHom_apply]
      change (crossClass φ₁ hφ₁ m₁ hm₁ k, (0 : Alexander.Module φ₂ hφ₂)) = _
      rw [crossClass_of_mem_ker]
    · apply Module.linearMap_ext
      intro k
      change Module.liftLinear φ hφ f hf (Φ (0, Module.mk φ₂ hφ₂ k)) = (0, Module.mk φ₂ hφ₂ k)
      rw [LinearMap.coprod_apply, map_zero, zero_add, Module.map_mk, Module.liftLinear_mk]
      change ((h (j₂ k)).left).toAdd = _
      rw [hh₂', semiHom_apply]
      change ((0 : Alexander.Module φ₁ hφ₁), crossClass φ₂ hφ₂ m₂ hm₂ k) = _
      rw [crossClass_of_mem_ker]
  · apply Module.linearMap_ext
    intro k
    change Φ (Module.liftLinear φ hφ f hf (Module.mk φ hφ k)) = Module.mk φ hφ k
    rw [Module.liftLinear_mk]
    have h1 : Multiplicative.ofAdd (crossClass φ hφ (j₁ m₁) hμ k) =
        Multiplicative.ofAdd (Φ (h k).left.toAdd) :=
      congrArg SemidirectProduct.left (DFunLike.congr_fun hH (k : P))
    have h2 := congrArg Multiplicative.toAdd h1
    rw [toAdd_ofAdd, toAdd_ofAdd, crossClass_of_mem_ker] at h2
    exact h2.symm

/-- Two homomorphisms to a commutative group that agree on an element whose class generates the
abelianisation are equal. -/
private theorem monoidHom_eq_of_zpowers_abelianization {Γ C : Type*} [Group Γ] [CommGroup C]
    {m : Γ} (hm : Subgroup.zpowers (Abelianization.of m) = ⊤) {f f' : Γ →* C}
    (h : f m = f' m) : f = f' := by
  have h2 : Abelianization.lift f = Abelianization.lift f' := by
    apply MonoidHom.eq_of_eqOn_top
    rw [← hm, Subgroup.zpowers_eq_closure]
    apply MonoidHom.eqOn_closure
    intro x hx
    rw [Set.mem_singleton_iff.1 hx, Abelianization.lift_apply_of, Abelianization.lift_apply_of, h]
  ext g
  rw [← Abelianization.lift_apply_of f, h2, Abelianization.lift_apply_of]

/-- Let `P` be the pushout of `Γ₁` and `Γ₂` along elements `m₁` and `m₂` whose classes generate
the abelianisations.  Then the kernel of a homomorphism from `P` to the infinite cyclic group
that sends the common image of `m₁` and `m₂` to the generator is the commutator subgroup. -/
theorem ker_eq_commutator_of_pushout (j₁ : Γ₁ →* P) (j₂ : Γ₂ →* P) {m₁ : Γ₁} {m₂ : Γ₂}
    (hj : j₁ m₁ = j₂ m₂)
    (huniq : ∀ (G : Type u) [Group G] (h h' : P →* G), h.comp j₁ = h'.comp j₁ →
      h.comp j₂ = h'.comp j₂ → h = h')
    (hm₁ : Subgroup.zpowers (Abelianization.of m₁) = ⊤)
    (hm₂ : Subgroup.zpowers (Abelianization.of m₂) = ⊤)
    (φ : P →* Multiplicative ℤ) (hφ : φ (j₁ m₁) = Multiplicative.ofAdd 1) :
    φ.ker = commutator P := by
  refine le_antisymm (fun p hp => ?_) (Abelianization.commutator_subset_ker φ)
  let θ : P →* Abelianization P :=
    (zpowersHom (Abelianization P) (Abelianization.of (j₁ m₁))).comp φ
  have hθ : θ (j₁ m₁) = Abelianization.of (j₁ m₁) := by
    change zpowersHom (Abelianization P) (Abelianization.of (j₁ m₁)) (φ (j₁ m₁)) = _
    rw [hφ, zpowersHom_apply, toAdd_ofAdd, zpow_one]
  have h : θ = Abelianization.of := by
    refine huniq _ _ _ ?_ ?_
    · exact monoidHom_eq_of_zpowers_abelianization hm₁ hθ
    · refine monoidHom_eq_of_zpowers_abelianization hm₂ ?_
      change θ (j₂ m₂) = Abelianization.of (j₂ m₂)
      rw [← hj, hθ]
  rw [← Abelianization.ker_of, MonoidHom.mem_ker, ← h]
  change zpowersHom (Abelianization P) (Abelianization.of (j₁ m₁)) (φ p) = 1
  rw [MonoidHom.mem_ker.1 hp, map_one]

/-- A surjection `φ` of a group onto the infinite cyclic group whose kernel is the commutator
subgroup sends an element whose class generates the abelianisation to a generator. -/
private theorem apply_eq_ofAdd_one_or {Γ : Type*} [Group Γ] {m : Γ}
    (hm : Subgroup.zpowers (Abelianization.of m) = ⊤) (φ : Γ →* Multiplicative ℤ)
    (hφ : Function.Surjective φ) :
    φ m = Multiplicative.ofAdd 1 ∨ φ m = Multiplicative.ofAdd (-1) := by
  obtain ⟨g, hg⟩ := hφ (Multiplicative.ofAdd 1)
  have h1 : Abelianization.of g ∈ Subgroup.zpowers (Abelianization.of m) := by
    rw [hm]
    exact Subgroup.mem_top _
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h1
  have h2 := congrArg (Abelianization.lift φ) hk
  rw [map_zpow, Abelianization.lift_apply_of, Abelianization.lift_apply_of, hg] at h2
  have h3 : Multiplicative.toAdd (φ m) * k = 1 := by
    have := congrArg Multiplicative.toAdd h2
    rwa [Int.toAdd_zpow, toAdd_ofAdd] at this
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h3 with h4 | h4
  · exact Or.inl (Multiplicative.toAdd.injective h4)
  · exact Or.inr (Multiplicative.toAdd.injective h4)

/-- An Alexander polynomial `Δ` of a group is, or becomes after `T ↦ T⁻¹`, an order of the
Alexander module with respect to a surjection that sends a given element, whose class generates
the abelianisation, to the generator `1`. -/
private theorem IsAlexanderPolynomialOfGroup.exists_apply_eq_ofAdd_one {Γ : Type*} [Group Γ]
    {m : Γ} (hm : Subgroup.zpowers (Abelianization.of m) = ⊤) {Δ : ℤ[T;T⁻¹]}
    (h : IsAlexanderPolynomialOfGroup Γ Δ) :
    ∃ (φ : Γ →* Multiplicative ℤ) (hφ : Function.Surjective φ),
      φ m = Multiplicative.ofAdd 1 ∧
        (_root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) Δ ∨
          _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) (LaurentPolynomial.invert Δ)) := by
  obtain ⟨φ, hφ, -, hΔ⟩ := h
  rcases apply_eq_ofAdd_one_or hm φ hφ with h1 | h1
  · exact ⟨φ, hφ, h1, Or.inl hΔ⟩
  · refine ⟨φ⁻¹, surjective_inv hφ, ?_, Or.inr ?_⟩
    · rw [MonoidHom.inv_apply, h1]
      rfl
    · refine (isOrder_inv_iff φ hφ (surjective_inv hφ) (LaurentPolynomial.invert Δ)).1 ?_
      rwa [involutive_invert Δ]

/-- **Alexander polynomials multiply on pushouts over a meridian.**  Let the group `P` be the
pushout of the groups `Γ₁` and `Γ₂` along elements `m₁` and `m₂` whose classes generate the
abelianisations (for instance the group of a connected sum of two knots, with the groups of the
summands and their meridians).  If `Δ₁` and `Δ₂` are Alexander polynomials of `Γ₁` and `Γ₂`, then
`Δ₁ Δ₂` or `Δ₁(T) Δ₂(T⁻¹)` is an Alexander polynomial of `P`. -/
theorem IsAlexanderPolynomialOfGroup.mul_of_pushout (j₁ : Γ₁ →* P) (j₂ : Γ₂ →* P) {m₁ : Γ₁}
    {m₂ : Γ₂} (hj : j₁ m₁ = j₂ m₂)
    (hex : ∀ (G : Type u) [Group G] (f₁ : Γ₁ →* G) (f₂ : Γ₂ →* G), f₁ m₁ = f₂ m₂ →
      ∃ h : P →* G, h.comp j₁ = f₁ ∧ h.comp j₂ = f₂)
    (huniq : ∀ (G : Type u) [Group G] (h h' : P →* G), h.comp j₁ = h'.comp j₁ →
      h.comp j₂ = h'.comp j₂ → h = h')
    (hm₁ : Subgroup.zpowers (Abelianization.of m₁) = ⊤)
    (hm₂ : Subgroup.zpowers (Abelianization.of m₂) = ⊤) {Δ₁ Δ₂ : ℤ[T;T⁻¹]}
    (h₁ : IsAlexanderPolynomialOfGroup Γ₁ Δ₁) (h₂ : IsAlexanderPolynomialOfGroup Γ₂ Δ₂) :
    IsAlexanderPolynomialOfGroup P (Δ₁ * Δ₂) ∨
      IsAlexanderPolynomialOfGroup P (Δ₁ * LaurentPolynomial.invert Δ₂) := by
  obtain ⟨φ₁, hφ₁, hφm₁, hΔ₁⟩ := h₁.exists_apply_eq_ofAdd_one hm₁
  obtain ⟨φ₂, hφ₂, hφm₂, hΔ₂⟩ := h₂.exists_apply_eq_ofAdd_one hm₂
  obtain ⟨φ, hφ, hφj₁, -, ⟨e⟩⟩ :=
    exists_linearEquiv_module_prod_of_pushout j₁ j₂ hj hex huniq φ₁ hφ₁ φ₂ hφ₂ hφm₁ hφm₂
  have hker : φ.ker = commutator P := by
    refine ker_eq_commutator_of_pushout j₁ j₂ hj huniq hm₁ hm₂ φ ?_
    rw [← hφm₁, ← hφj₁]
    rfl
  obtain ⟨g⟩ := LaurentPolynomial.nonempty_gcdMonoid_int
  have key : ∀ {d₁ d₂ : ℤ[T;T⁻¹]},
      _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ₁ hφ₁) d₁ →
      _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ₂ hφ₂) d₂ →
      IsAlexanderPolynomialOfGroup P (d₁ * d₂) := fun hd₁ hd₂ =>
    ⟨φ, hφ, hker, _root_.Module.IsOrderB.map_linearEquiv e.symm (hd₁.prod hd₂)⟩
  rcases hΔ₁ with hΔ₁ | hΔ₁ <;> rcases hΔ₂ with hΔ₂ | hΔ₂
  · exact Or.inl (key hΔ₁ hΔ₂)
  · exact Or.inr (key hΔ₁ hΔ₂)
  · right
    have h := (key hΔ₁ hΔ₂).invert
    rwa [map_mul, involutive_invert Δ₁] at h
  · left
    have h := (key hΔ₁ hΔ₂).invert
    rwa [map_mul, involutive_invert Δ₁, involutive_invert Δ₂] at h

/-- **Alexander polynomials multiply on pushouts over a meridian**, symmetric case.  Let the
group `P` be the pushout of the groups `Γ₁` and `Γ₂` along elements `m₁` and `m₂` whose classes
generate the abelianisations.  If `Δ₁` and `Δ₂` are Alexander polynomials of `Γ₁` and `Γ₂`, and
`Δ₂(T⁻¹)` differs from `Δ₂` by a unit, as for the Alexander polynomial of a knot, then `Δ₁ Δ₂` is
an Alexander polynomial of `P`. -/
theorem IsAlexanderPolynomialOfGroup.mul_of_pushout_of_associated (j₁ : Γ₁ →* P) (j₂ : Γ₂ →* P)
    {m₁ : Γ₁} {m₂ : Γ₂} (hj : j₁ m₁ = j₂ m₂)
    (hex : ∀ (G : Type u) [Group G] (f₁ : Γ₁ →* G) (f₂ : Γ₂ →* G), f₁ m₁ = f₂ m₂ →
      ∃ h : P →* G, h.comp j₁ = f₁ ∧ h.comp j₂ = f₂)
    (huniq : ∀ (G : Type u) [Group G] (h h' : P →* G), h.comp j₁ = h'.comp j₁ →
      h.comp j₂ = h'.comp j₂ → h = h')
    (hm₁ : Subgroup.zpowers (Abelianization.of m₁) = ⊤)
    (hm₂ : Subgroup.zpowers (Abelianization.of m₂) = ⊤) {Δ₁ Δ₂ : ℤ[T;T⁻¹]}
    (h₁ : IsAlexanderPolynomialOfGroup Γ₁ Δ₁) (h₂ : IsAlexanderPolynomialOfGroup Γ₂ Δ₂)
    (hΔ₂ : Associated (LaurentPolynomial.invert Δ₂) Δ₂) :
    IsAlexanderPolynomialOfGroup P (Δ₁ * Δ₂) := by
  rcases h₁.mul_of_pushout j₁ j₂ hj hex huniq hm₁ hm₂ h₂ with h | h
  · exact h
  · obtain ⟨φ, hφ, hker, hord⟩ := h
    exact ⟨φ, hφ, hker, hord.of_associated (hΔ₂.mul_left Δ₁)⟩

end Pushout

end Alexander
