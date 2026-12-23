/-
The exact sequence of the Alexander module of a group with a surjection onto a commutative group.
-/
import Canon.Lemmas.Alexander.Multivariable

/-!
# The Alexander module as the kernel of a metabelian quotient

For a group `G` with a surjection `ψ` onto a commutative group `A` with kernel `K`, the Alexander
module `Alexander.MultiModule ψ hψ` sits in the exact sequence
`0 → K / [K, K] → G / [K, K] → A → 0`, and the action of the group ring on it is conjugation in
`G / [K, K]`.  When `K` is the commutator subgroup of `G` (the case of the abelianisation), the
middle group is `G / G⁽²⁾`, the quotient by the second derived subgroup.
-/

namespace Alexander

variable {G : Type*} [Group G] {A : Type*} [AddCommGroup A]
  (ψ : G →* Multiplicative A) (hψ : Function.Surjective ψ)

/-- The homomorphism from the Alexander module of `(G, ψ)`, written multiplicatively, to the
quotient of `G` by the commutator subgroup of the kernel of `ψ`: the class of an element `k` of
the kernel goes to the coset of `k`. -/
noncomputable def MultiModule.toQuotient :
    Multiplicative (MultiModule ψ hψ) →* G ⧸ ⁅ψ.ker, ψ.ker⁆ :=
  MonoidHom.mk' (fun x => QuotientGroup.lift (commutator ψ.ker)
      ((QuotientGroup.mk' ⁅ψ.ker, ψ.ker⁆).comp ψ.ker.subtype)
      (fun k hk => by
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
          QuotientGroup.eq_one_iff, ← Subgroup.map_subtype_commutator]
        exact Subgroup.mem_map_of_mem _ hk) (Additive.toMul (Multiplicative.toAdd x)))
    (fun _ _ => map_mul _ _ _)

/-- The class of an element `k` of the kernel goes to the coset of `k`. -/
theorem MultiModule.toQuotient_mk (k : ψ.ker) :
    MultiModule.toQuotient ψ hψ (Multiplicative.ofAdd (MultiModule.mk ψ hψ k)) =
      ((k : G) : G ⧸ ⁅ψ.ker, ψ.ker⁆) :=
  rfl

/-- The homomorphism from the Alexander module to `G ⧸ ⁅ker ψ, ker ψ⁆` is injective. -/
theorem MultiModule.toQuotient_injective : Function.Injective (MultiModule.toQuotient ψ hψ) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨k, hk⟩ := MultiModule.mk_surjective ψ hψ (Multiplicative.toAdd x)
  have hx' : x = Multiplicative.ofAdd (MultiModule.mk ψ hψ k) := by rw [hk]; rfl
  rw [hx', MultiModule.toQuotient_mk, QuotientGroup.eq_one_iff,
    ← Subgroup.map_subtype_commutator] at hx
  obtain ⟨k', hk', hkk'⟩ := hx
  have : k' = k := Subtype.ext hkk'
  subst this
  rw [hx', ← ofAdd_zero, ← MultiModule.mk_one ψ hψ]
  congr 1
  exact (MultiModule.mk_eq_mk_iff ψ hψ _ _).2 (by simpa using hk')

/-- The range of the homomorphism from the Alexander module to `G ⧸ ⁅ker ψ, ker ψ⁆` is the
kernel of the homomorphism to `A` induced by `ψ`. -/
theorem MultiModule.range_toQuotient (ψ' : G ⧸ ⁅ψ.ker, ψ.ker⁆ →* Multiplicative A)
    (h : ∀ g : G, ψ' g = ψ g) : (MultiModule.toQuotient ψ hψ).range = ψ'.ker := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨k, hk⟩ := MultiModule.mk_surjective ψ hψ (Multiplicative.toAdd x)
    have hx' : x = Multiplicative.ofAdd (MultiModule.mk ψ hψ k) := by rw [hk]; rfl
    rw [hx', MultiModule.toQuotient_mk, MonoidHom.mem_ker, h]
    exact k.2
  · intro hy
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    rw [MonoidHom.mem_ker, h] at hy
    exact ⟨Multiplicative.ofAdd (MultiModule.mk ψ hψ ⟨g, hy⟩), rfl⟩

/-- The action of the basis element `ψ g` of the group ring on the Alexander module is conjugation
by `g` in `G ⧸ ⁅ker ψ, ker ψ⁆`. -/
theorem MultiModule.toQuotient_single_smul (g : G) (x : MultiModule ψ hψ) :
    MultiModule.toQuotient ψ hψ (Multiplicative.ofAdd
        ((AddMonoidAlgebra.single (ψ g).toAdd (1 : ℤ) : AddMonoidAlgebra ℤ A) • x)) =
      (g : G ⧸ ⁅ψ.ker, ψ.ker⁆) * MultiModule.toQuotient ψ hψ (Multiplicative.ofAdd x) *
        (g : G ⧸ ⁅ψ.ker, ψ.ker⁆)⁻¹ := by
  obtain ⟨k, rfl⟩ := MultiModule.mk_surjective ψ hψ x
  rw [single_smul_mk, MultiModule.toQuotient_mk, MultiModule.toQuotient_mk]
  rfl

/-- **The exact sequence of the Alexander module.** For a surjection `ψ` of `G` onto a commutative
group `A` and a normal subgroup `N` equal to the commutator subgroup of the kernel of `ψ`, there
are an injective homomorphism `ι` from the Alexander module to `G ⧸ N`, sending the class of `k`
to the coset of `k`, and a surjective homomorphism `ψ'` from `G ⧸ N` to `A` induced by `ψ`, such
that the range of `ι` is the kernel of `ψ'`; the basis element `ψ g` of the group ring acts as
conjugation by `g`. -/
theorem MultiModule.exists_exact (N : Subgroup G) [N.Normal] (hN : ⁅ψ.ker, ψ.ker⁆ = N) :
    ∃ (ι : Multiplicative (MultiModule ψ hψ) →* G ⧸ N) (ψ' : G ⧸ N →* Multiplicative A),
      (∀ k : ψ.ker, ι (Multiplicative.ofAdd (MultiModule.mk ψ hψ k)) = ((k : G) : G ⧸ N)) ∧
      (∀ g : G, ψ' g = ψ g) ∧ Function.Injective ι ∧ ι.range = ψ'.ker ∧
      Function.Surjective ψ' ∧
      ∀ (g : G) (x : MultiModule ψ hψ), ι (Multiplicative.ofAdd
        ((AddMonoidAlgebra.single (ψ g).toAdd (1 : ℤ) : AddMonoidAlgebra ℤ A) • x)) =
          (g : G ⧸ N) * ι (Multiplicative.ofAdd x) * (g : G ⧸ N)⁻¹ := by
  subst hN
  have hle : ⁅ψ.ker, ψ.ker⁆ ≤ ψ.ker := Subgroup.commutator_le_self _
  refine ⟨MultiModule.toQuotient ψ hψ, QuotientGroup.lift _ ψ hle,
    MultiModule.toQuotient_mk ψ hψ, fun g => rfl, MultiModule.toQuotient_injective ψ hψ,
    MultiModule.range_toQuotient ψ hψ _ fun g => rfl, fun a => ?_,
    MultiModule.toQuotient_single_smul ψ hψ⟩
  obtain ⟨g, rfl⟩ := hψ a
  exact ⟨g, rfl⟩

/-- For a surjection `ψ` onto a commutative group whose kernel is the commutator subgroup of `G`
(an abelianisation of `G`), the Alexander module is the kernel in the exact sequence
`0 → M → G ⧸ G⁽²⁾ → A → 0`, where `G⁽²⁾` is the second derived subgroup. -/
theorem MultiModule.exists_exact_derivedSeries (h : ψ.ker = commutator G) :
    ∃ (ι : Multiplicative (MultiModule ψ hψ) →* G ⧸ derivedSeries G 2)
      (ψ' : G ⧸ derivedSeries G 2 →* Multiplicative A),
      (∀ k : ψ.ker, ι (Multiplicative.ofAdd (MultiModule.mk ψ hψ k)) =
        ((k : G) : G ⧸ derivedSeries G 2)) ∧
      (∀ g : G, ψ' g = ψ g) ∧ Function.Injective ι ∧ ι.range = ψ'.ker ∧
      Function.Surjective ψ' ∧
      ∀ (g : G) (x : MultiModule ψ hψ), ι (Multiplicative.ofAdd
        ((AddMonoidAlgebra.single (ψ g).toAdd (1 : ℤ) : AddMonoidAlgebra ℤ A) • x)) =
          (g : G ⧸ derivedSeries G 2) * ι (Multiplicative.ofAdd x) *
            (g : G ⧸ derivedSeries G 2)⁻¹ :=
  MultiModule.exists_exact ψ hψ (derivedSeries G 2) (by
    rw [h, show (2 : ℕ) = 1 + 1 from rfl, derivedSeries_succ, derivedSeries_one])

end Alexander
