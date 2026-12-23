/-
Tests for the Alexander module of a group with a surjection onto a commutative group and for the
multivariable Alexander polynomials of links in the 3-sphere.
-/
import Canon.Alexander.Multivariable
import Canon.Lemmas.Alexander.Multivariable
import Canon.Lemmas.Alexander.MultiModuleExact
import Canon.Lemmas.Alexander.FreeQuotient
import Canon.Lemmas.Alexander.IntProdFreeGroup
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.Alexander.MultivariableInvariance
import Canon.Lemmas.Alexander.TorusKnot
import Canon.Lemmas.Kirby.HopfComplement
import Canon.Lemmas.Knot.ChainLinkGroup
import Canon.Lemmas.Knot.TwoUnlinkGroup

/-!
# Tests for `Alexander.MultiModule`, `Knot.Link.IsMultivariableAlexanderPolynomial` and
`Knot.Link.IsSymmetrizedAlexanderPolynomial`

For the module: the action of the basis elements of the group ring is conjugation, constants act
as integers, the module is the kernel in the exact sequence `0 → M → G ⧸ ⁅K, K⁆ → A → 0` for the
kernel `K` of `ψ` (with `G ⧸ G⁽²⁾` in the middle for an abelianisation), and in one variable the
module is `Alexander.Module`.  The module of an injective `ψ`, such as the identity of `ℤ²` (the
group of the Hopf link), is zero, with the units for orders.  Every module `M` over the group
ring `ℤ[A]` is the Alexander module of the semidirect product `M ⋊ A`; so `ℤ[A] / (a)` gives the
orders associated with `a`, for instance `1 + t₀ t₁` in two variables, and the free module
`ℤ[A]` gives the order `0`.  In these terms the polynomials of a link are the Alexander
polynomials of its group with the homomorphism that counts meridians
(`Knot.Link.IsMultivariableAlexanderPolynomial.OfHom`, test support), and for the group
`(ℤ[ℤ²] / (t₀ - 2)) ⋊ ℤ²` they are the associates of `t₀ - 2`, which `t₀⁻¹ - 2` is not: this
fixes the direction of the action.  The group `ℤ × F₂` of the product of a pair of pants and a
circle has the orders associated with `t - 1` for the class `t` of the circle, and the free group
on two generators has the order `0` alone.

For links: every link in the 3-sphere has a multivariable Alexander polynomial; the polynomials
of a link are associated with one another, and they are stable under multiplication by units.
They are the orders of the Alexander module at every base point of the complement, for every
homomorphism as in the definition.  The links of the tests exist in the 3-sphere, with the
parametrized components given there and the stated polynomials, and the two circles of the unlink
bound disjoint discs.  Isotopic links have the same polynomials;
reversing the direction of every component inverts every variable, and so does an
orientation-reversing diffeomorphism of the sphere.  Those of the
unknot (the great circle of the 3-sphere) are the units `± t₀^k`; those of the Hopf link, two
linked great circles, are the units `± t₀^a t₁^b`; those of a knot are Alexander polynomials of
its complement, so that those of the trefoil are exactly the Laurent polynomials associated with
`t² - t + 1` and none of them is a unit.  Those of the chain of three circles, a great circle
with two parallel circles linked with it, are the Laurent polynomials associated with `t₀ - 1`
for the variable `t₀` of the middle circle, and `t₁ - 1`, `t₂ - 1` are not among them: the
variables belong to the components.  The chain without its middle circle is the unlink of two
components; its only polynomial is `0`, since its group maps onto a free group of rank two and
the module is not a torsion module, and no unit is a polynomial of the unlink, in contrast with
the Hopf link.

For the symmetrised polynomials: they have half-integral exponents, the nonzero ones are
determined up to sign, isotopic links have the same ones, and so have a link, its reverse and its
image under any diffeomorphism of the sphere (a mirror image); those of the unknot and of the
Hopf link are `1` and `-1`, and those of the trefoil are `t⁻¹ - 1 + t` and its negative.  Those
of the chain of three circles are `t₀^{1/2} - t₀^{-1/2}` and its negative: they change sign under
the inversion of the variables, and their exponents are not integers.  That of the unlink of two
components is `0`.
-/

namespace Alexander.MultiSanity

open SemidirectProduct

section Module

variable {G : Type*} [Group G] {A : Type*} [AddCommGroup A]
  (ψ : G →* Multiplicative A) (hψ : Function.Surjective ψ)

/-- The class in the Alexander module of an element of the kernel of `ψ`. -/
def cls (k : ψ.ker) : MultiModule ψ hψ :=
  Additive.ofMul (Abelianization.of k)

/-- Property. Every element of the Alexander module is the class of an element of the kernel,
and the class of a product is the sum of the classes. -/
theorem cls_surjective_and_mul :
    Function.Surjective (cls ψ hψ) ∧ ∀ k l : ψ.ker, cls ψ hψ (k * l) = cls ψ hψ k + cls ψ hψ l :=
  ⟨MultiModule.mk_surjective ψ hψ, fun _ _ => rfl⟩

/-- Property. The basis element `ψ g` of the group ring sends the class of an element `k` of the
kernel to the class of `g * k * g⁻¹`, for every `g` in the group. -/
theorem single_smul_cls (g : G) (k : ψ.ker) :
    (AddMonoidAlgebra.single (ψ g).toAdd (1 : ℤ) : AddMonoidAlgebra ℤ A) • cls ψ hψ k =
      cls ψ hψ ⟨g * k * g⁻¹, (MonoidHom.normal_ker ψ).conj_mem k k.2 g⟩ :=
  single_smul_mk ψ hψ g k

/-- Property. A constant of the group ring acts on the Alexander module as an integer. -/
theorem single_zero_smul (c : ℤ) (x : MultiModule ψ hψ) :
    (AddMonoidAlgebra.single (0 : A) c : AddMonoidAlgebra ℤ A) • x = c • x := by
  rw [single_smul, ofAdd_zero, map_one]
  rfl

/-- Property. The exact sequence of the Alexander module.  With `K` the kernel of `ψ`, sending
the class of `k` to the coset of `k` is an injective homomorphism `ι` from the module to
`G ⧸ ⁅K, K⁆` whose range is the kernel of the surjection `ψ'` onto `A` induced by `ψ`, and the
basis element `ψ g` of the group ring acts on the module as conjugation by `g` in `G ⧸ ⁅K, K⁆`. -/
theorem exists_exact_sequence :
    ∃ (ι : Multiplicative (MultiModule ψ hψ) →* G ⧸ ⁅ψ.ker, ψ.ker⁆)
      (ψ' : G ⧸ ⁅ψ.ker, ψ.ker⁆ →* Multiplicative A),
      (∀ k : ψ.ker, ι (Multiplicative.ofAdd (cls ψ hψ k)) = ((k : G) : G ⧸ ⁅ψ.ker, ψ.ker⁆)) ∧
      (∀ g : G, ψ' g = ψ g) ∧ Function.Injective ι ∧ ι.range = ψ'.ker ∧
      Function.Surjective ψ' ∧
      ∀ (g : G) (x : MultiModule ψ hψ), ι (Multiplicative.ofAdd
        ((AddMonoidAlgebra.single (ψ g).toAdd (1 : ℤ) : AddMonoidAlgebra ℤ A) • x)) =
          (g : G ⧸ ⁅ψ.ker, ψ.ker⁆) * ι (Multiplicative.ofAdd x) *
            (g : G ⧸ ⁅ψ.ker, ψ.ker⁆)⁻¹ :=
  MultiModule.exists_exact ψ hψ _ rfl

/-- Property. When the kernel of `ψ` is the commutator subgroup of `G`, as for the abelianisation
of the fundamental group of a space, the Alexander module is the kernel in the exact sequence
`0 → M → G ⧸ G⁽²⁾ → A → 0`, where `G⁽²⁾` is the second derived subgroup of `G`: sending the class
of `k` to the coset of `k` is injective with range the kernel of the surjection induced by `ψ`,
and the basis element `ψ g` of the group ring acts as conjugation by `g` in `G ⧸ G⁽²⁾`. -/
theorem exists_exact_sequence_derivedSeries (h : ψ.ker = commutator G) :
    ∃ (ι : Multiplicative (MultiModule ψ hψ) →* G ⧸ derivedSeries G 2)
      (ψ' : G ⧸ derivedSeries G 2 →* Multiplicative A),
      (∀ k : ψ.ker, ι (Multiplicative.ofAdd (cls ψ hψ k)) = ((k : G) : G ⧸ derivedSeries G 2)) ∧
      (∀ g : G, ψ' g = ψ g) ∧ Function.Injective ι ∧ ι.range = ψ'.ker ∧
      Function.Surjective ψ' ∧
      ∀ (g : G) (x : MultiModule ψ hψ), ι (Multiplicative.ofAdd
        ((AddMonoidAlgebra.single (ψ g).toAdd (1 : ℤ) : AddMonoidAlgebra ℤ A) • x)) =
          (g : G ⧸ derivedSeries G 2) * ι (Multiplicative.ofAdd x) *
            (g : G ⧸ derivedSeries G 2)⁻¹ :=
  MultiModule.exists_exact_derivedSeries ψ hψ h

/-- Link. For a surjection onto the integers the Alexander module is the Alexander module
`Alexander.Module` in one variable, the ring `ℤ[ℤ]` being the ring of Laurent polynomials. -/
theorem multiModule_int_eq_module (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ) :
    MultiModule φ hφ = Alexander.Module φ hφ :=
  rfl

/-- Link. For a surjection onto the integers the orders of the Alexander module are the orders of
the Alexander module in one variable. -/
theorem isOrder_multiModule_int_iff (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ)
    (Δ : LaurentPolynomial ℤ) :
    _root_.Module.IsOrderB (AddMonoidAlgebra ℤ ℤ) (MultiModule φ hφ) Δ ↔
      _root_.Module.IsOrderB (LaurentPolynomial ℤ) (Alexander.Module φ hφ) Δ :=
  Iff.rfl

/-- Property. The orders of the Alexander module depend only on the isomorphism class of the
group with its surjection. -/
theorem isOrder_multiModule_mulEquiv {H : Type*} [Group H] (ψ' : H →* Multiplicative A)
    (hψ' : Function.Surjective ψ') (e : G ≃* H) (he : ∀ g, ψ' (e g) = ψ g)
    (Δ : AddMonoidAlgebra ℤ A) :
    _root_.Module.IsOrderB (AddMonoidAlgebra ℤ A) (MultiModule ψ' hψ') Δ ↔
      _root_.Module.IsOrderB (AddMonoidAlgebra ℤ A) (MultiModule ψ hψ) Δ := by
  have h := isOrder_multiModule_congr ψ hψ ψ' hψ' e (AddEquiv.refl A)
    (fun g => by rw [he]; rfl) Δ
  have h3 : ∀ p : AddMonoidAlgebra ℤ A,
      AddMonoidAlgebra.mapDomainRingEquiv ℤ (AddEquiv.refl A) p = p := by
    intro p
    induction p using AddMonoidAlgebra.induction_on with
    | of a => exact AddMonoidAlgebra.mapDomainRingEquiv_single _ _ _
    | add p q hp hq => rw [map_add, hp, hq]
    | smul c p hp => rw [map_zsmul, hp]
  rwa [h3] at h

/-- Example. The Alexander module of the identity of a commutative group, such as the group `ℤ²`
of the Hopf link with its abelianisation, is zero. -/
theorem subsingleton_multiModule_id :
    Subsingleton (MultiModule (MonoidHom.id (Multiplicative A)) Function.surjective_id) :=
  subsingleton_multiModule_of_injective _ _ Function.injective_id

/-- Value. The orders of the Alexander module of the identity of `ℤ²`, the group of the Hopf
link with its abelianisation, are the units `± t₀^a t₁^b`; in particular `1` is an order. -/
theorem isOrder_multiModule_id_iff (Δ : AddMonoidAlgebra ℤ (Fin 2 → ℤ)) :
    _root_.Module.IsOrderB (AddMonoidAlgebra ℤ (Fin 2 → ℤ))
        (MultiModule (MonoidHom.id (Multiplicative (Fin 2 → ℤ))) Function.surjective_id) Δ ↔
      ∃ s : Fin 2 → ℤ, Δ = AddMonoidAlgebra.single s 1 ∨ Δ = AddMonoidAlgebra.single s (-1) := by
  rw [isOrder_multiModule_iff_isUnit_of_injective _ _ Function.injective_id,
    AddMonoidAlgebra.int_isUnit_iff]

/-- Non-example. The zero polynomial is not an order of the Alexander module of the identity of
`ℤ²`. -/
theorem not_isOrder_multiModule_id_zero :
    ¬ _root_.Module.IsOrderB (AddMonoidAlgebra ℤ (Fin 2 → ℤ))
        (MultiModule (MonoidHom.id (Multiplicative (Fin 2 → ℤ))) Function.surjective_id) 0 := by
  rw [isOrder_multiModule_iff_isUnit_of_injective _ _ Function.injective_id]
  exact not_isUnit_zero

end Module

section Split

variable {A : Type*} [AddCommGroup A]

/-- Property. Every module `M` over the group ring `ℤ[A]` is an Alexander module: that of the
semidirect product `M ⋊ A` in which `a : A` acts on `M` as multiplication by the basis element
`a`, with its projection onto `A`. -/
theorem nonempty_linearEquiv_split (M : Type*) [AddCommGroup M]
    [_root_.Module (AddMonoidAlgebra ℤ A) M]
    (θ : Multiplicative A →* MulAut (Multiplicative M))
    (hθ : ∀ (a : Multiplicative A) (x : Multiplicative M), θ a x = Multiplicative.ofAdd
      ((AddMonoidAlgebra.single a.toAdd (1 : ℤ) : AddMonoidAlgebra ℤ A) • x.toAdd)) :
    Nonempty (MultiModule
      (rightHom : Multiplicative M ⋊[θ] Multiplicative A →* Multiplicative A)
      rightHom_surjective ≃ₗ[AddMonoidAlgebra ℤ A] M) := by
  have h : θ = singleAut A M :=
    MonoidHom.ext fun a => MulEquiv.ext fun x => by rw [hθ, singleAut_apply]
  subst h
  exact ⟨MultiModule.ofSplitModule A M⟩

/-- Value. In the semidirect product `ℤ[ℤ²] ⋊ ℤ²`, where `a : ℤ²` acts as multiplication by the
monomial `t^a`, the variable `t₀` sends the class of the polynomial `1` to the class of `t₀`,
and not to the class of `t₀⁻¹`. -/
theorem single_smul_cls_split
    (θ : Multiplicative (Fin 2 → ℤ) →* MulAut (Multiplicative (AddMonoidAlgebra ℤ (Fin 2 → ℤ))))
    (hθ : ∀ (a : Multiplicative (Fin 2 → ℤ)) (x : Multiplicative (AddMonoidAlgebra ℤ (Fin 2 → ℤ))),
      θ a x = Multiplicative.ofAdd (AddMonoidAlgebra.single a.toAdd (1 : ℤ) * x.toAdd)) :
    (AddMonoidAlgebra.single (Pi.single 0 1 : Fin 2 → ℤ) (1 : ℤ)) •
        cls (rightHom : Multiplicative (AddMonoidAlgebra ℤ (Fin 2 → ℤ)) ⋊[θ]
            Multiplicative (Fin 2 → ℤ) →* Multiplicative (Fin 2 → ℤ)) rightHom_surjective
          ⟨inl (Multiplicative.ofAdd 1), MonoidHom.mem_ker.mpr (rightHom_inl _)⟩ =
      cls (rightHom : Multiplicative (AddMonoidAlgebra ℤ (Fin 2 → ℤ)) ⋊[θ]
            Multiplicative (Fin 2 → ℤ) →* Multiplicative (Fin 2 → ℤ)) rightHom_surjective
          ⟨inl (Multiplicative.ofAdd (AddMonoidAlgebra.single (Pi.single 0 1 : Fin 2 → ℤ) 1)),
            MonoidHom.mem_ker.mpr (rightHom_inl _)⟩ := by
  have h := single_smul_cls
    (rightHom : Multiplicative (AddMonoidAlgebra ℤ (Fin 2 → ℤ)) ⋊[θ]
      Multiplicative (Fin 2 → ℤ) →* Multiplicative (Fin 2 → ℤ)) rightHom_surjective
    (inr (Multiplicative.ofAdd (Pi.single 0 1)))
    ⟨inl (Multiplicative.ofAdd 1), MonoidHom.mem_ker.mpr (rightHom_inl _)⟩
  rw [rightHom_inr, toAdd_ofAdd] at h
  rw [h]
  congr 2
  ext
  · simp only [mul_left, left_inr, right_inr, one_mul, left_inl, inv_left, inv_one,
      map_one, mul_one]
    rw [hθ]
    simp
  · simp

/-- Property. The orders of the Alexander module of the semidirect product `M ⋊ A`, for a module
`M` over the group ring `ℤ[A]`, are the orders of `M`. -/
theorem isOrder_split_iff (M : Type*) [AddCommGroup M] [_root_.Module (AddMonoidAlgebra ℤ A) M]
    (θ : Multiplicative A →* MulAut (Multiplicative M))
    (hθ : ∀ (a : Multiplicative A) (x : Multiplicative M), θ a x = Multiplicative.ofAdd
      ((AddMonoidAlgebra.single a.toAdd (1 : ℤ) : AddMonoidAlgebra ℤ A) • x.toAdd))
    (Δ : AddMonoidAlgebra ℤ A) :
    _root_.Module.IsOrderB (AddMonoidAlgebra ℤ A)
        (MultiModule (rightHom : Multiplicative M ⋊[θ] Multiplicative A →* Multiplicative A)
          rightHom_surjective) Δ ↔
      _root_.Module.IsOrderB (AddMonoidAlgebra ℤ A) M Δ := by
  obtain ⟨e⟩ := nonempty_linearEquiv_split M θ hθ
  exact ⟨fun h => h.map_linearEquiv e, fun h => h.map_linearEquiv e.symm⟩

/-- Value. For every element `a` of the group ring `ℤ[ℤ²]` of Laurent polynomials in two
variables, the orders of the Alexander module of the semidirect product `(ℤ[ℤ²] / (a)) ⋊ ℤ²`
are the associates of `a`. -/
theorem isOrder_split_quotient_iff (a : AddMonoidAlgebra ℤ (Fin 2 → ℤ))
    (θ : Multiplicative (Fin 2 → ℤ) →*
      MulAut (Multiplicative (AddMonoidAlgebra ℤ (Fin 2 → ℤ) ⧸ Ideal.span {a})))
    (hθ : ∀ (b : Multiplicative (Fin 2 → ℤ))
      (x : Multiplicative (AddMonoidAlgebra ℤ (Fin 2 → ℤ) ⧸ Ideal.span {a})),
      θ b x = Multiplicative.ofAdd
        ((AddMonoidAlgebra.single b.toAdd (1 : ℤ) : AddMonoidAlgebra ℤ (Fin 2 → ℤ)) • x.toAdd))
    (Δ : AddMonoidAlgebra ℤ (Fin 2 → ℤ)) :
    _root_.Module.IsOrderB (AddMonoidAlgebra ℤ (Fin 2 → ℤ))
        (MultiModule (rightHom : Multiplicative (AddMonoidAlgebra ℤ (Fin 2 → ℤ) ⧸ Ideal.span {a})
          ⋊[θ] Multiplicative (Fin 2 → ℤ) →* Multiplicative (Fin 2 → ℤ)) rightHom_surjective) Δ ↔
      Associated Δ a := by
  rw [isOrder_split_iff _ θ hθ, (_root_.Module.isOrder_quotient_span_singleton a).iff_associated]
  exact ⟨Associated.symm, Associated.symm⟩

/-- Non-example. The polynomial `1 + t₀ t₁` in two variables is not a unit: setting both variables
equal to `1` gives `2`. -/
theorem not_isUnit_one_add_single :
    ¬ IsUnit (1 + AddMonoidAlgebra.single (fun _ => 1 : Fin 2 → ℤ) (1 : ℤ) :
      AddMonoidAlgebra ℤ (Fin 2 → ℤ)) := by
  intro h
  have h2 := h.map (AddMonoidAlgebra.lift ℤ ℤ (Fin 2 → ℤ) (1 : Multiplicative (Fin 2 → ℤ) →* ℤ))
  rw [map_add, map_one, AddMonoidAlgebra.lift_single, MonoidHom.one_apply, one_smul] at h2
  exact absurd (Int.isUnit_iff.1 h2) (by decide)

/-- Example and non-example. The polynomial `1 + t₀ t₁` is an order of the Alexander module of
the semidirect product `(ℤ[ℤ²] / (1 + t₀ t₁)) ⋊ ℤ²`, and `1` is not: the module is not zero. -/
theorem isOrder_split_one_add_single
    (θ : Multiplicative (Fin 2 → ℤ) →* MulAut (Multiplicative (AddMonoidAlgebra ℤ (Fin 2 → ℤ) ⧸
      Ideal.span {(1 + AddMonoidAlgebra.single (fun _ => 1 : Fin 2 → ℤ) (1 : ℤ) :
        AddMonoidAlgebra ℤ (Fin 2 → ℤ))})))
    (hθ : ∀ (b : Multiplicative (Fin 2 → ℤ)) (x : Multiplicative (AddMonoidAlgebra ℤ (Fin 2 → ℤ) ⧸
      Ideal.span {(1 + AddMonoidAlgebra.single (fun _ => 1 : Fin 2 → ℤ) (1 : ℤ) :
        AddMonoidAlgebra ℤ (Fin 2 → ℤ))})),
      θ b x = Multiplicative.ofAdd
        ((AddMonoidAlgebra.single b.toAdd (1 : ℤ) : AddMonoidAlgebra ℤ (Fin 2 → ℤ)) • x.toAdd)) :
    _root_.Module.IsOrderB (AddMonoidAlgebra ℤ (Fin 2 → ℤ))
        (MultiModule (rightHom : Multiplicative (AddMonoidAlgebra ℤ (Fin 2 → ℤ) ⧸
          Ideal.span {(1 + AddMonoidAlgebra.single (fun _ => 1 : Fin 2 → ℤ) (1 : ℤ) :
            AddMonoidAlgebra ℤ (Fin 2 → ℤ))}) ⋊[θ] Multiplicative (Fin 2 → ℤ) →*
            Multiplicative (Fin 2 → ℤ)) rightHom_surjective)
        (1 + AddMonoidAlgebra.single (fun _ => 1 : Fin 2 → ℤ) (1 : ℤ)) ∧
      ¬ _root_.Module.IsOrderB (AddMonoidAlgebra ℤ (Fin 2 → ℤ))
        (MultiModule (rightHom : Multiplicative (AddMonoidAlgebra ℤ (Fin 2 → ℤ) ⧸
          Ideal.span {(1 + AddMonoidAlgebra.single (fun _ => 1 : Fin 2 → ℤ) (1 : ℤ) :
            AddMonoidAlgebra ℤ (Fin 2 → ℤ))}) ⋊[θ] Multiplicative (Fin 2 → ℤ) →*
            Multiplicative (Fin 2 → ℤ)) rightHom_surjective) 1 := by
  rw [isOrder_split_quotient_iff _ θ hθ, isOrder_split_quotient_iff _ θ hθ]
  exact ⟨Associated.refl _, fun h => not_isUnit_one_add_single (h.isUnit_iff.1 isUnit_one)⟩

/-- Value. The Alexander module of the semidirect product `ℤ[ℤ²] ⋊ ℤ²`, which is free of rank
one over `ℤ[ℤ²]`, has the single order `0`. -/
theorem isOrder_split_free_iff
    (θ : Multiplicative (Fin 2 → ℤ) →* MulAut (Multiplicative (AddMonoidAlgebra ℤ (Fin 2 → ℤ))))
    (hθ : ∀ (a : Multiplicative (Fin 2 → ℤ)) (x : Multiplicative (AddMonoidAlgebra ℤ (Fin 2 → ℤ))),
      θ a x = Multiplicative.ofAdd (AddMonoidAlgebra.single a.toAdd (1 : ℤ) * x.toAdd))
    (Δ : AddMonoidAlgebra ℤ (Fin 2 → ℤ)) :
    _root_.Module.IsOrderB (AddMonoidAlgebra ℤ (Fin 2 → ℤ))
        (MultiModule (rightHom : Multiplicative (AddMonoidAlgebra ℤ (Fin 2 → ℤ)) ⋊[θ]
          Multiplicative (Fin 2 → ℤ) →* Multiplicative (Fin 2 → ℤ)) rightHom_surjective) Δ ↔
      Δ = 0 := by
  rw [isOrder_split_iff _ θ hθ,
    (_root_.Module.isOrder_zero_of_faithfulSMul
      (R := AddMonoidAlgebra ℤ (Fin 2 → ℤ)) (M := AddMonoidAlgebra ℤ (Fin 2 → ℤ))).iff_associated]
  exact ⟨fun h => (associated_zero_iff_eq_zero Δ).1 h.symm, fun h => h ▸ Associated.refl _⟩

end Split

section Products

/-- Value. The product of a pair of pants and a circle: its group is `ℤ × F₂`, the product of the
infinite cyclic group of the circle, with generator `c`, and the free group on two generators of
the pair of pants.  For every surjection `ψ` onto `ℤ³` whose kernel is the commutator subgroup,
the orders of the Alexander module are the Laurent polynomials associated with `t - 1`, where
`t` is the basis element of the class `ψ c` of the circle: the value `(t - 1)^{-χ}` for the
product of the circle and a surface of Euler characteristic `χ = -1`. -/
theorem isOrder_multiModule_int_prod_freeGroup_iff
    (ψ : Multiplicative ℤ × FreeGroup (Fin 2) →* Multiplicative (Fin 3 → ℤ))
    (hψ : Function.Surjective ψ)
    (hker : ψ.ker = commutator (Multiplicative ℤ × FreeGroup (Fin 2)))
    (Δ : AddMonoidAlgebra ℤ (Fin 3 → ℤ)) :
    _root_.Module.IsOrderB (AddMonoidAlgebra ℤ (Fin 3 → ℤ)) (MultiModule ψ hψ) Δ ↔
      Associated Δ
        (AddMonoidAlgebra.single (ψ (Multiplicative.ofAdd 1, 1)).toAdd (1 : ℤ) - 1) :=
  isOrder_multiModule_iff_of_mulEquiv_int_prod_freeGroup (MulEquiv.refl _) ψ hψ hker Δ

/-- Example. The group `ℤ × F₂` has a surjection onto `ℤ³` whose kernel is the commutator
subgroup and which sends the generator of the cyclic factor to the third basis vector; the
orders of its Alexander module are the Laurent polynomials associated with `t₂ - 1`. -/
theorem exists_isOrder_multiModule_int_prod_freeGroup :
    ∃ (ψ : Multiplicative ℤ × FreeGroup (Fin 2) →* Multiplicative (Fin 3 → ℤ))
      (hψ : Function.Surjective ψ),
      ψ.ker = commutator (Multiplicative ℤ × FreeGroup (Fin 2)) ∧
        ψ (Multiplicative.ofAdd 1, 1) = Multiplicative.ofAdd (Pi.single 2 1) ∧
        ∀ Δ : AddMonoidAlgebra ℤ (Fin 3 → ℤ),
          _root_.Module.IsOrderB (AddMonoidAlgebra ℤ (Fin 3 → ℤ)) (MultiModule ψ hψ) Δ ↔
            Associated Δ (AddMonoidAlgebra.single (Pi.single 2 1) (1 : ℤ) - 1) :=
  ⟨threeHom, threeHom_surjective, ker_threeHom, threeHom_c, fun Δ => isOrder_threeModule_iff Δ⟩

/-- Value. The free group on two generators, the group of the pair of pants: for every
surjection `ψ` onto `ℤ²` whose kernel is the commutator subgroup, the Alexander module is not a
torsion module, and its only order is `0`. -/
theorem isOrder_multiModule_freeGroup_iff
    (ψ : FreeGroup (Fin 2) →* Multiplicative (Fin 2 → ℤ)) (hψ : Function.Surjective ψ)
    (hker : ψ.ker = commutator (FreeGroup (Fin 2))) (Δ : AddMonoidAlgebra ℤ (Fin 2 → ℤ)) :
    _root_.Module.IsOrderB (AddMonoidAlgebra ℤ (Fin 2 → ℤ)) (MultiModule ψ hψ) Δ ↔ Δ = 0 :=
  isOrder_multiModule_iff_eq_zero_of_surjective_freeGroup (MonoidHom.id _)
    Function.surjective_id ψ hψ hker Δ

end Products

end Alexander.MultiSanity

namespace Knot.Link.IsMultivariableAlexanderPolynomial

/-- Test support. The element `Δ` of the group ring `ℤ[A]` is an *Alexander polynomial of the
group `G` with the homomorphism `ψ`* onto the commutative group `A`: the homomorphism is
surjective and `Δ` is an order of the Alexander module of `(G, ψ)`.  The multivariable Alexander
polynomials of a link are those of its group with a homomorphism that sends the meridians of the
`i`-th component to the `i`-th basis vector. -/
def OfHom {G : Type*} [Group G] {A : Type*} [AddCommGroup A] (ψ : G →* Multiplicative A)
    (Δ : AddMonoidAlgebra ℤ A) : Prop :=
  ∃ hψ : Function.Surjective ψ,
    Module.IsOrderB (AddMonoidAlgebra ℤ A) (Alexander.MultiModule ψ hψ) Δ

end Knot.Link.IsMultivariableAlexanderPolynomial

namespace Knot.Link.MultiSanity

open scoped Manifold ContDiff

open Metric Knot.SphereTube

section Group

open SemidirectProduct

/-- Value. For every element `a` of the group ring `ℤ[ℤ²]`, the Alexander polynomials of the
semidirect product `(ℤ[ℤ²] / (a)) ⋊ ℤ²` with its projection onto `ℤ²`, where `b : ℤ²` acts on
`ℤ[ℤ²] / (a)` as multiplication by the monomial `t^b`, are the associates of `a`. -/
theorem ofHom_split_quotient_iff (a : AddMonoidAlgebra ℤ (Fin 2 → ℤ))
    (θ : Multiplicative (Fin 2 → ℤ) →*
      MulAut (Multiplicative (AddMonoidAlgebra ℤ (Fin 2 → ℤ) ⧸ Ideal.span {a})))
    (hθ : ∀ (b : Multiplicative (Fin 2 → ℤ))
      (x : Multiplicative (AddMonoidAlgebra ℤ (Fin 2 → ℤ) ⧸ Ideal.span {a})),
      θ b x = Multiplicative.ofAdd
        ((AddMonoidAlgebra.single b.toAdd (1 : ℤ) : AddMonoidAlgebra ℤ (Fin 2 → ℤ)) • x.toAdd))
    (Δ : AddMonoidAlgebra ℤ (Fin 2 → ℤ)) :
    IsMultivariableAlexanderPolynomial.OfHom
        (rightHom : Multiplicative (AddMonoidAlgebra ℤ (Fin 2 → ℤ) ⧸ Ideal.span {a})
          ⋊[θ] Multiplicative (Fin 2 → ℤ) →* Multiplicative (Fin 2 → ℤ)) Δ ↔
      Associated Δ a :=
  ⟨fun ⟨_, h⟩ => (Alexander.MultiSanity.isOrder_split_quotient_iff a θ hθ Δ).1 h,
    fun h => ⟨rightHom_surjective, (Alexander.MultiSanity.isOrder_split_quotient_iff a θ hθ Δ).2 h⟩⟩

/-- Example and non-example. The polynomial `t₀ - 2` is an Alexander polynomial of the
semidirect product `(ℤ[ℤ²] / (t₀ - 2)) ⋊ ℤ²` with its projection onto `ℤ²`, and `t₀⁻¹ - 2` is
not: the variable `t₀` sends the class of `k` to that of `g * k * g⁻¹` and not to that of
`g⁻¹ * k * g`, and the polynomials of a group, unlike those of a link, need not be stable under
the inversion of the variables. -/
theorem ofHom_split_single_sub_two
    (θ : Multiplicative (Fin 2 → ℤ) →* MulAut (Multiplicative (AddMonoidAlgebra ℤ (Fin 2 → ℤ) ⧸
      Ideal.span {(AddMonoidAlgebra.single (Pi.single 0 1) 1 - 2 :
        AddMonoidAlgebra ℤ (Fin 2 → ℤ))})))
    (hθ : ∀ (b : Multiplicative (Fin 2 → ℤ)) (x : Multiplicative (AddMonoidAlgebra ℤ (Fin 2 → ℤ) ⧸
      Ideal.span {(AddMonoidAlgebra.single (Pi.single 0 1) 1 - 2 :
        AddMonoidAlgebra ℤ (Fin 2 → ℤ))})),
      θ b x = Multiplicative.ofAdd
        ((AddMonoidAlgebra.single b.toAdd (1 : ℤ) : AddMonoidAlgebra ℤ (Fin 2 → ℤ)) • x.toAdd)) :
    IsMultivariableAlexanderPolynomial.OfHom
        (rightHom : Multiplicative (AddMonoidAlgebra ℤ (Fin 2 → ℤ) ⧸
          Ideal.span {(AddMonoidAlgebra.single (Pi.single 0 1) 1 - 2 :
            AddMonoidAlgebra ℤ (Fin 2 → ℤ))}) ⋊[θ] Multiplicative (Fin 2 → ℤ) →*
            Multiplicative (Fin 2 → ℤ))
        (AddMonoidAlgebra.single (Pi.single 0 1) 1 - 2) ∧
      ¬ IsMultivariableAlexanderPolynomial.OfHom
        (rightHom : Multiplicative (AddMonoidAlgebra ℤ (Fin 2 → ℤ) ⧸
          Ideal.span {(AddMonoidAlgebra.single (Pi.single 0 1) 1 - 2 :
            AddMonoidAlgebra ℤ (Fin 2 → ℤ))}) ⋊[θ] Multiplicative (Fin 2 → ℤ) →*
            Multiplicative (Fin 2 → ℤ))
        (AddMonoidAlgebra.single (-Pi.single 0 1) 1 - 2) := by
  rw [ofHom_split_quotient_iff _ θ hθ, ofHom_split_quotient_iff _ θ hθ]
  refine ⟨Associated.refl _, fun h => ?_⟩
  obtain ⟨u, hu⟩ := h
  have hf : ∀ (b : Fin 2 → ℤ) (c : ℤ),
      AddMonoidAlgebra.lift ℤ ℚ (Fin 2 → ℤ)
        ((Units.coeHom ℚ).comp ((zpowersHom ℚˣ (Units.mk0 2 two_ne_zero)).comp
          (AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) 0))))
        (AddMonoidAlgebra.single b c) = c * (2 : ℚ) ^ b 0 := by
    intro b c
    rw [AddMonoidAlgebra.lift_single, zsmul_eq_mul]
    congr 1
    change ((Units.mk0 (2 : ℚ) two_ne_zero ^ b 0 : ℚˣ) : ℚ) = _
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0]
  have h2 := congrArg (AddMonoidAlgebra.lift ℤ ℚ (Fin 2 → ℤ)
    ((Units.coeHom ℚ).comp ((zpowersHom ℚˣ (Units.mk0 2 two_ne_zero)).comp
      (AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) 0))))) hu
  rw [map_mul, map_sub, map_sub, map_ofNat, hf, hf] at h2
  have h3 := (u.isUnit.map (AddMonoidAlgebra.lift ℤ ℚ (Fin 2 → ℤ)
    ((Units.coeHom ℚ).comp ((zpowersHom ℚˣ (Units.mk0 2 two_ne_zero)).comp
      (AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) 0)))))).ne_zero
  norm_num at h2
  exact h3 h2

end Group

section Link

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- A knot of the 3-sphere that runs through the points `(cos t, sin t, 0, 0)` is the great
circle of `Knot.SphereTube`. -/
theorem eq_greatCircle (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : ∀ t : ℝ, ((K 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0]) : K = greatCircle := by
  refine Link.ext fun i t => Subtype.ext ?_
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  rw [hK, coe_greatCircle]

/-- Property. Every Laurent polynomial that differs from a multivariable Alexander polynomial of
a link by a unit `± t^s` is one. -/
theorem isMultivariableAlexanderPolynomial_single_mul {Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)}
    (h : L.IsMultivariableAlexanderPolynomial Δ) (s : Fin n → ℤ) :
    L.IsMultivariableAlexanderPolynomial (AddMonoidAlgebra.single s 1 * Δ) ∧
      L.IsMultivariableAlexanderPolynomial (AddMonoidAlgebra.single s (-1) * Δ) := by
  have h1 : IsUnit (AddMonoidAlgebra.single s 1 : AddMonoidAlgebra ℤ (Fin n → ℤ)) :=
    AddMonoidAlgebra.int_isUnit_iff.2 ⟨s, Or.inl rfl⟩
  have h2 : IsUnit (AddMonoidAlgebra.single s (-1) : AddMonoidAlgebra ℤ (Fin n → ℤ)) :=
    AddMonoidAlgebra.int_isUnit_iff.2 ⟨s, Or.inr rfl⟩
  exact ⟨h.of_associated (associated_unit_mul_right _ _ h1),
    h.of_associated (associated_unit_mul_right _ _ h2)⟩

/-- Property. The multivariable Alexander polynomial of a link is determined up to a unit: any
two of them differ by a factor `± t^s`.  No hypothesis is needed: the complement of a link in the
3-sphere is path-connected. -/
theorem exists_single_mul_of_isMultivariableAlexanderPolynomial
    {Δ Δ' : AddMonoidAlgebra ℤ (Fin n → ℤ)} (h : L.IsMultivariableAlexanderPolynomial Δ)
    (h' : L.IsMultivariableAlexanderPolynomial Δ') :
    ∃ s : Fin n → ℤ, Δ' = AddMonoidAlgebra.single s 1 * Δ ∨
      Δ' = AddMonoidAlgebra.single s (-1) * Δ := by
  have := L.pathConnectedSpace_complement_sphere
  obtain ⟨u, hu⟩ := h.associated h'
  obtain ⟨s, hs⟩ := AddMonoidAlgebra.int_isUnit_iff.1 u.isUnit
  refine ⟨s, ?_⟩
  rcases hs with hs | hs
  · left
    rw [← hu, hs, mul_comm]
  · right
    rw [← hu, hs, mul_comm]

/-- Existence. Every link in the 3-sphere, with any number of components, has a multivariable
Alexander polynomial: the group of the link maps onto `ℤⁿ` with kernel the commutator subgroup,
the meridians of the `i`-th component going to the `i`-th basis vector, and every module over
`ℤ[ℤⁿ]` has an order. -/
theorem exists_isMultivariableAlexanderPolynomial
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ Δ : AddMonoidAlgebra ℤ (Fin n → ℤ), L.IsMultivariableAlexanderPolynomial Δ :=
  L.exists_isMultivariableAlexanderPolynomial

/-- Value. For every link in the 3-sphere there is a Laurent polynomial `Δ₀` such that the
multivariable Alexander polynomials of the link are exactly the products `± t^s Δ₀`: the
polynomial exists and is determined up to a unit. -/
theorem exists_forall_isMultivariableAlexanderPolynomial_iff
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ Δ₀ : AddMonoidAlgebra ℤ (Fin n → ℤ), ∀ Δ : AddMonoidAlgebra ℤ (Fin n → ℤ),
      L.IsMultivariableAlexanderPolynomial Δ ↔
        ∃ s : Fin n → ℤ, Δ = AddMonoidAlgebra.single s 1 * Δ₀ ∨
          Δ = AddMonoidAlgebra.single s (-1) * Δ₀ := by
  obtain ⟨Δ₀, h₀⟩ := L.exists_isMultivariableAlexanderPolynomial
  refine ⟨Δ₀, fun Δ => ⟨fun h => exists_single_mul_of_isMultivariableAlexanderPolynomial h₀ h,
    ?_⟩⟩
  rintro ⟨s, rfl | rfl⟩
  · exact (isMultivariableAlexanderPolynomial_single_mul h₀ s).1
  · exact (isMultivariableAlexanderPolynomial_single_mul h₀ s).2

/-- Property. The homomorphism of the definition exists for every link in the 3-sphere, at every
base point: the group of the link maps onto `ℤⁿ` with kernel the commutator subgroup, every
meridian of the `i`-th component going to the `i`-th basis vector; so the variable `tᵢ` belongs
to the `i`-th component, and the inverse of a meridian is not a meridian. -/
theorem exists_monoidHom_meridian (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (x : L.complement) :
    (∃ ψ : FundamentalGroup L.complement x →* Multiplicative (Fin n → ℤ),
      Function.Surjective ψ ∧ ψ.ker = commutator (FundamentalGroup L.complement x) ∧
        ∀ (i : Fin n) (g : FundamentalGroup L.complement x), L.IsMeridian i g →
          ψ g = Multiplicative.ofAdd (Pi.single i 1)) ∧
      ∀ (i : Fin n) (g : FundamentalGroup L.complement x), L.IsMeridian i g →
        ¬ L.IsMeridian i g⁻¹ := by
  obtain ⟨ψ, hψ, hker, hmer⟩ := L.exists_monoidHom_meridian x
  refine ⟨⟨ψ, hψ, hker, hmer⟩, fun i g hg hg' => ?_⟩
  have h1 := hmer i g⁻¹ hg'
  rw [map_inv, hmer i g hg] at h1
  have h2 := congrFun (congrArg Multiplicative.toAdd h1) i
  simp at h2

/-- Property. The choices of the definition do no harm: for every base point `x` of the
complement of a link in the 3-sphere and every homomorphism `ψ` of the group of the link at `x`
onto `ℤⁿ` whose kernel is the commutator subgroup and which sends the meridians of the `i`-th
component to the `i`-th basis vector, the multivariable Alexander polynomials of the link are
exactly the orders of the Alexander module of `ψ`. -/
theorem isMultivariableAlexanderPolynomial_iff_isOrder
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (x : L.complement)
    (ψ : FundamentalGroup L.complement x →* Multiplicative (Fin n → ℤ))
    (hψ : Function.Surjective ψ)
    (hker : ψ.ker = commutator (FundamentalGroup L.complement x))
    (hmer : ∀ (i : Fin n) (g : FundamentalGroup L.complement x), L.IsMeridian i g →
      ψ g = Multiplicative.ofAdd (Pi.single i 1))
    (Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    L.IsMultivariableAlexanderPolynomial Δ ↔
      Module.IsOrderB (AddMonoidAlgebra ℤ (Fin n → ℤ)) (Alexander.MultiModule ψ hψ) Δ := by
  have := L.pathConnectedSpace_complement_sphere
  refine ⟨fun h => ?_, fun h => ⟨x, ψ, hψ, hker, hmer, h⟩⟩
  have := AddMonoidAlgebra.isGCDMonoid_int_pi n
  obtain ⟨Δ₁, h₁⟩ := Module.exists_isOrder (R := AddMonoidAlgebra ℤ (Fin n → ℤ))
    (M := Alexander.MultiModule ψ hψ)
  have h₂ : L.IsMultivariableAlexanderPolynomial Δ₁ := ⟨x, ψ, hψ, hker, hmer, h₁⟩
  exact h₁.of_associated (h₂.associated h)

/-- Property. The multivariable Alexander polynomials of a link in the 3-sphere are the
Alexander polynomials of its group, at any base point, with any homomorphism onto `ℤⁿ` whose
kernel is the commutator subgroup and which sends the meridians of the `i`-th component to the
`i`-th basis vector. -/
theorem isMultivariableAlexanderPolynomial_iff_ofHom
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (x : L.complement)
    (ψ : FundamentalGroup L.complement x →* Multiplicative (Fin n → ℤ))
    (hψ : Function.Surjective ψ)
    (hker : ψ.ker = commutator (FundamentalGroup L.complement x))
    (hmer : ∀ (i : Fin n) (g : FundamentalGroup L.complement x), L.IsMeridian i g →
      ψ g = Multiplicative.ofAdd (Pi.single i 1))
    (Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    L.IsMultivariableAlexanderPolynomial Δ ↔ IsMultivariableAlexanderPolynomial.OfHom ψ Δ := by
  rw [isMultivariableAlexanderPolynomial_iff_isOrder L x ψ hψ hker hmer]
  exact ⟨fun h => ⟨hψ, h⟩, fun ⟨_, h⟩ => h⟩

/-- Property. A link whose group is commutative has the units as its multivariable Alexander
polynomials: the commutator subgroup is trivial, and so is the Alexander module.  The Hopf link
of the tests is one. -/
theorem isMultivariableAlexanderPolynomial_iff_isUnit_of_commutator_eq_bot
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (hc : ∀ x : L.complement, commutator (FundamentalGroup L.complement x) = ⊥)
    (Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    L.IsMultivariableAlexanderPolynomial Δ ↔ IsUnit Δ := by
  refine ⟨fun h => h.isUnit_of_commutator_eq_bot hc, fun hΔ => ?_⟩
  obtain ⟨Δ₀, hΔ₀⟩ := L.exists_isMultivariableAlexanderPolynomial
  exact hΔ₀.of_associated
    (associated_of_dvd_dvd (hΔ₀.isUnit_of_commutator_eq_bot hc).dvd hΔ.dvd)

/-- Property. A link of two components whose group maps onto the free group on two generators
has `0` as its only multivariable Alexander polynomial: a Fox derivative maps the Alexander
module to the group ring by a linear map that is not zero, so the module is not a torsion
module.  The unlink of the tests is one. -/
theorem isMultivariableAlexanderPolynomial_iff_eq_zero_of_surjective_freeGroup
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) {x : L.complement}
    (ρ : FundamentalGroup L.complement x →* FreeGroup (Fin 2)) (hρ : Function.Surjective ρ)
    (Δ : AddMonoidAlgebra ℤ (Fin 2 → ℤ)) :
    L.IsMultivariableAlexanderPolynomial Δ ↔ Δ = 0 := by
  obtain ⟨ψ, hψ, hker, hmer⟩ := L.exists_monoidHom_meridian x
  rw [isMultivariableAlexanderPolynomial_iff_isOrder L x ψ hψ hker hmer]
  exact Alexander.isOrder_multiModule_iff_eq_zero_of_surjective_freeGroup ρ hρ ψ hψ hker Δ

/-- Property. The multivariable Alexander polynomial is an invariant of the isotopy class of the
link: isotopic links in the 3-sphere have the same multivariable Alexander polynomials. -/
theorem isMultivariableAlexanderPolynomial_iff_of_isotopic
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsotopicB L')
    (Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    L.IsMultivariableAlexanderPolynomial Δ ↔ L'.IsMultivariableAlexanderPolynomial Δ :=
  h.isMultivariableAlexanderPolynomial_iff Δ

/-- Property. Mirror images: the multivariable Alexander polynomials of the image of a link under
an orientation-reversing diffeomorphism of the 3-sphere, such as a reflection, are the
polynomials `Δ(t₁⁻¹, …, tₙ⁻¹)` for the multivariable Alexander polynomials `Δ` of the link.  The
image of a meridian turns the other way around the image component. -/
theorem isMultivariableAlexanderPolynomial_mapDiffeo_iff_of_reverses
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hΦ : (Manifold.sphereOrientation 3).Reverses (Manifold.sphereOrientation 3) Φ)
    (Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    (L.mapDiffeo Φ).IsMultivariableAlexanderPolynomial Δ ↔
      L.IsMultivariableAlexanderPolynomial
        (AddMonoidAlgebra.mapDomain (fun v : Fin n → ℤ => -v) Δ) :=
  Knot.Link.isMultivariableAlexanderPolynomial_mapDiffeo_iff_of_reverses Φ hΦ Δ

/-- Property. Reversing the direction of every component of a link inverts every variable: the
multivariable Alexander polynomials of the reversed link, with components `t ↦ L i (-t)`, are the
polynomials `Δ(t₁⁻¹, …, tₙ⁻¹)` for the multivariable Alexander polynomials `Δ` of the link.  The
meridians of a reversed component turn the other way. -/
theorem isMultivariableAlexanderPolynomial_reverse_iff
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    L.reverse.IsMultivariableAlexanderPolynomial Δ ↔
      L.IsMultivariableAlexanderPolynomial
        (AddMonoidAlgebra.mapDomain (fun v : Fin n → ℤ => -v) Δ) :=
  L.isMultivariableAlexanderPolynomial_reverse_iff Δ

/-- Value. The Hopf link, the two linked great circles `t ↦ (cos t, sin t, 0, 0)` and
`t ↦ (0, 0, cos t, sin t)` of the 3-sphere: its multivariable Alexander polynomials are the units
`± t₀^a t₁^b` of `ℤ[t₀^{±1}, t₁^{±1}]`, so the Alexander polynomial of the Hopf link is `1`.  The
complement of the Hopf link is a torus times an interval and its group is `ℤ²`, so the universal
abelian covering is simply connected. -/
theorem isMultivariableAlexanderPolynomial_hopf_iff
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h₀ : ∀ t : ℝ, ((L 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (h₁ : ∀ t : ℝ, ((L 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, Real.cos t, Real.sin t])
    (Δ : AddMonoidAlgebra ℤ (Fin 2 → ℤ)) :
    L.IsMultivariableAlexanderPolynomial Δ ↔ IsUnit Δ := by
  obtain rfl := Kirby.eq_complexHopf h₀ h₁
  have hc := Kirby.commutator_fundamentalGroup_complement_complexHopf
  refine ⟨fun h => h.isUnit_of_commutator_eq_bot hc, fun hΔ => ?_⟩
  obtain ⟨Δ₀, hΔ₀⟩ := Kirby.complexHopf.exists_isMultivariableAlexanderPolynomial
  exact hΔ₀.of_associated
    (associated_of_dvd_dvd (hΔ₀.isUnit_of_commutator_eq_bot hc).dvd hΔ.dvd)

/-- Value. The multivariable Alexander polynomials of the unknot, the great circle
`t ↦ (cos t, sin t, 0, 0)` of the 3-sphere, are the units `± t₀^k`. -/
theorem isMultivariableAlexanderPolynomial_unknot_iff
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : ∀ t : ℝ, ((K 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (Δ : AddMonoidAlgebra ℤ (Fin 1 → ℤ)) :
    K.IsMultivariableAlexanderPolynomial Δ ↔
      ∃ s : Fin 1 → ℤ, Δ = AddMonoidAlgebra.single s 1 ∨ Δ = AddMonoidAlgebra.single s (-1) := by
  rw [eq_greatCircle K hK, isMultivariableAlexanderPolynomial_greatCircle_iff,
    AddMonoidAlgebra.int_isUnit_iff]

/-- Example. The polynomial `1` is a multivariable Alexander polynomial of the unknot. -/
theorem isMultivariableAlexanderPolynomial_unknot_one
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : ∀ t : ℝ, ((K 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0]) :
    K.IsMultivariableAlexanderPolynomial 1 := by
  rw [eq_greatCircle K hK, isMultivariableAlexanderPolynomial_greatCircle_iff]
  exact isUnit_one

/-- Non-example. Neither `0` nor `2` is a multivariable Alexander polynomial of the unknot. -/
theorem not_isMultivariableAlexanderPolynomial_unknot_zero
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : ∀ t : ℝ, ((K 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0]) :
    ¬ K.IsMultivariableAlexanderPolynomial 0 ∧
      ¬ K.IsMultivariableAlexanderPolynomial (AddMonoidAlgebra.single 0 2) := by
  rw [eq_greatCircle K hK, isMultivariableAlexanderPolynomial_greatCircle_iff,
    isMultivariableAlexanderPolynomial_greatCircle_iff]
  refine ⟨not_isUnit_zero, fun h => ?_⟩
  have h2 := h.map (AddMonoidAlgebra.lift ℤ ℤ (Fin 1 → ℤ) (1 : Multiplicative (Fin 1 → ℤ) →* ℤ))
  rw [AddMonoidAlgebra.lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one] at h2
  exact absurd (Int.isUnit_iff.1 h2) (by decide)

/-- Link. For a knot, a link with one component, every multivariable Alexander polynomial is an
Alexander polynomial of the complement of the knot, the variable `t₀` being identified with the
variable of the Laurent polynomials in one variable. -/
theorem isAlexanderPolynomial_of_isMultivariableAlexanderPolynomial
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {Δ : AddMonoidAlgebra ℤ (Fin 1 → ℤ)} (h : K.IsMultivariableAlexanderPolynomial Δ) :
    Alexander.IsAlexanderPolynomial K.complement
      (AddMonoidAlgebra.mapDomainRingEquiv ℤ (AddEquiv.funUnique (Fin 1) ℤ) Δ) :=
  have := K.pathConnectedSpace_complement_sphere
  h.isAlexanderPolynomial

/-- Value. Every multivariable Alexander polynomial of the trefoil, the torus knot `T(2, 3)`, is
`t₀² - t₀ + 1` up to a unit. -/
theorem associated_of_isMultivariableAlexanderPolynomial_trefoil (h : Int.gcd 2 3 = 1)
    {Δ : AddMonoidAlgebra ℤ (Fin 1 → ℤ)}
    (hΔ : (torusKnot 2 3 h).IsMultivariableAlexanderPolynomial Δ) :
    Associated Δ (AddMonoidAlgebra.single (fun _ => 2) 1 - AddMonoidAlgebra.single (fun _ => 1) 1
      + 1) := by
  have := pathConnectedSpace_complement_torusKnot 2 3 h
  have h1 := (Alexander.isAlexanderPolynomial_torusKnot_two_three_complement_iff h _).1
    hΔ.isAlexanderPolynomial
  have h2 : (LaurentPolynomial.T 2 - LaurentPolynomial.T 1 + 1 : LaurentPolynomial ℤ) =
      AddMonoidAlgebra.mapDomainRingEquiv ℤ (AddEquiv.funUnique (Fin 1) ℤ)
        (AddMonoidAlgebra.single (fun _ => 2) 1 - AddMonoidAlgebra.single (fun _ => 1) 1 + 1) := by
    rw [map_add, map_sub, map_one, AddMonoidAlgebra.mapDomainRingEquiv_single,
      AddMonoidAlgebra.mapDomainRingEquiv_single]
    rfl
  rw [h2] at h1
  have h3 := h1.map (AddMonoidAlgebra.mapDomainRingEquiv ℤ (AddEquiv.funUnique (Fin 1) ℤ)).symm
  rwa [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply] at h3

/-- Value. The Laurent polynomial `t₀² - t₀ + 1` is a multivariable Alexander polynomial of the
trefoil, the torus knot `T(2, 3)`; so the multivariable Alexander polynomials of the trefoil are
exactly the Laurent polynomials associated with it. -/
theorem isMultivariableAlexanderPolynomial_trefoil_iff (h : Int.gcd 2 3 = 1)
    (Δ : AddMonoidAlgebra ℤ (Fin 1 → ℤ)) :
    (torusKnot 2 3 h).IsMultivariableAlexanderPolynomial Δ ↔
      Associated Δ (AddMonoidAlgebra.single (fun _ => 2) 1 -
        AddMonoidAlgebra.single (fun _ => 1) 1 + 1) := by
  refine ⟨associated_of_isMultivariableAlexanderPolynomial_trefoil h, fun hΔ => ?_⟩
  obtain ⟨Δ₀, h₀⟩ := (torusKnot 2 3 h).exists_isMultivariableAlexanderPolynomial
  exact h₀.of_associated
    ((associated_of_isMultivariableAlexanderPolynomial_trefoil h h₀).trans hΔ.symm)

/-- Non-example. No unit `± t₀^k`, in particular not `1`, is a multivariable Alexander polynomial
of the trefoil: the trefoil is told apart from the unknot. -/
theorem not_isMultivariableAlexanderPolynomial_trefoil_of_isUnit (h : Int.gcd 2 3 = 1)
    {Δ : AddMonoidAlgebra ℤ (Fin 1 → ℤ)} (hu : IsUnit Δ) :
    ¬ (torusKnot 2 3 h).IsMultivariableAlexanderPolynomial Δ := by
  intro hΔ
  have := pathConnectedSpace_complement_torusKnot 2 3 h
  exact Alexander.not_isAlexanderPolynomial_torusKnot_two_three_complement_of_isUnit h
    (hu.map (AddMonoidAlgebra.mapDomainRingEquiv ℤ (AddEquiv.funUnique (Fin 1) ℤ)))
    hΔ.isAlexanderPolynomial

/-- Value. The chain of three circles in the 3-sphere `|z|² + |w|² = 1` of `ℂ²`: the great circle
`w = 0`, numbered `0`, and the two parallel circles `z = 0` and `z = 1 / √2`, numbered `1` and
`2`, each linked once with the first and not with the other (a connected sum of two Hopf links).
Its multivariable Alexander polynomials are the Laurent polynomials associated with `t₀ - 1`,
that is, `± t₀^a t₁^b t₂^c (t₀ - 1)`: only the variable of the middle circle occurs.  The
complement is a pair of pants times a circle, with group `F₂ × ℤ`, and the circle factor is a
meridian of the middle circle. -/
theorem isMultivariableAlexanderPolynomial_chain_iff
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3)
    (h₀ : ∀ t : ℝ, ((L 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (h₁ : ∀ t : ℝ, ((L 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, Real.cos t, Real.sin t])
    (h₂ : ∀ t : ℝ, ((L 2 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) =
        !₂[√2 / 2, 0, √2 / 2 * Real.cos t, √2 / 2 * Real.sin t])
    (Δ : AddMonoidAlgebra ℤ (Fin 3 → ℤ)) :
    L.IsMultivariableAlexanderPolynomial Δ ↔
      Associated Δ (AddMonoidAlgebra.single (Pi.single 0 1) 1 - 1) := by
  obtain rfl := ChainLink.eq_chainLink L h₀ h₁ h₂
  obtain ⟨e, he⟩ := ChainLink.exists_mulEquiv
  obtain ⟨ψ, hψ, hker, hmer⟩ := ChainLink.chainLink.exists_monoidHom_meridian ChainLink.base
  have hΔ := Alexander.isOrder_multiModule_iff_single_sub_one e ψ hψ hker 0 fun j hj =>
    toAdd_apply_eq_zero_of_map_complementInclusion_eq_one ψ hker hmer (he j hj)
  constructor
  · intro h
    exact h.associated_sphere ⟨ChainLink.base, ψ, hψ, hker, hmer, (hΔ _).2 (Associated.refl _)⟩
  · intro h
    exact ⟨ChainLink.base, ψ, hψ, hker, hmer, (hΔ Δ).2 h⟩

/-- Example and non-example. For the chain of three circles, `tⱼ - 1` is a multivariable
Alexander polynomial exactly for the variable `t₀` of the middle circle, not for the variables
`t₁`, `t₂` of the two outer circles: the variables are attached to the components by their
meridians and cannot be exchanged. -/
theorem isMultivariableAlexanderPolynomial_chain_single_sub_one_iff
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3)
    (h₀ : ∀ t : ℝ, ((L 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (h₁ : ∀ t : ℝ, ((L 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, Real.cos t, Real.sin t])
    (h₂ : ∀ t : ℝ, ((L 2 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) =
        !₂[√2 / 2, 0, √2 / 2 * Real.cos t, √2 / 2 * Real.sin t])
    (j : Fin 3) :
    L.IsMultivariableAlexanderPolynomial (AddMonoidAlgebra.single (Pi.single j 1) 1 - 1) ↔
      j = 0 := by
  rw [isMultivariableAlexanderPolynomial_chain_iff L h₀ h₁ h₂]
  constructor
  · rintro ⟨u, hu⟩
    by_contra hj
    have e1 : Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) j (Pi.single j 1) = 1 := by simp
    have e0 : Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) j (Pi.single 0 1) = 0 := by
      simp [Ne.symm hj]
    have hF1 : AddMonoidAlgebra.mapDomainRingHom ℤ (Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) j)
        (AddMonoidAlgebra.single (Pi.single j 1) 1 - 1) = AddMonoidAlgebra.single 1 1 - 1 := by
      rw [map_sub, map_one, AddMonoidAlgebra.mapDomainRingHom_apply,
        AddMonoidAlgebra.mapDomain_single, e1]
    have hF0 : AddMonoidAlgebra.mapDomainRingHom ℤ (Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) j)
        (AddMonoidAlgebra.single (Pi.single 0 1) 1 - 1) = 0 := by
      rw [map_sub, map_one, AddMonoidAlgebra.mapDomainRingHom_apply,
        AddMonoidAlgebra.mapDomain_single, e0, ← AddMonoidAlgebra.one_def, sub_self]
    have h := congrArg
      (AddMonoidAlgebra.mapDomainRingHom ℤ (Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) j)) hu
    rw [map_mul, hF1, hF0, (u.isUnit.map _).mul_left_eq_zero, sub_eq_zero,
      AddMonoidAlgebra.one_def] at h
    exact one_ne_zero (AddMonoidAlgebra.single_left_injective (one_ne_zero (α := ℤ)) h)
  · rintro rfl
    exact Associated.refl _

/-- Value. The unlink of two components: the chain of three circles without its middle circle,
that is, the parallel circles `z = 0` and `z = 1 / √2` of the 3-sphere `|z|² + |w|² = 1` of `ℂ²`,
which bound disjoint discs.  Its only multivariable Alexander polynomial is `0`: the group of the
unlink maps onto a free group of rank two, so a Fox derivative maps its Alexander module to the
group ring by a linear map that is not zero, and the module is not a torsion module.  The
polynomial is an order of the whole module, which vanishes here, and not an order of the torsion
submodule. -/
theorem isMultivariableAlexanderPolynomial_unlink_iff
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h₀ : ∀ t : ℝ, ((L 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, Real.cos t, Real.sin t])
    (h₁ : ∀ t : ℝ, ((L 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) =
        !₂[√2 / 2, 0, √2 / 2 * Real.cos t, √2 / 2 * Real.sin t])
    (Δ : AddMonoidAlgebra ℤ (Fin 2 → ℤ)) :
    L.IsMultivariableAlexanderPolynomial Δ ↔ Δ = 0 := by
  obtain rfl := TwoUnlink.eq_unlink L h₀ h₁
  obtain ⟨ρ, hρ⟩ := TwoUnlink.exists_surjective_freeGroup
  obtain ⟨ψ, hψ, hker, hmer⟩ := TwoUnlink.unlink.exists_monoidHom_meridian TwoUnlink.base
  have hΔ := Alexander.isOrder_multiModule_iff_eq_zero_of_surjective_freeGroup ρ hρ ψ hψ hker
  constructor
  · intro h
    exact (associated_zero_iff_eq_zero Δ).1
      (h.associated_sphere ⟨TwoUnlink.base, ψ, hψ, hker, hmer, (hΔ 0).2 rfl⟩)
  · rintro rfl
    exact ⟨TwoUnlink.base, ψ, hψ, hker, hmer, (hΔ 0).2 rfl⟩

/-- Non-example. No unit is a multivariable Alexander polynomial of the unlink of two components,
whereas the polynomials of the Hopf link are exactly the units: the polynomial tells the two
links apart. -/
theorem not_isMultivariableAlexanderPolynomial_unlink_of_isUnit
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h₀ : ∀ t : ℝ, ((L 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, Real.cos t, Real.sin t])
    (h₁ : ∀ t : ℝ, ((L 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) =
        !₂[√2 / 2, 0, √2 / 2 * Real.cos t, √2 / 2 * Real.sin t])
    {Δ : AddMonoidAlgebra ℤ (Fin 2 → ℤ)} (hu : IsUnit Δ) :
    ¬ L.IsMultivariableAlexanderPolynomial Δ := by
  rw [isMultivariableAlexanderPolynomial_unlink_iff L h₀ h₁]
  exact hu.ne_zero

/-- Example. The unknot of the tests exists, with its polynomials: the 3-sphere contains a knot
that runs through the points `(cos t, sin t, 0, 0)`, and its multivariable Alexander polynomials
are the units `± t₀^k`. -/
theorem exists_unknot :
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      (∀ t : ℝ, ((K 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0]) ∧
      ∀ Δ : AddMonoidAlgebra ℤ (Fin 1 → ℤ), K.IsMultivariableAlexanderPolynomial Δ ↔
        ∃ s : Fin 1 → ℤ, Δ = AddMonoidAlgebra.single s 1 ∨ Δ = AddMonoidAlgebra.single s (-1) :=
  ⟨greatCircle, fun t => coe_greatCircle 0 t,
    isMultivariableAlexanderPolynomial_unknot_iff _ fun t => coe_greatCircle 0 t⟩

/-- Example. The Hopf link of the tests exists, with its polynomials: the 3-sphere contains a
link whose two components are the great circles `t ↦ (cos t, sin t, 0, 0)` and
`t ↦ (0, 0, cos t, sin t)`, and its multivariable Alexander polynomials are the units. -/
theorem exists_hopf :
    ∃ L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      (∀ t : ℝ, ((L 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0]) ∧
      (∀ t : ℝ, ((L 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, Real.cos t, Real.sin t]) ∧
      ∀ Δ : AddMonoidAlgebra ℤ (Fin 2 → ℤ), L.IsMultivariableAlexanderPolynomial Δ ↔ IsUnit Δ :=
  ⟨Kirby.complexHopf, Kirby.coe_complexHopf_zero, Kirby.coe_complexHopf_one,
    isMultivariableAlexanderPolynomial_hopf_iff _ Kirby.coe_complexHopf_zero
      Kirby.coe_complexHopf_one⟩

/-- Example. The chain of three circles of the tests exists, with its polynomials: the 3-sphere
contains a link whose three components are the great circle `t ↦ (cos t, sin t, 0, 0)` and the
two parallel circles `t ↦ (0, 0, cos t, sin t)` and `t ↦ (1, 0, cos t, sin t) / √2`, and its
multivariable Alexander polynomials are the Laurent polynomials associated with `t₀ - 1`. -/
theorem exists_chain :
    ∃ L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3,
      (∀ t : ℝ, ((L 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0]) ∧
      (∀ t : ℝ, ((L 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, Real.cos t, Real.sin t]) ∧
      (∀ t : ℝ, ((L 2 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) =
          !₂[√2 / 2, 0, √2 / 2 * Real.cos t, √2 / 2 * Real.sin t]) ∧
      ∀ Δ : AddMonoidAlgebra ℤ (Fin 3 → ℤ), L.IsMultivariableAlexanderPolynomial Δ ↔
        Associated Δ (AddMonoidAlgebra.single (Pi.single 0 1) 1 - 1) :=
  have h₀ := fun t => (ChainLink.chainLink_apply 0 t).trans (ChainLink.curve_zero_eq t)
  have h₁ := fun t => (ChainLink.chainLink_apply 1 t).trans (ChainLink.curve_one_eq t)
  have h₂ := fun t => (ChainLink.chainLink_apply 2 t).trans (ChainLink.curve_two_eq t)
  ⟨ChainLink.chainLink, h₀, h₁, h₂, isMultivariableAlexanderPolynomial_chain_iff _ h₀ h₁ h₂⟩

/-- Example. The unlink of two components of the tests exists, with its discs and its
polynomial: the 3-sphere contains a link whose two components are the parallel circles
`t ↦ (0, 0, cos t, sin t)` and `t ↦ (1, 0, cos t, sin t) / √2`; the two circles bound disjoint
discs in the sphere, so that they do form a trivial link (there are two continuous maps of the
plane to `ℝ⁴` that are injective on the closed unit disc and map it into the sphere, with
disjoint images, and that restrict on the unit circle to the two components); and the only
multivariable Alexander polynomial of the link is `0`. -/
theorem exists_unlink :
    ∃ (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      (D : Fin 2 → ℂ → EuclideanSpace ℝ (Fin 4)),
      (∀ t : ℝ, ((L 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, Real.cos t, Real.sin t]) ∧
      (∀ t : ℝ, ((L 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) =
          !₂[√2 / 2, 0, √2 / 2 * Real.cos t, √2 / 2 * Real.sin t]) ∧
      ((∀ i, Continuous (D i)) ∧
        (∀ i, ∀ ξ ∈ closedBall (0 : ℂ) 1, D i ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
        (∀ i, Set.InjOn (D i) (closedBall (0 : ℂ) 1)) ∧
        Disjoint (D 0 '' closedBall (0 : ℂ) 1) (D 1 '' closedBall (0 : ℂ) 1) ∧
        ∀ (i : Fin 2) (t : ℝ), D i (Complex.exp (t * Complex.I)) =
          ((L i t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))) ∧
      ∀ Δ : AddMonoidAlgebra ℤ (Fin 2 → ℤ), L.IsMultivariableAlexanderPolynomial Δ ↔ Δ = 0 :=
  have h₀ := fun t => (TwoUnlink.unlink_apply 0 t).trans (ChainLink.curve_one_eq t)
  have h₁ := fun t => (TwoUnlink.unlink_apply 1 t).trans (ChainLink.curve_two_eq t)
  ⟨TwoUnlink.unlink, TwoUnlink.disc, h₀, h₁, TwoUnlink.disc_spec,
    isMultivariableAlexanderPolynomial_unlink_iff _ h₀ h₁⟩

end Link

section Symmetrized

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- Property. The negative of a symmetrised multivariable Alexander polynomial of a link is
one. -/
theorem isSymmetrizedAlexanderPolynomial_neg {Δ : AddMonoidAlgebra ℤ (Fin n → ℚ)}
    (h : L.IsSymmetrizedAlexanderPolynomial Δ) : L.IsSymmetrizedAlexanderPolynomial (-Δ) :=
  h.neg

/-- Property. A symmetrised multivariable Alexander polynomial of a link that is not zero is
determined by the link up to sign. -/
theorem eq_or_eq_neg_of_isSymmetrizedAlexanderPolynomial
    {Δ Δ' : AddMonoidAlgebra ℤ (Fin n → ℚ)} (h : L.IsSymmetrizedAlexanderPolynomial Δ)
    (h' : L.IsSymmetrizedAlexanderPolynomial Δ') (h0 : Δ ≠ 0) : Δ' = Δ ∨ Δ' = -Δ :=
  have := L.pathConnectedSpace_complement_sphere
  h.eq_or_eq_neg h' h0

/-- Property. A symmetrised multivariable Alexander polynomial lies in
`ℤ[t₁^{±1/2}, …, tₙ^{±1/2}]`: it is the product of a multivariable Alexander polynomial of the
link with a monomial `t₁^{a₁/2} ⋯ tₙ^{aₙ/2}`, the `aᵢ` integers, and conversely such a product is
a symmetrised polynomial as soon as it is symmetric up to sign. -/
theorem isSymmetrizedAlexanderPolynomial_iff_exists_int (Δ : AddMonoidAlgebra ℤ (Fin n → ℚ)) :
    L.IsSymmetrizedAlexanderPolynomial Δ ↔
      ∃ (Δ₀ : AddMonoidAlgebra ℤ (Fin n → ℤ)) (a : Fin n → ℤ),
        L.IsMultivariableAlexanderPolynomial Δ₀ ∧
          Δ = AddMonoidAlgebra.single (fun i => (a i : ℚ) / 2) (1 : ℤ) *
            AddMonoidAlgebra.mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ)) Δ₀ ∧
          (AddMonoidAlgebra.mapDomain (fun v : Fin n → ℚ => -v) Δ = Δ ∨
            AddMonoidAlgebra.mapDomain (fun v : Fin n → ℚ => -v) Δ = -Δ) := by
  constructor
  · intro h
    obtain ⟨Δ₀, a, hΔ₀, hΔ⟩ := h.exists_int
    obtain ⟨-, -, -, -, hsym⟩ := h
    exact ⟨Δ₀, a, hΔ₀, hΔ, hsym⟩
  · rintro ⟨Δ₀, a, hΔ₀, hΔ, hsym⟩
    exact ⟨Δ₀, _, hΔ₀, hΔ, hsym⟩

/-- Property. The exponents of a symmetrised multivariable Alexander polynomial are
half-integral: for each variable `tᵢ` they all lie in `ℤ`, or all in `1/2 + ℤ`. -/
theorem exists_half_integral_of_isSymmetrizedAlexanderPolynomial
    {Δ : AddMonoidAlgebra ℤ (Fin n → ℚ)} (h : L.IsSymmetrizedAlexanderPolynomial Δ) :
    ∃ a : Fin n → ℤ, ∀ s : Fin n → ℚ, Δ.coeff s ≠ 0 → ∀ i, ∃ m : ℤ, s i = (a i : ℚ) / 2 + m := by
  classical
  obtain ⟨Δ₀, a, -, rfl⟩ := h.exists_int
  refine ⟨a, fun s hs i => ?_⟩
  rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul] at hs
  have h1 : -(fun i => (a i : ℚ) / 2) + s ∈
      (Finsupp.mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ)) Δ₀.coeff).support :=
    Finsupp.mem_support_iff.2 hs
  obtain ⟨u, -, hu⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h1)
  refine ⟨u i, ?_⟩
  have h2 := congrFun hu i
  simp only [Pi.add_apply, Pi.neg_apply] at h2
  linarith

/-- Property. The symmetrised polynomial is an invariant of the isotopy class of the link:
isotopic links in the 3-sphere have the same symmetrised multivariable Alexander polynomials. -/
theorem isSymmetrizedAlexanderPolynomial_iff_of_isotopic
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsotopicB L')
    (Δ : AddMonoidAlgebra ℤ (Fin n → ℚ)) :
    L.IsSymmetrizedAlexanderPolynomial Δ ↔ L'.IsSymmetrizedAlexanderPolynomial Δ :=
  h.isSymmetrizedAlexanderPolynomial_iff Δ

/-- Property. The symmetrised polynomial is invariant under mirror: a link and its image under
any diffeomorphism of the 3-sphere, orientation-preserving or not, have the same symmetrised
multivariable Alexander polynomials. -/
theorem isSymmetrizedAlexanderPolynomial_mapDiffeo_iff
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (Δ : AddMonoidAlgebra ℤ (Fin n → ℚ)) :
    (L.mapDiffeo Φ).IsSymmetrizedAlexanderPolynomial Δ ↔
      L.IsSymmetrizedAlexanderPolynomial Δ :=
  Knot.Link.isSymmetrizedAlexanderPolynomial_mapDiffeo_iff Φ Δ

/-- Property. The symmetrised polynomial does not depend on the overall orientation: a link and
its reverse, in which the direction of every component is reversed, have the same symmetrised
multivariable Alexander polynomials. -/
theorem isSymmetrizedAlexanderPolynomial_reverse_iff
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (Δ : AddMonoidAlgebra ℤ (Fin n → ℚ)) :
    L.reverse.IsSymmetrizedAlexanderPolynomial Δ ↔ L.IsSymmetrizedAlexanderPolynomial Δ :=
  L.isSymmetrizedAlexanderPolynomial_reverse_iff Δ

/-- Value. The symmetrised multivariable Alexander polynomials of the Hopf link, the two linked
great circles `t ↦ (cos t, sin t, 0, 0)` and `t ↦ (0, 0, cos t, sin t)` of the 3-sphere, are `1`
and `-1`. -/
theorem isSymmetrizedAlexanderPolynomial_hopf_iff
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h₀ : ∀ t : ℝ, ((L 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (h₁ : ∀ t : ℝ, ((L 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, Real.cos t, Real.sin t])
    (Δ : AddMonoidAlgebra ℤ (Fin 2 → ℚ)) :
    L.IsSymmetrizedAlexanderPolynomial Δ ↔ Δ = 1 ∨ Δ = -1 := by
  obtain rfl := Kirby.eq_complexHopf h₀ h₁
  have hc := Kirby.commutator_fundamentalGroup_complement_complexHopf
  obtain ⟨Δ₀, hΔ₀⟩ := Kirby.complexHopf.exists_isMultivariableAlexanderPolynomial
  have h1 : Kirby.complexHopf.IsMultivariableAlexanderPolynomial 1 :=
    hΔ₀.of_associated
      (associated_of_dvd_dvd (hΔ₀.isUnit_of_commutator_eq_bot hc).dvd isUnit_one.dvd)
  exact isSymmetrizedAlexanderPolynomial_iff_of_one h1 Δ

/-- Value. The symmetrised multivariable Alexander polynomials of the unknot, the great circle
`t ↦ (cos t, sin t, 0, 0)` of the 3-sphere, are `1` and `-1`. -/
theorem isSymmetrizedAlexanderPolynomial_unknot_iff
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : ∀ t : ℝ, ((K 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (Δ : AddMonoidAlgebra ℤ (Fin 1 → ℚ)) :
    K.IsSymmetrizedAlexanderPolynomial Δ ↔ Δ = 1 ∨ Δ = -1 := by
  rw [eq_greatCircle K hK, isSymmetrizedAlexanderPolynomial_greatCircle_iff]

/-- The monomial `t^s` with `s ≠ 0` is neither `1` nor `-1`. -/
theorem single_ne_one_and_ne_neg_one {s : Fin 1 → ℚ} (hs : s ≠ 0) :
    (AddMonoidAlgebra.single s (1 : ℤ) : AddMonoidAlgebra ℤ (Fin 1 → ℚ)) ≠ 1 ∧
      (AddMonoidAlgebra.single s (1 : ℤ) : AddMonoidAlgebra ℤ (Fin 1 → ℚ)) ≠ -1 := by
  constructor
  · intro h
    have h1 := congrArg AddMonoidAlgebra.coeff h
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single] at h1
    rcases (Finsupp.single_eq_single_iff _ _ _ _).1 h1 with h2 | h2
    · exact hs h2.1
    · exact one_ne_zero h2.1
  · intro h
    have h1 := congrArg AddMonoidAlgebra.coeff h
    rw [AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.single_neg, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single] at h1
    rcases (Finsupp.single_eq_single_iff _ _ _ _).1 h1 with h2 | h2
    · exact hs h2.1
    · exact one_ne_zero h2.1

/-- Non-example. Neither `t₀^{1/2}` nor `t₀`, nor `0`, is a symmetrised multivariable Alexander
polynomial of the unknot, although `t₀` is a multivariable Alexander polynomial of it: the
symmetry fixes the monomial factor. -/
theorem not_isSymmetrizedAlexanderPolynomial_unknot_single
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : ∀ t : ℝ, ((K 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0]) :
    ¬ K.IsSymmetrizedAlexanderPolynomial (AddMonoidAlgebra.single (fun _ => 1 / 2) 1) ∧
      ¬ K.IsSymmetrizedAlexanderPolynomial (AddMonoidAlgebra.single (fun _ => 1) 1) ∧
      ¬ K.IsSymmetrizedAlexanderPolynomial 0 := by
  rw [isSymmetrizedAlexanderPolynomial_unknot_iff K hK,
    isSymmetrizedAlexanderPolynomial_unknot_iff K hK,
    isSymmetrizedAlexanderPolynomial_unknot_iff K hK]
  have h1 : (fun _ => 1 / 2 : Fin 1 → ℚ) ≠ 0 := fun h => by
    have := congrFun h 0
    norm_num at this
  have h2 : (fun _ => 1 : Fin 1 → ℚ) ≠ 0 := fun h => by
    have := congrFun h 0
    norm_num at this
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases h with h | h
    · exact (single_ne_one_and_ne_neg_one h1).1 h
    · exact (single_ne_one_and_ne_neg_one h1).2 h
  · rcases h with h | h
    · exact (single_ne_one_and_ne_neg_one h2).1 h
    · exact (single_ne_one_and_ne_neg_one h2).2 h
  · rcases h with h | h
    · exact zero_ne_one h
    · exact zero_ne_one (neg_eq_zero.1 h.symm).symm

/-- Value. Every symmetrised multivariable Alexander polynomial of the trefoil, the torus knot
`T(2, 3)`, is `t₀⁻¹ - 1 + t₀` up to sign. -/
theorem eq_or_eq_neg_of_isSymmetrizedAlexanderPolynomial_trefoil (h : Int.gcd 2 3 = 1)
    {Δ : AddMonoidAlgebra ℤ (Fin 1 → ℚ)}
    (hΔ : (torusKnot 2 3 h).IsSymmetrizedAlexanderPolynomial Δ) :
    Δ = AddMonoidAlgebra.single (fun _ => -1) 1 - 1 + AddMonoidAlgebra.single (fun _ => 1) 1 ∨
      Δ = -(AddMonoidAlgebra.single (fun _ => -1) 1 - 1 +
        AddMonoidAlgebra.single (fun _ => 1) 1) := by
  obtain ⟨Δ₀, s, hΔ₀, hΔeq, hsym⟩ := hΔ
  obtain ⟨u, hu⟩ := (associated_of_isMultivariableAlexanderPolynomial_trefoil h hΔ₀).symm
  obtain ⟨b, hb⟩ := AddMonoidAlgebra.int_isUnit_iff.1 u.isUnit
  obtain ⟨ε, hε, hbε⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (u : AddMonoidAlgebra ℤ (Fin 1 → ℤ)) = AddMonoidAlgebra.single b ε := by
    rcases hb with hb | hb
    · exact ⟨1, Or.inl rfl, hb⟩
    · exact ⟨-1, Or.inr rfl, hb⟩
  have hι : ∀ p q : AddMonoidAlgebra ℤ (Fin 1 → ℤ),
      AddMonoidAlgebra.mapDomain (fun (s : Fin 1 → ℤ) (i : Fin 1) => (s i : ℚ)) (p * q) =
        AddMonoidAlgebra.mapDomain (fun (s : Fin 1 → ℤ) (i : Fin 1) => (s i : ℚ)) p *
          AddMonoidAlgebra.mapDomain (fun (s : Fin 1 → ℤ) (i : Fin 1) => (s i : ℚ)) q :=
    fun p q => AddMonoidAlgebra.mapDomain_mul (R := ℤ) ((Int.castAddHom ℚ).compLeft (Fin 1)) p q
  set p : AddMonoidAlgebra ℤ (Fin 1 → ℚ) :=
    AddMonoidAlgebra.single (fun _ => -1) 1 - 1 + AddMonoidAlgebra.single (fun _ => 1) 1 with hp
  have hp' : p = AddMonoidAlgebra.single (fun _ => -1) 1 + AddMonoidAlgebra.single 0 (-1) +
      AddMonoidAlgebra.single (fun _ => 1) 1 := by
    rw [hp, AddMonoidAlgebra.single_neg, ← AddMonoidAlgebra.one_def, sub_eq_add_neg]
  have hq : AddMonoidAlgebra.mapDomain (fun (s : Fin 1 → ℤ) (i : Fin 1) => (s i : ℚ))
      (AddMonoidAlgebra.single (fun _ => 2) 1 - AddMonoidAlgebra.single (fun _ => 1) 1 + 1) =
      AddMonoidAlgebra.single (fun _ => 1) 1 * p := by
    rw [hp', sub_eq_add_neg, ← AddMonoidAlgebra.single_neg, AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.mapDomain_add, AddMonoidAlgebra.mapDomain_add,
      AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single,
      AddMonoidAlgebra.mapDomain_single, mul_add, mul_add, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
    have e1 : (fun i : Fin 1 => (((fun _ => 2 : Fin 1 → ℤ) i : ℤ) : ℚ)) =
        (fun _ => 1 : Fin 1 → ℚ) + fun _ => 1 := by
      ext i
      simp only [Pi.add_apply]
      norm_num
    have e2 : (fun i : Fin 1 => (((fun _ => 1 : Fin 1 → ℤ) i : ℤ) : ℚ)) =
        (fun _ => 1 : Fin 1 → ℚ) + 0 := by
      ext i
      simp
    have e3 : (fun i : Fin 1 => (((0 : Fin 1 → ℤ) i : ℤ) : ℚ)) =
        (fun _ => 1 : Fin 1 → ℚ) + fun _ => -1 := by
      ext i
      simp
    rw [e1, e2, e3, mul_one, one_mul]
    abel
  set c : Fin 1 → ℚ := fun i => s i + (b i : ℚ) + 1 with hc
  have hΔ' : Δ = AddMonoidAlgebra.single c ε * p := by
    have e : ∀ (x y z : Fin 1 → ℚ) (r : ℤ),
        AddMonoidAlgebra.single x (1 : ℤ) *
            (AddMonoidAlgebra.single y (1 : ℤ) * p * AddMonoidAlgebra.single z r) =
          AddMonoidAlgebra.single (x + z + y) r * p := by
      intro x y z r
      have e1 : (AddMonoidAlgebra.single (x + z + y) r : AddMonoidAlgebra ℤ (Fin 1 → ℚ)) =
          AddMonoidAlgebra.single x (1 : ℤ) * AddMonoidAlgebra.single z r *
            AddMonoidAlgebra.single y (1 : ℤ) := by
        rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, one_mul,
          mul_one]
      rw [e1]
      ring
    rw [hΔeq, ← hu, hι, hq, hbε, AddMonoidAlgebra.mapDomain_single, e]
    rfl
  have hpsym : AddMonoidAlgebra.mapDomain (fun s : Fin 1 → ℚ => -s) p = p := by
    rw [hp', AddMonoidAlgebra.mapDomain_add, AddMonoidAlgebra.mapDomain_add,
      AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single,
      AddMonoidAlgebra.mapDomain_single, neg_zero]
    have e1 : -(fun _ => -1 : Fin 1 → ℚ) = fun _ => 1 := by
      ext i
      simp
    have e2 : -(fun _ => 1 : Fin 1 → ℚ) = fun _ => -1 := by
      ext i
      simp
    rw [e1, e2]
    abel
  have hp0 : p ≠ 0 := by
    intro h0
    have h1 := congrArg (fun q : AddMonoidAlgebra ℤ (Fin 1 → ℚ) => q.coeff 0) h0
    have e1 : (fun _ => -1 : Fin 1 → ℚ) ≠ 0 := fun h => by
      have := congrFun h 0
      norm_num at this
    have e2 : (fun _ => 1 : Fin 1 → ℚ) ≠ 0 := fun h => by
      have := congrFun h 0
      norm_num at this
    simp only [hp', AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
      Finsupp.add_apply, Finsupp.single_eq_same, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at h1
    rw [Finsupp.single_eq_of_ne (Ne.symm e1), Finsupp.single_eq_of_ne (Ne.symm e2)] at h1
    norm_num at h1
  have hc0 : c = 0 := by
    refine AddMonoidAlgebra.eq_zero_of_mapDomain_neg_single_mul (fun d hd => ?_) hp0 hε
      (Or.inl hpsym) ?_
    · ext i
      have h1 := congrFun hd i
      simp only [Pi.add_apply, Pi.zero_apply] at h1 ⊢
      linarith
    · rw [← hΔ']
      exact hsym
  rw [hΔ', hc0]
  rcases hε with rfl | rfl
  · left
    rw [← AddMonoidAlgebra.one_def, one_mul]
  · right
    rw [AddMonoidAlgebra.single_neg, ← AddMonoidAlgebra.one_def, neg_one_mul]

/-- Value. The symmetrised multivariable Alexander polynomials of the trefoil, the torus knot
`T(2, 3)`, are `t₀⁻¹ - 1 + t₀` and its negative. -/
theorem isSymmetrizedAlexanderPolynomial_trefoil_iff (h : Int.gcd 2 3 = 1)
    (Δ : AddMonoidAlgebra ℤ (Fin 1 → ℚ)) :
    (torusKnot 2 3 h).IsSymmetrizedAlexanderPolynomial Δ ↔
      Δ = AddMonoidAlgebra.single (fun _ => -1) 1 - 1 + AddMonoidAlgebra.single (fun _ => 1) 1 ∨
      Δ = -(AddMonoidAlgebra.single (fun _ => -1) 1 - 1 +
        AddMonoidAlgebra.single (fun _ => 1) 1) := by
  have key : (torusKnot 2 3 h).IsSymmetrizedAlexanderPolynomial
      (AddMonoidAlgebra.single (fun _ => -1) 1 - 1 + AddMonoidAlgebra.single (fun _ => 1) 1) := by
    refine ⟨_, fun _ => -1, (isMultivariableAlexanderPolynomial_trefoil_iff h _).2
      (Associated.refl _), ?_, Or.inl ?_⟩
    · have hl : (AddMonoidAlgebra.single (fun _ => -1) 1 - 1 +
          AddMonoidAlgebra.single (fun _ => 1) 1 : AddMonoidAlgebra ℤ (Fin 1 → ℚ)) =
          AddMonoidAlgebra.single (fun _ => -1) 1 + AddMonoidAlgebra.single 0 (-1) +
            AddMonoidAlgebra.single (fun _ => 1) 1 := by
        rw [AddMonoidAlgebra.single_neg, ← AddMonoidAlgebra.one_def, sub_eq_add_neg]
      have hr : (AddMonoidAlgebra.single (fun _ => 2) 1 - AddMonoidAlgebra.single (fun _ => 1) 1 +
          1 : AddMonoidAlgebra ℤ (Fin 1 → ℤ)) =
          AddMonoidAlgebra.single (fun _ => 2) 1 + AddMonoidAlgebra.single (fun _ => 1) (-1) +
            AddMonoidAlgebra.single 0 1 := by
        rw [AddMonoidAlgebra.single_neg, ← AddMonoidAlgebra.one_def, sub_eq_add_neg]
      rw [hl, hr, AddMonoidAlgebra.mapDomain_add, AddMonoidAlgebra.mapDomain_add,
        AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single,
        AddMonoidAlgebra.mapDomain_single, mul_add, mul_add, AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
      have e1 : ((fun _ => -1 : Fin 1 → ℚ) +
          fun i : Fin 1 => (((fun _ => 2 : Fin 1 → ℤ) i : ℤ) : ℚ)) = (fun _ => 1 : Fin 1 → ℚ) := by
        ext i
        simp only [Pi.add_apply]
        norm_num
      have e2 : ((fun _ => -1 : Fin 1 → ℚ) +
          fun i : Fin 1 => (((fun _ => 1 : Fin 1 → ℤ) i : ℤ) : ℚ)) = (0 : Fin 1 → ℚ) := by
        ext i
        simp
      have e3 : ((fun _ => -1 : Fin 1 → ℚ) +
          fun i : Fin 1 => (((0 : Fin 1 → ℤ) i : ℤ) : ℚ)) = (fun _ => -1 : Fin 1 → ℚ) := by
        ext i
        simp
      rw [e1, e2, e3, mul_one, one_mul]
      abel
    · have hl : (AddMonoidAlgebra.single (fun _ => -1) 1 - 1 +
          AddMonoidAlgebra.single (fun _ => 1) 1 : AddMonoidAlgebra ℤ (Fin 1 → ℚ)) =
          AddMonoidAlgebra.single (fun _ => -1) 1 + AddMonoidAlgebra.single 0 (-1) +
            AddMonoidAlgebra.single (fun _ => 1) 1 := by
        rw [AddMonoidAlgebra.single_neg, ← AddMonoidAlgebra.one_def, sub_eq_add_neg]
      rw [hl, AddMonoidAlgebra.mapDomain_add, AddMonoidAlgebra.mapDomain_add,
        AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single,
        AddMonoidAlgebra.mapDomain_single]
      have e1 : -(fun _ => -1 : Fin 1 → ℚ) = fun _ => 1 := by
        ext i
        simp
      have e2 : -(fun _ => 1 : Fin 1 → ℚ) = fun _ => -1 := by
        ext i
        simp
      rw [e1, e2, neg_zero]
      abel
  constructor
  · exact eq_or_eq_neg_of_isSymmetrizedAlexanderPolynomial_trefoil h
  · rintro (rfl | rfl)
    · exact key
    · exact isSymmetrizedAlexanderPolynomial_neg key

/-- The exponents `(1/2, 0, 0)` and `(-1/2, 0, 0)` are different. -/
theorem single_half_ne : (Pi.single 0 (1 / 2) : Fin 3 → ℚ) ≠ Pi.single 0 (-1 / 2) := by
  intro h
  have h1 := congrFun h 0
  simp only [Pi.single_eq_same] at h1
  norm_num at h1

/-- The Laurent polynomial `t₀^{1/2} - t₀^{-1/2}` in three variables changes sign under the
inversion of the variables. -/
theorem mapDomain_neg_single_half_sub :
    AddMonoidAlgebra.mapDomain (fun v : Fin 3 → ℚ => -v)
      (AddMonoidAlgebra.single (Pi.single 0 (1 / 2)) 1 -
        AddMonoidAlgebra.single (Pi.single 0 (-1 / 2)) 1 : AddMonoidAlgebra ℤ (Fin 3 → ℚ)) =
      -(AddMonoidAlgebra.single (Pi.single 0 (1 / 2)) 1 -
        AddMonoidAlgebra.single (Pi.single 0 (-1 / 2)) 1) := by
  have e1 : -(Pi.single 0 (1 / 2) : Fin 3 → ℚ) = Pi.single 0 (-1 / 2) := by
    rw [← Pi.single_neg]
    congr 1
    norm_num
  have e2 : -(Pi.single 0 (-1 / 2) : Fin 3 → ℚ) = Pi.single 0 (1 / 2) := by
    rw [← Pi.single_neg]
    congr 1
    norm_num
  have hl : (AddMonoidAlgebra.single (Pi.single 0 (1 / 2)) 1 -
      AddMonoidAlgebra.single (Pi.single 0 (-1 / 2)) 1 : AddMonoidAlgebra ℤ (Fin 3 → ℚ)) =
      AddMonoidAlgebra.single (Pi.single 0 (1 / 2)) 1 +
        AddMonoidAlgebra.single (Pi.single 0 (-1 / 2)) (-1) := by
    rw [AddMonoidAlgebra.single_neg, sub_eq_add_neg]
  rw [hl, AddMonoidAlgebra.mapDomain_add, AddMonoidAlgebra.mapDomain_single,
    AddMonoidAlgebra.mapDomain_single, e1, e2, AddMonoidAlgebra.single_neg,
    AddMonoidAlgebra.single_neg]
  abel

/-- Value. The symmetrised multivariable Alexander polynomials of the chain of three circles, the
great circle `w = 0` and the two parallel circles `z = 0` and `z = 1 / √2` of the 3-sphere, are
`t₀^{1/2} - t₀^{-1/2}` and its negative, where `t₀` is the variable of the middle circle: the
exponents are half-integers that are not integers. -/
theorem isSymmetrizedAlexanderPolynomial_chain_iff
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3)
    (h₀ : ∀ t : ℝ, ((L 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (h₁ : ∀ t : ℝ, ((L 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, Real.cos t, Real.sin t])
    (h₂ : ∀ t : ℝ, ((L 2 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) =
        !₂[√2 / 2, 0, √2 / 2 * Real.cos t, √2 / 2 * Real.sin t])
    (Δ : AddMonoidAlgebra ℤ (Fin 3 → ℚ)) :
    L.IsSymmetrizedAlexanderPolynomial Δ ↔
      Δ = AddMonoidAlgebra.single (Pi.single 0 (1 / 2)) 1 -
        AddMonoidAlgebra.single (Pi.single 0 (-1 / 2)) 1 ∨
      Δ = -(AddMonoidAlgebra.single (Pi.single 0 (1 / 2)) 1 -
        AddMonoidAlgebra.single (Pi.single 0 (-1 / 2)) 1) := by
  have := L.pathConnectedSpace_complement_sphere
  have h0 : (AddMonoidAlgebra.single (Pi.single 0 (1 / 2)) 1 -
      AddMonoidAlgebra.single (Pi.single 0 (-1 / 2)) 1 : AddMonoidAlgebra ℤ (Fin 3 → ℚ)) ≠ 0 := by
    rw [Ne, sub_eq_zero]
    exact fun h =>
      single_half_ne (AddMonoidAlgebra.single_left_injective (one_ne_zero (α := ℤ)) h)
  have key : L.IsSymmetrizedAlexanderPolynomial
      (AddMonoidAlgebra.single (Pi.single 0 (1 / 2)) 1 -
        AddMonoidAlgebra.single (Pi.single 0 (-1 / 2)) 1) := by
    refine ⟨_, Pi.single 0 (-1 / 2), (isMultivariableAlexanderPolynomial_chain_iff L h₀ h₁ h₂ _).2
      (Associated.refl _), ?_, Or.inr mapDomain_neg_single_half_sub⟩
    have e1 : (Pi.single 0 (-1 / 2) : Fin 3 → ℚ) +
        (fun i : Fin 3 => (((Pi.single 0 1 : Fin 3 → ℤ) i : ℤ) : ℚ)) = Pi.single 0 (1 / 2) := by
      ext i
      by_cases hi : i = 0
      · subst hi
        simp only [Pi.add_apply, Pi.single_eq_same]
        norm_num
      · simp [hi]
    have e2 : (Pi.single 0 (-1 / 2) : Fin 3 → ℚ) +
        (fun i : Fin 3 => (((0 : Fin 3 → ℤ) i : ℤ) : ℚ)) = Pi.single 0 (-1 / 2) := by
      ext i
      simp
    have hr : (AddMonoidAlgebra.single (Pi.single 0 1) 1 - 1 :
        AddMonoidAlgebra ℤ (Fin 3 → ℤ)) =
        AddMonoidAlgebra.single (Pi.single 0 1) 1 + AddMonoidAlgebra.single 0 (-1) := by
      rw [AddMonoidAlgebra.single_neg, ← AddMonoidAlgebra.one_def, sub_eq_add_neg]
    rw [hr, AddMonoidAlgebra.mapDomain_add, AddMonoidAlgebra.mapDomain_single,
      AddMonoidAlgebra.mapDomain_single, mul_add, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, e1, e2, mul_one, one_mul, AddMonoidAlgebra.single_neg,
      sub_eq_add_neg]
  constructor
  · intro hΔ
    exact key.eq_or_eq_neg hΔ h0
  · rintro (rfl | rfl)
    · exact key
    · exact key.neg

/-- Value. The symmetrised multivariable Alexander polynomials of the chain of three circles
change sign under the inversion of all variables and are not invariant under it: the symmetry in
the definition holds up to sign only, and the sign `-` does occur. -/
theorem mapDomain_neg_of_isSymmetrizedAlexanderPolynomial_chain
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3)
    (h₀ : ∀ t : ℝ, ((L 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (h₁ : ∀ t : ℝ, ((L 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, Real.cos t, Real.sin t])
    (h₂ : ∀ t : ℝ, ((L 2 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) =
        !₂[√2 / 2, 0, √2 / 2 * Real.cos t, √2 / 2 * Real.sin t])
    {Δ : AddMonoidAlgebra ℤ (Fin 3 → ℚ)} (hΔ : L.IsSymmetrizedAlexanderPolynomial Δ) :
    AddMonoidAlgebra.mapDomain (fun v : Fin 3 → ℚ => -v) Δ = -Δ ∧
      AddMonoidAlgebra.mapDomain (fun v : Fin 3 → ℚ => -v) Δ ≠ Δ := by
  have hanti : AddMonoidAlgebra.mapDomain (fun v : Fin 3 → ℚ => -v) Δ = -Δ := by
    rcases (isSymmetrizedAlexanderPolynomial_chain_iff L h₀ h₁ h₂ Δ).1 hΔ with rfl | rfl
    · exact mapDomain_neg_single_half_sub
    · rw [AddMonoidAlgebra.mapDomain_neg', mapDomain_neg_single_half_sub]
  refine ⟨hanti, fun h => ?_⟩
  have h2 : Δ = 0 := by
    have h3 : Δ = -Δ := h.symm.trans hanti
    have h4 : (2 : ℤ) • Δ = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h3]
      exact neg_add_cancel Δ
    exact (smul_eq_zero.1 h4).resolve_left two_ne_zero
  subst h2
  rcases (isSymmetrizedAlexanderPolynomial_chain_iff L h₀ h₁ h₂ 0).1 hΔ with h5 | h5
  · rw [eq_comm, sub_eq_zero] at h5
    exact single_half_ne (AddMonoidAlgebra.single_left_injective (one_ne_zero (α := ℤ)) h5)
  · rw [eq_comm, neg_eq_zero, sub_eq_zero] at h5
    exact single_half_ne (AddMonoidAlgebra.single_left_injective (one_ne_zero (α := ℤ)) h5)

/-- Value. The only symmetrised multivariable Alexander polynomial of the unlink of two
components, the parallel circles `z = 0` and `z = 1 / √2` of the 3-sphere, is `0`. -/
theorem isSymmetrizedAlexanderPolynomial_unlink_iff
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h₀ : ∀ t : ℝ, ((L 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, Real.cos t, Real.sin t])
    (h₁ : ∀ t : ℝ, ((L 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) =
        !₂[√2 / 2, 0, √2 / 2 * Real.cos t, √2 / 2 * Real.sin t])
    (Δ : AddMonoidAlgebra ℤ (Fin 2 → ℚ)) :
    L.IsSymmetrizedAlexanderPolynomial Δ ↔ Δ = 0 := by
  constructor
  · rintro ⟨Δ₀, s, h, hΔ, -⟩
    rw [(MultiSanity.isMultivariableAlexanderPolynomial_unlink_iff L h₀ h₁ Δ₀).1 h] at hΔ
    rw [hΔ, AddMonoidAlgebra.mapDomain_zero, mul_zero]
  · rintro rfl
    refine ⟨0, 0, (MultiSanity.isMultivariableAlexanderPolynomial_unlink_iff L h₀ h₁ 0).2 rfl,
      ?_, Or.inl ?_⟩
    · rw [AddMonoidAlgebra.mapDomain_zero, mul_zero]
    · rw [AddMonoidAlgebra.mapDomain_zero]

end Symmetrized

end Knot.Link.MultiSanity
