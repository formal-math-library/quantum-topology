/-
Tests for quasi-bialgebras for a completed tensor product.
-/
import Canon.Hopf.AdicQuasiBialgebra
import Canon.Lemmas.Hopf.AdicFunAlg
import Canon.Lemmas.Hopf.AdicCompletionEquiv
import Canon.Lemmas.Hopf.InvolutionTwist
import Canon.Lemmas.Hopf.OrderTwoTwist
import Canon.Hopf.QuasiBialgebra.Sanity
import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# Tests for quasi-bialgebras for a completed tensor product

Quasi-bialgebras over `k` give examples at every ideal, and at `I = ⊥` they are all of them.
The function algebras of finite monoids with 3-cocycles are commutative examples; the twist of
the group algebra `𝔽₅[S₃]` by an element of order two is one that is not commutative
(`exists_involutionTwist`).
-/

namespace Hopf

namespace AdicQuasiBialgebraSanity

open scoped TensorProduct

open AdicAlgebra

universe u v

variable {k : Type u} [CommRing k] (I : Ideal k) {H : Type v} [Ring H] [Algebra k H]

section Algebraic

/-- A quasi-bialgebra over `k` is a quasi-bialgebra for the `I`-adically completed tensor
product, for every ideal `I`: its comultiplication and associator are read in the completions
of `H ⊗ H` and `(H ⊗ H) ⊗ H`. -/
theorem exists_of_quasiBialgebra (Q₀ : QuasiBialgebra k H) :
    ∃ Q : AdicQuasiBialgebra I H, Q.comul = (of I (H ⊗[k] H)).comp Q₀.comul ∧
      Q.counit = Q₀.counit ∧
      Q.associator = Units.map (of I ((H ⊗[k] H) ⊗[k] H)).toMonoidHom Q₀.associator :=
  ⟨⟨_, _, _, fun h => (comul_associator_of_iff I _ _ h).2 (congrArg _ (Q₀.comul_associator h)),
    (pentagon_of_iff I _ _).2 (congrArg _ Q₀.pentagon),
    fun h => (counit_comul_of_iff I _ _ h).2 (congrArg _ (Q₀.counit_comul h)),
    fun h => (comul_counit_of_iff I _ _ h).2 (congrArg _ (Q₀.comul_counit h)),
    (counit_associator_of_iff I _ _).2 (congrArg _ Q₀.counit_associator)⟩, rfl, rfl, rfl⟩

/-- When the tensor powers of `H` are separated, as for `I = ⊥`, a comultiplication with values
in `H ⊗ H`, a counit and an associator in `(H ⊗ H) ⊗ H` form a quasi-bialgebra for the completed
tensor product exactly when they form a quasi-bialgebra over `k`. -/
theorem exists_iff_exists_quasiBialgebra [IsHausdorff I H] [IsHausdorff I (H ⊗[k] H)]
    [IsHausdorff I ((H ⊗[k] H) ⊗[k] H)] [IsHausdorff I (((H ⊗[k] H) ⊗[k] H) ⊗[k] H)]
    (Δ₀ : H →ₐ[k] H ⊗[k] H) (ε₀ : H →ₐ[k] k) (Φ₀ : ((H ⊗[k] H) ⊗[k] H)ˣ) :
    (∃ Q : AdicQuasiBialgebra I H, Q.comul = (of I (H ⊗[k] H)).comp Δ₀ ∧ Q.counit = ε₀ ∧
        Q.associator = Units.map (of I ((H ⊗[k] H) ⊗[k] H)).toMonoidHom Φ₀) ↔
      ∃ Q₀ : QuasiBialgebra k H, Q₀.comul = Δ₀ ∧ Q₀.counit = ε₀ ∧ Q₀.associator = Φ₀ := by
  constructor
  · rintro ⟨⟨Δ, ε, Φ, l₁, l₂, l₃, l₄, l₅⟩, h₁, h₂, h₃⟩
    simp only at h₁ h₂ h₃
    subst h₁ h₂ h₃
    exact ⟨⟨Δ₀, ε, Φ₀, fun h => of_injective I _ ((comul_associator_of_iff I _ _ h).1 (l₁ h)),
      of_injective I _ ((pentagon_of_iff I _ _).1 l₂),
      fun h => of_injective I _ ((counit_comul_of_iff I _ _ h).1 (l₃ h)),
      fun h => of_injective I _ ((comul_counit_of_iff I _ _ h).1 (l₄ h)),
      of_injective I _ ((counit_associator_of_iff I _ _).1 l₅)⟩, rfl, rfl, rfl⟩
  · rintro ⟨Q₀, rfl, rfl, rfl⟩
    exact exists_of_quasiBialgebra I Q₀

/-- For the algebraic tensor product, the case `I = ⊥`, the quasi-bialgebras for the completed
tensor product are the quasi-bialgebras over `k`: each comes from exactly one of them. -/
theorem existsUnique_quasiBialgebra_bot (Q : AdicQuasiBialgebra (⊥ : Ideal k) H) :
    ∃! Q₀ : QuasiBialgebra k H, Q.comul = (of ⊥ (H ⊗[k] H)).comp Q₀.comul ∧
      Q.counit = Q₀.counit ∧
      Q.associator = Units.map (of ⊥ ((H ⊗[k] H) ⊗[k] H)).toMonoidHom Q₀.associator := by
  have hΔ : Q.comul = (of ⊥ (H ⊗[k] H)).comp
      ((ofEquiv ⊥ (H ⊗[k] H)).symm.toAlgHom.comp Q.comul) :=
    AlgHom.ext fun x => ((ofEquiv ⊥ (H ⊗[k] H)).apply_symm_apply (Q.comul x)).symm
  have hΦ : Q.associator = Units.map (of ⊥ ((H ⊗[k] H) ⊗[k] H)).toMonoidHom
      (Units.map (ofEquiv ⊥ ((H ⊗[k] H) ⊗[k] H)).symm.toAlgHom.toMonoidHom Q.associator) :=
    Units.ext ((ofEquiv ⊥ ((H ⊗[k] H) ⊗[k] H)).apply_symm_apply Q.associator.val).symm
  obtain ⟨Q₀, h₁, h₂, h₃⟩ := (exists_iff_exists_quasiBialgebra ⊥ _ Q.counit _).1
    ⟨Q, hΔ, rfl, hΦ⟩
  refine ⟨Q₀, ⟨hΔ.trans (congrArg _ h₁.symm), h₂.symm, hΦ.trans (congrArg _ h₃.symm)⟩, ?_⟩
  rintro Q₁ ⟨e₁, e₂, e₃⟩
  refine QuasiBialgebra.ext_data (AlgHom.ext fun x => of_injective (⊥ : Ideal k) _ ?_) ?_
    (Units.ext (of_injective (⊥ : Ideal k) _ ?_))
  · exact (DFunLike.congr_fun e₁ x).symm.trans
      (DFunLike.congr_fun (hΔ.trans (congrArg _ h₁.symm)) x)
  · exact e₂.symm.trans h₂.symm
  · exact (congrArg Units.val e₃).symm.trans
      (congrArg Units.val (hΦ.trans (congrArg _ h₃.symm)))

end Algebraic

section Mathlib

/-- The completion of `H ⊗ H` in which the comultiplication takes its values is Mathlib's
`I`-adic completion of the `k`-module `H ⊗ H`: a linear equivalence carries the canonical map of
the one to that of the other, and a class of `s` modulo `Iⁿ (H ⊗ H)` in a value of the
comultiplication to the class of `s` modulo `Iⁿ • ⊤`. -/
theorem exists_linearEquiv_adicCompletion (Q : AdicQuasiBialgebra I H) :
    ∃ e : completion I (H ⊗[k] H) ≃ₗ[k] AdicCompletion I (H ⊗[k] H),
      (∀ x, e (of I (H ⊗[k] H) x) = AdicCompletion.of I (H ⊗[k] H) x) ∧
      ∀ (h : H) (n : ℕ) (s : H ⊗[k] H),
        (Q.comul h).1 n = Ideal.Quotient.mk (powIdeal I (H ⊗[k] H) n) s →
          (e (Q.comul h)).val n =
            Submodule.Quotient.mk (p := (I ^ n • ⊤ : Submodule k (H ⊗[k] H))) s :=
  ⟨completionEquiv I (H ⊗[k] H), completionEquiv_of I (H ⊗[k] H), fun h n s hs => by
    rw [completionEquiv_val, hs, quotientEquiv_mk]⟩

/-- The completion of the ground ring, as an algebra over itself, is the completed ring of
Mathlib: the identification of the modules is multiplicative and carries the canonical map of
the one to that of the other. -/
theorem exists_ringEquiv_adicCompletion :
    ∃ e : completion I k ≃+* AdicCompletion I k, ∀ r, e (of I k r) = AdicCompletion.of I k r :=
  ⟨{ (completionEquiv I k).toEquiv with
      map_mul' := completionEquiv_mul I
      map_add' := (completionEquiv I k).map_add }, completionEquiv_of I k⟩

end Mathlib

section Laws

variable {I}

/-- When the associator is `1`, the comultiplication is coassociative:
`(id ⊗̂ Δ)(Δ h) = (Δ ⊗̂ id)(Δ h)`. -/
theorem comul_coassoc_of_associator_eq_one (Q : AdicQuasiBialgebra I H)
    (hQ : Q.associator = 1) (h : H) :
    comulRight I H Q.comul (Q.comul h) = comulLeft I Q.comul (Q.comul h) := by
  have e := Q.comul_associator h
  rwa [hQ, Units.val_one, mul_one, one_mul] at e

/-- The comultiplication of a quasi-bialgebra is injective when `H` is separated: the counit
recovers `h` from `Δ h`. -/
theorem comul_injective [IsHausdorff I H] (Q : AdicQuasiBialgebra I H) :
    Function.Injective Q.comul := by
  intro x y h
  apply of_injective I H
  rw [← Q.counit_comul x, ← Q.counit_comul y, h]

end Laws

section Bialgebra

/-- A bialgebra is a quasi-bialgebra for the completed tensor product with associator `1`. -/
theorem exists_of_bialgebra (H : Type v) [Ring H] [Bialgebra k H] :
    ∃ Q : AdicQuasiBialgebra I H,
      Q.comul = (of I (H ⊗[k] H)).comp (Bialgebra.comulAlgHom k H) ∧
      Q.counit = Bialgebra.counitAlgHom k H ∧ Q.associator = 1 := by
  obtain ⟨Q, h₁, h₂, h₃⟩ := exists_of_quasiBialgebra I (QuasiBialgebra.ofBialgebra k H)
  exact ⟨Q, h₁, h₂, h₃.trans (map_one _)⟩

end Bialgebra

section FunctionAlgebra

set_option maxSynthPendingDepth 2

variable [Nontrivial k] {M : Type v} [Fintype M] [DecidableEq M]

/-- The functions on a finite set `M` with a binary operation `m`, an element `e` and a
function `ω` with invertible values: the comultiplication `(Δ f)(a, b) = f (m a b)`, the counit
`f ↦ f e` and the associator with the values `ω a b c` form a quasi-bialgebra exactly when `m`
is associative with two-sided identity `e` and `ω` is a normalised 3-cocycle. Each law of a
quasi-bialgebra is one of these conditions. -/
theorem exists_funAlg_iff [IsHausdorff I (M → k)] [IsHausdorff I ((M → k) ⊗[k] (M → k))]
    [IsHausdorff I (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))]
    [IsHausdorff I ((((M → k) ⊗[k] (M → k)) ⊗[k] (M → k)) ⊗[k] (M → k))]
    (m : M → M → M) (e : M) (ω : M → M → M → kˣ) :
    (∃ Q : AdicQuasiBialgebra I (M → k),
        Q.comul = (of I ((M → k) ⊗[k] (M → k))).comp (FunAlg.comul k m) ∧
        Q.counit = FunAlg.counit k e ∧
        Q.associator = Units.map (of I (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))).toMonoidHom
          (FunAlg.unitThree ω)) ↔
      (∀ a b c, m a (m b c) = m (m a b) c) ∧
      (∀ a b c d, ω a b (m c d) * ω (m a b) c d = ω b c d * ω a (m b c) d * ω a b c) ∧
      (∀ a, m e a = a) ∧ (∀ a, m a e = a) ∧ ∀ a c, ω a e c = 1 := by
  constructor
  · rintro ⟨⟨Δ, ε, Φ, l₁, l₂, l₃, l₄, l₅⟩, h₁, h₂, h₃⟩
    simp only at h₁ h₂ h₃
    subst h₁ h₂ h₃
    exact ⟨(funAlg_comul_associator_iff I m ω).1 l₁, (funAlg_pentagon_iff I m ω).1 l₂,
      (funAlg_counit_comul_iff I m e).1 l₃, (funAlg_comul_counit_iff I m e).1 l₄,
      (funAlg_counit_associator_iff I e ω).1 l₅⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    exact ⟨⟨_, _, _, funAlg_comul_associator I m ω h₁, funAlg_pentagon I m ω h₂,
      funAlg_counit_comul I m e h₃, funAlg_comul_counit I m e h₄,
      funAlg_counit_associator I e ω h₅⟩, rfl, rfl, rfl⟩

/-- The function algebra of a finite monoid with a normalised 3-cocycle `ω` is a quasi-bialgebra
for the completed tensor product at every ideal. -/
theorem exists_funAlg_monoid [Monoid M] (ω : M → M → M → kˣ)
    (hω : ∀ a b c d, ω a b (c * d) * ω (a * b) c d = ω b c d * ω a (b * c) d * ω a b c)
    (hn : ∀ a c, ω a 1 c = 1) :
    ∃ Q : AdicQuasiBialgebra I (M → k),
      Q.comul = (of I ((M → k) ⊗[k] (M → k))).comp (FunAlg.comul k (· * ·)) ∧
      Q.counit = FunAlg.counit k 1 ∧
      Q.associator = Units.map (of I (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))).toMonoidHom
        (FunAlg.unitThree ω) :=
  ⟨⟨_, _, _, funAlg_comul_associator I (· * ·) ω fun a b c => (mul_assoc a b c).symm,
    funAlg_pentagon I (· * ·) ω hω, funAlg_counit_comul I (· * ·) 1 one_mul,
    funAlg_comul_counit I (· * ·) 1 mul_one, funAlg_counit_associator I 1 ω hn⟩, rfl, rfl, rfl⟩

end FunctionAlgebra

section Examples

set_option maxSynthPendingDepth 2

/-- The functions on the group of order two with the associator `Φ` whose value is `-1` at
`(-1, -1, -1)` and `1` elsewhere form a quasi-bialgebra, for every ideal. -/
theorem exists_signCocycle [Nontrivial k] :
    ∃ Q : AdicQuasiBialgebra I (ℤˣ → k),
      Q.comul = (of I ((ℤˣ → k) ⊗[k] (ℤˣ → k))).comp (FunAlg.comul k (· * ·)) ∧
      Q.counit = FunAlg.counit k 1 ∧
      Q.associator = Units.map (of I (((ℤˣ → k) ⊗[k] (ℤˣ → k)) ⊗[k] (ℤˣ → k))).toMonoidHom
        (FunAlg.unitThree (FunAlg.signCocycle k)) :=
  exists_funAlg_monoid I (FunAlg.signCocycle k) FunAlg.signCocycle_cocycle
    FunAlg.signCocycle_normalised

/-- The same functions over the power series ring `ℚ⟦X⟧`, for the `X`-adically completed tensor
product: a quasi-bialgebra over a power series ring. -/
theorem exists_signCocycle_powerSeries :
    ∃ Q : AdicQuasiBialgebra (Ideal.span {(PowerSeries.X : PowerSeries ℚ)})
        (ℤˣ → PowerSeries ℚ),
      Q.counit = FunAlg.counit (PowerSeries ℚ) 1 ∧
      Q.associator = Units.map (of (Ideal.span {(PowerSeries.X : PowerSeries ℚ)})
        (((ℤˣ → PowerSeries ℚ) ⊗[PowerSeries ℚ] (ℤˣ → PowerSeries ℚ)) ⊗[PowerSeries ℚ]
          (ℤˣ → PowerSeries ℚ))).toMonoidHom
        (FunAlg.unitThree (FunAlg.signCocycle (PowerSeries ℚ))) := by
  obtain ⟨Q, -, h₂, h₃⟩ :=
    exists_signCocycle (Ideal.span {(PowerSeries.X : PowerSeries ℚ)})
  exact ⟨Q, h₂, h₃⟩

/-- Over `ℚ`, for the algebraic tensor product, the associator of this quasi-bialgebra is not
`1`: it is not the quasi-bialgebra of a bialgebra. -/
theorem units_map_of_unitThree_signCocycle_ne_one :
    Units.map (of (⊥ : Ideal ℚ) (((ℤˣ → ℚ) ⊗[ℚ] (ℤˣ → ℚ)) ⊗[ℚ] (ℤˣ → ℚ))).toMonoidHom
      (FunAlg.unitThree (FunAlg.signCocycle ℚ)) ≠ 1 := by
  intro h
  have h' := congrArg (FunAlg.evalThree ℚ (-1 : ℤˣ) (-1) (-1))
    (of_injective ⊥ _ ((congrArg Units.val h).trans (map_one (of ⊥ _)).symm))
  rw [FunAlg.evalThree_unitThree, map_one] at h'
  simp [FunAlg.signCocycle] at h'
  norm_num at h'

/-- The functions on a point with the associator `2` do not form a quasi-bialgebra: the
pentagon identity fails. -/
theorem not_exists_unitThree_two :
    ¬ ∃ Q : AdicQuasiBialgebra (⊥ : Ideal ℚ) (Unit → ℚ),
      Q.comul = (of ⊥ ((Unit → ℚ) ⊗[ℚ] (Unit → ℚ))).comp (FunAlg.comul ℚ fun _ _ => ()) ∧
      Q.counit = FunAlg.counit ℚ () ∧
      Q.associator = Units.map (of ⊥ (((Unit → ℚ) ⊗[ℚ] (Unit → ℚ)) ⊗[ℚ] (Unit → ℚ))).toMonoidHom
        (FunAlg.unitThree fun _ _ _ => Units.mk0 2 two_ne_zero) := by
  intro h
  have h' := ((exists_funAlg_iff ⊥ _ _ _).1 h).2.2.2.2 () ()
  have h'' := congrArg Units.val h'
  norm_num at h''

/-- The functions on two points with `(Δ f)(a, b) = f a` do not form a quasi-bialgebra with the
counit `f ↦ f true` and the associator `1`: the left counit law fails. -/
theorem not_exists_comul_fst :
    ¬ ∃ Q : AdicQuasiBialgebra (⊥ : Ideal ℚ) (Bool → ℚ),
      Q.comul = (of ⊥ ((Bool → ℚ) ⊗[ℚ] (Bool → ℚ))).comp (FunAlg.comul ℚ fun a _ => a) ∧
      Q.counit = FunAlg.counit ℚ true ∧
      Q.associator = Units.map (of ⊥ (((Bool → ℚ) ⊗[ℚ] (Bool → ℚ)) ⊗[ℚ] (Bool → ℚ))).toMonoidHom
        (FunAlg.unitThree fun _ _ _ => 1) := by
  intro h
  have h' := ((exists_funAlg_iff ⊥ _ _ _).1 h).2.2.1 false
  exact Bool.noConfusion h'

/-- The functions on two points with `(Δ f)(a, b) = f (¬ (a ∧ b))`, a comultiplication that is
not coassociative, do not form a quasi-bialgebra with the associator `1`, whatever the counit:
the law `(id ⊗̂ Δ)(Δ h) Φ = Φ (Δ ⊗̂ id)(Δ h)` fails. -/
theorem not_exists_comul_nand :
    ¬ ∃ Q : AdicQuasiBialgebra (⊥ : Ideal ℚ) (Bool → ℚ),
      Q.comul = (of ⊥ ((Bool → ℚ) ⊗[ℚ] (Bool → ℚ))).comp
        (FunAlg.comul ℚ fun a b => !(a && b)) ∧
      Q.associator = Units.map (of ⊥ (((Bool → ℚ) ⊗[ℚ] (Bool → ℚ)) ⊗[ℚ] (Bool → ℚ))).toMonoidHom
        (FunAlg.unitThree fun _ _ _ => 1) := by
  rintro ⟨⟨Δ, ε, Φ, l₁, l₂, l₃, l₄, l₅⟩, h₁, h₃⟩
  simp only at h₁ h₃
  subst h₁ h₃
  have h' := (funAlg_comul_associator_iff ⊥ _ _).1 l₁ true true false
  exact Bool.noConfusion h'

/-- The group algebra `𝔽₅[S₃]`, twisted by the element `J` of order two, is a quasi-bialgebra for
the algebraic tensor product: an example with `σ τ ≠ τ σ` in `H`, so the side of `Φ` in
quasi-coassociativity and the order of the factors of the pentagon identity matter. -/
theorem exists_involutionTwist :
    ∃ Q : AdicQuasiBialgebra (⊥ : Ideal (ZMod 5)) InvolutionTwist.GroupAlg,
      Q.comul = (of ⊥ _).comp InvolutionTwist.twisted.comul ∧
      Q.counit = InvolutionTwist.twisted.counit ∧
      Q.associator = Units.map (of (⊥ : Ideal (ZMod 5))
        ((InvolutionTwist.GroupAlg ⊗[ZMod 5] InvolutionTwist.GroupAlg) ⊗[ZMod 5]
          InvolutionTwist.GroupAlg)).toMonoidHom InvolutionTwist.twisted.associator :=
  exists_of_quasiBialgebra ⊥ InvolutionTwist.twisted

/-- The algebra of `exists_involutionTwist` is not commutative. -/
theorem involutionTwist_s_mul_t_ne :
    InvolutionTwist.s * InvolutionTwist.t ≠ InvolutionTwist.t * InvolutionTwist.s := by
  rw [InvolutionTwist.s, InvolutionTwist.t, ← map_mul, ← map_mul, MonoidAlgebra.of_apply,
    MonoidAlgebra.of_apply]
  intro h
  exact absurd (MonoidAlgebra.single_left_injective (show (1 : ZMod 5) ≠ 0 by decide) h) (by decide)

/-- The example `exists_involutionTwist` in elements of the group algebra alone: the comultiplication
`x ↦ J⁻¹ Δ(x) J`, the counit and the associator of the twist by `J`. -/
theorem exists_orderTwoTwist :
    ∃ Q : AdicQuasiBialgebra (⊥ : Ideal (ZMod 5)) OrderTwoTwist.GroupAlg,
      Q.comul = (of ⊥ _).comp OrderTwoTwist.comul ∧ Q.counit = OrderTwoTwist.counit ∧
      Q.associator = Units.map (of (⊥ : Ideal (ZMod 5))
        ((OrderTwoTwist.GroupAlg ⊗[ZMod 5] OrderTwoTwist.GroupAlg) ⊗[ZMod 5]
          OrderTwoTwist.GroupAlg)).toMonoidHom OrderTwoTwist.associator :=
  exists_of_quasiBialgebra ⊥
    { comul := OrderTwoTwist.comul
      counit := OrderTwoTwist.counit
      associator := OrderTwoTwist.associator
      comul_associator := OrderTwoTwist.comul_associator
      pentagon := OrderTwoTwist.pentagon
      counit_comul := OrderTwoTwist.counit_comul
      comul_counit := OrderTwoTwist.comul_counit
      counit_associator := OrderTwoTwist.counit_associator }

end Examples

end AdicQuasiBialgebraSanity

end Hopf
