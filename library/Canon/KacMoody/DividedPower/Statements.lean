import Canon.KacMoody.DividedPower
import Canon.KacMoody.StandardDatum
import Canon.QuantumGroup.Idempotented

/-!
# The homomorphism from the integral idempotented quantum group to `K₀(U̇)`: statements

Khovanov and Lauda send the product of divided powers `E_w 1_λ` of Lusztig's integral form
`AU̇` of the idempotented quantum group to the class `[E_w 1_λ]` of the divided-power
1-morphism in the split Grothendieck category `K₀(U̇)` of their 2-category. This extends to a
`ℤ[q, q⁻¹]`-linear functor `γ` (Proposition 3.27), which is an isomorphism (their conjecture,
proved by Webster).
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory

namespace KacMoody

/-- Khovanov–Lauda, Proposition 3.27. Let `C` be a Cartan datum on `I`, with weights `X`,
simple roots `α i` and simple coroots `h i` pairing to the Cartan matrix, let `k` be a field,
and let `U` be the 2-category of Khovanov and Lauda over `k`: its matrix `Q` is the one of
Khovanov and Lauda for `C`, and all bubble parameters are `1`. Take `U` with its grading, and
let `K₀(U̇)` be the split Grothendieck category of its shifted 1-morphisms, linear over
`ℤ[q, q⁻¹]` with `q` acting by the grading shift. There are `ℤ[q, q⁻¹]`-linear maps `γ` from
the spaces `1_μ (AU̇) 1_λ` of Lusztig's integral form of the idempotented quantum group to the
morphisms from `λ` to `μ` of `K₀(U̇)` that send `1_λ` to the identity `[1_λ]`, products to
composites, and the product of divided powers `E_w 1_λ` of every signed sequence with divided
powers `w` to the class `[E_w 1_λ]` of the divided-power 1-morphism.

Catalogue: qt-prop-grothendieck-group-homomorphism-khovanov-lauda-categorificat
First proved or stated (we believe): Khovanov–Lauda (2010), A diagrammatic approach to categorification of quantum groups III. -/
theorem exists_linearMap_AUdot_splitGrothendieck {I : Type u} {X : Type v} [AddCommGroup X]
    (C : QuantumGroup.CartanDatum I) (α : I → X) (h : I → X →+ ℤ)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (k : Type w) [Field k] :
    haveI : Fact (IsBubbleCompatible α h (standardDatum k C) fun _ _ => 1) :=
      ⟨isBubbleCompatible_of_scalars (t := 1) hα
        (fun _ _ hij => coeff_single_standardDatum C k hij) (fun _ => rfl)
        fun _ _ _ => (one_mul _).symm⟩
    letI := U.grading k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl)
      Fact.out
    ∃ γ : ∀ lam mu : X, QuantumGroup.AUdot.Hom C α h lam mu →ₗ[LaurentPolynomial ℤ]
        ((SplitGrothendieck.mk (Shifted.mk
            (U.obj k α h (standardDatum k C) (fun _ _ => 1) lam)) :
          SplitGrothendieck (Shifted (U k α h (standardDatum k C) (fun _ _ => 1)))) ⟶
            SplitGrothendieck.mk (Shifted.mk
              (U.obj k α h (standardDatum k C) (fun _ _ => 1) mu))),
      (∀ lam : X, γ lam lam (QuantumGroup.AUdot.one C α h lam) = 𝟙 _) ∧
      (∀ (lam mu nu : X) (x : QuantumGroup.AUdot.Hom C α h mu nu)
          (y : QuantumGroup.AUdot.Hom C α h lam mu),
        γ lam nu (QuantumGroup.AUdot.comp C α h lam mu nu x y) =
          γ lam mu y ≫ γ mu nu x) ∧
      ∀ (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + QuantumGroup.Udot.wtDiv α w = mu),
        γ lam mu (QuantumGroup.AUdot.divWord C α h w lam mu hw) =
          U.divClass k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl)
            Fact.out w lam mu hw := sorry

/-- Categorification of the idempotented quantum group: the homomorphism `γ` of Khovanov and
Lauda is an isomorphism (conjectured by Khovanov and Lauda, proved by Webster). Let `C` be a
Cartan datum on `I`, with weights `X`, simple roots `α i` and simple coroots `h i` pairing to
the Cartan matrix, let `k` be a field, and let `U` be the 2-category of Khovanov and Lauda over
`k`: its matrix `Q` is the one of Khovanov and Lauda for `C`, and all bubble parameters are
`1`. Take `U` with its grading, and let `K₀(U̇)` be the split Grothendieck category of its
shifted 1-morphisms, linear over `ℤ[q, q⁻¹]` with `q` acting by the grading shift. There are
bijective `ℤ[q, q⁻¹]`-linear maps `γ` from the spaces `1_μ (AU̇) 1_λ` of Lusztig's integral
form of the idempotented quantum group to the morphisms from `λ` to `μ` of `K₀(U̇)` that send
`1_λ` to the identity `[1_λ]`, products to composites, and the divided powers `E_i^(a) 1_λ` and
`F_i^(a) 1_λ` to the classes of the divided-power 1-morphisms `E_i^(a) 1_λ` and `F_i^(a) 1_λ`.

Catalogue: qt-thm-newst-081
First proved or stated (we believe): Lauda (2010), A categorification of quantum sl(2) [case sl_2]; Khovanov, Lauda (2010), A diagrammatic approach to categorification of quantum groups III [type A]; Webster (2016), Unfurling Khovanov-Lauda-Rouquier algebras [any Cartan datum, d_i invertible in the field]. -/
theorem exists_bijective_linearMap_AUdot_splitGrothendieck {I : Type u} {X : Type v}
    [AddCommGroup X] (C : QuantumGroup.CartanDatum I) (α : I → X) (h : I → X →+ ℤ)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (k : Type w) [Field k] :
    haveI : Fact (IsBubbleCompatible α h (standardDatum k C) fun _ _ => 1) :=
      ⟨isBubbleCompatible_of_scalars (t := 1) hα
        (fun _ _ hij => coeff_single_standardDatum C k hij) (fun _ => rfl)
        fun _ _ _ => (one_mul _).symm⟩
    letI := U.grading k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl)
      Fact.out
    ∃ γ : ∀ lam mu : X, QuantumGroup.AUdot.Hom C α h lam mu →ₗ[LaurentPolynomial ℤ]
        ((SplitGrothendieck.mk (Shifted.mk
            (U.obj k α h (standardDatum k C) (fun _ _ => 1) lam)) :
          SplitGrothendieck (Shifted (U k α h (standardDatum k C) (fun _ _ => 1)))) ⟶
            SplitGrothendieck.mk (Shifted.mk
              (U.obj k α h (standardDatum k C) (fun _ _ => 1) mu))),
      (∀ lam : X, γ lam lam (QuantumGroup.AUdot.one C α h lam) = 𝟙 _) ∧
      (∀ (lam mu nu : X) (x : QuantumGroup.AUdot.Hom C α h mu nu)
          (y : QuantumGroup.AUdot.Hom C α h lam mu),
        γ lam nu (QuantumGroup.AUdot.comp C α h lam mu nu x y) =
          γ lam mu y ≫ γ mu nu x) ∧
      (∀ (ε : ℤˣ) (i : I) (a : ℕ) (lam mu : X)
          (hw : lam + QuantumGroup.Udot.wtDiv α [(ε, i, a)] = mu),
        γ lam mu (QuantumGroup.AUdot.divWord C α h [(ε, i, a)] lam mu hw) =
          U.divClass k α h (standardDatum k C) (fun _ _ => 1) C hα (fun _ => if_pos rfl)
            Fact.out [(ε, i, a)] lam mu hw) ∧
      ∀ lam mu : X, Function.Bijective (γ lam mu) := sorry

end KacMoody
