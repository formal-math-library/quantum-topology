/-
The diagonal of the matrix of Rouquier's category of quiver Hecke algebras.
-/
import Canon.KacMoody.IdempotentCompletion
import Canon.Lemmas.KacMoody.Half

/-!
# The double crossing in Rouquier's category `B`, for all pairs of colours

`KacMoody.B k Q` imposes `τ_st ; τ_ts = Q_st(x₁, x₂)` for different colours only, and
`τ_ss ; τ_ss = 0`.  So it does not depend on the diagonal of `Q`
(`Checks.KacMoodyDiagonal.B_congr`), and if the diagonal is zero, as for the matrices attached to a
Cartan matrix, the relation holds for all pairs of colours
(`Checks.KacMoodyDiagonal.cross_comp_cross`).

Sums and scalar multiples of 2-morphisms of the completed 2-category `U̇`, which are matrices of
2-morphisms, are formed entry by entry (`Checks.KacMoodyDiagonal.add_smul_apply`).
-/

universe u v w

namespace Checks.KacMoodyDiagonal

open CategoryTheory Bicategory KacMoody PresentedBicategory

section Half

variable {I : Type u} (k : Type w) [CommRing k]

/-- The relations of `B` use the entries of the matrix at different colours only. -/
theorem halfRel_subset {Q Q' : I → I → MvPolynomial (Fin 2) k} (h : ∀ s t, s ≠ t → Q s t = Q' s t)
    (x y : List I) : halfRel k Q x y ⊆ halfRel k Q' x y := by
  rintro ρ (⟨s, t, hst, hx, hy, hρ⟩ | h2 | h3 | h4 | h5 | h6 | h7 | ⟨s, t, hst, hx, hy, hρ⟩)
  · exact Or.inl ⟨s, t, hst, hx, hy, by rw [hρ, h s t hst]⟩
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨s, t, hst, hx, hy, by rw [hρ, h s t hst]⟩))))))

/-- The category `B` does not depend on the diagonal of the matrix. -/
theorem B_congr {Q Q' : I → I → MvPolynomial (Fin 2) k} (h : ∀ s t, s ≠ t → Q s t = Q' s t) :
    B k Q = B k Q' :=
  congrArg (fun R : List I → List I → Set (PreCell k I (HalfGen I)) =>
    (⟨PresentedBicategory k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
        HalfGen.cod fun _ x y => R x y, bicategory, strict, homPreadditive, homLinear,
        whiskerLeft_smul_add, smul_add_whiskerRight⟩ :
      Bundled fun C : Type => (_ : Bicategory.{max u w, u} C) ×' (_ : Bicategory.Strict C) ×'
        (_ : ∀ a b : C, Preadditive (a ⟶ b)) ×' (_ : ∀ a b : C, Linear k (a ⟶ b)) ×'
        ((∀ {a b c : C} (f : a ⟶ b) {g g' : b ⟶ c} (r : k) (η θ : g ⟶ g'),
            f ◁ (r • η + θ) = r • f ◁ η + f ◁ θ) ∧
          ∀ {a b c : C} {f f' : a ⟶ b} (r : k) (η θ : f ⟶ f') (g : b ⟶ c),
            (r • η + θ) ▷ g = r • η ▷ g + θ ▷ g)))
    (funext fun x => funext fun y => (halfRel_subset k h x y).antisymm
      (halfRel_subset k (fun s t hst => (h s t hst).symm) x y))

/-- For a matrix with zero diagonal the double crossing of any two strands, of the same colour or
not, is `Q_st(x₁, x₂)`. -/
theorem cross_comp_cross {Q : I → I → MvPolynomial (Fin 2) k} (hQ : ∀ s, Q s s = 0) (s t : I) :
    B.cross k Q s t ≫ B.cross k Q t s =
      ∑ m ∈ (Q s t).support, (Q s t).coeff m •
        ((End.of (B.E k Q t ◁ B.dot k Q s) ^ m 0) ≫ (End.of (B.dot k Q t ▷ B.E k Q s) ^ m 1)) := by
  rcases eq_or_ne s t with rfl | hst
  · rw [hQ, MvPolynomial.support_zero, Finset.sum_empty]
    exact halfCross_comp_self (Q := Q) (fun _ _ => subset_rfl) s
  · exact halfCross_comp_cross (Q := Q) (fun _ _ => subset_rfl) hst

end Half

section Completed

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  [Fact (IsBubbleCompatible α h Q c)] (C : QuantumGroup.CartanDatum I)
  (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j))) (lam mu : X)

/-- Sums and scalar multiples in `U̇(λ, μ)` are formed entry by entry. -/
theorem add_smul_apply {P R : U.completedHom k α h Q c C hα hQ0 hQ lam mu} (f g : P ⟶ R) (r : k)
    (i j) :
    (Idempotents.Karoubi.Hom.f (f + r • g) i j).1 =
      (Idempotents.Karoubi.Hom.f f i j).1 + r • (Idempotents.Karoubi.Hom.f g i j).1 :=
  rfl

end Completed

end Checks.KacMoodyDiagonal
