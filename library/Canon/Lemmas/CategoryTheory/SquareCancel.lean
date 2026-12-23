import Mathlib.CategoryTheory.Linear.Basic

/-!
# Cancelling a monomorphism in commuting squares

Two small lemmas used to read off half-braidings from the tensor comparison maps of a braided
functor: if an endomorphism `x` of the source of a monomorphism `a` and an endomorphism `p` of
its target satisfy `a ≫ p = x ≫ a`, then `x` is the scalar that `p` is; and two isomorphisms
`U`, `U'` that intertwine `a` and `b` with a pair of mutually inverse maps compose to the
identity.
-/

universe w v u

namespace CategoryTheory

/-- If `a ≫ p = x ≫ a` for a monomorphism `a` and `p` is the scalar `c`, then `x` is the scalar
`c`. -/
theorem eq_smul_id_of_comp_eq_comp {k : Type w} [Semiring k] {D : Type u} [Category.{v} D]
    [Preadditive D] [Linear k D] {P R : D} (a : P ⟶ R) [Mono a] (p : R ⟶ R) (x : P ⟶ P) (c : k)
    (hp : p = c • 𝟙 R) (h : a ≫ p = x ≫ a) : x = c • 𝟙 P := by
  rw [← cancel_mono a, ← h, hp, Linear.comp_smul, Category.comp_id, Linear.smul_comp,
    Category.id_comp]

/-- If `a ≫ p = U⁻¹ ≫ b`, `b ≫ p' = U'⁻¹ ≫ a` and `p ≫ p' = 𝟙` with `a` a monomorphism, then
`U' ≫ U = 𝟙`. -/
theorem Iso.hom_comp_hom_eq_id_of_squares {D : Type u} [Category.{v} D] {P Q R S : D}
    (a : P ⟶ R) [Mono a] (b : Q ⟶ S) (p : R ⟶ S) (p' : S ⟶ R) (U : Q ≅ P) (U' : P ≅ Q)
    (h1 : a ≫ p = U.inv ≫ b) (h2 : b ≫ p' = U'.inv ≫ a) (h3 : p ≫ p' = 𝟙 R) :
    U'.hom ≫ U.hom = 𝟙 P := by
  have h4 : (U.inv ≫ U'.inv) ≫ a = 𝟙 P ≫ a := by
    rw [Category.assoc, ← h2, ← Category.assoc, ← h1, Category.assoc, h3, Category.comp_id,
      Category.id_comp]
  have h5 := (cancel_mono a).1 h4
  rw [← cancel_mono U.inv, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp,
    ← cancel_mono U'.inv, Iso.hom_inv_id, h5]

end CategoryTheory
