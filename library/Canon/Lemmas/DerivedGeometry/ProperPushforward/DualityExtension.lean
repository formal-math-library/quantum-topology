import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# A duality pairing after extension of scalars

Let `q`, `r` be extensions of scalars to a ring `R`, commuting with `Γ` and `p`.  A map
`ε : Γ E ⟶ I` gives a pairing of maps `M ⟶ q E` with maps `p M ⟶ r I`, linear over `R` and
natural in `M`.

## Main results

* `ProperPushforward.pairing`: the pairing of `q E` with `p`, linear over `R`.
* `ProperPushforward.pairing_naturality`: it commutes with maps.
-/

namespace ProperPushforward

open CategoryTheory

variable {R : Type*} [CommRing R] {X K P Q : Type*}
  [Category* X] [Category* K] [Category* P] [Category* Q]
  [Preadditive P] [Preadditive Q] [Linear R P] [Linear R Q]
  {q : X ⥤ P} {r : K ⥤ Q} {Γ : X ⥤ K} {p : P ⥤ Q} [p.Additive] [p.Linear R]
  (bc : q ⋙ p ≅ Γ ⋙ r) {E : X} {I : K} (ε : Γ.obj E ⟶ I)

/-- A map into `q E` gives one out of the image under `p`, by base change and the pairing. -/
def pairing (M : P) : (M ⟶ q.obj E) →ₗ[R] (p.obj M ⟶ r.obj I) :=
  Linear.rightComp R (p.obj M) (bc.hom.app E ≫ r.map ε) ∘ₗ p.mapLinearMap R

theorem pairing_apply (M : P) (h : M ⟶ q.obj E) :
    pairing (R := R) bc ε M h = p.map h ≫ bc.hom.app E ≫ r.map ε := rfl

/-- The pairing commutes with precomposition. -/
theorem pairing_naturality {M M' : P} (f : M ⟶ M') (h : M' ⟶ q.obj E) :
    pairing (R := R) bc ε M (f ≫ h) = p.map f ≫ pairing (R := R) bc ε M' h := by
  simp [pairing_apply]

end ProperPushforward
