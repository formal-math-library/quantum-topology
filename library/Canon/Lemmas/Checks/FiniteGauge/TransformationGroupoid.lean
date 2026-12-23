/-
The action groupoid of the homomorphisms into a group has the arrows and the structure maps of a
transformation groupoid.
-/
import Canon.FiniteGauge.HomGroupoid
import Mathlib.CategoryTheory.Comma.Arrow

/-!
# The structure maps of the action groupoid of homomorphisms

Etingof, Gelaki, Nikshych and Ostrik describe the transformation groupoid of a group `G` that acts
on a set `X` by its structure maps: the set of all arrows is `G × X`, the arrow `(g, x)` goes from
`x` to `g x`, the identity of `x` is `(1, x)`, the inverse of `(g, x)` is `(g⁻¹, g x)` and the
composite of `(g, x)` and `(h, g x)` is `(h g, x)`.  For the action by conjugation on the
homomorphisms from `H` to `G` these are the structure maps of `FiniteGauge.HomGroupoid H G`.

## Main definitions

* `Checks.GaugeTheory.arrowEquiv H G`: the arrows of the groupoid are the pairs of an element of `G`
  and a homomorphism.

## Main results

* `Checks.GaugeTheory.arrow_left`, `Checks.GaugeTheory.arrow_right`: source and target.
* `Checks.GaugeTheory.arrowEquiv_id`, `Checks.GaugeTheory.arrowEquiv_comp`,
  `Checks.GaugeTheory.arrowEquiv_inv`: identities, composites and inverses.
-/

open CategoryTheory FiniteGauge

namespace Checks.GaugeTheory

variable {H G : Type*} [Monoid H] [Group G]

/-- The arrow with the label `g` from a homomorphism `r` to its conjugate `r'`. -/
def arrowOf (g : G) (r r' : H →* G) (h : (MulAut.conj g).toMonoidHom.comp r = r') :
    Arrow (HomGroupoid H G) :=
  Arrow.mk (X := HomGroupoid.of r) (Y := HomGroupoid.of r') ⟨g, h⟩

variable (H G) in
/-- The arrows of the action groupoid of the homomorphisms from `H` to `G` are the pairs of an
element of `G` and a homomorphism, the label and the source of the arrow. -/
def arrowEquiv : Arrow (HomGroupoid H G) ≃ G × (H →* G) where
  toFun a := (HomGroupoid.label a.hom, HomGroupoid.toMonoidHom a.left)
  invFun p := arrowOf p.1 p.2 _ rfl
  left_inv a := by
    have key : ∀ (g : G) (r r' : H →* G) (h : (MulAut.conj g).toMonoidHom.comp r = r'),
        arrowOf g r _ rfl = arrowOf g r r' h := by
      rintro g r _ rfl
      rfl
    exact key (HomGroupoid.label a.hom) _ _ a.hom.property
  right_inv _ := rfl

/-- The arrow `(g, r)` has the source `r`. -/
theorem arrow_left (g : G) (r : H →* G) :
    ((arrowEquiv H G).symm (g, r)).left = HomGroupoid.of r :=
  rfl

/-- The arrow `(g, r)` has the target `g r g⁻¹`. -/
theorem arrow_right (g : G) (r : H →* G) :
    ((arrowEquiv H G).symm (g, r)).right = HomGroupoid.of ((MulAut.conj g).toMonoidHom.comp r) :=
  rfl

/-- The identity of `r` is the arrow `(1, r)`. -/
theorem arrowEquiv_id (r : H →* G) :
    arrowEquiv H G (Arrow.mk (𝟙 (HomGroupoid.of r : HomGroupoid H G))) = (1, r) :=
  rfl

/-- **The composition law**: if `φ` is the arrow `(g, r)` and `ψ` starts at the target of `φ`, it is
an arrow `(h, g r g⁻¹)`, and the composite is the arrow `(h g, r)`. -/
theorem arrowEquiv_comp {ρ ρ' ρ'' : HomGroupoid H G} (φ : ρ ⟶ ρ') (ψ : ρ' ⟶ ρ'') :
    arrowEquiv H G (Arrow.mk ψ) =
        ((arrowEquiv H G (Arrow.mk ψ)).1,
          (MulAut.conj (arrowEquiv H G (Arrow.mk φ)).1).toMonoidHom.comp
            (arrowEquiv H G (Arrow.mk φ)).2) ∧
      arrowEquiv H G (Arrow.mk (φ ≫ ψ)) =
        ((arrowEquiv H G (Arrow.mk ψ)).1 * (arrowEquiv H G (Arrow.mk φ)).1,
          (arrowEquiv H G (Arrow.mk φ)).2) :=
  ⟨Prod.ext rfl φ.property.symm, rfl⟩

/-- The inverse of the arrow `(g, r)` is the arrow `(g⁻¹, g r g⁻¹)`. -/
theorem arrowEquiv_inv {ρ ρ' : HomGroupoid H G} (φ : ρ ⟶ ρ') :
    arrowEquiv H G (Arrow.mk (Groupoid.inv φ)) =
      ((arrowEquiv H G (Arrow.mk φ)).1⁻¹,
        (MulAut.conj (arrowEquiv H G (Arrow.mk φ)).1).toMonoidHom.comp
          (arrowEquiv H G (Arrow.mk φ)).2) := by
  refine Prod.ext ?_ φ.property.symm
  refine eq_inv_of_mul_eq_one_left ?_
  exact congrArg Subtype.val (Groupoid.comp_inv φ)

end Checks.GaugeTheory
