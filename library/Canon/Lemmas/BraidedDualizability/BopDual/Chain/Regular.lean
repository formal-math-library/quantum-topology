/-
The canonical central functor of a braided tensor category, read in the braiding reverse.
-/
import Canon.Lemmas.BraidedDualizability.BopDual.Chain.Crossing
import Canon.Lemmas.BraidedDualizability.BopDual.Frame

/-!
# The canonical central functor against the reversed braiding

Under the forgetful functor the canonical functor `(a, b) ↦ (a, β_{a,-}) ⊗ (b, β_{-,b}⁻¹)` is
the tensor product of the braiding reverse, as a monoidal functor; at `(a, 𝟙)` and at `(𝟙, b)`
its half-braiding is one braiding of the reverse.
-/

namespace BraidedDualizability.Chain

open CategoryTheory MonoidalCategory PrTensor BrDual

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u v₁ u₁

/-- A crossing followed by the unit isomorphism is the crossing. -/
theorem tensorCross_unit_right {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {z p : C}
    (f : z ⊗ p ⟶ p ⊗ z) :
    CrossesSquare (ρ_ z).hom (𝟙 p) (tensorCross f ((λ_ p).hom ≫ (ρ_ p).inv)) f := by
  unfold CrossesSquare
  simp only [tensorCross]
  monoidal

/-- The unit isomorphism followed by a crossing is the crossing. -/
theorem tensorCross_unit_left {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {z p : C}
    (f : z ⊗ p ⟶ p ⊗ z) :
    CrossesSquare (λ_ z).hom (𝟙 p) (tensorCross ((λ_ p).hom ≫ (ρ_ p).inv) f) f := by
  unfold CrossesSquare
  simp only [tensorCross]
  monoidal

attribute [local instance] regularPairMonoidal

variable {k : Type u} [Field k] (A : BrTensCat k)

/-- The canonical central functor, without its half-braidings, on the braiding reverse. -/
noncomputable abbrev regularUnderlying : A.bop.carrier × A.bop.carrier ⥤ A.bop.carrier :=
  regularPair A ⋙ Center.forget A.carrier

/-- The canonical central functor, without its half-braidings, is the tensor product. -/
noncomputable def regularForgetIso : regularUnderlying A ≅ tensor A.bop.carrier :=
  Iso.refl _

/-- The identification of the canonical central functor with the tensor product is monoidal for
the braiding reverse. -/
instance regularForgetIso_isMonoidal : NatTrans.IsMonoidal (regularForgetIso A).hom where
  unit := by
    refine (Category.comp_id _).trans ?_
    simp only [Functor.LaxMonoidal.comp_ε]
    erw [Category.id_comp]
    change ((λ_ (𝟙_ (Center A.carrier))).inv ≫
      (ε (Center.ofBraided A.carrier) ⊗ₘ ε (Center.ofBraided A.bop.carrier))).f = _
    simp
    erw [id_tensorHom_id, Category.comp_id]
    rfl
  tensor p q := by
    refine (Category.comp_id _).trans ?_
    refine Eq.trans ?_ ((Category.id_comp _).symm.trans
      (congrArg (· ≫ μ (tensor A.bop.carrier) p q) (id_tensorHom_id _ _).symm))
    change 𝟙 ((p.1 ⊗ p.2) ⊗ (q.1 ⊗ q.2)) ≫
      ((tensorμ ((Center.ofBraided A.carrier).obj p.1)
        ((Center.ofBraided A.bop.carrier).obj p.2) ((Center.ofBraided A.carrier).obj q.1)
        ((Center.ofBraided A.bop.carrier).obj q.2)).f ≫
          (𝟙 (p.1 ⊗ q.1) ⊗ₘ 𝟙 (p.2 ⊗ q.2))) =
      tensorμ p.1 p.2 q.1 q.2
    simp [tensorμ]
    erw [id_tensorHom_id, Category.comp_id]
    rfl

/-- The half-braiding of the canonical functor at `(a, 𝟙)` is the inverse of the reversed
braiding. -/
theorem crossesSquare_regular_left (a p : A.bop.carrier) :
    CrossesSquare (X := A.bop.carrier) (ρ_ a).hom (𝟙 p)
      (((regularPair A).obj (a, 𝟙_ A.carrier)).2.β p).hom (β_ p a).inv := by
  have h := tensorCross_unit_right (C := A.bop.carrier) (β_ p a).inv
  rw [← braiding_tensorUnit_left] at h
  refine Eq.trans (congrArg (· ≫ _) ?_) h
  exact (tensorCross_halfBraiding ((Center.ofBraided A.carrier).obj a)
    ((Center.ofBraided A.bop.carrier).obj (𝟙_ A.carrier)) p).symm

/-- The half-braiding of the canonical functor at `(𝟙, b)` is the reversed braiding. -/
theorem crossesSquare_regular_right (b p : A.bop.carrier) :
    CrossesSquare (X := A.bop.carrier) (λ_ b).hom (𝟙 p)
      (((regularPair A).obj (𝟙_ A.carrier, b)).2.β p).hom (β_ b p).hom := by
  have h := tensorCross_unit_left (C := A.bop.carrier) (β_ b p).hom
  rw [← braiding_inv_tensorUnit_right] at h
  refine Eq.trans (congrArg (· ≫ _) ?_) h
  exact (tensorCross_halfBraiding ((Center.ofBraided A.carrier).obj (𝟙_ A.carrier))
    ((Center.ofBraided A.bop.carrier).obj b) p).symm

end BraidedDualizability.Chain
