import Canon.CobordismProgram.HalfDualizable

/-!
# The Serre automorphism of an object of a symmetric monoidal (∞,2)-category

Let `C` be a symmetric monoidal complete 2-fold Segal space and `x` an object with a dual `y`,
evaluation `ev : x ⊗ y ⟶ 1` and coevaluation `coev : 1 ⟶ x ⊗ y`.  Under the duality every
1-morphism `1 ⟶ x ⊗ y` is `(S ⊗ 1) ∘ coev` for exactly one endomorphism `S` of `x`.  When `ev`
has a right adjoint, as it has for a fully dualizable `x`, the endomorphism that belongs to the
right adjoint is the Serre automorphism of `x`.

1-morphisms are taken up to invertible 2-morphisms, as morphisms of the symmetric monoidal
homotopy category of the underlying (∞,1)-category.

## Main definitions

* `CobordismProgram.IsSerreAutomorphism hC x S`: the endomorphism `S` of `x` is the Serre
  automorphism of `x`.
-/

open CategoryTheory Opposite MonoidalCategory HigherCat
open HigherCat.NUpleSimplicialSpace (truncation)

namespace CobordismProgram

noncomputable section

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The endomorphism `S` of the object `x` of a symmetric monoidal (∞,2)-category `C` is the
*Serre automorphism* of `x`: for a dual `y` of `x`, with coevaluation `coev : 1 ⟶ x ⊗ y` and
evaluation `ev : x ⊗ y ⟶ 1`, the 1-morphism `coev` followed by `S ⊗ 1` is right adjoint to `ev`
in the homotopy 2-category of `C`.  The Serre automorphism of a fully dualizable object is
invertible; without that hypothesis the defining condition is kept and `S` need not be
invertible.

See more: lurie-classification-tft-cobordism-hypothesis p.93
See more: schommer-pries-dualizability-low-dimensional p.31
See more: dsps-dualizable-tensor-categories p.28
See more: lurie-classification-tft-cobordism-hypothesis p.93
See more: schommer-pries-dualizability-low-dimensional p.31
Convention: wider than the source: only a dual and a right adjoint of ev are asked, not full dualizability; S is a 1-morphism up to invertible 2-morphism; the monoidal structure of the homotopy category is chosen up to braided monoidal isomorphism; ev is an exact pairing's, turned by the braiding. -/
def IsSerreAutomorphism (hC : IsSymmetricMonoidalComplete C) (x : (C.obj (1 : ℕ)).Obj)
    (S : (hoCat.mk (toTruncObj (C.obj (1 : ℕ)) x) : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) ⟶
      hoCat.mk (toTruncObj (C.obj (1 : ℕ)) x)) : Prop :=
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).1
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).2
  let x' : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)) := hoCat.mk (toTruncObj (C.obj (1 : ℕ)) x)
  ∃ (y : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) (p : ExactPairing x' y),
    IsRightAdjointHom (C.obj (1 : ℕ)) ((β_ x' y).hom ≫ p.evaluation')
      (p.coevaluation' ≫ S ▷ y)

end

end CobordismProgram
