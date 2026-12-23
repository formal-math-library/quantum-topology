/-
The bent cylinder with the opposite orientation.
-/
import Canon.Lemmas.Bordism.BentCylinderSwap
import Canon.Lemmas.Bordism.Dagger
import Canon.Lemmas.Bordism.Dual

/-!
# The bent cylinder with the opposite orientation

The cylinder over `M` with both ends outgoing, a bordism from the empty manifold to
`M ⊔ M.reverse`, becomes with the opposite orientation a bordism from `M ⊔ M.reverse` to the
empty manifold.  The reflection of the cylinder identifies it with the cylinder of the original
orientation whose two ends are both incoming.

## Main results

* `BordismB.bendIn_cylinder_reverse_equiv`: the equivalence of the two bordisms.
* `BordismB.Hom.reverse_mk_bendIn_cylinder`: the equality of their classes.
* `BordismB.Hom.mk_bendIn_cylinder_comp`: the cylinder with both ends outgoing followed by the
  cylinder with both ends incoming is the closed loop of the lemma file on exchanged ends.
* `BordismB.colouringTQFT_mk_bendIn_cylinder_comp`: the colouring theory sends this closed class
  to the number of colours.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace BordismB

open ClosedOrientedManifold

variable {m : ℕ} (M : ClosedOrientedManifold m)

/-- The cylinder over `M` with both ends outgoing and the opposite orientation is equivalent to
the cylinder with both ends incoming, read from `M ⊔ M.reverse`: the reflection of the cylinder
exchanges the two ends. -/
theorem bendIn_cylinder_reverse_equiv :
    (cylinder M).bendIn.reverse.Equiv
      ((cylinder M).bendOut.relabelIn (sumComm M M.reverse) (preserves_sumComm M M.reverse)) := by
  obtain ⟨ψ, hψ, ⟨ε₁, hε₁, h₁⟩, ⟨ε₂, hε₂, h₂⟩⟩ := cylinder_reverse_equiv M
  refine ⟨ψ, hψ, ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun p hp => ?_⟩,
    ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩⟩
  rcases p with ⟨t, x | x⟩
  · exact h₁ (t, x) (hp.trans_le (min_le_left _ _))
  · exact h₂ (t, x) (hp.trans_le (min_le_right _ _))

/-- The reverse of the class of the cylinder over `M` with both ends outgoing is the class of
the cylinder with both ends incoming, read from `M ⊔ M.reverse`. -/
theorem Hom.reverse_mk_bendIn_cylinder :
    (Hom.mk (cylinder M).bendIn).reverse =
      Hom.mk ((cylinder M).bendOut.relabelIn (sumComm M M.reverse)
        (preserves_sumComm M M.reverse)) :=
  (Hom.reverse_mk _).trans (Quotient.sound (bendIn_cylinder_reverse_equiv M))

/-- The class of the cylinder over `M` with both ends outgoing, followed by the class of the
cylinder with both ends incoming read from `M ⊔ M.reverse`, is the closed class made of the two
bent cylinders with exchanged ends joined through the symmetry. -/
theorem Hom.mk_bendIn_cylinder_comp :
    (Hom.mk (cylinder M).bendIn : 𝟙_ (ClosedOrientedManifold m) ⟶ M ⊗ M.reverse) ≫
        (Hom.mk ((cylinder M).bendOut.relabelIn (sumComm M M.reverse)
          (preserves_sumComm M M.reverse)) : M ⊗ M.reverse ⟶ 𝟙_ (ClosedOrientedManifold m)) =
      (Hom.mk ((cylinder M).bendIn.relabelOut (sumComm M M.reverse)
          (preserves_sumComm M M.reverse)) : 𝟙_ (ClosedOrientedManifold m) ⟶ M.reverse ⊗ M) ≫
        (β_ M.reverse M).hom ≫
        (Hom.mk ((cylinder M).bendOut.relabelIn (sumComm M M.reverse)
          (preserves_sumComm M M.reverse)) : M ⊗ M.reverse ⟶ 𝟙_ (ClosedOrientedManifold m)) := by
  rw [Hom.mk_bendIn_relabelOut_sumComm, Category.assoc,
    SymmetricCategory.symmetry_assoc]
  rfl

/-- The colouring theory on the closed class made of the cylinder over a connected manifold
`M` with both ends outgoing followed by the cylinder with both ends incoming: the scalar is the
number of colours. -/
theorem colouringTQFT_mk_bendIn_cylinder_comp (k : Type) [CommRing k] (κ : Type) [Fintype κ]
    [ConnectedSpace M.carrier] :
    (η (colouringTQFT k κ m).toFunctor).hom
        (((colouringTQFT k κ m).map
          ((Hom.mk (cylinder M).bendIn : 𝟙_ (ClosedOrientedManifold m) ⟶ M ⊗ M.reverse) ≫
            (Hom.mk ((cylinder M).bendOut.relabelIn (sumComm M M.reverse)
              (preserves_sumComm M M.reverse)) :
              M ⊗ M.reverse ⟶ 𝟙_ (ClosedOrientedManifold m)))).hom
          ((ε (colouringTQFT k κ m).toFunctor).hom (1 : k))) = (Fintype.card κ : k) := by
  rw [Hom.mk_bendIn_cylinder_comp]
  exact colouringTQFT_loop M k κ

end BordismB
