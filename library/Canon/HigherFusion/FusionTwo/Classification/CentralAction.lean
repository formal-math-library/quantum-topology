import Canon.HigherFusion.FusionTwo.Classification.Centre
import Canon.Lemmas.HigherFusion.FusionTwo.CentralActionLaws
import Canon.Lemmas.TensorCat.CentreLift

/-!
# The central actions on the endomorphisms of a 1-morphism

Let `x` be a 1-morphism from `i` to `j` in a linear Gray category.  The endomorphisms of the units
of `i` and of `j` act on the monoidal category of endomorphisms of `x` by tensoring with `x`, and
the interchange moves their values past all endomorphisms of `x`.  These are functors to its
Drinfeld centre.  A central functor identifies the two actions of its source.

## Main definitions

* `HigherFusion.LinearGrayCat.centralLeft D x`: the braided functor `z ↦ x ⊗ z` to the centre.
* `HigherFusion.LinearGrayCat.centralRight D x`: the functor `z ↦ z ⊗ x` to the centre, braided for
  the reversed braiding.
* `HigherFusion.LinearGrayCat.CentralFunctor.centreIso J x`: the identification of the two actions
  of the source of a central functor.
-/

universe w u v₁ u₁

open CategoryTheory MonoidalCategory TensorCat Functor.LaxMonoidal
open FurtherProofs.MultifusionClassification ShortProofs.HigherFusion.WittBimodule

namespace HigherFusion.LinearGrayCat

variable {k : Type w} [Field k] {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i j : ι}

/-- The action `z ↦ x ⊗ z` of the endomorphisms of the unit of the target on those of a
1-morphism `x`, as a functor to the Drinfeld centre: the half-braidings are the inverse interchanges
with `z`. -/
def centralLeft (x : D.hom i j) : D.EndUnit j ⥤ DrinfeldCenter (x ⟶ x) where
  obj z := .mk ((D.actLeft x).obj z)
    { β := fun f => D.swapLeft z f
      monoidal := fun f g => eq_of_cell (by simp [crossInv_comp_left])
      naturality := fun η => (swapLeft_laws D z).1 η }
  map θ := DrinfeldCenter.homMk ((D.actLeft x).map θ) fun f => legsComm_swapLeft D θ f
  map_id z := DrinfeldCenter.hom_ext ((D.actLeft x).map_id z)
  map_comp θ η := DrinfeldCenter.hom_ext ((D.actLeft x).map_comp θ η)

/-- The action `z ↦ z ⊗ x` of the endomorphisms of the unit of the source on those of a
1-morphism `x`, as a functor to the Drinfeld centre: the half-braidings are the interchanges with
`z`. -/
def centralRight (x : D.hom i j) : D.EndUnit i ⥤ DrinfeldCenter (x ⟶ x) where
  obj z := .mk ((D.actRight x).obj z)
    { β := fun f => D.swapRight z f
      monoidal := fun f g => eq_of_cell (by simp [cross_comp_right])
      naturality := fun η => D.swapRight_natural z η }
  map θ := DrinfeldCenter.homMk ((D.actRight x).map θ) fun f => D.legsComm_swapRight θ f
  map_id z := DrinfeldCenter.hom_ext ((D.actRight x).map_id z)
  map_comp θ η := DrinfeldCenter.hom_ext ((D.actRight x).map_comp θ η)

noncomputable instance centralLeftMonoidal (x : D.hom i j) : (D.centralLeft x).Monoidal :=
  letI : (D.centralLeft x ⋙ DrinfeldCenter.forget (x ⟶ x)).Monoidal := D.actLeftMonoidal x
  (DrinfeldCenter.coreMonoidalOfForget (D.centralLeft x) (D.ε_actLeft_comm x)
    (D.μ_actLeft_comm x)).toMonoidal

noncomputable instance centralRightMonoidal (x : D.hom i j) : (D.centralRight x).Monoidal :=
  letI : (D.centralRight x ⋙ DrinfeldCenter.forget (x ⟶ x)).Monoidal := D.actRightMonoidal x
  (DrinfeldCenter.coreMonoidalOfForget (D.centralRight x) (D.ε_actRight_comm x)
    (D.μ_actRight_comm x)).toMonoidal

noncomputable instance centralLeftBraided (x : D.hom i j) : (D.centralLeft x).Braided where
  braided z z' := DrinfeldCenter.hom_ext (D.actLeft_braiding x z z')

/-- The right action is braided for the reversed braiding. -/
theorem centralRight_braided (x : D.hom i j) (z z' : D.EndUnit i) :
    μ (D.centralRight x) z z' ≫ (D.centralRight x).map (β_ z' z).inv =
      (β_ ((D.centralRight x).obj z) ((D.centralRight x).obj z')).hom ≫
        μ (D.centralRight x) z' z :=
  DrinfeldCenter.hom_ext (D.actRight_braiding x z z')

/-- The images of the two actions centralise each other. -/
theorem centralize_centralLeft_centralRight (x : D.hom i j) (z : D.EndUnit j) (z' : D.EndUnit i) :
    Centralize ((D.centralLeft x).obj z) ((D.centralRight x).obj z') :=
  DrinfeldCenter.hom_ext ((congrArg ((D.swapLeft z ((D.actRight x).obj z')).hom ≫ ·)
    (D.swapRight_actLeft x z z')).trans (D.swapLeft z ((D.actRight x).obj z')).hom_inv_id)

namespace CentralFunctor

variable {D} {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] (J : D.CentralFunctor E) (x : D.hom i j)

/-- The half-braidings of a central functor past a 1-morphism `x` identify the two functors that
the two actions give from its source to the Drinfeld centre of the endomorphisms of `x`. -/
noncomputable def centreIso : J.fn i ⋙ D.centralRight x ≅ J.fn j ⋙ D.centralLeft x :=
  NatIso.ofComponents (fun e => DrinfeldCenter.isoMk (X := (D.centralRight x).obj ((J.fn i).obj e))
    (Y := (D.centralLeft x).obj ((J.fn j).obj e)) (J.halfBraiding e x) fun f => J.natural e f)
    fun a => DrinfeldCenter.hom_ext (J.natural_hom a x)

/-- The identification of the two functors to the centre is monoidal. -/
theorem isMonoidal_centreIso : NatTrans.IsMonoidal (J.centreIso x).hom :=
  NatTrans.isMonoidal_of_tensor (J.centreIso x) fun e e' => DrinfeldCenter.hom_ext (by
    rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ]
    change (μ (D.actRight x) _ _ ≫ (D.actRight x).map (μ (J.fn i) e e')) ≫
        (J.halfBraiding (e ⊗ e') x).hom =
      (Bicategory.whiskerRight (J.halfBraiding e x).hom _ ≫
        Bicategory.whiskerLeft _ (J.halfBraiding e' x).hom) ≫
          μ (D.actLeft x) _ _ ≫ (D.actLeft x).map (μ (J.fn j) e e')
    rw [Category.assoc, J.monoidal, μ_actRight, μ_actLeft, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, Category.assoc])

end CentralFunctor

end HigherFusion.LinearGrayCat
