/-
A presentation of a composite of central algebras moved along an automorphism of the central
functor of the composite.
-/
import Canon.Lemmas.PrTensor.RegularCentral
import Canon.PrTensor.Central
import Canon.PrTensor.RegularAlgebra

/-!
# Twists of presentations of composites

* `BraidedDualizability.twistComposite c θ`: the presentation `c` of `E` as a composite, with
  its identification of central functors followed by a monoidal automorphism `θ` of the
  central functor of `E`.
* `BraidedDualizability.isMonoidal_regular_centralAut`: an element of a commutative group
  gives a monoidal automorphism of the central functor of the regular central algebra of its
  representations.
-/

namespace BraidedDualizability

open CategoryTheory MonoidalCategory PrTensor PrTensorLemmas

universe u

variable {k : Type u} [Field k]

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction
  CentralAlg.Composite.monoidal

variable {A₁ A₂ A₃ : BrTensCat k} {C : CentralAlg A₁ A₂} {D : CentralAlg A₂ A₃}
  {E : CentralAlg A₁ A₃}

/-- A morphism compatible with half-braidings followed by one that commutes with them is
compatible with half-braidings. -/
theorem comp_whiskerRight_halfBraiding {V : Type*} [Category V] [MonoidalCategory V]
    {Z W W' X P P' Q : V} (e : Z ⟶ W) (t : W ⟶ W') {bW : W ⊗ X ⟶ X ⊗ W}
    {bW' : W' ⊗ X ⟶ X ⊗ W'} {u : Z ⊗ X ⟶ P} {v : P ⟶ P'} {w : P' ⟶ X ⊗ Q} {e' : Q ⟶ W}
    (he : e ▷ X ≫ bW = u ≫ v ≫ w ≫ X ◁ e') (ht : t ▷ X ≫ bW' = bW ≫ X ◁ t) :
    (e ≫ t) ▷ X ≫ bW' = u ≫ v ≫ w ≫ X ◁ (e' ≫ t) := by
  rw [comp_whiskerRight, Category.assoc, ht, reassoc_of% he, MonoidalCategory.whiskerLeft_comp]

/-- The presentation `c` of `E` as the composite of `C` and `D` with its identification of
central functors followed by a monoidal automorphism `θ` of the central functor of `E`: again
a presentation, with the same balanced monoidal functor. -/
noncomputable def twistComposite (c : CentralAlg.Composite C D E) (θ : E.functor ≅ E.functor)
    [NatTrans.IsMonoidal θ.hom] : CentralAlg.Composite C D E :=
  { c with
    centralIso := c.centralIso ≪≫ Functor.isoWhiskerRight θ (Center.forget E.carrier)
    centralIso_isMonoidal := by
      have := c.centralIso_isMonoidal
      rw [Iso.trans_hom, Functor.isoWhiskerRight_hom]
      infer_instance
    centralIso_halfBraiding := fun p x y =>
      comp_whiskerRight_halfBraiding (c.centralIso.hom.app p) (θ.hom.app p).f
        (c.centralIso_halfBraiding p x y)
        ((θ.hom.app p).comm ((Functor.uncurry.obj c.balanced.functor).obj (x, y))) }

/-- The identification of central functors of a twisted presentation. -/
theorem twistComposite_centralIso_hom_app (c : CentralAlg.Composite C D E)
    (θ : E.functor ≅ E.functor) [NatTrans.IsMonoidal θ.hom]
    (p : A₁.carrier × A₃.bop.carrier) :
    (twistComposite c θ).centralIso.hom.app p = c.centralIso.hom.app p ≫ (θ.hom.app p).f :=
  rfl

/-- The automorphism of the regular central functor of representations of a commutative group
given by an element is monoidal. -/
theorem isMonoidal_regular_centralAut (k : Type u) [Field k] {G : Type} [CommGroup G] (g : G) :
    NatTrans.IsMonoidal ((CentralAlg.regular (repBrTensCat k G)).functorAutOfLeft
      (actionCentralAut (ModuleCat.{u} k) g)).hom :=
  @CentralAlg.isMonoidal_functorAutOfLeft k _ (repBrTensCat k G) (repBrTensCat k G)
    (CentralAlg.regular _) (actionCentralAut (ModuleCat.{u} k) g)
    (isMonoidal_actionCentralAut g)

end BraidedDualizability
