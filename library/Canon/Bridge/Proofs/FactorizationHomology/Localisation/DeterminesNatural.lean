/-
Natural isomorphisms of families of functors out of the vertex of a cocone.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.Postcompose
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.Determines

/-!
# Families of functors determined on a cocone

* `DiskFunctor.PathCocone.Determines.hom_ext`: transformations of functors
  of the vertex are told apart on the legs.
* `DiskFunctor.PathCocone.existsUnique_natIso`: natural isomorphisms of the composites of a cocone
  with two families of functors come from exactly one isomorphism of the families.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor.PathCocone

universe vE uE vE' uE' v u

variable {C : Type*} [Category C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {hC : ContinuousComp C}
  {P : C → Prop} {F : DiskFunctor.{v, u} hC P} {M : C} {A : Type uE} [Category.{vE} A]
  {B : Type uE'} [Category.{vE'} B] {c : F.PathCocone M A}

/-- Transformations which agree on the legs are equal. -/
theorem Determines.hom_ext {Φ Φ' : A ⥤ B} (h : c.Determines Φ Φ') {θ θ' : Φ ⟶ Φ'}
    (e : ∀ D f x, θ.app ((c.cocone.leg D f).obj x) = θ'.app ((c.cocone.leg D f).obj x)) :
    θ = θ' :=
  (h (c.postcompNat θ').hom).unique e fun _ _ _ => rfl

/-- **Natural isomorphisms of the composites with two families of functors come from exactly one
isomorphism of the families.** -/
theorem existsUnique_natIso {J : Type*} [Category J] {Φ Ψ : J ⥤ A ⥤ B}
    (h : ∀ p q, c.Determines (Φ.obj p) (Ψ.obj q))
    (h' : ∀ p, c.Determines (Ψ.obj p) (Φ.obj p)) (hΦ : ∀ p, c.Determines (Φ.obj p) (Φ.obj p))
    (hΨ : ∀ p, c.Determines (Ψ.obj p) (Ψ.obj p))
    (e : Φ ⋙ c.postcompose ≅ Ψ ⋙ c.postcompose) :
    ∃! θ : Φ ≅ Ψ, ∀ p D f x, (θ.hom.app p).app ((c.cocone.leg D f).obj x) =
      ((e.hom.app p).hom.app D f).app x := by
  choose θ hθ hu using fun p => (h p p).existsUnique_iso (h' p) (hΦ p) (hΨ p) (e.app p)
  refine ⟨NatIso.ofComponents θ fun {p q} g => (h p q).hom_ext fun D f x => ?_,
    fun p D f x => hθ p D f x, fun η hη => Iso.ext (NatTrans.ext (funext fun p =>
      congrArg Iso.hom (hu p (η.app p) fun D f x => hη p D f x)))⟩
  rw [NatTrans.comp_app, NatTrans.comp_app, hθ, hθ]
  exact congrArg (fun m => NatTrans.app (m.hom.app D f) x) (e.hom.naturality g)

end FactorizationHomology.Bridge.DiskFunctor.PathCocone

end
