/-
The operations of planar arc diagrams on dotted cobordisms as multilinear extensions.
-/
import Canon.BarNatan.DotlOperation
import Canon.Lemmas.ComplementaryLemmas.PlanarMorphisms.Laws
import Canon.Lemmas.BarNatan.DottedUngradedLaws

/-!
# Operations on dotted cobordisms as multilinear extensions

A planar arc diagram acts on the categories `Cob³•/l` by the multilinear extension of its operation
on dotted cobordisms, and natural isomorphisms between functors on families indexed by pairs are
natural isomorphisms between functors on families of families.

## Main results

* `FurtherNotions.dotlOp_eq_dotCobLift`: the operation is the multilinear extension.
* `FurtherNotions.nonempty_iso_of_sigmaComp`: natural isomorphisms on families of families.
-/

open CategoryTheory BarNatan ComplementaryLemmas.PlanarMorphisms

universe v u

namespace FurtherNotions

variable {k : ℕ} (R : Type) [CommRing R]

/-- The operation of a planar arc diagram on the categories `Cob³•/l` is the multilinear extension
of its operation on dotted cobordisms. -/
theorem dotlOp_eq_dotCobLift {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
    (D : ArcDiagram ι ks k) (hD : D.IsDrawable) : D.dotlOp hD = D.dotCobLift R hD :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f =>
    heq_of_eq (D.dotlMap_eq_dotCobLift_map R hD f)

/-- A natural isomorphism between functors on a product indexed by pairs, as one between functors on
a product of products. -/
theorem nonempty_iso_of_sigmaComp {ι : Type} {κ : ι → Type} {ι' : Type} (e : (Σ i, κ i) ≃ ι')
    {C : (Σ i, κ i) → Type u} [∀ x, Category.{v} (C x)] {B : ι → Type u} [∀ i, Category.{v} (B i)]
    {A : Type u} [Category.{v} A] (F : ∀ i, (∀ j, C ⟨i, j⟩) ⥤ B i) (G : (∀ i, B i) ⥤ A)
    (H : (∀ c, C (e.symm c)) ⥤ A)
    (α : sigmaComp (C := C) (Equiv.refl _) F G ≅ slotComp (C := C) e.symm H) :
    Nonempty (Functor.pi' (fun c => Pi.eval (fun i => ∀ j, C ⟨i, j⟩) (e.symm c).1 ⋙
        Pi.eval _ (e.symm c).2) ⋙ H ≅ Functor.pi F ⋙ G) :=
  ⟨NatIso.ofComponents (fun X => (α.app fun x => X x.1 x.2).symm) fun f =>
    α.inv.naturality fun x => f x.1 x.2⟩

end FurtherNotions
