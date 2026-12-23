import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Lemmas.CobordismLow.DimensionOne.ComponentInclusion
import Canon.Lemmas.HigherCat.PiComponents
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InvertibleSimplices

/-!
# Weak equivalences into products, restricted to components

A weak equivalence into a finite product restricts to one from the components whose images lie in
given components of every factor into the product of these components.

## Main results

* `CobordismLow.Powers.isWeakEquivalence_piLift_components`
* `CobordismLow.Powers.exists_mapπ₀_eq_of_forall`
-/

open CategoryTheory Simplicial Opposite Limits

universe u

namespace CobordismLow.Powers

open Canon

variable {ι : Type} {X : SSet.{u}} {Y : ι → SSet.{u}}

/-- A union of chosen components is included by a component inclusion. -/
theorem isComponentInclusion_componentsSubcomplex (S : Set (SSet.π₀ X)) :
    DualLink.IsComponentInclusion (componentsSubcomplex X S).ι where
  injective _ := Subtype.val_injective
  mem_range s v := by
    rintro ⟨x, hx⟩
    refine ⟨⟨s, fun i ↦ ?_⟩, rfl⟩
    rw [π₀_mk_vertex, ← π₀_mk_vertex s v, ← hx]
    exact π₀_mk_mem_of_componentsSubcomplex S x

variable {f : ∀ i, X ⟶ Y i}

/-- A weak equivalence into a product restricts to one into the product of chosen components. -/
theorem isWeakEquivalence_piLift_components [SSet.KanComplex X] [∀ i, SSet.KanComplex (Y i)]
    (hf : Canon.IsWeakEquivalence (Pi.lift f)) {S : Set (SSet.π₀ X)}
    {T : ∀ i, Set (SSet.π₀ (Y i))} (h : ∀ c, c ∈ S ↔ ∀ i, SSet.mapπ₀ (f i) c ∈ T i)
    (g : ∀ i, (componentsSubcomplex X S : SSet) ⟶ (componentsSubcomplex (Y i) (T i) : SSet))
    (hg : ∀ i, g i ≫ (componentsSubcomplex (Y i) (T i)).ι =
      (componentsSubcomplex X S).ι ≫ f i) :
    Canon.IsWeakEquivalence (Pi.lift g) := by
  exact (HigherCat.Bridge.isWeakEquivalence_iff _).2 <|
    (isComponentInclusion_componentsSubcomplex S).isWeakEquivalence_pi_lift
      (fun i ↦ isComponentInclusion_componentsSubcomplex (T i)) hg
      (fun w hw ↦ ⟨⟨w, fun i ↦ by
        rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ _ i) (𝟙 ⦋0⦌), op_id, X.map_id]
        refine (h _).2 fun j ↦ ?_
        obtain ⟨y, hy⟩ := hw j
        exact (congrArg (fun z ↦ SSet.π₀.mk z ∈ T j) hy).mp
          (π₀_mk_mem_of_componentsSubcomplex (T j) y)⟩, rfl⟩)
      ((HigherCat.Bridge.isWeakEquivalence_iff _).1 hf)

/-- Components in a source of a weak equivalence into a product are determined by their images in
the factors. -/
theorem eq_of_forall_mapπ₀_eq [Finite ι] (hf : Canon.IsWeakEquivalence (Pi.lift f))
    {c d : SSet.π₀ X} (h : ∀ i, SSet.mapπ₀ (f i) c = SSet.mapπ₀ (f i) d) : c = d := by
  obtain ⟨x, rfl⟩ := c.mk_surjective
  obtain ⟨y, rfl⟩ := d.mk_surjective
  refine hf.bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine HigherCat.π₀_mk_eq_of_forall_pi_π fun i => ?_
  have := h i
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, Pi.lift_π]
  exact this

/-- Components of the factors are the images of a component of the source of a weak equivalence
into the product. -/
theorem exists_mapπ₀_eq_of_forall (hf : Canon.IsWeakEquivalence (Pi.lift f))
    (d : ∀ i, SSet.π₀ (Y i)) : ∃ c, ∀ i, SSet.mapπ₀ (f i) c = d i := by
  choose y hy using fun i => (d i).mk_surjective
  let z : (Δ[0] : SSet.{u}) ⟶ ∏ᶜ Y := Pi.lift fun i => SSet.const (y i)
  let v : (∏ᶜ Y) _⦋0⦌ := z.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)
  obtain ⟨c, hc⟩ := hf.bijective_mapπ₀.2 (SSet.π₀.mk v)
  refine ⟨c, fun i => ?_⟩
  have e : f i = Pi.lift f ≫ Pi.π Y i := (Pi.lift_π f i).symm
  rw [e, SSet.mapπ₀_comp_apply, hc, SSet.mapπ₀_mk, ← hy i]
  refine congrArg SSet.π₀.mk ((ConcreteCategory.congr_hom (NatTrans.congr_app
    (Pi.lift_π (fun i => SSet.const (y i)) i) (op ⦋0⦌)) _).trans ?_)
  simp

end CobordismLow.Powers
