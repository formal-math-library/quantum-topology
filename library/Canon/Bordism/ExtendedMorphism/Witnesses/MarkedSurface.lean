/-
The morphisms of marked surfaces as extended morphisms.
-/
import Canon.Bordism.ExtendedMorphism
import Canon.FurtherNotions.MarkedExtendedSurface.Sanity

/-!
# The morphisms of marked surfaces are extended morphisms

Andersen and Ueno define the morphisms of marked surfaces as pairs of an isotopy class of
diffeomorphisms that respect the marking and an integer.  These are the extended morphisms between
surfaces whose marked points all have the same colour, after a change of the sign of the integers.

## Main definitions and results

* `FurtherNotions.MarkedExtendedSurface.ofMorphism f`: the extended morphism of a morphism `f` of marked
  surfaces.
* `FurtherNotions.MarkedExtendedSurface.fst_ofMorphism_comp`: the classes compose.
* `FurtherNotions.MarkedExtendedSurface.bijective_ofMorphism`: the morphisms agree.
-/

open BordismB Function

noncomputable section

namespace FurtherNotions.MarkedExtendedSurface

variable {S₁ S₂ S₃ : MarkedSurface}

/-- A diffeomorphism of marked surfaces, as a marked diffeomorphism of the extended surfaces. -/
def ofMarkedDiffeo (f : MarkedSurface.Morphism.MarkedDiffeo S₁ S₂) :
    (ofMarkedSurface S₁).MarkedDiffeo (ofMarkedSurface S₂) :=
  ⟨f.1, isMarkedDiffeo_iff.2 ⟨f.2.1, fun q => (f.2.symm.apply_mem_points_iff q).2, fun p =>
    (f.2.ray_eq p).imp fun _ h => ⟨rfl, h⟩⟩⟩

/-- A marked diffeomorphism of the extended surfaces, as a diffeomorphism of marked surfaces. -/
def toMarkedDiffeo (f : (ofMarkedSurface S₁).MarkedDiffeo (ofMarkedSurface S₂)) :
    MarkedSurface.Morphism.MarkedDiffeo S₁ S₂ :=
  have h := isMarkedDiffeo_iff.1 f.2
  ⟨f.1, h.1, Set.Subset.antisymm (Set.image_subset_iff.2 fun p hp => (h.2.2 ⟨p, hp⟩).1)
    fun q hq => ⟨f.1.symm q, h.2.1 q hq, f.1.apply_symm_apply q⟩, fun p _ => (h.2.2 p).2.2⟩

/-- The isotopy class of extended surfaces of a class of diffeomorphisms of marked surfaces. -/
def ofMarkedClass : Quot (MarkedSurface.Morphism.Isotopic (S₁ := S₁) (S₂ := S₂)) →
    (ofMarkedSurface S₁).MarkedClass (ofMarkedSurface S₂) :=
  Quot.map ofMarkedDiffeo fun _ _ ⟨F, hF, h0, h1⟩ =>
    ⟨fun t => ofMarkedDiffeo (F t), hF, h0 ▸ rfl, h1 ▸ rfl⟩

/-- The extended morphism `(f, -s)` of a morphism `(f, s)` of marked surfaces. -/
def ofMorphism (f : S₁.Morphism S₂) : ExtendedMorphism (ofMarkedSurface S₁) (ofMarkedSurface S₂) :=
  (ofMarkedClass f.isotopyClass, -f.weight)

/-- The class of a composite is the composite of the classes. -/
theorem fst_ofMorphism_comp (g : S₂.Morphism S₃) (f : S₁.Morphism S₂) :
    (ofMorphism (g.comp f)).1 = (ofMorphism g).1.comp (ofMorphism f).1 := by
  obtain ⟨⟨g⟩, t⟩ := g
  obtain ⟨⟨f⟩, s⟩ := f
  rfl

/-- **The morphisms agree.** -/
theorem bijective_ofMorphism : Bijective (ofMorphism (S₁ := S₁) (S₂ := S₂)) := by
  refine bijective_iff_has_inverse.2 ⟨fun f => ⟨Quot.map toMarkedDiffeo (fun _ _ ⟨F, hF, h0, h1⟩ =>
    ⟨fun t => toMarkedDiffeo (F t), hF, h0 ▸ rfl, h1 ▸ rfl⟩) f.1, -f.2⟩, ?_, ?_⟩
  · rintro ⟨⟨f⟩, s⟩
    exact congrArg (MarkedSurface.Morphism.mk (Quot.mk _ f)) (neg_neg s)
  · rintro ⟨⟨f⟩, s⟩
    exact Prod.ext rfl (neg_neg s)

end FurtherNotions.MarkedExtendedSurface
