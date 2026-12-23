/-
The extended mapping class group of a marked surface.
-/
import Canon.Bordism.MarkedMorphismComp
import Canon.Lemmas.Bordism.MarkedMorphismLaws

/-!
# The extended mapping class group of a marked surface

The morphisms of marked surfaces, in the sense of Walker and of Andersen and Ueno, carry an
integer next to an isotopy class of diffeomorphisms, and their composition adds the integers up
to Wall's triple index of the Lagrangian subgroups.  So the automorphisms of a marked surface
form a group which is larger than the mapping class group of the surface with its marked points
and directions: the extended mapping class group, a central extension of that mapping class
group by the integers.

## Main definitions

* `BordismB.MarkedSurface.extendedMappingClassGroup S`: the group of the morphisms of marked
  surfaces from `S` to itself.

The group laws are those of the composition of morphisms of marked surfaces, proved in
`Canon.Lemmas.Bordism.MarkedMorphismLaws`, where the identity morphism
`BordismB.MarkedSurface.Morphism.id` and the inverse `BordismB.MarkedSurface.Morphism.inv` of a
morphism are defined; associativity is the cocycle identity of Wall's triple index.
-/

noncomputable section

namespace BordismB

namespace MarkedSurface

/-- The **extended mapping class group** `Γ(𝚺)` of a marked surface `𝚺 = (Σ, P, V, L)`: the
group of the automorphisms of `𝚺`, that is, of the morphisms of marked surfaces from `𝚺` to
itself.  Its elements are the pairs `(f, s)` of an isotopy class `f` of diffeomorphisms of `Σ`
onto itself which preserve the orientation and carry the marking `(P, V)` onto itself, and of
an integer `s`.  The product is the composition of morphisms of marked surfaces,

`(f₂, s₂) * (f₁, s₁) = (f₂ ∘ f₁, s₂ + s₁ - σ((f₂ ∘ f₁)_* L, (f₂)_* L, L))`,

where `σ` is Wall's triple index of the real spans of three subgroups; the unit is `(id, 0)`
and the inverse of `(f, s)` is `(f⁻¹, -s)`.

Forgetting the integer maps `Γ(𝚺)` onto the isotopy classes and carries products to composed
classes; the elements `(id, n)` over the class of the identity are central and multiply by
adding the integers.  So `Γ(𝚺)` is a central extension by the integers of the mapping class
group of `(Σ, P, V)`, with the cocycle `c(f₁, f₂) = σ((f₁ ∘ f₂)_* L, (f₁)_* L, L)`:
`(f₁, 0) * (f₂, 0) = (f₁ ∘ f₂, -c(f₁, f₂))`.

See more: andersen-ueno-rt-from-cft p.5
See more: andersen-ueno-rt-from-cft p.5
Convention: the group is the group structure on the type `Morphism S S` of the morphisms of marked surfaces from `S` to itself; `g * f` is `f` followed by `g`; as in `Morphism.comp`, `c_* L` is taken on the Poincaré dual classes of `H¹(Σ; ℤ)` and `σ` for the real spans. -/
instance extendedMappingClassGroup (S : MarkedSurface) : Group (Morphism S S) where
  mul g f := g.comp f
  mul_assoc h g f := Morphism.comp_assoc h g f
  one := Morphism.id S
  one_mul f := Morphism.id_comp f
  mul_one f := Morphism.comp_id f
  inv f := f.inv
  inv_mul_cancel f := Morphism.inv_comp f

end MarkedSurface

end BordismB
