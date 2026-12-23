import Canon.AlgebraicTopology.SimplicialSpace.SegalCategory

universe w

open CategoryTheory Limits Opposite

namespace SegalCategoryEnrichedWidening

/-- The bijections of types whose source is nonempty. It misses the identity of the empty type,
so it is no wide subcategory of `Type`.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Definition 5.8
(continued).
Catalogue: qt-def-m-enriched-segal-category. -/
def isoOfNonempty : MorphismProperty (Type) := fun X _ f => IsIso f ∧ Nonempty X

/-- The source's assumption fails: `(Type, isoOfNonempty)` is not a relative category, since the
identity of the empty type is not a weak equivalence.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Definition 5.7.

Catalogue: qt-def-m-enriched-segal-category. -/
theorem not_isMultiplicative_isoOfNonempty : ¬ isoOfNonempty.IsMultiplicative := fun h =>
  (@MorphismProperty.id_mem _ _ isoOfNonempty h.toContainsIdentities PEmpty).2.elim
    fun x => x.elim

/-- Hence there is no Segalic relative category structure `(Type, isoOfNonempty, π₀)`, for any
universe of `π₀`.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Definition 5.7.

Catalogue: qt-def-m-enriched-segal-category. -/
theorem isEmpty_segalicRelativeCategory_isoOfNonempty :
    IsEmpty (SegalicRelativeCategory.{w} isoOfNonempty) :=
  ⟨fun S => not_isMultiplicative_isoOfNonempty S.isMultiplicative⟩

/-- The chaotic `Type`-enriched precategory on `S`: every `X(s₀, …, sₙ)` is a point.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Definition 5.8
(continued).
Catalogue: qt-def-m-enriched-segal-category. -/
def chaotic (S : Type) : EnrichedPrecategory.{0} (Type) where
  Obj := S
  X := (Functor.const _).obj PUnit
  isTerminal _ := ⟨Types.isTerminalPUnit⟩

/-- Every Segal map of the chaotic precategory is a bijection between points.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Definition 5.8
(continued).
Catalogue: qt-def-m-enriched-segal-category. -/
theorem isIso_segalMap_chaotic (S : Type) (x : SimplexCategory.OverSet S) :
    IsIso ((chaotic S).segalMap x) :=
  isIso_of_isTerminal Types.isTerminalPUnit
    (IsTerminal.ofIso ((Types.isTerminalEquivUnique _).symm
      { default := fun _ => PUnit.unit, uniq := fun _ => funext fun _ => rfl })
      (Types.productIso _).symm) _

/-- The declaration holds of the instance: the chaotic precategory on `{0, 1}` satisfies the
Segal condition for `isoOfNonempty`, a class that the source's standing assumption excludes.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Definition 5.8
(continued).
Catalogue: qt-def-m-enriched-segal-category. -/
theorem isSegal_chaotic_isoOfNonempty :
    (chaotic (Fin 2)).IsSegal isoOfNonempty := fun x _ =>
  ⟨isIso_segalMap_chaotic _ x, ⟨PUnit.unit⟩⟩

/-- The chaotic precategory on `{0, 1}` as an object of `Seg(Type)` for `isoOfNonempty`.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Definition 5.8
(continued).
Catalogue: qt-def-m-enriched-segal-category. -/
def chaoticSeg : EnrichedSegalCategory.{0} isoOfNonempty :=
  ⟨chaotic (Fin 2), isSegal_chaotic_isoOfNonempty⟩

/-- The condition is not vacuous at the instance: the object `(0, 1, 0)` of `Δ_{0, 1}` has
length `2`, so its Segal map is one that the condition constrains.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Definition 5.8
(continued).
Catalogue: qt-def-m-enriched-segal-category. -/
theorem isoOfNonempty_segalMap_chaoticSeg :
    isoOfNonempty (chaoticSeg.obj.segalMap
      (SimplexCategory.OverSet.mk (S := Fin 2) 2 ![0, 1, 0])) :=
  chaoticSeg.property _ le_rfl

/-- The printed case back: `(Set, Isom)` is a Segalic relative category, with `π₀` the identity.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Example 5.9.

Catalogue: qt-def-m-enriched-segal-category. -/
def typesSegalic : SegalicRelativeCategory.{0} (MorphismProperty.isomorphisms (Type)) where
  prod_map_id_mem _ _ f Z hf := by
    have : IsIso f := hf
    exact (inferInstance : IsIso (prod.mapIso (asIso f) (Iso.refl Z)).hom)
  π₀ := 𝟭 _
  isInvertedBy _ _ _ hf := hf
  preservesFiniteProducts := inferInstance

/-- The printed case back: over the Segalic `(Set, Isom)` the same chaotic precategory is a Segal
category.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Example 5.9.
Catalogue: qt-def-m-enriched-segal-category. -/
theorem isSegal_chaotic_isomorphisms :
    (chaotic (Fin 2)).IsSegal (MorphismProperty.isomorphisms (Type)) := fun x _ =>
  isIso_segalMap_chaotic _ x

end SegalCategoryEnrichedWidening
