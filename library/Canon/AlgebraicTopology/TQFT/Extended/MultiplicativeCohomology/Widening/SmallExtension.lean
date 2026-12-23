import Canon.AlgebraicTopology.TQFT.Extended.MultiplicativeCohomology

namespace SmallExtensionWidening

open CategoryTheory Limits CategoryTheory.NFoldSimplicialObject DeltaGenerated

/-- The one-point space.
See more: Lurie, On the classification of topological field theories, Definition 3.5.15.

Catalogue: qt-def-small-extension-of-an-infinity-n-category-determined-by-a-co. -/
abbrev pt : DeltaGenerated.{0} := DeltaGenerated.of PUnit.{1}

/-- The two-point discrete space.
See more: Lurie, On the classification of topological field theories, Definition 3.5.15.

Catalogue: qt-def-small-extension-of-an-infinity-n-category-determined-by-a-co. -/
abbrev two : DeltaGenerated.{0} := DeltaGenerated.of (PUnit.{1} ⊕ PUnit.{1})

/-- The two-point space carries the discrete topology.
See more: Lurie, On the classification of topological field theories, Definition 3.5.15.

Catalogue: qt-def-small-extension-of-an-infinity-n-category-determined-by-a-co. -/
instance : DiscreteTopology two.obj := inferInstanceAs (DiscreteTopology (PUnit.{1} ⊕ PUnit.{1}))

/-- The point as a constant 1-fold simplicial space: the trivial (∞,1)-category `*`.
See more: Lurie, On the classification of topological field theories, Definition 3.5.15.

Catalogue: qt-def-small-extension-of-an-infinity-n-category-determined-by-a-co. -/
abbrev ptC : NFoldSimplicialObject 1 DeltaGenerated.{0} :=
  (Functor.const (Fin 1 → SimplexCategoryᵒᵖ)).obj pt

/-- The two-point discrete space as a constant 1-fold simplicial space.
See more: Lurie, On the classification of topological field theories, Definition 3.5.15.

Catalogue: qt-def-small-extension-of-an-infinity-n-category-determined-by-a-co. -/
abbrev twoC : NFoldSimplicialObject 1 DeltaGenerated.{0} :=
  (Functor.const (Fin 1 → SimplexCategoryᵒᵖ)).obj two

/-- The map `q : two → *`, levelwise constant.
See more: Lurie, On the classification of topological field theories, Definition 3.5.15.

Catalogue: qt-def-small-extension-of-an-infinity-n-category-determined-by-a-co. -/
abbrev q : twoC ⟶ ptC :=
  (Functor.const _).map
    (ObjectProperty.homMk (TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩))

/-- The strict section of `q` with constant value `v`.
See more: Lurie, On the classification of topological field theories, Definition 3.5.15.

Catalogue: qt-def-small-extension-of-an-infinity-n-category-determined-by-a-co. -/
def constSec (v : two) : SectionSpace q :=
  ⟨(Functor.const _).map (ObjectProperty.homMk (TopCat.ofHom ⟨fun _ => v, continuous_const⟩)),
    by
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
      exact congrArg _ (ObjectProperty.hom_ext _ (TopCat.hom_ext (ContinuousMap.ext fun _ => rfl)))⟩

/-- Fact (1), the declaration at the instance: the small extension of the point by the two
sections `inl`, `inr` of `q` is empty at every level (no path in the fibre joins them).
See more: Lurie, On the classification of topological field theories, Definition 3.5.15.
Catalogue: qt-def-small-extension-of-an-infinity-n-category-determined-by-a-co. -/
theorem smallExtension_two_isEmpty (k : Fin 1 → SimplexCategoryᵒᵖ) :
    IsEmpty ((smallExtension (constSec (Sum.inl PUnit.unit))
      (constSec (Sum.inr PUnit.unit))).obj k) :=
  ⟨fun p => by
    have : DiscreteTopology (twoC.obj k).obj := inferInstanceAs (DiscreteTopology two.obj)
    obtain ⟨⟨γ, x, y⟩, h0, h1⟩ := p
    exact Sum.inl_ne_inr
      (h0.symm.trans ((PreconnectedSpace.constant inferInstance γ.continuous).trans h1))⟩

/-- Fact (2), the dropped assumption fails at the instance: the fibre of `q` over the object of
`*` is not path-connected. The source asks for
`q = K(A, m + 1) → C` with `m ≥ n`, whose fibre over an object `x` is `K(A_x, m + 1)`,
path-connected as `m + 1 ≥ 1`; so `q` is excluded by the source.
See more: Lurie, On the classification of topological field theories, Definition 3.5.15.
Catalogue: qt-def-small-extension-of-an-infinity-n-category-determined-by-a-co. -/
theorem fibre_not_pathConnected :
    ¬ PathConnectedSpace {y : (twoC.obj fun _ => Opposite.op (SimplexCategory.mk 0)) //
      ((q.app fun _ => Opposite.op (SimplexCategory.mk 0)).hom.hom y) = PUnit.unit} := fun h => by
  obtain ⟨γ⟩ := h.joined ⟨Sum.inl PUnit.unit, rfl⟩ ⟨Sum.inr PUnit.unit, rfl⟩
  have hc : (γ 0).1 = (γ 1).1 :=
    PreconnectedSpace.constant (Y := two.obj) inferInstance
      (continuous_subtype_val.comp γ.continuous)
  exact Sum.inl_ne_inr ((congrArg Subtype.val γ.source).symm.trans
    (hc.trans (congrArg Subtype.val γ.target)))

end SmallExtensionWidening
