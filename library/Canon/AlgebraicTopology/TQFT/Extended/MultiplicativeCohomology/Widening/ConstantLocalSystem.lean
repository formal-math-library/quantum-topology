import Canon.AlgebraicTopology.TQFT.Extended.MultiplicativeCohomology

namespace ConstantLocalSystemWidening

open CategoryTheory Limits CategoryTheory.NFoldSimplicialObject DeltaGenerated

/-- The one-point space.
See more: Lurie, On the classification of topological field theories, Example 3.5.14.

Catalogue: qt-def-constant-local-system. -/
abbrev pt : DeltaGenerated.{0} := DeltaGenerated.of PUnit.{1}

/-- The two-point discrete space.
See more: Lurie, On the classification of topological field theories, Example 3.5.14.

Catalogue: qt-def-constant-local-system. -/
abbrev two : DeltaGenerated.{0} := DeltaGenerated.of (PUnit.{1} ⊕ PUnit.{1})

/-- The two-point space carries the discrete topology.
See more: Lurie, On the classification of topological field theories, Example 3.5.14.

Catalogue: qt-def-constant-local-system. -/
instance : DiscreteTopology two.obj := inferInstanceAs (DiscreteTopology (PUnit.{1} ⊕ PUnit.{1}))

/-- The point as a constant 1-fold simplicial space: the trivial (∞,1)-category `*`.
See more: Lurie, On the classification of topological field theories, Example 3.5.14.

Catalogue: qt-def-constant-local-system. -/
abbrev ptC : NFoldSimplicialObject 1 DeltaGenerated.{0} :=
  (Functor.const (Fin 1 → SimplexCategoryᵒᵖ)).obj pt

/-- The section of `C × E → C` over the point with constant value `v : E`.
See more: Lurie, On the classification of topological field theories, Example 3.5.14.

Catalogue: qt-def-constant-local-system. -/
noncomputable def sec (v : two) : SectionSpace (constantCoefficients ptC two).hom :=
  ⟨prod.lift (𝟙 ptC) ((Functor.const _).map
    (ObjectProperty.homMk (TopCat.ofHom ⟨fun _ => v, continuous_const⟩))), prod.lift_fst _ _⟩

/-- Fact (1), the declaration at the instance: the constant system over the point with the
two-point coefficient space has two distinct strict sections (the two points of `E`).
See more: Lurie, On the classification of topological field theories, Example 3.5.14.
Catalogue: qt-def-constant-local-system. -/
theorem constantCoefficients_two_sections_ne :
    sec (Sum.inl PUnit.unit) ≠ sec (Sum.inr PUnit.unit) := fun h => by
  have e : ∀ v : two, (sec v).1 ≫ prod.snd = (Functor.const _).map
      (ObjectProperty.homMk (TopCat.ofHom ⟨fun _ => v, continuous_const⟩)) :=
    fun _ => prod.lift_snd _ _
  have h' := (e _).symm.trans ((congrArg (fun s : SectionSpace
    (constantCoefficients ptC two).hom => s.1 ≫ prod.snd) h).trans (e _))
  exact Sum.inl_ne_inr (congrArg (fun φ : ptC ⟶ (Functor.const _).obj two =>
    (φ.app (fun _ => Opposite.op (SimplexCategory.mk 0))).hom.hom PUnit.unit) h')

/-- Fact (2), a consequence of the print's assumption fails here: the coefficient space `E` is not
path-connected. The print takes `E = K(A, m)` with `m ≥ n`, here `n = 1`, and every
Eilenberg–MacLane space
of degree `m ≥ 1` is path-connected; so `E` is excluded by the source.
See more: Lurie, On the classification of topological field theories, Example 3.5.14.
Catalogue: qt-def-constant-local-system. -/
theorem two_not_pathConnected : ¬ PathConnectedSpace two := fun h => by
  obtain ⟨γ⟩ := h.joined (Sum.inl PUnit.unit) (Sum.inr PUnit.unit)
  have hc : γ 0 = γ 1 := PreconnectedSpace.constant inferInstance γ.continuous
  exact Sum.inl_ne_inr (γ.source.symm.trans (hc.trans γ.target))

/-- For Fact (2), making no statement on `constantCoefficients`: the one-point space, `K(0, m)`, is
path-connected (the source admits
it as coefficient space).
See more: Lurie, On the classification of topological field theories, Example 3.5.14.
Catalogue: qt-def-constant-local-system. -/
theorem pt_pathConnected : PathConnectedSpace pt :=
  inferInstanceAs (PathConnectedSpace PUnit.{1})

end ConstantLocalSystemWidening
