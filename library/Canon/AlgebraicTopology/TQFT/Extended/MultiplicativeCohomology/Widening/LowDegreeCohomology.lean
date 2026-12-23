import Canon.AlgebraicTopology.TQFT.Extended.MultiplicativeCohomology

namespace LowDegreeCohomologyWidening

open CategoryTheory Limits CategoryTheory.NFoldSimplicialObject DeltaGenerated unitInterval

/-- The one-point space.
See more: Lurie, On the classification of topological field theories, Remark 3.5.12.

Catalogue: qt-def-cohomology-of-an-n-category-in-degrees-below-n. -/
abbrev pt : DeltaGenerated.{0} := DeltaGenerated.of PUnit.{1}

/-- The two-point discrete space.
See more: Lurie, On the classification of topological field theories, Remark 3.5.12.

Catalogue: qt-def-cohomology-of-an-n-category-in-degrees-below-n. -/
abbrev two : DeltaGenerated.{0} := DeltaGenerated.of (PUnit.{1} ⊕ PUnit.{1})

/-- The two-point space carries the discrete topology.
See more: Lurie, On the classification of topological field theories, Remark 3.5.12.

Catalogue: qt-def-cohomology-of-an-n-category-in-degrees-below-n. -/
instance : DiscreteTopology two.obj := inferInstanceAs (DiscreteTopology (PUnit.{1} ⊕ PUnit.{1}))

/-- The point as a constant 1-fold simplicial space: the trivial (∞,1)-category `*`.
See more: Lurie, On the classification of topological field theories, Remark 3.5.12.

Catalogue: qt-def-cohomology-of-an-n-category-in-degrees-below-n. -/
abbrev ptC : NFoldSimplicialObject 1 DeltaGenerated.{0} :=
  (Functor.const (Fin 1 → SimplexCategoryᵒᵖ)).obj pt

/-- The two-point discrete space as a constant 1-fold simplicial space.
See more: Lurie, On the classification of topological field theories, Remark 3.5.12.

Catalogue: qt-def-cohomology-of-an-n-category-in-degrees-below-n. -/
abbrev twoC : NFoldSimplicialObject 1 DeltaGenerated.{0} :=
  (Functor.const (Fin 1 → SimplexCategoryᵒᵖ)).obj two

/-- The map `q : two → *`, levelwise constant.
See more: Lurie, On the classification of topological field theories, Remark 3.5.12.

Catalogue: qt-def-cohomology-of-an-n-category-in-degrees-below-n. -/
abbrev q : twoC ⟶ ptC :=
  (Functor.const _).map
    (ObjectProperty.homMk (TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩))

/-- The strict section of `q` with constant value `v`.
See more: Lurie, On the classification of topological field theories, Remark 3.5.12.

Catalogue: qt-def-cohomology-of-an-n-category-in-degrees-below-n. -/
def constSec (v : two) : SectionSpace q :=
  ⟨(Functor.const _).map (ObjectProperty.homMk (TopCat.ofHom ⟨fun _ => v, continuous_const⟩)),
    by
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
      exact congrArg _ (ObjectProperty.hom_ext _ (TopCat.hom_ext (ContinuousMap.ext fun _ => rfl)))⟩

/-- Fact (1), the declaration at the instance: `LowDegreeCohomology` of `q`, based at the section
`inl`, in degree `m = 0 < n = 1` (that is `π₁` of the section space), is trivial: every cube of
sections is constant, the fibre being discrete.
See more: Lurie, On the classification of topological field theories, Remark 3.5.12.
Catalogue: qt-def-cohomology-of-an-n-category-in-degrees-below-n. -/
theorem lowDegreeCohomology_two_subsingleton :
    Subsingleton (LowDegreeCohomology q (constSec (Sum.inl PUnit.unit)) 0 Nat.one_pos) := by
  have hconst : ∀ p : C(Fin (1 - 0) → I, SectionSpace q), ∀ a b, p a = p b := fun p a b =>
    Subtype.ext (NatTrans.ext (funext fun j => ObjectProperty.hom_ext _ (TopCat.hom_ext
      (ContinuousMap.ext fun x => by
        have : DiscreteTopology (twoC.obj j).obj := inferInstanceAs (DiscreteTopology two.obj)
        exact PreconnectedSpace.constant inferInstance (f := fun t => ((p t).1.app j).hom.hom x)
          ((continuous_eval_const x).comp
            ((continuous_apply j).comp (continuous_induced_dom.comp p.continuous)))))))
  have hb : (fun _ => 0 : Fin (1 - 0) → I) ∈ Cube.boundary (Fin (1 - 0)) :=
    ⟨⟨0, Nat.one_pos⟩, Or.inl rfl⟩
  unfold LowDegreeCohomology
  exact ⟨fun a b => Quotient.inductionOn₂ a b fun p p' => congrArg _ (Subtype.ext
    (ContinuousMap.ext fun y => by rw [hconst p.1 y _, hconst p'.1 y _, p.2 _ hb, p'.2 _ hb]))⟩

/-- Fact (2), the dropped assumption fails at the instance: the level-0 fibre of `q` over the point
of `*` is not path-connected. The source's case is `q = K(A, n) → C` (the print has ⸤K(A, M )⸥),
whose fibre over an object `x` is
`K(A_x, n)`, path-connected as `n = 1`; so `q` is excluded by the source.
See more: Lurie, On the classification of topological field theories, Remark 3.5.12.
Catalogue: qt-def-cohomology-of-an-n-category-in-degrees-below-n. -/
theorem fibre_not_pathConnected :
    ¬ PathConnectedSpace {y : (twoC.obj fun _ => Opposite.op (SimplexCategory.mk 0)) //
      ((q.app fun _ => Opposite.op (SimplexCategory.mk 0)).hom.hom y) = PUnit.unit} := fun h => by
  obtain ⟨γ⟩ := h.joined ⟨Sum.inl PUnit.unit, rfl⟩ ⟨Sum.inr PUnit.unit, rfl⟩
  have hc : (γ 0).1 = (γ 1).1 :=
    PreconnectedSpace.constant (Y := two.obj) inferInstance
      (continuous_subtype_val.comp γ.continuous)
  exact Sum.inl_ne_inr ((congrArg Subtype.val γ.source).symm.trans
    (hc.trans (congrArg Subtype.val γ.target)))

/-- Fact (2) in the module's own terms: no coefficient data `Coefficients` of degree `1` over
the point has the two-point space as its total space.
See more: Lurie, On the classification of topological field theories, Remark 3.5.12.
Catalogue: qt-def-cohomology-of-an-n-category-in-degrees-below-n. -/
theorem not_exists_coefficients_two : ¬ ∃ E : Coefficients ptC 1, E.total = twoC := by
  rintro ⟨⟨total, proj, zero, -, -, -, hpc⟩, rfl⟩
  have : DiscreteTopology (twoC.obj fun _ => Opposite.op (SimplexCategory.mk 0)).obj :=
    inferInstanceAs (DiscreteTopology two.obj)
  have hs : Subsingleton (ptC.obj fun _ => Opposite.op (SimplexCategory.mk 0)).obj :=
    inferInstanceAs (Subsingleton PUnit.{1})
  obtain ⟨γ⟩ := (hpc le_rfl (fun _ => Opposite.op (SimplexCategory.mk 0)) PUnit.unit).joined
    ⟨Sum.inl PUnit.unit, hs.elim _ _⟩ ⟨Sum.inr PUnit.unit, hs.elim _ _⟩
  have hc : (γ 0).1 = (γ 1).1 :=
    PreconnectedSpace.constant inferInstance (continuous_subtype_val.comp γ.continuous)
  exact Sum.inl_ne_inr ((congrArg Subtype.val γ.source).symm.trans
    (hc.trans (congrArg Subtype.val γ.target)))

end LowDegreeCohomologyWidening
