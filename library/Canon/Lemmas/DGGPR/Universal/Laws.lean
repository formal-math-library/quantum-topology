/-
The laws of gluing, disjoint union and mapping cylinders of decorated cobordisms.
-/
import Canon.Lemmas.DGGPR.Universal.SurfaceIso
import Canon.Lemmas.DGGPR.EmptyUnion

/-!
# Laws of decorated cobordisms up to diffeomorphism

Diffeomorphism of decorated cobordisms is an equivalence relation.  The laws that make the
classes of admissible decorated cobordisms a symmetric monoidal category are collected in one
proposition, stated on representatives.

## Main definitions

* `DGGPR.CobordismLaws C`: the laws.

## Main results

* `DGGPR.DecoratedCobordism.IsDiffeomorphic.symm`, `IsDiffeomorphic.trans`.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory Set

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace DecoratedCobordism

variable {S S' : DecoratedSurface C} {M M' M'' : DecoratedCobordism S S'}

/-- A diffeomorphism of decorated cobordisms has an inverse. -/
theorem IsDiffeomorphic.symm (h : M.IsDiffeomorphic M') : M'.IsDiffeomorphic M := by
  obtain ⟨ψ, hψ, hfig, hw⟩ := h
  refine ⟨ψ.symm, hψ.symm, ?_, hw.symm⟩
  have hid : (ψ.symm ∘ ψ : M.toBordismB.carrier → _) = id := funext ψ.symm_apply_apply
  rw [← hfig, BordismFigure.map_map_eq ψ ψ.symm _ (ψ.mdifferentiable (by simp))
    (ψ.symm.mdifferentiable (by simp)), hid]
  refine Prod.ext ?_ (image_id _)
  change (fun z => _) '' M.graph.figure.1 = M.graph.figure.1
  convert Set.image_id M.graph.figure.1 using 2
  simp only [mfderiv_id]
  rfl

/-- Diffeomorphisms of decorated cobordisms compose. -/
theorem IsDiffeomorphic.trans (h : M.IsDiffeomorphic M') (h' : M'.IsDiffeomorphic M'') :
    M.IsDiffeomorphic M'' := by
  obtain ⟨ψ, hψ, hfig, hw⟩ := h
  obtain ⟨ψ', hψ', hfig', hw'⟩ := h'
  refine ⟨ψ.trans ψ', hψ.trans hψ', ?_, hw.trans hw'⟩
  rw [← hfig', ← hfig, BordismFigure.map_map_eq ψ ψ' _ (ψ.mdifferentiable (by simp))
    (ψ'.mdifferentiable (by simp))]
  rfl

end DecoratedCobordism

open DecoratedCobordism

variable (C) in
/-- The laws of gluing, disjoint union and mapping cylinders of decorated cobordisms up to
diffeomorphism: they are well defined, gluing is associative with units the identity cylinders,
disjoint union respects gluing, mapping cylinders compose and add as isomorphisms of surfaces do,
and associativity, symmetry and units are natural. -/
structure CobordismLaws : Prop where
  exists_cylinder : ∀ {S T : DecoratedSurface C} (g : SurfaceIso S T),
    ∃ A : DecoratedCobordism S T, A.IsAdmissible ∧ A.IsMappingCylinder g.toDiffeomorph
  exists_union : ∀ {S T S' T' : DecoratedSurface C} (M : DecoratedCobordism S T)
    (M' : DecoratedCobordism S' T'), M.IsAdmissible → M'.IsAdmissible →
      ∃ U : DecoratedCobordism (S.sum S') (T.sum T'), U.IsAdmissible ∧ M.IsDisjointUnion M' U
  cylinder_congr : ∀ {S T : DecoratedSurface C} (g : SurfaceIso S T)
    (A A' : DecoratedCobordism S T), A.IsMappingCylinder g.toDiffeomorph →
      A'.IsMappingCylinder g.toDiffeomorph → A.IsDiffeomorphic A'
  gluing_congr : ∀ {S T U : DecoratedSurface C} (M M' : DecoratedCobordism S T)
    (N N' : DecoratedCobordism T U) (X X' : DecoratedCobordism S U), M.IsDiffeomorphic M' →
      N.IsDiffeomorphic N' → M.IsGluing N X → M'.IsGluing N' X' → X.IsDiffeomorphic X'
  union_congr : ∀ {S T S' T' : DecoratedSurface C} (M M₁ : DecoratedCobordism S T)
    (M' M₁' : DecoratedCobordism S' T') (U U₁ : DecoratedCobordism (S.sum S') (T.sum T')),
      M.IsDiffeomorphic M₁ → M'.IsDiffeomorphic M₁' → M.IsDisjointUnion M' U →
        M₁.IsDisjointUnion M₁' U₁ → U.IsDiffeomorphic U₁
  gluing_assoc : ∀ {R S T U : DecoratedSurface C} (L : DecoratedCobordism R S)
    (M : DecoratedCobordism S T) (N : DecoratedCobordism T U) (LM : DecoratedCobordism R T)
    (MN : DecoratedCobordism S U) (X X' : DecoratedCobordism R U), L.IsGluing M LM →
      M.IsGluing N MN → LM.IsGluing N X → L.IsGluing MN X' → X.IsDiffeomorphic X'
  refl_gluing : ∀ {S T : DecoratedSurface C} (I : DecoratedCobordism S S)
    (M X : DecoratedCobordism S T), I.IsMappingCylinder (SurfaceIso.refl S).toDiffeomorph →
      I.IsGluing M X → X.IsDiffeomorphic M
  gluing_refl : ∀ {S T : DecoratedSurface C} (I : DecoratedCobordism T T)
    (M X : DecoratedCobordism S T), I.IsMappingCylinder (SurfaceIso.refl T).toDiffeomorph →
      M.IsGluing I X → X.IsDiffeomorphic M
  cylinder_gluing : ∀ {S T U : DecoratedSurface C} (g : SurfaceIso S T) (h : SurfaceIso T U)
    (A : DecoratedCobordism S T) (B : DecoratedCobordism T U) (X Y : DecoratedCobordism S U),
      A.IsMappingCylinder g.toDiffeomorph → B.IsMappingCylinder h.toDiffeomorph →
        A.IsGluing B X → Y.IsMappingCylinder (g.trans h).toDiffeomorph → X.IsDiffeomorphic Y
  cylinder_union : ∀ {S T S' T' : DecoratedSurface C} (g : SurfaceIso S T) (h : SurfaceIso S' T')
    (A : DecoratedCobordism S T) (B : DecoratedCobordism S' T')
    (U Y : DecoratedCobordism (S.sum S') (T.sum T')), A.IsMappingCylinder g.toDiffeomorph →
      B.IsMappingCylinder h.toDiffeomorph → A.IsDisjointUnion B U →
        Y.IsMappingCylinder (g.sumCongr h).toDiffeomorph → U.IsDiffeomorphic Y
  union_gluing : ∀ {S T U S' T' U' : DecoratedSurface C} (M : DecoratedCobordism S T)
    (N : DecoratedCobordism T U) (M' : DecoratedCobordism S' T') (N' : DecoratedCobordism T' U')
    (X : DecoratedCobordism S U) (X' : DecoratedCobordism S' U')
    (P : DecoratedCobordism (S.sum S') (T.sum T')) (Q : DecoratedCobordism (T.sum T') (U.sum U'))
    (Y Z : DecoratedCobordism (S.sum S') (U.sum U')), M.IsGluing N X → M'.IsGluing N' X' →
      M.IsDisjointUnion M' P → N.IsDisjointUnion N' Q → P.IsGluing Q Y →
        X.IsDisjointUnion X' Z → Y.IsDiffeomorphic Z
  assoc_natural : ∀ {S T S' T' S'' T'' : DecoratedSurface C} (M : DecoratedCobordism S T)
    (N : DecoratedCobordism S' T') (L : DecoratedCobordism S'' T'')
    (MN : DecoratedCobordism (S.sum S') (T.sum T'))
    (P : DecoratedCobordism ((S.sum S').sum S'') ((T.sum T').sum T''))
    (NL : DecoratedCobordism (S'.sum S'') (T'.sum T''))
    (Q : DecoratedCobordism (S.sum (S'.sum S'')) (T.sum (T'.sum T'')))
    (A : DecoratedCobordism ((T.sum T').sum T'') (T.sum (T'.sum T'')))
    (B : DecoratedCobordism ((S.sum S').sum S'') (S.sum (S'.sum S'')))
    (X Y : DecoratedCobordism ((S.sum S').sum S'') (T.sum (T'.sum T''))),
      M.IsDisjointUnion N MN → MN.IsDisjointUnion L P → N.IsDisjointUnion L NL →
        M.IsDisjointUnion NL Q → A.IsMappingCylinder (SurfaceIso.sumAssoc T T' T'').toDiffeomorph →
          B.IsMappingCylinder (SurfaceIso.sumAssoc S S' S'').toDiffeomorph →
            P.IsGluing A X → B.IsGluing Q Y → X.IsDiffeomorphic Y
  comm_natural : ∀ {S T S' T' : DecoratedSurface C} (M : DecoratedCobordism S T)
    (N : DecoratedCobordism S' T') (P : DecoratedCobordism (S.sum S') (T.sum T'))
    (Q : DecoratedCobordism (S'.sum S) (T'.sum T))
    (A : DecoratedCobordism (T.sum T') (T'.sum T)) (B : DecoratedCobordism (S.sum S') (S'.sum S))
    (X Y : DecoratedCobordism (S.sum S') (T'.sum T)),
      M.IsDisjointUnion N P → N.IsDisjointUnion M Q →
        A.IsMappingCylinder (SurfaceIso.sumComm T T').toDiffeomorph →
          B.IsMappingCylinder (SurfaceIso.sumComm S S').toDiffeomorph →
            P.IsGluing A X → B.IsGluing Q Y → X.IsDiffeomorphic Y
  empty_natural : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T)
    (I : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
    (P : DecoratedCobordism (S.sum DecoratedSurface.empty) (T.sum DecoratedSurface.empty))
    (A : DecoratedCobordism (T.sum DecoratedSurface.empty) T)
    (B : DecoratedCobordism (S.sum DecoratedSurface.empty) S)
    (X Y : DecoratedCobordism (S.sum DecoratedSurface.empty) T),
      I.IsMappingCylinder
          (SurfaceIso.refl (DecoratedSurface.empty : DecoratedSurface C)).toDiffeomorph →
        M.IsDisjointUnion I P → A.IsMappingCylinder (SurfaceIso.sumEmpty T).toDiffeomorph →
          B.IsMappingCylinder (SurfaceIso.sumEmpty S).toDiffeomorph →
            P.IsGluing A X → B.IsGluing M Y → X.IsDiffeomorphic Y

end DGGPR

end
