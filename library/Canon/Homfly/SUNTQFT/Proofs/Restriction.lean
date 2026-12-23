/-
The restriction of a graph functor to extended surfaces and bordisms.
-/
import Canon.Bordism.ExtendedTQFT
import Canon.DGGPR.GraphFunctor
import Canon.Homfly.GraphBasis.Proofs.Interface.PlainCobordism
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# The restriction of a graph functor to extended surfaces and bordisms

A symmetric monoidal functor on decorated cobordisms, read on the surfaces without marked points
and the cobordisms without ribbons, is a topological quantum field theory on extended surfaces.

## Main results

* `SkeinStructure.SUNTQFT.exists_restriction`: the theory on extended surfaces.
-/

open scoped Manifold ContDiff TensorProduct
open BordismB CategoryTheory MonoidalCategory Set DGGPR SkeinStructure.GraphBasis
open DGGPR.DecoratedSurface (ofExtended)
open DGGPR.DecoratedCobordism (plain)

noncomputable section

universe v u

namespace SkeinStructure.SUNTQFT

variable {C : Type u}

/-- A surface without marked points is the one of its extended surface. -/
theorem eq_ofExtended {A : DecoratedSurface C}
    (hA : A.marks = ∅) : A = DecoratedSurface.ofExtended A.toExtendedSurface := by
  obtain ⟨E, m, hm, hi⟩ := A
  replace hA : m = (∅ : Set (MarkedPoint C E.surface)) := hA
  subst hA
  rfl

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B A' B' : DecoratedSurface C}

variable {obj : DecoratedSurface C → ModuleCat.{0} ℂ}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The surface of an extended surface has no marked point. -/
theorem marks_ofExtended (E : ExtendedSurface) : (ofExtended (C := C) E).marks = ∅ := rfl

/-- The space of a surface without marked points is that of its extended surface. -/
abbrev plainIso (obj : DecoratedSurface C → ModuleCat.{0} ℂ) (hA : A.marks = ∅) :
    obj A ≅ obj (ofExtended A.toExtendedSurface) :=
  eqToIso (congrArg obj (eq_ofExtended hA))

/-- The maps of cobordisms without ribbons commute with these identifications. -/
theorem plainIso_map_plain (hA : A.marks = ∅) (hB : B.marks = ∅)
    (W : BordismB A.surface B.surface) (n : ℤ) (x : obj A) :
    (plainIso obj hB).hom.hom ((map (plain hA hB W n)).hom x) =
      (map (plain (marks_ofExtended A.toExtendedSurface) (marks_ofExtended B.toExtendedSurface)
        W n)).hom ((plainIso obj hA).hom.hom x) := by
  obtain ⟨E, m, hm, hi⟩ := A
  obtain ⟨E', m', hm', hi'⟩ := B
  replace hA : m = (∅ : Set (MarkedPoint C E.surface)) := hA
  replace hB : m' = (∅ : Set (MarkedPoint C E'.surface)) := hB
  subst hA hB
  rfl

variable (μ) in
/-- The isomorphism of a disjoint union, read on the extended surface of the union. -/
abbrev joinIso (E E' : ExtendedSurface) :
    obj (ofExtended E) ⊗ obj (ofExtended E') ≅ obj (ofExtended (E.sum E')) :=
  μ (ofExtended E) (ofExtended E') ≪≫
    plainIso obj (marks_sum_eq_empty (marks_ofExtended E) (marks_ofExtended E'))

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- These isomorphisms respect the identifications on the left. -/
theorem joinIso_plainIso_left (hA : A.marks = ∅) (E : ExtendedSurface) (t : obj A)
    (z : obj (ofExtended E)) :
    (joinIso μ A.toExtendedSurface E).hom.hom ((plainIso obj hA).hom.hom t ⊗ₜ[ℂ] z) =
      (plainIso obj (marks_sum_eq_empty hA (marks_ofExtended E))).hom.hom
        ((μ A (ofExtended E)).hom.hom (t ⊗ₜ[ℂ] z)) := by
  obtain ⟨E', m, hm, hi⟩ := A
  replace hA : m = (∅ : Set (MarkedPoint C E'.surface)) := hA
  subst hA
  rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- These isomorphisms respect the identifications on the right. -/
theorem joinIso_plainIso_right (hB : B.marks = ∅) (E : ExtendedSurface) (x : obj (ofExtended E))
    (t : obj B) :
    (joinIso μ E B.toExtendedSurface).hom.hom (x ⊗ₜ[ℂ] (plainIso obj hB).hom.hom t) =
      (plainIso obj (marks_sum_eq_empty (marks_ofExtended E) hB)).hom.hom
        ((μ (ofExtended E) B).hom.hom (x ⊗ₜ[ℂ] t)) := by
  obtain ⟨E', m, hm, hi⟩ := B
  replace hB : m = (∅ : Set (MarkedPoint C E'.surface)) := hB
  subst hB
  rfl

variable (h : IsGraphFunctor obj map μ u)
include h

/-- An identity cylinder between two readings of one extended surface gives the identification. -/
theorem map_eq_plainIso_hom (hA : A.marks = ∅)
    (M : DecoratedCobordism A (ofExtended A.toExtendedSurface))
    (hM : DecoratedCobordism.IsMappingCylinder (S := A)
      (S' := ofExtended A.toExtendedSurface) (Diffeomorph.refl _ A.surface.carrier _) M) :
    map M = (plainIso obj hA).hom := by
  obtain ⟨E, m, hm, hi⟩ := A
  replace hA : m = (∅ : Set (MarkedPoint C E.surface)) := hA
  subst hA
  exact h.map_id (ofExtended E) M hM

/-- **The restriction.** A symmetric monoidal functor on decorated cobordisms gives a theory on
extended surfaces, whose maps are those of the cobordisms without ribbons, with the same
isomorphisms for the empty surface and for disjoint unions. -/
theorem exists_restriction :
    ∃ Z : ExtendedTQFTB fun S => obj (ofExtended S),
      Z.unit.symm 1 = u.hom.hom (1 : ℂ) ∧
      (∀ (S S' : ExtendedSurface) (X : ExtendedBordismB S S'),
        Z.map X =
          (map (plain (marks_ofExtended S) (marks_ofExtended S')
            X.toBordismB X.weight)).hom) ∧
      ∀ (S S' : ExtendedSurface)
        (M : DecoratedCobordism ((ofExtended S).sum (ofExtended S')) (ofExtended (S.sum S'))),
        M.IsMappingCylinder (Diffeomorph.refl _ (S.sum S').surface.carrier _) →
        ∀ (v : obj (ofExtended S)) (w : obj (ofExtended S')),
          Z.tensor S S' (v ⊗ₜ[ℂ] w) = (map M).hom ((μ _ _).hom.hom (v ⊗ₜ[ℂ] w)) := by
  let P : ∀ {S S' : ExtendedSurface}, ExtendedBordismB S S' →
      (obj (ofExtended S) ⟶ obj (ofExtended S')) :=
    fun X => map (plain (marks_ofExtended _) (marks_ofExtended _) X.toBordismB X.weight)
  refine ⟨{
    map := fun X => (P X).hom
    tensor := fun S S' => (joinIso μ S S').toLinearEquiv
    unit := u.toLinearEquiv.symm
    map_congr := ?_
    map_gluing := ?_
    map_cylinder := ?_
    map_sum := ?_
    map_associator := ?_
    map_leftUnitor := ?_
    map_rightUnitor := ?_
    map_braiding := ?_ }, rfl, fun S S' X => rfl, fun S S' M hM v w => ?_⟩
  · intro S S' W W' ψ ho hi hout hn
    exact congrArg (fun e : obj (ofExtended S) ⟶ obj (ofExtended S') => e.hom)
      (h.map_congr (plain (marks_ofExtended S) (marks_ofExtended S') W.toBordismB W.weight)
        (plain (marks_ofExtended S) (marks_ofExtended S') W'.toBordismB W'.weight)
        (isDiffeomorphic_plain_plain _ _ ψ ⟨ho, hi, hout⟩ hn))
  · intro S S' S'' W₁ W₂ X j₁ j₂ hg
    exact congrArg (fun e : obj (ofExtended S) ⟶ obj (ofExtended S'') => e.hom)
      (h.map_comp _ _ _ (isGluing_plain (A := ofExtended S)
        (B := ofExtended S') (T := ofExtended S'') (marks_ofExtended S) (marks_ofExtended S')
        (marks_ofExtended S'') hg))
  · intro S
    exact congrArg (fun e : obj (ofExtended S) ⟶ obj (ofExtended S) => e.hom)
      (h.map_id (ofExtended S)
        (plain (marks_ofExtended S) (marks_ofExtended S) (BordismB.cylinder S.surface) 0)
        (isMappingCylinder_plain_cylinder (A := ofExtended S)
          (marks_ofExtended S)))
  · intro S S' T T' W W' x y
    exact (plainIso_map_plain (marks_sum_eq_empty (marks_ofExtended S) (marks_ofExtended S'))
        (marks_sum_eq_empty (marks_ofExtended T) (marks_ofExtended T')) (W.sum W').toBordismB
        (W.sum W').weight ((μ _ _).hom.hom (x ⊗ₜ[ℂ] y))).symm.trans
      (congrArg (plainIso obj
          (marks_sum_eq_empty (marks_ofExtended T) (marks_ofExtended T'))).hom.hom
        (congrArg (fun f : obj (ofExtended S) ⊗ obj (ofExtended S') ⟶
            obj ((ofExtended T).sum (ofExtended T')) => f.hom (x ⊗ₜ[ℂ] y))
          (h.μ_natural _ _ _ (isDisjointUnion_plain
            (A := ofExtended S) (B := ofExtended T) (A' := ofExtended S') (B' := ofExtended T')
            (marks_ofExtended S) (marks_ofExtended T) (marks_ofExtended S') (marks_ofExtended T')
            W W'))).symm)
  · intro S S' S'' x y z
    have hX := marks_sum_eq_empty (marks_sum_eq_empty (marks_ofExtended (C := C) S)
      (marks_ofExtended S')) (marks_ofExtended S'')
    have hY := marks_sum_eq_empty (marks_ofExtended (C := C) S)
      (marks_sum_eq_empty (marks_ofExtended S') (marks_ofExtended S''))
    refine (congrArg (P _).hom (joinIso_plainIso_left
      (marks_sum_eq_empty (marks_ofExtended S) (marks_ofExtended S')) S''
      ((μ _ _).hom.hom (x ⊗ₜ[ℂ] y)) z)).trans ?_
    refine Eq.trans ?_ (joinIso_plainIso_right
      (marks_sum_eq_empty (marks_ofExtended S') (marks_ofExtended S'')) S x
      ((μ _ _).hom.hom (y ⊗ₜ[ℂ] z))).symm
    exact (plainIso_map_plain hX hY _ _ _).symm.trans (congrArg (plainIso obj hY).hom.hom
      (congrArg (fun f : (obj (ofExtended S) ⊗ obj (ofExtended S')) ⊗ obj (ofExtended S'') ⟶
          obj ((ofExtended S).sum ((ofExtended S').sum (ofExtended S''))) =>
            f.hom ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z))
        (h.associativity (ofExtended S) (ofExtended S') (ofExtended S'') _
          (isMappingCylinder_plain hX hY
            (ClosedOrientedManifold.sumAssoc S.surface S'.surface S''.surface)
            (ClosedOrientedManifold.preserves_sumAssoc S.surface S'.surface S''.surface)))))
  · intro S v x
    have hX := marks_sum_eq_empty
      marks_empty (marks_ofExtended (C := C) S)
    have hv : u.hom.hom (u.toLinearEquiv.symm v) = v := u.toLinearEquiv.apply_symm_apply v
    refine Eq.trans ?_ (congrArg (fun f : 𝟙_ (ModuleCat.{0} ℂ) ⊗ obj (ofExtended S) ⟶
        obj (ofExtended S) => f.hom ((u.toLinearEquiv.symm v) ⊗ₜ[ℂ] x))
      (h.left_unitality (ofExtended S) _ (isMappingCylinder_plain hX
        (marks_ofExtended S) (ClosedOrientedManifold.emptySum S.surface)
        (ClosedOrientedManifold.preserves_emptySum S.surface))).symm)
    refine (plainIso_map_plain hX (marks_ofExtended S) _ _ _).symm.trans ?_
    exact congrArg (fun t => (map _).hom ((μ DecoratedSurface.empty (ofExtended S)).hom.hom
      (t ⊗ₜ[ℂ] x))) hv.symm
  · intro S x v
    have hX := marks_sum_eq_empty (marks_ofExtended (C := C) S)
      marks_empty
    have hv : u.hom.hom (u.toLinearEquiv.symm v) = v := u.toLinearEquiv.apply_symm_apply v
    refine Eq.trans ?_ (congrArg (fun f : obj (ofExtended S) ⊗ 𝟙_ (ModuleCat.{0} ℂ) ⟶
        obj (ofExtended S) => f.hom (x ⊗ₜ[ℂ] (u.toLinearEquiv.symm v)))
      (h.right_unitality (ofExtended S) _ (isMappingCylinder_plain hX
        (marks_ofExtended S) (ClosedOrientedManifold.sumEmpty S.surface)
        (ClosedOrientedManifold.preserves_sumEmpty S.surface))).symm)
    refine (plainIso_map_plain hX (marks_ofExtended S) _ _ _).symm.trans ?_
    exact congrArg (fun t => (map _).hom ((μ (ofExtended S) DecoratedSurface.empty).hom.hom
      (x ⊗ₜ[ℂ] t))) hv.symm
  · intro S S' x y
    exact (plainIso_map_plain (marks_sum_eq_empty (marks_ofExtended S) (marks_ofExtended S'))
        (marks_sum_eq_empty (marks_ofExtended S') (marks_ofExtended S)) _ _ _).symm.trans
      (congrArg (plainIso obj
          (marks_sum_eq_empty (marks_ofExtended S') (marks_ofExtended S))).hom.hom
        (congrArg (fun f : obj (ofExtended S) ⊗ obj (ofExtended S') ⟶
            obj ((ofExtended S').sum (ofExtended S)) => f.hom (x ⊗ₜ[ℂ] y))
          (h.braided (ofExtended S) (ofExtended S') _
            (isMappingCylinder_plain
              (marks_sum_eq_empty (marks_ofExtended S) (marks_ofExtended S'))
              (marks_sum_eq_empty (marks_ofExtended S') (marks_ofExtended S))
              (ClosedOrientedManifold.sumComm S.surface S'.surface)
              (ClosedOrientedManifold.preserves_sumComm S.surface S'.surface)))))
  · exact (congrArg (fun f : obj ((ofExtended S).sum (ofExtended S')) ⟶
        obj (ofExtended (S.sum S')) => f.hom ((μ _ _).hom.hom (v ⊗ₜ[ℂ] w)))
      (map_eq_plainIso_hom h (A := (ofExtended S).sum (ofExtended S'))
        (marks_sum_eq_empty (marks_ofExtended S) (marks_ofExtended S')) M hM)).symm

end SkeinStructure.SUNTQFT

end
