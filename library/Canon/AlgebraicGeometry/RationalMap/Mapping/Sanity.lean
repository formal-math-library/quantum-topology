import Canon.AlgebraicGeometry.RationalMap.Mapping

universe u

open CategoryTheory Limits Opposite MonoidalCategory

namespace AlgebraicGeometry.Scheme

variable {B : Scheme.{u}}

/-- Test (Gaitsgory §1.7.1): `Maps(U, 𝔸ⁿ_B)(S) ≃ Γ(S ×_B U, O)ⁿ`; for `n = 1` the value of
`Maps(U, 𝔸¹)` on `S` is the ring of functions on `S ×_B U`. -/
theorem maps_affineSpace_equiv (n : Type u) (U S : Over B) :
    Nonempty ((maps U (𝔸(n; B).asOver B)).obj (op S) ≃ (n → Γ((S ⊗ U).left, ⊤))) := by
  let _ : (S ⊗ U).left.Over B := ⟨(S ⊗ U).hom⟩
  refine ⟨Equiv.trans ?_ (AffineSpace.homOverEquiv (n := n) (S := B) (X := (S ⊗ U).left))⟩
  exact
    { toFun := fun φ => ⟨φ.left, ⟨Over.w φ⟩⟩
      invFun := fun f => Over.homMk f.1 f.2.comp_over
      left_inv := fun φ => Over.OverMorphism.ext rfl
      right_inv := fun f => rfl }

/-- Degenerate case: on the empty test scheme, `Maps(U, Y)` is a single point
(`∅ ×_B U = ∅` maps uniquely to `Y`). -/
theorem maps_obj_unique_of_isEmpty (U Y S : Over B) [IsEmpty S.left] :
    Nonempty (Unique ((maps U Y).obj (op S))) := by
  show Nonempty (Unique (S ⊗ U ⟶ Y))
  have : IsEmpty (S ⊗ U).left :=
    ⟨fun z => isEmptyElim ((pullback.fst S.hom U.hom).base z)⟩
  exact ⟨{ default := Over.homMk (isInitialOfIsEmpty.to Y.left) (isInitialOfIsEmpty.hom_ext _ _)
           uniq := fun φ => Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _) }⟩

/-- Degenerate case: for an empty source `U`, `Maps(U, Y)` is a single point on every test
scheme (`S ×_B ∅ = ∅`). -/
theorem maps_obj_unique_of_isEmpty_source (U Y S : Over B) [IsEmpty U.left] :
    Nonempty (Unique ((maps U Y).obj (op S))) := by
  show Nonempty (Unique (S ⊗ U ⟶ Y))
  have : IsEmpty (S ⊗ U).left :=
    ⟨fun z => isEmptyElim ((pullback.snd S.hom U.hom).base z)⟩
  exact ⟨{ default := Over.homMk (isInitialOfIsEmpty.to Y.left) (isInitialOfIsEmpty.hom_ext _ _)
           uniq := fun φ => Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _) }⟩

/-- Agreement: `Maps^Sch(B, Y)` (source the base itself) is the functor of points of `Y` on affine
test schemes, `S ↦ Hom_B(S, Y)`. -/
theorem mapsSch_unit_equiv (Y : Over B)
    (S : ObjectProperty.FullSubcategory fun S : Over B => IsAffine S.left) :
    Nonempty ((mapsSch (𝟙_ (Over B)) Y).obj (op S) ≃ (S.obj ⟶ Y)) :=
  ⟨(ρ_ S.obj).homCongr (Iso.refl Y)⟩

/-- On affine test schemes: `Maps^Sch(Y₁, 𝔸ⁿ_B)(S) ≃ Γ(S ×_B Y₁, O)ⁿ`. -/
theorem mapsSch_affineSpace_equiv (n : Type u) (Y₁ : Over B)
    (S : ObjectProperty.FullSubcategory fun S : Over B => IsAffine S.left) :
    Nonempty ((mapsSch Y₁ (𝔸(n; B).asOver B)).obj (op S) ≃
      (n → Γ((S.obj ⊗ Y₁).left, ⊤))) :=
  maps_affineSpace_equiv n Y₁ S.obj

/-- Degenerate case: on the empty affine test scheme, `Maps^Sch(Y₁, Y₂)` is a single point. -/
theorem mapsSch_obj_unique_empty (Y₁ Y₂ : Over B) :
    Nonempty (Unique ((mapsSch Y₁ Y₂).obj
      (op ⟨Over.mk (Scheme.emptyTo B), inferInstanceAs (IsAffine (∅ : Scheme.{u}))⟩))) :=
  @maps_obj_unique_of_isEmpty B Y₁ Y₂ (Over.mk (Scheme.emptyTo B))
    (inferInstanceAs (IsEmpty (∅ : Scheme.{u})))

end AlgebraicGeometry.Scheme
