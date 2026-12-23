/-
The category of decorated cobordisms is symmetric monoidal.
-/
import Canon.Lemmas.CGP.Union.Exists
import Canon.Lemmas.Checks.DecoratedCobordismCat.Unions
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The monoidal category of decorated cobordisms

The disjoint union makes the category of decorated cobordisms a symmetric monoidal category, whose
unit is the empty surface.  The structural isomorphisms are the classes of the mapping cylinders
of the canonical diffeomorphisms of disjoint unions of surfaces.

## Main definitions and results

* The instances `MonoidalCategory (Checks.Cob r)` and `SymmetricCategory (Checks.Cob r)`.
* `Checks.Cob.hom_tensor_hom_eq_iff`: the tensor product is the disjoint union.
* `Checks.Cob.hom_eq_associator_iff`, `Checks.Cob.hom_eq_leftUnitor_iff`,
  `Checks.Cob.hom_eq_rightUnitor_iff`: the decorated cobordisms which represent the associators and
  the unitors.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory CGP MonoidalCategory

noncomputable section

namespace Checks.Cob

variable {r : ℕ} [NeZero r] {S T U S' T' U' : DecoratedSurface r}

/-- The disjoint union of two classes of decorated cobordisms. -/
def union (f : of S ⟶ of T) (g : of S' ⟶ of T') : of (S.sum S') ⟶ of (T.sum T') :=
  Quot.lift₂ (fun M N => hom (DecoratedCobordism.exists_isDisjointUnion M N).choose)
    (fun M N N' h => Quot.sound ((M.exists_isDisjointUnion N).choose_spec
      |>.isDiffeomorphic_of_isDiffeomorphic (M.exists_isDisjointUnion N').choose_spec (.refl M) h))
    (fun M M' N h => Quot.sound ((M.exists_isDisjointUnion N).choose_spec
      |>.isDiffeomorphic_of_isDiffeomorphic (M'.exists_isDisjointUnion N).choose_spec h (.refl N)))
    f g

/-- A disjoint union represents the disjoint union of the classes. -/
theorem union_hom {M : DecoratedCobordism S T} {N : DecoratedCobordism S' T'}
    {X : DecoratedCobordism (S.sum S') (T.sum T')} (h : M.IsDisjointUnion N X) :
    union (hom M) (hom N) = hom X :=
  Quot.sound ((M.exists_isDisjointUnion N).choose_spec.isDiffeomorphic h)

/-- The disjoint union of two mapping cylinders. -/
theorem union_cyl (g : SurfaceIso S T) (h : SurfaceIso S' T') :
    union (cyl g) (cyl h) = cyl (g.sumCongr h) := by
  refine union_hom ((exists_mappingCylinder g).choose_spec.1.isDisjointUnion
    (exists_mappingCylinder h).choose_spec.1 ?_)
  rw [← SurfaceIso.toDiffeomorph_sumCongr]
  exact (exists_mappingCylinder (g.sumCongr h)).choose_spec.1

/-- The disjoint union of two composites. -/
theorem union_comp (f : of S ⟶ of T) (g : of T ⟶ of U) (f' : of S' ⟶ of T') (g' : of T' ⟶ of U') :
    union f f' ≫ union g g' = union (f ≫ g) (f' ≫ g') := by
  obtain ⟨M, rfl⟩ := exists_hom f
  obtain ⟨N, rfl⟩ := exists_hom g
  obtain ⟨M', rfl⟩ := exists_hom f'
  obtain ⟨N', rfl⟩ := exists_hom g'
  obtain ⟨X, hX⟩ := M.exists_isGluing N
  obtain ⟨X', hX'⟩ := M'.exists_isGluing N'
  obtain ⟨Y, hY⟩ := M.exists_isDisjointUnion M'
  obtain ⟨Y', hY'⟩ := N.exists_isDisjointUnion N'
  obtain ⟨Z, hZ⟩ := X.exists_isDisjointUnion X'
  have e : hom M ≫ hom N = hom X := comp_mk hX
  have e' : hom M' ≫ hom N' = hom X' := comp_mk hX'
  rw [e, e', union_hom hY, union_hom hY', union_hom hZ]
  exact comp_mk (hX.disjointUnion hX' hY hY' hZ)

/-- The associativity of disjoint unions is natural. -/
theorem union_assoc (f : of S ⟶ of S') (g : of T ⟶ of T') (h : of U ⟶ of U') :
    union (union f g) h ≫ cyl (.sumAssoc S' T' U') =
      cyl (.sumAssoc S T U) ≫ union f (union g h) := by
  obtain ⟨M, rfl⟩ := exists_hom f
  obtain ⟨N, rfl⟩ := exists_hom g
  obtain ⟨P, rfl⟩ := exists_hom h
  obtain ⟨A, hA⟩ := M.exists_isDisjointUnion N
  obtain ⟨B, hB⟩ := N.exists_isDisjointUnion P
  obtain ⟨Y, hY⟩ := M.exists_isDisjointUnion B
  rw [union_hom hA, union_hom hB, union_hom hY, ← hom_reading_comp_cyl,
    union_hom (isDisjointUnion_reading_assoc hA hB hY)]

/-- The symmetry of disjoint unions is natural. -/
theorem union_comm (f : of S ⟶ of S') (g : of T ⟶ of T') :
    union f g ≫ cyl (.sumComm S' T') = cyl (.sumComm S T) ≫ union g f := by
  obtain ⟨M, rfl⟩ := exists_hom f
  obtain ⟨N, rfl⟩ := exists_hom g
  obtain ⟨Y, hY⟩ := N.exists_isDisjointUnion M
  rw [union_hom hY, ← hom_reading_comp_cyl, union_hom (isDisjointUnion_reading_comm hY)]

/-- The unit of disjoint unions is natural. -/
theorem union_empty (f : of S ⟶ of T) :
    union f (𝟙 (of (DecoratedSurface.empty r))) ≫ cyl (.sumEmpty T) = cyl (.sumEmpty S) ≫ f := by
  obtain ⟨M, rfl⟩ := exists_hom f
  obtain ⟨I, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl (DecoratedSurface.empty r)
  rw [← hom_eq_id hI, ← hom_reading_comp_cyl, union_hom (isDisjointUnion_reading_empty M hI)]

/-- The unit of disjoint unions is natural on the left. -/
theorem empty_union (f : of S ⟶ of T) :
    union (𝟙 (of (DecoratedSurface.empty r))) f ≫ cyl (.emptySum T) = cyl (.emptySum S) ≫ f := by
  have h (R : DecoratedSurface r) : cyl (.emptySum R) =
      cyl (.sumComm (DecoratedSurface.empty r) R) ≫ cyl (.sumEmpty R) := by
    rw [cyl_comp_cyl]
    refine congrArg cyl (SurfaceIso.ext_apply ?_)
    rintro (x | x)
    · exact isEmptyElim (α := (DecoratedSurface.empty r).surface.carrier) x
    · rfl
  rw [h, h, Category.assoc, ← union_empty, ← Category.assoc, union_comm, Category.assoc]

/-- The disjoint union of two identities. -/
theorem union_id (S T : DecoratedSurface r) : union (𝟙 (of S)) (𝟙 (of T)) = 𝟙 (of (S.sum T)) := by
  rw [← cyl_refl, ← cyl_refl, ← cyl_refl, union_cyl]
  exact congrArg cyl (SurfaceIso.ext_apply (by rintro (x | x) <;> rfl))

/-- The disjoint union of a mapping cylinder and an identity. -/
theorem union_cyl_id (g : SurfaceIso S T) (U : DecoratedSurface r) :
    union (cyl g) (𝟙 (of U)) = cyl (g.sumCongr (.refl U)) := by
  rw [← union_cyl, cyl_refl]

/-- The disjoint union of an identity and a mapping cylinder. -/
theorem union_id_cyl (U : DecoratedSurface r) (g : SurfaceIso S T) :
    union (𝟙 (of U)) (cyl g) = cyl ((SurfaceIso.refl U).sumCongr g) := by
  rw [← union_cyl, cyl_refl]

/-- The pentagon of associators. -/
theorem pentagon (R S T U : DecoratedSurface r) :
    union (cyl (.sumAssoc R S T)) (𝟙 (of U)) ≫ cyl (.sumAssoc R (S.sum T) U) ≫
        union (𝟙 (of R)) (cyl (.sumAssoc S T U)) =
      cyl (.sumAssoc (R.sum S) T U) ≫ cyl (.sumAssoc R S (T.sum U)) := by
  simp only [union_cyl_id, union_id_cyl, cyl_comp_cyl]
  exact congrArg cyl (SurfaceIso.ext_apply (by rintro (((x | x) | x) | x) <;> rfl))

/-- The triangle of the associator and the units. -/
theorem triangle (S T : DecoratedSurface r) :
    cyl (.sumAssoc S (DecoratedSurface.empty r) T) ≫ union (𝟙 (of S)) (cyl (.emptySum T)) =
      union (cyl (.sumEmpty S)) (𝟙 (of T)) := by
  simp only [union_cyl_id, union_id_cyl, cyl_comp_cyl]
  refine congrArg cyl (SurfaceIso.ext_apply ?_)
  rintro ((x | x) | x)
  · rfl
  · exact isEmptyElim (α := (DecoratedSurface.empty r).surface.carrier) x
  · rfl

instance : MonoidalCategoryStruct (Cob r) where
  tensorObj S T := of (DecoratedSurface.sum S T)
  whiskerLeft S _ _ g := union (𝟙 S) g
  whiskerRight f T := union f (𝟙 T)
  tensorHom f g := union f g
  tensorUnit := of (DecoratedSurface.empty r)
  associator S T U := isoMk (.sumAssoc S T U)
  leftUnitor S := isoMk (.emptySum S)
  rightUnitor S := isoMk (.sumEmpty S)

instance : MonoidalCategory (Cob r) :=
  .ofTensorHom
    (id_tensorHom_id := fun S T => union_id S T)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f f' g g' => union_comp f g f' g')
    (associator_naturality := fun f g h => union_assoc f g h)
    (leftUnitor_naturality := fun f => empty_union f)
    (rightUnitor_naturality := fun f => union_empty f)
    (pentagon := fun R S T U => pentagon R S T U)
    (triangle := fun S T => triangle S T)

/-- The first hexagon of the symmetry. -/
theorem hexagon_forward (S T U : DecoratedSurface r) :
    cyl (.sumAssoc S T U) ≫ cyl (.sumComm S (T.sum U)) ≫ cyl (.sumAssoc T U S) =
      union (cyl (.sumComm S T)) (𝟙 (of U)) ≫ cyl (.sumAssoc T S U) ≫
        union (𝟙 (of T)) (cyl (.sumComm S U)) := by
  simp only [union_cyl_id, union_id_cyl, cyl_comp_cyl]
  exact congrArg cyl (SurfaceIso.ext_apply (by rintro ((x | x) | x) <;> rfl))

/-- The second hexagon of the symmetry. -/
theorem hexagon_reverse (S T U : DecoratedSurface r) :
    (isoMk (.sumAssoc S T U)).inv ≫ cyl (.sumComm (S.sum T) U) ≫
        (isoMk (.sumAssoc U S T)).inv =
      union (𝟙 (of S)) (cyl (.sumComm T U)) ≫ (isoMk (.sumAssoc S U T)).inv ≫
        union (cyl (.sumComm S U)) (𝟙 (of T)) := by
  simp only [union_cyl_id, union_id_cyl, isoMk_inv, cyl_comp_cyl]
  exact congrArg cyl (SurfaceIso.ext_apply (by rintro (x | x | x) <;> rfl))

/-- The symmetry is its own inverse. -/
theorem symmetry (S T : DecoratedSurface r) :
    cyl (.sumComm S T) ≫ cyl (.sumComm T S) = 𝟙 (of (S.sum T)) := by
  rw [cyl_comp_cyl, ← cyl_refl]
  exact congrArg cyl (SurfaceIso.ext_apply (by rintro (x | x) <;> rfl))

instance : SymmetricCategory (Cob r) where
  braiding S T := isoMk (.sumComm S T)
  braiding_naturality_right S _ _ g := union_comm (𝟙 S) g
  braiding_naturality_left f T := union_comm f (𝟙 T)
  hexagon_forward S T U := hexagon_forward S T U
  hexagon_reverse S T U := hexagon_reverse S T U
  symmetry S T := symmetry S T

/-- **The tensor product is the disjoint union.** -/
theorem hom_tensor_hom_eq_iff {M : DecoratedCobordism S T} {N : DecoratedCobordism S' T'}
    {X : DecoratedCobordism (S.sum S') (T.sum T')} :
    hom M ⊗ₘ hom N = hom X ↔ ∃ X', M.IsDisjointUnion N X' ∧ X'.IsDiffeomorphic X := by
  obtain ⟨X', hX'⟩ := M.exists_isDisjointUnion N
  constructor
  · exact fun h => ⟨X', hX', mk_eq_mk_iff.1 ((union_hom hX').symm.trans h)⟩
  · rintro ⟨Y, hY, h⟩
    exact (union_hom hY).trans (Quot.sound h)

/-- **The associator of the category** is the class of the decorated cobordisms of
`CGP.DecoratedCobordism.IsAssociator`. -/
theorem hom_eq_associator_iff {A : DecoratedCobordism ((S.sum T).sum U) (S.sum (T.sum U))} :
    hom A = (α_ (of S) (of T) (of U)).hom ↔ A.IsAssociator :=
  hom_eq_cyl_iff (g := .sumAssoc S T U)

/-- **The left unitor of the category** is the class of the decorated cobordisms of
`CGP.DecoratedCobordism.IsLeftUnitor`. -/
theorem hom_eq_leftUnitor_iff {A : DecoratedCobordism ((DecoratedSurface.empty r).sum S) S} :
    hom A = (λ_ (of S)).hom ↔ A.IsLeftUnitor :=
  hom_eq_cyl_iff (g := .emptySum S)

/-- **The right unitor of the category** is the class of the decorated cobordisms of
`CGP.DecoratedCobordism.IsRightUnitor`. -/
theorem hom_eq_rightUnitor_iff {A : DecoratedCobordism (S.sum (DecoratedSurface.empty r)) S} :
    hom A = (ρ_ (of S)).hom ↔ A.IsRightUnitor :=
  hom_eq_cyl_iff (g := .sumEmpty S)

end Checks.Cob
