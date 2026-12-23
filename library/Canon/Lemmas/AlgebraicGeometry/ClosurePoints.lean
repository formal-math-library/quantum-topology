import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Group laws on the points over the algebraic closure

Morphisms from a geometrically reduced scheme of finite type over a field `k` to a separated one
are determined by their values on the points over an algebraic closure of `k`.  So morphisms that
give those points the structure of a group give a group scheme.

## Main results

* `AlgebraicGeometry.hom_ext_of_algebraicClosure`.
* `AlgebraicGeometry.exists_grpObj_of_points`.
* `AlgebraicGeometry.exists_grpObj_of_isAlgClosed`: the case of an algebraically closed field.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X Y : Over (Spec (.of k))}

variable (k) in
/-- The spectrum of the algebraic closure of `k`, as a `k`-scheme. -/
noncomputable abbrev closurePoint : Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))

/-- Morphisms that agree on the points over the algebraic closure are equal. -/
theorem hom_ext_of_algebraicClosure [LocallyOfFiniteType X.hom] [GeometricallyReduced X.hom]
    [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom] {f g : X ⟶ Y}
    (h : ∀ x : closurePoint k ⟶ X, x ≫ f = x ≫ g) : f = g := by
  let b := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
  let F := Over.pullback b
  have : LocallyOfFiniteType (F.obj X).hom := by dsimp [F]; infer_instance
  have : LocallyOfFiniteType (F.obj Y).hom := by dsimp [F]; infer_instance
  have : IsSeparated (F.obj Y).hom := by dsimp [F]; infer_instance
  have : IsReduced (F.obj X).left := by dsimp [F]; infer_instance
  have : LocallyOfFiniteType ((F.map f).left ≫ (F.obj Y).hom) := by rwa [Over.w]
  refine F.map_injective (Over.OverMorphism.ext ?_)
  refine ext_of_apply_eq (F.obj Y).hom Set.univ isClosed_univ.isLocallyClosed dense_univ
    (fun x _ hx => ?_) ((Over.w _).trans (Over.w _).symm)
  let p := pointOfClosedPoint (F.obj X).hom x hx
  have hp : p ≫ pullback.snd X.hom b = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  let q : closurePoint k ⟶ X := Over.homMk (p ≫ pullback.fst X.hom b) (by
    rw [Category.assoc, pullback.condition, reassoc_of% hp]; rfl)
  have hfst (r : X ⟶ Y) : (F.map r).left ≫ pullback.fst Y.hom b = pullback.fst X.hom b ≫ r.left :=
    pullback.lift_fst _ _ _
  have hsnd (r : X ⟶ Y) : (F.map r).left ≫ pullback.snd Y.hom b = pullback.snd X.hom b :=
    pullback.lift_snd _ _ _
  have hq : p ≫ (F.map f).left = p ≫ (F.map g).left := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, hfst, hfst, ← Category.assoc, ← Category.assoc]
      exact congrArg (fun r => r.left) (h q)
    · rw [Category.assoc, Category.assoc, hsnd, hsnd]
  rw [← pointOfClosedPoint_apply (F.obj X).hom x hx (IsLocalRing.closedPoint (AlgebraicClosure k))]
  exact congrArg (fun r => r (IsLocalRing.closedPoint (AlgebraicClosure k))) hq

/-- A product of geometrically reduced schemes of finite type over a field is geometrically
reduced. -/
theorem geometricallyReduced_tensorObj [LocallyOfFiniteType X.hom] [GeometricallyReduced X.hom]
    [GeometricallyReduced Y.hom] : GeometricallyReduced (X ⊗ Y).hom := by
  refine ⟨fun K _ y Z s t h => ?_⟩
  have : IsLocallyNoetherian (pullback X.hom y) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd X.hom y)
  let c := pullback.fst X.hom y ≫ X.hom
  let q : pullback c Y.hom ⟶ (X ⊗ Y).left :=
    pullback.lift (pullback.fst c Y.hom ≫ pullback.fst X.hom y) (pullback.snd c Y.hom)
      ((Category.assoc _ _ _).trans pullback.condition)
  have hq : IsPullback q (pullback.fst c Y.hom) (pullback.fst X.hom Y.hom) (pullback.fst X.hom y) :=
    IsPullback.of_right (by rw [pullback.lift_snd]; exact (IsPullback.of_hasPullback c Y.hom).flip)
      (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback X.hom Y.hom).flip
  have := hq.paste_vert (IsPullback.of_hasPullback X.hom y)
  exact isReduced_of_isOpenImmersion (h.isoIsPullback _ _ this).hom

/-- **Morphisms that make the points over the algebraic closure a group make a group scheme.** -/
theorem exists_grpObj_of_points [LocallyOfFiniteType X.hom] [GeometricallyReduced X.hom]
    [IsSeparated X.hom] (m : X ⊗ X ⟶ X) (i : X ⟶ X) (e : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (G : Group (closurePoint k ⟶ X)) (hm : ∀ x y, lift x y ≫ m = G.mul x y)
    (hi : ∀ x, x ≫ i = G.inv x) (he : toUnit _ ≫ e = G.one) :
    ∃ G : GrpObj X, G.mul = m ∧ G.inv = i ∧ G.one = e := by
  have : LocallyOfFiniteType (X ⊗ X).hom := by dsimp; infer_instance
  have : LocallyOfFiniteType ((X ⊗ X) ⊗ X).hom := by dsimp; infer_instance
  have : GeometricallyReduced (X ⊗ X).hom := geometricallyReduced_tensorObj
  have : GeometricallyReduced ((X ⊗ X) ⊗ X).hom := geometricallyReduced_tensorObj
  have hl (x : closurePoint k ⟶ X) : lift (toUnit _ ≫ e) x ≫ m = x := by
    rw [hm, he]; exact G.one_mul x
  have hr (x : closurePoint k ⟶ X) : lift x (toUnit _ ≫ e) ≫ m = x := by
    rw [hm, he]; exact G.mul_one x
  have ha (x y z : closurePoint k ⟶ X) :
      lift (lift x y ≫ m) z ≫ m = lift x (lift y z ≫ m) ≫ m := by
    rw [hm, hm, hm, hm]; exact G.mul_assoc x y z
  have hl' (x : closurePoint k ⟶ X) : lift (x ≫ i) x ≫ m = toUnit _ ≫ e := by
    rw [hm, hi, he]; exact G.inv_mul_cancel x
  have hr' (x : closurePoint k ⟶ X) : lift x (x ≫ i) ≫ m = toUnit _ ≫ e := by
    rw [hm, hi, he]; exact @mul_inv_cancel _ G x
  let H : GrpObj X :=
    { mul := m
      inv := i
      one := e
      one_mul := by
        rw [← cancel_epi (λ_ X).inv]
        refine hom_ext_of_algebraicClosure fun x => ?_
        have hx : x ≫ (λ_ X).inv = lift (toUnit _) x := by
          rw [← cancel_mono (λ_ X).hom, Category.assoc, Iso.inv_hom_id, lift_leftUnitor_hom,
            Category.comp_id]
        rw [Iso.inv_hom_id, Category.comp_id, reassoc_of% hx, ← Category.assoc, lift_whiskerRight,
          hl]
      mul_one := by
        rw [← cancel_epi (ρ_ X).inv]
        refine hom_ext_of_algebraicClosure fun x => ?_
        have hx : x ≫ (ρ_ X).inv = lift x (toUnit _) := by
          rw [← cancel_mono (ρ_ X).hom, Category.assoc, Iso.inv_hom_id, lift_rightUnitor_hom,
            Category.comp_id]
        rw [Iso.inv_hom_id, Category.comp_id, reassoc_of% hx, ← Category.assoc, lift_whiskerLeft,
          hr]
      mul_assoc := by
        refine hom_ext_of_algebraicClosure fun x => ?_
        obtain ⟨y, z, rfl⟩ : ∃ y z, x = lift y z := ⟨_, _, (lift_comp_fst_snd x).symm⟩
        obtain ⟨y, w, rfl⟩ : ∃ w w', y = lift w w' := ⟨_, _, (lift_comp_fst_snd y).symm⟩
        rw [← Category.assoc, lift_whiskerRight, ← Category.assoc, lift_lift_associator_hom,
          ← Category.assoc, lift_whiskerLeft, ha]
      left_inv := by
        refine hom_ext_of_algebraicClosure fun x => ?_
        rw [← Category.assoc, comp_lift, Category.comp_id, hl', ← Category.assoc, comp_toUnit]
      right_inv := by
        refine hom_ext_of_algebraicClosure fun x => ?_
        rw [← Category.assoc, comp_lift, Category.comp_id, hr', ← Category.assoc, comp_toUnit] }
  exact ⟨H, rfl, rfl, rfl⟩

/-- The spectrum of the algebraic closure of an algebraically closed field is the base. -/
noncomputable def closurePointIso [IsAlgClosed k] : closurePoint k ≅ 𝟙_ (Over (Spec (.of k))) :=
  have : IsIso (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 IsAlgClosed.algebraMap_bijective_of_isIntegral
  Over.isoMk (asIso (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))))
    (Category.comp_id _)

/-- **Morphisms that make the rational points a group make a group scheme**, over an algebraically
closed field. -/
theorem exists_grpObj_of_isAlgClosed [IsAlgClosed k] [LocallyOfFiniteType X.hom]
    [GeometricallyReduced X.hom] [IsSeparated X.hom] (m : X ⊗ X ⟶ X) (i : X ⟶ X)
    (G : Group (𝟙_ _ ⟶ X)) (hm : ∀ x y : 𝟙_ _ ⟶ X, x * y = lift x y ≫ m)
    (hi : ∀ x : 𝟙_ _ ⟶ X, x⁻¹ = x ≫ i) : ∃ G : GrpObj X, G.mul = m ∧ G.inv = i := by
  let e : closurePoint k ≅ 𝟙_ _ := closurePointIso
  obtain ⟨H, hm', hi', -⟩ := exists_grpObj_of_points m i 1 (e.homFromEquiv (Z := X)).group
    (fun x y => by
      change _ = e.hom ≫ ((e.inv ≫ x) * (e.inv ≫ y))
      rw [hm, ← comp_lift_assoc, e.hom_inv_id_assoc])
    (fun x => by
      change _ = e.hom ≫ (e.inv ≫ x)⁻¹
      rw [hi, Category.assoc, e.hom_inv_id_assoc])
    (congrArg (· ≫ 1) (toUnit_unique _ e.hom))
  exact ⟨H, hm', hi'⟩

end AlgebraicGeometry
