import Canon.Lemmas.DerivedGeometry.DeRhamLine.PointCategory
import Canon.Lemmas.InfinityCat.CoreflectiveAnodyne
import Mathlib.CategoryTheory.Category.ULift

/-!
# The thickenings are initial in the homotopical sense

Over a nontrivial algebra a map out of the `m`-th thickening exists for exactly the `m` from the
order of nilpotency of the displacement on, and is unique. So the tower of thickenings of a point
is coreflective among the points under it and under `k[X]`, and the nerve of the tower is left
anodyne: sections of a left fibration over these points are sections over the tower.
-/

noncomputable section

open CategoryTheory Polynomial Opposite

namespace DerivedGeometry.DeRhamLine.LinePoint

universe u

variable {k : Type u} [CommRing k] (z : LinePoint k)

/-- The difference of the coordinates carried by a map from `k[X]` and a map from `z`. -/
def displacementOf {w : LinePoint k} (p : taut k ⟶ w) (f : z ⟶ w) : w.alg :=
  p.toAlgHom (X : k[X]) - f.toAlgHom (coord k z.alg)

/-- The displacement between the two images of the coordinate. -/
abbrev displacement (W : StructuredArrow z (Under.forget (taut k))) : W.right.right.alg :=
  displacementOf z W.right.hom W.hom

/-- The difference of coordinates carried by two maps of points is nilpotent. -/
theorem isNilpotent_displacementOf {w : LinePoint k} (p : taut k ⟶ w) (f : z ⟶ w) :
    IsNilpotent (displacementOf z p f) := by
  have hb := p.isNilpotent
  erw [coord_alg (taut k)] at hb
  rw [displacementOf, ← sub_sub_sub_cancel_right _ _ (coord k w.alg)]
  exact (Commute.all _ _).isNilpotent_sub hb f.isNilpotent

/-- The displacement is nilpotent. -/
theorem isNilpotent_displacement (W : StructuredArrow z (Under.forget (taut k))) :
    IsNilpotent (displacement z W) :=
  isNilpotent_displacementOf z W.right.hom W.hom

/-- The order of nilpotency of the displacement. -/
def order (W : StructuredArrow z (Under.forget (taut k))) : ℕ :=
  nilpotencyClass (displacement z W)

/-- Maps of points under both carry displacements to displacements. -/
theorem map_displacement {W W' : StructuredArrow z (Under.forget (taut k))} (g : W ⟶ W') :
    g.right.right.toAlgHom (displacement z W) = displacement z W' := by
  have h₁ := AlgHom.congr_fun (congrArg Hom.toAlgHom (Under.w g.right)) (X : k[X])
  have h₂ := AlgHom.congr_fun (congrArg Hom.toAlgHom (StructuredArrow.w g)) (coord k z.alg)
  exact (map_sub g.right.right.toAlgHom _ _).trans (congrArg₂ (· - ·) h₁ h₂)

/-- The order can only drop. -/
theorem order_le {W W' : StructuredArrow z (Under.forget (taut k))} (g : W ⟶ W') :
    order z W' ≤ order z W :=
  Nat.sInf_le (show displacement z W' ^ order z W = 0 by
    rw [← map_displacement z g]
    exact (map_pow _ _ _).symm.trans ((congrArg _
      (pow_nilpotencyClass (isNilpotent_displacement z W))).trans (map_zero _)))

/-- The displacement of a thickening is `e`. -/
theorem displacement_tower (n : ℕᵒᵖ) :
    displacement z ((thickeningTower z).obj n) = Thickening.eps k z.alg n.unop := by
  refine (congrArg (· - (toThickening z n.unop).toAlgHom (coord k z.alg))
    (tautToThickening_X z n.unop)).trans ?_
  change coord k (Thickening k z.alg n.unop) - algebraMap z.alg _ (coord k z.alg) = _
  rw [Thickening.coord_eq, add_sub_cancel_left]

/-- The order of the `n`-th thickening is `n`. -/
theorem order_tower [Nontrivial z.alg] (n : ℕᵒᵖ) :
    order z ((thickeningTower z).obj n) = n.unop := by
  rw [order, displacement_tower]
  refine le_antisymm (Nat.sInf_le Thickening.eps_pow) (le_csInf ⟨_, Thickening.eps_pow⟩ ?_)
  intro m hm
  by_contra hlt
  have h := congrArg (Thickening.coeff k z.alg n.unop m) hm
  exact one_ne_zero (((Thickening.coeff_eps_pow (not_le.1 hlt) m).trans (if_pos rfl)).symm.trans
    (h.trans (LinearMap.map_zero _)))

/-- Two maps out of a thickening under both agree. -/
theorem tower_hom_ext {n : ℕᵒᵖ} {W : StructuredArrow z (Under.forget (taut k))}
    (p q : (thickeningTower z).obj n ⟶ W) : p = q :=
  StructuredArrow.ext _ _ (Under.UnderMorphism.ext (thickening_hom_ext
    ((StructuredArrow.w p).trans (StructuredArrow.w q).symm)
    ((Under.w p.right).trans (Under.w q.right).symm)))

/-- A point under both receives a map from the thickening of the order of its displacement. -/
theorem exists_fromTower (W : StructuredArrow z (Under.forget (taut k))) :
    Nonempty ((thickeningTower z).obj (op (order z W)) ⟶ W) := by
  obtain ⟨g₀, ⟨h₀, h₁⟩, -⟩ := Thickening.existsUnique_lift W.hom.toAlgHom
    (W.right.hom.toAlgHom (X : k[X])) (pow_nilpotencyClass (isNilpotent_displacement z W))
  have hb := W.right.hom.isNilpotent
  erw [coord_alg (taut k)] at hb
  let g : thickening z (order z W) ⟶ W.right.right := ⟨g₀, h₁.symm ▸ hb⟩
  exact ⟨StructuredArrow.homMk
    (Under.homMk g (taut_hom_ext ((congrArg g₀ (tautToThickening_X z _)).trans h₁)))
    (hom_ext h₀)⟩

/-- The tower, with indices and arrows in the universe of the points. -/
def smallTower : AsSmall.{u + 1, 0, 0} ℕᵒᵖ ⥤ AsSmall.{u + 1} (StructuredArrow z (Under.forget (taut k))) :=
  AsSmall.down ⋙ thickeningTower z ⋙ AsSmall.up

/-- The coreflection onto the tower. -/
def towerIndex :
    AsSmall.{u + 1} (StructuredArrow z (Under.forget (taut k))) ⥤ AsSmall.{u + 1, 0, 0} ℕᵒᵖ :=
  AsSmall.down ⋙
    { obj := fun W => op (order z W)
      map := fun g => (homOfLE (order_le z g)).op } ⋙ AsSmall.up

/-- The tower retracts onto its indices. -/
theorem smallTower_comp_towerIndex [Nontrivial z.alg] : smallTower z ⋙ towerIndex z = 𝟭 _ :=
  CategoryTheory.Functor.ext
    (fun n => congrArg (AsSmall.up.{0, 0, u + 1} (C := ℕᵒᵖ)).obj
      (congrArg op (order_tower z (AsSmall.down.obj n))))
    fun _ _ _ => ULift.ext _ _ (Subsingleton.elim _ _)

/-- The map from the thickening of the order. -/
def towerCounit : towerIndex z ⋙ smallTower z ⟶ 𝟭 _ where
  app W := AsSmall.up.map (exists_fromTower z (AsSmall.down.obj W)).some
  naturality _ _ _ := ULift.ext _ _ (tower_hom_ext z _ _)

/-- **Initiality.** Over a nontrivial algebra the tower of thickenings is left anodyne among the
points under both. -/
theorem leftAnodyne_smallTower [Nontrivial z.alg] :
    SSet.leftAnodyne (nerveMap (smallTower z)) :=
  InfinityCat.leftAnodyne_nerveMap_of_coreflection (smallTower_comp_towerIndex z) (towerCounit z)
    fun _ => ULift.ext _ _ (tower_hom_ext z _ _)

end DerivedGeometry.DeRhamLine.LinePoint

end
