import Canon.Lemmas.DerivedGeometry.DeRhamLine.Thickening
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# Classical points of the de Rham prestack of the line

A point is a commutative `k`-algebra with an element; a map is an algebra map that moves the
element by a nilpotent, so that isomorphism classes of points over `A` are the elements of the
reduction of `A`. The point `k[X]` maps to every other, and the thickenings of a point `z` form
a tower of points under both `k[X]` and `z`.
-/

noncomputable section

open CategoryTheory Polynomial Opposite

namespace DerivedGeometry.DeRhamLine

universe u

variable (k : Type u) [CommRing k]

/-- A commutative algebra with an element. -/
structure LinePoint : Type (u + 1) where
  /-- The algebra. -/
  alg : CommAlgCat.{u} k
  /-- The element. -/
  pt : alg

namespace LinePoint

variable {k}

instance (z : LinePoint k) : Algebra k[X] z.alg := (aeval z.pt).toRingHom.toAlgebra

instance (z : LinePoint k) : IsScalarTower k k[X] z.alg :=
  IsScalarTower.of_algebraMap_eq fun c => ((aeval z.pt).commutes c).symm

instance [Algebra ℚ k] (z : LinePoint k) : Algebra ℚ z.alg :=
  ((algebraMap k z.alg).comp (algebraMap ℚ k)).toAlgebra

/-- The coordinate of a point is its element. -/
theorem coord_alg (z : LinePoint k) : coord k z.alg = z.pt := aeval_X _

/-- A map of points moves the element by a nilpotent. -/
@[ext]
structure Hom (z w : LinePoint k) where
  /-- The map of algebras. -/
  toAlgHom : z.alg →ₐ[k] w.alg
  isNilpotent : IsNilpotent (toAlgHom (coord k z.alg) - coord k w.alg)

instance : Category (LinePoint k) where
  Hom := Hom
  id z := ⟨AlgHom.id k z.alg, by rw [AlgHom.id_apply, sub_self]; exact IsNilpotent.zero⟩
  comp f g := ⟨g.toAlgHom.comp f.toAlgHom, isNilpotent_comp f.isNilpotent g.isNilpotent⟩

/-- Maps of points are determined by the maps of algebras. -/
@[ext]
theorem hom_ext {z w : LinePoint k} {f g : z ⟶ w} (h : f.toAlgHom = g.toAlgHom) : f = g :=
  Hom.ext h

@[simp]
theorem comp_toAlgHom {z w v : LinePoint k} (f : z ⟶ w) (g : w ⟶ v) :
    (f ≫ g).toAlgHom = g.toAlgHom.comp f.toAlgHom := rfl

@[simp]
theorem id_toAlgHom (z : LinePoint k) : (𝟙 z : z ⟶ z).toAlgHom = AlgHom.id k z.alg := rfl

variable (k) in
/-- The tautological point of the polynomial ring. -/
def taut : LinePoint k := ⟨CommAlgCat.of k k[X], (X : k[X])⟩

/-- The map from the tautological point given by an element near that of the target. -/
def ofTaut (w : LinePoint k) (b : w.alg) (hb : IsNilpotent (b - coord k w.alg)) : taut k ⟶ w :=
  ⟨(aeval b : k[X] →ₐ[k] w.alg), by rw [coord_alg]; exact (aeval_X (R := k) b).symm ▸ hb⟩

/-- The map given by an element sends the coordinate to it. -/
theorem ofTaut_X (w : LinePoint k) (b : w.alg) (hb : IsNilpotent (b - coord k w.alg)) :
    (ofTaut w b hb).toAlgHom (X : k[X]) = b := aeval_X b

/-- Maps from the tautological point agree if they agree on the coordinate. -/
theorem taut_hom_ext {w : LinePoint k} {f g : taut k ⟶ w}
    (h : f.toAlgHom (X : k[X]) = g.toAlgHom (X : k[X])) : f = g :=
  hom_ext (Polynomial.algHom_ext h)

/-- The `m`-th thickening of a point. -/
def thickening (z : LinePoint k) (m : ℕ) : LinePoint k :=
  ⟨CommAlgCat.of k (Thickening k z.alg m),
    algebraMap z.alg (Thickening k z.alg m) (coord k z.alg) + Thickening.eps k z.alg m⟩

/-- The coordinate of a thickened point. -/
theorem coord_thickening (z : LinePoint k) (m : ℕ) :
    coord k (thickening z m).alg = coord k (Thickening k z.alg m) := rfl

/-- A point maps to each of its thickenings. -/
def toThickening (z : LinePoint k) (m : ℕ) : z ⟶ thickening z m :=
  ⟨Thickening.inclAlgHom k z.alg m, by
    rw [coord_thickening]; exact Thickening.isNilpotent_inclAlgHom⟩

/-- The tautological point maps to every thickening by the coordinate `a + e`. -/
def tautToThickening (z : LinePoint k) (m : ℕ) : taut k ⟶ thickening z m :=
  ofTaut _ (coord k (thickening z m).alg) (by rw [sub_self]; exact .zero)

/-- The projection between thickenings. -/
def thickeningMap (z : LinePoint k) {m n : ℕ} (h : n ≤ m) : thickening z m ⟶ thickening z n :=
  ⟨(Thickening.proj k z.alg h).restrictScalars k, by
    rw [coord_thickening, coord_thickening, Thickening.coord_eq, Thickening.coord_eq]
    change IsNilpotent (Thickening.proj k z.alg h _ - _)
    rw [map_add, AlgHom.commutes, Thickening.proj_eps, sub_self]
    exact IsNilpotent.zero⟩

/-- The projection fixes the coordinate. -/
theorem thickeningMap_coord (z : LinePoint k) {m n : ℕ} (h : n ≤ m) :
    (thickeningMap z h).toAlgHom (coord k (thickening z m).alg) =
      coord k (thickening z n).alg := by
  rw [coord_thickening, coord_thickening, Thickening.coord_eq, Thickening.coord_eq]
  change Thickening.proj k z.alg h _ = _
  rw [map_add, AlgHom.commutes, Thickening.proj_eps]

/-- The tautological point maps to the coordinate of the thickening. -/
theorem tautToThickening_X (z : LinePoint k) (m : ℕ) :
    (tautToThickening z m).toAlgHom (X : k[X]) = coord k (thickening z m).alg := ofTaut_X _ _ _

/-- Maps out of a thickening agree if they agree on the point and on the coordinate. -/
theorem thickening_hom_ext {z w : LinePoint k} {m : ℕ} {g g' : thickening z m ⟶ w}
    (h : toThickening z m ≫ g = toThickening z m ≫ g')
    (h' : tautToThickening z m ≫ g = tautToThickening z m ≫ g') : g = g' := by
  refine hom_ext (Thickening.algHom_ext (fun a => ?_) ?_)
  · exact AlgHom.congr_fun (congrArg Hom.toAlgHom h) a
  · exact ((congrArg g.toAlgHom (tautToThickening_X z m)).symm.trans
      (AlgHom.congr_fun (congrArg Hom.toAlgHom h') (X : k[X]))).trans
        (congrArg g'.toAlgHom (tautToThickening_X z m))

/-- The projection commutes with the maps from the point. -/
theorem toThickening_comp (z : LinePoint k) {m n : ℕ} (h : n ≤ m) :
    toThickening z m ≫ thickeningMap z h = toThickening z n :=
  hom_ext (AlgHom.ext fun a => (Thickening.proj k z.alg h).commutes a)

/-- The projection commutes with the maps from the tautological point. -/
theorem tautToThickening_comp (z : LinePoint k) {m n : ℕ} (h : n ≤ m) :
    tautToThickening z m ≫ thickeningMap z h = tautToThickening z n :=
  taut_hom_ext (((congrArg (thickeningMap z h).toAlgHom (tautToThickening_X z m)).trans
    (thickeningMap_coord z h)).trans (tautToThickening_X z n).symm)

/-- The thickenings of `z`, as points under `z` and under `k[X]`. -/
def thickeningTower (z : LinePoint k) :
    ℕᵒᵖ ⥤ StructuredArrow z (Under.forget (taut k)) where
  obj m := StructuredArrow.mk (Y := Under.mk (tautToThickening z m.unop)) (toThickening z m.unop)
  map {m n} h := StructuredArrow.homMk
    (Under.homMk (thickeningMap z h.unop.le) (tautToThickening_comp z h.unop.le))
    (toThickening_comp z h.unop.le)
  map_id m := StructuredArrow.ext _ _ (Under.UnderMorphism.ext (thickening_hom_ext
    ((toThickening_comp z le_rfl).trans (Category.comp_id _).symm)
    ((tautToThickening_comp z le_rfl).trans (Category.comp_id _).symm)))
  map_comp {m n p} f g := StructuredArrow.ext _ _ (Under.UnderMorphism.ext (thickening_hom_ext
    ((toThickening_comp z (f ≫ g).unop.le).trans (by
      change _ = toThickening z m.unop ≫ thickeningMap z f.unop.le ≫ thickeningMap z g.unop.le
      rw [← Category.assoc, toThickening_comp, toThickening_comp]))
    ((tautToThickening_comp z (f ≫ g).unop.le).trans (by
      change _ = tautToThickening z m.unop ≫ thickeningMap z f.unop.le ≫ thickeningMap z g.unop.le
      rw [← Category.assoc, tautToThickening_comp, tautToThickening_comp]))))

variable [Algebra ℚ k] {M : Type*} [AddCommGroup M] [Module k M] [Module k[X] M]
  [IsScalarTower k k[X] M] {d : Module.End k M}
  (hd : ∀ m, d ((X : k[X]) • m) = (X : k[X]) • d m + m)

/-- The transition map of the crystal along a map of points. -/
def crystalMap {z w : LinePoint k} (f : z ⟶ w) :
    TensorProduct k[X] z.alg M →ₗ[k] TensorProduct k[X] w.alg M :=
  transport hd f.toAlgHom f.isNilpotent

/-- The crystal is strictly functorial: composites. -/
theorem crystalMap_comp {z w v : LinePoint k} (f : z ⟶ w) (g : w ⟶ v) :
    crystalMap hd (f ≫ g) = crystalMap hd g ∘ₗ crystalMap hd f :=
  (transport_comp hd f.toAlgHom f.isNilpotent g.toAlgHom g.isNilpotent).symm

/-- The crystal is strictly functorial: identities. -/
theorem crystalMap_id (z : LinePoint k) : crystalMap hd (𝟙 z) = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul c m => exact transport_tmul_of_eq hd _ (AlgHom.id_apply _) c m

end LinePoint

end DerivedGeometry.DeRhamLine

end
