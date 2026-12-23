import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Points
import Canon.Lemmas.InfinityCat.CoreflectiveAnodyne
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# The principal parts are initial among the points under two points

A point under both `z` and the universal point has an order: the least `n` such that the ideal of
the differences of the two images of `R` has vanishing `n + 1`-st power.  The thickening
`A ⊗_R Pⁿ` has a map to it, unique, exactly for the `n` from this order on.  So the thickenings
whose order is their index form a coreflective tower among these points, and its nerve is left
anodyne: sections of left fibrations over the points under both are sections over the tower.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.ClassicalPoint.thickening`;
* `DerivedGeometry.SmoothCrystals.ClassicalPoint.leftAnodyne_smallTower`.
-/

noncomputable section

universe u

open CategoryTheory Opposite TensorProduct

namespace DerivedGeometry.SmoothCrystals.ClassicalPoint

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] (z : ClassicalPoint k R)

/-- The thickening of a point: its algebra tensored with the principal parts, at the second
point. -/
def thickening (n : ℕ) : ClassicalPoint k R :=
  ⟨CommAlgCat.of k (z.alg ⊗[R] PrincipalParts k R n), PrincipalParts.secondPoint z.alg n⟩

/-- The inclusion of the algebra of the point. -/
def inclusion (n : ℕ) : z.alg →ₐ[k] z.alg ⊗[R] PrincipalParts k R n :=
  (Algebra.TensorProduct.includeLeft : z.alg →ₐ[z.alg] _).restrictScalars k

/-- The differences of the two points of a thickening generate an ideal with vanishing power. -/
theorem span_thickening_pow (n : ℕ) :
    Ideal.span (Set.range fun r => PrincipalParts.secondPoint z.alg n r -
      inclusion z n (z.pt r)) ^ (n + 1) = ⊥ := by
  let φ : PrincipalParts k R n →ₐ[R] z.alg ⊗[R] PrincipalParts k R n :=
    Algebra.TensorProduct.includeRight
  have e : ∀ r, PrincipalParts.secondPoint z.alg n r - inclusion z n (z.pt r) =
      φ (PrincipalParts.incl k R n r - algebraMap R _ r) := fun r => by
    rw [map_sub, AlgHom.commutes]
    rfl
  simp only [e]
  rw [show Set.range (fun r => φ (PrincipalParts.incl k R n r - algebraMap R _ r)) =
    φ '' Set.range (fun r => PrincipalParts.incl k R n r - algebraMap R _ r) from
      (Set.range_comp _ _), ← Ideal.map_span, ← Ideal.map_pow,
    PrincipalParts.span_incl_sub_pow, Ideal.map_bot]

/-- A point maps to its thickenings. -/
def toThickening (n : ℕ) : z ⟶ z.thickening n :=
  ⟨inclusion z n, fun r => by
    have h : PrincipalParts.secondPoint z.alg n r - inclusion z n (z.pt r) ∈
        Ideal.span (Set.range fun r => PrincipalParts.secondPoint z.alg n r -
          inclusion z n (z.pt r)) := Ideal.subset_span ⟨r, rfl⟩
    have h' := Ideal.pow_mem_pow h (n + 1)
    rw [span_thickening_pow, Ideal.mem_bot] at h'
    exact (neg_sub (PrincipalParts.secondPoint z.alg n r) (inclusion z n (z.pt r))) ▸
      (IsNilpotent.neg ⟨n + 1, h'⟩)⟩

/-- The universal point maps to every point at its algebra map. -/
def fromUniversal (w : ClassicalPoint k R) : universal k R ⟶ w :=
  ⟨w.pt, fun r => by simp⟩

variable {z}

/-- Maps out of a thickening agree if they agree on both points. -/
theorem thickening_hom_ext {w : ClassicalPoint k R} {n : ℕ} {g g' : z.thickening n ⟶ w}
    (h : z.toThickening n ≫ g = z.toThickening n ≫ g')
    (h' : fromUniversal (z.thickening n) ≫ g = fromUniversal (z.thickening n) ≫ g') : g = g' := by
  have h₁ : ∀ a, g.toAlgHom (inclusion z n a) = g'.toAlgHom (inclusion z n a) :=
    fun a => AlgHom.congr_fun (congrArg Hom.toAlgHom h) a
  have h₂ : ∀ r, g.toAlgHom (PrincipalParts.secondPoint z.alg n r) =
      g'.toAlgHom (PrincipalParts.secondPoint z.alg n r) :=
    fun r => AlgHom.congr_fun (congrArg Hom.toAlgHom h') r
  let φ : PrincipalParts k R n →ₐ[k] z.alg ⊗[R] PrincipalParts k R n :=
    (Algebra.TensorProduct.includeRight :
      PrincipalParts k R n →ₐ[R] z.alg ⊗[R] PrincipalParts k R n).restrictScalars k
  have h₃ : g.toAlgHom.comp φ = g'.toAlgHom.comp φ := PrincipalParts.algHom_ext (fun r => by
      have e : φ (algebraMap R _ r) = inclusion z n (z.pt r) :=
        ((Algebra.TensorProduct.includeRight :
          PrincipalParts k R n →ₐ[R] z.alg ⊗[R] PrincipalParts k R n).commutes r)
      change g.toAlgHom (φ _) = g'.toAlgHom (φ _)
      rw [e]
      exact h₁ _) h₂
  refine hom_ext (AlgHom.ext fun x => ?_)
  let G : z.alg ⊗[R] PrincipalParts k R n →ₐ[k] w.alg := g.toAlgHom
  let G' : z.alg ⊗[R] PrincipalParts k R n →ₐ[k] w.alg := g'.toAlgHom
  change G x = G' x
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul a q =>
    have e : a ⊗ₜ[R] q = inclusion z n a * φ q :=
      ((Algebra.TensorProduct.tmul_mul_tmul a 1 1 q).trans (by rw [mul_one, one_mul])).symm
    rw [e]
    exact (map_mul G _ _).trans ((congrArg₂ (· * ·) (h₁ a)
      (AlgHom.congr_fun h₃ q)).trans (map_mul G' _ _).symm)
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The map from the point of a point under both. -/
abbrev pointLeg (W : StructuredArrow z (Under.forget (universal k R))) : z ⟶ W.right.right :=
  W.hom

/-- The map from the universal point of a point under both. -/
abbrev universalLeg (W : StructuredArrow z (Under.forget (universal k R))) :
    universal k R ⟶ W.right.right :=
  W.right.hom

variable (z)

/-- The ideal of the differences of the two images of `R` in a point under both. -/
def differenceIdeal (W : StructuredArrow z (Under.forget (universal k R))) :
    Ideal W.right.right.alg :=
  Ideal.span (Set.range fun r => (universalLeg W).toAlgHom r - (pointLeg W).toAlgHom (z.pt r))

/-- Maps of points under both carry differences to differences. -/
theorem map_differenceIdeal {W W' : StructuredArrow z (Under.forget (universal k R))}
    (g : W ⟶ W') :
    (z.differenceIdeal W).map g.right.right.toAlgHom = z.differenceIdeal W' := by
  rw [differenceIdeal, Ideal.map_span, ← Set.range_comp]
  refine congrArg Ideal.span (congrArg Set.range (funext fun r => ?_))
  exact (map_sub g.right.right.toAlgHom _ _).trans (congrArg₂ (· - ·)
    (AlgHom.congr_fun (congrArg Hom.toAlgHom (Under.w g.right)) r)
    (AlgHom.congr_fun (congrArg Hom.toAlgHom (StructuredArrow.w g)) (z.pt r)))

/-- The thickening under both points. -/
abbrev towerObj (n : ℕ) : StructuredArrow z (Under.forget (universal k R)) :=
  StructuredArrow.mk (Y := Under.mk (fromUniversal (z.thickening n))) (z.toThickening n)

/-- Two maps out of a thickening under both agree. -/
theorem tower_hom_ext {n : ℕ} {W : StructuredArrow z (Under.forget (universal k R))}
    (p q : z.towerObj n ⟶ W) : p = q :=
  StructuredArrow.ext _ _ (Under.UnderMorphism.ext (thickening_hom_ext
    ((StructuredArrow.w p).trans (StructuredArrow.w q).symm)
    ((Under.w p.right).trans (Under.w q.right).symm)))

/-- A thickening maps to a point under both as soon as the power of its index vanishes there. -/
theorem exists_fromTower (W : StructuredArrow z (Under.forget (universal k R))) {n : ℕ}
    (h : z.differenceIdeal W ^ (n + 1) = ⊥) : Nonempty (z.towerObj n ⟶ W) := by
  let w : ClassicalPoint k R := W.right.right
  let f : z ⟶ w := pointLeg W
  let p : universal k R ⟶ w := universalLeg W
  let := f.toAlgHom.toRingHom.toAlgebra
  let := (f.toAlgHom.comp z.pt).toRingHom.toAlgebra
  have : IsScalarTower R z.alg w.alg := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k R w.alg :=
    IsScalarTower.of_algebraMap_eq fun c => ((f.toAlgHom.comp z.pt).commutes c).symm
  have : IsScalarTower k z.alg w.alg :=
    IsScalarTower.of_algebraMap_eq fun c => (f.toAlgHom.commutes c).symm
  let g₀ := PrincipalParts.liftPoint (A := z.alg) p.toAlgHom h
  let g : z.thickening n ⟶ w := ⟨g₀.restrictScalars k, fun r =>
    (PrincipalParts.liftPoint_secondPoint (A := z.alg) p.toAlgHom h r).symm ▸ p.isNilpotent r⟩
  exact ⟨StructuredArrow.homMk (Under.homMk g
      (hom_ext (AlgHom.ext (PrincipalParts.liftPoint_secondPoint (A := z.alg) p.toAlgHom h))))
    (hom_ext (AlgHom.ext g₀.commutes))⟩

/-- The power after the index vanishes on a thickening. -/
theorem pow_towerObj (n : ℕ) : z.differenceIdeal (z.towerObj n) ^ (n + 1) = ⊥ :=
  z.span_thickening_pow n

variable [Algebra.FiniteType k R]

/-- The ideal of the differences has a vanishing power. -/
theorem exists_pow_differenceIdeal (W : StructuredArrow z (Under.forget (universal k R))) :
    ∃ n : ℕ, z.differenceIdeal W ^ (n + 1) = ⊥ :=
  exists_pow_span_sub_eq_bot ((pointLeg W).toAlgHom.comp z.pt) (universalLeg W).toAlgHom fun r =>
    mem_nilradical.2 (by
      have h := (Commute.all _ _).isNilpotent_sub ((universalLeg W).isNilpotent r)
        ((pointLeg W).isNilpotent r)
      rwa [sub_sub_sub_cancel_right] at h)

open Classical in
/-- The order of a point under both. -/
def order (W : StructuredArrow z (Under.forget (universal k R))) : ℕ :=
  Nat.find (z.exists_pow_differenceIdeal W)

/-- The power after the order vanishes. -/
theorem pow_order (W : StructuredArrow z (Under.forget (universal k R))) :
    z.differenceIdeal W ^ (z.order W + 1) = ⊥ := by
  classical exact Nat.find_spec (z.exists_pow_differenceIdeal W)

/-- The order bounds from below the vanishing powers. -/
theorem order_le_of_pow {W : StructuredArrow z (Under.forget (universal k R))} {n : ℕ}
    (h : z.differenceIdeal W ^ (n + 1) = ⊥) : z.order W ≤ n := by
  classical exact Nat.find_min' _ h

/-- The order can only drop. -/
theorem order_le {W W' : StructuredArrow z (Under.forget (universal k R))} (g : W ⟶ W') :
    z.order W' ≤ z.order W :=
  z.order_le_of_pow (by
    rw [← z.map_differenceIdeal g, ← Ideal.map_pow, z.pow_order, Ideal.map_bot])

/-- The indices that are the orders of their thickenings. -/
abbrev Index : Type := {n : ℕ // z.order (z.towerObj n) = n}

/-- An order is the order of its thickening. -/
theorem order_towerObj_order (W : StructuredArrow z (Under.forget (universal k R))) :
    z.order (z.towerObj (z.order W)) = z.order W :=
  le_antisymm (z.order_le_of_pow (z.pow_towerObj _))
    (z.order_le (z.exists_fromTower W (z.pow_order W)).some)

/-- The tower. -/
def tower : z.Indexᵒᵖ ⥤ StructuredArrow z (Under.forget (universal k R)) where
  obj n := z.towerObj n.unop.1
  map {m n} h := (z.exists_fromTower (n := m.unop.1) (z.towerObj n.unop.1) (eq_bot_iff.2
    ((Ideal.pow_le_pow_right (Nat.succ_le_succ (leOfHom h.unop : n.unop.1 ≤ m.unop.1))).trans
      (z.pow_towerObj n.unop.1).le))).some
  map_id _ := z.tower_hom_ext _ _
  map_comp _ _ := z.tower_hom_ext _ _

/-- The tower, with indices and arrows in the universe of the points. -/
def smallTower : AsSmall.{u + 1, 0, 0} z.Indexᵒᵖ ⥤
    AsSmall.{u + 1} (StructuredArrow z (Under.forget (universal k R))) :=
  AsSmall.down ⋙ z.tower ⋙ AsSmall.up

/-- The coreflection onto the tower. -/
def towerIndex : AsSmall.{u + 1} (StructuredArrow z (Under.forget (universal k R))) ⥤
    AsSmall.{u + 1, 0, 0} z.Indexᵒᵖ :=
  AsSmall.down ⋙
    { obj := fun W => op ⟨z.order W, z.order_towerObj_order W⟩
      map := fun g => (homOfLE (show (⟨z.order _, _⟩ : z.Index) ≤ ⟨z.order _, _⟩ from
        z.order_le g)).op } ⋙ AsSmall.up

/-- The tower retracts onto its indices. -/
theorem smallTower_comp_towerIndex : z.smallTower ⋙ z.towerIndex = 𝟭 _ :=
  CategoryTheory.Functor.ext
    (fun n => congrArg (AsSmall.up.{0, 0, u + 1} (C := z.Indexᵒᵖ)).obj
      (congrArg op (Subtype.ext (AsSmall.down.obj n).unop.2)))
    fun _ _ _ => ULift.ext _ _ (Subsingleton.elim _ _)

/-- The map from the thickening of the order. -/
def towerCounit : z.towerIndex ⋙ z.smallTower ⟶ 𝟭 _ where
  app W := AsSmall.up.map (z.exists_fromTower (AsSmall.down.obj W) (z.pow_order _)).some
  naturality _ _ _ := ULift.ext _ _ (z.tower_hom_ext _ _)

/-- **Initiality.** The tower of principal parts is left anodyne among the points under both. -/
theorem leftAnodyne_smallTower : SSet.leftAnodyne (nerveMap z.smallTower) :=
  InfinityCat.leftAnodyne_nerveMap_of_coreflection z.smallTower_comp_towerIndex z.towerCounit
    fun _ => ULift.ext _ _ (z.tower_hom_ext _ _)

end DerivedGeometry.SmoothCrystals.ClassicalPoint
