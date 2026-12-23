import Canon.Lemmas.ComplementaryLemmas.Quasicategory.NerveMonoids
import Canon.Lemmas.ComplementaryLemmas.Spectral.LatticeFunctors
import Canon.Lemmas.ComplementaryLemmas.Spectral.LatticePower

/-!
# The commutative monoid object underlying the lattice powers

The lattice of pointed maps `⟨n⟩ → ℤ` has rank `n`, and the lattice power of a commutative group
object `G` at it is `Gⁿ`.  A map of finite based sets multiplies the factors of `Gⁿ` in each of its
fibres.  So the commutative monoid object underlying the lattice powers of `G` is the one given by
the multiplication of `G`.

## Main definitions

* `ComplementaryLemmas.LatticePower.pointedHomIso`: this isomorphism.
-/

universe w v u

open CategoryTheory Limits Opposite AbLattice ComplementaryLemmas.NerveMonoids
open ComplementaryLemmas.LatticeFunctors (act pointedIntMapsEquiv value)
open scoped MonObj

noncomputable section

namespace ComplementaryLemmas.LatticePower

section Coordinates

/-- The coordinates on the finite based set `⟨n⟩`, a basis of the pointed maps `⟨n⟩ → ℤ`. -/
def coordinates (n : ℕ) : Module.Basis (Fin n) ℤ (pointedIntMaps.{w} n) :=
  .ofEquivFun (pointedIntMapsEquiv n).toIntLinearEquiv

/-- The `i`-th coordinate takes the value one at `i` and zero at the other points. -/
theorem pointedIntMapsEquiv_coordinates {n : ℕ} (i : Fin n) :
    pointedIntMapsEquiv n (coordinates.{w} n i) = Pi.single i 1 :=
  (congrArg _ (congrFun (Module.Basis.coe_ofEquivFun _) i)).trans (AddEquiv.apply_symm_apply _ _)

/-- The `i`-th coordinate, composed with a map of finite based sets, is the sum of the coordinates
of the points that go to `i`. -/
theorem value_act_coordinates {m n : ℕ}
    (f : (show FinBasedSet.Skel from m) ⟶ (show FinBasedSet.Skel from n)) (i : Fin n) :
    value (act f) (coordinates.{w} n i) =
      ∑ j : Fin m with f.hom.hom.toFun (some j) = some i, coordinates m j := by
  refine (pointedIntMapsEquiv m).injective (funext fun k => ?_)
  rw [map_sum, Finset.sum_apply]
  simp only [pointedIntMapsEquiv_coordinates, Pi.single_apply, Finset.sum_ite_eq, Finset.mem_filter,
    Finset.mem_univ, true_and]
  change ((coordinates n i).1 (f.hom.hom.toFun (some k))).down = _
  cases f.hom.hom.toFun (some k) with
  | none => exact congrArg ULift.down (AddMonoidHom.mem_ker.1 (coordinates n i).2)
  | some l =>
    refine (congrFun (pointedIntMapsEquiv_coordinates.{w} i) l).trans ?_
    simp [Pi.single_apply]

end Coordinates

variable {D : Type u} [Category.{v} D] [CartesianMonoidalCategory D] [BraidedCategory D] (G : D)

/-- A map of finite based sets multiplies the factors in each of its fibres. -/
theorem powers_map_π [MonObj G] [IsCommMonObj G] {m n : ℕ}
    (f : (show FinBasedSet.Skel from m) ⟶ (show FinBasedSet.Skel from n)) (i : Fin n) :
    (powers G).map f ≫ Pi.π (fun _ : Fin n => G) i =
      ∏ j : Fin m with f.hom.hom.toFun (some j) = some i, Pi.π (fun _ : Fin m => G) j :=
  Pi.lift_π _ _

variable [GrpObj G] [IsCommMonObj G]

/-- The points of the lattice power at the pointed maps `⟨n⟩ → ℤ` are the points of `Gⁿ`. -/
def pointsEquiv (n : ℕ) (T : D) :
    (T ⟶ (functor.{w} G).obj (LatticeFunctors.power n)) ≃ (T ⟶ ∏ᶜ fun _ : Fin n => G) :=
  ((points G T (LatticeFunctors.power n).unop).trans
    ((addMonoidHomLequivInt ℤ).toEquiv.trans ((coordinates.{w} n).constr ℤ).symm.toEquiv)).trans
      { toFun a := Pi.lift fun i => (a i).toMul
        invFun t i := .ofMul (t ≫ Pi.π _ i)
        left_inv _ := funext fun i => Pi.lift_π _ i
        right_inv _ := Pi.hom_ext _ _ fun i => Pi.lift_π _ i }

variable {G}

/-- The components of the point of `Gⁿ` are the values at the coordinates. -/
theorem pointsEquiv_comp_π {n : ℕ} {T : D}
    (x : T ⟶ (functor.{w} G).obj (LatticeFunctors.power n)) (i : Fin n) :
    pointsEquiv G n T x ≫ Pi.π _ i = (points G T _ x (coordinates n i)).toMul :=
  Pi.lift_π _ i

/-- The points of the powers are compatible with the maps of test objects. -/
theorem pointsEquiv_comp {n : ℕ} {S T : D} (g : S ⟶ T)
    (x : T ⟶ (functor.{w} G).obj (LatticeFunctors.power n)) :
    pointsEquiv G n S (g ≫ x) = g ≫ pointsEquiv G n T x :=
  Pi.hom_ext _ _ fun i => (pointsEquiv_comp_π _ i).trans <|
    (congrArg (fun φ => (φ (coordinates n i)).toMul) (points_comp g x)).trans
      ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) (pointsEquiv_comp_π x i))).symm

/-- The points of the powers are compatible with the maps of finite based sets. -/
theorem pointsEquiv_comp_map {m n : ℕ}
    (f : (show FinBasedSet.Skel from m) ⟶ (show FinBasedSet.Skel from n)) {T : D}
    (x : T ⟶ (functor.{w} G).obj (LatticeFunctors.power m)) :
    pointsEquiv G n T (x ≫ (functor G).map (act f)) = pointsEquiv G m T x ≫ (powers G).map f := by
  refine Pi.hom_ext _ _ fun i => (pointsEquiv_comp_π _ i).trans ?_
  refine (congrArg (fun φ => (φ (coordinates n i)).toMul) (points_comp_map x (act f))).trans ?_
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (pointsEquiv G m T x ≫ ·)
    (powers_map_π G f i)).trans (comp_prod G _ _ _))).symm
  refine (congrArg (fun e => (points G T _ x e).toMul) (value_act_coordinates f i)).trans ?_
  refine (congrArg Additive.toMul (map_sum (points G T _ x) _ _)).trans ((toMul_sum _ _).trans ?_)
  exact Finset.prod_congr rfl fun j _ => (pointsEquiv_comp_π x j).symm

variable (G)

/-- **The commutative monoid object underlying the lattice powers of `G`** is `⟨n⟩ ↦ Gⁿ`. -/
def pointedHomIso : pointedHom.{w} ⋙ functor G ≅ AsSmall.down ⋙ powers G :=
  Functor.fullyFaithfulCancelRight yoneda <|
    NatIso.ofComponents (fun n => NatIso.ofComponents
      (fun T => (pointsEquiv G (ULift.down n) T.unop).toIso) fun g => by
        ext x
        exact pointsEquiv_comp g.unop x) fun f => by
      ext T x
      exact pointsEquiv_comp_map (AsSmall.down.map f) x

end ComplementaryLemmas.LatticePower
