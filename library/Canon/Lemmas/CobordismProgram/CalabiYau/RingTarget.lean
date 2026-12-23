import Canon.Lemmas.CobordismProgram.TwoObjectsLevels
import Canon.Lemmas.HigherCat.BarComplete
import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Canon.Lemmas.HigherCat.HoArrow
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Units.Basic

/-!
# The 2-category of the free module of rank one

For a commutative monoid `M` the double delooping of `M` has one object, one 1-morphism, and the
elements of `M` as 2-morphisms, both compositions being the multiplication.  For the multiplicative
monoid of a commutative ring `R` it is the 2-category with the algebra `R` as only object and the
bimodule `R` as only 1-morphism: the endomorphisms of this bimodule are the multiplications by
elements of `R`.  It is complete when `1` is the only unit.

## Main definitions

* `CobordismProgram.ringTarget M`: the double delooping.
* `CobordismProgram.ringTarget.value u a b`: the element that a 2-morphism between chains of
  1-morphisms gives between two vertices of the chains.

## Main results

* `CobordismProgram.isSymmetricMonoidalComplete_ringTarget`
* `CobordismProgram.ringTarget.value_of_isComposite`
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismProgram

/-- The double delooping of a commutative monoid, as a `Γ`-object of 2-uple simplicial spaces. -/
def ringTarget (M : Type w) [CommMonoid M] : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1) :=
  (barGamma (1 + 1)).obj (AddCommMonCat.of (Additive M))

/-- When `1` is the only unit the double delooping is symmetric monoidal complete. -/
theorem isSymmetricMonoidalComplete_ringTarget (M : Type w) [CommMonoid M] [Subsingleton Mˣ] :
    IsSymmetricMonoidalComplete (ringTarget M) :=
  ⟨isSymmetricMonoidal_barGamma _, fun m =>
    (bar_isCompleteNFoldSegal (k := 1 + 1) (A := Fin (m : ℕ) → Additive M) fun a b (h : a + b = 0) => funext fun i =>
      congrArg Additive.ofMul (eq_one_of_mul_right (a := (a i).toMul) (b := (b i).toMul)
        (congrArg Additive.toMul (congrFun h i)))).of_iso
      (barGammaObjIso (Additive M) m).symm⟩

namespace ringTarget

/-- Two cells of a level with an index `0` are equal: there is only the unit. -/
theorem eq_of_len_eq_zero {M : Type w} [CommMonoid M]
    {d : SegalGamma × (Fin (1 + 1) → SimplexCategory)ᵒᵖ} {i : Fin (1 + 1)}
    (h : (d.2.unop i).len = 0) {L : SimplexCategoryᵒᵖ}
    (x y : ((Functor.uncurry.obj (ringTarget M)).obj d).obj L) : x = y :=
  funext fun n : Fin d.1 =>
    (boxSubmonoid.eq_zero_of_len_eq_zero h ((show Fin d.1 → boxSubmonoid _ _ from x) n)).trans
      (boxSubmonoid.eq_zero_of_len_eq_zero h ((show Fin d.1 → boxSubmonoid _ _ from y) n)).symm

variable {M : Type} [CommMonoid M]

/-- The vertex `(a, b)` of the grid of a pair of chains. -/
def vertex {i j : ℕ} (a : Fin (i + 1)) (b : Fin (j + 1)) :
    GridVertex ((consFunctor 1).obj (⦋i⦌, fun _ => ⦋j⦌)) :=
  Fin.cases (motive := fun l => Fin ((((consFunctor 1).obj (⦋i⦌, fun _ => ⦋j⦌)) l).len + 1)) a
    fun _ => b

/-- The element that a cell of the level `(i, j)` gives on the box from `(a, b)` to `(a', b')`. -/
def entry {i j : ℕ} (c : ((pairLevels ((ringTarget M).obj (1 : ℕ)) _⦋i⦌) _⦋j⦌) _⦋0⦌)
    (a a' : Fin (i + 1)) (b b' : Fin (j + 1)) : M :=
  (((show Fin 1 → boxSubmonoid (Additive M) ((consFunctor 1).obj (⦋i⦌, fun _ => ⦋j⦌)) from c)
    0).1 (vertex a b) (vertex a' b')).toMul

variable {i : ℕ}

/-- The element that a 2-morphism between chains of `i` 1-morphisms gives between the vertices `a`
and `b` of the chains. -/
def value (u : HoArrow (pairLevels ((ringTarget M).obj (1 : ℕ)) _⦋i⦌)) (a b : Fin (i + 1)) : M :=
  entry (i := i) (j := 1) (π₀DiscreteEquiv _ u.edgeClass) a b 0 1

/-- An edge gives its entry. -/
theorem value_ofEdge (c : ((pairLevels ((ringTarget M).obj (1 : ℕ)) _⦋i⦌) _⦋1⦌) _⦋0⦌)
    (a b : Fin (i + 1)) : value (HoArrow.ofEdge c) a b = entry c a b 0 1 := by
  rw [value, HoArrow.edgeClass_ofEdge]
  rfl

/-- A level `(i, 0)` has only constant paths. -/
theorem hasConstantPaths (i : ℕ) :
    HasConstantPaths ((pairLevels ((ringTarget M).obj (1 : ℕ)) _⦋i⦌) _⦋0⦌) :=
  hasConstantPaths_discrete _

/-- An entry between two equal heights is `1`. -/
theorem entry_self {j : ℕ} (c : ((pairLevels ((ringTarget M).obj (1 : ℕ)) _⦋i⦌) _⦋j⦌) _⦋0⦌)
    (a a' : Fin (i + 1)) (b : Fin (j + 1)) : entry c a a' b b = 1 :=
  congrArg Additive.toMul (((show Fin 1 → boxSubmonoid (Additive M)
    ((consFunctor 1).obj (⦋i⦌, fun _ => ⦋j⦌)) from c) 0).2.1 _ _ ⟨(1 : Fin 2), le_rfl⟩)

/-- An identity has the value `1`. -/
theorem value_id (x : ((pairLevels ((ringTarget M).obj (1 : ℕ)) _⦋i⦌) _⦋0⦌) _⦋0⦌)
    (a b : Fin (i + 1)) : value (HoArrow.id x) a b = 1 := by
  rw [HoArrow.id_eq_ofEdge, value_ofEdge]
  refine congrArg Additive.toMul (((show Fin 1 → boxSubmonoid (Additive M)
    ((consFunctor 1).obj (⦋i⦌, fun _ => ⦋0⦌)) from x) 0).2.1 _ _ ⟨(1 : Fin 2), le_of_eq ?_⟩)
  exact Subsingleton.elim (α := Fin 1) _ _

/-- A face in the second direction reads the entries at the images of the heights. -/
theorem entry_face (c : ((pairLevels ((ringTarget M).obj (1 : ℕ)) _⦋i⦌) _⦋2⦌) _⦋0⦌) (j : Fin 3)
    (a a' : Fin (i + 1)) :
    entry (((pairLevels ((ringTarget M).obj (1 : ℕ)) _⦋i⦌).δ j).app (op ⦋0⦌) c) a a' 0 1 =
      entry c a a' ((SimplexCategory.δ j).toOrderHom 0) ((SimplexCategory.δ j).toOrderHom 1) :=
  congrArg₂ (fun p q => (((show Fin 1 → boxSubmonoid (Additive M)
      ((consFunctor 1).obj (⦋i⦌, fun _ => ⦋2⦌)) from c) 0).1 p q).toMul)
    (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

/-- One above the other the entries multiply. -/
theorem entry_zero_two (c : ((pairLevels ((ringTarget M).obj (1 : ℕ)) _⦋i⦌) _⦋2⦌) _⦋0⦌)
    (a a' : Fin (i + 1)) : entry c a a' 0 2 = entry c a a' 0 1 * entry c a a' 1 2 := by
  have hu : ∀ (p : Fin (i + 1)) (x y : Fin 3),
      Function.update (vertex (j := 2) p x) (1 : Fin 2) y = vertex p y := fun p x y =>
    funext (Fin.forall_fin_two.2 ⟨Function.update_of_ne (by decide) .., Function.update_self ..⟩)
  have h := ((show Fin 1 → boxSubmonoid (Additive M)
    ((consFunctor 1).obj (⦋i⦌, fun _ => ⦋2⦌)) from c) 0).2.2 (1 : Fin 2)
      (vertex (j := 2) a 0) (vertex (j := 2) a' 2) (1 : Fin 3) (Fin.zero_le (1 : Fin 3))
      (show (1 : Fin 3) ≤ 2 by decide)
  erw [hu, hu] at h
  exact congrArg Additive.toMul h

/-- The value of a composite is the product of the values. -/
theorem value_of_isComposite {u v w : HoArrow (pairLevels ((ringTarget M).obj (1 : ℕ)) _⦋i⦌)}
    (h : HoArrow.IsComposite u v w) (a b : Fin (i + 1)) :
    value w a b = value u a b * value v a b := by
  rw [HoArrow.isComposite_iff_exists_triangle (hasConstantPaths i)] at h
  obtain ⟨t, rfl, rfl, rfl⟩ := h
  rw [value_ofEdge, value_ofEdge, value_ofEdge, entry_face, entry_face, entry_face]
  exact entry_zero_two t a b

/-- The value of a face of a 2-morphism between chains of two 1-morphisms. -/
theorem value_map_δ (u : HoArrow (pairLevels ((ringTarget M).obj (1 : ℕ)) _⦋2⦌)) (j : Fin 3) :
    value (u.map ((pairLevels ((ringTarget M).obj (1 : ℕ))).δ j)) 0 1 =
      value u ((SimplexCategory.δ j).toOrderHom 0) ((SimplexCategory.δ j).toOrderHom 1) := by
  obtain ⟨c, rfl⟩ := HoArrow.exists_eq_ofEdge (hasConstantPaths 2) u
  rw [HoArrow.map_ofEdge, value_ofEdge, value_ofEdge]
  exact congrArg₂ (fun p q => (((show Fin 1 → boxSubmonoid (Additive M)
      ((consFunctor 1).obj (⦋2⦌, fun _ => ⦋1⦌)) from c) 0).1 p q).toMul)
    (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

/-- Side by side the values multiply. -/
theorem value_zero_two (u : HoArrow (pairLevels ((ringTarget M).obj (1 : ℕ)) _⦋2⦌)) :
    value u 0 2 = value u 0 1 * value u 1 2 := by
  obtain ⟨c, rfl⟩ := HoArrow.exists_eq_ofEdge (hasConstantPaths 2) u
  rw [value_ofEdge, value_ofEdge, value_ofEdge]
  have hu : ∀ (x y : Fin 3) (p : Fin 2),
      Function.update (vertex (i := 2) (j := 1) x p) (0 : Fin 2) y = vertex y p := fun x y p =>
    funext (Fin.forall_fin_two.2 ⟨Function.update_self .., Function.update_of_ne (by decide) ..⟩)
  have h := ((show Fin 1 → boxSubmonoid (Additive M)
    ((consFunctor 1).obj (⦋2⦌, fun _ => ⦋1⦌)) from c) 0).2.2 (0 : Fin 2)
      (vertex (i := 2) (j := 1) 0 0) (vertex (i := 2) (j := 1) 2 1) (1 : Fin 3)
      (Fin.zero_le (1 : Fin 3)) (show (1 : Fin 3) ≤ 2 by decide)
  erw [hu, hu] at h
  exact congrArg Additive.toMul h

/-- An invertible 2-morphism has the value `1`, when `1` is the only unit. -/
theorem value_of_isIso [Subsingleton Mˣ]
    {u : HoArrow (pairLevels ((ringTarget M).obj (1 : ℕ)) _⦋i⦌)} (hu : u.IsIso)
    (a b : Fin (i + 1)) : value u a b = 1 := by
  obtain ⟨⟨v, hv⟩, -⟩ := hu
  exact eq_one_of_mul_right ((value_of_isComposite hv a b).symm.trans (value_id _ a b))

end ringTarget

end CobordismProgram
