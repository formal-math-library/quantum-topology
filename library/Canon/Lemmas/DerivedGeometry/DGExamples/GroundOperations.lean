import Canon.DerivedGeometry.DG.SemifreeOperators
import Canon.Lemmas.DerivedGeometry.DGExamples.GroundFree

/-!
# Products of elements of the ground ring, as multilinear maps

The ground ring is a commutative algebra among the modules over itself: a pointed map of finite
sets gives a map between tuples of copies of it, which multiplies the elements over each position.

## Main definitions

* `DerivedGeometry.DGExamples.groundProduct α`: the map of tuples of a pointed map `α`.
-/

noncomputable section

universe u

open CategoryTheory InfinityCat

namespace DerivedGeometry.DGExamples

variable (k : Type u) [CommRing k]

/-- The ground ring as a module over itself, on one generator of degree zero. -/
abbrev groundLine : SemifreeModule (groundAlgebra k).obj :=
  groundFree k fun _ : PUnit.{u + 1} => 0

/-- The tuple of `m` copies of the ground ring. -/
abbrev groundLines (m : ℕ) : SemifreeOperators (groundAlgebra k) :=
  ⟨FinPtd.of m, fun _ => groundLine k⟩

variable {k}

/-- The element `c` of the ground ring, as a homogeneous element of degree zero. -/
def groundElement (c : k) : (groundLine k).toDGModule.Homog where
  degree := 0
  val := (Finsupp.single PUnit.unit c : PUnit.{u + 1} →₀ k)
  mem _ := by
    show _ ∈ groundDeg k (0 - 0)
    simp [groundDeg]

/-- The coordinate of a homogeneous element. -/
def groundCoord (x : (groundLine k).toDGModule.Homog) : k :=
  (show PUnit.{u + 1} →₀ k from x.val) PUnit.unit

@[simp] theorem groundCoord_groundElement (c : k) : groundCoord (groundElement c) = c :=
  Finsupp.single_eq_same

theorem groundCoord_eq_zero {x : (groundLine k).toDGModule.Homog} (h : x.degree ≠ 0) :
    groundCoord x = 0 :=
  eq_zero_of_mem_groundDeg k (by simpa using h) (x.mem PUnit.unit)

theorem groundElement_zero : (groundElement (0 : k)).val = 0 :=
  Finsupp.single_zero PUnit.unit

/-- A product with one factor replaced. -/
theorem prod_slot {p : ℕ} {S : Finset (Fin p)} {a : Fin p} (ha : a ∈ S)
    (x : ∀ _ : Fin p, (groundLine k).toDGModule.Homog) (z : (groundLine k).toDGModule.Homog) :
    ∏ b ∈ S, groundCoord (DGModule.slot (M := fun _ : Fin p => (groundLine k).toDGModule) x a z b) =
      groundCoord z * ∏ b ∈ S.erase a, groundCoord (x b) := by
  rw [← Finset.mul_prod_erase S _ ha]
  refine congrArg₂ (· * ·) (congrArg groundCoord (Function.update_self a z x))
    (Finset.prod_congr rfl fun b hb => ?_)
  exact congrArg groundCoord (Function.update_of_ne (Finset.ne_of_mem_erase hb) z x)

/-- The product of the elements at the positions of `S`. -/
def groundMul {p : ℕ} (S : Finset (Fin p)) :
    MultilinearMap (InducedCategory.Hom.hom (𝟙 (groundAlgebra k)))
      (fun _ : Fin p => (groundLine k).toDGModule) S (groundLine k).toDGModule where
  toFun x := (groundElement (∏ a ∈ S, groundCoord (x a))).val
  mem' x := by
    by_cases h : ∀ a ∈ S, (x a).degree = 0
    · exact (Finset.sum_eq_zero h).symm ▸ (groundElement _).mem
    · obtain ⟨a, ha, h⟩ := not_forall₂.1 h
      rw [Finset.prod_eq_zero ha (groundCoord_eq_zero h), groundElement_zero]
      exact zero_mem _
  congr' h := congrArg (fun c => (groundElement c).val)
    (Finset.prod_congr rfl fun a ha => congrArg groundCoord (h a ha))
  map_add' {a} ha x n u v hu hv := by
    rw [prod_slot ha, prod_slot ha, prod_slot ha]
    exact (congrArg (Finsupp.single PUnit.unit) (add_mul ..)).trans (Finsupp.single_add ..)
  map_smul' {a} ha x e r hr := by
    have h : ∏ b ∈ S, groundCoord (DGModule.slot x a ((x a).smul r hr) b) =
        (r : k) * ∏ b ∈ S, groundCoord (x b) := by
      rw [prod_slot ha, ← Finset.mul_prod_erase S _ ha]
      exact mul_assoc (r : k) _ _
    rw [h]
    by_cases he : e = 0
    · subst he
      rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
      exact (Finsupp.smul_single (M := k) (r : k) PUnit.unit _).symm
    · obtain rfl : r = (0 : k) := eq_zero_of_mem_groundDeg k he hr
      rw [zero_mul, groundElement_zero]
      exact (show (_ : ℤ) • (0 : k) • (Finsupp.single PUnit.unit _ : PUnit.{u + 1} →₀ k) = 0 by
        rw [zero_smul, smul_zero]).symm
  d_apply' x := by
    refine (groundFree_d k _ _).trans (Finset.sum_eq_zero fun a ha => ?_).symm
    have h : groundCoord (x a).boundary = 0 :=
      congrArg (fun y : PUnit.{u + 1} →₀ k => y PUnit.unit) (groundFree_d k _ (x a).val)
    rw [prod_slot ha, h, zero_mul, groundElement_zero, smul_zero]

/-- The map of tuples of a pointed map: the elements over each position are multiplied. -/
def groundProduct {p q : ℕ} (α : FinPtd.of.{u} p ⟶ FinPtd.of q) :
    groundLines k p ⟶ groundLines k q :=
  ⟨⟨𝟙 _, α, fun j => groundMul (Koszul.fibre α j)⟩, rfl⟩

end DerivedGeometry.DGExamples
