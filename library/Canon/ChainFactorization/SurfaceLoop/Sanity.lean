/-
Tests for the standard loops of a surface.
-/
import Canon.ChainFactorization.ClassicalCharacterVariety
import Canon.ChainFactorization.SurfaceLoop
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.Perm.Sign

/-!
# Tests for the standard loops of a surface

* there are `4 g` loops, distinct in the free group, and each comes with its inverse;
* a family of elements of a group indexed by the loops, compatible with inverses, is the same as a
  homomorphism out of the free group;
* the boundary is the product of the commutators: it goes to the product of commutators of any
  tuple, so it induces the classical moment map; it dies in abelian groups and is not trivial for
  positive genus; in genus two the handles come in increasing order.
-/

noncomputable section

open scoped commutatorElement

namespace ChainFactorization.SurfaceLoopTests

open ChainFactorization

/-- The loops are the `2 g` generators and their inverses. -/
def equivSum (g : ℕ) : SurfaceLoop g ≃ (Fin g ⊕ Fin g) ⊕ (Fin g ⊕ Fin g) where
  toFun
    | .a i => .inl (.inl i)
    | .b i => .inl (.inr i)
    | .aInv i => .inr (.inl i)
    | .bInv i => .inr (.inr i)
  invFun
    | .inl (.inl i) => .a i
    | .inl (.inr i) => .b i
    | .inr (.inl i) => .aInv i
    | .inr (.inr i) => .bInv i
  left_inv l := by cases l <;> rfl
  right_inv s := by rcases s with (i | i) | (i | i) <;> rfl

/-- There are `4 g` of them. -/
theorem card_eq (g : ℕ) (h : Fintype (SurfaceLoop g)) : @Fintype.card _ h = 4 * g := by
  rw [Fintype.card_congr (equivSum g)]
  simp
  omega

/-- The sphere with a disc removed has none. -/
theorem isEmpty_zero : IsEmpty (SurfaceLoop 0) :=
  (equivSum 0).isEmpty

/-- The inverse of a loop is another loop of the same handle. -/
theorem inv_ne {g : ℕ} (l : SurfaceLoop g) : l.inv ≠ l ∧ l.inv.handle = l.handle := by
  cases l <;> simp [SurfaceLoop.inv, SurfaceLoop.handle]

/-- The inverses of the loops `a i`, `b i`. -/
theorem inv_a_b {g : ℕ} (i : Fin g) :
    (SurfaceLoop.a i).inv = .aInv i ∧ (SurfaceLoop.b i).inv = .bInv i :=
  ⟨rfl, rfl⟩

/-- The element of the free group on the loops `a i` (on the left) and `b i` (on the right) that a
loop stands for. -/
def toFreeGroup {g : ℕ} : SurfaceLoop g → FreeGroup (Fin g ⊕ Fin g)
  | .a i => FreeGroup.of (.inl i)
  | .b i => FreeGroup.of (.inr i)
  | .aInv i => (FreeGroup.of (.inl i))⁻¹
  | .bInv i => (FreeGroup.of (.inr i))⁻¹

/-- The word of the boundary circle: `a i, b i, aInv i, bInv i` for the handles in increasing
order. -/
def boundaryWord (g : ℕ) : List (SurfaceLoop g) :=
  (List.finRange g).flatMap fun i => [.a i, .b i, .aInv i, .bInv i]

/-- The class of the boundary circle in the free group on the standard loops. -/
def boundary (g : ℕ) : FreeGroup (Fin g ⊕ Fin g) :=
  ((boundaryWord g).map toFreeGroup).prod

/-- The loops `a i`, `b i` are the free generators, the other two their inverses. -/
theorem toFreeGroup_values {g : ℕ} (i : Fin g) :
    toFreeGroup (SurfaceLoop.a i) = FreeGroup.of (.inl i) ∧
      toFreeGroup (SurfaceLoop.b i) = FreeGroup.of (.inr i) ∧
      toFreeGroup (SurfaceLoop.aInv i) = (FreeGroup.of (.inl i))⁻¹ ∧
      toFreeGroup (SurfaceLoop.bInv i) = (FreeGroup.of (.inr i))⁻¹ :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Different loops are different elements of the free group. -/
theorem toFreeGroup_injective (g : ℕ) :
    Function.Injective (toFreeGroup : SurfaceLoop g → _) := by
  intro l l' h
  have h' := congrArg FreeGroup.toWord h
  cases l <;> cases l' <;>
    simp [toFreeGroup, FreeGroup.toWord_of, FreeGroup.toWord_inv,
      FreeGroup.invRev] at h' <;> simp [h']

/-- Freeness: a family of group elements indexed by the loops that respects inverses extends to
exactly one homomorphism out of the free group. -/
theorem existsUnique_lift {g : ℕ} {G : Type*} [Group G] (ρ : SurfaceLoop g → G)
    (hρ : ∀ l, ρ l.inv = (ρ l)⁻¹) :
    ∃! φ : FreeGroup (Fin g ⊕ Fin g) →* G, ∀ l : SurfaceLoop g, φ (toFreeGroup l) = ρ l := by
  refine ⟨FreeGroup.lift (Sum.elim (fun i => ρ (.a i)) fun i => ρ (.b i)), fun l => ?_,
    fun φ hφ => FreeGroup.ext_hom _ _ ?_⟩
  · cases l with
    | a i => simp [toFreeGroup]
    | b i => simp [toFreeGroup]
    | aInv i => simpa [toFreeGroup, SurfaceLoop.inv] using (hρ (.a i)).symm
    | bInv i => simpa [toFreeGroup, SurfaceLoop.inv] using (hρ (.b i)).symm
  · rintro (i | i)
    · simpa [toFreeGroup] using hφ (.a i)
    · simpa [toFreeGroup] using hφ (.b i)

/-- Every element of the free group is a product of the loops. -/
theorem exists_word {g : ℕ} (x : FreeGroup (Fin g ⊕ Fin g)) :
    ∃ w : List (SurfaceLoop g), (w.map toFreeGroup).prod = x := by
  induction x using FreeGroup.induction_on with
  | C1 => exact ⟨[], rfl⟩
  | of i => cases i with
    | inl i => exact ⟨[.a i], by simp [toFreeGroup]⟩
    | inr i => exact ⟨[.b i], by simp [toFreeGroup]⟩
  | inv_of i _ => cases i with
    | inl i => exact ⟨[.aInv i], by simp [toFreeGroup]⟩
    | inr i => exact ⟨[.bInv i], by simp [toFreeGroup]⟩
  | mul x y hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u ++ v, by simp⟩

/-- The inverse loop stands for the inverse element. -/
theorem toFreeGroup_inv {g : ℕ} (l : SurfaceLoop g) :
    toFreeGroup l.inv = (toFreeGroup l)⁻¹ := by
  cases l <;> simp [SurfaceLoop.inv, toFreeGroup]

/-- The boundary word has length `4 g`. -/
theorem length_boundaryWord (g : ℕ) : (boundaryWord g).length = 4 * g := by
  simp [boundaryWord, List.length_flatMap, mul_comm]

/-- The boundary runs along one handle after the other, in increasing order, and along each it uses
four loops. -/
theorem map_handle_boundaryWord (g : ℕ) :
    (boundaryWord g).map SurfaceLoop.handle =
      (List.finRange g).flatMap fun i => List.replicate 4 i := by
  rw [boundaryWord, List.map_flatMap]
  rfl

/-- A tuple in a group sends the boundary to the product of its commutators. -/
theorem lift_boundary {g : ℕ} {G : Type*} [Group G] (x : Fin g ⊕ Fin g → G) :
    FreeGroup.lift x (boundary g) =
      (List.ofFn fun i => ⁅x (.inl i), x (.inr i)⁆).prod := by
  have h : ∀ L : List (Fin g), FreeGroup.lift x
      (((L.flatMap fun i => [SurfaceLoop.a i, .b i, .aInv i, .bInv i]).map
        toFreeGroup).prod) =
      (L.map fun i => ⁅x (.inl i), x (.inr i)⁆).prod := by
    intro L
    induction L with
    | nil => simp
    | cons i L ih =>
      simp only [List.flatMap_cons, List.map_append, List.prod_append, map_mul, ih, List.map_cons,
        List.prod_cons]
      simp [toFreeGroup, commutatorElement_def, mul_assoc]
  rw [boundary, boundaryWord, h, List.ofFn_eq_map]

/-- The moment map of the classical character variety is induced by the boundary loop. -/
theorem momentMap_eq_boundary (H : Type) [CommRing H] [HopfAlgebra ℂ H] {A : Type} [CommRing A]
    [Algebra ℂ A] {g : ℕ} (ρ : Fin g ⊕ Fin g → AffineGroup.Points ℂ H A) :
    (ClassicalCharacterVariety.framedLift ρ).comp (ClassicalCharacterVariety.momentMap H g) =
      (FreeGroup.lift ρ (boundary g)).hom := by
  rw [ClassicalCharacterVariety.framedLift_comp_momentMap, lift_boundary]
  rfl

/-- The boundary of a disc is trivial, that of the torus with a hole is `[a₀, b₀]`. -/
theorem boundary_zero_one :
    boundary 0 = 1 ∧
      boundary 1 = ⁅FreeGroup.of (α := Fin 1 ⊕ Fin 1) (Sum.inl 0), FreeGroup.of (α := Fin 1 ⊕ Fin 1) (Sum.inr 0)⁆ := by
  constructor <;>
    simp [boundary, boundaryWord, List.finRange_succ,
      toFreeGroup, commutatorElement_def, mul_assoc]

/-- In genus two the handle `0` comes first. -/
theorem boundary_two :
    boundary 2 = ⁅FreeGroup.of (α := Fin 2 ⊕ Fin 2) (Sum.inl 0), FreeGroup.of (α := Fin 2 ⊕ Fin 2) (Sum.inr 0)⁆ *
      ⁅FreeGroup.of (α := Fin 2 ⊕ Fin 2) (Sum.inl 1), FreeGroup.of (α := Fin 2 ⊕ Fin 2) (Sum.inr 1)⁆ := by
  simp [boundary, boundaryWord, List.finRange_succ,
    toFreeGroup, commutatorElement_def, mul_assoc]

/-- The boundary dies in every abelian group. -/
theorem map_boundary_comm {g : ℕ} {A : Type*} [CommGroup A]
    (φ : FreeGroup (Fin g ⊕ Fin g) →* A) : φ (boundary g) = 1 := by
  obtain ⟨x, rfl⟩ := FreeGroup.lift.surjective φ
  rw [lift_boundary]
  exact List.prod_eq_one fun a ha => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    simp [commutatorElement_def, mul_assoc]

/-- For positive genus the boundary is not trivial. -/
theorem boundary_ne_one (g : ℕ) : boundary (g + 1) ≠ 1 := by
  intro h
  let x : Fin (g + 1) ⊕ Fin (g + 1) → Equiv.Perm (Fin 3) :=
    Sum.elim (fun i => if i = 0 then Equiv.swap 0 1 else 1)
      (fun i => if i = 0 then Equiv.swap 1 2 else 1)
  have e := congrArg (FreeGroup.lift x) h
  rw [lift_boundary, map_one, List.ofFn_succ, List.prod_cons, List.prod_eq_one fun a ha => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    simp [x, Fin.succ_ne_zero], mul_one] at e
  simp only [x, Sum.elim_inl, Sum.elim_inr, if_pos] at e
  exact absurd e (by decide)

end ChainFactorization.SurfaceLoopTests

end
