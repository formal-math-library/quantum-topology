import Canon.BorderedFloer.GroundedAlgebra.Sanity
import Canon.BorderedFloer.TypeD
import Canon.BorderedFloer.TypeDStructure
import Canon.Lemmas.BorderedFloer.ModuleCategory.TypeD
import Mathlib.Algebra.Module.BigOperators
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Tests for type D structures
-/

namespace BorderedFloer.TypeDStructureTest

open BorderedFloer GroundedAlgebraTest
open scoped TensorProduct Matrix

/-- The solid torus: one generator with the loop of length two. -/
def solidTorus : TypeDStructure torusDGA where
  Gen := Fin 1
  idem _ := 0
  δ _ _ := TorusAlgebra.ρ {1, 2}
  idem_mul_δ_mul_idem := by decide
  relation := by
    ext x y : 1
    revert x y
    change ∀ x y : Fin 1, ((∑ _z : Fin 1, TorusAlgebra.ρ {1, 2} * TorusAlgebra.ρ {1, 2}) + 0) = 0
    decide

/-- The matrix with one entry, from the first generator to the second. -/
def arrowEntry (a : TorusAlgebra) (x y : Fin 2) : TorusAlgebra :=
  if x = 0 ∧ y = 1 then a else 0

/-- Two generators joined by a chord of length one. -/
def oneArrow : TypeDStructure torusDGA where
  Gen := Fin 2
  idem := ![0, 1]
  δ x y := arrowEntry (TorusAlgebra.ρ {1}) x y
  idem_mul_δ_mul_idem := by
    change ∀ x y : Fin 2, TorusAlgebra.ι (![0, 1] x) * arrowEntry _ x y *
      TorusAlgebra.ι (![0, 1] y) = arrowEntry _ x y
    decide
  relation := by
    ext x y : 1
    revert x y
    change ∀ x y : Fin 2, (∑ z : Fin 2, arrowEntry (TorusAlgebra.ρ {1}) x z *
      arrowEntry (TorusAlgebra.ρ {1}) z y) + 0 = 0
    decide +kernel

/-- An arrow followed by one that it can be multiplied with is not a type D structure. -/
theorem not_composable : ¬ ∃ N : TypeDStructure torusDGA, ∃ x y z : N.Gen,
    N.δ x y = TorusAlgebra.ρ {1} ∧ N.δ y z = TorusAlgebra.ρ {2} ∧ ∀ w, w ≠ y → N.δ x w = 0 := by
  rintro ⟨N, x, y, z, hxy, hyz, h⟩
  have e := congrFun (congrFun N.relation x) z
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.zero_apply] at e
  rw [Finset.sum_eq_single y (fun w _ hw => by simp [h w hw]) (by simp), hxy, hyz,
    show torusDGA.d (N.δ x z) = 0 from rfl, add_zero] at e
  exact absurd e (by decide)

/-- With a differential a square may be cancelled by a differential: the permutation matrix. -/
def swapped : TypeDStructure matrixDGA where
  Gen := Fin 1
  idem _ := ()
  δ _ _ := !![0, 1; 1, 0]
  idem_mul_δ_mul_idem _ _ := by
    change 1 * _ * 1 = _
    simp
  relation := by
    ext x y : 1
    revert x y
    change ∀ x y : Fin 1, ((∑ _z : Fin 1,
        (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2)) * !![0, 1; 1, 0]) +
      (corner * !![0, 1; 1, 0] + !![0, 1; 1, 0] * corner)) = 0
    decide +kernel

/-- A coefficient with square zero that is not a cycle is not a type D structure. -/
theorem not_cycle : ¬ ∃ N : TypeDStructure matrixDGA, ∃ x : N.Gen,
    (∀ y, y = x) ∧ N.δ x x = !![0, 0; 1, 0] := by
  rintro ⟨N, x, hx, hδ⟩
  have e := congrFun (congrFun N.relation x) x
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.zero_apply] at e
  rw [Finset.sum_eq_single x (fun w _ hw => absurd (hx w) hw) (by simp), hδ] at e
  change _ + (corner * !![0, 0; 1, 0] + !![0, 0; 1, 0] * corner) = 0 at e
  exact absurd e (by decide +kernel)

/-- The coefficient at the loop of length two, as a linear map. -/
def loopCoefficient : TorusAlgebra →ₗ[ZMod 2] ZMod 2 where
  toFun a := TorusAlgebra.r₁₂ a
  map_add' _ _ := rfl
  map_smul' c a := by
    rfl

/-- The solid torus is not bounded: every iterate is a nonzero tensor power of the loop. -/
theorem solidTorus_not_bounded : ¬ solidTorus.IsBounded := by
  intro h
  obtain ⟨n, hn⟩ := h (0 : Fin 1)
  have e := hn n le_rfl (0 : Fin 1)
  let φ : (⨂[ZMod 2] _ : Fin n, TorusAlgebra) →ₗ[ZMod 2] ZMod 2 :=
    PiTensorProduct.lift
      ((MultilinearMap.mkPiAlgebra (ZMod 2) (Fin n) (ZMod 2)).compLinearMap
        fun _ => loopCoefficient)
  have h1 : φ (solidTorus.iterate n (0 : Fin 1) (0 : Fin 1)) = 1 := by
    refine (map_sum φ _ _).trans ?_
    change (∑ w : Fin (n + 1) → Fin 1, φ _) = 1
    rw [Fintype.sum_unique, if_pos ⟨Subsingleton.elim (α := Fin 1) _ _,
      Subsingleton.elim (α := Fin 1) _ _⟩]
    simp only [φ, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply]
    exact Finset.prod_eq_one fun j _ => rfl
  rw [e, map_zero] at h1
  exact zero_ne_one h1

/-- The iterates are tensor products and not products in the algebra: an unbounded type D structure
may have a matrix with square zero. -/
theorem exists_square_zero_not_bounded : ∃ (A : Type) (_ : Ring A) (_ : Algebra (ZMod 2) A)
    (D : GroundedDGA A (ZMod 2)) (N : TypeDStructure D), N.δ * N.δ = 0 ∧ ¬ N.IsBounded :=
  ⟨TorusAlgebra, _, _, torusDGA, solidTorus, by
    ext x y : 1
    revert x y
    change ∀ x y : Fin 1, (∑ _z : Fin 1, TorusAlgebra.ρ {1, 2} * TorusAlgebra.ρ {1, 2}) = 0
    decide, solidTorus_not_bounded⟩

/-- One arrow is bounded: no path of length two survives. -/
theorem oneArrow_bounded : oneArrow.IsBounded := by
  intro x
  refine ⟨2, fun k hk y => Finset.sum_eq_zero fun w _ => ?_⟩
  split_ifs
  · have h : ∀ a b c : Fin 2, arrowEntry (TorusAlgebra.ρ {1}) a b = 0 ∨
        arrowEntry (TorusAlgebra.ρ {1}) b c = 0 := by decide
    rcases h (w (Fin.castSucc ⟨0, by omega⟩)) (w (Fin.succ ⟨0, by omega⟩))
      (w (Fin.succ ⟨1, by omega⟩)) with e | e
    · exact MultilinearMap.map_coord_zero _ (⟨0, by omega⟩ : Fin k) e
    · exact MultilinearMap.map_coord_zero _ (⟨1, by omega⟩ : Fin k) e
  · rfl

/-- The coefficient of the first iterate is the structure map. -/
theorem iterate_one (N : TypeDStructure torusDGA) (x y : N.Gen) :
    N.iterate 1 x y = PiTensorProduct.tprod (ZMod 2) fun _ => N.δ x y := by
  rw [TypeDStructure.iterate, Finset.sum_eq_single ![x, y]]
  · rw [if_pos ⟨rfl, rfl⟩]
    refine congrArg _ (funext fun j => ?_)
    rw [Subsingleton.elim j 0]
    rfl
  · intro w _ hw
    refine if_neg fun h => hw (funext fun j => ?_)
    fin_cases j
    · exact h.1
    · exact h.2
  · simp

/-- The identity is a morphism. -/
theorem identity_isMorphism (N : TypeDStructure torusDGA) :
    TypeDStructure.IsMorphism N N (TypeDStructure.identity N) := by
  constructor
  · intro x y
    by_cases h : x = y
    · subst h
      simp [TypeDStructure.identity, torusDGA]
      revert x
      intro x
      generalize N.idem x = i
      revert i
      decide
    · simp [TypeDStructure.identity, h]
  · ext x y : 1
    simp only [TypeDStructure.boundary, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply,
      TypeDStructure.identity, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hr : N.δ x y * torusDGA.ι (N.idem y) = torusDGA.ι (N.idem x) * N.δ x y := by
      conv_lhs => rw [← N.idem_mul_δ_mul_idem x y]
      conv_rhs => rw [← N.idem_mul_δ_mul_idem x y]
      rw [mul_assoc, torusDGA.ι_mul_ι, if_pos rfl, ← mul_assoc, ← mul_assoc, torusDGA.ι_mul_ι,
        if_pos rfl]
    rw [hr, show torusDGA.d _ = 0 from rfl, add_zero]
    rw [TorusAlgebra.add_def, Matrix.zero_apply, TorusAlgebra.zero_def]
    simp only [CharTwo.add_self_eq_zero]

/-- A type D structure over the torus algebra gives one over its differential algebra. -/
def ofTypeD {G : Type} [Fintype G] [DecidableEq G] (N : TypeD G) : TypeDStructure torusDGA where
  Gen := G
  idem := N.idem
  δ := N.δ
  idem_mul_δ_mul_idem := N.idem_mul_δ_mul_idem
  relation := by
    rw [N.δ_mul_δ]
    ext x y : 1
    exact add_zero 0

/-- The general homotopy equivalence is that of type D structures over the torus algebra. -/
theorem homotopyEquivalent_iff {G G' : Type} [Fintype G] [DecidableEq G] [Fintype G']
    [DecidableEq G'] (N : TypeD G) (N' : TypeD G') :
    TypeDStructure.IsHomotopyEquivalent (ofTypeD N) (ofTypeD N') ↔
      N.IsHomotopyEquivalent N' := by
  have hsub : ∀ {α : Type} (f g h : Matrix α α TorusAlgebra), f - g = h ↔ f = g + h := by
    intro α f g h
    constructor <;> intro e
    · rw [← e, add_sub_cancel]
    · rw [e, add_sub_cancel_left]
  constructor
  · rintro ⟨f, g, ⟨cf, bf⟩, ⟨cg, bg⟩, ⟨h, ch, eh⟩, k, ck, ek⟩
    exact ⟨f, g, h, k, cf, cg, ch, ck, (add_zero _).symm.trans bf, (add_zero _).symm.trans bg,
      ((hsub _ _ _).1 eh).trans ((congrArg _ (add_zero _)).trans (add_assoc _ _ _).symm),
      ((hsub _ _ _).1 ek).trans ((congrArg _ (add_zero _)).trans (add_assoc _ _ _).symm)⟩
  · rintro ⟨f, g, h, k, cf, cg, ch, ck, bf, bg, eh, ek⟩
    exact ⟨f, g, ⟨cf, (add_zero _).trans bf⟩, ⟨cg, (add_zero _).trans bg⟩,
      ⟨h, ch, (hsub _ _ _).2 (eh.trans ((add_assoc _ _ _).trans
        (congrArg _ (add_zero _).symm)))⟩,
      k, ck, (hsub _ _ _).2 (ek.trans ((add_assoc _ _ _).trans
        (congrArg _ (add_zero _).symm)))⟩

/-- Two generators joined by an idempotent: an acyclic structure. -/
def acyclic : TypeDStructure torusDGA where
  Gen := Fin 2
  idem _ := 0
  δ x y := arrowEntry (TorusAlgebra.ι 0) x y
  idem_mul_δ_mul_idem := by
    change ∀ x y : Fin 2, TorusAlgebra.ι 0 * arrowEntry _ x y * TorusAlgebra.ι 0 = arrowEntry _ x y
    decide
  relation := by
    ext x y : 1
    revert x y
    change ∀ x y : Fin 2, (∑ z : Fin 2, arrowEntry (TorusAlgebra.ι 0) x z *
      arrowEntry (TorusAlgebra.ι 0) z y) + 0 = 0
    decide +kernel

/-- No generators at all. -/
def nothing : TypeDStructure torusDGA where
  Gen := Fin 0
  idem x := x.elim0
  δ x := x.elim0
  idem_mul_δ_mul_idem x := x.elim0
  relation := by funext x; exact x.elim0

/-- The acyclic structure is homotopy equivalent to nothing, without being isomorphic to it. -/
theorem acyclic_equivalent : TypeDStructure.IsHomotopyEquivalent acyclic nothing := by
  refine ⟨fun _ y => y.elim0, fun x => x.elim0, ⟨fun _ y => y.elim0, ?_⟩,
    ⟨fun x => x.elim0, ?_⟩, ⟨fun x y => arrowEntry (TorusAlgebra.ι 0) y x, ?_, ?_⟩,
    ⟨fun x => x.elim0, fun x => x.elim0, ?_⟩⟩
  · funext x y; exact y.elim0
  · funext x; exact x.elim0
  · change ∀ x y : Fin 2, TorusAlgebra.ι 0 * arrowEntry _ y x * TorusAlgebra.ι 0 = arrowEntry _ y x
    decide
  · ext x y : 1
    revert x y
    change ∀ x y : Fin 2, (∑ z : Fin 0, (0 : TorusAlgebra)) -
        (if x = y then TorusAlgebra.ι 0 else 0) =
      ((∑ z : Fin 2, arrowEntry (TorusAlgebra.ι 0) x z * arrowEntry (TorusAlgebra.ι 0) y z) +
      ∑ z : Fin 2, arrowEntry (TorusAlgebra.ι 0) z x * arrowEntry (TorusAlgebra.ι 0) z y) + 0
    decide +kernel
  · funext x; exact x.elim0

/-- The solid torus is not homotopy equivalent to nothing. -/
theorem solidTorus_not_trivial : ¬ TypeDStructure.IsHomotopyEquivalent solidTorus nothing := by
  rintro ⟨f, g, _, _, ⟨h, hc, e⟩, _⟩
  have e' := congrArg TorusAlgebra.e₀ (congrFun (congrFun e (0 : Fin 1)) (0 : Fin 1))
  change (-1 : ZMod 2) + 0 = _ at e'
  exact absurd e' (by
    change ¬ (_ = TorusAlgebra.e₀ ((TorusAlgebra.ρ {1, 2} * h (0 : Fin 1) (0 : Fin 1) + 0) +
      (h (0 : Fin 1) (0 : Fin 1) * TorusAlgebra.ρ {1, 2} + 0) + 0))
    simp [TorusAlgebra.mul_def, TorusAlgebra.add_def, TorusAlgebra.zero_def, TorusAlgebra.ρ])

/-- Homotopy is reflexive. -/
theorem isHomotopic_refl (N N' : TypeDStructure torusDGA)
    (f : Matrix N.Gen N'.Gen TorusAlgebra) : TypeDStructure.IsHomotopic N N' f f := by
  refine ⟨0, fun x y => by simp, ?_⟩
  rw [sub_self]
  ext x y : 1
  simp [TypeDStructure.boundary]

/-- Coefficients stand between the idempotents of their generators. -/
theorem δ_idempotent : ∀ (A : Type) [Ring A] [Algebra (ZMod 2) A] (D : GroundedDGA A (Fin 2))
    (N : TypeDStructure D) (x y : N.Gen), D.ι (N.idem x) * N.δ x y = N.δ x y := by
  intro A _ _ D N x y
  rw [← N.idem_mul_δ_mul_idem x y, ← mul_assoc, ← mul_assoc, D.ι_mul_ι, if_pos rfl]

/-- The ground field as a differential algebra. -/
def fieldDGA : GroundedDGA (ZMod 2) Unit where
  d := 0
  d_d _ := rfl
  d_mul _ _ := by simp
  ι _ := 1
  ι_mul_ι _ _ := by simp
  sum_ι := by simp
  d_ι _ := rfl
  ι_ne_zero _ := one_ne_zero

/-- A generator without arrows is bounded. -/
theorem exists_bounded : ∃ (A : Type) (_ : Ring A) (_ : Algebra (ZMod 2) A)
    (D : GroundedDGA A Unit) (N : TypeDStructure D), Nonempty N.Gen ∧ N.IsBounded := by
  refine ⟨ZMod 2, inferInstance, inferInstance, fieldDGA,
    { Gen := Fin 1, idem := fun _ => (), δ := 0
      idem_mul_δ_mul_idem := fun _ _ => by simp
      relation := by simp }, ⟨(0 : Fin 1)⟩, fun x => ⟨1, fun k hk y => ?_⟩⟩
  refine Finset.sum_eq_zero fun w _ => ?_
  split_ifs
  · exact MultilinearMap.map_coord_zero _ (⟨0, by omega⟩ : Fin k) rfl
  · rfl

/-- The iterates follow the arrows, so an arrow is not read backwards. -/
theorem exists_directed_iterate : ∃ (A : Type) (_ : Ring A) (_ : Algebra (ZMod 2) A)
    (D : GroundedDGA A Unit) (N : TypeDStructure D) (x y : N.Gen),
    N.δ y x = 0 ∧ N.iterate 1 x y ≠ 0 := by
  let N : TypeDStructure fieldDGA :=
    { Gen := Fin 2, idem := fun _ => (), δ := !![0, 1; 0, 0]
      idem_mul_δ_mul_idem := fun _ _ => by simp [fieldDGA]
      relation := by decide }
  refine ⟨ZMod 2, inferInstance, inferInstance, fieldDGA, N, (0 : Fin 2), (1 : Fin 2), rfl,
    fun h => ?_⟩
  rw [TypeDStructure.iterate, Finset.sum_eq_single ![(0 : Fin 2), 1]] at h
  · rw [if_pos ⟨rfl, rfl⟩] at h
    have h' := congrArg (PiTensorProduct.lift
      (MultilinearMap.mkPiAlgebra (ZMod 2) (Fin 1) (ZMod 2))) h
    rw [PiTensorProduct.lift.tprod, map_zero] at h'
    exact absurd h' (by decide)
  · intro w _ hw
    refine if_neg fun hh => hw (funext fun j => ?_)
    fin_cases j
    · exact hh.1
    · exact hh.2
  · simp

/-- A matrix off the idempotents is not a morphism, although its boundary vanishes. -/
theorem exists_incompatible : ∃ (A : Type) (_ : Ring A) (_ : Algebra (ZMod 2) A)
    (D : GroundedDGA A (Fin 2)) (N : TypeDStructure D) (f : Matrix N.Gen N.Gen A),
    D.d = 0 ∧ N.δ = 0 ∧ ¬ TypeDStructure.IsMorphism N N f := by
  let D : GroundedDGA (Fin 2 → ZMod 2) (Fin 2) :=
    ⟨0, fun _ => rfl, fun _ _ => by simp, fun i => Pi.single i 1, by decide, by decide,
      fun _ => rfl, by decide⟩
  let N : TypeDStructure D :=
    { Gen := Fin 1, idem := fun _ => 1, δ := 0
      idem_mul_δ_mul_idem := fun _ _ => by simp
      relation := by simp [D] }
  refine ⟨Fin 2 → ZMod 2, inferInstance, inferInstance, D, N, fun _ _ => 1, rfl, rfl, fun h => ?_⟩
  have e := congrFun (h.1 (0 : Fin 1) (0 : Fin 1)) 0
  simp [D, N] at e

/-- Where the unit is a boundary the identity is null-homotopic, without any arrows. -/
theorem exists_null_homotopic : ∃ (A : Type) (_ : Ring A) (_ : Algebra (ZMod 2) A)
    (_ : Nontrivial A) (D : GroundedDGA A Unit) (N : TypeDStructure D), Nonempty N.Gen ∧
    N.δ = 0 ∧ TypeDStructure.IsHomotopic N N (TypeDStructure.identity N) 0 := by
  let N : TypeDStructure matrixDGA :=
    { Gen := Fin 1, idem := fun _ => (), δ := 0
      idem_mul_δ_mul_idem := fun _ _ => by simp
      relation := by simp }
  refine ⟨Matrix (Fin 2) (Fin 2) (ZMod 2), inferInstance, inferInstance, inferInstance, matrixDGA,
    N, ⟨(0 : Fin 1)⟩, rfl, fun _ _ => !![0, 0; 1, 0], fun _ _ => ?_, ?_⟩
  · change 1 * _ * 1 = _
    simp
  · ext x y : 1
    revert x y
    change ∀ x y : Fin 1, (if x = y then (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) else 0) - 0 =
      (∑ _z : Fin 1, (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) * !![0, 0; 1, 0]) +
      (∑ _z : Fin 1, !![0, 0; 1, 0] * (0 : Matrix (Fin 2) (Fin 2) (ZMod 2))) +
      (corner * !![0, 0; 1, 0] + !![0, 0; 1, 0] * corner)
    decide +kernel

/-- A generator is not a retract of nothing, although nothing is one of it. -/
theorem exists_not_equivalent_empty : ∃ (A : Type) (_ : Ring A) (_ : Algebra (ZMod 2) A)
    (D : GroundedDGA A Unit) (N N' : TypeDStructure D),
    IsEmpty N.Gen ∧ ¬ TypeDStructure.IsHomotopyEquivalent N N' := by
  let E : TypeDStructure fieldDGA :=
    { Gen := Fin 0, idem := fun _ => (), δ := 0
      idem_mul_δ_mul_idem := fun x => x.elim0
      relation := by simp }
  let N : TypeDStructure fieldDGA :=
    { Gen := Fin 1, idem := fun _ => (), δ := 0
      idem_mul_δ_mul_idem := fun _ _ => by simp
      relation := by simp }
  refine ⟨ZMod 2, inferInstance, inferInstance, fieldDGA, E, N,
    inferInstanceAs (IsEmpty (Fin 0)), ?_⟩
  rintro ⟨f, g, -, -, -, h, -, e⟩
  have e' := congrFun (congrFun e (0 : Fin 1)) (0 : Fin 1)
  simp [E, N, TypeDStructure.boundary, TypeDStructure.identity, fieldDGA] at e'

/-- The square of the structure map need not vanish: the differential can cancel it. -/
theorem exists_square_ne_zero : ∃ (A : Type) (_ : Ring A) (_ : Algebra (ZMod 2) A) (D : GroundedDGA A Unit)
    (N : TypeDStructure D), N.δ * N.δ ≠ 0 := by
  refine ⟨Matrix (Fin 2) (Fin 2) (ZMod 2), inferInstance, inferInstance, matrixDGA, swapped,
    fun h => ?_⟩
  have e := congrFun (congrFun h (0 : Fin 1)) (0 : Fin 1)
  change (∑ _z : Fin 1,
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2)) * !![0, 1; 1, 0]) = 0 at e
  exact absurd e (by decide +kernel)

/-- A compatible map that commutes with the structure maps is not a morphism unless its
coefficients are cycles. -/
theorem exists_not_isMorphism : ∃ (A : Type) (_ : Ring A) (_ : Algebra (ZMod 2) A) (D : GroundedDGA A Unit)
    (N : TypeDStructure D) (f : Matrix N.Gen N.Gen A), TypeDStructure.IsCompatible N N f ∧
      N.δ * f + f * N.δ = 0 ∧ ¬ TypeDStructure.IsMorphism N N f := by
  refine ⟨Matrix (Fin 2) (Fin 2) (ZMod 2), inferInstance, inferInstance, matrixDGA,
    { Gen := Fin 1, idem := fun _ => (), δ := 0
      idem_mul_δ_mul_idem := fun _ _ => by simp
      relation := by simp },
    Matrix.of fun _ _ => !![0, 0; 1, 0], fun _ _ => ?_, by simp, fun h => ?_⟩
  · change 1 * _ * 1 = _
    simp
  · have e := congrFun (congrFun h.2 (0 : Fin 1)) (0 : Fin 1)
    simp [TypeDStructure.boundary, matrixDGA_d.1] at e

/-- A map is homotopic to itself, also when it is not null homotopic. -/
theorem exists_isHomotopic_self : ∃ (A : Type) (_ : Ring A) (_ : Algebra (ZMod 2) A) (D : GroundedDGA A Unit)
    (N : TypeDStructure D), D.d = 0 ∧ N.δ = 0 ∧ TypeDStructure.identity N ≠ 0 ∧
      TypeDStructure.IsHomotopic N N (TypeDStructure.identity N) (TypeDStructure.identity N) := by
  refine ⟨ZMod 2, inferInstance, inferInstance, fieldDGA,
    { Gen := Fin 1, idem := fun _ => (), δ := 0
      idem_mul_δ_mul_idem := fun _ _ => by simp
      relation := by simp }, rfl, rfl, fun h => ?_,
    0, fun x y => by simp, ?_⟩
  · have e := congrFun (congrFun h (0 : Fin 1)) (0 : Fin 1)
    simp [TypeDStructure.identity, fieldDGA] at e
  · ext x y : 1
    simp [TypeDStructure.boundary]

/-- The empty path starts and ends at one generator. -/
theorem exists_iterate_zero_eq_zero : ∃ (A : Type) (_ : Ring A) (_ : Algebra (ZMod 2) A) (D : GroundedDGA A Unit)
    (N : TypeDStructure D) (x y : N.Gen), N.iterate 0 x y = 0 := by
  refine ⟨ZMod 2, inferInstance, inferInstance, fieldDGA,
    { Gen := Fin 2, idem := fun _ => (), δ := 0
      idem_mul_δ_mul_idem := fun _ _ => by simp
      relation := by simp }, (0 : Fin 2), (1 : Fin 2),
    Finset.sum_eq_zero fun w _ => if_neg fun h => ?_⟩
  exact absurd (h.1.symm.trans h.2) (by decide)

section Iterates

variable {A : Type*} [Ring A] [Algebra (ZMod 2) A] {I : Type*} [Fintype I] [DecidableEq I]
  {D : GroundedDGA A I}

/-- `δ₀` is the identity: the empty tensor at the generator itself. -/
theorem iterate_zero (N : TypeDStructure D) (x y : N.Gen) :
    N.iterate 0 x y =
      if x = y then PiTensorProduct.tprod (ZMod 2) (fun j : Fin 0 => j.elim0) else 0 := by
  rw [TypeDStructure.iterate, Finset.sum_eq_single fun _ => x]
  · by_cases h : x = y
    · rw [if_pos ⟨rfl, h⟩, if_pos h]
      exact congrArg _ (funext fun j => j.elim0)
    · rw [if_neg fun e => h e.2, if_neg h]
  · intro w _ hw
    refine if_neg fun e => hw (funext fun j => ?_)
    rw [Subsingleton.elim (α := Fin 1) j 0]
    exact e.1
  · simp

/-- Side by side: the tensor power of length `j` times that of length `i`. -/
noncomputable def juxtapose (j i : ℕ) :
    (⨂[ZMod 2] _ : Fin j, A) ⊗[ZMod 2] (⨂[ZMod 2] _ : Fin i, A) ≃ₗ[ZMod 2]
      ⨂[ZMod 2] _ : Fin (j + i), A :=
  (PiTensorProduct.tmulEquiv (ZMod 2) A).trans
    (PiTensorProduct.reindex (ZMod 2) (fun _ => A) finSumFinEquiv)

/-- The first factors come first. -/
theorem juxtapose_tprod (j i : ℕ) (a : Fin j → A) (b : Fin i → A) :
    juxtapose j i (PiTensorProduct.tprod (ZMod 2) a ⊗ₜ[ZMod 2] PiTensorProduct.tprod (ZMod 2) b) =
      PiTensorProduct.tprod (ZMod 2) (Fin.append a b) := by
  rw [juxtapose, LinearEquiv.trans_apply, PiTensorProduct.tmulEquiv_apply,
    PiTensorProduct.reindex_tprod]
  refine congrArg _ (funext fun t => ?_)
  refine Fin.addCases (fun s => ?_) (fun s => ?_) t <;> simp

/-- The basic equation of the iterates: first `δ_j`, then `δ_i` on the generator reached, is
`δ_{j+i}`. -/
theorem iterate_add (N : TypeDStructure D) (j i : ℕ) (x z : N.Gen) :
    ∑ y, juxtapose j i (N.iterate j x y ⊗ₜ[ZMod 2] N.iterate i y z) = N.iterate (j + i) x z := by
  classical
  simp only [TypeDStructure.iterate, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun u _ => Finset.sum_comm).trans ?_
  have h : ∀ (u : Fin (j + 1) → N.Gen) (v : Fin (i + 1) → N.Gen),
      ∑ y, juxtapose j i
        ((if u 0 = x ∧ u (Fin.last j) = y then
            PiTensorProduct.tprod (ZMod 2) fun t => N.δ (u t.castSucc) (u t.succ) else 0) ⊗ₜ[ZMod 2]
          if v 0 = y ∧ v (Fin.last i) = z then
            PiTensorProduct.tprod (ZMod 2) fun t => N.δ (v t.castSucc) (v t.succ) else 0) =
      if u 0 = x ∧ u (Fin.last j) = v 0 ∧ v (Fin.last i) = z then
        PiTensorProduct.tprod (ZMod 2) (Fin.append (fun t => N.δ (u t.castSucc) (u t.succ))
          fun t => N.δ (v t.castSucc) (v t.succ)) else 0 := by
    intro u v
    rw [Finset.sum_eq_single (u (Fin.last j))]
    · by_cases hu : u 0 = x <;> by_cases hv : u (Fin.last j) = v 0 <;>
        by_cases hz : v (Fin.last i) = z <;>
        simp [hu, hv, hz, juxtapose_tprod, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
          eq_comm (a := v 0)]
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  simp only [h]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_filter, Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun p _ => fun t : Fin (j + i + 1) => if ht : (t : ℕ) ≤ j then p.1 ⟨t, by omega⟩
      else p.2 ⟨t - j, by omega⟩)
    (fun w _ => ⟨fun t => w ⟨t, by omega⟩, fun t => w ⟨j + t, by omega⟩⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨u, v⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨by simpa using hp.1, ?_⟩
    by_cases hi : i = 0
    · subst hi
      rw [dif_pos (by simp)]
      exact hp.2.1.trans hp.2.2
    · rw [dif_neg (by simp; omega)]
      simpa [Fin.last] using hp.2.2
  · intro w hw
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact ⟨hw.1, by simp [Fin.last], by simpa [Fin.last] using hw.2⟩
  · rintro ⟨u, v⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine Sigma.ext ?_ (heq_of_eq ?_) <;> funext t
    · simp [Nat.le_of_lt_succ t.isLt]
    · by_cases ht : (t : ℕ) = 0
      · obtain rfl : t = 0 := Fin.ext ht
        simpa [Fin.last] using hp.2.1
      · simp [ht]
  · intro w _
    funext t
    dsimp only
    split_ifs with ht
    · rfl
    · exact congrArg w (Fin.ext (by simp; omega))
  · rintro ⟨u, v⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine congrArg _ (funext fun t => ?_)
    refine Fin.addCases (fun s => ?_) (fun s => ?_) t
    · rw [Fin.append_left]
      simp [s.isLt.le, Nat.succ_le_of_lt s.isLt]
      rfl
    · rw [Fin.append_right]
      by_cases hs : (s : ℕ) = 0
      · simp [hs]
        congr 1
        · refine (congrArg v (Fin.ext hs : s.castSucc = 0)).trans (hp.2.1.symm.trans ?_)
          exact congrArg u (Fin.ext (by simp [Fin.last]))
        · exact congrArg v (Fin.ext (by simp [hs]))
      · simp [show ¬ j + (s : ℕ) ≤ j by omega, show ¬ j + (s : ℕ) + 1 ≤ j by omega]
        congr 2
        exact Fin.ext (by simp only [Fin.val_succ]; omega)

/-- A second iterate lists the first arrow first. -/
theorem iterate_two : ∀ (A : Type) [Ring A] [Algebra (ZMod 2) A] (D : GroundedDGA A Unit)
    (N : TypeDStructure D) (x y z : N.Gen), (∀ w, w ≠ y → N.δ x w = 0) →
      N.iterate 2 x z = PiTensorProduct.tprod (ZMod 2) ![N.δ x y, N.δ y z] := by
  intro A _ _ D N x y z h
  rw [TypeDStructure.iterate, Finset.sum_eq_single ![x, y, z]]
  · rw [if_pos ⟨rfl, rfl⟩]
    refine congrArg _ (funext fun j => ?_)
    fin_cases j <;> rfl
  · intro w _ hw
    split_ifs with e
    · refine MultilinearMap.map_coord_zero _ (0 : Fin 2) ?_
      rw [show w (0 : Fin 2).castSucc = x from e.1]
      refine h _ fun h1 => hw (funext fun j => ?_)
      fin_cases j
      exacts [e.1, h1, e.2]
    · rfl
  · simp

/-- If the structure map is one coefficient times a projection over the ground field, each iterate
is a power of that coefficient times the projection. -/
theorem iterate_succ_of_projection (N : TypeDStructure D) (a : A)
    (p : Matrix N.Gen N.Gen (ZMod 2)) (hp : p * p = p) (hδ : ∀ x y, N.δ x y = p x y • a)
    (k : ℕ) (x y : N.Gen) :
    N.iterate (k + 1) x y = p x y • PiTensorProduct.tprod (ZMod 2) fun _ => a := by
  have h1 : ∀ x y, N.iterate 1 x y = p x y • PiTensorProduct.tprod (ZMod 2) fun _ => a := by
    intro x y
    rw [TypeDStructure.iterate, Finset.sum_eq_single ![x, y]]
    · rw [if_pos ⟨rfl, rfl⟩]
      refine Eq.trans (congrArg _ (funext fun j => ?_))
        ((MultilinearMap.map_smul_univ _ (fun _ => p x y) fun _ => a).trans (by simp))
      rw [Subsingleton.elim j 0]
      exact hδ x y
    · intro w _ hw
      refine if_neg fun h => hw (funext fun j => ?_)
      fin_cases j
      exacts [h.1, h.2]
    · simp
  induction k generalizing y with
  | zero => exact h1 x y
  | succ k ih =>
    rw [← iterate_add]
    simp only [ih, h1, TensorProduct.smul_tmul_smul, map_smul, juxtapose_tprod]
    rw [← Finset.sum_smul, ← Matrix.mul_apply, hp]
    refine congrArg _ (congrArg _ (funext fun j => ?_))
    exact Fin.addCases (fun i => Fin.append_left _ _ i) (fun i => Fin.append_right _ _ i) j

end Iterates

/-- Closed paths do not decide on boundedness, nor does one generator. With the loop of length two
between any two of three generators, and a fourth generator apart, the closed paths cancel modulo
two, and of the paths from one generator to another one is left. -/
theorem exists_closed_cancel_not_bounded : ∃ (A : Type) (_ : Ring A) (_ : Algebra (ZMod 2) A)
    (D : GroundedDGA A (ZMod 2)) (N : TypeDStructure D),
    (∀ k x, N.iterate (k + 1) x x = 0) ∧ (∃ x, ∀ k y, N.iterate (k + 1) x y = 0) ∧
      ¬ N.IsBounded := by
  let p : Matrix (Fin 4) (Fin 4) (ZMod 2) := !![0, 1, 1, 0; 1, 0, 1, 0; 1, 1, 0, 0; 0, 0, 0, 0]
  have hp : p * p = p := by decide +kernel
  let N : TypeDStructure torusDGA :=
    { Gen := Fin 4
      idem _ := 0
      δ x y := p x y • TorusAlgebra.ρ {1, 2}
      idem_mul_δ_mul_idem := by decide
      relation := by
        ext x y : 1
        revert x y
        change ∀ x y : Fin 4, (∑ z : Fin 4, p x z • TorusAlgebra.ρ {1, 2} *
          p z y • TorusAlgebra.ρ {1, 2}) + 0 = 0
        decide +kernel }
  have h := iterate_succ_of_projection N (TorusAlgebra.ρ {1, 2}) p hp fun _ _ => rfl
  refine ⟨TorusAlgebra, _, _, torusDGA, N, fun k x => ?_, ⟨(3 : Fin 4), fun k y => ?_⟩,
    fun hN => ?_⟩
  · rw [h, show p x x = 0 from (by decide : ∀ x, p x x = 0) x, zero_smul]
  · rw [h, show p 3 y = 0 from (by decide : ∀ y, p 3 y = 0) y, zero_smul]
  · obtain ⟨n, hn⟩ := hN (0 : Fin 4)
    have e := hn (n + 1) n.le_succ (1 : Fin 4)
    rw [h, show p 0 1 = 1 from rfl, one_smul] at e
    have e' := congrArg (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra (ZMod 2) (Fin (n + 1))
      (ZMod 2)).compLinearMap fun _ => loopCoefficient)) e
    rw [PiTensorProduct.lift.tprod, map_zero, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply] at e'
    have h1 : loopCoefficient (TorusAlgebra.ρ {1, 2}) = 1 := rfl
    simp [h1] at e'

section Morphisms

variable {A : Type*} [Ring A] [Algebra (ZMod 2) A] {I : Type*} [Fintype I] [DecidableEq I]
  {D : GroundedDGA A I} {N N' : TypeDStructure D}

/-- The differential `m₁` of the left module `A ⊗ N`, on its elements as rows. -/
def moduleDifferential (N : TypeDStructure D) (v : N.Gen → A) : N.Gen → A :=
  v ᵥ* N.δ + fun y => D.d (v y)

omit [Fintype I] [DecidableEq I] in
theorem vector_add_self {G : Type*} (v : G → A) : v + v = 0 := by
  funext y
  rw [Pi.add_apply, Pi.zero_apply, ← two_smul (ZMod 2) (v y), show (2 : ZMod 2) = 0 from rfl,
    zero_smul]

/-- Differentiating the image of a row. -/
theorem d_vecMul {G G' : Type*} [Fintype G] (v : G → A) (f : Matrix G G' A) :
    (fun y => D.d ((v ᵥ* f) y)) = (fun x => D.d (v x)) ᵥ* f + v ᵥ* f.map D.d := by
  funext y
  simp [Matrix.vecMul, dotProduct, map_sum, D.d_mul, Finset.sum_add_distrib]

/-- `m₁` squares to zero. -/
theorem moduleDifferential_sq (v : N.Gen → A) :
    moduleDifferential N (moduleDifferential N v) = 0 := by
  have hd : (fun y => D.d (D.d (v y))) = 0 := funext fun y => D.d_d _
  calc _ = v ᵥ* (N.δ * N.δ) + (fun y => D.d (v y)) ᵥ* N.δ +
        ((fun x => D.d (v x)) ᵥ* N.δ + v ᵥ* N.δ.map D.d + fun y => D.d (D.d (v y))) := by
        rw [moduleDifferential, moduleDifferential, Matrix.add_vecMul, Matrix.vecMul_vecMul,
          ← d_vecMul v N.δ]
        congr 1
        funext y
        simp
    _ = v ᵥ* (N.δ * N.δ + N.δ.map D.d) +
        ((fun y => D.d (v y)) ᵥ* N.δ + (fun y => D.d (v y)) ᵥ* N.δ) := by
        rw [hd, Matrix.vecMul_add]; abel
    _ = 0 := by rw [vector_add_self, N.relation, Matrix.vecMul_zero, add_zero]

/-- `m₁` obeys the Leibniz rule for the left action of the algebra. -/
theorem moduleDifferential_smul (a : A) (v : N.Gen → A) :
    moduleDifferential N (a • v) = D.d a • v + a • moduleDifferential N v := by
  funext y
  simp [moduleDifferential, Matrix.vecMul, dotProduct, D.d_mul, Finset.mul_sum, mul_assoc]
  abel

/-- How far the map `v ↦ v f` is from commuting with `m₁`: by the boundary of `f`. -/
theorem chainDefect (f : Matrix N.Gen N'.Gen A) (v : N.Gen → A) :
    moduleDifferential N v ᵥ* f + moduleDifferential N' (v ᵥ* f) =
      v ᵥ* TypeDStructure.boundary N N' f := by
  rw [moduleDifferential, moduleDifferential, d_vecMul, Matrix.add_vecMul, Matrix.vecMul_vecMul,
    Matrix.vecMul_vecMul, TypeDStructure.boundary, Matrix.vecMul_add, Matrix.vecMul_add]
  calc _ = v ᵥ* (N.δ * f) + v ᵥ* (f * N'.δ) + v ᵥ* f.map D.d +
        ((fun y => D.d (v y)) ᵥ* f + (fun y => D.d (v y)) ᵥ* f) := by abel
    _ = _ := by rw [vector_add_self, add_zero]

/-- The boundary of a compatible map is compatible. -/
theorem isCompatible_boundary {f : Matrix N.Gen N'.Gen A}
    (hf : TypeDStructure.IsCompatible N N' f) :
    TypeDStructure.IsCompatible N N' (TypeDStructure.boundary N N' f) := by
  have hl : N.identity * TypeDStructure.boundary N N' f = TypeDStructure.boundary N N' f := by
    conv_rhs => rw [← TypeDStructure.identity_mul hf, TypeDStructure.boundary_mul,
      (TypeDStructure.isMorphism_identity N).2, Matrix.zero_mul, zero_add]
  have hr : TypeDStructure.boundary N N' f * N'.identity = TypeDStructure.boundary N N' f := by
    conv_rhs => rw [← TypeDStructure.mul_identity hf, TypeDStructure.boundary_mul,
      (TypeDStructure.isMorphism_identity N').2, Matrix.mul_zero, add_zero]
  intro x y
  conv_rhs => rw [← hr, ← hl]
  simp [TypeDStructure.identity, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- A compatible map is determined on the rows supported on the idempotents, the elements of
`A ⊗ N`. -/
theorem eq_of_rows {f g : Matrix N.Gen N'.Gen A} (hf : TypeDStructure.IsCompatible N N' f)
    (hg : TypeDStructure.IsCompatible N N' g)
    (h : ∀ v : N.Gen → A, (∀ x, v x * D.ι (N.idem x) = v x) → v ᵥ* f = v ᵥ* g) : f = g := by
  ext x y
  have hv : ∀ z, (Pi.single x (D.ι (N.idem x)) : N.Gen → A) z * D.ι (N.idem z) =
      (Pi.single x (D.ι (N.idem x)) : N.Gen → A) z := fun z => by
    rcases eq_or_ne z x with rfl | hz
    · simp [D.ι_mul_ι]
    · simp [Pi.single_eq_of_ne hz]
  have e := congrFun (h _ hv) y
  simp only [Matrix.single_vecMul, Pi.smul_apply, Matrix.row_apply, smul_eq_mul] at e
  rwa [← hf x y, ← hg x y, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, D.ι_mul_ι,
    if_pos rfl, hf, hg] at *

/-- The source's induced chain map characterises morphisms: a compatible `f` is a morphism
exactly when `v ↦ v f` commutes with `m₁` on `A ⊗ N`. -/
theorem isMorphism_iff_chainMap {f : Matrix N.Gen N'.Gen A}
    (hf : TypeDStructure.IsCompatible N N' f) :
    TypeDStructure.IsMorphism N N' f ↔ ∀ v : N.Gen → A, (∀ x, v x * D.ι (N.idem x) = v x) →
      moduleDifferential N v ᵥ* f = moduleDifferential N' (v ᵥ* f) := by
  constructor
  · rintro ⟨-, h⟩ v -
    have e := chainDefect (N := N) (N' := N') f v
    rw [h, Matrix.vecMul_zero] at e
    rw [eq_neg_of_add_eq_zero_left e, neg_eq_iff_add_eq_zero, vector_add_self]
  · refine fun h => ⟨hf, eq_of_rows (isCompatible_boundary hf) (fun x y => by simp) fun v hv => ?_⟩
    rw [Matrix.vecMul_zero, ← chainDefect, h v hv, vector_add_self]

/-- A map homotopic to a morphism is a morphism. -/
theorem isMorphism_of_isHomotopic {f g : Matrix N.Gen N'.Gen A}
    (hg : TypeDStructure.IsMorphism N N' g) (h : TypeDStructure.IsHomotopic N N' f g) :
    TypeDStructure.IsMorphism N N' f := by
  obtain ⟨k, hk, e⟩ := h
  rw [sub_eq_iff_eq_add] at e
  subst e
  refine ⟨fun x y => ?_, ?_⟩
  · rw [Matrix.add_apply, mul_add, add_mul, isCompatible_boundary hk, hg.1]
  · rw [TypeDStructure.boundary_add, hg.2, add_zero]
    have hd : ∀ X : Matrix N.Gen N'.Gen A, (X.map D.d).map D.d = 0 := fun X => by
      ext x y; simp [D.d_d]
    suffices hv : ∀ v, v ᵥ* TypeDStructure.boundary N N' (TypeDStructure.boundary N N' k) = 0 by
      ext x y
      simpa using congrFun (hv (Pi.single x 1)) y
    intro v
    rw [← chainDefect]
    have e := chainDefect (N := N) (N' := N') k
    rw [← e v, ← e (moduleDifferential N v), moduleDifferential_sq, Matrix.zero_vecMul]
    have hadd : ∀ u w : N'.Gen → A, moduleDifferential N' (u + w) =
        moduleDifferential N' u + moduleDifferential N' w := fun u w => by
      funext y
      simp [moduleDifferential, Matrix.add_vecMul]
      abel
    rw [hadd, moduleDifferential_sq, add_zero, zero_add, vector_add_self]

/-- The source's notion back: between morphisms, a homotopy is exactly a compatible `h` whose
induced map is a chain homotopy on `A ⊗ N` between the induced chain maps. -/
theorem isHomotopic_iff_chainHomotopy {f g : Matrix N.Gen N'.Gen A}
    (hf : TypeDStructure.IsMorphism N N' f) (hg : TypeDStructure.IsMorphism N N' g) :
    TypeDStructure.IsHomotopic N N' f g ↔ ∃ h, TypeDStructure.IsCompatible N N' h ∧
      ∀ v : N.Gen → A, (∀ x, v x * D.ι (N.idem x) = v x) →
        v ᵥ* f - v ᵥ* g = moduleDifferential N v ᵥ* h + moduleDifferential N' (v ᵥ* h) := by
  constructor
  · rintro ⟨h, hh, e⟩
    exact ⟨h, hh, fun v _ => by rw [chainDefect, ← e, Matrix.vecMul_sub]⟩
  · rintro ⟨h, hh, e⟩
    refine ⟨h, hh, eq_of_rows (fun x y => ?_) (isCompatible_boundary hh) fun v hv => ?_⟩
    · rw [Matrix.sub_apply, mul_sub, sub_mul, hf.1, hg.1]
    · rw [Matrix.vecMul_sub, e v hv, chainDefect]

/-- Homotopy is an equivalence relation, respected by composition with morphisms. -/
theorem isHomotopic_congr {N'' : TypeDStructure D} {f f' : Matrix N.Gen N'.Gen A}
    {g g' : Matrix N'.Gen N''.Gen A} (hf : TypeDStructure.IsMorphism N N' f)
    (hg' : TypeDStructure.IsMorphism N' N'' g') (h : TypeDStructure.IsHomotopic N N' f f')
    (h' : TypeDStructure.IsHomotopic N' N'' g g') :
    TypeDStructure.IsHomotopic N N'' (f' * g') (f * g) :=
  ((h.mul_right hg').symm).trans (h'.mul_left hf).symm

/-- Composites of morphisms are morphisms. -/
theorem isMorphism_mul {N'' : TypeDStructure D} {f : Matrix N.Gen N'.Gen A}
    {g : Matrix N'.Gen N''.Gen A} (hf : TypeDStructure.IsMorphism N N' f)
    (hg : TypeDStructure.IsMorphism N' N'' g) : TypeDStructure.IsMorphism N N'' (f * g) :=
  hf.mul hg

end Morphisms

/-- Morphisms induce chain maps, in this order of multiplication. -/
theorem morphism_chainMap : ∀ (A : Type) [Ring A] [Algebra (ZMod 2) A] (D : GroundedDGA A Unit)
    (N N' : TypeDStructure D) (f : Matrix N.Gen N'.Gen A), TypeDStructure.IsMorphism N N' f →
      ∀ v : N.Gen → A, (v ᵥ* N.δ + fun y => D.d (v y)) ᵥ* f =
        (v ᵥ* f) ᵥ* N'.δ + fun y => D.d ((v ᵥ* f) y) := by
  intro A _ _ D N N' f hf v
  refine (isMorphism_iff_chainMap hf.1).1 hf v fun x => ?_
  rw [show D.ι (N.idem x) = 1 from (Fintype.sum_unique D.ι).symm.trans D.sum_ι, mul_one]

/-- A map homotopic to a morphism is compatible with the idempotents. -/
theorem homotopic_compatible : ∀ (A : Type) [Ring A] [Algebra (ZMod 2) A]
    (D : GroundedDGA A (Fin 2)) (N : TypeDStructure D) (f g : Matrix N.Gen N.Gen A),
    TypeDStructure.IsMorphism N N g → TypeDStructure.IsHomotopic N N f g →
      TypeDStructure.IsCompatible N N f :=
  fun _ _ _ _ _ _ _ hg h => (isMorphism_of_isHomotopic hg h).1

/-- The entries of a map from one arrow to the solid torus. -/
def stepEntry (x : Fin 2) (_ : Fin 1) : TorusAlgebra :=
  if x = 0 then TorusAlgebra.ι 0 else TorusAlgebra.ρ {2}

/-- A morphism that is not an identity: the arrow `ρ₁` followed by `ρ₂` is the loop `ρ₁₂`. -/
theorem step_isMorphism :
    TypeDStructure.IsMorphism oneArrow solidTorus (Matrix.of fun x y => stepEntry x y) := by
  refine ⟨?_, ?_⟩
  · change ∀ (x : Fin 2) (y : Fin 1), TorusAlgebra.ι (![0, 1] x) * stepEntry x y *
      TorusAlgebra.ι 0 = stepEntry x y
    decide
  · ext x y : 1
    revert x y
    change ∀ (x : Fin 2) (y : Fin 1), (∑ z : Fin 2, arrowEntry (TorusAlgebra.ρ {1}) x z * stepEntry z y) +
      (∑ z : Fin 1, stepEntry x z * TorusAlgebra.ρ {1, 2}) + 0 = 0
    decide +kernel

/-- The entries of its first half. -/
def halfEntry (x : Fin 2) (y : Fin 1) : TorusAlgebra :=
  if x = 0 then stepEntry x y else 0

/-- Its first half alone is compatible and is no morphism. -/
theorem half_not_isMorphism :
    TypeDStructure.IsCompatible oneArrow solidTorus
        (Matrix.of fun x y => halfEntry x y) ∧
      ¬ TypeDStructure.IsMorphism oneArrow solidTorus (Matrix.of fun x y => halfEntry x y) := by
  refine ⟨?_, fun h => ?_⟩
  · change ∀ (x : Fin 2) (y : Fin 1), TorusAlgebra.ι (![0, 1] x) *
      halfEntry x y * TorusAlgebra.ι 0 = halfEntry x y
    decide
  · have e : (∑ z : Fin 2, arrowEntry (TorusAlgebra.ρ {1}) 0 z * halfEntry z 0) +
        (∑ z : Fin 1, halfEntry 0 z * TorusAlgebra.ρ {1, 2}) + 0 = 0 :=
      congrFun (congrFun h.2 (0 : Fin 2)) (0 : Fin 1)
    revert e
    decide +kernel

/-- On the solid torus the identity is not null homotopic. -/
theorem solidTorus_not_nullHomotopic : ¬ TypeDStructure.IsHomotopic solidTorus solidTorus solidTorus.identity 0 := by
  rintro ⟨h, hc, e⟩
  have e' := congrArg TorusAlgebra.e₀ (congrFun (congrFun e (0 : Fin 1)) (0 : Fin 1))
  change (1 : ZMod 2) - 0 = _ at e'
  exact absurd e' (by
    change ¬ (_ = TorusAlgebra.e₀ ((TorusAlgebra.ρ {1, 2} * h (0 : Fin 1) (0 : Fin 1) + 0) +
      (h (0 : Fin 1) (0 : Fin 1) * TorusAlgebra.ρ {1, 2} + 0) + 0))
    simp [TorusAlgebra.mul_def, TorusAlgebra.add_def, TorusAlgebra.zero_def, TorusAlgebra.ρ])

end BorderedFloer.TypeDStructureTest
