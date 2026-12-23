/-
Khovanov's matrices on formal combinations of cobordisms with coefficients in a commutative ring.
-/
import Canon.Lemmas.BarNatan.KhovanovFunctor
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Khovanov's matrices over a commutative ring

`Cobordism.khovanovMatrix` gives every formal integral combination of cobordisms between two
smoothings without boundary points the matrix of Khovanov's topological field theory.  Here the
same matrices are formed for formal combinations with coefficients in a commutative ring `R`,
that is, for the morphisms of the `R`-linear envelope `Free R (Cob3 0)`: they are functorial,
they are compatible with the change of coefficients from `ℤ` to `R`, hence vanish on the
combinations that the local relations `S`, `T` and `4Tu` set to zero, and they vanish on every
cobordism that has a component of genus greater than `1`.

## Main definitions and results

* `BarNatan.Cob3.khovanovMatrixOver R O O'`: the matrix of a formal `R`-linear combination.
* `BarNatan.Cob3.khovanovMatrixOver_comp`, `BarNatan.Cob3.khovanovMatrixOver_id`: functoriality.
* `BarNatan.Cob3.changeCoeff R k`: the functor `Free ℤ (Cob3 k) ⥤ Free R (Cob3 k)` that reads an
  integral combination of cobordisms as a combination with coefficients in `R`.
* `BarNatan.Cob3.khovanovMatrixOver_changeCoeff`: compatibility with the change of coefficients.
* `BarNatan.Cobordism.khovanovEntry_eq_zero_of_genus`: the matrix of a cobordism with a
  component of genus greater than `1` is zero.
-/

open CategoryTheory

namespace BarNatan

namespace Cobordism

variable {O O' O'' : Smoothing 0}

/-- A component of genus greater than `1` contributes the factor `0`. -/
theorem markFactor_eq_zero_of_one_lt {g : ℕ} (hg : 1 < g) (m : ℕ) : markFactor g m = 0 :=
  if_neg (by omega)

/-- The matrix of a cobordism with a component of genus greater than `1`, with or without
boundary, is zero. -/
theorem khovanovEntry_eq_zero_of_genus (C : Cobordism O O')
    (h : (∃ x, 1 < C.genus x) ∨ ∃ g ∈ C.closed, 1 < g) (S : Finset O.Loop)
    (S' : Finset O'.Loop) : khovanovEntry C S S' = 0 := by
  rcases h with ⟨x, hx⟩ | ⟨g, hg, hg1⟩
  · refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_image_of_mem C.cls
      (Finset.mem_univ x)) ?_) _
    refine markFactor_eq_zero_of_one_lt (lt_of_lt_of_le hx ?_) _
    exact Finset.le_sup (f := C.genus) (Finset.mem_filter.2 ⟨Finset.mem_univ x, C.rel.refl x⟩)
  · exact mul_eq_zero_of_right _ (Multiset.prod_eq_zero
      (Multiset.mem_map.2 ⟨g, hg, markFactor_eq_zero_of_one_lt hg1 0⟩))

variable (R : Type) [CommRing R]

/-- The matrix of Khovanov's topological field theory on a formal combination, with coefficients
in `R`, of cobordisms between two smoothings without boundary points. -/
noncomputable def khovanovMatrixOver (O O' : Smoothing 0) :
    (Cobordism O O' →₀ R) →+ Matrix (Finset O.Loop) (Finset O'.Loop) R :=
  (Finsupp.linearCombination R fun C : Cobordism O O' =>
    (Matrix.of (khovanovEntry C)).map (Int.cast : ℤ → R)).toAddMonoidHom

variable {R}

/-- The matrix of a multiple of a cobordism. -/
theorem khovanovMatrixOver_single (C : Cobordism O O') (r : R) :
    khovanovMatrixOver R O O' (Finsupp.single C r) =
      r • (Matrix.of (khovanovEntry C)).map (Int.cast : ℤ → R) :=
  Finsupp.linearCombination_single R r C

/-- The matrix of a composite of formal combinations of cobordisms is the product of their
matrices. -/
theorem khovanovMatrixOver_comp (f : Cobordism O O' →₀ R) (g : Cobordism O' O'' →₀ R) :
    khovanovMatrixOver R O O''
        (f.sum fun C r => g.sum fun C' s => Finsupp.single (C.comp C') (r * s)) =
      khovanovMatrixOver R O O' f * khovanovMatrixOver R O' O'' g := by
  induction f using Finsupp.induction_linear with
  | zero => rw [Finsupp.sum_zero_index, map_zero, map_zero, Matrix.zero_mul]
  | add f₁ f₂ h₁ h₂ =>
    rw [Finsupp.sum_add_index' (fun C => by simp) (fun C r₁ r₂ => by
      simp only [add_mul, Finsupp.single_add]
      exact Finsupp.sum_add), map_add, map_add, Matrix.add_mul, h₁, h₂]
  | single C r =>
    rw [Finsupp.sum_single_index (by simp)]
    induction g using Finsupp.induction_linear with
    | zero => rw [Finsupp.sum_zero_index, map_zero, map_zero, Matrix.mul_zero]
    | add g₁ g₂ h₁ h₂ =>
      rw [Finsupp.sum_add_index' (fun C' => by simp) (fun C' s₁ s₂ => by
        rw [mul_add, Finsupp.single_add]), map_add, map_add, Matrix.mul_add, h₁, h₂]
    | single C' s =>
      rw [Finsupp.sum_single_index (by simp), khovanovMatrixOver_single,
        khovanovMatrixOver_single, khovanovMatrixOver_single, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul]
      congr 1
      ext S S''
      rw [Matrix.mul_apply]
      change ((khovanovEntry (C.comp C') S S'' : ℤ) : R) =
        ∑ S', (khovanovEntry C S S' : R) * (khovanovEntry C' S' S'' : R)
      rw [khovanovEntry_comp, Int.cast_sum]
      exact Finset.sum_congr rfl fun S' _ => Int.cast_mul _ _

/-- The matrix of a product cobordism is the identity matrix. -/
theorem khovanovMatrixOver_single_id (O : Smoothing 0) :
    khovanovMatrixOver R O O (Finsupp.single (Cobordism.id O) 1) = 1 := by
  rw [khovanovMatrixOver_single, one_smul]
  ext S S'
  change ((khovanovEntry (Cobordism.id O) S S' : ℤ) : R) = _
  rw [khovanovEntry_id, Matrix.one_apply]
  split_ifs <;> simp

end Cobordism

namespace Cob3

variable (R : Type) [CommRing R] {k : ℕ}

/-- The matrix of Khovanov's topological field theory on a morphism of the `R`-linear envelope
of the category of cobordisms between smoothings without boundary points. -/
noncomputable def khovanovMatrixOver (O O' : Smoothing 0) :
    ((Free.embedding R (Cob3 0)).obj (Cob3.of O) ⟶ (Free.embedding R (Cob3 0)).obj (Cob3.of O')) →+
      Matrix (Finset O.Loop) (Finset O'.Loop) R :=
  Cobordism.khovanovMatrixOver R O O'

variable {R}

/-- The matrix of a cobordism has Khovanov's entries. -/
theorem khovanovMatrixOver_map {O O' : Smoothing 0} (C : Cobordism O O') (S : Finset O.Loop)
    (S' : Finset O'.Loop) :
    khovanovMatrixOver R O O' ((Free.embedding R (Cob3 0)).map (Cob3.homMk C)) S S' =
      (Cobordism.khovanovEntry C S S' : R) := by
  change Cobordism.khovanovMatrixOver R O O' (Finsupp.single C 1) S S' = _
  rw [Cobordism.khovanovMatrixOver_single, one_smul]
  rfl

/-- Khovanov's matrices are functorial. -/
theorem khovanovMatrixOver_comp {O O' O'' : Smoothing 0}
    (f : (Free.embedding R (Cob3 0)).obj (Cob3.of O) ⟶ (Free.embedding R (Cob3 0)).obj (Cob3.of O'))
    (g : (Free.embedding R (Cob3 0)).obj (Cob3.of O') ⟶
      (Free.embedding R (Cob3 0)).obj (Cob3.of O'')) :
    khovanovMatrixOver R O O'' (f ≫ g) =
      khovanovMatrixOver R O O' f * khovanovMatrixOver R O' O'' g :=
  Cobordism.khovanovMatrixOver_comp f g

/-- The matrix of an identity is the identity matrix. -/
theorem khovanovMatrixOver_id (O : Smoothing 0) :
    khovanovMatrixOver R O O (𝟙 ((Free.embedding R (Cob3 0)).obj (Cob3.of O))) = 1 :=
  Cobordism.khovanovMatrixOver_single_id O

/-- Khovanov's matrices are linear in the coefficients. -/
theorem khovanovMatrixOver_smul {O O' : Smoothing 0} (r : R)
    (f : (Free.embedding R (Cob3 0)).obj (Cob3.of O) ⟶
      (Free.embedding R (Cob3 0)).obj (Cob3.of O')) :
    khovanovMatrixOver R O O' (r • f) = r • khovanovMatrixOver R O O' f :=
  (Finsupp.linearCombination R fun C : Cobordism O O' =>
    (Matrix.of (Cobordism.khovanovEntry C)).map (Int.cast : ℤ → R)).map_smul r f

variable (R)

/-- The change of coefficients: the functor from the formal integral combinations of cobordisms
to the formal combinations with coefficients in `R` that is the identity on smoothings and on
cobordisms. -/
noncomputable def changeCoeff (k : ℕ) : Free ℤ (Cob3 k) ⥤ Free R (Cob3 k) :=
  Free.lift ℤ (Free.embedding R (Cob3 k))

variable {R}

/-- The change of coefficients is additive. -/
instance changeCoeff_additive (k : ℕ) : (changeCoeff R k).Additive :=
  Free.lift_additive ℤ (Free.embedding R (Cob3 k))

/-- The change of coefficients keeps a cobordism. -/
theorem changeCoeff_map_freeMk {O O' : Smoothing k} (C : Cobordism O O') :
    (changeCoeff R k).map (Cob3.freeMk C) = (Free.embedding R (Cob3 k)).map (Cob3.homMk C) :=
  (Free.lift_map_single ℤ (Free.embedding R (Cob3 k)) (Cob3.homMk C) 1).trans (one_smul _ _)

/-- The change of coefficients of a multiple of a cobordism. -/
theorem changeCoeff_map_single {O O' : Smoothing k} (C : Cobordism O O') (n : ℤ) :
    (changeCoeff R k).map (X := Cob3.freeOf O) (Y := Cob3.freeOf O')
        (Finsupp.single (Cob3.homMk C) n) =
      n • (Free.embedding R (Cob3 k)).map (Cob3.homMk C) :=
  Free.lift_map_single ℤ (Free.embedding R (Cob3 k)) (Cob3.homMk C) n

/-- Khovanov's matrices are compatible with the change of coefficients. -/
theorem khovanovMatrixOver_changeCoeff {O O' : Smoothing 0}
    (f : Cob3.freeOf O ⟶ Cob3.freeOf O') :
    khovanovMatrixOver R O O' ((changeCoeff R 0).map f) =
      (Cob3.khovanovMatrix O O' f).map (Int.cast : ℤ → R) := by
  have key : (khovanovMatrixOver R O O').comp
      ((changeCoeff R 0).mapAddHom (X := Cob3.freeOf O) (Y := Cob3.freeOf O')) =
      (Int.castAddHom R).mapMatrix.comp (Cob3.khovanovMatrix O O') := by
    refine Finsupp.addHom_ext fun C n => ?_
    refine (congrArg (khovanovMatrixOver R O O')
      (changeCoeff_map_single (R := R) (Cob3.cob C) n)).trans ?_
    refine (map_zsmul (khovanovMatrixOver R O O') n _).trans ?_
    refine Matrix.ext fun S S' => ?_
    refine (congrArg (n • ·) (khovanovMatrixOver_map (R := R) (Cob3.cob C) S S')).trans ?_
    refine Eq.trans ?_ (congrArg (Int.cast : ℤ → R)
      (Cobordism.khovanovMatrix_single_apply (Cob3.cob C) n S S')).symm
    rw [Int.cast_mul, zsmul_eq_mul]
  exact DFunLike.congr_fun key f

/-- Khovanov's matrices vanish on the combinations of cobordisms that the local relations `S`,
`T` and `4Tu` set to zero, read with coefficients in `R`. -/
theorem khovanovMatrixOver_eq_zero_of_mem_localGen {O O' : Smoothing 0}
    {x : Cob3.freeOf O ⟶ Cob3.freeOf O'} (hx : x ∈ localGen O O') :
    khovanovMatrixOver R O O' ((changeCoeff R 0).map x) = 0 := by
  rw [khovanovMatrixOver_changeCoeff, Cob3.khovanovMatrix_eq_zero_of_mem_localGen hx]
  ext S S'
  simp

/-- Khovanov's matrices vanish on a cobordism with a component of genus greater than `1`. -/
theorem khovanovMatrixOver_eq_zero_of_genus {O O' : Smoothing 0} (C : Cobordism O O')
    (h : (∃ x, 1 < C.genus x) ∨ ∃ g ∈ C.closed, 1 < g) :
    khovanovMatrixOver R O O' ((Free.embedding R (Cob3 0)).map (Cob3.homMk C)) = 0 := by
  ext S S'
  rw [khovanovMatrixOver_map, Cobordism.khovanovEntry_eq_zero_of_genus C h, Int.cast_zero]
  rfl

/-! ### Coefficients with `2` inverted -/

/-- The integers embed in the integers with `2` inverted. -/
theorem intCast_injective_away_two :
    Function.Injective (Int.cast : ℤ → Localization.Away (2 : ℤ)) := by
  have h : Function.Injective (algebraMap ℤ (Localization.Away (2 : ℤ))) :=
    IsLocalization.injective (Localization.Away (2 : ℤ)) (M := Submonoid.powers (2 : ℤ))
      (powers_le_nonZeroDivisors_of_noZeroDivisors (by norm_num))
  intro a b hab
  exact h (by rwa [eq_intCast, eq_intCast])

/-- The number `2` is invertible in the integers with `2` inverted. -/
theorem exists_two_mul_eq_one_away_two : ∃ c : Localization.Away (2 : ℤ), c + c = 1 := by
  obtain ⟨c, hc⟩ := (IsLocalization.Away.algebraMap_isUnit (2 : ℤ)
    (S := Localization.Away (2 : ℤ))).exists_left_inv
  refine ⟨c, ?_⟩
  rw [← two_mul, mul_comm, ← hc]
  simp

/-! ### Quotients of the envelope -/

/-- Two formal combinations of cobordisms whose difference lies in the two-sided ideal generated
by combinations on which Khovanov's matrices vanish have the same matrix. -/
theorem khovanovMatrixOver_eq_of_sub_mem_closure
    (gen : ∀ P P' : Smoothing 0, Set ((Free.embedding R (Cob3 0)).obj (Cob3.of P) ⟶
      (Free.embedding R (Cob3 0)).obj (Cob3.of P')))
    (hgen : ∀ (P P' : Smoothing 0) (x : (Free.embedding R (Cob3 0)).obj (Cob3.of P) ⟶
      (Free.embedding R (Cob3 0)).obj (Cob3.of P')), x ∈ gen P P' → khovanovMatrixOver R P P' x = 0)
    {O O' : Smoothing 0}
    (f g : (Free.embedding R (Cob3 0)).obj (Cob3.of O) ⟶
      (Free.embedding R (Cob3 0)).obj (Cob3.of O'))
    (h : f - g ∈ AddSubgroup.closure {y : (Free.embedding R (Cob3 0)).obj (Cob3.of O) ⟶
      (Free.embedding R (Cob3 0)).obj (Cob3.of O') | ∃ (P P' : Smoothing 0)
      (a : (Free.embedding R (Cob3 0)).obj (Cob3.of O) ⟶
        (Free.embedding R (Cob3 0)).obj (Cob3.of P))
      (x : (Free.embedding R (Cob3 0)).obj (Cob3.of P) ⟶
        (Free.embedding R (Cob3 0)).obj (Cob3.of P'))
      (b : (Free.embedding R (Cob3 0)).obj (Cob3.of P') ⟶
        (Free.embedding R (Cob3 0)).obj (Cob3.of O')), x ∈ gen P P' ∧ y = a ≫ x ≫ b}) :
    khovanovMatrixOver R O O' f = khovanovMatrixOver R O O' g := by
  rw [← sub_eq_zero, ← map_sub]
  refine AddSubgroup.closure_induction
    (p := fun y _ => khovanovMatrixOver R O O' y = 0) ?_ ?_ ?_ ?_ h
  · rintro y ⟨P, P', a, x, b, hx, rfl⟩
    rw [khovanovMatrixOver_comp, khovanovMatrixOver_comp, hgen P P' x hx, Matrix.zero_mul,
      Matrix.mul_zero]
  · exact map_zero _
  · intro y z _ _ hy hz
    rw [map_add, hy, hz, add_zero]
  · intro y _ hy
    rw [map_neg, hy, neg_zero]

section Quotient

variable (r : HomRel (Free R (Cob3 0))) [Congruence r]

/-- The matrix of a morphism of a quotient of the envelope: the matrix of a formal combination
of cobordisms that represents it. -/
noncomputable def khovanovMatrixQuot (O O' : Smoothing 0)
    (f : (CategoryTheory.Quotient.functor r).obj ((Free.embedding R (Cob3 0)).obj (Cob3.of O)) ⟶
      (CategoryTheory.Quotient.functor r).obj ((Free.embedding R (Cob3 0)).obj (Cob3.of O'))) :
    Matrix (Finset O.Loop) (Finset O'.Loop) R :=
  khovanovMatrixOver R O O' ((CategoryTheory.Quotient.functor r).map_surjective f).choose

variable {r}
variable (hr : ∀ (O O' : Smoothing 0)
  (f g : (Free.embedding R (Cob3 0)).obj (Cob3.of O) ⟶
    (Free.embedding R (Cob3 0)).obj (Cob3.of O')),
  r f g → khovanovMatrixOver R O O' f = khovanovMatrixOver R O O' g)

include hr

/-- The matrix of the class of a formal combination of cobordisms is its matrix, when related
combinations have the same matrix. -/
theorem khovanovMatrixQuot_map {O O' : Smoothing 0}
    (c : (Free.embedding R (Cob3 0)).obj (Cob3.of O) ⟶
      (Free.embedding R (Cob3 0)).obj (Cob3.of O')) :
    khovanovMatrixQuot r O O' ((CategoryTheory.Quotient.functor r).map c) =
      khovanovMatrixOver R O O' c :=
  hr O O' _ _ ((CategoryTheory.Quotient.functor_map_eq_iff r _ _).1
    ((CategoryTheory.Quotient.functor r).map_surjective
      ((CategoryTheory.Quotient.functor r).map c)).choose_spec)

/-- The matrix of an identity of the quotient is the identity matrix. -/
theorem khovanovMatrixQuot_id (O : Smoothing 0) :
    khovanovMatrixQuot r O O
      (𝟙 ((CategoryTheory.Quotient.functor r).obj ((Free.embedding R (Cob3 0)).obj (Cob3.of O)))) =
      1 := by
  rw [← (CategoryTheory.Quotient.functor r).map_id, khovanovMatrixQuot_map hr,
    khovanovMatrixOver_id]

/-- The matrices of the morphisms of the quotient are functorial. -/
theorem khovanovMatrixQuot_comp {O O' O'' : Smoothing 0}
    (f : (CategoryTheory.Quotient.functor r).obj ((Free.embedding R (Cob3 0)).obj (Cob3.of O)) ⟶
      (CategoryTheory.Quotient.functor r).obj ((Free.embedding R (Cob3 0)).obj (Cob3.of O')))
    (g : (CategoryTheory.Quotient.functor r).obj ((Free.embedding R (Cob3 0)).obj (Cob3.of O')) ⟶
      (CategoryTheory.Quotient.functor r).obj ((Free.embedding R (Cob3 0)).obj (Cob3.of O''))) :
    khovanovMatrixQuot r O O'' (f ≫ g) =
      khovanovMatrixQuot r O O' f * khovanovMatrixQuot r O' O'' g := by
  obtain ⟨c, rfl⟩ := (CategoryTheory.Quotient.functor r).map_surjective f
  obtain ⟨c', rfl⟩ := (CategoryTheory.Quotient.functor r).map_surjective g
  rw [← (CategoryTheory.Quotient.functor r).map_comp, khovanovMatrixQuot_map hr,
    khovanovMatrixQuot_map hr, khovanovMatrixQuot_map hr, khovanovMatrixOver_comp]

/-- The matrices of the morphisms of the quotient are additive. -/
theorem khovanovMatrixQuot_add [Preadditive (CategoryTheory.Quotient r)]
    [(CategoryTheory.Quotient.functor r).Additive] {O O' : Smoothing 0}
    (f g : (CategoryTheory.Quotient.functor r).obj ((Free.embedding R (Cob3 0)).obj (Cob3.of O)) ⟶
      (CategoryTheory.Quotient.functor r).obj ((Free.embedding R (Cob3 0)).obj (Cob3.of O'))) :
    khovanovMatrixQuot r O O' (f + g) =
      khovanovMatrixQuot r O O' f + khovanovMatrixQuot r O O' g := by
  obtain ⟨c, rfl⟩ := (CategoryTheory.Quotient.functor r).map_surjective f
  obtain ⟨c', rfl⟩ := (CategoryTheory.Quotient.functor r).map_surjective g
  rw [← (CategoryTheory.Quotient.functor r).map_add, khovanovMatrixQuot_map hr,
    khovanovMatrixQuot_map hr, khovanovMatrixQuot_map hr, map_add]

end Quotient

end Cob3

end BarNatan
