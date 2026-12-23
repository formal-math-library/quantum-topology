import Canon.CategoryTheory.Monoidal.Symmetric.Super
import Mathlib.LinearAlgebra.Matrix.Notation

noncomputable section

open DirectSum

namespace GeneralLinearWidening

section Even

variable (k : Type*) [Field k] (V : Type*) [AddCommGroup V] [Module k V]

/-- The purely even `ZMod 2`-grading on a `k`-module: `V₀ = V`, `V₁ = 0`.

See more: EGNO, Tensor categories, Exercise 9.11.12(i), pdf p. 321.
Catalogue: qt-def-general-linear-supergroup. -/
def evenGrading : ZMod 2 → Submodule k V := fun i => if i = 0 then ⊤ else ⊥

/-- The even part of the purely even grading is everything.

See more: EGNO, Tensor categories, Exercise 9.11.12(i), pdf p. 321.
Catalogue: qt-def-general-linear-supergroup. -/
theorem evenGrading_zero : evenGrading k V 0 = ⊤ := if_pos rfl

/-- The odd part of the purely even grading is zero.

See more: EGNO, Tensor categories, Exercise 9.11.12(i), pdf p. 321.
Catalogue: qt-def-general-linear-supergroup. -/
theorem evenGrading_one : evenGrading k V 1 = ⊥ := if_neg (by decide)

variable {k V}

/-- Every vector is even for the purely even grading.

See more: EGNO, Tensor categories, Exercise 9.11.12(i), pdf p. 321.
Catalogue: qt-def-general-linear-supergroup. -/
theorem mem_evenGrading_zero (x : V) : x ∈ evenGrading k V 0 := by
  rw [evenGrading_zero]; trivial

/-- Every vector lies in degree `i` when `i = 0`.

See more: EGNO, Tensor categories, Exercise 9.11.12(i), pdf p. 321.
Catalogue: qt-def-general-linear-supergroup. -/
theorem mem_evenGrading_of_eq_zero {i : ZMod 2} (hi : i = 0) (x : V) :
    x ∈ evenGrading k V i := by
  subst hi; exact mem_evenGrading_zero x

/-- The only odd vector of the purely even grading is `0`.

See more: EGNO, Tensor categories, Exercise 9.11.12(i), pdf p. 321.
Catalogue: qt-def-general-linear-supergroup. -/
theorem eq_zero_of_mem_evenGrading_one {x : V} (h : x ∈ evenGrading k V 1) : x = 0 := by
  rwa [evenGrading_one, Submodule.mem_bot] at h

/-- The two residues mod `2`.

See more: EGNO, Tensor categories, Exercise 9.11.12(i), pdf p. 321.
Catalogue: qt-def-general-linear-supergroup. -/
theorem zmod_two_cases (i : ZMod 2) : i = 0 ∨ i = 1 := by revert i; decide

/-- Additivity of the degree-`0` inclusion, in the form the decomposition needs.

See more: EGNO, Tensor categories, Exercise 9.11.12(i), pdf p. 321.
Catalogue: qt-def-general-linear-supergroup. -/
theorem of_even_add (x y : V) :
    DirectSum.of (fun i => ↥(evenGrading k V i)) 0 ⟨x + y, mem_evenGrading_zero _⟩ =
      DirectSum.of (fun i => ↥(evenGrading k V i)) 0 ⟨x, mem_evenGrading_zero x⟩ +
        DirectSum.of (fun i => ↥(evenGrading k V i)) 0 ⟨y, mem_evenGrading_zero y⟩ :=
  map_add _ (⟨x, mem_evenGrading_zero x⟩ : evenGrading k V 0) ⟨y, mem_evenGrading_zero y⟩

/-- The purely even grading is a decomposition: `x ↦ x` in degree `0`.

See more: EGNO, Tensor categories, Exercise 9.11.12(i), pdf p. 321.
Catalogue: qt-def-general-linear-supergroup. -/
instance evenGrading.decomposition : Decomposition (evenGrading k V) where
  decompose' x := DirectSum.of (fun i => ↥(evenGrading k V i)) 0 ⟨x, mem_evenGrading_zero x⟩
  left_inv x := by simp [DirectSum.coeAddMonoidHom_of]
  right_inv y := by
    induction y using DirectSum.induction_on with
    | zero =>
      rw [map_zero]
      exact (congrArg (DirectSum.of (fun i => ↥(evenGrading k V i)) 0) (Subtype.ext rfl)).trans
        (map_zero _)
    | of i a =>
      rw [DirectSum.coeAddMonoidHom_of]
      rcases zmod_two_cases i with rfl | rfl
      · exact congrArg (DirectSum.of (fun i => ↥(evenGrading k V i)) 0) (Subtype.coe_eta a _)
      · obtain rfl : a = 0 := Subtype.ext (eq_zero_of_mem_evenGrading_one a.2)
        exact (congrArg (DirectSum.of (fun i => ↥(evenGrading k V i)) 0) (Subtype.ext rfl)).trans
          ((map_zero _).trans (map_zero _).symm)
    | add a b ha hb =>
      rw [map_add]
      dsimp only at ha hb ⊢
      rw [of_even_add, ha, hb]

end Even

section EvenAlgebra

variable (k : Type*) [Field k] (A : Type*) [Ring A] [Algebra k A]

/-- The purely even grading of any (not necessarily commutative) algebra is multiplicative.

See more: EGNO, Tensor categories, Exercise 9.11.12(i), pdf p. 321.
Catalogue: qt-def-general-linear-supergroup. -/
instance evenGrading.gradedMonoid : SetLike.GradedMonoid (evenGrading k A) where
  one_mem := mem_evenGrading_zero 1
  mul_mem i j a b ha hb := by
    rcases zmod_two_cases i with rfl | rfl
    · rcases zmod_two_cases j with rfl | rfl
      · rw [add_zero]; exact mem_evenGrading_zero _
      · rw [eq_zero_of_mem_evenGrading_one hb, mul_zero]; exact zero_mem _
    · rw [eq_zero_of_mem_evenGrading_one ha, zero_mul]; exact zero_mem _

/-- The purely even grading of any algebra is an algebra grading.

See more: EGNO, Tensor categories, Exercise 9.11.12(i), pdf p. 321.
Catalogue: qt-def-general-linear-supergroup. -/
instance evenGrading.gradedAlgebra : GradedAlgebra (evenGrading k A) where
  toGradedMonoid := inferInstance
  toDecomposition := inferInstance

variable {k A}

/-- With no odd block (`n = 0`) and `R` purely even, every matrix is even.

See more: EGNO, Tensor categories, Exercise 9.11.12(i), pdf p. 321.
Catalogue: qt-def-general-linear-supergroup. -/
theorem isSuperEven_evenGrading {m : ℕ} (M : Matrix (Fin m ⊕ Fin 0) (Fin m ⊕ Fin 0) A) :
    Matrix.IsSuperEven (evenGrading k A) M := by
  rintro (i | i) (j | j)
  · exact mem_evenGrading_of_eq_zero (by simp) _
  · exact j.elim0
  · exact i.elim0
  · exact i.elim0

/-- Over a purely even `R`, every invertible `(m|0)` matrix is a point of `GL_{m|0}(R)`.

See more: EGNO, Tensor categories, Exercise 9.11.12(i), pdf p. 321.
Catalogue: qt-def-general-linear-supergroup. -/
theorem mem_generalLinearSupergroup_evenGrading {m : ℕ}
    (U : (Matrix (Fin m ⊕ Fin 0) (Fin m ⊕ Fin 0) A)ˣ) :
    U ∈ Matrix.generalLinearSupergroup (evenGrading k A) m 0 :=
  show Matrix.IsSuperEven (evenGrading k A) U.1 ∧ Matrix.IsSuperEven (evenGrading k A) (U⁻¹).1
    from ⟨isSuperEven_evenGrading _, isSuperEven_evenGrading _⟩

end EvenAlgebra

section Instance

/-- The ring `R = M₂(ℚ)`, graded purely even: a `ZMod 2`-graded `ℚ`-algebra that is not
supercommutative.
See more: EGNO, Tensor categories, Exercise 9.11.12(i), pdf p. 321.
Catalogue: qt-def-general-linear-supergroup. -/
abbrev M2 : Type := Matrix (Fin 2) (Fin 2) ℚ

/-- The unit `u = [[1, 1], [0, 1]]` of `M₂(ℚ)`, with inverse `[[1, -1], [0, 1]]`.
See more: EGNO, Tensor categories, Exercise 9.11.12(i), pdf p. 321.
Catalogue: qt-def-general-linear-supergroup. -/
def uUnit : M2ˣ where
  val := !![1, 1; 0, 1]
  inv := !![1, -1; 0, 1]
  val_inv := by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num
  inv_val := by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num

/-- The unit `v = [[1, 0], [1, 1]]` of `M₂(ℚ)`, with inverse `[[1, 0], [-1, 1]]`.
See more: EGNO, Tensor categories, Exercise 9.11.12(i), pdf p. 321.
Catalogue: qt-def-general-linear-supergroup. -/
def vUnit : M2ˣ where
  val := !![1, 0; 1, 1]
  inv := !![1, 0; -1, 1]
  val_inv := by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num
  inv_val := by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num

/-- `u` and `v` do not commute: `(uv)₀₀ = 2`, `(vu)₀₀ = 1`.
See more: EGNO, Tensor categories, Exercise 9.11.12(i), pdf p. 321.
Catalogue: qt-def-general-linear-supergroup. -/
theorem u_mul_v_ne : (uUnit : M2) * vUnit ≠ (vUnit : M2) * uUnit := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp only [uUnit, vUnit, Matrix.mul_fin_two] at h00
  norm_num at h00

/-- The `1 × 1` super matrix `[w]` (`m = 1`, `n = 0`) of a unit `w` of `R`.
See more: EGNO, Tensor categories, Exercise 9.11.12(i), pdf p. 321.
Catalogue: qt-def-general-linear-supergroup. -/
def pt (w : M2ˣ) : (Matrix (Fin 1 ⊕ Fin 0) (Fin 1 ⊕ Fin 0) M2)ˣ :=
  Units.map (Matrix.scalar (Fin 1 ⊕ Fin 0) : M2 →+* _).toMonoidHom w

/-- FACT (1): the point `[u]` lies in `GL_{1|0}(M₂(ℚ))`, the declaration evaluated at a ring that
the source's supercommutativity excludes.
See more: EGNO, Tensor categories, Exercise 9.11.12(i), pdf p. 321.
Catalogue: qt-def-general-linear-supergroup. -/
theorem pt_u_mem : pt uUnit ∈ Matrix.generalLinearSupergroup (evenGrading ℚ M2) 1 0 :=
  mem_generalLinearSupergroup_evenGrading _

/-- The points `[u]`, `[v]` of `GL_{1|0}(M₂(ℚ))` do not commute; over a supercommutative `R`,
`GL_{1|0}(R) = R₀ˣ` is commutative.
See more: EGNO, Tensor categories, Exercise 9.11.12(i), pdf p. 321.
Catalogue: qt-def-general-linear-supergroup. -/
theorem pt_u_mul_pt_v_ne :
    pt uUnit ∈ Matrix.generalLinearSupergroup (evenGrading ℚ M2) 1 0 ∧
      pt vUnit ∈ Matrix.generalLinearSupergroup (evenGrading ℚ M2) 1 0 ∧
      pt uUnit * pt vUnit ≠ pt vUnit * pt uUnit := by
  refine ⟨pt_u_mem, mem_generalLinearSupergroup_evenGrading _, fun h => u_mul_v_ne ?_⟩
  have h' := congrArg (fun W : (Matrix (Fin 1 ⊕ Fin 0) (Fin 1 ⊕ Fin 0) M2)ˣ =>
    (W : Matrix (Fin 1 ⊕ Fin 0) (Fin 1 ⊕ Fin 0) M2) (.inl 0) (.inl 0)) h
  simpa [pt, Matrix.mul_apply] using h'

/-- FACT (2): the purely even grading of `M₂(ℚ)` is not supercommutative (`uv ≠ vu` with `u`,
`v` even): the source's assumption on `R` fails at the instance of FACT (1).
See more: EGNO, Tensor categories, Exercise 9.11.12(i), pdf p. 321.
Catalogue: qt-def-general-linear-supergroup. -/
theorem not_isSupercommutative_M2 :
    ¬ GradedAlgebra.IsSupercommutative (evenGrading ℚ M2) := by
  intro h
  have := h 0 0 (uUnit : M2) vUnit (mem_evenGrading_zero _) (mem_evenGrading_zero _)
  rw [ZMod.val_zero, mul_zero, pow_zero, one_mul] at this
  exact u_mul_v_ne this

end Instance

end GeneralLinearWidening
