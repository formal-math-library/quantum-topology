import Canon.CategoryTheory.Monoidal.Symmetric.Super
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Algebra.Field.ZMod

noncomputable section

open DirectSum TensorProduct

namespace RepGzWidening

section Even

variable (k : Type*) [Field k] (V : Type*) [AddCommGroup V] [Module k V]

/-- The purely even `ZMod 2`-grading on a `k`-module: `V₀ = V`, `V₁ = 0`.

See more: EGNO, Tensor categories, §9.11, prose before Theorem 9.11.9, pdf p. 320.
Catalogue: qt-def-rep-g-z. -/
def evenGrading : ZMod 2 → Submodule k V := fun i => if i = 0 then ⊤ else ⊥

/-- The even part of the purely even grading is everything.

See more: EGNO, Tensor categories, §9.11, prose before Theorem 9.11.9, pdf p. 320.
Catalogue: qt-def-rep-g-z. -/
theorem evenGrading_zero : evenGrading k V 0 = ⊤ := if_pos rfl

/-- The odd part of the purely even grading is zero.

See more: EGNO, Tensor categories, §9.11, prose before Theorem 9.11.9, pdf p. 320.
Catalogue: qt-def-rep-g-z. -/
theorem evenGrading_one : evenGrading k V 1 = ⊥ := if_neg (by decide)

variable {k V}

/-- Every vector is even for the purely even grading.

See more: EGNO, Tensor categories, §9.11, prose before Theorem 9.11.9, pdf p. 320.
Catalogue: qt-def-rep-g-z. -/
theorem mem_evenGrading_zero (x : V) : x ∈ evenGrading k V 0 := by
  rw [evenGrading_zero]; trivial

/-- Every vector lies in degree `i` when `i = 0`.

See more: EGNO, Tensor categories, §9.11, prose before Theorem 9.11.9, pdf p. 320.
Catalogue: qt-def-rep-g-z. -/
theorem mem_evenGrading_of_eq_zero {i : ZMod 2} (hi : i = 0) (x : V) :
    x ∈ evenGrading k V i := by
  subst hi; exact mem_evenGrading_zero x

/-- The only odd vector of the purely even grading is `0`.

See more: EGNO, Tensor categories, §9.11, prose before Theorem 9.11.9, pdf p. 320.
Catalogue: qt-def-rep-g-z. -/
theorem eq_zero_of_mem_evenGrading_one {x : V} (h : x ∈ evenGrading k V 1) : x = 0 := by
  rwa [evenGrading_one, Submodule.mem_bot] at h

/-- The two residues mod `2`.

See more: EGNO, Tensor categories, §9.11, prose before Theorem 9.11.9, pdf p. 320.
Catalogue: qt-def-rep-g-z. -/
theorem zmod_two_cases (i : ZMod 2) : i = 0 ∨ i = 1 := by revert i; decide

/-- Additivity of the degree-`0` inclusion, in the form the decomposition needs.

See more: EGNO, Tensor categories, §9.11, prose before Theorem 9.11.9, pdf p. 320.
Catalogue: qt-def-rep-g-z. -/
theorem of_even_add (x y : V) :
    DirectSum.of (fun i => ↥(evenGrading k V i)) 0 ⟨x + y, mem_evenGrading_zero _⟩ =
      DirectSum.of (fun i => ↥(evenGrading k V i)) 0 ⟨x, mem_evenGrading_zero x⟩ +
        DirectSum.of (fun i => ↥(evenGrading k V i)) 0 ⟨y, mem_evenGrading_zero y⟩ :=
  map_add _ (⟨x, mem_evenGrading_zero x⟩ : evenGrading k V 0) ⟨y, mem_evenGrading_zero y⟩

/-- The purely even grading is a decomposition: `x ↦ x` in degree `0`.

See more: EGNO, Tensor categories, §9.11, prose before Theorem 9.11.9, pdf p. 320.
Catalogue: qt-def-rep-g-z. -/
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

variable (k : Type*) [Field k] (A : Type*) [CommRing A] [Algebra k A]

/-- The purely even grading of a commutative algebra is multiplicative.

See more: EGNO, Tensor categories, §9.11, prose before Theorem 9.11.9, pdf p. 320.
Catalogue: qt-def-rep-g-z. -/
instance evenGrading.gradedMonoid : SetLike.GradedMonoid (evenGrading k A) where
  one_mem := mem_evenGrading_zero 1
  mul_mem i j a b ha hb := by
    rcases zmod_two_cases i with rfl | rfl
    · rcases zmod_two_cases j with rfl | rfl
      · rw [add_zero]; exact mem_evenGrading_zero _
      · rw [eq_zero_of_mem_evenGrading_one hb, mul_zero]; exact zero_mem _
    · rw [eq_zero_of_mem_evenGrading_one ha, zero_mul]; exact zero_mem _

/-- The purely even grading of a commutative algebra is an algebra grading.

See more: EGNO, Tensor categories, §9.11, prose before Theorem 9.11.9, pdf p. 320.
Catalogue: qt-def-rep-g-z. -/
instance evenGrading.gradedAlgebra : GradedAlgebra (evenGrading k A) where
  toGradedMonoid := inferInstance
  toDecomposition := inferInstance

variable {k A}

/-- On a purely even algebra the graded tensor product is the ordinary one: `of` is
multiplicative.

See more: EGNO, Tensor categories, §9.11, prose before Theorem 9.11.9, pdf p. 320.
Catalogue: qt-def-rep-g-z. -/
theorem of_mul_even (x y : A ⊗[k] A) :
    GradedTensorProduct.of k (evenGrading k A) (evenGrading k A) (x * y) =
      GradedTensorProduct.of k (evenGrading k A) (evenGrading k A) x *
        GradedTensorProduct.of k (evenGrading k A) (evenGrading k A) y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a₁ b₁ =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a₂ b₂ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      exact (GradedTensorProduct.tmul_zero_coe_mul_coe_tmul (evenGrading k A) (evenGrading k A)
        a₁ ⟨b₁, mem_evenGrading_zero b₁⟩ ⟨a₂, mem_evenGrading_zero a₂⟩ b₂).symm
    | add y₁ y₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add, mul_add]
  | add x₁ x₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add, add_mul]

end EvenAlgebra

section EvenHopf

variable {k : Type*} [Field k] (A : Type*) [CommRing A] [HopfAlgebra k A]

/-- A commutative Hopf algebra, purely even, is a Hopf superalgebra.

See more: EGNO, Tensor categories, §9.11, prose before Theorem 9.11.9, pdf p. 320.
Catalogue: qt-def-rep-g-z. -/
theorem evenGrading.hopfSuperalgebra : HopfSuperalgebra (evenGrading k A) where
  supercomm i j a b ha hb := by
    rcases zmod_two_cases i with rfl | rfl
    · rcases zmod_two_cases j with rfl | rfl
      · simp [mul_comm]
      · simp [eq_zero_of_mem_evenGrading_one hb]
    · simp [eq_zero_of_mem_evenGrading_one ha]
  comul_mem i a ha := by
    rcases zmod_two_cases i with rfl | rfl
    · have hs : Function.Surjective (evenGrading k A 0).subtype := fun x =>
        ⟨⟨x, mem_evenGrading_zero x⟩, rfl⟩
      have hs' : Function.Surjective (evenGrading k A (0 - 0)).subtype := fun x =>
        ⟨⟨x, mem_evenGrading_of_eq_zero (sub_zero _) x⟩, rfl⟩
      obtain ⟨y, hy⟩ := TensorProduct.map_surjective hs hs' (CoalgebraStruct.comul (R := k) a)
      exact Submodule.mem_iSup_of_mem 0 ⟨y, hy⟩
    · rw [eq_zero_of_mem_evenGrading_one ha, map_zero]; exact zero_mem _
  comul_one := by rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  comul_mul a b := by rw [Bialgebra.comul_mul, of_mul_even]
  counit_odd a ha := by rw [eq_zero_of_mem_evenGrading_one ha, map_zero]
  counit_one := Bialgebra.counit_one (R := k) (A := A)
  counit_mul a b := Bialgebra.counit_mul a b
  exists_antipode := ⟨HopfAlgebra.antipode k, HopfAlgebra.mul_antipode_rTensor_comul,
    HopfAlgebra.mul_antipode_lTensor_comul⟩

end EvenHopf

section CharTwo

/-- The super vector space `V = 𝔽₂[ℤ/2]`, graded by its exponent: `V₀ = 𝔽₂ · [0]`,
`V₁ = 𝔽₂ · [1]`, both non-zero.
See more: EGNO, Tensor categories, §9.11, prose before Theorem 9.11.9, pdf p. 320.
Catalogue: qt-def-rep-g-z. -/
abbrev V2 : Type := AddMonoidAlgebra (ZMod 2) (ZMod 2)

/-- The grading of `V2` by the exponent (Mathlib's `AddMonoidAlgebra.grade`).
See more: EGNO, Tensor categories, §9.11, prose before Theorem 9.11.9, pdf p. 320.
Catalogue: qt-def-rep-g-z. -/
abbrev grading2 : ZMod 2 → Submodule (ZMod 2) V2 := AddMonoidAlgebra.grade (ZMod 2)

/-- In characteristic `2` a vector is its own negative.

See more: EGNO, Tensor categories, §9.11, prose before Theorem 9.11.9, pdf p. 320.
Catalogue: qt-def-rep-g-z. -/
theorem neg_eq_self_charTwo {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] (y : W) :
    -y = y := by
  rw [neg_eq_iff_add_eq_zero, ← two_smul (ZMod 2) y]
  exact (congrArg (· • y) (rfl : (2 : ZMod 2) = 0)).trans (zero_smul _ y)

/-- Over `ZMod 2` the parity automorphism of every super vector space is the identity.

See more: EGNO, Tensor categories, §9.11, prose before Theorem 9.11.9, pdf p. 320.
Catalogue: qt-def-rep-g-z. -/
theorem superParity_eq_id_charTwo {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (𝒲 : ZMod 2 → Submodule (ZMod 2) W) [Decomposition 𝒲] :
    superParity 𝒲 = LinearMap.id := by
  refine LinearMap.ext fun x => DirectSum.Decomposition.inductionOn 𝒲 (by simp)
    (fun {i} y => ?_) (fun a b ha hb => by simp only [map_add, ha, hb, LinearMap.id_apply]) x
  have hy := y.2
  rcases zmod_two_cases i with rfl | rfl
  · simp only [superParity_apply, decompose_of_mem_same 𝒲 hy,
      decompose_of_mem_ne 𝒲 hy (by decide : (0 : ZMod 2) ≠ 1), sub_zero, LinearMap.id_apply]
  · simp only [superParity_apply, decompose_of_mem_same 𝒲 hy,
      decompose_of_mem_ne 𝒲 hy (by decide : (1 : ZMod 2) ≠ 0), zero_sub, LinearMap.id_apply]
    exact neg_eq_self_charTwo _

/-- The trivial supergroup over `ZMod 2`: `A = ZMod 2`, purely even.
See more: EGNO, Tensor categories, §9.11, prose before Theorem 9.11.9, pdf p. 320.
Catalogue: qt-def-rep-g-z. -/
theorem trivialHopf : HopfSuperalgebra (evenGrading (ZMod 2) (ZMod 2)) :=
  evenGrading.hopfSuperalgebra (ZMod 2)

/-- The unit point `z = id : A → ZMod 2` of the trivial supergroup, a parity element (its adjoint
action is the identity, which is the parity of the purely even `A`).
See more: EGNO, Tensor categories, §9.11, prose before Theorem 9.11.9, pdf p. 320.
Catalogue: qt-def-rep-g-z. -/
def trivialParity : trivialHopf.ParityElement where
  z := AlgHom.id (ZMod 2) (ZMod 2)
  map_odd a ha := by rw [eq_zero_of_mem_evenGrading_one ha, map_zero]
  sq := LinearMap.ext_ring (by simp [CommSemiring.comul_apply, CommSemiring.counit_apply])
  ad := by
    rw [superParity_eq_id_charTwo]
    exact LinearMap.ext_ring (by simp [CommSemiring.comul_apply])

/-- The trivial coaction `v ↦ v ⊗ 1` of the trivial supergroup on the super space `V2`.
See more: EGNO, Tensor categories, §9.11, prose before Theorem 9.11.9, pdf p. 320.
Catalogue: qt-def-rep-g-z. -/
def trivialComodule : SuperComodule grading2 (evenGrading (ZMod 2) (ZMod 2)) where
  coact := (TensorProduct.rid (ZMod 2) V2).symm.toLinearMap
  coassoc := LinearMap.ext fun v => by simp [CommSemiring.comul_apply]
  coact_counit := LinearMap.ext fun v => by simp [CommSemiring.counit_apply]
  coact_mem i v hv := Submodule.mem_iSup_of_mem i
    ⟨⟨v, hv⟩ ⊗ₜ ⟨1, mem_evenGrading_of_eq_zero (sub_self i) 1⟩, by simp⟩

/-- FACT (1): the trivial coaction lies in `Rep(G, z)` over `ZMod 2`: `z` acts by the identity
and the parity of `V2` is the identity, although `V2` has odd part.
See more: EGNO, Tensor categories, §9.11, prose before Theorem 9.11.9, pdf p. 320.
Catalogue: qt-def-rep-g-z. -/
theorem trivialComodule_isRepGz :
    SuperComodule.IsRepGz grading2 (evenGrading (ZMod 2) (ZMod 2)) trivialParity
      trivialComodule := by
  rw [SuperComodule.IsRepGz, superParity_eq_id_charTwo]
  exact LinearMap.ext fun v => by simp [trivialComodule, trivialParity]

/-- The odd vector `[1] ∈ V2` is non-zero, and `z` fixes it (in characteristic `0`, `IsRepGz`
would send it to its negative).
See more: EGNO, Tensor categories, §9.11, prose before Theorem 9.11.9, pdf p. 320.
Catalogue: qt-def-rep-g-z. -/
theorem odd_vector_fixed :
    (AddMonoidAlgebra.single 1 1 : V2) ∈ grading2 1 ∧ (AddMonoidAlgebra.single 1 1 : V2) ≠ 0 ∧
      TensorProduct.rid (ZMod 2) V2 (trivialParity.z.toLinearMap.lTensor V2
        (trivialComodule.coact (AddMonoidAlgebra.single 1 1))) = AddMonoidAlgebra.single 1 1 :=
  ⟨AddMonoidAlgebra.single_mem_grade 1 1, by simp,
    by simp [trivialComodule, trivialParity]⟩

/-- FACT (2): the base field `ZMod 2` is not of characteristic `0`, and `-1 = 1` there: the
source's standing assumption on `k` fails at FACT (1)'s instance.
See more: EGNO, Tensor categories, §9.11, prose before Theorem 9.11.9, pdf p. 320.
Catalogue: qt-def-rep-g-z. -/
theorem not_charZero_zmod_two : ¬ CharZero (ZMod 2) ∧ (-1 : ZMod 2) = 1 := by
  refine ⟨fun h => ?_, by decide⟩
  have := (Nat.cast_injective (R := ZMod 2)).ne (by decide : (2 : ℕ) ≠ 0)
  exact this (by decide)

end CharTwo

end RepGzWidening
