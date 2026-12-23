import Canon.Algebra.GradedBimod.GradedHom
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the graded Hom space `GradedBimod.GradedHom`

The parts of an element of `Hom^•(M, N)` are bimodule maps, the part of degree `i` raising
degrees by `i`; an element is determined by its parts, only finitely many of which are nonzero,
and every homogeneous bimodule map is a part. For gradings the sum of the parts determines the
element, so `Hom^•(M, N)` sits inside the group of all bimodule maps `M → N`. The examples are
the integers placed in one degree and the Laurent polynomials over themselves. For a ring over
itself the parts are multiplications by central elements, which excludes the maps of left modules
that are not maps of bimodules.
-/

namespace GradedBimod.GradedHomSanity

open MulOpposite

variable {R : Type*} [Ring R] {M N : Type*} [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
  [AddCommGroup N] [Module R N] [Module Rᵐᵒᵖ N] {ℳ : ℤ → AddSubgroup M} {𝒩 : ℤ → AddSubgroup N}

/-! ### The parts of an element -/

/-- The part of degree `i` of an element of `Hom^•(M, N)` commutes with the left action. -/
theorem component_smul (x : GradedHom R ℳ 𝒩) (i : ℤ) (r : R) (m : M) :
    x.component i (r • m) = r • x.component i m :=
  (((show DirectSum ℤ fun i ↦ Hom R ℳ (shift 𝒩 i) from x) i).2).1 r m

/-- The part of degree `i` of an element of `Hom^•(M, N)` commutes with the right action. -/
theorem component_op_smul (x : GradedHom R ℳ 𝒩) (i : ℤ) (r : R) (m : M) :
    x.component i (op r • m) = op r • x.component i m :=
  (((show DirectSum ℤ fun i ↦ Hom R ℳ (shift 𝒩 i) from x) i).2).2.1 r m

/-- The part of degree `i` of an element of `Hom^•(M, N)` raises degrees by `i`: it sends the
piece of `M` of degree `j` into the piece of `N` of degree `j + i`. -/
theorem component_mem (x : GradedHom R ℳ 𝒩) (i j : ℤ) {m : M} (hm : m ∈ ℳ j) :
    x.component i m ∈ 𝒩 (j + i) :=
  (((show DirectSum ℤ fun i ↦ Hom R ℳ (shift 𝒩 i) from x) i).2).2.2 j m hm

/-- Two elements of `Hom^•(M, N)` with the same parts are equal. -/
theorem ext_component {x y : GradedHom R ℳ 𝒩} (h : ∀ i, x.component i = y.component i) :
    x = y :=
  DirectSum.ext (β := fun i ↦ Hom R ℳ (shift 𝒩 i)) fun i ↦ Subtype.ext (h i)

/-- An element of `Hom^•(M, N)` has finitely many nonzero parts: the sum is a direct sum and not
a product. -/
theorem finite_component_ne_zero (x : GradedHom R ℳ 𝒩) : {i | x.component i ≠ 0}.Finite := by
  refine (DFinsupp.finite_support
    (show DirectSum ℤ fun i ↦ Hom R ℳ (shift 𝒩 i) from x)).subset fun i hi h ↦ hi ?_
  change ((show DirectSum ℤ fun i ↦ Hom R ℳ (shift 𝒩 i) from x) i : M →+ N) = 0
  rw [h]
  rfl

/-- The parts of a sum are the sums of the parts. -/
theorem component_add (x y : GradedHom R ℳ 𝒩) (i : ℤ) :
    (x + y).component i = x.component i + y.component i :=
  rfl

/-- The parts of the zero element vanish. -/
theorem component_zero (i : ℤ) : (0 : GradedHom R ℳ 𝒩).component i = 0 :=
  rfl

/-- Every bimodule map `M → N` that raises degrees by `i` is the part of degree `i` of an element
of `Hom^•(M, N)` with no other part. -/
theorem exists_component_eq (i : ℤ) (f : M →+ N) (h₁ : ∀ (r : R) (m : M), f (r • m) = r • f m)
    (h₂ : ∀ (r : R) (m : M), f (op r • m) = op r • f m)
    (h₃ : ∀ j : ℤ, ∀ m ∈ ℳ j, f m ∈ 𝒩 (j + i)) :
    ∃ x : GradedHom R ℳ 𝒩, x.component i = f ∧ ∀ j, j ≠ i → x.component j = 0 :=
  ⟨DirectSum.of (fun i ↦ Hom R ℳ (shift 𝒩 i)) i ⟨f, h₁, h₂, h₃⟩,
    congrArg Subtype.val (DirectSum.of_eq_same (β := fun i ↦ Hom R ℳ (shift 𝒩 i)) i _),
    fun j hj ↦ congrArg Subtype.val
      (DirectSum.of_eq_of_ne (β := fun i ↦ Hom R ℳ (shift 𝒩 i)) i j _ hj)⟩

/-- Shifting `N` by `d` shifts the graded Hom space: the part of degree `i` of an element of
`Hom^•(M, N(d))` is the part of degree `i + d` of an element of `Hom^•(M, N)`. -/
theorem exists_component_add_eq (d : ℤ) (x : GradedHom R ℳ (shift 𝒩 d)) :
    ∃ y : GradedHom R ℳ 𝒩, ∀ i, y.component (i + d) = x.component i := by
  refine DirectSum.induction_on (β := fun i ↦ Hom R ℳ (shift (shift 𝒩 d) i))
    (motive := fun x ↦ ∃ y : GradedHom R ℳ 𝒩, ∀ i,
      y.component (i + d) = GradedHom.component (𝒩 := shift 𝒩 d) x i) x
    ⟨0, fun i ↦ rfl⟩ (fun k f ↦ ?_) ?_
  · obtain ⟨y, hy, hy'⟩ := exists_component_eq (ℳ := ℳ) (𝒩 := 𝒩) (k + d) f.1 f.2.1 f.2.2.1
      (fun j m hm ↦ by
        have h := f.2.2.2 j m hm
        rwa [shift, shift, add_assoc] at h)
    refine ⟨y, fun i ↦ ?_⟩
    by_cases hi : i = k
    · subst hi
      rw [hy]
      exact (congrArg Subtype.val (DirectSum.of_eq_same
        (β := fun i ↦ Hom R ℳ (shift (shift 𝒩 d) i)) i f)).symm
    · rw [hy' (i + d) (by simpa using hi)]
      exact (congrArg Subtype.val (DirectSum.of_eq_of_ne
        (β := fun i ↦ Hom R ℳ (shift (shift 𝒩 d) i)) k i f hi)).symm
  · rintro a b ⟨ya, ha⟩ ⟨yb, hb⟩
    exact ⟨ya + yb, fun i ↦ by rw [component_add, ha, hb]; rfl⟩

/-! ### The shift of a graded bimodule is a graded bimodule -/

/-- The pieces of the shift `N(d)` are independent when those of `N` are. -/
theorem iSupIndep_shift (h : iSupIndep 𝒩) (d : ℤ) : iSupIndep (shift 𝒩 d) :=
  h.comp (add_left_injective d)

/-- The pieces of the shift `N(d)` generate the same subgroup as those of `N`. -/
theorem iSup_shift (d : ℤ) : ⨆ j, shift 𝒩 d j = ⨆ j, 𝒩 j :=
  (Equiv.addRight d).iSup_comp (g := 𝒩)

omit [Module Rᵐᵒᵖ N] in
/-- If a grading `𝒜` of `R` acts on the left of `N` respecting degrees, it does so on `N(d)`. -/
theorem smul_mem_shift {𝒜 : ℤ → AddSubgroup R}
    (h : ∀ i j : ℤ, ∀ r ∈ 𝒜 i, ∀ n ∈ 𝒩 j, r • n ∈ 𝒩 (i + j)) (d i j : ℤ) {r : R} (hr : r ∈ 𝒜 i)
    {n : N} (hn : n ∈ shift 𝒩 d j) : r • n ∈ shift 𝒩 d (i + j) := by
  have h' := h i (j + d) r hr n hn
  rwa [← add_assoc] at h'

omit [Module R N] in
/-- If a grading `𝒜` of `R` acts on the right of `N` respecting degrees, it does so on `N(d)`. -/
theorem op_smul_mem_shift {𝒜 : ℤ → AddSubgroup R}
    (h : ∀ i j : ℤ, ∀ r ∈ 𝒜 i, ∀ n ∈ 𝒩 j, op r • n ∈ 𝒩 (j + i)) (d i j : ℤ) {r : R} (hr : r ∈ 𝒜 i)
    {n : N} (hn : n ∈ shift 𝒩 d j) : op r • n ∈ shift 𝒩 d (j + i) := by
  have h' := h i (j + d) r hr n hn
  rwa [add_right_comm] at h'

/-! ### The sum of the parts -/

/-- For gradings — the pieces of `N` are independent and the pieces of `M` generate `M` — an
element of `Hom^•(M, N)` whose parts sum to zero has no nonzero part. -/
theorem component_eq_zero_of_finsum_eq_zero (hℳ : ⨆ j, ℳ j = ⊤) (h𝒩 : iSupIndep 𝒩)
    (x : GradedHom R ℳ 𝒩) (hx : ∑ᶠ i, x.component i = 0) (i : ℤ) : x.component i = 0 := by
  classical
  set s := (finite_component_ne_zero x).toFinset with hs
  have hsum : ∑ i ∈ s, x.component i = 0 := by
    rw [← finsum_eq_sum_of_support_subset _ (fun i hi ↦ by simpa [hs] using hi)]
    exact hx
  have key : ∀ j : ℤ, ∀ m ∈ ℳ j, ∀ i ∈ s, x.component i m = 0 := by
    intro j m hm
    have h1 : iSupIndep fun i : ℤ ↦ AddSubgroup.toIntSubmodule (𝒩 (j + i)) :=
      ((iSupIndep_map_orderIso_iff (AddSubgroup.toIntSubmodule : AddSubgroup N ≃o _)).2 h𝒩).comp
        (add_right_injective j)
    refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 h1 s (fun i ↦ x.component i m)
      (fun i _ ↦ component_mem x i j hm) ?_
    rw [← AddMonoidHom.finsetSum_apply, hsum, AddMonoidHom.zero_apply]
  by_cases hi : i ∈ s
  · ext m
    have hm : m ∈ ⨆ j, ℳ j := hℳ ▸ AddSubgroup.mem_top m
    refine AddSubgroup.iSup_induction ℳ (C := fun m ↦ x.component i m = 0) hm
      (fun j m hm ↦ key j m hm i hi) (map_zero _) fun a b ha hb ↦ ?_
    rw [map_add, ha, hb, add_zero]
  · simpa [hs] using hi

/-- For gradings, an element of `Hom^•(M, N)` is determined by the sum of its parts: `Hom^•(M, N)`
is a subgroup of the group of all bimodule maps from `M` to `N`. -/
theorem injective_finsum_component (hℳ : ⨆ j, ℳ j = ⊤) (h𝒩 : iSupIndep 𝒩) :
    Function.Injective fun x : GradedHom R ℳ 𝒩 ↦ ∑ᶠ i, x.component i := by
  intro x y hxy
  have hsub : ∀ i, (x - y).component i = x.component i - y.component i := fun i ↦ rfl
  have hz : ∑ᶠ i, (x - y).component i = 0 := by
    simp only [hsub]
    rw [finsum_sub_distrib (finite_component_ne_zero x) (finite_component_ne_zero y)]
    exact sub_eq_zero.2 hxy
  refine ext_component fun i ↦ sub_eq_zero.1 ?_
  rw [← hsub]
  exact component_eq_zero_of_finsum_eq_zero hℳ h𝒩 (x - y) hz i

/-! ### The integers placed in one degree -/

/-- For the integers placed in degree `0` and the integers placed in degree `d`, as bimodules over
the integers, the parts of `Hom^•` of degree other than `d` vanish. -/
theorem component_eq_zero_int (d i : ℤ) (hi : i ≠ d)
    (x : GradedHom ℤ (Function.update (⊥ : ℤ → AddSubgroup ℤ) 0 ⊤)
      (Function.update (⊥ : ℤ → AddSubgroup ℤ) d ⊤)) :
    x.component i = 0 := by
  ext
  have h := component_mem x i 0 (m := 1) (by simp)
  rw [Function.update_of_ne (by simpa using hi)] at h
  simpa using h

/-- `Hom^•` from the integers placed in degree `0` to the integers placed in degree `d` is a copy
of the integers: an element is its part of degree `d`, a map `ℤ → ℤ`, which is given by its value
at `1`. -/
theorem bijective_component_int (d : ℤ) :
    Function.Bijective fun x : GradedHom ℤ (Function.update (⊥ : ℤ → AddSubgroup ℤ) 0 ⊤)
      (Function.update (⊥ : ℤ → AddSubgroup ℤ) d ⊤) ↦ x.component d 1 := by
  constructor
  · intro x y hxy
    refine ext_component fun i ↦ ?_
    by_cases hi : i = d
    · subst hi
      ext
      exact hxy
    · rw [component_eq_zero_int d i hi, component_eq_zero_int d i hi]
  · intro n
    obtain ⟨x, hx, -⟩ := exists_component_eq (R := ℤ)
      (ℳ := Function.update (⊥ : ℤ → AddSubgroup ℤ) 0 ⊤)
      (𝒩 := Function.update (⊥ : ℤ → AddSubgroup ℤ) d ⊤) d
      (AddMonoidHom.mulLeft n) (fun r m ↦ by simp [mul_left_comm])
      (fun r m ↦ by simp [mul_assoc]) (fun j m hm ↦ by
        by_cases hj : j = 0
        · subst hj
          simp
        · rw [Function.update_of_ne hj] at hm
          obtain rfl : m = 0 := by simpa using hm
          simp)
    exact ⟨x, by simp [hx]⟩

/-! ### Laurent polynomials -/

/-- On the Laurent polynomials `ℤ[T, T⁻¹]`, graded by the exponent and acting on themselves,
multiplication by `T^i` is the part of degree `i` of an element of `Hom^•`. -/
theorem exists_component_eq_mulLeft_single (i : ℤ) :
    ∃ x : GradedHom (AddMonoidAlgebra ℤ ℤ) (fun j ↦ (AddMonoidAlgebra.grade ℤ j).toAddSubgroup)
      (fun j ↦ (AddMonoidAlgebra.grade ℤ j).toAddSubgroup),
      x.component i = AddMonoidHom.mulLeft (AddMonoidAlgebra.single i 1) := by
  obtain ⟨x, hx, -⟩ := exists_component_eq (R := AddMonoidAlgebra ℤ ℤ)
    (ℳ := fun j ↦ (AddMonoidAlgebra.grade ℤ j).toAddSubgroup)
    (𝒩 := fun j ↦ (AddMonoidAlgebra.grade ℤ j).toAddSubgroup) i
    (AddMonoidHom.mulLeft (AddMonoidAlgebra.single i 1)) (fun r m ↦ by simp [mul_left_comm])
    (fun r m ↦ by simp [mul_assoc]) (fun j m hm ↦ by
      have h := SetLike.mul_mem_graded (A := AddMonoidAlgebra.grade ℤ) hm
        (AddMonoidAlgebra.single_mem_grade i (1 : ℤ))
      rwa [mul_comm] at h)
  exact ⟨x, hx⟩

/-- The multiplications by all the powers `T^i` are not the parts of one element of `Hom^•`:
they form an element of the product of the groups `Hom(M, N(i))`, not of their direct sum. -/
theorem not_exists_forall_component_eq_mulLeft_single :
    ¬∃ x : GradedHom (AddMonoidAlgebra ℤ ℤ) (fun j ↦ (AddMonoidAlgebra.grade ℤ j).toAddSubgroup)
      (fun j ↦ (AddMonoidAlgebra.grade ℤ j).toAddSubgroup),
      ∀ i, x.component i = AddMonoidHom.mulLeft (AddMonoidAlgebra.single i 1) := by
  rintro ⟨x, hx⟩
  refine Set.infinite_univ (α := ℤ) ((finite_component_ne_zero x).subset fun i _ h ↦ ?_)
  have h1 := DFunLike.congr_fun ((hx i).symm.trans h) 1
  simp at h1

/-- Multiplication by `1 + T` on the Laurent polynomials is a bimodule map that is not
homogeneous: it is not a part of any element of `Hom^•`. -/
theorem component_ne_mulLeft_one_add_single
    (x : GradedHom (AddMonoidAlgebra ℤ ℤ) (fun j ↦ (AddMonoidAlgebra.grade ℤ j).toAddSubgroup)
      (fun j ↦ (AddMonoidAlgebra.grade ℤ j).toAddSubgroup)) (i : ℤ) :
    x.component i ≠ AddMonoidHom.mulLeft (1 + AddMonoidAlgebra.single 1 1) := by
  intro h
  have h1 := component_mem x i 0 (m := 1)
    (SetLike.GradedOne.one_mem (A := AddMonoidAlgebra.grade ℤ))
  rw [h] at h1
  have h0 : ∀ m : ℤ, m ∈ (1 + AddMonoidAlgebra.single 1 1 : AddMonoidAlgebra ℤ ℤ).coeff.support →
      m = 0 + i := by
    simpa using h1
  have e0 := h0 0 (by simp [AddMonoidAlgebra.one_def])
  have e1 := h0 1 (by simp [AddMonoidAlgebra.one_def])
  omega

/-! ### A ring as a bimodule over itself -/

/-- For a ring `R` acting on itself on both sides, with any two gradings, the value at `1` of
every part of an element of `Hom^•(R, R)` is central: a bimodule map `R → R` is the
multiplication by a central element, while a map of left modules is the right multiplication by
any element. -/
theorem component_one_mem_center {R : Type*} [Ring R] {ℳ 𝒩 : ℤ → AddSubgroup R}
    (x : GradedHom R ℳ 𝒩) (i : ℤ) : x.component i 1 ∈ Set.center R := by
  refine Semigroup.mem_center_iff.2 fun r ↦ ?_
  have h₁ := component_smul x i r 1
  have h₂ := component_op_smul x i r 1
  rw [smul_eq_mul, mul_one] at h₁
  rw [op_smul_eq_mul, one_mul] at h₂
  rw [← smul_eq_mul, ← h₁, h₂, op_smul_eq_mul]

/-- Every part of an element of `Hom^•(R, R)` is the multiplication by its value at `1`. -/
theorem component_apply_eq_mul {R : Type*} [Ring R] {ℳ 𝒩 : ℤ → AddSubgroup R}
    (x : GradedHom R ℳ 𝒩) (i : ℤ) (r : R) : x.component i r = r * x.component i 1 := by
  have h₁ := component_smul x i r 1
  rwa [smul_eq_mul, mul_one] at h₁

/-- On the ring of two-by-two integer matrices acting on itself, the right multiplication by the
matrix unit `E₁₂` is a map of left modules that is not a map of bimodules: whatever the gradings,
it is not a part of an element of `Hom^•`. -/
theorem component_ne_mulRight_matrix {ℳ 𝒩 : ℤ → AddSubgroup (Matrix (Fin 2) (Fin 2) ℤ)}
    (x : GradedHom (Matrix (Fin 2) (Fin 2) ℤ) ℳ 𝒩) (i : ℤ) :
    x.component i ≠ AddMonoidHom.mulRight (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) := by
  intro h
  have hc := Semigroup.mem_center_iff.1 (component_one_mem_center x i)
    (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ)
  rw [h] at hc
  have h2 := congrFun (congrFun hc 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h2

end GradedBimod.GradedHomSanity
