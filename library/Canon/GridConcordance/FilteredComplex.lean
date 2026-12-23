/-
Finitely generated filtered chain complexes over the field with two elements, the model in which
the knot filtration on the hat complex of the three-sphere is recorded.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Filtered chain complexes over the field with two elements

A complex is given by finitely many generators, each with a Maslov grading and a filtration
level, and a differential of degree `-1` that does not raise the level.  These are the filtered
complexes up to filtered chain homotopy equivalence in which Ozsváth and Szabó formulate the
invariance of the knot filtration and its behaviour under connected sums and mirror images.

## Main definitions

* `GridConcordance.FilteredComplex`: such a complex.
* `GridConcordance.FilteredHomotopyEquivalent`: filtered chain homotopy equivalence of filtered
  chain complexes given by a module, its graded pieces, its levels and its differential.
* `GridConcordance.FilteredComplex.filtration`: the subcomplexes of the filtration.
* `GridConcordance.FilteredComplex.Equivalent`: the same relation between two complexes.
* `GridConcordance.FilteredComplex.tensor`, `GridConcordance.FilteredComplex.dual`: the tensor
  product and the dual.
* `GridConcordance.FilteredComplex.eulerCharacteristic`: the graded Euler characteristic.
-/

open scoped LaurentPolynomial

namespace GridConcordance

/-- A *finitely generated `ℤ`-filtered chain complex* over the field with two elements: a finite
set of generators, each with a Maslov grading and a filtration level, and a differential on the
vector space that they span, of square zero, that sends a generator to a combination of generators
of grading one less and of level at most its own.  The level `m` of the filtration is spanned by
the generators of level at most `m`; so the filtration increases, is exhaustive, is bounded
below, and every level is a graded subcomplex.

See more: most-combinatorial-link-floer p.5
See more: ozsvath-szabo-knot-invariants p.43
Convention: the ring is F₂ without variables and the filtration is indexed by ℤ; the complex is free on a finite basis adapted to grading and filtration, which every finite-dimensional exhaustive, bounded-below graded filtration over a field has. -/
structure FilteredComplex where
  /-- The generators. -/
  Generator : Type
  /-- There are finitely many generators. -/
  finite_generator : Finite Generator
  /-- The Maslov grading of a generator. -/
  maslov : Generator → ℤ
  /-- The filtration level of a generator. -/
  level : Generator → ℤ
  /-- The differential. -/
  d : (Generator →₀ ZMod 2) →ₗ[ZMod 2] (Generator →₀ ZMod 2)
  /-- The differential squares to zero. -/
  d_comp_d : d ∘ₗ d = 0
  /-- The differential lowers the Maslov grading by one. -/
  maslov_of_mem_support : ∀ x, ∀ y ∈ (d (Finsupp.single x 1)).support, maslov y = maslov x - 1
  /-- The differential does not raise the level. -/
  level_le_of_mem_support : ∀ x, ∀ y ∈ (d (Finsupp.single x 1)).support, level y ≤ level x

instance (C : FilteredComplex) : Finite C.Generator := C.finite_generator

/-- The laws that make a family `grade` of pieces, a family `level` of submodules indexed by a
preordered type and an endomorphism `d` of the module `A` a filtered chain complex: the module is
the direct sum of the pieces; the levels increase, are all of `A` from some index on, and each is
the sum of its intersections with the pieces; `d` keeps every level, lowers the degree by one and
has square zero. -/
def FilteredHomotopyEquivalent.IsComplex {R A ι : Type*} [Ring R] [AddCommGroup A]
    [Module R A] [Preorder ι] (grade : ℤ → Submodule R A) (level : ι → Submodule R A)
    (d : A →ₗ[R] A) : Prop :=
  DirectSum.IsInternal grade ∧ Monotone level ∧ (∃ s₀, ∀ s, s₀ ≤ s → level s = ⊤) ∧
    (∀ s, level s ≤ ⨆ e, level s ⊓ grade e) ∧ (∀ s, ∀ a ∈ level s, d a ∈ level s) ∧
    (∀ e, ∀ a ∈ grade e, d a ∈ grade (e - 1)) ∧ d ∘ₗ d = 0

/-- The data `(A, gradeA, levelA, dA)` and `(B, gradeB, levelB, dB)` are two *filtered chain
complexes* that are *filtered chain homotopy equivalent*.  Each of them is a module over `R` that
is the direct sum of its pieces, with levels that increase, are eventually everything and are
graded, and with a differential of square zero that keeps the levels and lowers the degree by one;
and there are chain maps in the two directions that keep the grading and every level, and maps
raising the grading by one and keeping every level that are homotopies from their composites to
the identities.

See more: most-combinatorial-link-floer p.5
Convention: R is any ring and lies wholly in degree 0 for grading and filtration, as F₂ does once the variables are 0; the filtration may be indexed by any preordered type, the source's Q^ℓ or ℤ; levels are graded submodules and no finite generation is asked. -/
def FilteredHomotopyEquivalent {R A B ι : Type*} [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [Preorder ι] (gradeA : ℤ → Submodule R A)
    (levelA : ι → Submodule R A) (dA : A →ₗ[R] A) (gradeB : ℤ → Submodule R B)
    (levelB : ι → Submodule R B) (dB : B →ₗ[R] B) : Prop :=
  FilteredHomotopyEquivalent.IsComplex gradeA levelA dA ∧
  FilteredHomotopyEquivalent.IsComplex gradeB levelB dB ∧
  ∃ (f : A →ₗ[R] B) (g : B →ₗ[R] A) (h : A →ₗ[R] A) (h' : B →ₗ[R] B),
    (∀ e, ∀ a ∈ gradeA e, f a ∈ gradeB e) ∧ (∀ e, ∀ b ∈ gradeB e, g b ∈ gradeA e) ∧
    (∀ e, ∀ a ∈ gradeA e, h a ∈ gradeA (e + 1)) ∧
    (∀ e, ∀ b ∈ gradeB e, h' b ∈ gradeB (e + 1)) ∧
    (∀ s, ∀ a ∈ levelA s, f a ∈ levelB s) ∧ (∀ s, ∀ b ∈ levelB s, g b ∈ levelA s) ∧
    (∀ s, ∀ a ∈ levelA s, h a ∈ levelA s) ∧ (∀ s, ∀ b ∈ levelB s, h' b ∈ levelB s) ∧
    f ∘ₗ dA = dB ∘ₗ f ∧ g ∘ₗ dB = dA ∘ₗ g ∧
    dA ∘ₗ h + h ∘ₗ dA = g ∘ₗ f - LinearMap.id ∧
    dB ∘ₗ h' + h' ∘ₗ dB = f ∘ₗ g - LinearMap.id

namespace FilteredComplex

/-- The part of Maslov grading `e`: the span of the generators of that grading. -/
def grading (C : FilteredComplex) (e : ℤ) : Submodule (ZMod 2) (C.Generator →₀ ZMod 2) :=
  Finsupp.supported (ZMod 2) (ZMod 2) {x | C.maslov x = e}

/-- The subcomplex `F_m` of the filtration: the span of the generators of level at most `m`.

See more: manolescu-ozsvath-sarkar-combinatorial p.8
See more: manolescu-ozsvath-sarkar-combinatorial p.18
Convention: the coefficients are F₂ with no variable, as after U = 0. -/
def filtration (C : FilteredComplex) (m : ℤ) : Submodule (ZMod 2) (C.Generator →₀ ZMod 2) :=
  Finsupp.supported (ZMod 2) (ZMod 2) {x | C.level x ≤ m}

/-- Two filtered complexes are *filtered chain homotopy equivalent*, by maps of Maslov degree
zero: they have the same filtered chain homotopy type.

See more: ozsvath-szabo-knot-invariants p.15
See more: most-combinatorial-link-floer p.5 -/
def Equivalent (C C' : FilteredComplex) : Prop :=
  FilteredHomotopyEquivalent C.grading C.filtration C.d C'.grading C'.filtration C'.d

/-- The differential of a tensor product of complexes over the field with two elements: it sends
the pair `(x, y)` to `∂x ⊗ y + x ⊗ ∂y`. -/
noncomputable def tensorD (C C' : FilteredComplex) :
    (C.Generator × C'.Generator →₀ ZMod 2) →ₗ[ZMod 2]
      (C.Generator × C'.Generator →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun p =>
    Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun x => (x, p.2)) (C.d (Finsupp.single p.1 1)) +
      Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun y => (p.1, y)) (C'.d (Finsupp.single p.2 1))

/-- The differential of the tensor product at a pair of generators. -/
theorem tensorD_single (C C' : FilteredComplex) (p : C.Generator × C'.Generator) :
    tensorD C C' (Finsupp.single p 1) =
      Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun x => (x, p.2)) (C.d (Finsupp.single p.1 1)) +
        Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun y => (p.1, y))
          (C'.d (Finsupp.single p.2 1)) := by
  rw [tensorD, Finsupp.linearCombination_single, one_smul]

/-- The differential of the tensor product applied to `v ⊗ y`, for a generator `y`. -/
theorem tensorD_mapDomain_left (C C' : FilteredComplex) (v : C.Generator →₀ ZMod 2)
    (y : C'.Generator) :
    tensorD C C' (Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun x => (x, y)) v) =
      Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun x => (x, y)) (C.d v) +
        v.sum fun x a => a • Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun z => (x, z))
          (C'.d (Finsupp.single y 1)) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    rw [map_add, map_add, hv, hw, map_add, map_add,
      Finsupp.sum_add_index' (by simp) (by intros; rw [add_smul])]
    abel
  | single x a =>
    rw [Finsupp.sum_single_index (by simp), ← mul_one a, ← smul_eq_mul,
      ← Finsupp.smul_single, map_smul, map_smul, map_smul, map_smul, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, tensorD_single, smul_add, smul_eq_mul, mul_one]

/-- The differential of the tensor product applied to `x ⊗ v`, for a generator `x`. -/
theorem tensorD_mapDomain_right (C C' : FilteredComplex) (x : C.Generator)
    (v : C'.Generator →₀ ZMod 2) :
    tensorD C C' (Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun y => (x, y)) v) =
      (v.sum fun y a => a • Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun z => (z, y))
          (C.d (Finsupp.single x 1))) +
        Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun y => (x, y)) (C'.d v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    rw [map_add, map_add, hv, hw, map_add, map_add,
      Finsupp.sum_add_index' (by simp) (by intros; rw [add_smul])]
    abel
  | single y a =>
    rw [Finsupp.sum_single_index (by simp), ← mul_one a, ← smul_eq_mul,
      ← Finsupp.smul_single, map_smul, map_smul, map_smul, map_smul, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, tensorD_single, smul_add, smul_eq_mul, mul_one]

/-- The two ways of applying both differentials to a pair of generators agree. -/
theorem sum_lmapDomain_comm {α β : Type*} (v : α →₀ ZMod 2) (w : β →₀ ZMod 2) :
    (v.sum fun x a => a • Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun z => (x, z)) w) =
      w.sum fun y a => a • Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun z => (z, y)) v := by
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain, Finsupp.smul_sum, Finsupp.smul_single,
    smul_eq_mul]
  rw [Finsupp.sum_comm]
  exact Finsupp.sum_congr fun x _ => Finsupp.sum_congr fun y _ => by rw [mul_comm]

/-- The differential of the tensor product squares to zero: the two mixed terms cancel. -/
theorem tensorD_comp_self (C C' : FilteredComplex) : tensorD C C' ∘ₗ tensorD C C' = 0 := by
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  have h : C.d (C.d (Finsupp.single p.1 1)) = 0 := LinearMap.congr_fun C.d_comp_d _
  have h' : C'.d (C'.d (Finsupp.single p.2 1)) = 0 := LinearMap.congr_fun C'.d_comp_d _
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
  rw [tensorD_single, map_add, tensorD_mapDomain_left, tensorD_mapDomain_right, h, h', map_zero,
    map_zero, zero_add, add_zero, sum_lmapDomain_comm]
  exact ZModModule.add_self _

/-- The *tensor product* of two filtered complexes: its generators are the pairs of generators,
the Maslov grading and the filtration level of a pair are the sums of those of its members, and
`∂(x ⊗ y) = ∂x ⊗ y + x ⊗ ∂y`.

See more: ozsvath-szabo-knot-invariants p.43
Convention: over F₂, so the differential has no sign; the Maslov gradings add. -/
noncomputable def tensor (C C' : FilteredComplex) : FilteredComplex where
  Generator := C.Generator × C'.Generator
  finite_generator := inferInstance
  maslov p := C.maslov p.1 + C'.maslov p.2
  level p := C.level p.1 + C'.level p.2
  d := tensorD C C'
  d_comp_d := tensorD_comp_self C C'
  maslov_of_mem_support p q hq := by
    classical
    rw [tensorD_single] at hq
    rcases Finset.mem_union.1 (Finsupp.support_add hq) with hq | hq <;>
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hq)
    · rw [C.maslov_of_mem_support _ _ hz]
      ring
    · rw [C'.maslov_of_mem_support _ _ hz]
      ring
  level_le_of_mem_support p q hq := by
    classical
    rw [tensorD_single] at hq
    rcases Finset.mem_union.1 (Finsupp.support_add hq) with hq | hq <;>
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hq)
    · exact add_le_add (C.level_le_of_mem_support _ _ hz) le_rfl
    · exact add_le_add le_rfl (C'.level_le_of_mem_support _ _ hz)

/-- The transpose of the differential: the functional of a generator `y` goes to the sum of the
functionals of the generators `x` whose differential contains `y`. -/
noncomputable def dualD (C : FilteredComplex) :
    (C.Generator →₀ ZMod 2) →ₗ[ZMod 2] (C.Generator →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun y =>
    Finsupp.equivFunOnFinite.symm fun x => C.d (Finsupp.single x 1) y

/-- The transpose of the differential as a functional: `(∂* φ)(x) = φ(∂ x)`. -/
theorem dualD_apply (C : FilteredComplex) (φ : C.Generator →₀ ZMod 2) (x : C.Generator) :
    C.dualD φ x = φ.sum fun y a => a * C.d (Finsupp.single x 1) y := by
  rw [dualD, Finsupp.linearCombination_apply, Finsupp.sum_apply]
  simp

/-- The transpose of the differential squares to zero. -/
theorem dualD_comp_self (C : FilteredComplex) : C.dualD ∘ₗ C.dualD = 0 := by
  classical
  have := Fintype.ofFinite C.Generator
  refine Finsupp.lhom_ext' fun z => LinearMap.ext_ring ?_
  ext x
  have h : C.d (C.d (Finsupp.single x 1)) z = 0 := by
    rw [show C.d (C.d (Finsupp.single x 1)) = 0 from LinearMap.congr_fun C.d_comp_d _]
    rfl
  have hd : C.d (Finsupp.single x 1) =
      ∑ y, C.d (Finsupp.single x 1) y • Finsupp.single y (1 : ZMod 2) := by
    simp [Finsupp.smul_single, Finsupp.univ_sum_single]
  rw [hd, map_sum, Finsupp.finsetSum_apply] at h
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at h
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
    Finsupp.zero_apply]
  rw [dualD_apply, Finsupp.sum_fintype _ _ (by simp)]
  refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) h
  rw [dualD_apply, Finsupp.sum_single_index (by simp), one_mul, mul_comm]

/-- The *dual* of a filtered complex: the complex of functionals, with the same set of
generators, a functional dual to a generator of grading `M` and level `A` having grading `-M`
and level `-A`, and the transposed differential.

See more: ozsvath-szabo-knot-invariants p.18
Convention: cochains are read as a chain complex by negating the grading; the filtration is negated, so the level `m` consists of the functionals that vanish on the level `-m - 1`. -/
noncomputable def dual (C : FilteredComplex) : FilteredComplex where
  Generator := C.Generator
  finite_generator := inferInstance
  maslov x := -C.maslov x
  level x := -C.level x
  d := C.dualD
  d_comp_d := C.dualD_comp_self
  maslov_of_mem_support y x hx := by
    rw [Finsupp.mem_support_iff, dualD_apply, Finsupp.sum_single_index (by simp), one_mul] at hx
    have h := C.maslov_of_mem_support x y (Finsupp.mem_support_iff.2 hx)
    omega
  level_le_of_mem_support y x hx := by
    rw [Finsupp.mem_support_iff, dualD_apply, Finsupp.sum_single_index (by simp), one_mul] at hx
    have h := C.level_le_of_mem_support x y (Finsupp.mem_support_iff.2 hx)
    omega

/-- The *graded Euler characteristic* of the associated graded complex: the Laurent polynomial
`∑ (-1)^{M(x)} t^{A(x)}` over the generators, `M` the Maslov grading and `A` the level.

See more: manolescu-ozsvath-sarkar-combinatorial p.8
Convention: over ℤ with the signs of the Maslov grading, of which the source's formula (6) is the reduction modulo two; the generators are those of one pair of basepoints. -/
noncomputable def eulerCharacteristic (C : FilteredComplex) : ℤ[T;T⁻¹] :=
  ∑ᶠ x : C.Generator, ((C.maslov x).negOnePow : ℤ) • LaurentPolynomial.T (C.level x)

end FilteredComplex

end GridConcordance
