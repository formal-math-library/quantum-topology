import Canon.DerivedGeometry.DG.Module
import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.Lemmas.DerivedGeometry.DGExamples.OddGenerator

/-!
# Checks of dg modules

A dg algebra is a module over itself; over the dual numbers with `ε` in degree `1` and `dε = 1`
every dg module is contracted by `ε`, so the residue field is none; with the scalars moved to the
right by the Koszul sign the rule becomes that of right modules; over the ground ring the dg
modules are the complexes.
-/

namespace DerivedGeometry.DGModuleSanity

universe u v

open DGExamples (oddDual oddEps oddEps_mem d_oddEps)

section General

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k}

/-- A scalar of degree zero that is a cycle commutes with the differential. -/
theorem d_smul_cycle (M : DGModule A) {a : A.carrier} (ha : a ∈ A.deg 0) (hd : A.d a = 0)
    (x : M.carrier) : M.d (a • x) = a • M.d x := by
  simp [M.d_smul x ha, hd]

/-- A scalar cycle of odd degree anticommutes with the differential. -/
theorem d_smul_odd_cycle (M : DGModule A) {m : ℤ} (hm : Odd m) {a : A.carrier}
    (ha : a ∈ A.deg m) (hd : A.d a = 0) (x : M.carrier) : M.d (a • x) = -(a • M.d x) := by
  simp [M.d_smul x ha, hd, Int.negOnePow_odd m hm]

/-- With `x · a = (-1)^{|a| |x|} a x` the rule is that of right modules:
`d (x a) = (d x) a + (-1)^{|x|} x (d a)`. -/
theorem right_leibniz (M : DGModule A) {m n : ℤ} {a : A.carrier} (ha : a ∈ A.deg m)
    (x : M.carrier) :
    M.d (((m * n).negOnePow : ℤ) • (a • x)) =
      ((m * (n - 1)).negOnePow : ℤ) • (a • M.d x) +
        (n.negOnePow : ℤ) • ((((m - 1) * n).negOnePow : ℤ) • (A.d a • x)) := by
  rw [map_zsmul, M.d_smul x ha, smul_add, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
    ← Int.negOnePow_add, ← Int.negOnePow_add, add_comm]
  congr 3
  · exact (Int.negOnePow_eq_iff _ _).2 ⟨m, by ring⟩
  · congr 1
    ring

/-- The unit of a dg algebra, as an element of the module that it is over itself, has degree
zero. -/
theorem self_one_mem_deg_zero (A : DGAlgCat.{u} k) :
    (1 : A.carrier) ∈ (DGModule.self A).deg 0 :=
  SetLike.one_mem_graded A.deg

/-- A homogeneous element is known by its degree and its value, and its boundary has one degree
less and vanishes on boundaries. -/
theorem homog_boundary (M : DGModule A) (x : DGModule.Homog M) :
    x.boundary.degree = x.degree - 1 ∧ x.boundary.boundary.val = 0 :=
  ⟨rfl, M.d_d x.val⟩

/-- A nonzero homogeneous element has one degree only. -/
theorem homog_degree_unique (M : DGModule A) (x : DGModule.Homog M) (hx : x.val ≠ 0) {n : ℤ}
    (hn : x.val ∈ M.deg n) : x.degree = n := by
  by_contra h
  exact hx (AddSubgroup.disjoint_def.1
    (M.isInternal.addSubgroup_iSupIndep.pairwiseDisjoint h) x.mem hn)

/-- The action adds degrees: a nonzero product of a scalar of degree `m` and an element of degree
`n` lies in the piece of degree `m + n` alone. -/
theorem smul_degree_unique (M : DGModule A) {m n p : ℤ} {a : A.carrier} {x : M.carrier}
    (ha : a ∈ A.deg m) (hx : x ∈ M.deg n) (h : a • x ≠ 0) (hp : a • x ∈ M.deg p) : m + n = p :=
  homog_degree_unique M ⟨m + n, a • x, M.smul_mem ha hx⟩ h hp

/-- The differential lowers the degree by one: a nonzero boundary of an element of degree `n` lies
in the piece of degree `n - 1` alone. -/
theorem d_degree_unique (M : DGModule A) {n p : ℤ} {x : M.carrier} (hx : x ∈ M.deg n)
    (h : M.d x ≠ 0) (hp : M.d x ∈ M.deg p) : n - 1 = p :=
  homog_degree_unique M ⟨n - 1, M.d x, M.d_mem hx⟩ h hp

/-- The homogeneous elements generate a dg module: a differential that vanishes on them is zero. -/
theorem d_eq_zero_of_homog (M : DGModule A) (h : ∀ x : DGModule.Homog M, M.d x.val = 0) :
    M.d = 0 := by
  classical
  ext x
  obtain ⟨f, rfl⟩ := M.isInternal.2 x
  induction f using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | of n y => rw [DirectSum.coeAddMonoidHom_of]; exact h ⟨n, y, y.2⟩
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]

/-- The module of an algebra over itself has the product as action. -/
theorem self_smul (A : DGAlgCat.{u} k) (a x : A.carrier) :
    (a • x : (DGModule.self A).carrier) = (a * x : A.carrier) :=
  rfl

end General

section OddGenerator

variable (M : DGModule oddDual.obj)

/-- The rule applied to `ε`, of degree one: `d (ε x) = x - ε (d x)`. -/
theorem d_eps_smul (x : M.carrier) : M.d (oddEps • x) = x - oddEps • M.d x := by
  simp [M.d_smul x oddEps_mem, d_oddEps, sub_eq_add_neg]

/-- Every cycle of a dg module over this algebra is a boundary. -/
theorem eq_d_eps_smul_of_cycle {x : M.carrier} (hx : M.d x = 0) : x = M.d (oddEps • x) := by
  simp [d_eps_smul M x, hx]

/-- A graded module over this algebra with zero differential is a dg module only if it is zero:
the residue field with zero differential is none. -/
theorem subsingleton_of_d_eq_zero (h : M.d = 0) : Subsingleton M.carrier :=
  subsingleton_of_forall_eq 0 fun x => by
    simpa [h] using eq_d_eps_smul_of_cycle M (x := x) (by simp [h])

/-- In the algebra over itself the differential takes `ε` to `1`, one degree lower. -/
theorem self_d_eps : (DGModule.self oddDual.obj).d oddEps = (1 : oddDual.obj.carrier) :=
  d_oddEps

/-- The degree of `ε` in the algebra over itself is one and not zero. -/
theorem self_eps_not_mem_deg_zero :
    oddEps ∈ (DGModule.self oddDual.obj).deg 1 ∧ oddEps ∉ (DGModule.self oddDual.obj).deg 0 := by
  refine ⟨oddEps_mem, fun h => ?_⟩
  have h' := DGExamples.mem_oddGrading_zero.1 h
  simp [oddEps] at h'

/-- The generator `ε` is homogeneous of degree one; its boundary is the unit, in degree zero. -/
theorem exists_homog_eps : ∃ x : (DGModule.self oddDual.obj).Homog,
    x.degree = 1 ∧ x.val = oddEps ∧ x.boundary.degree = 0 ∧
      x.boundary.val = (1 : oddDual.obj.carrier) :=
  ⟨⟨1, oddEps, oddEps_mem⟩, rfl, rfl, rfl, d_oddEps⟩

/-- The sum `1 + ε` of elements of two degrees is not homogeneous. -/
theorem not_exists_homog_one_add_eps :
    ¬ ∃ x : (DGModule.self oddDual.obj).Homog, x.val = (1 + oddEps : oddDual.obj.carrier) := by
  rintro ⟨⟨n, v, hv⟩, rfl : v = _⟩
  replace hv : (1 + DualNumber.eps : DualNumber ℚ) ∈ DGExamples.oddGrading n := hv
  by_cases h₀ : n = 0
  · subst h₀
    simpa using DGExamples.mem_oddGrading_zero.1 hv
  by_cases h₁ : n = 1
  · subst h₁
    simpa using DGExamples.mem_oddGrading_one.1 hv
  rw [DGExamples.oddGrading_eq_bot h₀ h₁, Submodule.mem_bot] at hv
  simpa using congrArg TrivSqZeroExt.fst hv

end OddGenerator

section Ground

variable {k : Type u} [CommRing k]

/-- The action of the ground ring on a dg module over it. -/
@[reducible] def groundAction (M : DGModule (groundDGAlgCat k)) : Module k M.carrier :=
  M.module

attribute [local instance] groundAction

/-- Over the ground ring the differential is linear: a dg module is a complex. -/
theorem d_smul_ground (M : DGModule (groundDGAlgCat k)) (c : k) (x : M.carrier) :
    M.d (c • x) = c • M.d x :=
  d_smul_cycle M (by simp [groundDeg]) rfl x

/-- A complex, given as a graded module with a linear differential of degree `-1` and square
zero, is a dg module over the ground ring. -/
def ofComplex {W : Type u} [AddCommGroup W] [Module k W] (deg : ℤ → Submodule k W)
    (hdeg : DirectSum.IsInternal fun n => (deg n).toAddSubgroup) (d : W →ₗ[k] W)
    (hd : ∀ {n : ℤ} {x : W}, x ∈ deg n → d x ∈ deg (n - 1)) (hdd : ∀ x, d (d x) = 0) :
    DGModule (groundDGAlgCat k) where
  carrier := W
  module := ‹Module k W›
  deg n := (deg n).toAddSubgroup
  isInternal := hdeg
  smul_mem {m n a x} ha hx := by
    by_cases hm : m = 0
    · subst hm
      rw [zero_add]
      exact (deg n).smul_mem a hx
    · rw [eq_zero_of_mem_groundDeg k hm ha, zero_smul]
      exact zero_mem _
  d := d.toAddMonoidHom
  d_mem hx := hd hx
  d_d := hdd
  d_smul {m a} x ha := by
    by_cases hm : m = 0
    · subst hm
      simp
    · obtain rfl := eq_zero_of_mem_groundDeg k hm ha
      simp

end Ground

end DerivedGeometry.DGModuleSanity
